//! Values of 23 bits on the wire, and reading with bounds.
use crate::hash::{Digest, Seed};
use alloc::vec::Vec;
use mldsa::ring::Q;
use zeroize::Zeroize;

/// The bytes that n values take.
pub fn packed_len(n: usize) -> usize {
    (23 * n).div_ceil(8)
}

/// Appends the values from place from up to place to, 23 bits each, low end first.
pub fn pack(out: &mut Vec<u8>, v: &[u32], from: usize, to: usize) {
    let mut held: u64 = 0;
    let mut bits = 0;
    for i in from..to {
        held += (v[i] as u64) << bits;
        bits += 23;
        while bits >= 8 {
            out.push(held as u8);
            held >>= 8;
            bits -= 8;
        }
    }
    if bits > 0 {
        out.push(held as u8);
    }
}

/// All values, packed.
pub fn packed(v: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(packed_len(v.len()));
    pack(&mut out, v, 0, v.len());
    out
}

/// The n values that start at byte at, or None if bytes are missing, a value is not below q or a spare bit is set.
/// The values may be secret: only a fault in them shows, and those read are then wiped.
pub fn unpack(bytes: &[u8], at: usize, n: usize) -> Option<Vec<u32>> {
    if at > bytes.len() || bytes.len() - at < packed_len(n) {
        return None;
    }
    let mut out = Vec::with_capacity(n);
    let mut held: u64 = 0;
    let mut bits = 0;
    let mut next = at;
    let mut ok = true;
    for _ in 0..n {
        while bits < 23 {
            held = held.wrapping_add((bytes[next] as u64) << bits);
            next += 1;
            bits += 8;
        }
        let v = (held % (1 << 23)) as u32;
        if ct::open(v >= Q) {
            ok = false;
        }
        out.push(v);
        held >>= 23;
        bits -= 23;
    }
    if ok && ct::open(held == 0) {
        Some(out)
    } else {
        out.zeroize();
        None
    }
}

/// The 64 bytes from place at, which must be there.
pub fn digest_at(bytes: &[u8], at: usize) -> Digest {
    let mut out = [0; 64];
    out.copy_from_slice(&bytes[at..at + 64]);
    out
}

/// The 32 bytes from place at, which must be there.
pub fn seed_at(bytes: &[u8], at: usize) -> Seed {
    let mut out = [0; 32];
    out.copy_from_slice(&bytes[at..at + 32]);
    out
}

/// Whether two tags are equal, in a time that does not depend on them.
pub fn equal(a: &Seed, b: &Seed) -> bool {
    let mut gap = 0;
    for i in 0..32 {
        gap |= a[i] ^ b[i];
    }
    ct::open(gap == 0)
}

/// Whether two digests are equal, in the same manner.
pub fn same(a: &Digest, b: &Digest) -> bool {
    let mut gap = 0;
    for i in 0..64 {
        gap |= a[i] ^ b[i];
    }
    ct::open(gap == 0)
}

/// Appends a list of parties: its length, then one byte each.
pub fn put_parties(out: &mut Vec<u8>, parties: &[u32]) {
    out.push(parties.len() as u8);
    for i in 0..parties.len() {
        out.push(parties[i] as u8);
    }
}

/// Appends the list of parties at place at and the first keep bytes of the record of each party, which leaves out its
/// signature. The list and its records of size bytes must be there. It gives the place after them.
pub fn put_unsigned(out: &mut Vec<u8>, bytes: &[u8], at: usize, keep: usize, size: usize) -> usize {
    let count = bytes[at] as usize;
    let from = at + 1 + count;
    out.extend_from_slice(&bytes[at..from]);
    for k in 0..count {
        out.extend_from_slice(&bytes[from + k * size..from + k * size + keep]);
    }
    from + count * size
}

/// Appends the first keep bytes of each record of size bytes from place at to the end.
pub fn put_heads(out: &mut Vec<u8>, bytes: &[u8], at: usize, keep: usize, size: usize) {
    for k in 0..(bytes.len() - at) / size {
        out.extend_from_slice(&bytes[at + k * size..at + k * size + keep]);
    }
}

/// The numbers from 1 to n.
pub fn numbers(n: usize) -> Vec<u32> {
    let mut out = Vec::new();
    for i in 0..n {
        out.push(i as u32 + 1);
    }
    out
}

/// The place of a party in a list, or the list's length.
pub fn place(list: &[u32], party: u32) -> usize {
    let mut found = list.len();
    for i in 0..list.len() {
        if list[i] == party {
            found = i;
        }
    }
    found
}

/// The list of parties at place at, or None unless the parties rise and lie in the given list. It takes 1 + len bytes.
pub fn parties_at(bytes: &[u8], at: usize, within: &[u32]) -> Option<Vec<u32>> {
    if at >= bytes.len() || bytes.len() - at - 1 < bytes[at] as usize {
        return None;
    }
    let mut out = Vec::new();
    let mut last = 0;
    let mut ok = true;
    for i in 0..bytes[at] as usize {
        let party = bytes[at + 1 + i] as u32;
        if party <= last || place(within, party) == within.len() {
            ok = false;
        }
        last = party;
        out.push(party);
    }
    if ok { Some(out) } else { None }
}
