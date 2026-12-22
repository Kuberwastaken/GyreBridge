//! Bit packing and the encodings of keys and signatures (sections 7.1 and 7.2).
//!
//! An encoder writes into a slice of at least the encoded length, and a decoder reads from one. Packing has no
//! branch on a value. The two functions on hints are for public data.
use crate::params::{MAX_K, MAX_L, Set};
use crate::ring::{Poly, sub};
use crate::round::{Hint, weight};

/// SimpleBitPack (Algorithm 16) into the 32 * bits bytes from place from, for bits from 1 to 32 and values below
/// 2^bits.
pub fn pack(w: &Poly, bits: u32, y: &mut [u8], from: usize) {
    let mut at = from;
    let mut held: u64 = 0;
    let mut have = 0;
    for j in 0..256 {
        held |= (w[j] as u64) << have;
        have += bits;
        while have >= 8 {
            y[at] = held as u8;
            at += 1;
            held >>= 8;
            have -= 8;
        }
    }
}

/// SimpleBitUnpack (Algorithm 18) of the 32 * bits bytes from place from, for bits from 1 to 32. Above 22 bits a
/// value may pass q, which the caller must test.
pub fn unpack(y: &[u8], from: usize, bits: u32) -> Poly {
    let mut w = [0; 256];
    let mut at = from;
    let mut held: u64 = 0;
    let mut have = 0;
    let mask = (1u64 << bits) - 1;
    for j in 0..256 {
        while have < bits {
            held |= (y[at] as u64) << have;
            at += 1;
            have += 8;
        }
        w[j] = (held & mask) as u32;
        held >>= bits;
        have -= bits;
    }
    w
}

/// b - w mod q, coefficient by coefficient.
fn reflect(b: u32, w: &Poly) -> Poly {
    let mut v = [0; 256];
    for j in 0..256 {
        v[j] = sub(b, w[j]);
    }
    v
}

/// BitPack (Algorithm 17) of w mod± q, whose values lie above b - 2^bits and at most at b.
pub fn pack_centred(w: &Poly, b: u32, bits: u32, y: &mut [u8], from: usize) {
    pack(&reflect(b, w), bits, y, from);
}

/// BitUnpack (Algorithm 19), mod q, for bits up to 22 and b below q.
pub fn unpack_centred(y: &[u8], from: usize, b: u32, bits: u32) -> Poly {
    reflect(b, &unpack(y, from, bits))
}

fn copy(from: &[u8], at: usize, into: &mut [u8], to: usize, n: usize) {
    for i in 0..n {
        into[to + i] = from[at + i];
    }
}

/// pkEncode (Algorithm 22).
pub fn pk_encode(set: Set, rho: &[u8; 32], t1: &[Poly], pk: &mut [u8]) {
    copy(rho, 0, pk, 0, 32);
    for r in 0..set.params().k {
        pack(&t1[r], 10, pk, 32 + 320 * r);
    }
}

/// pkDecode (Algorithm 23). It writes t1 and gives rho.
pub fn pk_decode(set: Set, pk: &[u8], t1: &mut [Poly]) -> [u8; 32] {
    let mut rho = [0; 32];
    copy(pk, 0, &mut rho, 0, 32);
    for r in 0..set.params().k {
        t1[r] = unpack(pk, 32 + 320 * r, 10);
    }
    rho
}

/// The parts of a secret key, with coefficients mod q.
pub struct SecretParts {
    /// The seed of the matrix.
    pub rho: [u8; 32],
    /// The key from which nonces are derived.
    pub key: [u8; 32],
    /// The hash of the public key.
    pub tr: [u8; 64],
    /// The first short vector, of l elements.
    pub s1: [Poly; MAX_L],
    /// The second short vector, of k elements.
    pub s2: [Poly; MAX_K],
    /// The low part of t, of k elements.
    pub t0: [Poly; MAX_K],
}

/// skEncode (Algorithm 24).
pub fn sk_encode(set: Set, s: &SecretParts, sk: &mut [u8]) {
    let p = set.params();
    let m = 32 * p.eta_bits as usize;
    copy(&s.rho, 0, sk, 0, 32);
    copy(&s.key, 0, sk, 32, 32);
    copy(&s.tr, 0, sk, 64, 64);
    for i in 0..p.l {
        pack_centred(&s.s1[i], p.eta, p.eta_bits, sk, 128 + m * i);
    }
    for i in 0..p.k {
        pack_centred(&s.s2[i], p.eta, p.eta_bits, sk, 128 + m * (p.l + i));
    }
    for i in 0..p.k {
        pack_centred(&s.t0[i], 4096, 13, sk, 128 + m * (p.l + p.k) + 416 * i);
    }
}

/// skDecode (Algorithm 25). As in the standard, it tests no range, so sk must come from a trusted source.
pub fn sk_decode(set: Set, sk: &[u8]) -> SecretParts {
    let p = set.params();
    let m = 32 * p.eta_bits as usize;
    let mut s = SecretParts {
        rho: [0; 32],
        key: [0; 32],
        tr: [0; 64],
        s1: [[0; 256]; MAX_L],
        s2: [[0; 256]; MAX_K],
        t0: [[0; 256]; MAX_K],
    };
    copy(sk, 0, &mut s.rho, 0, 32);
    copy(sk, 32, &mut s.key, 0, 32);
    copy(sk, 64, &mut s.tr, 0, 64);
    for i in 0..p.l {
        s.s1[i] = unpack_centred(sk, 128 + m * i, p.eta, p.eta_bits);
    }
    for i in 0..p.k {
        s.s2[i] = unpack_centred(sk, 128 + m * (p.l + i), p.eta, p.eta_bits);
    }
    for i in 0..p.k {
        s.t0[i] = unpack_centred(sk, 128 + m * (p.l + p.k) + 416 * i, 4096, 13);
    }
    s
}

/// The number of ones in the first k rows of h.
pub fn hint_weight(h: &[Hint], k: usize) -> u32 {
    let mut n: u32 = 0;
    for i in 0..k {
        n = n.wrapping_add(weight(&h[i]));
    }
    n
}

/// Lists the places of the ones of a row from y[index] on, and gives the next free index.
fn list(row: &Hint, y: &mut [u8], from: usize, index: usize) -> usize {
    let mut index = index;
    for j in 0..256 {
        if row[j] {
            y[from + index] = j as u8;
            index += 1;
        }
    }
    index
}

/// HintBitPack (Algorithm 20) into the omega + k bytes from place from, for a hint with at most omega ones.
fn hint_pack(h: &[Hint], k: usize, omega: usize, y: &mut [u8], from: usize) {
    for i in 0..omega {
        y[from + i] = 0;
    }
    let mut index = 0;
    for i in 0..k {
        index = list(&h[i], y, from, index);
        y[from + omega + i] = index as u8;
    }
}

/// The row with ones at y[first] to y[end - 1], and whether these places rise.
fn mark(y: &[u8], first: usize, end: usize) -> (Hint, bool) {
    let mut row = [false; 256];
    let mut rise = true;
    for j in first..end {
        if j > first && y[j - 1] >= y[j] {
            rise = false;
        }
        row[y[j] as usize] = true;
    }
    (row, rise)
}

fn zeros(y: &[u8], first: usize, end: usize) -> bool {
    let mut zero = true;
    for j in first..end {
        if y[j] != 0 {
            zero = false;
        }
    }
    zero
}

/// HintBitUnpack (Algorithm 21) of omega + k bytes. It says whether y is well formed, and h is the hint if so.
fn hint_unpack(h: &mut [Hint], y: &[u8], k: usize, omega: usize) -> bool {
    let mut good = true;
    let mut index = 0;
    for i in 0..k {
        let end = y[omega + i] as usize;
        if end < index || end > omega {
            good = false;
        } else {
            let (row, rise) = mark(y, index, end);
            h[i] = row;
            good = rise && good;
            index = end;
        }
    }
    zeros(y, index, omega) && good
}

/// sigEncode (Algorithm 26), for z mod± q above -gamma1 and at most gamma1. It refuses a hint with more than omega
/// ones, a sig of another length and a c_tilde of fewer than lambda / 4 bytes, and then writes nothing.
#[must_use]
pub fn sig_encode(set: Set, c_tilde: &[u8], z: &[Poly], h: &[Hint], sig: &mut [u8]) -> bool {
    let p = set.params();
    if sig.len() != set.sig_len() || c_tilde.len() < p.hash || hint_weight(h, p.k) > p.omega as u32 {
        return false;
    }
    let m = 32 * p.z_bits as usize;
    copy(c_tilde, 0, sig, 0, p.hash);
    for i in 0..p.l {
        pack_centred(&z[i], p.gamma1, p.z_bits, sig, p.hash + m * i);
    }
    hint_pack(h, p.k, p.omega, sig, p.hash + m * p.l);
    true
}

/// sigDecode (Algorithm 27). The commitment hash is the first lambda / 4 bytes of sig. It writes z and h, and
/// gives false if sig has another length or the hint is malformed; then h is no hint. It does not test the norm of z.
#[must_use]
pub fn sig_decode(set: Set, sig: &[u8], z: &mut [Poly], h: &mut [Hint]) -> bool {
    let p = set.params();
    if sig.len() != set.sig_len() {
        return false;
    }
    let m = 32 * p.z_bits as usize;
    for i in 0..p.l {
        z[i] = unpack_centred(sig, p.hash + m * i, p.gamma1, p.z_bits);
    }
    hint_unpack(h, &sig[p.hash + m * p.l..], p.k, p.omega)
}

/// w1Encode (Algorithm 28), for values below the number of cells.
pub fn w1_encode(set: Set, w1: &[Poly], y: &mut [u8]) {
    let p = set.params();
    for i in 0..p.k {
        pack(&w1[i], p.w_bits, y, 32 * p.w_bits as usize * i);
    }
}
