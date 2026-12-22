//! How a dealer's key reaches a member: under a lasting link, or under a fresh encapsulation after an objection.
use crate::deal::Shape;
use crate::ext::{KEM_BYTES, decapsulate, encapsulate, kem_key};
use crate::hash::{self, Digest, Seed, digest};
use crate::message::{LINK, OBJECTION, OF_LINK, OF_LINK_KEY, OF_OBJECTION};
use crate::task::{Committee, ID_SIG_BYTES, Identity, STACK};
use crate::wire::{place, same, seed_at};
use alloc::vec::Vec;
use zeroize::Zeroizing;

/// Bytes of a sealed key: a ciphertext and the masked key.
pub const SEAL_BYTES: usize = KEM_BYTES + 32;
/// Bytes of a signed link key.
pub const LINK_BYTES: usize = KEM_BYTES + ID_SIG_BYTES;
/// Bytes of an objection: two parties and a signature.
pub const OBJECTION_BYTES: usize = 2 + ID_SIG_BYTES;

/// What a party signs for its link key.
pub fn link_statement(purpose: &Digest, key: &[u8]) -> Digest {
    let mut bytes = purpose.to_vec();
    bytes.extend_from_slice(key);
    digest(OF_LINK, &bytes)
}

/// The signed link key of a link seed, for the record of a committee with this purpose. The hedge is fresh.
pub fn link_record(me: &Identity, link: &[u8; 64], purpose: &Digest, hedge: &[u8; 64]) -> Vec<u8> {
    ct::wiped!(STACK, {
        let mut out = kem_key(&hash::link_kem_seed(link));
        let sig = me.sign_under(LINK, &link_statement(purpose, &out), hedge);
        out.extend_from_slice(&sig);
        out
    })
}

/// The one encapsulation from the holder of a link seed to a valid link key.
pub fn link_to(link: &[u8; 64], key: &[u8]) -> Option<(Vec<u8>, Zeroizing<Seed>)> {
    encapsulate(key, &hash::link_coins(link, &digest(OF_LINK_KEY, key)))
}

fn xor(a: &Seed, b: &Seed) -> Seed {
    let mut out = [0; 32];
    for i in 0..32 {
        out[i] = a[i] ^ b[i];
    }
    out
}

/// The mask under a spare key, or under a link.
fn mask(
    spare: bool,
    secret: &Seed,
    ciphertext: &[u8],
    shape: &Shape,
    from: u32,
    to: u32,
    name: &Digest,
) -> Seed {
    if spare {
        hash::spare_mask(secret, ciphertext, &shape.session, from, to, name)
    } else {
        hash::key_mask(secret, ciphertext, &shape.session, from, to, name)
    }
}

/// Appends a ciphertext and the dealer's key for this member under its secret.
fn put_seal(
    out: &mut Vec<u8>,
    shape: &Shape,
    from: u32,
    to: u32,
    seed: &Seed,
    spare: bool,
    sealed: Option<(Vec<u8>, Zeroizing<Seed>)>,
) {
    match sealed {
        Some((ciphertext, secret)) => {
            let key = hash::dealt_key(seed, &shape.session, from, to);
            let name = hash::key_name(&key, &shape.session, from, to);
            out.extend_from_slice(&ciphertext);
            out.extend_from_slice(&xor(&key, &mask(spare, &secret, &ciphertext, shape, from, to, &name)));
        }
        None => out.extend_from_slice(&[0; SEAL_BYTES]),
    }
}

/// Appends the key under a fresh encapsulation to the member's spare key, with coins from the dealer's seed.
fn put_fresh(out: &mut Vec<u8>, shape: &Shape, from: u32, to: u32, seed: &Seed) {
    let at = place(&shape.listed, to) * KEM_BYTES;
    let coins = hash::spare_coins(seed, &shape.session, from, to);
    put_seal(out, shape, from, to, seed, true, encapsulate(&shape.spare[at..at + KEM_BYTES], &coins));
}

/// The code of an objection of one party against another.
pub fn code(by: u32, against: u32) -> u32 {
    256 * by + against
}

/// Whether the list of the batch holds an objection of the member to the dealer.
pub fn objected(shape: &Shape, dealer: u32, member: u32) -> bool {
    place(&shape.objections, code(member, dealer)) < shape.objections.len()
}

/// One sealed key for each listed party, with zeros at the dealer's place.
pub fn seals(shape: &Shape, who: &Committee, dealer: u32, seed: &Seed, link: &[u8; 64]) -> Vec<u8> {
    let mut out = Vec::with_capacity(shape.listed.len() * SEAL_BYTES);
    for i in 0..shape.listed.len() {
        let party = shape.listed[i];
        if party == dealer {
            put_seal(&mut out, shape, dealer, party, seed, false, None);
        } else if objected(shape, dealer, party) {
            put_fresh(&mut out, shape, dealer, party, seed);
        } else {
            put_seal(&mut out, shape, dealer, party, seed, false, link_to(link, who.link_key(party)));
        }
    }
    out
}

/// The same from a disclosed seed. Keys under links are taken as they were sent.
pub fn seals_again(shape: &Shape, dealer: u32, seed: &Seed, sent: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(sent.len());
    for i in 0..shape.listed.len() {
        if objected(shape, dealer, shape.listed[i]) {
            put_fresh(&mut out, shape, dealer, shape.listed[i], seed);
        } else {
            out.extend_from_slice(&sent[i * SEAL_BYTES..(i + 1) * SEAL_BYTES]);
        }
    }
    out
}

/// The dealer's key in a seal, if it has the name that the header fixes.
fn open_seal(
    spare: bool,
    shape: &Shape,
    from: u32,
    to: u32,
    kem_seed: &[u8; 64],
    seal: &[u8],
    name: &Digest,
) -> Option<Seed> {
    let secret = decapsulate(kem_seed, &seal[..KEM_BYTES])?;
    let key =
        xor(&seed_at(seal, KEM_BYTES), &mask(spare, &secret, &seal[..KEM_BYTES], shape, from, to, name));
    if same(&hash::key_name(&key, &shape.session, from, to), name) { Some(key) } else { None }
}

/// The same under the spare key of this seed.
pub fn unseal(
    shape: &Shape,
    from: u32,
    to: u32,
    spare: &[u8; 64],
    seal: &[u8],
    name: &Digest,
) -> Option<Seed> {
    open_seal(true, shape, from, to, spare, seal, name)
}

/// The same on a link. A failure is checked once more on a key derived afresh, since a passing fault would else
/// bring an objection that lasts.
pub fn unseal_link(
    shape: &Shape,
    from: u32,
    to: u32,
    link: &[u8; 64],
    seal: &[u8],
    name: &Digest,
) -> Option<Seed> {
    match open_seal(false, shape, from, to, &hash::link_kem_seed(link), seal, name) {
        Some(key) => Some(key),
        None => open_seal(false, shape, from, to, &hash::link_kem_seed(link), seal, name),
    }
}

/// What an objection signs: the member's link key and the dealer's identity key.
fn objection_statement(who: &Committee, by: u32, against: u32) -> Digest {
    let mut bytes = who.link_key(by).to_vec();
    bytes.extend_from_slice(&who.keys[against as usize - 1]);
    digest(OF_OBJECTION, &bytes)
}

/// Appends one objection.
pub fn put_objection(
    out: &mut Vec<u8>,
    me: &Identity,
    who: &Committee,
    by: u32,
    against: u32,
    hedge: &[u8; 64],
) {
    out.push(by as u8);
    out.push(against as u8);
    out.extend_from_slice(&me.sign_under(OBJECTION, &objection_statement(who, by, against), hedge));
}

fn objection_holds(who: &Committee, within: &[u32], bytes: &[u8], at: usize) -> bool {
    let (by, against) = (bytes[at] as u32, bytes[at + 1] as u32);
    if by == against || place(within, by) == within.len() || place(within, against) == within.len() {
        return false;
    }
    who.signed(by, OBJECTION, &objection_statement(who, by, against), &bytes[at + 2..at + OBJECTION_BYTES])
}

/// The codes of the objections that fill the bytes from place at, if they rise, lie among these parties and hold.
pub fn objections_at(who: &Committee, within: &[u32], bytes: &[u8], at: usize) -> Option<Vec<u32>> {
    if at > bytes.len() || (bytes.len() - at) % OBJECTION_BYTES != 0 {
        return None;
    }
    let mut out = Vec::new();
    let mut ok = true;
    let mut last = 0;
    for k in 0..(bytes.len() - at) / OBJECTION_BYTES {
        let here = at + k * OBJECTION_BYTES;
        let this = code(bytes[here] as u32, bytes[here + 1] as u32);
        if this <= last || !ok || !objection_holds(who, within, bytes, here) {
            ok = false;
        }
        last = this;
        out.push(this);
    }
    if ok { Some(out) } else { None }
}

/// Appends a dealer's answers to the objections against it, in the order of the codes.
pub fn put_answers(out: &mut Vec<u8>, shape: &Shape, dealer: u32, seed: &Seed, codes: &[u32]) {
    for k in 0..codes.len() {
        if codes[k] % 256 == dealer {
            put_fresh(out, shape, dealer, codes[k] / 256, seed);
        }
    }
}
