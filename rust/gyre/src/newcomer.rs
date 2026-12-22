//! A party of the next committee in a resharing, and the rule for erasing an old share.
use crate::circuit::N1;
use crate::ext::{KEM_BYTES, decapsulate, kem_key};
use crate::field::Shares;
use crate::hash::{self, Digest, digest};
use crate::message::{Abort, GIVEN, OF_GIFT, OF_RECEIPT, STORED};
use crate::online::give_statement;
use crate::poly::{combine, decode, weights};
use crate::task::{Committee, Held, ID_SIG_BYTES, Identity, STACK, Share, Sharing, Task};
use crate::wire::{digest_at, packed_len, parties_at, unpack};
use alloc::boxed::Box;
use alloc::vec::Vec;
use mldsa::ring::sub;
use zeroize::Zeroizing;

/// The bytes of a parcel for a newcomer.
pub fn parcel_len() -> usize {
    KEM_BYTES + packed_len(N1)
}

/// What a newcomer signs for a name that it stores under a record.
pub fn receipt_statement(name: &Digest, record: &Digest) -> Digest {
    let mut bytes = name.to_vec();
    bytes.extend_from_slice(record);
    digest(OF_RECEIPT, &bytes)
}

/// The share less its pad.
fn unpad(mut share: Shares, pad: &Shares) -> Shares {
    for c in 0..N1 {
        share.0[c] = sub(share.0[c], pad.0[c]);
    }
    share
}

/// Whether the giver signed the count digests at place at, for this task and the batch and view that start the bytes.
fn gave(task: &Task, giver: u32, bytes: &[u8], at: usize, count: usize) -> bool {
    let end = at + 64 * count;
    let what = give_statement(&task.name(), &digest_at(bytes, 0), &digest_at(bytes, 64), &bytes[at..end]);
    task.committee.signed(giver, GIVEN, &what, &bytes[end..end + ID_SIG_BYTES])
}

/// The share in the gift at place at, which holds the digests of all parcels, a signature and this party's parcel.
fn unwrap(
    task: &Task,
    count: usize,
    party: u32,
    link: &[u8; 64],
    giver: u32,
    body: &[u8],
    at: usize,
) -> Option<Shares> {
    let from = at + 64 * count + ID_SIG_BYTES;
    let named =
        digest(OF_GIFT, &body[from..from + parcel_len()]) == digest_at(body, at + 64 * (party as usize - 1));
    if !named || !gave(task, giver, body, at, count) {
        return None;
    }
    let share = Shares(unpack(body, from + KEM_BYTES, N1)?);
    let ciphertext = &body[from..from + KEM_BYTES];
    let secret = decapsulate(&hash::link_kem_seed(link), ciphertext)?;
    let pad = hash::give_pad(&secret, ciphertext, &digest_at(body, 0), &digest_at(body, 64), giver, party);
    Some(unpad(share, &pad))
}

/// Takes the gifts of old members on one batch and view of a task that the caller approves, and needs 2f + 1 that lie
/// on polynomials of degree f. It gives the new share, to be stored, and the receipt, to be sent after that. A
/// share that is held under the link seed, whole or damaged, bars a second one. The hedge is fresh.
pub fn receive(
    me: &Identity,
    task: &Task,
    party: u32,
    link: &[u8; 64],
    held: Held<&Share>,
    body: &[u8],
    hedge: &[u8; 64],
) -> Result<(Share, Vec<u8>), Abort> {
    match held {
        Held::Nothing => take_gifts(me, task, party, link, None, body, hedge),
        Held::Whole(share) => take_gifts(me, task, party, link, Some(share), body, hedge),
        Held::Damaged => Err(Abort::NotApproved),
    }
}

fn take_gifts(
    me: &Identity,
    task: &Task,
    party: u32,
    link: &[u8; 64],
    held: Option<&Share>,
    body: &[u8],
    hedge: &[u8; 64],
) -> Result<(Share, Vec<u8>), Abort> {
    ct::wiped!(STACK, {
        let next = task.target.as_ref().ok_or(Abort::OutOfTurn)?;
        let old = task.sharing.as_ref().ok_or(Abort::OutOfTurn)?;
        let count = next.keys.len();
        if !task.valid() || party == 0 || party as usize > count || next.keys[party as usize - 1] != me.public
        {
            return Err(Abort::NotApproved);
        }
        if held.is_some() || kem_key(&hash::link_kem_seed(link))[..] != next.link_key(party)[..] {
            return Err(Abort::NotApproved);
        }
        let givers = parties_at(body, 128, &task.committee.parties()).ok_or(Abort::Malformed)?;
        let (from, size) = (129 + givers.len(), 64 * count + ID_SIG_BYTES + parcel_len());
        if body.len() != from + givers.len() * size {
            return Err(Abort::Malformed);
        }
        let (mut parties, mut shares) = (Vec::new(), Vec::new());
        for k in 0..givers.len() {
            if let Some(share) = unwrap(task, count, party, link, givers[k], body, from + k * size) {
                parties.push(givers[k]);
                shares.push(share);
            }
        }
        let f = task.committee.f;
        let (parties, shares) = decode(parties, shares, f, N1).ok_or(Abort::TooFew)?;
        let s1 = combine(&weights(&parties[..f + 1], 0), &shares, N1);
        let sharing = Sharing::made(&digest_at(body, 0), &digest_at(body, 64), old.key.clone());
        let receipt = me.sign_under(STORED, &receipt_statement(&sharing.name, &next.name()), hedge);
        Ok((
            Share {
                sharing,
                committee: next.name(),
                party,
                form: task.form,
                s1,
                link: Box::new(Zeroizing::new(*link)),
            },
            receipt,
        ))
    })
}

/// Whether each giver signed its count digests, which start at place from.
fn all_gave(task: &Task, proof: &[u8], givers: &[u32], from: usize, count: usize) -> bool {
    let mut ok = true;
    for k in 0..givers.len() {
        if !gave(task, givers[k], proof, from + k * (64 * count + ID_SIG_BYTES), count) {
            ok = false;
        }
    }
    ok
}

/// Whether the proof shows the move of this task. It holds the batch, its view, f + 1 givers with their signed digests,
/// and the receipts of all parties of the next committee in the order of their numbers. A caller with no share of the
/// old sharing tests a proof by this call. Strangers can prove a move between records of their own, so the caller
/// first finds in the task a record that it knows. Sharing::made gives the new name from the batch and the view.
pub fn moved(task: &Task, proof: &[u8]) -> bool {
    let Some(next) = &task.target else { return false };
    let Some(old) = &task.sharing else { return false };
    if !task.valid() {
        return false;
    }
    let Some(givers) = parties_at(proof, 128, &task.committee.parties()) else { return false };
    let (from, count) = (129 + givers.len(), next.keys.len());
    let receipts = from + givers.len() * (64 * count + ID_SIG_BYTES);
    if givers.len() != task.committee.f + 1 || proof.len() != receipts + count * ID_SIG_BYTES {
        return false;
    }
    let made = Sharing::made(&digest_at(proof, 0), &digest_at(proof, 64), old.key.clone()).name;
    next.all_signed(&next.parties(), STORED, &receipt_statement(&made, &next.name()), proof, receipts)
        && all_gave(task, proof, &givers, from, count)
}

/// Whether this old share may be erased. It is the share that the task moves, and the proof shows the move.
pub fn may_erase(share: &Share, task: &Task, proof: &[u8]) -> bool {
    let Some(old) = &task.sharing else { return false };
    if share.sharing.name != old.name || share.committee != task.committee.name() {
        return false;
    }
    moved(task, proof)
}

/// Whether label a is below label b, as numbers with the first byte highest.
fn before(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let (mut decided, mut less) = (false, false);
    for i in 0..32 {
        if !decided && a[i] != b[i] {
            decided = true;
            less = a[i] < b[i];
        }
    }
    less
}

/// Whether a share under an abandoned name may be erased. Its record took the key from the same sharing and record as
/// the task does, under an earlier label, and the proof (see moved) shows that all parties of the task's next
/// committee hold another name.
pub fn may_erase_abandoned(share: &Share, record: &Committee, task: &Task, proof: &[u8]) -> bool {
    let Some(old) = &task.sharing else { return false };
    let Some(next) = &task.target else { return false };
    if !record.valid() || share.committee != record.name() || record.origin != old.name {
        return false;
    }
    if record.parent != next.parent || !before(&record.label, &next.label) {
        return false;
    }
    moved(task, proof)
}
