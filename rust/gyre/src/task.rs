//! Committees, tasks, stored shares and identity keys.
use crate::check::CHECK_VALUES;
use crate::circuit::{Form, KEY_VALUES, N1, N2, attempt_values};
use crate::ext::{KEM_BYTES, valid_key};
use crate::field::Shares;
use crate::finish::Key;
use crate::hash::{Digest, Seed, digest, link_seed, sign_coins, view};
use crate::message::*;
use crate::transport::{LINK_BYTES, link_statement};
use crate::wire::{
    digest_at, numbers, pack, packed, packed_len, parties_at, put_unsigned, same, seed_at, unpack,
};
use alloc::boxed::Box;
use alloc::vec::Vec;
use mldsa::Set;
use zeroize::Zeroize;

/// The bytes of stack that a call wipes below its own frame.
#[cfg(not(debug_assertions))]
pub(crate) const STACK: usize = 320 * 1024;
/// A build with no optimization has larger frames.
#[cfg(debug_assertions)]
pub(crate) const STACK: usize = 832 * 1024;
/// Bytes of an identity key and of its signatures (ML-DSA-87).
pub const ID_BYTES: usize = 2592;
/// See [ID_BYTES].
pub const ID_SIG_BYTES: usize = 4627;

/// The record of N parties. Parties go by their numbers 1 to N, which are also their points. f may be corrupt, and T must approve.
#[derive(Clone)]
pub struct Committee {
    /// The bound on corrupt parties.
    pub f: usize,
    /// The threshold.
    pub t: usize,
    /// A label that the callers choose and never use again. Labels of records with one origin rise.
    pub label: [u8; 32],
    /// The name of the sharing from which this committee takes its shares, or zeros if it makes a key.
    pub origin: Digest,
    /// The name of the record that holds that sharing, or zeros.
    pub parent: Digest,
    /// The identity keys.
    pub keys: Vec<Vec<u8>>,
    /// The signed link keys (see transport::link_record).
    pub links: Vec<Vec<u8>>,
}

impl Committee {
    /// Whether party i has keys of the right form, and signed its link key for this purpose.
    fn entry_holds(&self, purpose: &Digest, i: usize) -> bool {
        if self.keys[i].len() != ID_BYTES || self.links[i].len() != LINK_BYTES {
            return false;
        }
        let key = self.link_key(i as u32 + 1);
        valid_key(key)
            && self.signed(i as u32 + 1, LINK, &link_statement(purpose, key), &self.links[i][KEM_BYTES..])
    }

    /// Whether two entries of full length hold one link key.
    fn same_link(&self, i: usize, j: usize) -> bool {
        if self.links[i].len() != LINK_BYTES || self.links[j].len() != LINK_BYTES {
            return false;
        }
        self.links[i][..KEM_BYTES] == self.links[j][..KEM_BYTES]
    }

    /// Whether 1 <= f and 2f + 1 <= T <= N <= 128.
    fn in_range(&self) -> bool {
        let n = self.keys.len();
        self.f >= 1 && self.f <= 64 && 2 * self.f < self.t && self.t <= n && n <= 128
    }

    /// Whether the counts are in range, each entry holds and no key comes twice.
    pub fn valid(&self) -> bool {
        let n = self.keys.len();
        if !self.in_range() || self.links.len() != n {
            return false;
        }
        let purpose = self.joined();
        let mut ok = true;
        for i in 0..n {
            if !self.entry_holds(&purpose, i) {
                ok = false;
            }
            for j in 0..i {
                if self.keys[i] == self.keys[j] || self.same_link(i, j) {
                    ok = false;
                }
            }
        }
        ok
    }

    /// Whether the record holds a signed link key of full length for this party.
    fn has_link(&self, party: u32) -> bool {
        let at = party as usize;
        at >= 1 && at <= self.links.len() && self.links[at - 1].len() == LINK_BYTES
    }

    /// The lasting KEM key of a party, or no bytes if the record holds none for it. The empty slice is cut from the
    /// label, in a form that the translation to Lean takes.
    pub fn link_key(&self, party: u32) -> &[u8] {
        if self.has_link(party) { &self.links[party as usize - 1][..KEM_BYTES] } else { &self.label[..0] }
    }

    /// The numbers of all parties.
    pub fn parties(&self) -> Vec<u32> {
        numbers(self.keys.len())
    }

    /// What link keys are signed for: the label, the origin, the parent, f, T and the identity keys. It is None unless
    /// the counts are in range and each key has its length, since else another list can have the same digest. It is
    /// also None if a key is blank, as bytes of 0 or of 255 are, since anyone signs under such a key.
    pub fn purpose(&self) -> Option<Digest> {
        let purpose = self.sized()?;
        let mut ok = true;
        for i in 0..self.keys.len() {
            if !mldsa::listed::filled(Set::MlDsa87, &self.keys[i]) {
                ok = false;
            }
        }
        if ok { Some(purpose) } else { None }
    }

    /// The purpose, if the counts are in range and each key has its length.
    fn sized(&self) -> Option<Digest> {
        let mut ok = self.in_range();
        for i in 0..self.keys.len() {
            if self.keys[i].len() != ID_BYTES {
                ok = false;
            }
        }
        if ok { Some(self.joined()) } else { None }
    }

    /// The purpose, with no test.
    fn joined(&self) -> Digest {
        let mut bytes = self.label.to_vec();
        bytes.extend_from_slice(&self.origin);
        bytes.extend_from_slice(&self.parent);
        bytes.extend_from_slice(&[self.f as u8, self.t as u8, self.keys.len() as u8]);
        for i in 0..self.keys.len() {
            bytes.extend_from_slice(&self.keys[i]);
        }
        digest(OF_PURPOSE, &bytes)
    }

    /// Whether there is one signed link key of full length for each identity key.
    fn linked(&self) -> bool {
        let mut whole = self.links.len() == self.keys.len();
        for k in 0..self.links.len() {
            if self.links[k].len() != LINK_BYTES {
                whole = false;
            }
        }
        whole
    }

    /// The digest of the purpose and the link keys, with no signatures. It is zero unless the counts are in range and
    /// each party has an identity key and a signed link key of full length. It tests no signature, so a caller trusts
    /// and compares the names of valid records alone.
    pub fn name(&self) -> Digest {
        let Some(purpose) = self.sized() else { return [0; 64] };
        if !self.linked() {
            return [0; 64];
        }
        let mut bytes = purpose.to_vec();
        for i in 0..self.keys.len() {
            bytes.extend_from_slice(self.link_key(i as u32 + 1));
        }
        digest(OF_RECORD, &bytes)
    }

    /// Whether the party signed the digest for this purpose.
    pub(crate) fn signed(&self, party: u32, purpose: &[u8], what: &Digest, sig: &[u8]) -> bool {
        mldsa::verify(Set::MlDsa87, &self.keys[party as usize - 1], purpose, what, sig)
    }

    /// Whether these parties signed one digest. Their signatures lie in a row from place at.
    pub(crate) fn all_signed(
        &self,
        parties: &[u32],
        purpose: &[u8],
        what: &Digest,
        bytes: &[u8],
        at: usize,
    ) -> bool {
        let mut ok = true;
        for k in 0..parties.len() {
            if !self.signed(
                parties[k],
                purpose,
                what,
                &bytes[at + k * ID_SIG_BYTES..at + (k + 1) * ID_SIG_BYTES],
            ) {
                ok = false;
            }
        }
        ok
    }
}

/// What a batch is for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// Make a key.
    Keygen,
    /// Prepare attempts and sign.
    Sign,
    /// Move the key to a new sharing.
    Reshare,
}

/// The public part of a stored share: the key, and the name of this sharing of it.
#[derive(Clone)]
pub struct Sharing {
    /// The key.
    pub key: Key,
    /// The name of the sharing.
    pub name: Digest,
}

/// The digest of rho and t.
pub fn key_name(key: &Key) -> Digest {
    let mut bytes = key.rho.to_vec();
    pack(&mut bytes, &key.t, 0, N2);
    digest(OF_KEY, &bytes)
}

impl Sharing {
    /// The sharing that a batch makes, named by the batch, its last view and the key.
    pub fn made(session: &Digest, view: &Digest, key: Key) -> Sharing {
        let mut bytes = session.to_vec();
        bytes.extend_from_slice(view);
        bytes.extend_from_slice(&key_name(&key));
        Sharing { name: digest(OF_SHARING, &bytes), key }
    }

    /// What a member signs for a fresh key: task, key, name. The signature is sent once the share is stored.
    pub fn certificate(&self, task: &Digest) -> Digest {
        let mut bytes = task.to_vec();
        bytes.extend_from_slice(&self.key.encoded);
        bytes.extend_from_slice(&self.name);
        digest(OF_CERTIFICATE, &bytes)
    }
}

/// A task, as each party's caller approves it.
#[derive(Clone)]
pub struct Task {
    /// What is done.
    pub kind: Kind,
    /// Who does it.
    pub committee: Committee,
    /// The sharing that is used, in signing and resharing.
    pub sharing: Option<Sharing>,
    /// The attempts that a full batch prepares (1 to 64), and those that open together (1 to 8), in signing.
    pub attempts: usize,
    /// See attempts.
    pub at_once: usize,
    /// How attempts are masked. Key generation fixes it for the key. Signing and resharing must repeat it.
    pub form: Form,
    /// The next committee, in resharing.
    pub target: Option<Committee>,
}

/// Whether a resharing, and no other task, names a valid next committee.
fn target_fits(target: &Option<Committee>, kind: Kind) -> bool {
    match target {
        Some(next) => {
            if kind == Kind::Reshare {
                next.valid()
            } else {
                false
            }
        }
        None => kind != Kind::Reshare,
    }
}

/// Whether the records name the right source: none in key generation, and the old sharing with its record in a
/// resharing. The committee must be valid.
fn origins_fit(task: &Task) -> bool {
    match (&task.target, &task.sharing) {
        (Some(next), Some(old)) => next.origin == old.name && next.parent == task.committee.name(),
        (None, None) => task.committee.origin == [0; 64] && task.committee.parent == [0; 64],
        _ => true,
    }
}

impl Task {
    /// Whether the fields fit the kind.
    pub fn valid(&self) -> bool {
        let sized = self.attempts >= 1 && self.attempts <= 64 && self.at_once >= 1 && self.at_once <= 8;
        let target = target_fits(&self.target, self.kind);
        let keyed = self.sharing.is_some() == (self.kind != Kind::Keygen);
        self.committee.valid() && target && keyed && origins_fit(self) && (sized || self.kind != Kind::Sign)
    }

    /// The digest of the fields of a valid task. It takes the low byte of each count of attempts, which is the whole
    /// count in signing, where it is read.
    pub fn name(&self) -> Digest {
        let mut bytes =
            alloc::vec![self.kind as u8, self.attempts as u8, self.at_once as u8, self.form as u8];
        bytes.extend_from_slice(&self.committee.name());
        if let Some(sharing) = &self.sharing {
            bytes.extend_from_slice(&sharing.name);
            bytes.extend_from_slice(&key_name(&sharing.key));
        }
        if let Some(next) = &self.target {
            bytes.extend_from_slice(&next.name());
        }
        digest(OF_TASK, &bytes)
    }

    /// The first view of a batch, from the dealers and their headers of size bytes, with no signatures. With a key it also takes in A and t as
    /// this party expanded them, so that a party with a faulty matrix sends noise.
    pub fn first_view(&self, session: &Digest, headers: &[u8], size: usize) -> Digest {
        let mut bytes = Vec::new();
        put_unsigned(&mut bytes, headers, 0, size, size + ID_SIG_BYTES);
        if let Some(sharing) = &self.sharing {
            let mut values = sharing.key.t.clone();
            for r in 0..6 {
                for s in 0..5 {
                    values.extend_from_slice(&sharing.key.stock.a.rows[r][s]);
                }
            }
            bytes.extend_from_slice(&digest(OF_MATRIX, &packed(&values)));
        }
        view(session, TEST, &bytes)
    }

    /// The fresh values that the check takes.
    pub fn check_values(&self) -> usize {
        if self.kind == Kind::Reshare { 0 } else { CHECK_VALUES }
    }

    /// The fresh values that the work takes with all attempts.
    pub fn work_values(&self) -> usize {
        match &self.target {
            Some(next) => next.f * N1,
            None => {
                if self.kind == Kind::Keygen {
                    KEY_VALUES
                } else {
                    self.attempts * attempt_values(self.form)
                }
            }
        }
    }

    /// The rows that each of m listed parties deals. A signing batch shrinks if fewer than m deal. Other tasks are
    /// sized for T dealers.
    pub fn rows(&self, m: usize) -> usize {
        let dealers = if self.kind == Kind::Sign { m } else { self.committee.t };
        (self.work_values() + self.check_values()).div_ceil(dealers - self.committee.f)
    }

    /// The attempts that d dealers of m listed parties give.
    pub fn attempts_with(&self, m: usize, d: usize) -> usize {
        let values = self.rows(m) * (d - self.committee.f);
        if self.kind != Kind::Sign || values < self.check_values() {
            return 0;
        }
        let fit = (values - self.check_values()) / attempt_values(self.form);
        if fit < self.attempts { fit } else { self.attempts }
    }
}

/// Whether f + 1 or more parties of a task of key generation have certified this key. The bytes hold a list of parties
/// and their signatures.
pub fn certified(task: &Task, sharing: &Sharing, bytes: &[u8]) -> bool {
    if !task.valid() || task.kind != Kind::Keygen {
        return false;
    }
    let Some(parties) = parties_at(bytes, 0, &task.committee.parties()) else { return false };
    if parties.len() <= task.committee.f || bytes.len() != 1 + parties.len() * (1 + ID_SIG_BYTES) {
        return false;
    }
    task.committee.all_signed(
        &parties,
        CERTIFICATE,
        &sharing.certificate(&task.name()),
        bytes,
        1 + parties.len(),
    )
}

/// What a party stores for a key.
pub struct Share {
    /// The public part.
    pub sharing: Sharing,
    /// The name of the committee that holds this sharing.
    pub committee: Digest,
    /// The party's number.
    pub party: u32,
    /// The form of masks, which key generation fixes for the life of the key.
    pub form: Form,
    /// The share of s1.
    pub s1: Shares,
    /// The link seed behind the party's entry in the record.
    pub link: Box<zeroize::Zeroizing<[u8; 64]>>,
}

impl Share {
    /// The bytes to store: the fields, and then their digest.
    pub fn to_bytes(&self) -> zeroize::Zeroizing<Vec<u8>> {
        ct::wiped!(STACK, {
            let mut out = Vec::with_capacity(226 + packed_len(N2) + packed_len(N1) + 64);
            out.push(self.party as u8);
            out.extend_from_slice(&self.committee);
            out.extend_from_slice(&self.sharing.name);
            out.extend_from_slice(&self.sharing.key.rho);
            out.extend_from_slice(&self.link[..]);
            out.push(self.form as u8);
            pack(&mut out, &self.sharing.key.t, 0, N2);
            pack(&mut out, &self.s1.0, 0, N1);
            let check = digest(OF_STORED, &out);
            out.extend_from_slice(&check);
            zeroize::Zeroizing::new(out)
        })
    }

    /// Reads stored bytes, and refuses them if they do not end with the digest of their fields. A share that was
    /// overwritten by known values would show the party's points of a nonce.
    pub fn from_bytes(bytes: &[u8]) -> Option<Share> {
        ct::wiped!(STACK, {
            if bytes.len() < 64 {
                return None;
            }
            let end = bytes.len() - 64;
            if !same(&digest(OF_STORED, &bytes[..end]), &digest_at(bytes, end)) {
                return None;
            }
            Share::from_fields(&bytes[..end])
        })
    }

    /// Reads the fields of stored bytes.
    fn from_fields(bytes: &[u8]) -> Option<Share> {
        if bytes.len() != 226 + packed_len(N2) + packed_len(N1) || bytes[225] > 1 {
            return None;
        }
        let key = Key::new(&seed_at(bytes, 129), &unpack(bytes, 226, N2)?)?;
        let s1 = Shares(unpack(bytes, 226 + packed_len(N2), N1)?);
        let link = Box::new(zeroize::Zeroizing::new(digest_at(bytes, 161)));
        let form = if bytes[225] == 0 { Form::Short } else { Form::Wide };
        let sharing = Sharing { key, name: digest_at(bytes, 65) };
        Some(Share { sharing, committee: digest_at(bytes, 1), party: bytes[0] as u32, form, s1, link })
    }
}

/// What a party's store holds under a link seed.
pub enum Held<S> {
    /// No entry. The seed is free.
    Nothing,
    /// A share.
    Whole(S),
    /// Bytes that do not read as a share. The seed is taken, and serves no further call.
    Damaged,
}

impl Held<Share> {
    /// Reads the entry under a link seed, if there is one. An empty entry is damaged.
    pub fn read(stored: Option<&[u8]>) -> Held<Share> {
        match stored {
            Some(bytes) => match Share::from_bytes(bytes) {
                Some(share) => Held::Whole(share),
                None => Held::Damaged,
            },
            None => Held::Nothing,
        }
    }

    /// The form that join, take_share and receive take.
    pub fn as_ref(&self) -> Held<&Share> {
        match self {
            Held::Nothing => Held::Nothing,
            Held::Whole(share) => Held::Whole(share),
            Held::Damaged => Held::Damaged,
        }
    }
}

/// A party's identity key and the key for the coins of its signatures, which come from one seed.
pub struct Identity {
    /// The public key.
    pub public: Vec<u8>,
    secret: Vec<u8>,
    coins: Box<Seed>,
}

impl Drop for Identity {
    fn drop(&mut self) {
        self.secret.zeroize();
        self.coins.zeroize();
    }
}

/// Whether a context starts with gyre/, as those of the protocol's own signatures do.
fn reserved(context: &[u8]) -> bool {
    context.len() >= 5 && context[..5] == LINK[..5]
}

impl Identity {
    /// The identity of a seed of 64 uniform bytes. It fails with chance under 2^-252.
    pub fn new(seed: &[u8; 64]) -> Option<Identity> {
        ct::wiped!(STACK, {
            let mut public = alloc::vec![0; ID_BYTES];
            let mut secret = alloc::vec![0; Set::MlDsa87.sk_len()];
            let made = mldsa::keygen(Set::MlDsa87, &seed_at(seed, 0), &mut public, &mut secret);
            let identity = Identity { public, secret, coins: Box::new(seed_at(seed, 32)) };
            if made { Some(identity) } else { None }
        })
    }

    /// A link seed for a purpose (see Committee::purpose), from 64 fresh bytes that the master seed hedges.
    pub fn link_seed(&self, purpose: &Digest, fresh: &[u8; 64]) -> Box<zeroize::Zeroizing<[u8; 64]>> {
        ct::wiped!(STACK, {
            Box::new(link_seed(&self.coins, &digest(OF_IDENTITY, &self.public), purpose, fresh))
        })
    }

    /// A signature on a digest under a context of the host's own. It gives zeros under a context that starts with
    /// gyre/, where a signature speaks in the protocol, or has over 255 bytes, and if all passes of the signer fail. The
    /// hedge must be fresh for each call, so that no fault meets a second signature with the same coins.
    pub fn sign(&self, context: &[u8], what: &Digest, hedge: &[u8; 64]) -> Vec<u8> {
        if reserved(context) { alloc::vec![0; ID_SIG_BYTES] } else { self.sign_under(context, what, hedge) }
    }

    /// The same under any context, for tests that play a corrupt party.
    #[cfg(feature = "testing")]
    pub fn sign_any(&self, context: &[u8], what: &Digest, hedge: &[u8; 64]) -> Vec<u8> {
        self.sign_under(context, what, hedge)
    }

    /// The same under any context, for the statements of the protocol.
    pub(crate) fn sign_under(&self, purpose: &[u8], what: &Digest, hedge: &[u8; 64]) -> Vec<u8> {
        ct::wiped!(STACK, {
            let mut sig = alloc::vec![0; ID_SIG_BYTES];
            let coins = sign_coins(&self.coins, &digest(OF_IDENTITY, &self.public), hedge, what);
            let _ = mldsa::sign(Set::MlDsa87, &self.secret, purpose, what, &coins, &mut sig);
            sig
        })
    }
}
