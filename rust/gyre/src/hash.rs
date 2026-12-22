//! Every hash of the protocol, each under a label of its own. The proof treats them as random functions, and the
//! keyed ones as hidden while their key is.
use crate::extension::{Ext, read};
use crate::field::Shares;
use mldsa::ring::Q;
use mldsa::{Stream, Xof};
use zeroize::{Zeroize, Zeroizing};

/// A digest.
pub type Digest = [u8; 64];
/// A seed, key or tag.
pub type Seed = [u8; 32];

/// n uniform values mod q, from three bytes each. A refused triple is independent of the values that are kept.
fn values(mut stream: Stream, n: usize) -> Shares {
    let mut out = Shares::with_room(n);
    let mut block = [0u8; 408];
    while out.0.len() < n {
        stream.squeeze(&mut block);
        for i in 0..136 {
            let v =
                block[3 * i] as u32 + 256 * block[3 * i + 1] as u32 + 65536 * (block[3 * i + 2] % 128) as u32;
            if ct::open(v < Q) && out.0.len() < n {
                out.0.push(v);
            }
        }
    }
    block.zeroize();
    out
}

/// The digest of bytes of one kind (see message.rs). They are public, but for those of a stored share.
pub fn digest(kind: u8, bytes: &[u8]) -> Digest {
    Xof::labelled(b"gyre/digest").with(&[kind]).with(bytes).digest64()
}

/// The next view, from the last one, the kind of the message that the member took and what it announced.
pub fn view(last: &Digest, kind: u8, bytes: &[u8]) -> Digest {
    Xof::labelled(b"gyre/view").with(last).with(&[kind]).with(bytes).digest64()
}

/// A challenge in K, from the digest of all that it tests.
pub fn challenge(input: &Digest) -> Ext {
    read(&values(Xof::labelled(b"gyre/challenge").with(input).finish(), 16).0, 0)
}

/// A link seed, from a party's lasting secret, the digest of its identity key, a purpose and fresh bytes.
pub fn link_seed(seed: &Seed, key: &Digest, purpose: &Digest, fresh: &[u8; 64]) -> Zeroizing<[u8; 64]> {
    Zeroizing::new(Xof::labelled(b"gyre/link-seed").with(seed).with(key).with(purpose).with(fresh).digest64())
}

/// The seed of a lasting KEM key, from a link seed.
pub fn link_kem_seed(link: &[u8; 64]) -> Zeroizing<[u8; 64]> {
    Zeroizing::new(Xof::labelled(b"gyre/link-kem-seed").with(link).digest64())
}

/// The coins of the one encapsulation from a link seed to the key with this digest.
pub fn link_coins(link: &[u8; 64], key: &Digest) -> Seed {
    Xof::labelled(b"gyre/link-coins").with(link).with(key).digest32()
}

/// A batch's first seed, from a link seed, fresh bytes and the task.
pub fn batch_seed(link: &[u8; 64], fresh: &[u8; 64], task: &Digest) -> [u8; 64] {
    Xof::labelled(b"gyre/batch-seed").with(link).with(fresh).with(task).digest64()
}

/// The nonce of a hello, from the same inputs.
pub fn nonce(link: &[u8; 64], fresh: &[u8; 64], task: &Digest) -> Digest {
    Xof::labelled(b"gyre/nonce").with(link).with(fresh).with(task).digest64()
}

/// The seed of a batch's spare KEM key, from the same inputs.
pub fn spare_seed(link: &[u8; 64], fresh: &[u8; 64], task: &Digest) -> [u8; 64] {
    Xof::labelled(b"gyre/spare-seed").with(link).with(fresh).with(task).digest64()
}

/// The seed of the bytes that hedge a member's signatures, from the same inputs. It is never disclosed.
pub fn hedge_seed(link: &[u8; 64], fresh: &[u8; 64], task: &Digest) -> [u8; 64] {
    Xof::labelled(b"gyre/hedge-seed").with(link).with(fresh).with(task).digest64()
}

/// The bytes that hedge the signatures of the call with this number.
pub fn hedge(seed: &[u8; 64], count: u64) -> [u8; 64] {
    Xof::labelled(b"gyre/hedge").with(seed).with(&count.to_le_bytes()).digest64()
}

/// The randomness of a signature under the identity key with this digest, hedged by bytes that never repeat.
pub fn sign_coins(seed: &Seed, key: &Digest, hedge: &[u8; 64], signed: &Digest) -> Seed {
    Xof::labelled(b"gyre/sign-coins").with(seed).with(key).with(hedge).with(signed).digest32()
}

/// The seed from which a dealer draws, and which a failed batch discloses.
pub fn session_seed(seed: &[u8; 64], session: &Digest, party: u32) -> Seed {
    Xof::labelled(b"gyre/session-seed").with(seed).with(session).with(&party.to_le_bytes()).digest32()
}

/// A hash that has taken a key, the batch and a pair of parties.
fn paired(label: &[u8], key: &Seed, session: &Digest, from: u32, to: u32) -> Xof {
    Xof::labelled(label).with(key).with(session).with(&from.to_le_bytes()).with(&to.to_le_bytes())
}

/// The key that a dealer draws for a member. It serves this batch and this pair alone.
pub fn dealt_key(seed: &Seed, session: &Digest, from: u32, to: u32) -> Seed {
    paired(b"gyre/dealt-key", seed, session, from, to).digest32()
}

/// The digest that fixes a dealt key.
pub fn key_name(key: &Seed, session: &Digest, from: u32, to: u32) -> Digest {
    paired(b"gyre/key-name", key, session, from, to).digest64()
}

/// The mask on a dealt key, from the secret of a link.
pub fn key_mask(
    secret: &Seed,
    ciphertext: &[u8],
    session: &Digest,
    from: u32,
    to: u32,
    name: &Digest,
) -> Seed {
    paired(b"gyre/key-mask", secret, session, from, to).with(name).with(ciphertext).digest32()
}

/// The same from a secret under a spare key.
pub fn spare_mask(
    secret: &Seed,
    ciphertext: &[u8],
    session: &Digest,
    from: u32,
    to: u32,
    name: &Digest,
) -> Seed {
    paired(b"gyre/spare-mask", secret, session, from, to).with(name).with(ciphertext).digest32()
}

/// The coins of an encapsulation to a spare key.
pub fn spare_coins(seed: &Seed, session: &Digest, from: u32, to: u32) -> Seed {
    paired(b"gyre/spare-coins", seed, session, from, to).digest32()
}

/// The stream that gives or hides a member's points.
pub fn points(key: &Seed, session: &Digest, from: u32, to: u32, n: usize) -> Shares {
    values(paired(b"gyre/points", key, session, from, to).finish(), n)
}

/// One dealt key's half of the key for the pads of a pair.
pub fn pad_half(key: &Seed, session: &Digest, from: u32, to: u32) -> Seed {
    paired(b"gyre/pad-half", key, session, from, to).digest32()
}

/// The key for tags toward the party that dealt this key.
pub fn tag_key(key: &Seed, session: &Digest, from: u32, to: u32) -> Seed {
    paired(b"gyre/tag-key", key, session, from, to).digest32()
}

/// The pads of a pair for one block of a round, under a name that fixes the view and the group.
pub fn pads(
    key: &Seed,
    session: &Digest,
    low: u32,
    high: u32,
    name: &Digest,
    block: u32,
    n: usize,
) -> Shares {
    values(paired(b"gyre/pads", key, session, low, high).with(name).with(&block.to_le_bytes()).finish(), n)
}

/// A tag on a statement.
pub fn tag(key: &Seed, session: &Digest, from: u32, to: u32, statement: &Digest) -> Seed {
    paired(b"gyre/tag", key, session, from, to).with(statement).digest32()
}

/// The stream that hides a share on its way to a newcomer, from the secret of a link.
pub fn give_pad(
    secret: &Seed,
    ciphertext: &[u8],
    session: &Digest,
    view: &Digest,
    from: u32,
    to: u32,
) -> Shares {
    values(paired(b"gyre/give", secret, session, from, to).with(view).with(ciphertext).finish(), 1280)
}
