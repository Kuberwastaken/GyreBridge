//! Unmodified ML-DSA from three public crates: `ml-dsa`, `fips204` and `aws-lc-rs`.
//!
//! The length of the public key selects the parameter set.
use fips204::traits::{SerDes, Verifier};
use ml_dsa::{MlDsa44, MlDsa65, MlDsa87, MlDsaParams};

/// A parameter set of FIPS 204.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Set {
    /// ML-DSA-44.
    MlDsa44,
    /// ML-DSA-65.
    MlDsa65,
    /// ML-DSA-87.
    MlDsa87,
}

impl Set {
    /// The set whose public keys have this length.
    pub fn of_key(pk: &[u8]) -> Option<Set> {
        match pk.len() {
            1312 => Some(Set::MlDsa44),
            1952 => Some(Set::MlDsa65),
            2592 => Some(Set::MlDsa87),
            _ => None,
        }
    }
}

fn by_ml_dsa<P: MlDsaParams>(pk: &[u8], ctx: &[u8], message: &[u8], sig: &[u8]) -> bool {
    let (Ok(pk), Ok(sig)) = (pk.try_into(), ml_dsa::Signature::<P>::try_from(sig)) else {
        return false;
    };
    ml_dsa::VerifyingKey::<P>::decode(pk).verify_with_context(message, ctx, &sig)
}

/// The verdict of the crate `ml-dsa`.
pub fn ml_dsa(pk: &[u8], ctx: &[u8], message: &[u8], sig: &[u8]) -> bool {
    match Set::of_key(pk) {
        Some(Set::MlDsa44) => by_ml_dsa::<MlDsa44>(pk, ctx, message, sig),
        Some(Set::MlDsa65) => by_ml_dsa::<MlDsa65>(pk, ctx, message, sig),
        Some(Set::MlDsa87) => by_ml_dsa::<MlDsa87>(pk, ctx, message, sig),
        None => false,
    }
}

/// The verdict of the crate `fips204`.
pub fn fips204(pk: &[u8], ctx: &[u8], message: &[u8], sig: &[u8]) -> bool {
    macro_rules! under {
        ($set:ident) => {{
            let (Ok(pk), Ok(sig)) = (pk.try_into(), sig.try_into()) else {
                return false;
            };
            fips204::$set::PublicKey::try_from_bytes(pk).is_ok_and(|pk| pk.verify(message, &sig, ctx))
        }};
    }
    match Set::of_key(pk) {
        Some(Set::MlDsa44) => under!(ml_dsa_44),
        Some(Set::MlDsa65) => under!(ml_dsa_65),
        Some(Set::MlDsa87) => under!(ml_dsa_87),
        None => false,
    }
}

/// The verdict of the crate `aws-lc-rs`, whose interface takes the empty context alone.
pub fn aws_lc(pk: &[u8], message: &[u8], sig: &[u8]) -> bool {
    use aws_lc_rs::signature::{ML_DSA_44, ML_DSA_65, ML_DSA_87, UnparsedPublicKey};
    let (algorithm, arc) = match Set::of_key(pk) {
        Some(Set::MlDsa44) => (&ML_DSA_44, 17),
        Some(Set::MlDsa65) => (&ML_DSA_65, 18),
        Some(Set::MlDsa87) => (&ML_DSA_87, 19),
        None => return false,
    };
    // The key goes in as a SubjectPublicKeyInfo.
    let ([a, b], [c, d]) = ((pk.len() as u16 + 18).to_be_bytes(), (pk.len() as u16 + 1).to_be_bytes());
    let head = [0x30, 0x82, a, b, 0x30, 11, 6, 9, 0x60, 0x86, 0x48, 1, 0x65, 3, 4, 3, arc, 3, 0x82, c, d, 0];
    UnparsedPublicKey::new(algorithm, [&head[..], pk].concat()).verify(message, sig).is_ok()
}

/// The verdict of each verifier that takes this context, by name.
pub fn verdicts(pk: &[u8], ctx: &[u8], message: &[u8], sig: &[u8]) -> Vec<(&'static str, bool)> {
    ct::open_slice(pk);
    ct::open_slice(sig);
    let mut all =
        vec![("ml-dsa", ml_dsa(pk, ctx, message, sig)), ("fips204", fips204(pk, ctx, message, sig))];
    if ctx.is_empty() {
        all.push(("aws-lc-rs", aws_lc(pk, message, sig)));
    }
    all
}

/// Whether every verifier accepts.
pub fn verifies(pk: &[u8], ctx: &[u8], message: &[u8], sig: &[u8]) -> bool {
    verdicts(pk, ctx, message, sig).iter().all(|v| v.1)
}

/// Panics unless every verifier accepts.
#[track_caller]
pub fn assert_verifies(pk: &[u8], ctx: &[u8], message: &[u8], sig: &[u8]) {
    let all = verdicts(pk, ctx, message, sig);
    assert!(all.iter().all(|v| v.1), "a stock verifier refused the signature: {all:?}");
}

/// Panics unless every verifier refuses.
#[track_caller]
pub fn assert_refused(pk: &[u8], ctx: &[u8], message: &[u8], sig: &[u8]) {
    let all = verdicts(pk, ctx, message, sig);
    assert!(all.iter().all(|v| !v.1), "a stock verifier accepted the signature: {all:?}");
}

/// A signature that needs no secret and passes under a key whose t1 has only the bytes 0 or only the bytes 255: z is
/// zero, there is no hint, and the commitment has no high bits.
pub fn blank_signature(pk: &[u8], ctx: &[u8], message: &[u8]) -> Vec<u8> {
    use shake::{ExtendableOutput, Shake256, Update, XofReader};
    let hash = |parts: &[&[u8]], len| {
        let (mut x, mut out) = (Shake256::default(), vec![0; len]);
        parts.iter().for_each(|part| x.update(part));
        x.finalize_xof().read(&mut out);
        out
    };
    // Bytes of c_tilde, of w1 and of the hint, and packed zeros of z with their count.
    let (c, w1, hint, z, times): (_, _, _, &[u8], _) = match Set::of_key(pk).expect("the length of a key") {
        Set::MlDsa44 => (32, 768, 84, &[0, 0, 2, 0, 8, 0, 32, 0, 128], 256),
        Set::MlDsa65 => (48, 768, 61, &[0, 0, 8, 0, 128], 640),
        Set::MlDsa87 => (64, 1024, 83, &[0, 0, 8, 0, 128], 896),
    };
    let mu = hash(&[&hash(&[pk], 64), &[0, ctx.len() as u8], ctx, message], 64);
    [hash(&[&mu, &vec![0; w1]], c), z.repeat(times), vec![0; hint]].concat()
}

/// A single signer from the crate `ml-dsa`, for tests that need ordinary keys and signatures.
pub struct Signer(Keys);

enum Keys {
    MlDsa44(Box<ml_dsa::SigningKey<MlDsa44>>),
    MlDsa65(Box<ml_dsa::SigningKey<MlDsa65>>),
    MlDsa87(Box<ml_dsa::SigningKey<MlDsa87>>),
}

macro_rules! with_key {
    ($keys:expr, $key:ident => $body:expr) => {
        match $keys {
            Keys::MlDsa44($key) => $body,
            Keys::MlDsa65($key) => $body,
            Keys::MlDsa87($key) => $body,
        }
    };
}

impl Signer {
    /// ML-DSA.KeyGen on this seed. The crate is no subject of `ct.sh`, so its copy of the seed is opened.
    pub fn from_seed(set: Set, seed: &[u8; 32]) -> Signer {
        let seed = ct::open(*seed).into();
        Signer(match set {
            Set::MlDsa44 => Keys::MlDsa44(Box::new(ml_dsa::SigningKey::from_seed(&seed))),
            Set::MlDsa65 => Keys::MlDsa65(Box::new(ml_dsa::SigningKey::from_seed(&seed))),
            Set::MlDsa87 => Keys::MlDsa87(Box::new(ml_dsa::SigningKey::from_seed(&seed))),
        })
    }

    /// The encoded public key.
    pub fn public_key(&self) -> Vec<u8> {
        with_key!(&self.0, key => key.expanded_key().verifying_key().encode().to_vec())
    }

    /// The deterministic variant of ML-DSA.Sign. It panics on a context above 255 bytes.
    pub fn sign(&self, ctx: &[u8], message: &[u8]) -> Vec<u8> {
        with_key!(&self.0, key => {
            let sig = key.expanded_key().sign_deterministic(message, ctx);
            sig.expect("a context of at most 255 bytes").encode().to_vec()
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_verifier_accepts_a_signature_and_refuses_each_change() {
        for set in [Set::MlDsa44, Set::MlDsa65, Set::MlDsa87] {
            for ctx in [&b""[..], b"context"] {
                let signer = Signer::from_seed(set, &[7; 32]);
                let (pk, sig) = (signer.public_key(), signer.sign(ctx, b"message"));
                assert_eq!(Set::of_key(&pk), Some(set));
                assert_eq!(verdicts(&pk, ctx, b"message", &sig).len(), if ctx.is_empty() { 3 } else { 2 });
                assert_verifies(&pk, ctx, b"message", &sig);
                assert_refused(&pk, ctx, b"massage", &sig);
                assert_refused(&pk, b"other", b"message", &sig);
                assert_refused(&pk, ctx, b"message", &sig[1..]);
                assert_refused(&pk[1..], ctx, b"message", &sig);
                let mut changed = sig.clone();
                changed[100] ^= 1;
                assert_refused(&pk, ctx, b"message", &changed);
                assert!(!verifies(&Signer::from_seed(set, &[8; 32]).public_key(), ctx, b"message", &sig));
            }
        }
    }

    #[test]
    #[should_panic(expected = "refused")]
    fn assert_verifies_panics_on_a_wrong_signature() {
        let signer = Signer::from_seed(Set::MlDsa65, &[7; 32]);
        assert_verifies(&signer.public_key(), b"", b"one", &signer.sign(b"", b"two"));
    }

    #[test]
    #[should_panic(expected = "accepted")]
    fn assert_refused_panics_on_a_right_signature() {
        let signer = Signer::from_seed(Set::MlDsa65, &[7; 32]);
        assert_refused(&signer.public_key(), b"", b"one", &signer.sign(b"", b"one"));
    }
}
