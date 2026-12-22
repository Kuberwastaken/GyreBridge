//! ML-KEM-768 and ML-KEM-1024 (FIPS 203) on bytes, over the crate `ml-kem`. All randomness comes in as
//! seeds. A call returns None on an input that fails the checks of FIPS 203, section 7, and on an encapsulation
//! key with a block of zeros.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

use alloc::vec::Vec;
#[allow(deprecated)]
use ml_kem::ExpandedKeyEncoding;
use ml_kem::{Decapsulate, KeyExport};
use zeroize::{Zeroize, Zeroizing};

/// A parameter set of FIPS 203.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Set {
    /// ML-KEM-768.
    MlKem768,
    /// ML-KEM-1024.
    MlKem1024,
}

impl Set {
    /// The length of an encapsulation key.
    pub const fn key_bytes(self) -> usize {
        match self {
            Set::MlKem768 => 1184,
            Set::MlKem1024 => 1568,
        }
    }

    /// The length of a ciphertext.
    pub const fn ciphertext_bytes(self) -> usize {
        match self {
            Set::MlKem768 => 1088,
            Set::MlKem1024 => 1568,
        }
    }

    /// The length of an expanded decapsulation key.
    pub const fn expanded_bytes(self) -> usize {
        match self {
            Set::MlKem768 => 2400,
            Set::MlKem1024 => 3168,
        }
    }
}

/// A shared secret, wiped on drop.
pub type Secret = Zeroizing<[u8; 32]>;

/// Runs the body with a name bound to the module of the parameter set.
macro_rules! under {
    ($set:expr, $module:ident => $body:expr) => {
        match $set {
            Set::MlKem768 => {
                use ml_kem::ml_kem_768 as $module;
                $body
            }
            Set::MlKem1024 => {
                use ml_kem::ml_kem_1024 as $module;
                $body
            }
        }
    };
}

/// The depth of stack that a call of `ml-kem` may use. A build with no optimization has larger frames.
const STACK: usize = if cfg!(debug_assertions) { 160 << 10 } else { 96 << 10 };

/// The keys of `ml-kem` clear themselves under its feature zeroize alone.
const _: fn() = || {
    fn clears<T: zeroize::ZeroizeOnDrop>() {}
    clears::<ml_kem::ml_kem_768::DecapsulationKey>();
    clears::<ml_kem::ml_kem_1024::DecapsulationKey>();
};

fn secret(mut shared: ml_kem::SharedKey) -> Secret {
    let kept = Zeroizing::new(shared.0);
    shared.zeroize();
    kept
}

/// The encapsulation key of ML-KEM.KeyGen_internal (Algorithm 16) on the seed d followed by z.
pub fn public_key(set: Set, seed: &[u8; 64]) -> Vec<u8> {
    ct::wiped!(STACK, {
        let ek = under!(set, m => {
            m::DecapsulationKey::from_seed((*seed).into()).encapsulation_key().to_bytes().to_vec()
        });
        ct::open_slice(&ek);
        ek
    })
}

/// The key of public_key for a lasting seed. If d is all zeros, as from a failed source or a lost file, anyone knows the
/// secret key, so the result is a blank key, which no party takes.
pub fn lasting_key(set: Set, seed: &[u8; 64]) -> Vec<u8> {
    let any = seed[..32].iter().fold(0u8, |any, &byte| any | byte);
    let keep = ct::open(core::hint::black_box((u16::from(any).wrapping_neg() >> 8) as u8));
    public_key(set, seed).iter().map(|&byte| byte & keep).collect()
}

/// The expanded decapsulation key on the same seed: dk_PKE, ek, H(ek) and z.
#[allow(deprecated)]
pub fn expanded_key(set: Set, seed: &[u8; 64]) -> Zeroizing<Vec<u8>> {
    ct::wiped!(STACK, {
        under!(set, m => {
            let mut key = m::DecapsulationKey::from_seed((*seed).into()).to_expanded_bytes();
            let kept = Zeroizing::new(key.to_vec());
            key.zeroize();
            ct::open_slice(&kept[set.key_bytes() - 32..kept.len() - 32]);
            kept
        })
    })
}

/// Whether each block of 32 coefficients of t holds a value other than zero. Anyone reads what is encapsulated to
/// a blank key, and a blank entry or a hole of zeros passes the checks of the standard. A key from key generation
/// has such a block with a chance under 2^-369.
fn filled(ek: &[u8]) -> bool {
    ek[..ek.len().saturating_sub(32)].chunks(48).all(|block| block.iter().any(|&byte| byte != 0))
}

/// The type check and the modulus check on an encapsulation key (section 7.2), and the test for blocks of zeros.
pub fn valid_key(set: Set, ek: &[u8]) -> bool {
    filled(ek) && under!(set, m => ek.try_into().is_ok_and(|ek| m::EncapsulationKey::new(ek).is_ok()))
}

/// ML-KEM.Encaps_internal (Algorithm 17) after the checks of valid_key. The coins must be uniform and used once.
pub fn encapsulate(set: Set, ek: &[u8], coins: &[u8; 32]) -> Option<(Vec<u8>, Secret)> {
    filled(ek).then_some(())?;
    encapsulate_checked(set, ek, coins)
}

/// The same call after the checks of the standard alone, for a caller that has run valid_key on each key it holds.
pub fn encapsulate_checked(set: Set, ek: &[u8], coins: &[u8; 32]) -> Option<(Vec<u8>, Secret)> {
    ct::wiped!(STACK, {
        under!(set, m => {
            let ek = m::EncapsulationKey::new(ek.try_into().ok()?).ok()?;
            let (ciphertext, shared) = ek.encapsulate_deterministic(&(*coins).into());
            ct::open_slice(&ciphertext);
            Some((ciphertext.to_vec(), secret(shared)))
        })
    })
}

/// ML-KEM.Decaps (Algorithm 21) under the key of this seed. A ciphertext of the right length always gives a
/// secret, which is unrelated to the sender's if the ciphertext was altered.
pub fn decapsulate(set: Set, seed: &[u8; 64], ciphertext: &[u8]) -> Option<Secret> {
    ct::wiped!(STACK, {
        under!(set, m => {
            let ciphertext = ciphertext.try_into().ok()?;
            Some(secret(m::DecapsulationKey::from_seed((*seed).into()).decapsulate(ciphertext)))
        })
    })
}

/// ML-KEM.Decaps under an expanded key, after the checks on its length and hash (section 7.3) and the
/// modulus check on the encapsulation key inside it.
#[allow(deprecated)]
pub fn decapsulate_expanded(set: Set, dk: &[u8], ciphertext: &[u8]) -> Option<Secret> {
    ct::wiped!(STACK, {
        under!(set, m => {
            let dk = m::DecapsulationKey::from_expanded(dk.try_into().ok()?).ok()?;
            Some(secret(dk.decapsulate(ciphertext.try_into().ok()?)))
        })
    })
}
