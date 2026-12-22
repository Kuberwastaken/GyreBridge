//! ML-KEM-1024, on bytes.
use alloc::vec::Vec;
use kem::Set;
use zeroize::Zeroizing;

/// Bytes of an encapsulation key, and of a ciphertext.
pub const KEM_BYTES: usize = 1568;

/// The encapsulation key of a seed.
pub fn kem_key(seed: &[u8; 64]) -> Vec<u8> {
    kem::public_key(Set::MlKem1024, seed)
}

/// Whether the bytes are an encapsulation key that is not blank.
pub fn valid_key(key: &[u8]) -> bool {
    kem::valid_key(Set::MlKem1024, key)
}

/// A ciphertext and its secret, or None for an invalid key.
pub fn encapsulate(key: &[u8], coins: &[u8; 32]) -> Option<(Vec<u8>, Zeroizing<[u8; 32]>)> {
    kem::encapsulate(Set::MlKem1024, key, coins)
}

/// The secret of a ciphertext, or None for another length.
pub fn decapsulate(seed: &[u8; 64], ciphertext: &[u8]) -> Option<Zeroizing<[u8; 32]>> {
    kem::decapsulate(Set::MlKem1024, seed, ciphertext)
}
