//! A test on public keys that a list names. It is no part of FIPS 204, and no verifier of this crate calls it.
//! Its functions are inlined, so that the machine code of the other modules stays as it is.
use crate::encode::unpack;
use crate::params::Set;
use crate::ring::Poly;

/// The most coefficients of t1 that may be 0 or 1023.
const MOST: u32 = 96;

/// The number of coefficients that are 0 or 1023.
#[inline]
fn ends(row: &Poly) -> u32 {
    let mut n = 0;
    for j in 0..256 {
        if row[j] == 0 || row[j] == 1023 {
            n += 1;
        }
    }
    n
}

/// Whether pk has the length of the set and at most 96 coefficients of t1 are 0 or 1023. Since 2^13 * 1023 = q - 1,
/// anyone signs under a key whose bytes are all 0 or all 255, as a blank or erased entry has them. The test also
/// refuses a hole of 123 such bytes in t1, and a key from key generation with a chance under 2^-83 (2^-413 where t is
/// uniform). It does not show that the secret key is unknown to others. For public data.
#[inline]
#[must_use]
pub fn filled(set: Set, pk: &[u8]) -> bool {
    if pk.len() != set.pk_len() {
        return false;
    }
    let mut n = 0;
    for r in 0..set.params().k {
        n += ends(&unpack(pk, 32 + 320 * r, 10));
    }
    n <= MOST
}
