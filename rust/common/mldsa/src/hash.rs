//! The hashes that bind a signature to the key, the message and the commitment.
use crate::encode::pack;
use crate::keccak::Xof;
use crate::params::Set;
use crate::ring::Poly;

/// tr, the hash of a public key.
pub fn tr(pk: &[u8]) -> [u8; 64] {
    Xof::shake256().with(pk).digest64()
}

/// mu for a formatted message M' (Algorithm 7, line 6).
pub fn mu_internal(tr: &[u8; 64], formatted: &[u8]) -> [u8; 64] {
    Xof::shake256().with(tr).with(formatted).digest64()
}

/// mu for a message under a context (Algorithms 2 and 3), or None for a context above 255 bytes.
pub fn mu(tr: &[u8; 64], ctx: &[u8], message: &[u8]) -> Option<[u8; 64]> {
    if ctx.len() > 255 {
        return None;
    }
    Some(Xof::shake256().with(tr).with(&[0, ctx.len() as u8]).with(ctx).with(message).digest64())
}

/// mu for the digest of a message (Algorithms 4 and 5), or None for a context above 255 bytes. The caller gives the
/// digest under a function of at least lambda bits of strength, and that function's identifier in DER, which
/// starts with 06 09. Neither is tested here.
pub fn mu_hashed(tr: &[u8; 64], ctx: &[u8], oid: &[u8; 11], digest: &[u8]) -> Option<[u8; 64]> {
    if ctx.len() > 255 {
        return None;
    }
    Some(Xof::shake256().with(tr).with(&[1, ctx.len() as u8]).with(ctx).with(oid).with(digest).digest64())
}

/// The commitment hash H(mu || w1Encode(w1)) in the first lambda / 4 bytes, with zeros after them. Each value of w1
/// must lie below the number of cells, which a caller tests on values from other parties.
pub fn commitment_hash(set: Set, mu: &[u8; 64], w1: &[Poly]) -> [u8; 64] {
    let p = set.params();
    let mut xof = Xof::shake256().with(mu);
    let mut row = [0u8; 192];
    for r in 0..p.k {
        pack(&w1[r], p.w_bits, &mut row, 0);
        xof.absorb(&row[..32 * p.w_bits as usize]);
    }
    let mut c_tilde = [0; 64];
    let mut stream = xof.finish();
    stream.squeeze(&mut c_tilde[..p.hash]);
    c_tilde
}
