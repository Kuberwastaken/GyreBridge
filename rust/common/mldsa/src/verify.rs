//! Verification, and the assembly of a signature from a public response. These calls branch on their inputs. The
//! verifiers overwrite what they form from the message and the signature (section 3.6.3).
use crate::encode::{pk_decode, sig_decode, sig_encode};
use crate::hash;
use crate::params::{MAX_K, MAX_L, Set};
use crate::ring::{Matrix, Poly, Q, intt, ntt, sub_product, vector_norm, vector_ntt};
use crate::round::{Hint, differences, high_bits, use_hints};
use crate::sample::{challenge, try_challenge, try_expand_a};

/// The bytes of stack that a verifier overwrites under an expanded key.
#[cfg(not(lean))]
const STACK: usize = 48 * 1024;

/// The same where its frame holds the key. The expansion goes deeper, on the public key alone.
#[cfg(not(lean))]
const STACK_WITH_KEY: usize = 192 * 1024;

/// A public key with its matrix expanded.
#[derive(Clone)]
pub struct PublicKey {
    /// The parameter set.
    pub set: Set,
    /// The matrix A.
    pub a: Matrix,
    /// The transform of 2^13 t1.
    pub t1_hat: [Poly; MAX_K],
    /// The hash of the encoded key.
    pub tr: [u8; 64],
}

fn shift_up(t: &mut Poly) {
    for j in 0..256 {
        t[j] *= 8192;
    }
}

fn equal(a: &[u8], b: &[u8; 64], n: usize) -> bool {
    let mut same = true;
    for i in 0..n {
        if a[i] != b[i] {
            same = false;
        }
    }
    same
}

fn equal_poly(a: &Poly, b: &Poly) -> bool {
    let mut same = true;
    for j in 0..256 {
        if a[j] != b[j] {
            same = false;
        }
    }
    same
}

/// Whether each word of the first n elements of v is below q, as values from other parties must be. For public data.
pub fn reduced(v: &[Poly], n: usize) -> bool {
    let mut below = true;
    for i in 0..n {
        for j in 0..256 {
            if v[i][j] >= Q {
                below = false;
            }
        }
    }
    below
}

impl PublicKey {
    /// Decodes and expands a key, or gives None for another length or if ExpandA passes its bound.
    pub fn expand(set: Set, pk: &[u8]) -> Option<PublicKey> {
        if pk.len() != set.pk_len() {
            return None;
        }
        let k = set.params().k;
        let mut t = [[0; 256]; MAX_K];
        let rho = pk_decode(set, pk, &mut t);
        for r in 0..k {
            shift_up(&mut t[r]);
        }
        vector_ntt(&mut t, k);
        let (a, good) = try_expand_a(set, &rho);
        if !good {
            return None;
        }
        Some(PublicKey { set, a, t1_hat: t, tr: hash::tr(pk) })
    }

    /// The key pk on a matrix and a hash tr that the caller has formed. It calls no hash, and gives None if a length
    /// or the shape of the matrix is not that of the set.
    pub fn with_matrix(set: Set, pk: &[u8], a: &Matrix, tr: &[u8; 64]) -> Option<PublicKey> {
        let p = set.params();
        if pk.len() != set.pk_len() || a.k != p.k || a.l != p.l {
            return None;
        }
        let mut t = [[0; 256]; MAX_K];
        pk_decode(set, pk, &mut t);
        for r in 0..p.k {
            shift_up(&mut t[r]);
        }
        vector_ntt(&mut t, p.k);
        Some(PublicKey { set, a: a.clone(), t1_hat: t, tr: *tr })
    }

    /// The verifier's estimate of the commitment, A z - c 2^13 t1 (Algorithm 8, line 9). c_tilde holds at least
    /// lambda / 4 bytes.
    pub fn estimate(&self, c_tilde: &[u8], z: &[Poly], w: &mut [Poly]) {
        self.estimate_for(&challenge(self.set, c_tilde), z, w);
    }

    /// The same estimate for a challenge polynomial c.
    pub fn estimate_for(&self, c: &Poly, z: &[Poly], w: &mut [Poly]) {
        let p = self.set.params();
        let mut c = *c;
        ntt(&mut c);
        let mut hat = [[0; 256]; MAX_L];
        for s in 0..p.l {
            hat[s] = z[s];
        }
        vector_ntt(&mut hat, p.l);
        self.a.times_ntt(&hat, w);
        for r in 0..p.k {
            sub_product(&mut w[r], &c, &self.t1_hat[r]);
            intt(&mut w[r]);
        }
    }

    /// The high bits w1 that the verifier recomputes from a decoded signature (Algorithm 8, line 10). c_tilde holds at
    /// least lambda / 4 bytes.
    pub fn recompute(&self, c_tilde: &[u8], z: &[Poly], h: &[Hint], w1: &mut [Poly]) {
        self.recompute_for(&challenge(self.set, c_tilde), z, h, w1);
    }

    /// The same high bits for a challenge polynomial c.
    pub fn recompute_for(&self, c: &Poly, z: &[Poly], h: &[Hint], w1: &mut [Poly]) {
        self.estimate_for(c, z, w1);
        for r in 0..self.set.params().k {
            w1[r] = use_hints(self.set, &h[r], &w1[r]);
        }
    }

    /// The norm test and the hash test on a decoded signature (Algorithm 8, lines 8 to 13).
    fn check(&self, mu: &[u8; 64], c_tilde: &[u8], z: &[Poly], h: &[Hint]) -> bool {
        let p = self.set.params();
        let mut w1 = [[0; 256]; MAX_K];
        let (c, whole) = try_challenge(self.set, c_tilde);
        self.recompute_for(&c, z, h, &mut w1);
        let again = hash::commitment_hash(self.set, mu, &w1);
        whole && vector_norm(z, p.l) < p.gamma1 - p.beta && equal(c_tilde, &again, p.hash)
    }

    /// Verify_internal (Algorithm 8) on a given mu.
    #[must_use]
    pub fn verify_mu(&self, mu: &[u8; 64], sig: &[u8]) -> bool {
        ct::wiped!(STACK, {
            let mut z = [[0; 256]; MAX_L];
            let mut h = [[false; 256]; MAX_K];
            sig_decode(self.set, sig, &mut z, &mut h) && self.check(mu, sig, &z, &h)
        })
    }

    /// ML-DSA.Verify (Algorithm 3) under this key.
    #[must_use]
    pub fn verify(&self, ctx: &[u8], message: &[u8], sig: &[u8]) -> bool {
        ct::wiped!(4096, {
            match hash::mu(&self.tr, ctx, message) {
                Some(mu) => self.verify_mu(&mu, sig),
                None => false,
            }
        })
    }

    /// Finds the hint that leads the verifier from the response z to the high bits w1, and encodes the signature.
    /// It gives false, and writes nothing, on a wrong length, a word of z that is not below q, a z that is too long, or
    /// if no hint of at most omega ones reaches w1. If c_tilde is the commitment hash of mu and w1, a signature that it
    /// writes verifies on mu.
    #[must_use]
    pub fn assemble(&self, c_tilde: &[u8], z: &[Poly], w1: &[Poly], sig: &mut [u8]) -> bool {
        if c_tilde.len() < self.set.params().hash {
            return false;
        }
        let (c, whole) = try_challenge(self.set, c_tilde);
        whole && self.assemble_for(&c, c_tilde, z, w1, sig)
    }

    /// The same step for the challenge polynomial c of c_tilde. It calls no hash.
    #[must_use]
    pub fn assemble_for(&self, c: &Poly, c_tilde: &[u8], z: &[Poly], w1: &[Poly], sig: &mut [u8]) -> bool {
        let p = self.set.params();
        if z.len() < p.l || w1.len() < p.k || !reduced(z, p.l) {
            return false;
        }
        let mut w = [[0; 256]; MAX_K];
        self.estimate_for(c, z, &mut w);
        let mut h = [[false; 256]; MAX_K];
        let mut reached = true;
        for r in 0..p.k {
            h[r] = differences(&high_bits(self.set, &w[r]), &w1[r]);
            if !equal_poly(&use_hints(self.set, &h[r], &w[r]), &w1[r]) {
                reached = false;
            }
        }
        reached && vector_norm(z, p.l) < p.gamma1 - p.beta && sig_encode(self.set, c_tilde, z, &h, sig)
    }
}

/// Decodes the signature before it expands the key, so that a malformed one costs little.
fn verify_parts(set: Set, pk: &[u8], a: &[u8], b: &[u8], c: &[u8], d: &[u8], sig: &[u8]) -> bool {
    ct::wiped!(STACK_WITH_KEY, {
        let mut z = [[0; 256]; MAX_L];
        let mut h = [[false; 256]; MAX_K];
        if !sig_decode(set, sig, &mut z, &mut h) {
            return false;
        }
        match PublicKey::expand(set, pk) {
            Some(key) => {
                let mu =
                    crate::keccak::Xof::shake256().with(&key.tr).with(a).with(b).with(c).with(d).digest64();
                key.check(&mu, sig, &z, &h)
            }
            None => false,
        }
    })
}

/// ML-DSA.Verify (Algorithm 3). A key or signature of another length, or a context above 255 bytes, gives false.
#[must_use]
pub fn verify(set: Set, pk: &[u8], ctx: &[u8], message: &[u8], sig: &[u8]) -> bool {
    ctx.len() <= 255 && verify_parts(set, pk, &[0, ctx.len() as u8], ctx, &[], message, sig)
}

/// HashML-DSA.Verify (Algorithm 5), after the hash of the message. See [hash::mu_hashed] for the caller's duties.
#[must_use]
pub fn verify_hashed(set: Set, pk: &[u8], ctx: &[u8], oid: &[u8; 11], digest: &[u8], sig: &[u8]) -> bool {
    ctx.len() <= 255 && verify_parts(set, pk, &[1, ctx.len() as u8], ctx, oid, digest, sig)
}

/// ML-DSA.Verify_internal (Algorithm 8) on a formatted message M'.
#[must_use]
pub fn verify_internal(set: Set, pk: &[u8], formatted: &[u8], sig: &[u8]) -> bool {
    verify_parts(set, pk, &[], &[], &[], formatted, sig)
}
