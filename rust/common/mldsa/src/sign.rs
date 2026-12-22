//! Key generation and signing by one party.
//!
//! Time shows the number of attempts, which of the two groups of tests refused an attempt, and the commitment hash of
//! each attempt (through SampleInBall), and no other function of a secret, in the builds that the README names.
use crate::encode::{SecretParts, hint_weight, pk_encode, sig_encode, sk_decode, sk_encode};
use crate::hash;
use crate::keccak::Xof;
use crate::params::{MAX_K, MAX_L, Set};
use crate::ring::{
    Matrix, Poly, add_assign, hidden, larger, lifted, multiply_out, norm, ntt, signed_norm, sub_assign,
    vector_norm, vector_ntt,
};
use crate::round::{differences, high_bits, low_bits, power2rounds};
use crate::sample::{expand_mask, expand_s, try_challenge, try_expand_a};
use crate::wipe::StackWipe;

/// The attempts after which a signer gives up. Appendix C allows 814 or more, and the counter of nonces has two bytes.
pub const MAX_ATTEMPTS: u32 = 1000;

/// The bytes of stack that key generation, expansion and signing clear after their work.
#[cfg(not(debug_assertions))]
const STACK: usize = 192 * 1024;

/// A build with no optimization has larger frames.
#[cfg(debug_assertions)]
const STACK: usize = 448 * 1024;

/// 1 if x is at least the bound, and else 0, for numbers below 2^31. Two tests join into one branch this way.
#[inline(always)]
fn reaches(x: u32, bound: u32) -> u32 {
    hidden!((bound - 1).wrapping_sub(x) >> 31)
}

/// Encodes the public key of the vector t = A s1 + s2, and writes the low part t0 over t.
pub fn split_public(set: Set, rho: &[u8; 32], t: &mut [Poly], pk: &mut [u8]) {
    let mut t1 = [[0; 256]; MAX_K];
    for r in 0..set.params().k {
        let (high, low) = power2rounds(&t[r]);
        t1[r] = high;
        t[r] = lifted(&low);
    }
    pk_encode(set, rho, &t1, pk);
}

/// ML-DSA.KeyGen_internal (Algorithm 6) on a seed of 32 uniform bytes. It gives false if pk or sk has another
/// length, or with chance under 2^-252, when a sampler passes its bound.
#[must_use]
pub fn keygen(set: Set, seed: &[u8; 32], pk: &mut [u8], sk: &mut [u8]) -> bool {
    let _wipe = StackWipe::<STACK>;
    make_keys(set, seed, pk, sk)
}

#[inline(never)]
fn make_keys(set: Set, seed: &[u8; 32], pk: &mut [u8], sk: &mut [u8]) -> bool {
    let p = set.params();
    if pk.len() != set.pk_len() || sk.len() != set.sk_len() {
        return false;
    }
    let mut s = SecretParts {
        rho: [0; 32],
        key: [0; 32],
        tr: [0; 64],
        s1: [[0; 256]; MAX_L],
        s2: [[0; 256]; MAX_K],
        t0: [[0; 256]; MAX_K],
    };
    let mut rho_secret = [0u8; 64];
    let mut stream = Xof::shake256().with(seed).with(&[p.k as u8, p.l as u8]).finish();
    stream.squeeze(&mut s.rho);
    stream.squeeze(&mut rho_secret);
    stream.squeeze(&mut s.key);
    ct::open_slice(&s.rho);
    let (a, whole) = try_expand_a(set, &s.rho);
    let short = ct::open(expand_s(set, &rho_secret, &mut s.s1, &mut s.s2));
    if !whole || !short {
        return false;
    }
    a.times(&s.s1, &mut s.t0);
    for r in 0..p.k {
        add_assign(&mut s.t0[r], &s.s2[r]);
    }
    split_public(set, &s.rho, &mut s.t0, pk);
    ct::open_slice(pk);
    s.tr = hash::tr(pk);
    sk_encode(set, &s, sk);
    true
}

/// A secret key with its matrix expanded and its vectors transformed.
pub struct SigningKey {
    set: Set,
    a: Matrix,
    parts: SecretParts,
}

impl SigningKey {
    /// Decodes and expands a key, or gives None for another length or if ExpandA passes its bound.
    pub fn expand(set: Set, sk: &[u8]) -> Option<SigningKey> {
        let _wipe = StackWipe::<STACK>;
        Self::load(set, sk)
    }

    #[inline(never)]
    fn load(set: Set, sk: &[u8]) -> Option<SigningKey> {
        if sk.len() != set.sk_len() {
            return None;
        }
        let p = set.params();
        let mut parts = sk_decode(set, sk);
        ct::open_slice(&parts.rho);
        ct::open_slice(&parts.tr);
        vector_ntt(&mut parts.s1, p.l);
        vector_ntt(&mut parts.s2, p.k);
        vector_ntt(&mut parts.t0, p.k);
        let (a, good) = try_expand_a(set, &parts.rho);
        if !good {
            return None;
        }
        Some(SigningKey { set, a, parts })
    }

    /// The hash of the public key.
    pub fn tr(&self) -> [u8; 64] {
        self.parts.tr
    }

    /// One pass of the loop of Algorithm 7 (lines 11 to 30). It writes sig only if the attempt passes.
    /// The second flag is false if SampleInBall passed its bound, which ends signing.
    fn attempt(&self, mu: &[u8; 64], rho: &[u8; 64], kappa: u32, sig: &mut [u8]) -> (bool, bool) {
        let set = self.set;
        let p = set.params();
        let mut z = [[0; 256]; MAX_L];
        expand_mask(set, rho, kappa, &mut z);
        let mut w = [[0; 256]; MAX_K];
        self.a.times(&z, &mut w);
        let mut w1 = [[0; 256]; MAX_K];
        for r in 0..p.k {
            w1[r] = high_bits(set, &w[r]);
        }
        let c_tilde = ct::open(hash::commitment_hash(set, mu, &w1));
        let (mut c, whole) = try_challenge(set, &c_tilde);
        if !whole {
            return (false, false);
        }
        ntt(&mut c);
        for s in 0..p.l {
            add_assign(&mut z[s], &multiply_out(&c, &self.parts.s1[s]));
        }
        let mut low = 0;
        for r in 0..p.k {
            sub_assign(&mut w[r], &multiply_out(&c, &self.parts.s2[r]));
            low = larger(low, signed_norm(&low_bits(set, &w[r])));
        }
        let long = reaches(vector_norm(&z, p.l), p.gamma1 - p.beta) | reaches(low, p.gamma2 - p.beta);
        if ct::open(long) != 0 {
            return (false, true);
        }
        let mut h = [[false; 256]; MAX_K];
        let mut carry = 0;
        for r in 0..p.k {
            let ct0 = multiply_out(&c, &self.parts.t0[r]);
            carry = larger(carry, norm(&ct0));
            let before = high_bits(set, &w[r]);
            add_assign(&mut w[r], &ct0);
            h[r] = differences(&high_bits(set, &w[r]), &before);
        }
        let heavy = reaches(carry, p.gamma2) | reaches(hint_weight(&h, p.k), p.omega as u32 + 1);
        if ct::open(heavy) != 0 {
            return (false, true);
        }
        ct::open_slice(&z);
        ct::open_slice(&h);
        (sig_encode(set, &c_tilde, &z, &h, sig), true)
    }

    /// Sign_internal (Algorithm 7) on a given mu. rnd is 32 fresh bytes, or zeros for the deterministic form. It gives
    /// false if sig has another length or all attempts fail.
    #[must_use]
    pub fn sign_mu(&self, mu: &[u8; 64], rnd: &[u8; 32], sig: &mut [u8]) -> bool {
        let _wipe = StackWipe::<STACK>;
        self.attempts(mu, rnd, sig)
    }

    #[inline(never)]
    fn attempts(&self, mu: &[u8; 64], rnd: &[u8; 32], sig: &mut [u8]) -> bool {
        if sig.len() != self.set.sig_len() {
            return false;
        }
        let rho = Xof::shake256().with(&self.parts.key).with(rnd).with(mu).digest64();
        let l = self.set.params().l as u32;
        let mut done = false;
        let mut go_on = true;
        let mut n = 0;
        while !done && go_on && n < MAX_ATTEMPTS {
            let (signed, whole) = self.attempt(mu, &rho, n * l, sig);
            done = signed;
            go_on = whole;
            n += 1;
        }
        done
    }

    /// ML-DSA.Sign (Algorithm 2) under this key. A context above 255 bytes gives false.
    #[must_use]
    pub fn sign(&self, ctx: &[u8], message: &[u8], rnd: &[u8; 32], sig: &mut [u8]) -> bool {
        match hash::mu(&self.parts.tr, ctx, message) {
            Some(mu) => self.sign_mu(&mu, rnd, sig),
            None => false,
        }
    }

    /// HashML-DSA.Sign (Algorithm 4), after the hash of the message. See [hash::mu_hashed] for the caller's duties.
    #[must_use]
    pub fn sign_hashed(
        &self,
        ctx: &[u8],
        oid: &[u8; 11],
        digest: &[u8],
        rnd: &[u8; 32],
        sig: &mut [u8],
    ) -> bool {
        match hash::mu_hashed(&self.parts.tr, ctx, oid, digest) {
            Some(mu) => self.sign_mu(&mu, rnd, sig),
            None => false,
        }
    }
}

/// ML-DSA.Sign (Algorithm 2) from an encoded key. It gives false on a wrong length, a context above 255 bytes, or
/// when all attempts fail.
#[must_use]
pub fn sign(set: Set, sk: &[u8], ctx: &[u8], message: &[u8], rnd: &[u8; 32], sig: &mut [u8]) -> bool {
    let _wipe = StackWipe::<STACK>;
    sign_once(set, sk, ctx, message, rnd, sig)
}

#[inline(never)]
fn sign_once(set: Set, sk: &[u8], ctx: &[u8], message: &[u8], rnd: &[u8; 32], sig: &mut [u8]) -> bool {
    // As in Algorithm 2, the context is refused before the key is expanded.
    if ctx.len() > 255 {
        return false;
    }
    match SigningKey::expand(set, sk) {
        Some(key) => key.sign(ctx, message, rnd, sig),
        None => false,
    }
}
