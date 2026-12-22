//! The samplers (section 7.3). ExpandA and SampleInBall read public seeds and may branch on them. ExpandS and
//! ExpandMask read secret seeds and do not. Each rejection loop has a bound that Appendix C allows, so every call ends.
use crate::encode::unpack_centred;
use crate::keccak::{Stream, Xof};
use crate::params::{MAX_K, MAX_L, Set};
use crate::ring::{Matrix, Poly, Q, hidden, sub};

/// The bytes that RejBoundedPoly reads: the least bound that Appendix C allows, which fails with chance 2^-256.
const BOUNDED_BYTES: usize = 481;

/// The bytes that SampleInBall reads, and the blocks of 56 candidates that RejNTTPoly reads. Both lie above the least
/// bounds of Appendix C (221 bytes, 298 candidates).
const BALL_BYTES: usize = 256;
const UNIFORM_BLOCKS: usize = 6;

/// SampleInBall (Algorithm 29), with q - 1 for -1, for tau up to 64 and a public seed. The flag is false if 256 bytes
/// do not suffice, and the polynomial then has fewer than tau nonzero coefficients.
pub fn try_sample_in_ball(seed: &[u8], tau: usize) -> (Poly, bool) {
    let mut bytes = [0u8; BALL_BYTES];
    let mut stream = Xof::shake256().with(seed).finish();
    stream.squeeze(&mut bytes);
    let mut c = [0; 256];
    let mut n = 0;
    for t in 8..BALL_BYTES {
        let j = bytes[t] as usize;
        if n < tau && j <= 256 - tau + n {
            c[256 - tau + n] = c[j];
            c[j] = if (bytes[n / 8] >> (n % 8)) % 2 == 1 { Q - 1 } else { 1 };
            n += 1;
        }
    }
    (c, n == tau)
}

/// [try_sample_in_ball] without the flag, which is false with chance under 2^-256.
pub fn sample_in_ball(seed: &[u8], tau: usize) -> Poly {
    try_sample_in_ball(seed, tau).0
}

/// The challenge polynomial c of a commitment hash, which is read from the first lambda / 4 bytes of c_tilde.
pub fn try_challenge(set: Set, c_tilde: &[u8]) -> (Poly, bool) {
    let p = set.params();
    try_sample_in_ball(&c_tilde[..p.hash], p.tau)
}

/// [try_challenge] without the flag.
pub fn challenge(set: Set, c_tilde: &[u8]) -> Poly {
    try_challenge(set, c_tilde).0
}

/// Keeps the values below q among the 56 triples of a block (Algorithm 14), from place j on, up to 256 in all.
fn keep_below_q(a: &mut Poly, j: usize, block: &[u8; 168]) -> usize {
    let mut j = j;
    for t in 0..56 {
        let z = block[3 * t] as u32 + 256 * block[3 * t + 1] as u32 + 65536 * (block[3 * t + 2] % 128) as u32;
        if z < Q && j < 256 {
            a[j] = z;
            j += 1;
        }
    }
    j
}

/// RejNTTPoly (Algorithm 30): 256 uniform values mod q from a public stream. The flag is false if 336 candidates do
/// not suffice, and the missing values are then zero.
pub fn try_uniform(stream: &mut Stream) -> (Poly, bool) {
    let mut a = [0; 256];
    let mut block = [0u8; 168];
    let mut j = 0;
    let mut blocks = 0;
    while j < 256 && blocks < UNIFORM_BLOCKS {
        stream.squeeze(&mut block);
        j = keep_below_q(&mut a, j, &block);
        blocks += 1;
    }
    (a, j == 256)
}

/// [try_uniform] without the flag, which is false with chance under 2^-256.
pub fn uniform(stream: &mut Stream) -> Poly {
    try_uniform(stream).0
}

fn try_entry(rho: &[u8; 32], r: usize, s: usize) -> (Poly, bool) {
    let mut stream = Xof::shake128().with(rho).with(&[s as u8, r as u8]).finish();
    try_uniform(&mut stream)
}

/// The entry of ExpandA in row r and column s.
pub fn expand_a_entry(rho: &[u8; 32], r: usize, s: usize) -> Poly {
    try_entry(rho, r, s).0
}

fn try_row(rho: &[u8; 32], r: usize, l: usize) -> ([Poly; MAX_L], bool) {
    let mut row = [[0; 256]; MAX_L];
    let mut good = true;
    for s in 0..l {
        let (a, ok) = try_entry(rho, r, s);
        row[s] = a;
        good &= ok;
    }
    (row, good)
}

/// ExpandA (Algorithm 32). The flag is false if an entry passed its bound.
pub fn try_expand_a(set: Set, rho: &[u8; 32]) -> (Matrix, bool) {
    let p = set.params();
    let mut rows = [[[0; 256]; MAX_L]; MAX_K];
    let mut good = true;
    for r in 0..p.k {
        let (row, ok) = try_row(rho, r, p.l);
        rows[r] = row;
        good &= ok;
    }
    (Matrix { k: p.k, l: p.l, rows }, good)
}

/// [try_expand_a] without the flag.
pub fn expand_a(set: Set, rho: &[u8; 32]) -> Matrix {
    try_expand_a(set, rho).0
}

/// Puts the half-byte b at place count if it is below limit, touching every place, and gives the new count.
#[inline(always)]
fn keep_below(kept: &mut [u8; 256], count: u32, b: u8, limit: u32) -> u32 {
    let good = (b as u32).wrapping_sub(limit) >> 31;
    let room = count.wrapping_sub(256) >> 31;
    let value = b & hidden!(0u8.wrapping_sub((good & room) as u8));
    let mut gap = count as u8;
    for j in 0..256 {
        kept[j] |= value & hidden!(0u8.wrapping_sub((gap == 0) as u8));
        gap = gap.wrapping_sub(1);
    }
    count.wrapping_add(good)
}

/// CoeffFromHalfByte (Algorithm 15) on a kept half-byte, mod q. The product by 205 divides by 5.
#[inline(always)]
fn coefficient(eta: u32, b: u32) -> u32 {
    if eta == 2 { sub(2, b.wrapping_sub((b.wrapping_mul(205) >> 10).wrapping_mul(5))) } else { sub(4, b) }
}

/// RejBoundedPoly (Algorithm 31) on the seed rho and a two-byte number, for eta 2 or 4. It gives false if 481 bytes
/// do not hold 256 values.
pub fn bounded(eta: u32, rho: &[u8; 64], number: u32) -> (Poly, bool) {
    ct::wiped!(if cfg!(debug_assertions) { 32 << 10 } else { 8 << 10 }, {
        assert!(number < 65536);
        let mut bytes = [0u8; BOUNDED_BYTES];
        let mut stream = Xof::shake256().with(rho).with(&[number as u8, (number >> 8) as u8]).finish();
        stream.squeeze(&mut bytes);
        let limit = if eta == 2 { 15 } else { 9 };
        let mut kept = [0u8; 256];
        let mut count = 0;
        for i in 0..BOUNDED_BYTES {
            count = keep_below(&mut kept, count, bytes[i] & 15, limit);
            count = keep_below(&mut kept, count, bytes[i] >> 4, limit);
        }
        let mut a = [0; 256];
        for j in 0..256 {
            a[j] = coefficient(eta, kept[j] as u32);
        }
        (a, count >= 256)
    })
}

/// ExpandS (Algorithm 33). It gives false if a bound on bytes was passed.
#[must_use]
pub fn expand_s(set: Set, rho: &[u8; 64], s1: &mut [Poly], s2: &mut [Poly]) -> bool {
    ct::wiped!(if cfg!(debug_assertions) { 32 << 10 } else { 8 << 10 }, {
        let p = set.params();
        let mut good = true;
        for r in 0..p.l {
            let (a, ok) = bounded(p.eta, rho, r as u32);
            s1[r] = a;
            good &= ok;
        }
        for r in 0..p.k {
            let (a, ok) = bounded(p.eta, rho, (r + p.l) as u32);
            s2[r] = a;
            good &= ok;
        }
        good
    })
}

/// ExpandMask (Algorithm 34). It panics if the two-byte counter would wrap, since a mask must not repeat.
pub fn expand_mask(set: Set, rho: &[u8; 64], kappa: u32, y: &mut [Poly]) {
    ct::wiped!(if cfg!(debug_assertions) { 32 << 10 } else { 8 << 10 }, {
        let p = set.params();
        assert!(kappa <= 65536 - p.l as u32);
        let mut bytes = [0u8; 640];
        for r in 0..p.l {
            let number = kappa + r as u32;
            let mut stream = Xof::shake256().with(rho).with(&[number as u8, (number >> 8) as u8]).finish();
            stream.squeeze(&mut bytes[..32 * p.z_bits as usize]);
            y[r] = unpack_centred(&bytes, 0, p.gamma1, p.z_bits);
        }
    })
}
