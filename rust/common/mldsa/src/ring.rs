//! Arithmetic in Z_q and in `R_q = Z_q[X]/(X^256 + 1)`, and the number-theoretic transform.
//!
//! A coefficient is a number from 0 to q - 1. Nothing here branches on, divides by or indexes by a coefficient,
//! apart from the challenge in challenge_times. Sums that cannot overflow are written as wrapping sums, so
//! that a build with overflow checks adds no test on a secret value. The README names the builds that were checked.
use crate::params::{MAX_K, MAX_L};
use zeroize::Zeroize;

/// The modulus, 2^23 - 2^13 + 1.
pub const Q: u32 = 8380417;
/// An element of R_q, or its transform, by its 256 coefficients.
pub type Poly = [u32; 256];
/// An element of `Z[X]/(X^256 + 1)` with small coefficients.
pub type SignedPoly = [i32; 256];

/// 1753 to the power BitRev8(i), mod q (Appendix B, which prints 0 for the unused entry 0).
const ZETAS: [u32; 256] = [
    1, 4808194, 3765607, 3761513, 5178923, 5496691, 5234739, 5178987, 7778734, 3542485, 2682288, 2129892,
    3764867, 7375178, 557458, 7159240, 5010068, 4317364, 2663378, 6705802, 4855975, 7946292, 676590, 7044481,
    5152541, 1714295, 2453983, 1460718, 7737789, 4795319, 2815639, 2283733, 3602218, 3182878, 2740543,
    4793971, 5269599, 2101410, 3704823, 1159875, 394148, 928749, 1095468, 4874037, 2071829, 4361428, 3241972,
    2156050, 3415069, 1759347, 7562881, 4805951, 3756790, 6444618, 6663429, 4430364, 5483103, 3192354,
    556856, 3870317, 2917338, 1853806, 3345963, 1858416, 3073009, 1277625, 5744944, 3852015, 4183372,
    5157610, 5258977, 8106357, 2508980, 2028118, 1937570, 4564692, 2811291, 5396636, 7270901, 4158088,
    1528066, 482649, 1148858, 5418153, 7814814, 169688, 2462444, 5046034, 4213992, 4892034, 1987814, 5183169,
    1736313, 235407, 5130263, 3258457, 5801164, 1787943, 5989328, 6125690, 3482206, 4197502, 7080401,
    6018354, 7062739, 2461387, 3035980, 621164, 3901472, 7153756, 2925816, 3374250, 1356448, 5604662,
    2683270, 5601629, 4912752, 2312838, 7727142, 7921254, 348812, 8052569, 1011223, 6026202, 4561790,
    6458164, 6143691, 1744507, 1753, 6444997, 5720892, 6924527, 2660408, 6600190, 8321269, 2772600, 1182243,
    87208, 636927, 4415111, 4423672, 6084020, 5095502, 4663471, 8352605, 822541, 1009365, 5926272, 6400920,
    1596822, 4423473, 4620952, 6695264, 4969849, 2678278, 4611469, 4829411, 635956, 8129971, 5925040,
    4234153, 6607829, 2192938, 6653329, 2387513, 4768667, 8111961, 5199961, 3747250, 2296099, 1239911,
    4541938, 3195676, 2642980, 1254190, 8368000, 2998219, 141835, 8291116, 2513018, 7025525, 613238, 7070156,
    6161950, 7921677, 6458423, 4040196, 4908348, 2039144, 6500539, 7561656, 6201452, 6757063, 2105286,
    6006015, 6346610, 586241, 7200804, 527981, 5637006, 6903432, 1994046, 2491325, 6987258, 507927, 7192532,
    7655613, 6545891, 5346675, 8041997, 2647994, 3009748, 5767564, 4148469, 749577, 4357667, 3980599,
    2569011, 6764887, 1723229, 1665318, 2028038, 1163598, 5011144, 3994671, 8368538, 7009900, 3020393,
    3363542, 214880, 545376, 7609976, 3105558, 7277073, 508145, 7826699, 860144, 3430436, 140244, 6866265,
    6195333, 3123762, 2358373, 6187330, 5365997, 6663603, 2926054, 7987710, 8077412, 3531229, 4405932,
    4606686, 1900052, 7598542, 1054478, 7648983,
];

/// The value itself. Where loops are not vectorized, the compiler would turn a mask into a branch, so there the value
/// passes a barrier: in the builds that build.rs names, and on targets with no vector unit.
#[cfg(all(not(lean), any(barrier, not(any(target_feature = "sse2", target_feature = "neon")))))]
macro_rules! hidden {
    ($x:expr) => {
        core::hint::black_box($x)
    };
}

#[cfg(not(all(not(lean), any(barrier, not(any(target_feature = "sse2", target_feature = "neon"))))))]
macro_rules! hidden {
    ($x:expr) => {
        $x
    };
}
pub(crate) use hidden;

/// All ones if the top bit of x is set, and else zero.
#[inline(always)]
fn sign_mask(x: u32) -> u32 {
    hidden!(0u32.wrapping_sub(x >> 31))
}

/// x mod q, for x below 2q.
#[inline(always)]
pub fn reduce_once(x: u32) -> u32 {
    let d = x.wrapping_sub(Q);
    d.wrapping_add(Q & sign_mask(d))
}

/// x mod q, for x below 2^52. The estimate t of the quotient (Barrett) is short by at most 1.
#[inline(always)]
pub fn reduce(x: u64) -> u32 {
    let t = (x >> 22).wrapping_mul(8396807) >> 24;
    reduce_once(x.wrapping_sub(t.wrapping_mul(Q as u64)) as u32)
}

/// x mod q, for x of size below 2^50.
#[inline(always)]
pub fn reduce_signed(x: i64) -> u32 {
    reduce(x.wrapping_add((Q as i64) << 28) as u64)
}

/// x mod q, for x of size below q.
#[inline(always)]
pub fn from_signed(x: i32) -> u32 {
    let y = x as u32;
    y.wrapping_add(Q & sign_mask(y))
}

/// x mod± q: the number of size at most (q - 1) / 2 in the class of x.
#[inline(always)]
pub fn centre(x: u32) -> i32 {
    let above = sign_mask(4190208u32.wrapping_sub(x));
    (x as i32).wrapping_sub((Q & above) as i32)
}

/// a + b mod q.
#[inline(always)]
pub fn add(a: u32, b: u32) -> u32 {
    reduce_once(a.wrapping_add(b))
}

/// a - b mod q.
#[inline(always)]
pub fn sub(a: u32, b: u32) -> u32 {
    let d = a.wrapping_sub(b);
    d.wrapping_add(Q & sign_mask(d))
}

/// a b mod q.
#[inline(always)]
pub fn mul(a: u32, b: u32) -> u32 {
    reduce((a as u64).wrapping_mul(b as u64))
}

/// The larger of two numbers below 2^31.
#[inline(always)]
pub fn larger(a: u32, b: u32) -> u32 {
    let d = b.wrapping_sub(a);
    b.wrapping_sub(d & sign_mask(d))
}

/// The size of x, for x above -2^31.
#[inline(always)]
pub fn size(x: i32) -> u32 {
    let y = x as u32;
    let m = sign_mask(y);
    (y ^ m).wrapping_sub(m)
}

/// Adds b to a.
pub fn add_assign(a: &mut Poly, b: &Poly) {
    for j in 0..256 {
        a[j] = add(a[j], b[j]);
    }
}

/// Takes b from a.
pub fn sub_assign(a: &mut Poly, b: &Poly) {
    for j in 0..256 {
        a[j] = sub(a[j], b[j]);
    }
}

/// Multiplies each coefficient of a by the number s, which is below q.
pub fn scale(a: &mut Poly, s: u32) {
    for j in 0..256 {
        a[j] = mul(s, a[j]);
    }
}

/// The product of two transforms, entry by entry (Algorithm 45).
pub fn product(a: &Poly, b: &Poly) -> Poly {
    let mut c = [0; 256];
    for j in 0..256 {
        c[j] = mul(a[j], b[j]);
    }
    c
}

/// Adds the product of two transforms.
pub fn add_product(sum: &mut Poly, a: &Poly, b: &Poly) {
    for j in 0..256 {
        sum[j] = add(sum[j], mul(a[j], b[j]));
    }
}

/// Takes off the product of two transforms.
pub fn sub_product(sum: &mut Poly, a: &Poly, b: &Poly) {
    for j in 0..256 {
        sum[j] = sub(sum[j], mul(a[j], b[j]));
    }
}

/// Each coefficient mod± q.
pub fn centred(a: &Poly) -> SignedPoly {
    let mut c = [0; 256];
    for j in 0..256 {
        c[j] = centre(a[j]);
    }
    c
}

/// Each coefficient mod q, for coefficients of size below q.
pub fn lifted(a: &SignedPoly) -> Poly {
    let mut c = [0; 256];
    for j in 0..256 {
        c[j] = from_signed(a[j]);
    }
    c
}

/// The infinity norm of a mod± q.
pub fn norm(a: &Poly) -> u32 {
    let mut m = 0;
    for j in 0..256 {
        m = larger(m, size(centre(a[j])));
    }
    m
}

/// The infinity norm of a, for coefficients above -2^31.
pub fn signed_norm(a: &SignedPoly) -> u32 {
    let mut m = 0;
    for j in 0..256 {
        m = larger(m, size(a[j]));
    }
    m
}

/// The infinity norm of the first n elements of v.
pub fn vector_norm(v: &[Poly], n: usize) -> u32 {
    let mut m = 0;
    for i in 0..n {
        m = larger(m, norm(&v[i]));
    }
    m
}

/// One layer of the NTT, from a into out: butterflies at distance len.
#[inline(always)]
fn forward_layer(a: &Poly, len: usize, out: &mut Poly) {
    for b in 0..128 / len {
        let z = ZETAS[128 / len + b];
        for j in 0..len {
            let i = 2 * len * b + j;
            let t = mul(z, a[i + len]);
            out[i] = add(a[i], t);
            out[i + len] = sub(a[i], t);
        }
    }
}

/// One layer of the inverse, from a into out.
#[inline(always)]
fn inverse_layer(a: &Poly, len: usize, out: &mut Poly) {
    for b in 0..128 / len {
        let z = Q - ZETAS[256 / len - 1 - b];
        for j in 0..len {
            let i = 2 * len * b + j;
            out[i] = add(a[i], a[i + len]);
            out[i + len] = mul(z, sub(a[i], a[i + len]));
        }
    }
}

/// NTT (Algorithm 41). The layers pass between two arrays, so that the compiler can work on many places at once. The
/// second array is cleared at the end, since a secret passes through it.
pub fn ntt(w: &mut Poly) {
    let mut e = [0; 256];
    forward_layer(w, 128, &mut e);
    forward_layer(&e, 64, w);
    forward_layer(w, 32, &mut e);
    forward_layer(&e, 16, w);
    forward_layer(w, 8, &mut e);
    forward_layer(&e, 4, w);
    forward_layer(w, 2, &mut e);
    forward_layer(&e, 1, w);
    e.zeroize();
}

/// The inverse of the NTT (Algorithm 42).
pub fn intt(w: &mut Poly) {
    let mut e = [0; 256];
    inverse_layer(w, 1, &mut e);
    inverse_layer(&e, 2, w);
    inverse_layer(w, 4, &mut e);
    inverse_layer(&e, 8, w);
    inverse_layer(w, 16, &mut e);
    inverse_layer(&e, 32, w);
    inverse_layer(w, 64, &mut e);
    inverse_layer(&e, 128, w);
    e.zeroize();
    scale(w, 8347681);
}

/// The product of two elements of R_q.
pub fn multiply(a: &Poly, b: &Poly) -> Poly {
    let mut x = *a;
    let mut y = *b;
    ntt(&mut x);
    ntt(&mut y);
    let mut c = product(&x, &y);
    x.zeroize();
    y.zeroize();
    intt(&mut c);
    c
}

/// The product of the transforms a and b, taken out of the transform.
pub fn multiply_out(a: &Poly, b: &Poly) -> Poly {
    let mut c = product(a, b);
    intt(&mut c);
    c
}

/// The transforms of the first n elements of v, written over them.
pub fn vector_ntt(v: &mut [Poly], n: usize) {
    for i in 0..n {
        ntt(&mut v[i]);
    }
}

/// The inverse transforms of the first n elements of v, written over them.
pub fn vector_intt(v: &mut [Poly], n: usize) {
    for i in 0..n {
        intt(&mut v[i]);
    }
}

/// Adds X^i s to sum, over the integers.
fn add_shifted(sum: &mut SignedPoly, s: &SignedPoly, i: usize) {
    for j in 0..256 - i {
        sum[i + j] = sum[i + j].wrapping_add(s[j]);
    }
    for j in 256 - i..256 {
        sum[i + j - 256] = sum[i + j - 256].wrapping_sub(s[j]);
    }
}

/// Takes X^i s from sum, over the integers.
fn sub_shifted(sum: &mut SignedPoly, s: &SignedPoly, i: usize) {
    for j in 0..256 - i {
        sum[i + j] = sum[i + j].wrapping_sub(s[j]);
    }
    for j in 256 - i..256 {
        sum[i + j - 256] = sum[i + j - 256].wrapping_add(s[j]);
    }
}

/// The product c s over the integers, for a public challenge c with coefficients 0, 1 and q - 1 (read as -1). The
/// weight of c times the norm of s must be below 2^31.
pub fn challenge_times(c: &Poly, s: &SignedPoly) -> SignedPoly {
    let mut sum = [0; 256];
    for i in 0..256 {
        if c[i] == 1 {
            add_shifted(&mut sum, s, i);
        } else if c[i] == Q - 1 {
            sub_shifted(&mut sum, s, i);
        }
    }
    sum
}

/// A matrix over R_q with k rows and l columns, held as transforms.
#[derive(Clone)]
pub struct Matrix {
    /// Rows in use.
    pub k: usize,
    /// Columns in use.
    pub l: usize,
    /// The entries.
    pub rows: [[Poly; MAX_L]; MAX_K],
}

/// The inner product of the first l transforms of row and of v. The sums stay below 2^49, so one reduction serves.
fn inner(row: &[Poly; MAX_L], v: &[Poly], l: usize) -> Poly {
    let mut sum = [0u64; 256];
    for s in 0..l {
        let a = &row[s];
        let b = &v[s];
        for j in 0..256 {
            sum[j] = sum[j].wrapping_add((a[j] as u64).wrapping_mul(b[j] as u64));
        }
    }
    let mut out = [0; 256];
    for j in 0..256 {
        out[j] = reduce(sum[j]);
    }
    sum.zeroize();
    out
}

impl Matrix {
    /// The product with a vector of l transforms, as k transforms (Algorithm 48).
    pub fn times_ntt(&self, v: &[Poly], out: &mut [Poly]) {
        for r in 0..self.k {
            out[r] = inner(&self.rows[r], v, self.l);
        }
    }

    /// The product with a vector of l elements of R_q, as k elements of R_q.
    pub fn times(&self, v: &[Poly], out: &mut [Poly]) {
        let mut hat = [[0; 256]; MAX_L];
        for s in 0..self.l {
            hat[s] = v[s];
        }
        vector_ntt(&mut hat, self.l);
        self.times_ntt(&hat, out);
        hat.zeroize();
        vector_intt(out, self.k);
    }
}
