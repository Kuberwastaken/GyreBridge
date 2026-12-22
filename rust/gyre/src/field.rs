//! Powers and roots in F_q, for public values, and vectors of field elements.
use alloc::vec::Vec;
use mldsa::ring::{Q, mul};
use zeroize::Zeroize;

/// The inverse of 2.
pub const HALF: u32 = 4190209;

/// a^e, for a public exponent.
pub fn pow(a: u32, e: u32) -> u32 {
    let mut result = 1;
    let mut base = a;
    let mut rest = e;
    while rest > 0 {
        if rest % 2 == 1 {
            result = mul(result, base);
        }
        base = mul(base, base);
        rest /= 2;
    }
    result
}

/// The inverse of a, and 0 for 0.
pub fn inverse(a: u32) -> u32 {
    pow(a, Q - 2)
}

/// Whether a is a quadratic non-residue. Zero is not.
pub fn is_non_residue(a: u32) -> bool {
    pow(a, (Q - 1) / 2) == Q - 1
}

/// Sixteen values that take the same steps, so that the processor overlaps them.
type Lanes = [u32; 16];

fn lanes_mul(a: &Lanes, b: &Lanes) -> Lanes {
    let mut out = [0; 16];
    for j in 0..16 {
        out[j] = mul(a[j], b[j]);
    }
    out
}

/// a^(2^k) in each lane.
fn lanes_square(a: &Lanes, k: u32) -> Lanes {
    let mut out = *a;
    for _ in 0..k {
        out = lanes_mul(&out, &out);
    }
    out
}

/// For each square g its root in [0, (q - 1)/2], and for a non-residue a value whose square is not g (Tonelli and
/// Shanks; q - 1 = 2^13 * 1023).
fn lanes_root(g: &Lanes) -> Lanes {
    let mut w = *g;
    for _ in 0..8 {
        w = lanes_mul(&lanes_mul(&w, &w), g);
    }
    // Now w = g^511. 10 is a non-residue, so c = 10^1023 has order 2^13. Throughout, r^2 = g t.
    let mut r = lanes_mul(&w, g);
    let mut t = lanes_mul(&w, &r);
    let mut c = 1938117;
    for i in 0..12 {
        let c2 = mul(c, c);
        let test = lanes_square(&t, 11 - i);
        for j in 0..16 {
            t[j] = mul(t[j], if test[j] == 1 { 1 } else { c2 });
            r[j] = mul(r[j], if test[j] == 1 { 1 } else { c });
        }
        c = c2;
    }
    for j in 0..16 {
        r[j] = if r[j] > (Q - 1) / 2 { Q - r[j] } else { r[j] };
    }
    r
}

/// The same for the first n values of v. The result may be longer than n.
pub fn roots(v: &[u32], n: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(n + 16);
    for b in 0..n.div_ceil(16) {
        let mut g = [0; 16];
        for j in 0..16 {
            if 16 * b + j < n {
                g[j] = v[16 * b + j];
            }
        }
        out.extend_from_slice(&lanes_root(&g));
    }
    out
}

/// 1/s for s = g^1862315, which is a cube root of g if g is a cube, or None if g is no cube.
pub fn inverse_cube_root(g: u32) -> Option<u32> {
    let r = pow(g, Q - 1 - 1862315);
    if mul(mul(r, r), mul(r, g)) == 1 { Some(r) } else { None }
}

/// The inverses of nonzero values, by one inversion and three products each.
pub fn inverses(a: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len());
    let mut running = 1;
    for i in 0..a.len() {
        out.push(running);
        running = mul(running, a[i]);
    }
    let mut back = inverse(running);
    for j in 0..a.len() {
        let i = a.len() - 1 - j;
        out[i] = mul(out[i], back);
        back = mul(back, a[i]);
    }
    out
}

/// A vector of shares, wiped when it is dropped.
pub struct Shares(pub Vec<u32>);

impl Shares {
    /// An empty vector with room for n values, so that it need not move.
    pub fn with_room(n: usize) -> Shares {
        Shares(Vec::with_capacity(n))
    }

    /// A second copy.
    pub fn copy(&self) -> Shares {
        Shares(self.0.clone())
    }

    /// n zeros.
    pub fn zeros(n: usize) -> Shares {
        Shares(alloc::vec![0; n])
    }
}

impl Drop for Shares {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}
