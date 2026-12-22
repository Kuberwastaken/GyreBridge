//! The field K = F_q[X]/(X^16 - 10), in which challenges lie.
use mldsa::ring::{add, mul, reduce, sub};

/// An element of K, or a share of one, by its 16 coefficients.
pub type Ext = [u32; 16];

/// The element 0.
pub const ZERO: Ext = [0; 16];

/// The element of F_q as one of K.
pub fn constant(a: u32) -> Ext {
    let mut out = ZERO;
    out[0] = a;
    out
}

/// The 16 values from place at.
pub fn read(v: &[u32], at: usize) -> Ext {
    let mut out = ZERO;
    for i in 0..16 {
        out[i] = v[at + i];
    }
    out
}

/// a + b.
pub fn plus(a: &Ext, b: &Ext) -> Ext {
    let mut out = ZERO;
    for i in 0..16 {
        out[i] = add(a[i], b[i]);
    }
    out
}

/// a - b.
pub fn minus(a: &Ext, b: &Ext) -> Ext {
    let mut out = ZERO;
    for i in 0..16 {
        out[i] = sub(a[i], b[i]);
    }
    out
}

/// s a, for s in F_q.
pub fn scaled(s: u32, a: &Ext) -> Ext {
    let mut out = ZERO;
    for i in 0..16 {
        out[i] = mul(s, a[i]);
    }
    out
}

/// Adds s a to a sum that is not yet reduced. Up to 64 such terms stay below 2^52.
#[inline(always)]
pub fn gather(sum: &mut [u64; 16], s: u32, a: &Ext) {
    for i in 0..16 {
        sum[i] = sum[i].wrapping_add((s as u64).wrapping_mul(a[i] as u64));
    }
}

/// Reduces a sum whose entries lie below 2^52.
pub fn settle(sum: &[u64; 16]) -> Ext {
    let mut out = ZERO;
    for i in 0..16 {
        out[i] = reduce(sum[i]);
    }
    out
}

/// a b.
pub fn times(a: &Ext, b: &Ext) -> Ext {
    let mut wide = [0u64; 32];
    for i in 0..16 {
        for j in 0..16 {
            wide[i + j] = wide[i + j].wrapping_add((a[i] as u64).wrapping_mul(b[j] as u64));
        }
    }
    let mut out = ZERO;
    for i in 0..16 {
        out[i] = reduce(wide[i].wrapping_add(10u64.wrapping_mul(reduce(wide[i + 16]) as u64)));
    }
    out
}
