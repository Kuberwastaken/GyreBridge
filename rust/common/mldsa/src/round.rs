//! High bits, low bits and hints (section 7.4). Only use_hint and use_hints branch on their input, in the
//! builds that the README names.
use crate::params::{Params, Set};
use crate::ring::{Poly, SignedPoly, add, hidden};

/// One row of a hint.
pub type Hint = [bool; 256];

/// Power2Round (Algorithm 35): r = 2^13 r1 + r0 with -2^12 < r0 <= 2^12.
#[inline(always)]
pub fn power2round(r: u32) -> (u32, i32) {
    let r1 = r.wrapping_add(4095) >> 13;
    (r1, (r as i32).wrapping_sub((r1 << 13) as i32))
}

/// Decompose, with the quotient by 2 gamma2 formed as a product. The top cell folds into cell 0.
#[inline(always)]
fn split(p: Params, r: u32) -> (u32, i32) {
    let r1 = ((r.wrapping_add(p.gamma2 - 1) as u64).wrapping_mul(p.cell_inverse) >> 44) as u32;
    let top = hidden!((p.cells - 1).wrapping_sub(r1) >> 31);
    let r0 = (r as i32).wrapping_sub(r1.wrapping_mul(2 * p.gamma2) as i32).wrapping_sub(top as i32);
    (r1.wrapping_sub(p.cells.wrapping_mul(top)), r0)
}

/// Decompose (Algorithm 36): r = 2 gamma2 r1 + r0 mod q.
pub fn decompose(set: Set, r: u32) -> (u32, i32) {
    split(set.params(), r)
}

/// MakeHint (Algorithm 39): whether adding z to r changes the high bits.
pub fn make_hint(set: Set, z: u32, r: u32) -> bool {
    let p = set.params();
    split(p, r).0 != split(p, add(r, z)).0
}

/// The neighbouring cell that a hint names. For public data.
#[inline(always)]
fn hinted(p: Params, h: bool, r: u32) -> u32 {
    let (r1, r0) = split(p, r);
    if !h {
        r1
    } else if r0 > 0 {
        if r1 + 1 == p.cells { 0 } else { r1 + 1 }
    } else if r1 == 0 {
        p.cells - 1
    } else {
        r1 - 1
    }
}

/// UseHint (Algorithm 40). For public data.
pub fn use_hint(set: Set, h: bool, r: u32) -> u32 {
    hinted(set.params(), h, r)
}

/// Power2Round of each coefficient.
pub fn power2rounds(t: &Poly) -> (Poly, SignedPoly) {
    let mut t1 = [0; 256];
    let mut t0 = [0; 256];
    for j in 0..256 {
        let (a, b) = power2round(t[j]);
        t1[j] = a;
        t0[j] = b;
    }
    (t1, t0)
}

/// HighBits (Algorithm 37) of each coefficient.
pub fn high_bits(set: Set, w: &Poly) -> Poly {
    let p = set.params();
    let mut w1 = [0; 256];
    for j in 0..256 {
        w1[j] = split(p, w[j]).0;
    }
    w1
}

/// LowBits (Algorithm 38) of each coefficient.
pub fn low_bits(set: Set, w: &Poly) -> SignedPoly {
    let p = set.params();
    let mut w0 = [0; 256];
    for j in 0..256 {
        w0[j] = split(p, w[j]).1;
    }
    w0
}

/// The places at which a and b differ.
pub fn differences(a: &Poly, b: &Poly) -> Hint {
    let mut h = [false; 256];
    for j in 0..256 {
        h[j] = a[j] != b[j];
    }
    h
}

/// UseHint on each coefficient. For public data.
pub fn use_hints(set: Set, h: &Hint, w: &Poly) -> Poly {
    let p = set.params();
    let mut w1 = [0; 256];
    for j in 0..256 {
        w1[j] = hinted(p, h[j], w[j]);
    }
    w1
}

/// The number of ones in a row of a hint.
pub fn weight(h: &Hint) -> u32 {
    let mut n: u32 = 0;
    for j in 0..256 {
        n = n.wrapping_add(h[j] as u32);
    }
    n
}
