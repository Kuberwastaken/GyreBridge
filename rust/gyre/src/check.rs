//! One check of all products of a batch. The claims x_s y_s = z_s join into one inner product under random weights,
//! and each fold opens a few masked values of K and shortens the vectors sixteen times.
use crate::circuit::Round;
use crate::extension::{Ext, ZERO, constant, gather, minus, plus, read, scaled, settle, times};
use crate::field::{Shares, inverse};
use crate::poly::weights;
use alloc::vec::Vec;
use mldsa::ring::{add, mul, reduce, sub};
use zeroize::Zeroize;

/// The values of F_q that a fold by 16 opens (30 of K), and those that the last fold opens (2 of K).
pub const FOLD_VALUES: usize = 480;
/// See [FOLD_VALUES].
pub const LAST_VALUES: usize = 32;
/// The values of the three ends.
pub const END_VALUES: usize = 48;

/// The fresh values that the check takes: masks for six folds (a task has at most 64 attempts, so under 16^6 claims), two masks for the last fold, and a pair.
pub const CHECK_VALUES: usize = 6 * FOLD_VALUES + 64;
const LAST_AT: usize = 6 * FOLD_VALUES;

/// A party's shares of all claims so far. A plain opening claims 0 = opened - value.
pub struct Claims {
    x: Shares,
    y: Shares,
    z: Shares,
}

impl Claims {
    /// No claim yet, with room for n.
    pub fn with_room(n: usize) -> Claims {
        Claims { x: Shares::with_room(n + 16), y: Shares::with_room(n + 16), z: Shares::with_room(n + 16) }
    }

    /// Adds the claims of a round whose opened values start at place at.
    pub fn add(&mut self, round: &Round, opened: &[u32], at: usize) {
        let n = round.x.0.len();
        self.x.0.extend_from_slice(&round.x.0);
        self.y.0.extend_from_slice(&round.y.0);
        for i in 0..n {
            self.z.0.push(add(opened[at + i], round.l.0[i]));
        }
        for i in 0..round.plain.0.len() {
            self.x.0.push(0);
            self.y.0.push(0);
            self.z.0.push(sub(opened[at + n + i], round.plain.0[i]));
        }
    }
}

/// The claim that the inner product of x and y is z. Before the first fold the vectors are the claims' own, the weight
/// of place j + 16 s is inner[j] outer[s], and x holds the outer weights.
pub struct Check {
    claims: Option<Claims>,
    inner: [Ext; 16],
    x: Vec<Ext>,
    y: Vec<Ext>,
    z: Ext,
}

impl Drop for Check {
    fn drop(&mut self) {
        self.x.zeroize();
        self.y.zeroize();
        self.z.zeroize();
    }
}

/// The weights that extend a polynomial of degree 15 from the points 0 to 15 to the points 16 to 30.
fn extension() -> [[u32; 16]; 15] {
    let points = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
    let mut out = [[0; 16]; 15];
    for u in 0..15 {
        out[u].copy_from_slice(&weights(&points, 16 + u as u32));
    }
    out
}

/// The Lagrange weights at a point r of K for the points 0 to count - 1.
fn weights_at(r: &Ext, count: usize) -> Vec<Ext> {
    let mut out = Vec::with_capacity(count);
    let mut before = constant(1);
    for j in 0..count {
        out.push(before);
        before = times(&before, &minus(r, &constant(j as u32)));
    }
    let mut after = constant(1);
    for k in 0..count {
        let j = count - 1 - k;
        let mut below = 1;
        for i in 0..count {
            if i != j {
                below = mul(below, sub(j as u32, i as u32));
            }
        }
        out[j] = scaled(inverse(below), &times(&out[j], &after));
        after = times(&after, &minus(r, &constant(j as u32)));
    }
    out
}

/// The sum of weight j times the value at place at + j, for j below 16.
fn weigh(weights: &[Ext], v: &[u32], at: usize) -> Ext {
    let mut sum = [0u64; 16];
    for j in 0..16 {
        gather(&mut sum, v[at + j], &weights[j]);
    }
    settle(&sum)
}

/// The values at the points 0 to 30 of the polynomial through the 16 values from place at.
fn extend(table: &[[u32; 16]; 15], v: &[u32], at: usize) -> [u32; 31] {
    let mut out = [0; 31];
    out[..16].copy_from_slice(&v[at..at + 16]);
    for u in 0..15 {
        let mut sum: u64 = 0;
        for j in 0..16 {
            sum = sum.wrapping_add((table[u][j] as u64).wrapping_mul(v[at + j] as u64));
        }
        out[16 + u] = reduce(sum);
    }
    out
}

/// The same over K, at one point u. Places beyond the end count as zero.
fn extend_wide(table: &[[u32; 16]; 15], v: &[Ext], at: usize, u: usize) -> Ext {
    if u < 16 {
        return if at + u < v.len() { v[at + u] } else { ZERO };
    }
    let mut sum = [0u64; 16];
    for j in 0..16 {
        if at + j < v.len() {
            gather(&mut sum, table[u - 16][j], &v[at + j]);
        }
    }
    settle(&sum)
}

/// Fills a vector with zeros up to a multiple of 16.
fn fill(v: &mut Shares) {
    while v.0.len() % 16 != 0 {
        v.0.push(0);
    }
}

/// h(1) to h(30) in the first fold, where the vectors lie in F_q.
fn first_sums(claims: &Claims, outer: &[Ext]) -> [Ext; 30] {
    let table = extension();
    let mut sums = [[0u64; 16]; 30];
    for s in 0..outer.len() {
        let x = extend(&table, &claims.x.0, 16 * s);
        let y = extend(&table, &claims.y.0, 16 * s);
        for u in 0..30 {
            gather(&mut sums[u], mul(x[u + 1], y[u + 1]), &outer[s]);
        }
        if s % 32 == 31 {
            for u in 0..30 {
                for i in 0..16 {
                    sums[u][i] = reduce(sums[u][i]) as u64;
                }
            }
        }
    }
    let mut out = [ZERO; 30];
    for u in 0..30 {
        out[u] = settle(&sums[u]);
    }
    sums.zeroize();
    out
}

/// h(1) to h(30) in a later fold.
fn later_sums(x: &[Ext], y: &[Ext]) -> [Ext; 30] {
    let table = extension();
    let mut out = [ZERO; 30];
    for s in 0..x.len().div_ceil(16) {
        for u in 0..30 {
            let term = times(&extend_wide(&table, x, 16 * s, u + 1), &extend_wide(&table, y, 16 * s, u + 1));
            out[u] = plus(&out[u], &term);
        }
    }
    out
}

/// The vector of the values at r of the polynomials through each 16 entries.
fn fold_wide(v: &[Ext], at_r: &[Ext]) -> Vec<Ext> {
    let mut out = Vec::with_capacity(v.len().div_ceil(16));
    for s in 0..v.len().div_ceil(16) {
        let mut sum = ZERO;
        for j in 0..16 {
            if 16 * s + j < v.len() {
                sum = plus(&sum, &times(&at_r[j], &v[16 * s + j]));
            }
        }
        out.push(sum);
    }
    out
}

impl Check {
    /// Joins the claims with the weights gamma^s.
    pub fn new(mut claims: Claims, gamma: &Ext) -> Check {
        fill(&mut claims.x);
        fill(&mut claims.y);
        fill(&mut claims.z);
        let mut inner = [constant(1); 16];
        for j in 1..16 {
            inner[j] = times(&inner[j - 1], gamma);
        }
        let step = times(&inner[15], gamma);
        let mut outer = Vec::with_capacity(claims.x.0.len() / 16);
        let mut weight = constant(1);
        let mut z = ZERO;
        for s in 0..claims.x.0.len() / 16 {
            outer.push(weight);
            z = plus(&z, &times(&weight, &weigh(&inner, &claims.z.0, 16 * s)));
            weight = times(&weight, &step);
        }
        Check { claims: Some(claims), inner, x: outer, y: Vec::new(), z }
    }

    /// Whether one product is left, so that the last fold comes next.
    pub fn is_short(&self) -> bool {
        self.claims.is_none() && self.x.len() == 1
    }

    /// The party's local values of h(1) to h(30), less their masks. They lie on polynomials of degree 2f.
    pub fn ask(&self, masks: &[u32], at: usize) -> Shares {
        let sums = match &self.claims {
            Some(claims) => first_sums(claims, &self.x),
            None => later_sums(&self.x, &self.y),
        };
        let mut out = Shares::with_room(FOLD_VALUES);
        for i in 0..FOLD_VALUES {
            out.0.push(sub(sums[i / 16][i % 16], masks[at + i]));
        }
        out
    }

    /// Folds at the challenge r. h(0) follows from the claim, and the new claim is X(r) Y(r) = h(r).
    pub fn fold(&mut self, opened: &[u32], masks: &[u32], at: usize, r: &Ext) {
        let at_r = weights_at(r, 31);
        let mut first = self.z;
        let mut z = ZERO;
        for u in 1..31 {
            let h = plus(&read(opened, 16 * (u - 1)), &read(masks, at + 16 * (u - 1)));
            if u < 16 {
                first = minus(&first, &times(&self.inner[u], &h));
            }
            z = plus(&z, &times(&at_r[u], &h));
        }
        self.z = plus(&z, &times(&at_r[0], &first));
        let short = weights_at(r, 16);
        match &self.claims {
            Some(claims) => {
                self.y = Vec::with_capacity(self.x.len());
                for s in 0..self.x.len() {
                    self.x[s] = times(&self.x[s], &weigh(&short, &claims.x.0, 16 * s));
                    self.y.push(weigh(&short, &claims.y.0, 16 * s));
                }
            }
            None => {
                let (x, y) = (fold_wide(&self.x, &short), fold_wide(&self.y, &short));
                self.x.zeroize();
                self.y.zeroize();
                self.x = x;
                self.y = y;
            }
        }
        self.claims = None;
        self.inner = [constant(1); 16];
    }

    /// The last fold runs on the line from the claim at 0 to a fresh pair (a, b) at 1. It opens h(1) and h(2) less
    /// their masks.
    pub fn ask_last(&self, fresh: &[u32]) -> Shares {
        let (a, b) = (read(fresh, LAST_AT + 32), read(fresh, LAST_AT + 48));
        let far = times(&minus(&scaled(2, &a), &self.x[0]), &minus(&scaled(2, &b), &self.y[0]));
        let mut out = Shares::with_room(LAST_VALUES);
        out.0.extend_from_slice(&minus(&times(&a, &b), &read(fresh, LAST_AT)));
        out.0.extend_from_slice(&minus(&far, &read(fresh, LAST_AT + 16)));
        out
    }

    /// The shares of the three ends at the challenge r, or None at r = 0, where the pair would hide nothing.
    pub fn ends(&self, opened: &[u32], fresh: &[u32], r: &Ext) -> Option<Shares> {
        if *r == ZERO {
            return None;
        }
        let (a, b) = (read(fresh, LAST_AT + 32), read(fresh, LAST_AT + 48));
        let w = weights_at(r, 3);
        let near = plus(&read(opened, 0), &read(fresh, LAST_AT));
        let far = plus(&read(opened, 16), &read(fresh, LAST_AT + 16));
        let s = plus(&plus(&times(&w[0], &self.z), &times(&w[1], &near)), &times(&w[2], &far));
        let mut out = Shares::with_room(END_VALUES);
        out.0.extend_from_slice(&plus(&self.x[0], &times(r, &minus(&a, &self.x[0]))));
        out.0.extend_from_slice(&plus(&self.y[0], &times(r, &minus(&b, &self.y[0]))));
        out.0.extend_from_slice(&s);
        Some(out)
    }
}

/// Whether the opened ends meet: the product of the first two is the third.
pub fn ends_meet(opened: &[u32]) -> bool {
    times(&read(opened, 0), &read(opened, 16)) == read(opened, 32)
}
