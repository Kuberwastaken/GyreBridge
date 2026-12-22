//! Interpolation over public points of F_q, and decoding of shares with errors.
use crate::field::{Shares, inverse};
use alloc::vec::Vec;
use mldsa::ring::{add, mul, reduce, sub};

/// The Lagrange weights that give a polynomial's value at a point from its values at distinct points.
pub fn weights(points: &[u32], at: u32) -> Vec<u32> {
    let mut out = Vec::with_capacity(points.len());
    for i in 0..points.len() {
        let mut above = 1;
        let mut below = 1;
        for j in 0..points.len() {
            if j != i {
                above = mul(above, sub(at, points[j]));
                below = mul(below, sub(points[i], points[j]));
            }
        }
        out.push(mul(above, inverse(below)));
    }
    out
}

/// The sum of weight i times vector i, on len coordinates.
pub fn combine(weights: &[u32], vectors: &[Shares], len: usize) -> Shares {
    let mut sum = alloc::vec![0u64; len];
    for i in 0..weights.len() {
        let w = weights[i] as u64;
        let v = &vectors[i].0;
        for c in 0..len {
            sum[c] = sum[c].wrapping_add(w.wrapping_mul(v[c] as u64));
        }
        if i % 32 == 31 {
            for c in 0..len {
                sum[c] = reduce(sum[c]) as u64;
            }
        }
    }
    let mut out = Shares::with_room(len);
    for c in 0..len {
        out.0.push(reduce(sum[c]));
    }
    zeroize::Zeroize::zeroize(&mut sum);
    out
}

/// The value at x of the polynomial with these coefficients, low first.
fn evaluate(coefficients: &[u32], x: u32) -> u32 {
    let mut value = 0;
    for j in 0..coefficients.len() {
        value = add(mul(value, x), coefficients[coefficients.len() - 1 - j]);
    }
    value
}

/// Scales row r of a flat system so that column c holds 1, and clears that column in the other rows.
fn eliminate(mut rows: Vec<u32>, width: usize, r: usize, c: usize) -> Vec<u32> {
    let scale = inverse(rows[r * width + c]);
    for k in 0..width {
        rows[r * width + k] = mul(rows[r * width + k], scale);
    }
    for i in 0..rows.len() / width {
        let factor = rows[i * width + c];
        if i != r && factor != 0 {
            for k in 0..width {
                rows[i * width + k] = sub(rows[i * width + k], mul(factor, rows[r * width + k]));
            }
        }
    }
    rows
}

/// One solution of a linear system, if it has one. Each row holds the coefficients and then the right side.
fn solve(mut rows: Vec<u32>, unknowns: usize) -> Vec<u32> {
    let width = unknowns + 1;
    let count = rows.len() / width;
    let mut solution = alloc::vec![0; unknowns];
    let mut pivots = Vec::new();
    for c in 0..unknowns {
        let used = pivots.len();
        let mut found = count;
        for i in used..count {
            if found == count && rows[i * width + c] != 0 {
                found = i;
            }
        }
        if found < count {
            for k in 0..width {
                rows.swap(used * width + k, found * width + k);
            }
            rows = eliminate(rows, width, used, c);
            pivots.push(c);
        }
    }
    for r in 0..pivots.len() {
        solution[pivots[r]] = rows[r * width + unknowns];
    }
    solution
}

/// Marks the places of false values by the method of Berlekamp and Welch, if they number at most (m - f - 1)/2. It
/// solves P(x) = y E(x) for a monic E of that degree. A place whose value is false is a root of E.
fn suspects(points: &[u32], values: &[u32], f: usize) -> Vec<bool> {
    let e = (points.len() - f - 1) / 2;
    let mut rows = Vec::new();
    for i in 0..points.len() {
        let mut power = 1;
        for _ in 0..e + f + 1 {
            rows.push(power);
            power = mul(power, points[i]);
        }
        power = 1;
        for _ in 0..e {
            rows.push(sub(0, mul(values[i], power)));
            power = mul(power, points[i]);
        }
        rows.push(mul(values[i], power));
    }
    let mut locator = solve(rows, 2 * e + f + 1)[e + f + 1..].to_vec();
    locator.push(1);
    // Any f + 1 places off the roots of E hold true values, and fix the polynomial.
    let (mut xs, mut ys) = (Vec::new(), Vec::new());
    for i in 0..points.len() {
        if xs.len() <= f && evaluate(&locator, points[i]) != 0 {
            xs.push(points[i]);
            ys.push(values[i]);
        }
    }
    let mut out = Vec::new();
    for i in 0..points.len() {
        let w = weights(&xs, points[i]);
        let mut expected = 0;
        for j in 0..xs.len() {
            expected = add(expected, mul(w[j], ys[j]));
        }
        out.push(expected != values[i]);
    }
    out
}

/// A coordinate at which some vector leaves the polynomials through the first f + 1, or len if none does.
fn mismatch(points: &[u32], vectors: &[Shares], f: usize, len: usize) -> usize {
    let mut found = len;
    for i in f + 1..points.len() {
        if found == len {
            let expected = combine(&weights(&points[..f + 1], points[i]), vectors, len);
            for c in 0..len {
                if found == len && ct::open(expected.0[c] != vectors[i].0[c]) {
                    found = c;
                }
            }
        }
    }
    found
}

/// Coordinate c of each vector, less the polynomial through the first f + 1. It depends on the errors alone.
fn syndrome(points: &[u32], vectors: &[Shares], f: usize, c: usize) -> Vec<u32> {
    let mut out = Vec::new();
    for i in 0..points.len() {
        let w = weights(&points[..f + 1], points[i]);
        let mut gap = vectors[i].0[c];
        for j in 0..f + 1 {
            gap = sub(gap, mul(w[j], vectors[j].0[c]));
        }
        out.push(ct::open(gap));
    }
    out
}

/// Drops false vectors until the rest lie on polynomials of degree f. It gives the rest if 2f + 1 or more remain.
/// Branches read the errors alone.
pub fn decode(
    points: Vec<u32>,
    vectors: Vec<Shares>,
    f: usize,
    len: usize,
) -> Option<(Vec<u32>, Vec<Shares>)> {
    let (mut points, mut vectors) = (points, vectors);
    let mut settled = false;
    let mut stuck = false;
    while !settled && !stuck && points.len() > 2 * f {
        let c = mismatch(&points, &vectors, f, len);
        if c == len {
            settled = true;
        } else {
            let bad = suspects(&points, &syndrome(&points, &vectors, f, c), f);
            let (mut xs, mut vs) = (Vec::new(), Vec::new());
            for i in 0..points.len() {
                if !bad[i] {
                    xs.push(points[i]);
                    vs.push(Shares(vectors[i].0.clone()));
                }
            }
            stuck = xs.len() == points.len();
            points = xs;
            vectors = vs;
        }
    }
    if settled { Some((points, vectors)) } else { None }
}
