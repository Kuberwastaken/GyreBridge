//! Wide masks opened on a band: the public verdict, the openings and the signature of the form that adds no MLWE term.
//!
//! An attempt of this form keeps y = floor(xi/8) - 523776 as its nonce and x = 16 (A y + 261880) + u, with no mask in
//! either. After the challenge it opens psi = xi + 8 c s1 + 8 m and psi' = x - 16 c s2 + 16 m', with m on [0, 2^15) and
//! m' on [0, 2^13). A coefficient that passes, with the same hint, under the least and the greatest mask is
//! decided in public. The others form the band. If it has at most 120 members, their masks open. An attempt
//! then passes if nothing wrapped and FIPS 204's tests pass on y. The rest of m opens only in that case.
use crate::circuit::{N1, N2};
use crate::field::Shares;
use alloc::vec::Vec;
use mldsa::ring::{Q, add, mul, sub};

/// The bits of m and of m'.
pub const MASK_BITS: u32 = 15;
/// See [MASK_BITS].
pub const MASK2_BITS: u32 = 13;
/// The largest band whose masks open. A larger band stops the attempt.
pub const CAP: usize = 120;
const BETA: i64 = 196;
const GAMMA2: i64 = 261888;
const SHIFT: i64 = 261880;
const CENTRE: i64 = 523776;
const QI: i64 = Q as i64;

/// The offset o in (-256, 0] that the opened value D fixes: the lift of x lies in [o, o + q).
pub fn offset(d: u32) -> i64 {
    d as i64 + 256 * ((QI - d as i64) / 256) - QI
}

/// The test on one coefficient of the response with its mask removed: it keeps 8 beta away from both ends of [0, q), so
/// it has not wrapped.
pub fn inside(x: i64) -> bool {
    8 * BETA <= x && x < QI - 8 * BETA
}

/// The test on one coefficient x of the low part with its mask removed, where w1 is its high bits, d the opened value of
/// its rounding and e the coefficient of c t0. None if x may have wrapped or the low part fails FIPS 204's test; else
/// whether the coefficient takes a hint.
pub fn verdict(d: u32, w1: u32, e: i64, x: i64) -> Option<bool> {
    let r = (x + w1 as i64).div_euclid(16) - SHIFT;
    let o = offset(d);
    if o + 16 * BETA <= x && x < o + QI - 16 * BETA && r.abs() < GAMMA2 - BETA {
        let bottom = if w1 == 0 { -GAMMA2 } else { -GAMMA2 + 1 };
        Some(GAMMA2 < r + e || r + e < bottom)
    } else {
        None
    }
}

/// The coefficients of the response and of the low part whose test the masks leave open, in rising order.
pub struct Band {
    /// Places among the 1,280 coefficients of psi.
    pub z: Vec<usize>,
    /// Places among the 1,536 coefficients of psi'.
    pub r: Vec<usize>,
}

impl Band {
    /// The band of one attempt, from its opened responses psi and psi' (2,816 values), its values D, its high bits and
    /// c t0.
    pub fn of(d: &[u32], w1: &[u32], e: &[i64], psi: &[u32]) -> Band {
        let (mut z, mut r) = (Vec::new(), Vec::new());
        let top = (1i64 << MASK_BITS) - 1;
        let top2 = (1i64 << MASK2_BITS) - 1;
        for i in 0..N1 {
            let v = psi[i] as i64;
            if !(inside(v - 8 * top) && inside(v)) {
                z.push(i);
            }
        }
        for k in 0..N2 {
            let v = psi[N1 + k] as i64;
            let least = verdict(d[k], w1[k], e[k], v - 16 * top2);
            let greatest = verdict(d[k], w1[k], e[k], v);
            if least.is_none() || least != greatest {
                r.push(k);
            }
        }
        Band { z, r }
    }

    /// The size of the band. Its masks open only if it is at most [CAP].
    pub fn len(&self) -> usize {
        self.z.len() + self.r.len()
    }

    /// Whether the band is empty.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Whether the masks open, or the attempt stops.
    pub fn opens(&self) -> bool {
        self.len() <= CAP
    }

    /// A party's shares of the masks on the band: m on its places in psi, then m' on its places in psi'.
    pub fn shares(&self, m: &[u32], m2: &[u32]) -> Shares {
        let mut out = Shares::with_room(self.len());
        for i in 0..self.z.len() {
            out.0.push(m[self.z[i]]);
        }
        for k in 0..self.r.len() {
            out.0.push(m2[self.r[k]]);
        }
        out
    }

    /// The public verdict, once the masks of the band have opened: every coefficient passes, with at most 55 hints. A
    /// true opening lies in the range of its mask, and any other value is read modulo that range.
    pub fn accepts(&self, d: &[u32], w1: &[u32], e: &[i64], psi: &[u32], opened: &[u32]) -> bool {
        if opened.len() != self.len() {
            return false;
        }
        let mut masks = alloc::vec![0u32; N1 + N2];
        let mut ok = true;
        for i in 0..self.z.len() {
            let value = opened[i] % (1 << MASK_BITS);
            masks[self.z[i]] = value;
        }
        for k in 0..self.r.len() {
            let value = opened[self.z.len() + k] % (1 << MASK2_BITS);
            masks[N1 + self.r[k]] = value;
        }
        for i in 0..N1 {
            ok = ok && inside(sub(psi[i], mul(8, masks[i])) as i64);
        }
        let mut hints = 0;
        for k in 0..N2 {
            let x = sub(psi[N1 + k], mul(16, masks[N1 + k])) as i64;
            match verdict(d[k], w1[k], e[k], x) {
                Some(true) => hints += 1,
                Some(false) => {}
                None => ok = false,
            }
        }
        ok && hints <= 55
    }
}

/// Adds a party's shares of the masks to its shares of xi + 8 c s1 and x - 16 c s2.
pub fn masked(responses: &mut [u32], m: &[u32], m2: &[u32]) {
    for i in 0..N1 {
        responses[i] = add(responses[i], mul(8, m[i]));
    }
    for k in 0..N2 {
        responses[N1 + k] = add(responses[N1 + k], mul(16, m2[k]));
    }
}

/// z = floor((psi - 8 m)/8) - 523776, from the opened psi and all of m, as values mod q.
pub fn response(psi: &[u32], m: &[u32]) -> Vec<u32> {
    let mut z = Vec::with_capacity(N1);
    for i in 0..N1 {
        let unmasked = sub(psi[i], mul(8, m[i] % (1 << MASK_BITS))) as i64;
        z.push((unmasked / 8 - CENTRE).rem_euclid(QI) as u32);
    }
    z
}
