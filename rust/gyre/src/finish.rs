//! The steps of an attempt on a message: three openings (four in the wide form) with a public test, and no product.
use crate::band::{self, Band};
use crate::circuit::{CENTRE, N1, N2, Ready, SHIFT, apply};
use crate::field::Shares;
use alloc::boxed::Box;
use alloc::vec::Vec;
use mldsa::ring::{Poly, Q, add, centre, intt, lifted, mul, multiply_out, ntt, product, sub};
use mldsa::round::power2rounds;
use mldsa::{PublicKey, Set, hash, sample};
use zeroize::Zeroize;

const SET: Set = Set::MlDsa65;
const BETA: u32 = 196;
const GAMMA2: i32 = 261888;
/// The values that the three openings take: E - 1 five to a value, the responses, and m + 288 two to a value.
pub const DIGIT_VALUES: usize = 308;
/// See [DIGIT_VALUES].
pub const RESPONSE_VALUES: usize = N1 + N2;
/// See [DIGIT_VALUES].
pub const MASK_VALUES: usize = N1 / 2;
/// Bytes of a public key and of a signature.
pub const PK_BYTES: usize = 1952;
/// See [PK_BYTES].
pub const SIG_BYTES: usize = 3309;

/// The public key with all of t. Only [Key::new] writes its fields, so two keys with one rho and t agree in all.
///
/// ```
/// fn read(key: &mut gyre::finish::Key) -> u32 { key.t()[0] }
/// ```
/// ```compile_fail
/// fn write(key: &mut gyre::finish::Key) { key.t[0] = 1 }
/// ```
/// ```compile_fail
/// fn write(key: &mut gyre::finish::Key) { key.rho[0] = 1 }
/// ```
/// ```compile_fail
/// fn write(key: &mut gyre::finish::Key) { key.encoded[0] = 1 }
/// ```
/// ```compile_fail
/// fn write(key: &mut gyre::finish::Key) { key.stock.tr[0] = 1 }
/// ```
#[derive(Clone)]
pub struct Key {
    pub(crate) rho: [u8; 32],
    pub(crate) t: Vec<u32>,
    pub(crate) encoded: Vec<u8>,
    pub(crate) stock: Box<PublicKey>,
    low: [Poly; 6],
}

/// Element i of a flat vector.
fn element(v: &[u32], i: usize) -> Poly {
    let mut out = [0; 256];
    for j in 0..256 {
        out[j] = v[256 * i + j];
    }
    out
}

/// Whether all values lie below the bound.
fn below(v: &[u32], bound: u32) -> bool {
    let mut ok = true;
    for i in 0..v.len() {
        if v[i] >= bound {
            ok = false;
        }
    }
    ok
}

impl Key {
    /// The key of rho and t, or None unless t has 1,536 values below q.
    pub fn new(rho: &[u8; 32], t: &[u32]) -> Option<Key> {
        if t.len() != N2 || !below(t, Q) {
            return None;
        }
        let mut high = [[0; 256]; 6];
        let mut low = [[0; 256]; 6];
        for i in 0..6 {
            let (t1, t0) = power2rounds(&element(t, i));
            high[i] = t1;
            low[i] = lifted(&t0);
            ntt(&mut low[i]);
        }
        let mut encoded = alloc::vec![0; PK_BYTES];
        mldsa::encode::pk_encode(SET, rho, &high, &mut encoded);
        let stock = Box::new(PublicKey::expand(SET, &encoded)?);
        Some(Key { rho: *rho, t: t.to_vec(), encoded, stock, low })
    }

    /// The seed of the matrix.
    pub fn rho(&self) -> &[u8; 32] {
        &self.rho
    }

    /// t = A s1 + s2.
    pub fn t(&self) -> &[u32] {
        &self.t
    }

    /// The key as FIPS 204 encodes it.
    pub fn encoded(&self) -> &[u8] {
        &self.encoded
    }

    /// The same with its matrix expanded.
    pub fn stock(&self) -> &PublicKey {
        &self.stock
    }

    /// mu for a message under a context, or None for a context above 255 bytes.
    pub fn mu(&self, context: &[u8], message: &[u8]) -> Option<[u8; 64]> {
        hash::mu(&self.stock.tr, context, message)
    }
}

/// The seed that 16 opened values of 16 bits spell.
pub fn seed_of(opened: &[u32]) -> [u8; 32] {
    let mut rho = [0; 32];
    for j in 0..16 {
        rho[2 * j] = (opened[j] % 256) as u8;
        rho[2 * j + 1] = (opened[j] / 256 % 256) as u8;
    }
    rho
}

/// The shares of t = A s1 + s2.
pub fn public_vector(a: &mldsa::Matrix, s1: &[u32], s2: &[u32]) -> Shares {
    let mut t = apply(a, s1);
    for c in 0..N2 {
        t.0[c] = add(t.0[c], s2[c]);
    }
    t
}

/// The transforms of a party's shares of s1 and of s2 = t - A s1, one after the other.
pub fn transformed(key: &Key, s1: &[u32]) -> Shares {
    let a_s1 = apply(&key.stock.a, s1);
    let mut flat = Shares::with_room(N1 + N2);
    for c in 0..N1 {
        flat.0.push(s1[c]);
    }
    for c in 0..N2 {
        flat.0.push(sub(key.t[c], a_s1.0[c]));
    }
    for i in 0..11 {
        let mut p = element(&flat.0, i);
        ntt(&mut p);
        for j in 0..256 {
            flat.0[256 * i + j] = p[j];
        }
        p.zeroize();
    }
    flat
}

/// First opening: E - 1, five digits of base 16 to a value.
pub fn digits(ready: &Ready) -> Shares {
    let mut out = Shares::zeros(DIGIT_VALUES);
    for c in 0..N2 {
        let place = 1 << (4 * (c % 5));
        out.0[c / 5] = add(out.0[c / 5], mul(sub(ready.e.0[c], 1), place));
    }
    out
}

/// The high bits, the commitment hash and the transform of the challenge.
pub struct Challenge {
    w1: [Poly; 6],
    hash: [u8; 64],
    c: Poly,
}

/// w1 = E - D mod 16 and its challenge.
pub fn challenge(mu: &[u8; 64], d: &[u32], opened: &[u32]) -> Challenge {
    let mut w1 = [[0; 256]; 6];
    for c in 0..N2 {
        let digit = (opened[c / 5] >> (4 * (c % 5))) % 16;
        w1[c / 256][c % 256] = (digit + 17 - d[c] % 16) % 16;
    }
    let hash = hash::commitment_hash(SET, mu, &w1);
    let mut c = sample::challenge(SET, &hash);
    ntt(&mut c);
    Challenge { w1, hash, c }
}

/// Second opening: psi = xi + 8 c s1, and then psi' = x - 16 c s2. The key share comes from [transformed].
pub fn responses(share: &[u32], ready: &Ready, challenge: &Challenge) -> Shares {
    let mut out = Shares::with_room(RESPONSE_VALUES);
    for i in 0..11 {
        let mut s = element(share, i);
        let mut cs = product(&challenge.c, &s);
        intt(&mut cs);
        for j in 0..256 {
            if i < 5 {
                out.0.push(add(ready.xi.0[256 * i + j], mul(8, cs[j])));
            } else {
                out.0.push(sub(ready.x.0[256 * (i - 5) + j], mul(16, cs[j])));
            }
        }
        s.zeroize();
        cs.zeroize();
    }
    out
}

/// The public test. psi has not wrapped; v = LowBits(A z - c t) + m' passes the stock test for every m' on [-9, 8];
/// and at most 55 coordinates can take a hint.
pub fn accepts(key: &Key, challenge: &Challenge, opened: &[u32]) -> bool {
    let mut ok = true;
    for c in 0..N1 {
        if opened[c] < 8 * BETA || opened[c] >= Q - 8 * BETA {
            ok = false;
        }
    }
    let mut hints = 0;
    for i in 0..6 {
        let ct0 = multiply_out(&challenge.c, &key.low[i]);
        for j in 0..256 {
            let v = ((opened[N1 + 256 * i + j] + challenge.w1[i][j]) / 16) as i32 - SHIFT as i32;
            let near = v + centre(ct0[j]);
            if v < -261683 || v > 261682 {
                ok = false;
            }
            if near + 9 > GAMMA2 || near - 8 <= -GAMMA2 {
                hints += 1;
            }
        }
    }
    ok && hints <= 55
}

/// Third opening, for an accepted attempt alone: m + 288, two digits of base 1024 to a value.
pub fn mask(ready: &Ready) -> Shares {
    let mut out = Shares::with_room(MASK_VALUES);
    for g in 0..MASK_VALUES {
        out.0.push(add(add(ready.m.0[2 * g], 288), mul(add(ready.m.0[2 * g + 1], 288), 1024)));
    }
    out
}

/// The signature with z = floor(psi/8) - CENTRE - m, or None if the opened values give none.
pub fn signature(key: &Key, challenge: &Challenge, psi: &[u32], opened: &[u32]) -> Option<Vec<u8>> {
    let mut z = [[0; 256]; 5];
    for c in 0..N1 {
        let raised = (opened[c / 2] >> (10 * (c % 2))) % 1024;
        z[c / 256][c % 256] = sub(add(psi[c] / 8, 288), CENTRE + raised);
    }
    let mut sig = alloc::vec![0; SIG_BYTES];
    if key.stock.assemble(&challenge.hash, &z, &challenge.w1, &mut sig) { Some(sig) } else { None }
}

/// What the responses of a wide attempt leave in doubt, with all that the verdict reads.
pub struct Doubt {
    d: Vec<u32>,
    w1: Vec<u32>,
    e: Vec<i64>,
    psi: Vec<u32>,
    band: Band,
}

impl Doubt {
    /// The band of an attempt with the opened values d, from its opened responses.
    pub fn new(key: &Key, challenge: &Challenge, d: &[u32], psi: &[u32]) -> Doubt {
        let (mut w1, mut e) = (Vec::with_capacity(N2), Vec::with_capacity(N2));
        for i in 0..6 {
            let ct0 = multiply_out(&challenge.c, &key.low[i]);
            for j in 0..256 {
                w1.push(challenge.w1[i][j]);
                e.push(centre(ct0[j]) as i64);
            }
        }
        let band = Band::of(d, &w1, &e, psi);
        Doubt { d: d.to_vec(), w1, e, psi: psi.to_vec(), band }
    }

    /// Whether the band is small enough to open. If not, the attempt stops.
    pub fn goes_on(&self) -> bool {
        self.band.opens()
    }

    /// The number of masks that open. None opens if the band is too large.
    pub fn opens(&self) -> usize {
        if self.band.opens() { self.band.len() } else { 0 }
    }

    /// Third opening of the wide form: the masks on the band.
    pub fn masks(&self, ready: &Ready) -> Shares {
        if self.band.opens() { self.band.shares(&ready.m.0, &ready.m2.0) } else { Shares::zeros(0) }
    }

    /// The verdict on the opened masks of the band.
    pub fn accepts(&self, opened: &[u32]) -> bool {
        self.band.opens() && self.band.accepts(&self.d, &self.w1, &self.e, &self.psi, opened)
    }

    /// The signature from all of m, or None if the opened values give none.
    pub fn signature(&self, key: &Key, challenge: &Challenge, m: &[u32]) -> Option<Vec<u8>> {
        let flat = band::response(&self.psi, m);
        let mut z = [[0; 256]; 5];
        for i in 0..5 {
            z[i] = element(&flat, i);
        }
        let mut sig = alloc::vec![0; SIG_BYTES];
        if key.stock.assemble(&challenge.hash, &z, &challenge.w1, &mut sig) { Some(sig) } else { None }
    }
}
