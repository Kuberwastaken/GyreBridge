//! The Keccak sponge: SHAKE and SHA-3 (FIPS 202), cSHAKE256 and KMACXOF256 (SP 800-185), and TurboSHAKE (RFC 9861).
//!
//! Time depends on lengths alone.
use zeroize::Zeroize;

/// The round constants of iota.
const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];
/// The offsets of rho, by lane.
const RHO: [u32; 25] =
    [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];

/// Row y of the state after theta, rho, pi and chi, where d holds the sums of theta.
#[inline(always)]
fn keccak_row(a: &[u64; 25], d: &[u64; 5], y: usize, out: &mut [u64; 25]) {
    let mut b = [0u64; 5];
    for x in 0..5 {
        let from = (x + 3 * y) % 5;
        b[x] = (a[from + 5 * x] ^ d[from]).rotate_left(RHO[from + 5 * x]);
    }
    for x in 0..5 {
        out[x + 5 * y] = b[x] ^ (!b[(x + 1) % 5] & b[(x + 2) % 5]);
    }
}

/// One round (FIPS 202, Algorithms 1 to 6), from a into out. Lane x + 5 y holds the bits A[x, y, z].
#[inline(always)]
fn keccak_round(a: &[u64; 25], rc: u64, out: &mut [u64; 25]) {
    let mut c = [0u64; 5];
    for x in 0..5 {
        c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
    }
    let mut d = [0u64; 5];
    for x in 0..5 {
        d[x] = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
    }
    keccak_row(a, &d, 0, out);
    keccak_row(a, &d, 1, out);
    keccak_row(a, &d, 2, out);
    keccak_row(a, &d, 3, out);
    keccak_row(a, &d, 4, out);
    out[0] ^= rc;
}

/// The bytes of stack that keccak_p overwrites: twice the frame of its rounds in an optimized build, which is under
/// 512 bytes on x86-64. With no optimization they reach 7 KiB down, and debug assertions stand for that case.
#[cfg(not(lean))]
const ROUNDS_STACK: usize = if cfg!(debug_assertions) { 8192 } else { 1024 };

/// `Keccak-p[1600]` with the last rounds of the 24, for rounds up to 24. Rounds go in pairs, through a second state.
/// The stack is overwritten afterwards, since some lanes of a late round give the input back.
pub fn keccak_p(a: &mut [u64; 25], rounds: usize) {
    ct::wiped!(ROUNDS_STACK, {
        let mut e = [0u64; 25];
        if rounds % 2 == 1 {
            keccak_round(a, RC[24 - rounds], &mut e);
            *a = e;
        }
        for i in 12 - rounds / 2..12 {
            keccak_round(a, RC[2 * i], &mut e);
            keccak_round(&e, RC[2 * i + 1], a);
        }
    })
}

/// The eight bytes from place at, low end first.
#[inline(always)]
fn load(data: &[u8], at: usize) -> u64 {
    let b = &data[at..at + 8];
    (b[0] as u64)
        | (b[1] as u64) << 8
        | (b[2] as u64) << 16
        | (b[3] as u64) << 24
        | (b[4] as u64) << 32
        | (b[5] as u64) << 40
        | (b[6] as u64) << 48
        | (b[7] as u64) << 56
}

/// Writes a lane as eight bytes from place at, low end first.
#[inline(always)]
fn store(out: &mut [u8], at: usize, lane: u64) {
    let b = &mut out[at..at + 8];
    b[0] = lane as u8;
    b[1] = (lane >> 8) as u8;
    b[2] = (lane >> 16) as u8;
    b[3] = (lane >> 24) as u8;
    b[4] = (lane >> 32) as u8;
    b[5] = (lane >> 40) as u8;
    b[6] = (lane >> 48) as u8;
    b[7] = (lane >> 56) as u8;
}

/// A sponge that takes input. finish turns it into a [Stream] of output. A clone gives the same stream again, so a
/// sponge that holds a secret is cloned only to go on with inputs that differ.
#[derive(Clone)]
pub struct Xof {
    state: [u64; 25],
    rate: usize,
    rounds: usize,
    suffix: u8,
    pos: usize,
}

/// A sponge that gives output. It has no Clone, so that a copy does not repeat its bytes.
pub struct Stream {
    state: [u64; 25],
    rate: usize,
    rounds: usize,
    pos: usize,
}

impl Xof {
    /// The byte suffix holds the bits of the domain and the first bit of the padding.
    fn new(rate: usize, rounds: usize, suffix: u8) -> Self {
        Self { state: [0; 25], rate, rounds, suffix, pos: 0 }
    }

    /// SHAKE128, the function G of FIPS 204.
    pub fn shake128() -> Self {
        Self::new(168, 24, 0x1f)
    }

    /// SHAKE256, the function H of FIPS 204.
    pub fn shake256() -> Self {
        Self::new(136, 24, 0x1f)
    }

    /// SHA3-224, whose digest is the first 28 bytes of the stream.
    pub fn sha3_224() -> Self {
        Self::new(144, 24, 0x06)
    }

    /// SHA3-256, whose digest is the first 32 bytes of the stream.
    pub fn sha3_256() -> Self {
        Self::new(136, 24, 0x06)
    }

    /// SHA3-384, whose digest is the first 48 bytes of the stream.
    pub fn sha3_384() -> Self {
        Self::new(104, 24, 0x06)
    }

    /// SHA3-512, whose digest is the first 64 bytes of the stream.
    pub fn sha3_512() -> Self {
        Self::new(72, 24, 0x06)
    }

    /// TurboSHAKE128 with a domain byte from 0x01 to 0x7f.
    pub fn turbo_shake128(domain: u8) -> Self {
        assert!(1 <= domain && domain <= 0x7f);
        Self::new(168, 12, domain)
    }

    /// TurboSHAKE256 with a domain byte from 0x01 to 0x7f.
    pub fn turbo_shake256(domain: u8) -> Self {
        assert!(1 <= domain && domain <= 0x7f);
        Self::new(136, 12, domain)
    }

    /// cSHAKE256 with a function name and a customization string. With both empty it is SHAKE256.
    pub fn cshake256(name: &[u8], custom: &[u8]) -> Self {
        if name.is_empty() && custom.is_empty() {
            return Self::shake256();
        }
        let mut x = Self::new(136, 24, 0x04);
        x.absorb(&[1, 136]);
        x.absorb_string(name);
        x.absorb_string(custom);
        x.fill_block();
        x
    }

    /// cSHAKE256 with no function name, under a label that is not empty. Distinct labels give independent functions, apart from
    /// SHAKE256 too, so a protocol takes one label for each purpose.
    pub fn labelled(label: &[u8]) -> Self {
        assert!(!label.is_empty());
        Self::cshake256(&[], label)
    }

    /// KMAC256 up to its message, which right_encode(L) must follow. finish_kmac_xof uses L = 0 (KMACXOF256).
    pub fn kmac256(key: &[u8], custom: &[u8]) -> Self {
        let mut x = Self::cshake256(&[0x4b, 0x4d, 0x41, 0x43], custom);
        x.absorb(&[1, 136]);
        x.absorb_string(key);
        x.fill_block();
        x
    }

    /// Appends right_encode(0) and turns to output.
    pub fn finish_kmac_xof(mut self) -> Stream {
        self.absorb(&[0, 1]);
        self.finish()
    }

    /// Appends left_encode(x): the number of bytes of x, then x with its high end first.
    pub fn absorb_number(&mut self, x: u64) {
        let mut n: usize = 1;
        while n < 8 && (x >> (8 * n)) != 0 {
            n += 1;
        }
        let mut bytes = [0u8; 9];
        bytes[0] = n as u8;
        for i in 0..n {
            bytes[1 + i] = (x >> (8 * (n - 1 - i))) as u8;
        }
        self.absorb(&bytes[..n + 1]);
    }

    /// Appends encode_string(s): the length of s in bits, then s. It takes fewer than 2^61 bytes.
    pub fn absorb_string(&mut self, s: &[u8]) {
        self.absorb_number(8 * s.len() as u64);
        self.absorb(s);
    }

    /// Appends zeros up to the end of the block, as bytepad does.
    fn fill_block(&mut self) {
        if self.pos != 0 {
            keccak_p(&mut self.state, self.rounds);
            self.pos = 0;
        }
    }

    fn xor(&mut self, at: usize, byte: u8) {
        self.state[at / 8] ^= (byte as u64) << (8 * (at % 8));
    }

    /// Appends data to the input, eight bytes at a time where the place allows.
    pub fn absorb(&mut self, data: &[u8]) {
        let mut at = 0;
        while at < data.len() {
            if self.pos % 8 == 0 && data.len() - at >= 8 {
                self.state[self.pos / 8] ^= load(data, at);
                at += 8;
                self.pos += 8;
            } else {
                self.xor(self.pos, data[at]);
                at += 1;
                self.pos += 1;
            }
            if self.pos == self.rate {
                keccak_p(&mut self.state, self.rounds);
                self.pos = 0;
            }
        }
    }

    /// Appends data and hands the sponge back.
    #[must_use]
    pub fn with(mut self, data: &[u8]) -> Self {
        self.absorb(data);
        self
    }

    /// Zeroes the state. A dropped sponge is cleared this way.
    pub(crate) fn clear(&mut self) {
        self.state.zeroize();
    }

    /// Pads the input and turns to output.
    pub fn finish(mut self) -> Stream {
        self.xor(self.pos, self.suffix);
        self.xor(self.rate - 1, 0x80);
        keccak_p(&mut self.state, self.rounds);
        Stream { state: self.state, rate: self.rate, rounds: self.rounds, pos: 0 }
    }

    /// The first 32 bytes of the output.
    pub fn digest32(self) -> [u8; 32] {
        let mut out = [0; 32];
        let mut stream = self.finish();
        stream.squeeze(&mut out);
        out
    }

    /// The first 64 bytes of the output.
    pub fn digest64(self) -> [u8; 64] {
        let mut out = [0; 64];
        let mut stream = self.finish();
        stream.squeeze(&mut out);
        out
    }
}

impl Stream {
    /// Zeroes the state. A dropped sponge is cleared this way.
    pub(crate) fn clear(&mut self) {
        self.state.zeroize();
    }

    /// The next byte.
    pub fn byte(&mut self) -> u8 {
        if self.pos == self.rate {
            keccak_p(&mut self.state, self.rounds);
            self.pos = 0;
        }
        let byte = (self.state[self.pos / 8] >> (8 * (self.pos % 8))) as u8;
        self.pos += 1;
        byte
    }

    /// Fills out with the next bytes, eight at a time where the place allows.
    pub fn squeeze(&mut self, out: &mut [u8]) {
        let mut at = 0;
        while at < out.len() {
            if self.pos == self.rate {
                keccak_p(&mut self.state, self.rounds);
                self.pos = 0;
            }
            if self.pos % 8 == 0 && out.len() - at >= 8 {
                store(out, at, self.state[self.pos / 8]);
                at += 8;
                self.pos += 8;
            } else {
                out[at] = (self.state[self.pos / 8] >> (8 * (self.pos % 8))) as u8;
                at += 1;
                self.pos += 1;
            }
        }
    }
}
