//! The work on shares before a message: one attempt in ten rounds, and key generation in two.
//!
//! Each function is linear in shared values, with public coefficients. A share of the constant 1 is 1. The functions
//! therefore run alike on one party's Shamir shares and on the values themselves. Only opened values steer a branch.
use crate::field::{HALF, Shares, inverse_cube_root, inverses, is_non_residue, roots};
use alloc::vec::Vec;
use mldsa::ring::{Matrix, Q, add, mul, reduce, sub};

/// Coefficients of a vector of l ring elements.
pub const N1: usize = 1280;
/// Coefficients of a vector of k ring elements.
pub const N2: usize = 1536;
/// Numbers of 23 bits, with 14 spares.
const SLOTS: usize = N1 + N2 + 14;
/// The place where the bits for m start.
const M_BITS: usize = 23 * SLOTS;
/// Two trits for each coefficient of a pair of vectors.
const TRITS: usize = 2 * (N1 + N2);

/// How an attempt masks what it opens. The number of a form enters the name of a task, so other widths or another cap
/// on the band must take a new number.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Form {
    /// Short masks inside the nonce and the commitment, with 576 and 18 values.
    Short,
    /// Wide masks on the responses, of 15 and 13 bits, which open on a band (see the module band).
    Wide,
}

/// Where the bits for m' and for u start, the count of all bits, the trits drawn, and the places on the tape.
#[derive(Clone, Copy)]
struct Layout {
    m2_bits: usize,
    u_bits: usize,
    bits: usize,
    trits: usize,
    trit_at: usize,
    trit_mask_at: usize,
    scale_at: usize,
    slot_mask_at: usize,
    group_at: usize,
}

fn layout(form: Form) -> Layout {
    let (width, width2, trits) = if form == Form::Short { (6, 1, TRITS + 3) } else { (15, 13, 0) };
    let m2_bits = M_BITS + width * N1;
    let u_bits = m2_bits + width2 * N2;
    let bits = u_bits + 4 * N2;
    let trit_at = bits + 3;
    let scale_at = trit_at + 2 * trits;
    let (slot_mask_at, group_at) = (scale_at + SLOTS, scale_at + 3 * SLOTS);
    let trit_mask_at = trit_at + trits;
    Layout { m2_bits, u_bits, bits, trits, trit_at, trit_mask_at, scale_at, slot_mask_at, group_at }
}

/// The fresh values that an attempt takes.
pub fn attempt_values(form: Form) -> usize {
    layout(form).group_at + 24 * N2
}

/// The rounds of an attempt before its message.
pub const ATTEMPT_ROUNDS: usize = 10;
/// The bits of rho with 8 spares, and the trits of a key with 8 spares.
const KEY_BITS: usize = 256 + 8;
const KEY_TRITS: usize = TRITS + 8;
/// The fresh values that key generation takes.
pub const KEY_VALUES: usize = KEY_BITS + 2 * KEY_TRITS;
/// The rounds of key generation before its check.
pub const KEY_ROUNDS: usize = 2;
/// floor(q / 16), which centres the nonce.
pub const CENTRE: u32 = 523776;
/// The shift that keeps an accepted low part away from the ends of [0, q).
pub const SHIFT: u32 = 261880;

/// One call of the arithmetic black box. It opens x_i y_i - l_i for each i, and then the plain values.
pub struct Round {
    /// Left factors.
    pub x: Shares,
    /// Right factors.
    pub y: Shares,
    /// Masks, or zero where a product opens whole.
    pub l: Shares,
    /// Values that open as they are.
    pub plain: Shares,
}

impl Round {
    fn with_room(n: usize) -> Round {
        Round {
            x: Shares::with_room(n),
            y: Shares::with_room(n),
            l: Shares::with_room(n),
            plain: Shares::zeros(0),
        }
    }

    fn push(&mut self, x: u32, y: u32, l: u32) {
        self.x.0.push(x);
        self.y.0.push(y);
        self.l.0.push(l);
    }

    /// The number of values that the call opens.
    pub fn opens(&self) -> usize {
        self.x.0.len() + self.plain.0.len()
    }
}

/// The number with the len bits from place at, low bit first, for len up to 23.
fn number(bits: &[u32], at: usize, len: usize) -> u32 {
    let mut sum: u64 = 0;
    for i in 0..len {
        sum += (bits[at + i] as u64) << i;
    }
    reduce(sum)
}

/// The sum of the len bits from place at.
fn ones(bits: &[u32], at: usize, len: usize) -> u32 {
    let mut sum: u64 = 0;
    for i in 0..len {
        sum += bits[at + i] as u64;
    }
    reduce(sum)
}

/// The products that n masked openings give: opened + mask.
fn products(opened: &[u32], from: usize, tape: &[u32], at: usize, n: usize) -> Shares {
    let mut out = Shares::with_room(n);
    for i in 0..n {
        out.0.push(add(opened[from + i], tape[at + i]));
    }
    out
}

/// Round 1: the squares of bits values open whole, and those of trits values open under masks.
fn squares(tape: &[u32], bits: usize, trits: usize) -> Round {
    let mut round = Round::with_room(bits + trits);
    for i in 0..bits {
        round.push(tape[i], tape[i], 0);
    }
    for i in 0..trits {
        round.push(tape[bits + i], tape[bits + i], tape[bits + trits + i]);
    }
    round
}

/// The bits (1 + a/s)/2, for s the small root of a^2, from the first need nonzero squares among drawn.
fn bits_of(tape: &[u32], opened: &[u32], drawn: usize, need: usize) -> Option<Shares> {
    let mut places = Vec::with_capacity(drawn);
    let mut kept = Vec::with_capacity(drawn);
    let mut square = true;
    let found = roots(opened, drawn);
    for i in 0..drawn {
        if mul(found[i], found[i]) != opened[i] {
            square = false;
        }
        if found[i] != 0 {
            places.push(i);
            kept.push(found[i]);
        }
    }
    if !square || places.len() < need {
        return None;
    }
    let scales = inverses(&kept);
    let mut bits = Shares::with_room(need);
    for i in 0..need {
        bits.0.push(mul(add(1, mul(tape[places[i]], scales[i])), HALF));
    }
    Some(bits)
}

/// The trits (t/s - t^2/s^2)/1898495, for s a cube root of t^3. The divisor is a root of -3, with inverse 4954113.
fn trits_of(tape: &[u32], at: usize, square: &[u32], opened: &[u32], from: usize) -> Option<Shares> {
    let mut trits = Shares::with_room(square.len());
    let mut cubes = true;
    for i in 0..square.len() {
        let cube = opened[from + i];
        if cube != 0 {
            match inverse_cube_root(cube) {
                Some(r) => trits.0.push(mul(sub(mul(tape[at + i], r), mul(square[i], mul(r, r))), 4954113)),
                None => cubes = false,
            }
        }
    }
    if !cubes || trits.0.len() < TRITS { None } else { Some(trits) }
}

/// Three times trit 2c plus trit 2c + 1, which is uniform on [-4, 4].
fn small(trits: &[u32], c: usize) -> u32 {
    add(mul(3, trits[2 * c]), trits[2 * c + 1])
}

/// The product A v for a flat vector v.
pub fn apply(a: &Matrix, v: &[u32]) -> Shares {
    let mut input = [[0u32; 256]; 5];
    for c in 0..N1 {
        input[c / 256][c % 256] = v[c];
    }
    let mut output = [[0u32; 256]; 6];
    a.times(&input, &mut output);
    let mut out = Shares::with_room(N2);
    for c in 0..N2 {
        out.0.push(output[c / 256][c % 256]);
    }
    zeroize::Zeroize::zeroize(&mut input);
    zeroize::Zeroize::zeroize(&mut output);
    out
}

/// Round 2: a (296 + S) and a (941781 + S') for each slot, then the cubes. S counts the ones among bits 13 to 22, and
/// S' adds the zeros among bits 0 to 12. The product of the two factors is a non-residue exactly if the slot is below q.
fn slot_factors(at: &Layout, tape: &[u32], bits: &[u32], square: &[u32]) -> Round {
    let mut round = Round::with_room(2 * SLOTS + square.len());
    for s in 0..SLOTS {
        let top = ones(bits, 23 * s + 13, 10);
        let low = ones(bits, 23 * s, 13);
        round.push(tape[at.scale_at + s], add(296, top), tape[at.slot_mask_at + 2 * s]);
        round.push(tape[at.scale_at + s], sub(add(941794, top), low), tape[at.slot_mask_at + 2 * s + 1]);
    }
    for i in 0..square.len() {
        round.push(tape[at.trit_at + i], square[i], 0);
    }
    round
}

/// Round 3: the product of each slot's two scaled factors opens whole.
fn slot_tests(scaled: &[u32]) -> Round {
    let mut round = Round::with_room(SLOTS);
    for s in 0..SLOTS {
        round.push(scaled[2 * s], scaled[2 * s + 1], 0);
    }
    round
}

/// The places of the first bits of the slots that pass, if enough do.
fn kept_slots(opened: &[u32]) -> Option<Vec<usize>> {
    let mut kept = Vec::with_capacity(SLOTS);
    for s in 0..SLOTS {
        if is_non_residue(opened[s]) {
            kept.push(23 * s);
        }
    }
    if kept.len() < N1 + N2 { None } else { Some(kept) }
}

/// What an attempt keeps for its message.
pub struct Ready {
    /// The wide nonce, uniform mod q.
    pub xi: Shares,
    /// The mask m, on [-288, 287] in the short form and on [0, 2^15) in the wide form.
    pub m: Shares,
    /// The mask m' on [0, 2^13) in the wide form. The short form keeps it inside x alone.
    pub m2: Shares,
    /// 16 (A (y - m) + m' + SHIFT) + u in the short form, and 16 (A y + SHIFT) + u in the wide form.
    pub x: Shares,
    /// The digit E on [1, 16], with w1 = E - D mod 16.
    pub e: Shares,
    /// The opened value D = x - R.
    pub d: Vec<u32>,
}

impl Ready {
    /// Erases the shares of an attempt that has met its message.
    pub fn spend(&mut self) {
        self.xi = Shares::zeros(0);
        self.m = Shares::zeros(0);
        self.m2 = Shares::zeros(0);
        self.x = Shares::zeros(0);
        self.e = Shares::zeros(0);
    }
}

/// An attempt on its way through the ten rounds.
pub struct Attempt {
    form: Form,
    at: Layout,
    taken: usize,
    tape: Shares,
    bits: Shares,
    square: Shares,
    scaled: Shares,
    trits: Shares,
    kept: Vec<usize>,
    groups: Shares,
    ready: Ready,
}

/// Whether the pair of bits (b, c) with product bc lies above, and whether it equals, the public digit.
fn compare(b: u32, c: u32, bc: u32, digit: u32) -> (u32, u32) {
    if digit == 0 {
        (sub(add(b, c), bc), add(sub(sub(1, b), c), bc))
    } else if digit == 1 {
        (b, sub(c, bc))
    } else if digit == 2 {
        (bc, sub(b, bc))
    } else {
        (0, bc)
    }
}

impl Attempt {
    /// Starts an attempt on attempt_values(form) fresh values.
    pub fn new(form: Form, tape: Shares) -> Attempt {
        let (xi, m, x, e) = (Shares::zeros(0), Shares::zeros(0), Shares::zeros(0), Shares::zeros(0));
        let m2 = Shares::zeros(0);
        Attempt {
            form,
            at: layout(form),
            taken: 0,
            tape,
            bits: Shares::zeros(0),
            square: Shares::zeros(0),
            scaled: Shares::zeros(0),
            trits: Shares::zeros(0),
            kept: Vec::new(),
            groups: Shares::with_room(24 * N2),
            ready: Ready { xi, m, m2, x, e, d: Vec::new() },
        }
    }

    /// Bit i of R at coordinate c.
    fn r(&self, c: usize, i: usize) -> u32 {
        self.bits.0[self.kept[N1 + c] + i]
    }

    /// Bit i of u at coordinate c.
    fn u(&self, c: usize, i: usize) -> u32 {
        self.bits.0[self.at.u_bits + 4 * c + i]
    }

    /// The product of group g at coordinate c.
    fn group(&self, g: usize, c: usize) -> u32 {
        self.groups.0[g * N2 + c]
    }

    /// floor((q - D)/2^8). The subtraction x - R wrapped, up to a public offset, if R is at least 2^8 times this.
    fn cell(&self, c: usize) -> u32 {
        (Q - self.ready.d[c]) / 256
    }

    /// Whether bits 2j + 10 and 2j + 9 of R lie above, and whether they equal, their place in the cell.
    fn pair(&self, j: usize, c: usize) -> (u32, u32) {
        let digit = (self.cell(c) >> (2 * j + 1)) % 4;
        compare(self.r(c, 2 * j + 10), self.r(c, 2 * j + 9), self.group(3 + j, c), digit)
    }

    /// Whether bits i of u and of R are equal, for i from 1 to 3.
    fn same(&self, i: usize, c: usize) -> u32 {
        add(sub(sub(1, self.u(c, i)), self.r(c, i)), mul(2, self.group(i - 1, c)))
    }

    /// The sign of R - u on bits 0 to i, given the product that carries the sign of the lower bits.
    fn sign(&self, i: usize, carry: usize, c: usize) -> u32 {
        add(sub(self.r(c, i), self.u(c, i)), self.group(carry, c))
    }

    /// Whether pair j lies above its place in the cell, plus a product that carries the verdict of lower bits.
    fn wrap(&self, j: usize, carry: usize, c: usize) -> u32 {
        add(self.pair(j, c).0, self.group(carry, c))
    }

    /// The two factors of group g at coordinate c.
    fn factors(&self, g: usize, c: usize) -> (u32, u32) {
        match g {
            0..=2 => (self.u(c, g + 1), self.r(c, g + 1)),
            10 => (self.pair(0, c).1, if self.cell(c) % 2 == 0 { 1 } else { self.r(c, 8) }),
            11 => (self.pair(4, c).1, self.pair(3, c).0),
            12 => (self.pair(4, c).1, self.pair(3, c).1),
            13 => (self.pair(6, c).1, self.pair(5, c).0),
            14 => (self.pair(6, c).1, self.pair(5, c).1),
            15 => (self.same(1, c), sub(self.r(c, 0), self.u(c, 0))),
            16 => (self.pair(1, c).1, self.wrap(0, 10, c)),
            17 => (self.same(2, c), self.sign(1, 15, c)),
            18 => (self.pair(2, c).1, self.wrap(1, 16, c)),
            19 => (self.same(3, c), self.sign(2, 17, c)),
            20 => (self.group(12, c), self.wrap(2, 18, c)),
            21 => (self.sign(3, 19, c), self.sign(3, 19, c)),
            22 => (self.group(14, c), add(self.wrap(4, 11, c), self.group(20, c))),
            23 => (sub(1, self.group(21, c)), sub(1, add(self.wrap(6, 13, c), self.group(22, c)))),
            _ => (self.r(c, 2 * g + 4), self.r(c, 2 * g + 3)),
        }
    }

    /// The products of groups from to from + count - 1.
    fn grouped(&self, from: usize, count: usize) -> Round {
        let mut round = Round::with_room(count * N2);
        for g in from..from + count {
            for c in 0..N2 {
                let (x, y) = self.factors(g, c);
                round.push(x, y, self.tape.0[self.at.group_at + g * N2 + c]);
            }
        }
        round
    }

    /// The wide form of [Attempt::nonce]: no mask enters the nonce or x.
    fn wide_nonce(&mut self, a: &Matrix) {
        let bits = &self.bits.0;
        let (mut xi, mut m, mut y) = (Shares::with_room(N1), Shares::with_room(N1), Shares::with_room(N1));
        for c in 0..N1 {
            xi.0.push(number(bits, self.kept[c], 23));
            m.0.push(number(bits, M_BITS + 15 * c, 15));
            y.0.push(sub(number(bits, self.kept[c] + 3, 20), CENTRE));
        }
        let w = apply(a, &y.0);
        let (mut m2, mut x) = (Shares::with_room(N2), Shares::with_room(N2));
        for c in 0..N2 {
            m2.0.push(number(bits, self.at.m2_bits + 13 * c, 13));
            x.0.push(add(mul(16, add(w.0[c], SHIFT)), number(bits, self.at.u_bits + 4 * c, 4)));
        }
        self.ready.xi = xi;
        self.ready.m = m;
        self.ready.m2 = m2;
        self.ready.x = x;
    }

    /// Forms xi, m and x once the slots are known. y = floor(xi/8) - CENTRE reads bits 3 to 22.
    fn nonce(&mut self, a: &Matrix) {
        let (bits, trits) = (&self.bits.0, &self.trits.0);
        let (mut xi, mut m, mut y) = (Shares::with_room(N1), Shares::with_room(N1), Shares::with_room(N1));
        for c in 0..N1 {
            let mask = sub(add(small(trits, c), mul(9, number(bits, M_BITS + 6 * c, 6))), 284);
            xi.0.push(number(bits, self.kept[c], 23));
            m.0.push(mask);
            y.0.push(sub(sub(number(bits, self.kept[c] + 3, 20), CENTRE), mask));
        }
        let w = apply(a, &y.0);
        let mut x = Shares::with_room(N2);
        for c in 0..N2 {
            let mask = sub(add(small(trits, N1 + c), mul(9, bits[self.at.m2_bits + c])), 5);
            let u = number(bits, self.at.u_bits + 4 * c, 4);
            x.0.push(add(mul(16, add(add(w.0[c], mask), SHIFT)), u));
        }
        self.ready.xi = xi;
        self.ready.m = m;
        self.ready.x = x;
    }

    /// E = u - (R mod 16) + wrap, plus 16 if that is below 1.
    fn digits(&self) -> Shares {
        let mut e = Shares::with_room(N2);
        for c in 0..N2 {
            let wrap = add(self.wrap(6, 13, c), self.group(22, c));
            let low = number(&self.bits.0, self.kept[N1 + c], 4);
            let base = add(sub(number(&self.bits.0, self.at.u_bits + 4 * c, 4), low), wrap);
            let borrow = add(mul(8, add(self.group(21, c), self.sign(3, 19, c))), mul(16, self.group(23, c)));
            e.0.push(add(base, borrow));
        }
        e
    }

    /// The first group and the number of groups of round taken + 1, for taken from 3 to 9.
    fn groups_of(taken: usize) -> (usize, usize) {
        match taken {
            3 => (0, 10),
            4 => (10, 6),
            5 => (16, 2),
            6 => (18, 2),
            7 => (20, 2),
            8 => (22, 1),
            _ => (23, 1),
        }
    }

    /// The number of values that round taken + 1 opens.
    pub fn opens(form: Form, taken: usize) -> usize {
        match taken {
            0 => layout(form).trit_mask_at,
            1 => 2 * SLOTS + layout(form).trits,
            2 => SLOTS,
            3 => 11 * N2,
            _ => Attempt::groups_of(taken).1 * N2,
        }
    }

    /// The next call of the box. It is defined for the ten rounds of an attempt that is not void.
    pub fn ask(&self) -> Round {
        match self.taken {
            0 => squares(&self.tape.0, self.at.trit_at, self.at.trits),
            1 => slot_factors(&self.at, &self.tape.0, &self.bits.0, &self.square.0),
            2 => slot_tests(&self.scaled.0),
            _ => {
                let (from, count) = Attempt::groups_of(self.taken);
                let mut round = self.grouped(from, count);
                if self.taken == 3 {
                    round.plain = Shares::with_room(N2);
                    for c in 0..N2 {
                        let r = number(&self.bits.0, self.kept[N1 + c], 23);
                        round.plain.0.push(sub(self.ready.x.0[c], r));
                    }
                }
                round
            }
        }
    }

    /// Takes the values that the last call opened. False means that the attempt is void: its spares ran out, or a
    /// value is one that no true opening gives.
    pub fn take(&mut self, a: &Matrix, opened: &[u32]) -> bool {
        let live = match self.taken {
            0 => self.take_squares(opened),
            1 => self.take_cubes(opened),
            2 => self.take_tests(a, opened),
            _ => {
                self.take_groups(opened);
                true
            }
        };
        self.taken += 1;
        live
    }

    fn take_squares(&mut self, opened: &[u32]) -> bool {
        let at = self.at;
        self.square = products(opened, at.trit_at, &self.tape.0, at.trit_mask_at, at.trits);
        match bits_of(&self.tape.0, opened, at.trit_at, at.bits) {
            Some(bits) => {
                self.bits = bits;
                true
            }
            None => false,
        }
    }

    fn take_cubes(&mut self, opened: &[u32]) -> bool {
        self.scaled = products(opened, 0, &self.tape.0, self.at.slot_mask_at, 2 * SLOTS);
        if self.form == Form::Wide {
            return true;
        }
        match trits_of(&self.tape.0, self.at.trit_at, &self.square.0, opened, 2 * SLOTS) {
            Some(trits) => {
                self.trits = trits;
                true
            }
            None => false,
        }
    }

    fn take_tests(&mut self, a: &Matrix, opened: &[u32]) -> bool {
        match kept_slots(opened) {
            Some(kept) => {
                self.kept = kept;
                if self.form == Form::Short {
                    self.nonce(a);
                } else {
                    self.wide_nonce(a);
                }
                true
            }
            None => false,
        }
    }

    fn take_groups(&mut self, opened: &[u32]) {
        let (from, count) = Attempt::groups_of(self.taken);
        for i in 0..count * N2 {
            self.groups.0.push(add(opened[i], self.tape.0[self.at.group_at + from * N2 + i]));
        }
        if self.taken == 3 {
            self.ready.d = opened[count * N2..].to_vec();
        }
    }

    /// What the attempt keeps after its ten rounds.
    pub fn ready(&self) -> Ready {
        let (xi, m, x) = (self.ready.xi.copy(), self.ready.m.copy(), self.ready.x.copy());
        Ready { xi, m, m2: self.ready.m2.copy(), x, e: self.digits(), d: self.ready.d.clone() }
    }
}

/// Key generation on its way through two rounds.
pub struct Keygen {
    taken: usize,
    tape: Shares,
    bits: Shares,
    square: Shares,
    trits: Shares,
}

/// The shares of a fresh key, before anything of it has opened.
pub struct FreshKey {
    /// The seed rho, 16 bits to a value.
    pub rho: Shares,
    /// The first short vector.
    pub s1: Shares,
    /// The second short vector.
    pub s2: Shares,
}

impl Keygen {
    /// Starts on KEY_VALUES fresh values.
    pub fn new(tape: Shares) -> Keygen {
        Keygen { taken: 0, tape, bits: Shares::zeros(0), square: Shares::zeros(0), trits: Shares::zeros(0) }
    }

    /// The number of values that round taken + 1 opens.
    pub fn opens(taken: usize) -> usize {
        if taken == 0 { KEY_BITS + KEY_TRITS } else { KEY_TRITS }
    }

    /// The next call of the box.
    pub fn ask(&self) -> Round {
        if self.taken == 0 {
            return squares(&self.tape.0, KEY_BITS, KEY_TRITS);
        }
        let mut round = Round::with_room(KEY_TRITS);
        for i in 0..KEY_TRITS {
            round.push(self.tape.0[KEY_BITS + i], self.square.0[i], 0);
        }
        round
    }

    /// Takes the opened values. False means that the run is void.
    pub fn take(&mut self, opened: &[u32]) -> bool {
        let first = self.taken == 0;
        self.taken += 1;
        let made = if first {
            self.square = products(opened, KEY_BITS, &self.tape.0, KEY_BITS + KEY_TRITS, KEY_TRITS);
            bits_of(&self.tape.0, opened, KEY_BITS, 256)
        } else {
            trits_of(&self.tape.0, KEY_BITS, &self.square.0, opened, 0)
        };
        match made {
            Some(values) => {
                if first {
                    self.bits = values;
                } else {
                    self.trits = values;
                }
                true
            }
            None => false,
        }
    }

    /// The shares of rho, s1 and s2 after the two rounds.
    pub fn ready(&self) -> FreshKey {
        let (mut rho, mut s1, mut s2) = (Shares::with_room(16), Shares::with_room(N1), Shares::with_room(N2));
        for j in 0..16 {
            rho.0.push(number(&self.bits.0, 16 * j, 16));
        }
        for c in 0..N1 {
            s1.0.push(small(&self.trits.0, c));
        }
        for c in 0..N2 {
            s2.0.push(small(&self.trits.0, N1 + c));
        }
        FreshKey { rho, s1, s2 }
    }
}
