//! Dealing random sharings of degree f, with one test of the degree, and extracting uniform values.
use crate::extension::{Ext, ZERO, gather, plus, read, scaled, settle, times};
use crate::field::{Shares, pow};
use crate::hash::{Digest, Seed, challenge, dealt_key, digest, key_name, points};
use crate::message::{OF_DEALING, OF_PARCEL};
use crate::poly::{combine, weights};
use crate::transport::SEAL_BYTES;
use crate::wire::{pack, packed_len, place, unpack};
use alloc::vec::Vec;
use mldsa::ring::{add, sub};

/// Bytes of a parcel before its item: the sealed key and its name.
pub const PARCEL_HEAD: usize = SEAL_BYTES + 64;

/// What fixes the shape of all dealings of a batch. A dealt vector has the rows and then a mask of 16 values.
#[derive(Clone)]
pub struct Shape {
    /// The name of the batch.
    pub session: Digest,
    /// The numbers of the listed parties, rising.
    pub listed: Vec<u32>,
    /// Their spare KEM keys, in a row.
    pub spare: Vec<u8>,
    /// The codes of the objections among them.
    pub objections: Vec<u32>,
    /// The degree.
    pub f: usize,
    /// The length of a dealt vector.
    pub len: usize,
}

impl Shape {
    /// Whether the receiver is among the f + 1 listed parties after the dealer, who read their points from a stream.
    pub fn seeded(&self, dealer: u32, receiver: u32) -> bool {
        let m = self.listed.len();
        let gap = (place(&self.listed, receiver) + m - place(&self.listed, dealer)) % m;
        gap >= 1 && gap <= self.f + 1
    }

    /// The seeded parties of a dealer, rising.
    fn seeded_parties(&self, dealer: u32) -> Vec<u32> {
        let mut out = Vec::new();
        for i in 0..self.listed.len() {
            if self.seeded(dealer, self.listed[i]) {
                out.push(self.listed[i]);
            }
        }
        out
    }

    /// The bytes of a header: a digest for each listed party, then the values of the sum at the seeded parties.
    pub fn header_len(&self) -> usize {
        64 * self.listed.len() + packed_len(16 * (self.f + 1))
    }

    /// The bytes of a parcel: its head, and an item unless the receiver is seeded. A dealer sends itself none.
    pub fn parcel_len(&self, dealer: u32, receiver: u32) -> usize {
        if dealer == receiver {
            0
        } else if self.seeded(dealer, receiver) {
            PARCEL_HEAD
        } else {
            PARCEL_HEAD + packed_len(self.len)
        }
    }

    /// The digest of the batch's name, a dealer's number and these bytes.
    pub fn named(&self, kind: u8, dealer: u32, bytes: &[u8]) -> Digest {
        let mut input = self.session.to_vec();
        input.push(dealer as u8);
        input.extend_from_slice(bytes);
        digest(kind, &input)
    }

    /// The challenge of a dealing, which the digests of its parcels fix.
    fn gamma(&self, dealer: u32, header: &[u8]) -> Ext {
        challenge(&self.named(OF_DEALING, dealer, &header[..64 * self.listed.len()]))
    }
}

/// The mask plus the sum of gamma^(t + 1) times row t, by Horner's rule on blocks of 64 rows.
fn total(v: &[u32], gamma: &Ext) -> Ext {
    let mut powers = [*gamma; 64];
    for j in 1..64 {
        powers[j] = times(&powers[j - 1], gamma);
    }
    let rows = v.len() - 16;
    let blocks = rows.div_ceil(64);
    let mut out = ZERO;
    for k in 0..blocks {
        let from = 64 * (blocks - 1 - k);
        let count = if rows - from < 64 { rows - from } else { 64 };
        let mut sum = [0u64; 16];
        for j in 0..count {
            gather(&mut sum, v[from + j], &powers[j]);
        }
        out = plus(&times(&out, &powers[63]), &settle(&sum));
    }
    plus(&out, &read(v, rows))
}

/// A dealing, with the dealer's own points and its keys for the listed parties.
pub struct Dealing {
    /// The public header.
    pub header: Vec<u8>,
    /// The parcels of the listed parties, in a row.
    pub parcels: Vec<u8>,
    /// The dealer's own points.
    pub own: Shares,
    /// One key for each listed party.
    pub links: Vec<Seed>,
}

impl Drop for Dealing {
    fn drop(&mut self) {
        zeroize::Zeroize::zeroize(&mut self.links);
    }
}

/// The points of a party less the stream of its key.
fn item(shape: &Shape, parties: &[u32], streams: &[Shares], dealer: u32, party: u32, key: &Seed) -> Shares {
    let mut item = combine(&weights(parties, party), streams, shape.len);
    let stream = points(key, &shape.session, dealer, party, shape.len);
    for c in 0..shape.len {
        item.0[c] = sub(item.0[c], stream.0[c]);
    }
    item
}

/// Deals from a seed, with one sealed key for each listed party. The streams of the seeded parties fix the polynomials.
pub fn deal(shape: &Shape, dealer: u32, seed: &Seed, seals: &[u8]) -> Dealing {
    let mut links = Vec::with_capacity(shape.listed.len());
    for i in 0..shape.listed.len() {
        links.push(dealt_key(seed, &shape.session, dealer, shape.listed[i]));
    }
    let parties = shape.seeded_parties(dealer);
    let mut streams = Vec::new();
    for j in 0..parties.len() {
        streams.push(points(
            &links[place(&shape.listed, parties[j])],
            &shape.session,
            dealer,
            parties[j],
            shape.len,
        ));
    }
    let (mut header, mut parcels) = (Vec::with_capacity(shape.header_len()), Vec::new());
    for i in 0..shape.listed.len() {
        let (party, from) = (shape.listed[i], parcels.len());
        if party != dealer {
            parcels.extend_from_slice(&seals[i * SEAL_BYTES..(i + 1) * SEAL_BYTES]);
            parcels.extend_from_slice(&key_name(&links[i], &shape.session, dealer, party));
        }
        if party != dealer && !shape.seeded(dealer, party) {
            pack(&mut parcels, &item(shape, &parties, &streams, dealer, party, &links[i]).0, 0, shape.len);
        }
        header.extend_from_slice(&digest(OF_PARCEL, &parcels[from..]));
    }
    let gamma = shape.gamma(dealer, &header);
    let mut sums = Vec::new();
    for j in 0..parties.len() {
        sums.extend_from_slice(&total(&streams[j].0, &gamma));
    }
    pack(&mut header, &sums, 0, sums.len());
    let own = combine(&weights(&parties, dealer), &streams, shape.len);
    Dealing { header, parcels, own, links }
}

/// Whether a header has its form.
pub fn header_parses(shape: &Shape, header: &[u8]) -> bool {
    header.len() == shape.header_len()
        && unpack(header, 64 * shape.listed.len(), 16 * (shape.f + 1)).is_some()
}

/// Whether a parcel has its form and the digest that a parsed header names.
pub fn parcel_fits(shape: &Shape, dealer: u32, receiver: u32, header: &[u8], parcel: &[u8]) -> bool {
    let at = 64 * place(&shape.listed, receiver);
    let len = shape.parcel_len(dealer, receiver);
    parcel.len() == len
        && digest(OF_PARCEL, parcel)[..] == header[at..at + 64]
        && (len <= PARCEL_HEAD || unpack(parcel, PARCEL_HEAD, shape.len).is_some())
}

/// A receiver's points from a parcel that fits, or None if they miss the dealer's sum at the receiver's point.
pub fn receive(
    shape: &Shape,
    dealer: u32,
    me: u32,
    header: &[u8],
    parcel: &[u8],
    link: &Seed,
) -> Option<Shares> {
    let mut mine = points(link, &shape.session, dealer, me, shape.len);
    if parcel.len() > PARCEL_HEAD {
        let item = unpack(parcel, PARCEL_HEAD, shape.len)?;
        for c in 0..shape.len {
            mine.0[c] = add(mine.0[c], item[c]);
        }
    }
    let sums = unpack(header, 64 * shape.listed.len(), 16 * (shape.f + 1))?;
    let w = weights(&shape.seeded_parties(dealer), me);
    let mut expected = ZERO;
    for j in 0..shape.f + 1 {
        expected = plus(&expected, &scaled(w[j], &read(&sums, 16 * j)));
    }
    let found = total(&mine.0, &shape.gamma(dealer, header));
    let mut gap = 0;
    for i in 0..16 {
        gap |= found[i] ^ expected[i];
    }
    if ct::open(gap == 0) { Some(mine) } else { None }
}

/// d - f uniform values from each row of d dealers: the sums of i^g times the value of dealer i, ordered by row and g.
pub fn extract(dealers: &[u32], dealt: &[Shares], f: usize, len: usize) -> Shares {
    let (rows, width) = (len - 16, dealers.len() - f);
    let mut out = Shares::zeros(rows * width);
    for g in 0..width {
        let mut powers = Vec::new();
        for k in 0..dealers.len() {
            powers.push(pow(dealers[k], g as u32));
        }
        let column = combine(&powers, dealt, rows);
        for t in 0..rows {
            out.0[t * width + g] = column.0[t];
        }
    }
    out
}
