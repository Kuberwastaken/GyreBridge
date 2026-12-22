//! What the pair keys give: pads for products, tags, quorums and robust openings.
use crate::field::Shares;
use crate::hash::{Digest, Seed, digest, pad_half, pads, tag, tag_key};
use crate::message::{OF_BODY, OF_GROUP, OF_STATEMENT, STATEMENT};
use crate::poly::{combine, weights};
use crate::task::{Committee, ID_SIG_BYTES};
use crate::wire::{
    equal, numbers, pack, packed, packed_len, parties_at, place, put_parties, seed_at, unpack,
};
use alloc::vec::Vec;
use mldsa::ring::{add, mul, sub};
use zeroize::Zeroize;

/// The values from start to end of a round, and the 2f + 1 members that open them.
pub struct Block {
    /// The first value.
    pub start: usize,
    /// One past the last value.
    pub end: usize,
    /// The group.
    pub group: Vec<u32>,
}

/// A request for parts: an active list of members, and the numbers (from 1) of the blocks that are wanted.
pub struct Request {
    /// The active members.
    pub active: Vec<u32>,
    /// The wanted blocks.
    pub blocks: Vec<u32>,
}

impl Request {
    /// Block number b of a round with n values among m members. Its group is a cyclic window of 2f + 1 places of
    /// the active list, in rising order.
    pub fn block(&self, b: u32, m: usize, f: usize, n: usize) -> Block {
        let from = b as usize - 1;
        let mut group = Vec::new();
        let size = self.active.len();
        for k in 0..size {
            if (k + size - from % size) % size <= 2 * f {
                group.push(self.active[k]);
            }
        }
        Block { start: from * n / m, end: (from + 1) * n / m, group }
    }

    /// Appends the two lists.
    pub fn put(&self, out: &mut Vec<u8>) {
        put_parties(out, &self.active);
        put_parties(out, &self.blocks);
    }

    /// The request that fills the bytes from place at, if it has its form.
    pub fn read(bytes: &[u8], at: usize, members: &[u32], f: usize) -> Option<Request> {
        let active = parties_at(bytes, at, members)?;
        let blocks = parties_at(bytes, at + 1 + active.len(), &numbers(members.len()))?;
        if active.len() > 2 * f && bytes.len() == at + 2 + active.len() + blocks.len() {
            Some(Request { active, blocks })
        } else {
            None
        }
    }
}

/// A member's keys toward the other members, by their place in the list.
pub struct Links {
    /// The member's number.
    pub me: u32,
    /// The numbers of all members.
    pub members: Vec<u32>,
    session: Digest,
    pad: Vec<Seed>,
    sending: Vec<Seed>,
    checking: Vec<Seed>,
}

impl Drop for Links {
    fn drop(&mut self) {
        self.pad.zeroize();
        self.sending.zeroize();
        self.checking.zeroize();
    }
}

/// What a tag covers, apart from the digest of its body.
#[derive(Clone, Copy)]
pub struct Topic {
    /// The kind of statement.
    pub kind: u8,
    /// The batch.
    pub session: Digest,
    /// The view, or zeros in a vote.
    pub view: Digest,
}

impl Topic {
    /// The statement on a body with this digest.
    pub fn on(&self, body: &Digest) -> Digest {
        let mut bytes = alloc::vec![self.kind];
        bytes.extend_from_slice(&self.session);
        bytes.extend_from_slice(&self.view);
        bytes.extend_from_slice(body);
        digest(OF_STATEMENT, &bytes)
    }
}

impl Links {
    /// The keys from those that the member dealt and those that it received. A tag takes the receiver's key, so
    /// that it cannot be reflected and stays sound until the receiver discloses.
    pub fn new(session: &Digest, me: u32, members: &[u32], made: &[Seed], received: &[Seed]) -> Links {
        let n = members.len();
        let (mut pad, mut sending, mut checking) =
            (Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(n));
        for i in 0..members.len() {
            let mut key = pad_half(&made[i], session, me, members[i]);
            let other = pad_half(&received[i], session, members[i], me);
            for j in 0..32 {
                key[j] ^= other[j];
            }
            pad.push(key);
            sending.push(tag_key(&received[i], session, members[i], me));
            checking.push(tag_key(&made[i], session, me, members[i]));
        }
        Links { me, members: members.to_vec(), session: *session, pad, sending, checking }
    }

    /// Erases the keys for pads.
    pub fn forget_pads(&mut self) {
        self.pad.zeroize();
    }

    /// The member's parts of one block: its weighted local values, plus a pad for each other member of the group.
    /// Pads read the view and the group, so they cancel only among equal views.
    fn block_parts(&self, out: &mut Shares, local: &[u32], at: &Block, view: &Digest, b: u32) {
        let mut bytes = view.to_vec();
        put_parties(&mut bytes, &at.group);
        let name = digest(OF_GROUP, &bytes);
        let from = out.0.len();
        let weight = weights(&at.group, 0)[place(&at.group, self.me)];
        for v in at.start..at.end {
            out.0.push(mul(weight, local[v]));
        }
        let len = at.end - at.start;
        for k in 0..at.group.len() {
            let other = at.group[k];
            if other != self.me {
                let (low, high) = if self.me < other { (self.me, other) } else { (other, self.me) };
                let pad =
                    pads(&self.pad[place(&self.members, other)], &self.session, low, high, &name, b, len);
                for c in 0..len {
                    let part = out.0[from + c];
                    out.0[from + c] = if self.me < other { add(part, pad.0[c]) } else { sub(part, pad.0[c]) };
                }
            }
        }
    }

    /// Appends the parts of the wanted blocks in whose groups the member stands.
    pub fn parts(&self, out: &mut Vec<u8>, local: &[u32], request: &Request, f: usize, view: &Digest) {
        let mut parts = Shares::with_room(local.len());
        for k in 0..request.blocks.len() {
            let at = request.block(request.blocks[k], self.members.len(), f, local.len());
            if place(&at.group, self.me) < at.group.len() {
                self.block_parts(&mut parts, local, &at, view, request.blocks[k]);
            }
        }
        pack(out, &parts.0, 0, parts.0.len());
    }

    /// Appends one tag on the statement for each other member.
    pub fn tags(&self, out: &mut Vec<u8>, statement: &Digest) {
        for i in 0..self.members.len() {
            if self.members[i] != self.me {
                out.extend_from_slice(&tag(
                    &self.sending[i],
                    &self.session,
                    self.me,
                    self.members[i],
                    statement,
                ));
            }
        }
    }

    /// Whether the size bytes at place at are another member's tag or signature on the statement.
    fn valid(
        &self,
        who: &Committee,
        sender: u32,
        statement: &Digest,
        bytes: &[u8],
        at: usize,
        size: usize,
    ) -> bool {
        if sender == self.me {
            false
        } else if size == 32 {
            let key = &self.checking[place(&self.members, sender)];
            equal(&tag(key, &self.session, sender, self.me, statement), &seed_at(bytes, at))
        } else {
            who.signed(sender, STATEMENT, statement, &bytes[at..at + size])
        }
    }

    /// The senders of a list of tags, or of signatures, that fills the bytes from place at, and the size of each.
    fn senders(&self, bytes: &[u8], at: usize) -> Option<(Vec<u32>, usize)> {
        let parties = parties_at(bytes, at, &self.members)?;
        if bytes.len() == at + 1 + 33 * parties.len() {
            Some((parties, 32))
        } else if bytes.len() == at + 1 + (1 + ID_SIG_BYTES) * parties.len() {
            Some((parties, ID_SIG_BYTES))
        } else {
            None
        }
    }

    /// Whether T members, this one among them, vouch for the statement with no body on the topic.
    pub fn quorum(&self, who: &Committee, bytes: &[u8], topic: &Topic) -> bool {
        match self.senders(bytes, 0) {
            Some((parties, size)) => {
                let statement = topic.on(&[0; 64]);
                let mut count = 1;
                for k in 0..parties.len() {
                    if self.valid(who, parties[k], &statement, bytes, 1 + parties.len() + size * k, size) {
                        count += 1;
                    }
                }
                count >= who.t
            }
            None => false,
        }
    }

    /// A robust opening. The bytes hold f other members' vectors and then tags or signatures. The polynomials through these vectors
    /// and the member's own are true if 2f + 1 members, this one among them, vouch for their points on them.
    pub fn open(&self, who: &Committee, bytes: &[u8], topic: &Topic, own: &[u32]) -> Option<Vec<u32>> {
        let f = who.f;
        let mut base = parties_at(bytes, 0, &self.members)?;
        let (len, size) = (own.len(), packed_len(own.len()));
        if base.len() != f || place(&base, self.me) < f {
            return None;
        }
        let at = 1 + f + f * size;
        let (parties, each) = self.senders(bytes, at)?;
        let mut vectors = Vec::new();
        for k in 0..f {
            if let Some(v) = unpack(bytes, 1 + f + k * size, len) {
                vectors.push(Shares(v));
            }
        }
        if vectors.len() != f {
            return None;
        }
        base.push(self.me);
        vectors.push(Shares(own.to_vec()));
        let mut count = 1;
        for k in 0..parties.len() {
            if count <= 2 * f {
                let point = combine(&weights(&base, parties[k]), &vectors, len);
                let statement = topic.on(&digest(OF_BODY, &packed(&point.0)));
                if self.valid(who, parties[k], &statement, bytes, at + 1 + parties.len() + each * k, each) {
                    count += 1;
                }
            }
        }
        if count > 2 * f { Some(combine(&weights(&base, 0), &vectors, len).0.clone()) } else { None }
    }
}
