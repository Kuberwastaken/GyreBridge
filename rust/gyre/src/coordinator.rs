//! An honest coordinator. Safety does not rest on this code: it serves progress, and names parties that lie.
use crate::check::{FOLD_VALUES, LAST_VALUES, ends_meet};
use crate::deal::{Shape, header_parses, parcel_fits};
use crate::extension::ZERO;
use crate::field::Shares;
use crate::finish::{Challenge, Doubt, Key};
use crate::hash::{self, Digest, digest};
use crate::links::{Request, Topic};
use crate::member::{HELLO_BYTES, hello_holds, shape_of};
use crate::message::*;
use crate::poly::{combine, decode, weights};
use crate::task::{Committee, ID_SIG_BYTES, Kind, Sharing, Task};
use crate::transport::{OBJECTION_BYTES, SEAL_BYTES, code, objected, objections_at};
use crate::wire::{numbers, pack, packed, packed_len, place, put_parties, seed_at, unpack};
use crate::work::{Work, opens, rounds};
use alloc::boxed::Box;
use alloc::vec::Vec;
use mldsa::ring::add;

/// What the coordinator remembers of the batches under one record, by number less one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Book {
    /// The name of the record.
    pub record: Digest,
    /// The bound on corrupt parties of that record.
    pub f: usize,
    /// Parties that sent something false.
    pub lied: Vec<bool>,
    /// Parties that fell silent. They may finish the batch, but join no further group or list. If no list is left, or
    /// a batch fails with the marks on which it opened, the caller sets these marks to false and waits longer.
    pub silent: Vec<bool>,
    /// Parties that say that they have erased the sharing. They are not named, and join no further list.
    pub gone: Vec<bool>,
    /// Valid objections as they were sent, in rising order.
    pub objections: Vec<Vec<u8>>,
}

impl Book {
    /// A clean book for the record with this name (see Committee::name), which has n parties and the bound f.
    pub fn new(record: &Digest, n: usize, f: usize) -> Book {
        let none = alloc::vec![false; n];
        let (lied, silent) = (none.clone(), none.clone());
        Book { record: *record, f, lied, silent, gone: none, objections: Vec::new() }
    }

    /// Whether each list of marks has n places, and the objections have their length and rise.
    fn fits(&self, n: usize) -> bool {
        let mut ok = self.lied.len() == n && self.silent.len() == n && self.gone.len() == n;
        for k in 0..self.objections.len() {
            if !rises(&self.objections, k) {
                ok = false;
            }
        }
        ok
    }

    /// Whether the other book fits, with the record, f and size of this one.
    fn beside(&self, other: &Book) -> bool {
        other.record == self.record && other.f == self.f && other.fits(self.lied.len())
    }

    /// Takes in what another batch under the same record has noted. An objection that both hold counts once, and a
    /// party that has then made more than f is named. False means that the other book has another record, f or size,
    /// or that one of the two is out of form, and nothing has changed.
    pub fn merge(&mut self, other: &Book) -> bool {
        if !self.fits(self.lied.len()) || !self.beside(other) {
            return false;
        }
        let f = self.f;
        self.take_in(other, f);
        true
    }

    fn take_in(&mut self, other: &Book, f: usize) {
        for i in 0..self.lied.len() {
            self.lied[i] = self.lied[i] || other.lied[i];
            self.silent[i] = self.silent[i] || other.silent[i];
            self.gone[i] = self.gone[i] || other.gone[i];
        }
        let (mut out, mut a, mut b) = (Vec::new(), 0, 0);
        while a < self.objections.len() || b < other.objections.len() {
            let (mine, theirs) = (code_at(&self.objections, a), code_at(&other.objections, b));
            if mine <= theirs {
                out.push(self.objections[a].clone());
                a += 1;
            } else {
                out.push(other.objections[b].clone());
            }
            if theirs <= mine {
                b += 1;
            }
        }
        self.objections = out;
        for i in 0..self.lied.len() {
            if made_by(&self.objections, i + 1) > f {
                self.lied[i] = true;
            }
        }
    }
}

/// How many of these objections the party made.
fn made_by(objections: &[Vec<u8>], party: usize) -> usize {
    let mut count = 0;
    for k in 0..objections.len() {
        count += (objections[k][0] as usize == party) as usize;
    }
    count
}

/// The code of objection k, or a number above all codes past the end.
fn code_at(objections: &[Vec<u8>], k: usize) -> u32 {
    if k < objections.len() { code(objections[k][0] as u32, objections[k][1] as u32) } else { 65536 }
}

/// Whether objection k has its length, and stands above the one before it.
fn rises(objections: &[Vec<u8>], k: usize) -> bool {
    if objections[k].len() != OBJECTION_BYTES {
        return false;
    }
    if k == 0 {
        return true;
    }
    objections[k - 1].len() == OBJECTION_BYTES && code_at(objections, k - 1) < code_at(objections, k)
}

/// What a round brought.
pub enum Event {
    /// The next deliveries are ready.
    Continue,
    /// The next deliveries lock the batch and need no reply. It then waits for a message.
    Ready,
    /// A signature, after this many attempts on its message. The batch waits for the next message.
    Signature(Vec<u8>, usize),
    /// Fewer than T members took the message. The batch waits for another, without them.
    Declined,
    /// The attempts ran out after this many on the last message.
    Exhausted(usize),
    /// A key, with the parties that signed for their shares and these signatures.
    Key(Box<Sharing>, Vec<u32>, Vec<Vec<u8>>),
    /// The gifts for newcomers are ready.
    Gifts,
    /// The batch failed. The book names those found at fault.
    Failed,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Stage {
    Dealing,
    Answers,
    Products,
    Folding,
    Last,
    EchoView,
    Ends,
    Idle,
    EchoUse,
    First,
    Second,
    Third,
    Settle,
    Storing,
    Giving,
    Votes,
    Seeds,
    Over,
}

/// One message to all members: a common part, a part for each, and the digests of the replies that came.
pub(crate) struct Entry {
    pub(crate) common: Vec<u8>,
    pub(crate) own: Vec<Vec<u8>>,
    pub(crate) replies: Vec<Option<Digest>>,
}

/// Two rounds aside, in which signatures take the place of tags.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Side {
    None,
    Attest,
    Again,
}

/// The message that passed on tags last: its number, the senders with their statements, and where the tags start.
struct Vouched {
    entry: usize,
    senders: Vec<u32>,
    statements: Vec<Digest>,
    at: usize,
}

/// The coordinator of one batch. A caller reads its book, and writes it by merge alone.
/// ```
/// fn read(batch: &mut gyre::Coordinator) -> bool { batch.book().lied[0] }
/// ```
/// ```compile_fail
/// fn write(batch: &mut gyre::Coordinator) { batch.book.lied[0] = false }
/// ```
pub struct Coordinator {
    pub(crate) task: Task,
    /// The book, as this batch leaves it.
    pub(crate) book: Book,
    /// What the answers to the last message are expected to hold.
    pub(crate) stage: Stage,
    pub(crate) shape: Shape,
    /// The size of the next committee, in a resharing.
    pub(crate) newcomers: usize,
    /// The listed parties, and from the test on the dealers, with their headers and sealed keys.
    pub(crate) members: Vec<u32>,
    pub(crate) headers: Vec<Vec<u8>>,
    pub(crate) seals: Vec<Vec<u8>>,
    /// The codes of the objections that this batch brought.
    pub(crate) objections: Vec<u32>,
    pub(crate) log: Vec<Entry>,
    /// For each listed party: the messages it took and was sent, whether it was silent last, and whether it
    /// is behind: it stopped at an earlier message, may have taken a struck request, or says it has ended.
    seen: Vec<usize>,
    sent: Vec<usize>,
    away: Vec<bool>,
    behind: Vec<bool>,
    /// The transcript hash V.
    pub(crate) view: Digest,
    /// The same before the last request to sign.
    pub(crate) idle_view: Digest,
    /// The rounds aside: the members that lack tags, the answers that wait for them, and what was tagged.
    side: Side,
    lacking: Vec<u32>,
    held: Vec<(u32, Vec<u8>)>,
    vouched: Vouched,
    /// The circuits on tapes of zeros, which tell the sizes of rounds, and the count of those that are not void.
    shadow: Option<Work>,
    live: usize,
    /// The claims that the check has still to fold, the sums of the current round and its request.
    left: usize,
    sums: Vec<u32>,
    request: Request,
    /// The opened value D of each ready attempt, the first unspent attempt, and those spent on the current message.
    pub(crate) d: Vec<Vec<u32>>,
    pub(crate) first: usize,
    pub(crate) tried: usize,
    /// The public values of the current set of attempts.
    pub(crate) mu: [u8; 64],
    pub(crate) challenges: Vec<Challenge>,
    pub(crate) psi: Vec<u32>,
    pub(crate) doubts: Vec<Doubt>,
    /// The key that key generation opens.
    pub(crate) rho: [u8; 32],
    pub(crate) made: Option<Key>,
    /// The old members whose gifts hold, and these gifts.
    pub(crate) givers: Vec<u32>,
    pub(crate) gifts: Vec<Vec<u8>>,
}

/// The replies of a round, by party. None stands for silence.
pub type Replies = Vec<(u32, Option<Vec<u8>>)>;

/// Appends the list of parties and their hellos.
fn put_hellos(out: &mut Vec<u8>, parties: &[u32], hellos: &[Option<Vec<u8>>]) {
    put_parties(out, parties);
    for k in 0..parties.len() {
        if let Some(hello) = &hellos[parties[k] as usize - 1] {
            out.extend_from_slice(hello);
        }
    }
}

fn hello_valid(who: &Committee, task: &Digest, party: u32, hello: &Option<Vec<u8>>) -> bool {
    match hello {
        Some(bytes) => bytes.len() == HELLO_BYTES && hello_holds(who, task, party, bytes, 0),
        None => false,
    }
}

impl Coordinator {
    /// Lists up to T + f parties with valid hellos that the book neither names nor marks as gone, with the objections
    /// among them. The hellos follow the order of the record. None means that fewer than T are left, or that the book
    /// is out of form, is not of this record and its f, or holds a false objection among the listed.
    pub fn new(task: Task, book: Book, hellos: &[Option<Vec<u8>>]) -> Option<Coordinator> {
        if !task.valid() || hellos.len() != task.committee.keys.len() || !book.fits(hellos.len()) {
            return None;
        }
        if book.record != task.committee.name() || book.f != task.committee.f {
            return None;
        }
        let (name, mut listed) = (task.name(), Vec::new());
        for i in 0..hellos.len() {
            let fit = !book.lied[i]
                && !book.silent[i]
                && !book.gone[i]
                && listed.len() < task.committee.t + task.committee.f;
            if fit && hello_valid(&task.committee, &name, i as u32 + 1, &hellos[i]) {
                listed.push(i as u32 + 1);
            }
        }
        let mut start = alloc::vec![START];
        put_hellos(&mut start, &listed, hellos);
        for k in 0..book.objections.len() {
            let (by, against) = (book.objections[k][0] as u32, book.objections[k][1] as u32);
            if place(&listed, by) < listed.len() && place(&listed, against) < listed.len() {
                start.extend_from_slice(&book.objections[k]);
            }
        }
        let (shape, m) = (shape_of(&task, &start[1..])?, listed.len());
        let newcomers = match &task.target {
            Some(next) => next.keys.len(),
            None => 0,
        };
        let mut made = Coordinator {
            task,
            book,
            stage: Stage::Dealing,
            shape,
            newcomers,
            members: listed,
            headers: Vec::new(),
            seals: Vec::new(),
            objections: Vec::new(),
            log: Vec::new(),
            seen: alloc::vec![0; m],
            sent: alloc::vec![0; m],
            away: alloc::vec![false; m],
            behind: alloc::vec![false; m],
            view: [0; 64],
            idle_view: [0; 64],
            side: Side::None,
            lacking: Vec::new(),
            held: Vec::new(),
            vouched: Vouched { entry: 0, senders: Vec::new(), statements: Vec::new(), at: 0 },
            shadow: None,
            live: 0,
            left: 0,
            sums: Vec::new(),
            request: Request { active: Vec::new(), blocks: Vec::new() },
            d: Vec::new(),
            first: 0,
            tried: 0,
            mu: [0; 64],
            challenges: Vec::new(),
            psi: Vec::new(),
            doubts: Vec::new(),
            rho: [0; 32],
            made: None,
            givers: Vec::new(),
            gifts: Vec::new(),
        };
        made.send(start, Vec::new(), Stage::Dealing);
        Some(made)
    }

    /// The book, as this batch leaves it.
    pub fn book(&self) -> &Book {
        &self.book
    }

    /// Takes in the notes of a batch beside this one, as Book::merge does.
    pub fn merge(&mut self, other: &Book) -> bool {
        self.book.merge(other)
    }

    /// Logs a message. The parts for each member follow the list of members, or are left out.
    pub(crate) fn send(&mut self, common: Vec<u8>, own: Vec<Vec<u8>>, next: Stage) -> Event {
        let replies = alloc::vec![None; self.shape.listed.len()];
        self.log.push(Entry { common, own, replies });
        self.stage = next;
        Event::Continue
    }

    /// Appends message number k as this member gets it.
    pub(crate) fn frame(&self, out: &mut Vec<u8>, k: usize, party: u32) {
        let entry = &self.log[k];
        let own: &[u8] = if entry.own.is_empty() { &[] } else { &entry.own[place(&self.members, party)] };
        out.extend_from_slice(&(k as u32).to_le_bytes());
        out.extend_from_slice(&((entry.common.len() + own.len()) as u32).to_le_bytes());
        out.extend_from_slice(&entry.common);
        out.extend_from_slice(own);
    }

    /// The members to which the next deliveries go.
    fn served(&self) -> Vec<u32> {
        if self.side == Side::Attest {
            return self.vouched.senders.clone();
        }
        let mut out = Vec::new();
        for k in 0..self.members.len() {
            let party = self.members[k];
            let wanted = self.side == Side::None || place(&self.lacking, party) < self.lacking.len();
            if wanted && !self.book.lied[party as usize - 1] && !self.behind[place(&self.shape.listed, party)]
            {
                out.push(party);
            }
        }
        out
    }

    /// The deliveries of the next round. A member gets all messages that it has not taken. One that was silent gets an
    /// empty delivery, and catches up once it answers.
    pub fn outgoing(&self) -> Vec<(u32, Vec<u8>)> {
        if self.side == Side::Attest {
            return self.requests_to_attest();
        }
        let (served, mut out) = (self.served(), Vec::new());
        for k in 0..served.len() {
            let i = place(&self.shape.listed, served[k]);
            let mut delivery = Vec::new();
            if !self.away[i] {
                for number in self.seen[i]..self.log.len() {
                    self.frame(&mut delivery, number, served[k]);
                }
            }
            out.push((served[k], delivery));
        }
        out
    }

    /// One reply for each served member, in their order. Other replies are dropped, and an empty one is silence.
    fn arrange(&self, mut replies: Replies) -> Replies {
        let (served, mut out) = (self.served(), Vec::new());
        for k in 0..served.len() {
            let mut found = None;
            for j in 0..replies.len() {
                if replies[j].0 == served[k] && found.is_none() {
                    found = core::mem::take(&mut replies[j].1);
                }
            }
            let empty = match &found {
                Some(bytes) => bytes.is_empty(),
                None => true,
            };
            out.push((served[k], if empty { None } else { found }));
        }
        out
    }

    /// Strikes a request to sign that fewer than T members echoed. Those that may have taken it are left behind.
    pub(crate) fn strike(&mut self) -> Event {
        let mut left = 0;
        for k in 0..self.members.len() {
            let (party, i) = (self.members[k], place(&self.shape.listed, self.members[k]));
            if self.sent[i] == self.log.len() {
                self.sent[i] -= 1;
                self.behind[i] = self.behind[i] || place(&self.lacking, party) == self.lacking.len();
            }
            if !self.behind[i] && !self.book.lied[party as usize - 1] {
                left += 1;
            }
        }
        if left < self.task.committee.t {
            return self.fail();
        }
        self.log.pop();
        self.view = self.idle_view;
        self.stage = Stage::Idle;
        Event::Declined
    }

    pub(crate) fn name(&mut self, party: u32) {
        self.book.lied[party as usize - 1] = true;
    }

    /// Notes the count of messages that a member says it has taken, and names it if the count cannot be true.
    fn back(&mut self, i: usize, bytes: &[u8]) {
        if bytes.len() == 5 && (bytes[0] == SEEN || bytes[0] == LACK) {
            let seen = u32::from_le_bytes([bytes[1], bytes[2], bytes[3], bytes[4]]) as usize;
            if seen < self.seen[i] || seen > self.sent[i] {
                self.name(self.shape.listed[i]);
            } else {
                self.seen[i] = seen;
                self.away[i] = false;
            }
        }
    }

    /// Whether an honest member can stop at message number k, for want of tags or of its caller's approval.
    fn may_lack(&self, k: usize) -> bool {
        if k >= self.log.len() {
            return false;
        }
        let kind = self.log[k].common[0];
        kind == ECHOED || kind == OPENED || kind == VOTED || kind == SIGN || kind == SIGN_APPROVED
    }

    /// Notes silence and returns, and keeps the answers to the last message. A replay needs no digest of a dealing.
    fn sort(&mut self, mut replies: Replies) -> Vec<(u32, Vec<u8>)> {
        let mut answers = Vec::new();
        let last = self.log.len() - 1;
        let next = self.log.len();
        self.lacking = Vec::new();
        for k in 0..replies.len() {
            let party = replies[k].0;
            let i = place(&self.shape.listed, party);
            let bytes = match core::mem::take(&mut replies[k].1) {
                Some(bytes) => bytes,
                None => Vec::new(),
            };
            if !self.away[i] {
                self.sent[i] = next;
            }
            if bytes.is_empty() {
                self.away[i] = true;
                self.book.silent[party as usize - 1] = true;
            } else if bytes.len() == 1 && bytes[0] == DONE && self.task.kind != Kind::Keygen {
                self.behind[i] = true;
                self.book.gone[party as usize - 1] = true;
            } else if self.away[i] {
                self.back(i, &bytes);
            } else if bytes.len() == 5 && bytes[0] == LACK {
                self.back(i, &bytes);
                if !self.may_lack(self.seen[i]) {
                    self.name(party);
                } else if self.seen[i] == last {
                    self.lacking.push(party);
                } else {
                    self.behind[i] = true;
                }
            } else {
                self.seen[i] = next;
                if last > 0 {
                    self.log[last].replies[i] = Some(digest(OF_REPLY, &bytes));
                }
                answers.push((party, bytes));
            }
        }
        answers
    }

    /// Takes the replies to the last deliveries, in any order. The delivery after Event::Ready needs no such call.
    pub fn incoming(&mut self, replies: Replies) -> Event {
        if self.stage == Stage::Idle {
            return Event::Ready;
        } else if self.stage == Stage::Over {
            return Event::Failed;
        }
        let replies = self.arrange(replies);
        if self.side == Side::Attest {
            return self.attested(&replies);
        }
        let mut answers = self.sort(replies);
        if self.side == Side::Again {
            answers = self.rejoin(answers);
        } else if self.needs_signatures(answers.len()) {
            self.held = answers;
            self.side = Side::Attest;
            return Event::Continue;
        }
        match self.stage {
            Stage::Dealing => self.dealt(&answers),
            Stage::Answers => self.answered(&answers),
            Stage::Products | Stage::Folding | Stage::Last => self.parts(&answers),
            Stage::EchoView => {
                let next = if self.task.kind == Kind::Reshare { Stage::EchoUse } else { Stage::Ends };
                self.echoes(&answers, next)
            }
            Stage::Ends => self.ends(&answers),
            Stage::Votes => self.relay(&answers, VOTED, Stage::Seeds),
            Stage::Seeds => self.replay(&answers),
            _ => self.in_use(&answers),
        }
    }

    /// Whether members lack the tags of the last message, and too few went on or a disclosure may need them.
    fn needs_signatures(&self, answers: usize) -> bool {
        let short =
            answers < self.task.committee.t || self.stage == Stage::Seeds || self.stage == Stage::Ends;
        short && !self.lacking.is_empty() && self.vouched.entry + 1 == self.log.len()
    }

    fn requests_to_attest(&self) -> Vec<(u32, Vec<u8>)> {
        let mut out = Vec::new();
        for k in 0..self.vouched.senders.len() {
            let mut delivery = alloc::vec![255, 255, 255, 255, 65, 0, 0, 0, ATTEST];
            delivery.extend_from_slice(&self.vouched.statements[k]);
            out.push((self.vouched.senders[k], delivery));
        }
        out
    }

    /// The valid signature in the reply of sender k, or nothing.
    fn signature_of(&self, k: usize, reply: &Option<Vec<u8>>) -> Vec<u8> {
        match reply {
            Some(bytes) if bytes.len() == 1 + ID_SIG_BYTES && bytes[0] == ATTESTED => {
                let (party, what) = (self.vouched.senders[k], &self.vouched.statements[k]);
                if self.task.committee.signed(party, STATEMENT, what, &bytes[1..]) {
                    bytes[1..].to_vec()
                } else {
                    Vec::new()
                }
            }
            _ => Vec::new(),
        }
    }

    /// Whether the reply says that the party has erased the sharing.
    fn ended(&self, reply: &Option<Vec<u8>>) -> bool {
        match reply {
            Some(bytes) => bytes.len() == 1 && bytes[0] == DONE && self.task.kind != Kind::Keygen,
            None => false,
        }
    }

    /// Names each sender of tags that signs falsely, and puts the signatures in place of the tags if T hold.
    fn attested(&mut self, replies: &Replies) -> Event {
        let (mut signers, mut signatures) = (Vec::new(), Vec::new());
        for k in 0..self.vouched.senders.len() {
            let (party, signature) = (self.vouched.senders[k], self.signature_of(k, &replies[k].1));
            if !signature.is_empty() {
                signers.push(party);
                signatures.extend_from_slice(&signature);
            } else if self.ended(&replies[k].1) {
                self.book.gone[party as usize - 1] = true;
            } else if replies[k].1.is_some() {
                self.name(party);
            } else {
                self.book.silent[party as usize - 1] = true;
            }
        }
        if signers.len() < self.task.committee.t {
            return self.fail();
        }
        for k in 0..self.lacking.len() {
            let l = place(&self.members, self.lacking[k]);
            let mut own = self.log[self.vouched.entry].own[l][..self.vouched.at].to_vec();
            put_parties(&mut own, &signers);
            own.extend_from_slice(&signatures);
            self.log[self.vouched.entry].own[l] = own;
        }
        self.side = Side::Again;
        Event::Continue
    }

    /// Names the members that still say that they lack a quorum, and joins the late answers to those held.
    fn rejoin(&mut self, mut late: Vec<(u32, Vec<u8>)>) -> Vec<(u32, Vec<u8>)> {
        for k in 0..self.lacking.len() {
            self.name(self.lacking[k]);
        }
        let mut held = core::mem::take(&mut self.held);
        let (mut out, mut a, mut b) = (Vec::new(), 0, 0);
        while a < held.len() || b < late.len() {
            if b == late.len() || (a < held.len() && held[a].0 < late[b].0) {
                out.push((held[a].0, core::mem::take(&mut held[a].1)));
                a += 1;
            } else {
                out.push((late[b].0, core::mem::take(&mut late[b].1)));
                b += 1;
            }
        }
        self.side = Side::None;
        out
    }

    /// The statement that members make at this stage on a body.
    fn statement(&self, body: &Digest) -> Digest {
        let kind = match self.stage {
            Stage::EchoView => ON_VIEW,
            Stage::Ends => ON_ENDS,
            Stage::EchoUse => ON_USE,
            Stage::First => ON_FIRST,
            Stage::Second => ON_SECOND,
            Stage::Third => ON_THIRD,
            _ => ON_VOTE,
        };
        let view = if kind == ON_VOTE { [0; 64] } else { self.view };
        Topic { kind, session: self.shape.session, view }.on(body)
    }

    /// Notes the statements of the kept answers, whose bodies have size bytes, for the message that comes next.
    fn note(&mut self, answers: &[(u32, Vec<u8>)], kept: &[usize], size: usize, at: usize) {
        let (mut senders, mut statements) = (Vec::new(), Vec::new());
        for k in 0..kept.len() {
            let bytes = &answers[kept[k]].1;
            let body = if bytes[0] == TAGS { [0; 64] } else { digest(OF_BODY, &bytes[1..1 + size]) };
            senders.push(answers[kept[k]].0);
            statements.push(self.statement(&body));
        }
        self.vouched = Vouched { entry: self.log.len(), senders, statements, at };
    }

    pub(crate) fn fail(&mut self) -> Event {
        self.stage = Stage::Over;
        Event::Failed
    }

    fn vote(&mut self) -> Event {
        self.vouched.entry = 0;
        self.send(alloc::vec![VOTE], Vec::new(), Stage::Votes)
    }

    /// The places at which the parcels of a dealing start, with the end last.
    fn parcels(&self, dealer: u32) -> Vec<usize> {
        let mut starts = alloc::vec![1 + self.shape.header_len() + ID_SIG_BYTES];
        for i in 0..self.shape.listed.len() {
            starts.push(starts[i] + self.shape.parcel_len(dealer, self.shape.listed[i]));
        }
        starts
    }

    /// Whether each parcel fits a header of size bytes that parses.
    fn parcels_fit(&self, dealer: u32, bytes: &[u8], size: usize, starts: &[usize]) -> bool {
        let mut ok = true;
        for i in 0..self.shape.listed.len() {
            let party = self.shape.listed[i];
            if party != dealer
                && !parcel_fits(
                    &self.shape,
                    dealer,
                    party,
                    &bytes[1..1 + size],
                    &bytes[starts[i]..starts[i + 1]],
                )
            {
                ok = false;
            }
        }
        ok
    }

    fn dealing_holds(&self, dealer: u32, bytes: &[u8]) -> bool {
        let (starts, size) = (self.parcels(dealer), self.shape.header_len());
        if bytes[0] != DEAL
            || bytes.len() != starts[starts.len() - 1]
            || !header_parses(&self.shape, &bytes[1..1 + size])
        {
            return false;
        }
        let what = self.shape.named(OF_HEADER, dealer, &bytes[1..1 + size]);
        self.task.committee.signed(dealer, HEADER, &what, &bytes[1 + size..starts[0]])
            && self.parcels_fit(dealer, bytes, size, &starts)
    }

    /// The sealed keys of a dealing, with zeros at the dealer's place.
    fn seals_in(&self, dealer: u32, bytes: &[u8], starts: &[usize]) -> Vec<u8> {
        let mut out = Vec::new();
        for i in 0..self.shape.listed.len() {
            if self.shape.listed[i] == dealer {
                out.extend_from_slice(&[0; SEAL_BYTES]);
            } else {
                out.extend_from_slice(&bytes[starts[i]..starts[i] + SEAL_BYTES]);
            }
        }
        out
    }

    /// Keeps every timely dealer whose dealing has its form.
    fn dealt(&mut self, answers: &[(u32, Vec<u8>)]) -> Event {
        let mut dealers = Vec::new();
        let mut places = Vec::new();
        for k in 0..answers.len() {
            if self.dealing_holds(answers[k].0, &answers[k].1) {
                dealers.push(answers[k].0);
                places.push(k);
            } else {
                self.name(answers[k].0);
            }
        }
        let d = dealers.len();
        if d < self.task.committee.t {
            return self.fail();
        }
        let attempts = self.task.attempts_with(self.shape.listed.len(), d);
        if self.task.kind == Kind::Sign && attempts == 0 {
            return self.fail();
        }
        let mut common = alloc::vec![TEST];
        put_parties(&mut common, &dealers);
        let mut own = alloc::vec![Vec::new(); d];
        for k in 0..d {
            let (bytes, starts) = (&answers[places[k]].1, self.parcels(dealers[k]));
            common.extend_from_slice(&bytes[1..starts[0]]);
            self.headers.push(bytes[1..1 + self.shape.header_len()].to_vec());
            self.seals.push(self.seals_in(dealers[k], bytes, &starts));
            for l in 0..d {
                let i = place(&self.shape.listed, dealers[l]);
                own[l].extend_from_slice(&bytes[starts[i]..starts[i + 1]]);
            }
        }
        self.view = self.task.first_view(&self.shape.session, &common[1..], self.shape.header_len());
        self.members = dealers;
        if self.task.kind != Kind::Reshare {
            let zeros = alloc::vec![0; self.task.work_values()];
            self.shadow = Some(Work::new(&self.task, attempts, &zeros, 0));
            self.live = if self.task.kind == Kind::Sign { attempts } else { 1 };
        }
        self.new_round(self.live * opens(&self.task, 0));
        if self.request.active.len() <= 2 * self.shape.f {
            return self.fail();
        }
        for l in 0..d {
            self.request.put(&mut own[l]);
        }
        let next = if self.task.kind == Kind::Reshare { Stage::EchoView } else { Stage::Products };
        self.send(common, own, next)
    }

    /// The members that are neither named nor away, and have taken the last message.
    fn present(&self) -> Vec<u32> {
        let mut out = Vec::new();
        for k in 0..self.members.len() {
            let party = self.members[k];
            let i = place(&self.shape.listed, party);
            if !self.book.lied[party as usize - 1] && !self.away[i] && self.seen[i] >= self.log.len() {
                out.push(party);
            }
        }
        out
    }

    /// The present members that have never been silent. Groups come from them, so reruns are few.
    fn steady(&self) -> Vec<u32> {
        let (present, mut out) = (self.present(), Vec::new());
        for k in 0..present.len() {
            if !self.book.silent[present[k] as usize - 1] {
                out.push(present[k]);
            }
        }
        out
    }

    fn new_round(&mut self, n: usize) {
        self.sums = alloc::vec![0; n];
        self.request = Request { active: self.steady(), blocks: numbers(self.members.len()) };
    }

    /// The parts that a member owes under the current request, if its answer holds them.
    fn owed(&self, party: u32, bytes: &[u8]) -> Option<Vec<u32>> {
        let mut count = 0;
        for k in 0..self.request.blocks.len() {
            let at =
                self.request.block(self.request.blocks[k], self.members.len(), self.shape.f, self.sums.len());
            if place(&at.group, party) < at.group.len() {
                count += at.end - at.start;
            }
        }
        if bytes[0] == PARTS && bytes.len() == 1 + packed_len(count) { unpack(bytes, 1, count) } else { None }
    }

    /// Adds the parts of the blocks whose groups answered in full, and asks again for the others.
    fn parts(&mut self, answers: &[(u32, Vec<u8>)]) -> Event {
        let (mut parties, mut parts, mut complaint) = (Vec::new(), Vec::new(), false);
        for k in 0..answers.len() {
            let (party, bytes) = (answers[k].0, &answers[k].1);
            match self.owed(party, bytes) {
                Some(values) => {
                    parties.push(party);
                    parts.push(values);
                }
                None if bytes.len() == 1 && bytes[0] == COMPLAINT => complaint = true,
                None if self.log.len() == 2 && bytes[0] == OBJECT => {}
                None => self.name(party),
            }
        }
        let objected = self.objections(answers);
        if complaint && !objected {
            return self.vote();
        }
        let mut read = alloc::vec![0; parties.len()];
        let mut missing = Vec::new();
        for k in 0..self.request.blocks.len() {
            let at =
                self.request.block(self.request.blocks[k], self.members.len(), self.shape.f, self.sums.len());
            let mut whole = true;
            for g in 0..at.group.len() {
                whole = whole && place(&parties, at.group[g]) < parties.len();
            }
            for j in 0..parties.len() {
                if place(&at.group, parties[j]) < at.group.len() {
                    if whole {
                        for v in at.start..at.end {
                            self.sums[v] = add(self.sums[v], parts[j][read[j] + v - at.start]);
                        }
                    }
                    read[j] += at.end - at.start;
                }
            }
            if !whole {
                missing.push(self.request.blocks[k]);
            }
        }
        if self.present().len() < self.task.committee.t || self.steady().len() <= 2 * self.shape.f {
            return self.fail();
        }
        if objected {
            self.request.blocks = missing;
            return self.ask_answers();
        }
        if missing.is_empty() {
            return self.announce();
        }
        self.request = Request { active: self.steady(), blocks: missing };
        let mut again = alloc::vec![AGAIN];
        self.request.put(&mut again);
        self.send(again, Vec::new(), self.stage)
    }

    /// The codes of the objections in one answer, if they hold, are the sender's own and are new.
    fn objections_of(&self, party: u32, bytes: &[u8]) -> Option<Vec<u32>> {
        let codes = objections_at(&self.task.committee, &self.members, bytes, 1)?;
        let mut ok = !codes.is_empty();
        for k in 0..codes.len() {
            ok = ok && codes[k] / 256 == party && !objected(&self.shape, codes[k] % 256, party);
        }
        if ok { Some(codes) } else { None }
    }

    /// How many of these objections the book lacks. It may hold some from a batch that runs beside this one.
    fn unfiled(&self, codes: &[u32]) -> usize {
        let mut count = codes.len();
        for j in 0..self.book.objections.len() {
            if place(codes, code_at(&self.book.objections, j)) < codes.len() {
                count -= 1;
            }
        }
        count
    }

    /// Files an objection in the book, in order.
    fn file(&mut self, record: &[u8]) {
        self.book.objections.push(record.to_vec());
        let mut k = self.book.objections.len() - 1;
        while k > 0 && head(&self.book.objections[k - 1]) > head(&self.book.objections[k]) {
            self.book.objections.swap(k - 1, k);
            k -= 1;
        }
    }

    /// Takes the objections among the answers to the test, and names a party whose objections fail or pass f in all.
    fn objections(&mut self, answers: &[(u32, Vec<u8>)]) -> bool {
        for k in 0..answers.len() {
            let (party, bytes) = (answers[k].0, &answers[k].1);
            if self.log.len() == 2 && bytes[0] == OBJECT {
                let mut count = 0;
                for j in 0..self.book.objections.len() {
                    count += (self.book.objections[j][0] as u32 == party) as usize;
                }
                match self.objections_of(party, bytes) {
                    Some(codes) if count + self.unfiled(&codes) <= self.shape.f => {
                        for j in 0..codes.len() {
                            if self.unfiled(&codes[j..j + 1]) == 1 {
                                self.file(&bytes[1 + j * OBJECTION_BYTES..1 + (j + 1) * OBJECTION_BYTES]);
                            }
                        }
                        self.objections.extend_from_slice(&codes);
                        self.log[1].replies[place(&self.shape.listed, party)] = None;
                    }
                    _ => self.name(party),
                }
            }
        }
        self.log.len() == 2 && !self.objections.is_empty()
    }

    fn ask_answers(&mut self) -> Event {
        let mut message = alloc::vec![OBJECTED];
        for k in 0..self.book.objections.len() {
            let this = code(self.book.objections[k][0] as u32, self.book.objections[k][1] as u32);
            if place(&self.objections, this) < self.objections.len() {
                message.extend_from_slice(&self.book.objections[k]);
            }
        }
        self.send(message, Vec::new(), Stage::Answers)
    }

    /// The place of the answer to objection k among those of its dealer, and their number.
    fn answer_place(&self, k: usize) -> (usize, usize) {
        let (mut before, mut all) = (0, 0);
        for j in 0..self.objections.len() {
            if self.objections[j] % 256 == self.objections[k] % 256 {
                before += (j < k) as usize;
                all += 1;
            }
        }
        (before, all)
    }

    /// Passes on the answers. A dealer that gives none is noted, and the batch ends.
    fn answered(&mut self, answers: &[(u32, Vec<u8>)]) -> Event {
        let (mut from, mut seals) =
            (alloc::vec![Vec::new(); self.members.len()], alloc::vec![Vec::new(); self.members.len()]);
        let mut whole = true;
        for k in 0..self.objections.len() {
            let (to, dealer) = (place(&self.members, self.objections[k] / 256), self.objections[k] % 256);
            let (before, all) = self.answer_place(k);
            let mut found = false;
            for j in 0..answers.len() {
                let bytes = &answers[j].1;
                if answers[j].0 == dealer && bytes[0] == ANSWER && bytes.len() == 1 + all * SEAL_BYTES {
                    from[to].push(dealer);
                    seals[to]
                        .extend_from_slice(&bytes[1 + before * SEAL_BYTES..1 + (before + 1) * SEAL_BYTES]);
                    found = true;
                }
            }
            if !found {
                self.missed(dealer, answers);
                whole = false;
            }
        }
        self.request.active = self.steady();
        if !whole
            || self.present().len() < self.task.committee.t
            || self.request.active.len() <= 2 * self.shape.f
        {
            return self.fail();
        }
        let mut own = Vec::new();
        for l in 0..self.members.len() {
            let mut out = Vec::new();
            put_parties(&mut out, &from[l]);
            out.extend_from_slice(&seals[l]);
            self.request.put(&mut out);
            own.push(out);
        }
        let next = if self.task.kind == Kind::Reshare { Stage::EchoView } else { Stage::Products };
        self.send(alloc::vec![ANSWERED], own, next)
    }

    /// The size and the stage of the round after a round of products.
    fn after_products(&mut self) -> (usize, Stage) {
        self.left += self.sums.len();
        let mut next = (FOLD_VALUES, Stage::Folding);
        if let Some(mut shadow) = self.shadow.take() {
            shadow.ask();
            shadow.take(&self.task, &self.sums);
            self.live = shadow.live();
            if shadow.taken() < rounds(self.task.kind) && self.live > 0 {
                next = (self.live * opens(&self.task, shadow.taken()), Stage::Products);
                self.shadow = Some(shadow);
            } else {
                let ready = shadow.ready();
                for a in 0..ready.len() {
                    self.d.push(ready[a].d.clone());
                }
            }
        }
        next
    }

    /// Sends the sums of a round with the request for the next.
    fn announce(&mut self) -> Event {
        let mut message = alloc::vec![SUMS];
        pack(&mut message, &self.sums, 0, self.sums.len());
        self.view = hash::view(&self.view, SUMS, &message[1..]);
        let (size, next) = if self.stage == Stage::Products {
            self.after_products()
        } else if self.stage == Stage::Last {
            (0, Stage::EchoView)
        } else {
            self.left = self.left.div_ceil(16);
            if self.left == 1 { (LAST_VALUES, Stage::Last) } else { (FOLD_VALUES, Stage::Folding) }
        };
        if next != Stage::Products {
            let challenge = hash::challenge(&self.view);
            if self.stage == Stage::Last && challenge == ZERO {
                return self.vote();
            }
            self.view = hash::view(&self.view, CHALLENGE, &packed(&challenge));
        }
        self.new_round(size);
        self.request.put(&mut message);
        self.send(message, Vec::new(), next)
    }

    /// Appends the senders of the kept answers, and the tag of each for the receiver. The tags of an answer start at place at.
    fn put_tags(
        &self,
        out: &mut Vec<u8>,
        answers: &[(u32, Vec<u8>)],
        kept: &[usize],
        at: usize,
        receiver: u32,
    ) {
        let mut others = Vec::new();
        let mut tags = Vec::new();
        for k in 0..kept.len() {
            let sender = answers[kept[k]].0;
            if sender != receiver {
                let skip = if receiver > sender { 1 } else { 0 };
                others.push(sender);
                tags.extend_from_slice(&seed_at(
                    &answers[kept[k]].1,
                    at + 32 * (place(&self.members, receiver) - skip),
                ));
            }
        }
        put_parties(out, &others);
        out.extend_from_slice(&tags);
    }

    /// Passes on the tags of T or more members, and names the senders of other answers.
    pub(crate) fn relay(&mut self, answers: &[(u32, Vec<u8>)], kind: u8, next: Stage) -> Event {
        let mut kept = Vec::new();
        for k in 0..answers.len() {
            if answers[k].1[0] == TAGS && answers[k].1.len() == 1 + 32 * (self.members.len() - 1) {
                kept.push(k);
            } else {
                self.name(answers[k].0); // no tags
            }
        }
        if kept.len() < self.task.committee.t {
            return self.fail();
        }
        self.note(answers, &kept, 0, 0);
        if kind == ECHOED {
            self.view = hash::view(&self.view, ECHOED, &[]);
        }
        let mut own = Vec::new();
        for l in 0..self.members.len() {
            let mut out = Vec::new();
            self.put_tags(&mut out, answers, &kept, 1, self.members[l]);
            own.push(out);
        }
        self.send(alloc::vec![kind], own, next)
    }

    /// Passes on echoes, unless objections need answers or a member complains at the echo of the view.
    pub(crate) fn echoes(&mut self, answers: &[(u32, Vec<u8>)], next: Stage) -> Event {
        let mut complaint = false;
        for k in 0..answers.len() {
            complaint = complaint || (answers[k].1.len() == 1 && answers[k].1[0] == COMPLAINT);
        }
        if self.objections(answers) {
            return self.ask_answers();
        }
        if complaint && self.stage == Stage::EchoView {
            return self.vote();
        }
        self.relay(answers, ECHOED, next)
    }

    /// Decodes vectors of n shares that are followed by this many bytes of tags, and names the senders of false ones.
    /// The sender of a malformed answer is named also if too few vectors agree.
    pub(crate) fn decoded(
        &mut self,
        answers: &[(u32, Vec<u8>)],
        kind: u8,
        n: usize,
        tags: usize,
    ) -> Option<(Vec<u32>, Vec<Shares>)> {
        let (mut parties, mut vectors) = (Vec::new(), Vec::new());
        for k in 0..answers.len() {
            let bytes = &answers[k].1;
            if bytes[0] == kind
                && bytes.len() == 1 + packed_len(n) + tags
                && let Some(v) = unpack(bytes, 1, n)
            {
                parties.push(answers[k].0);
                vectors.push(Shares(v));
            } else {
                self.name(answers[k].0); // no vector
            }
        }
        let (good, vectors) = decode(parties, vectors, self.shape.f, n)?;
        for k in 0..answers.len() {
            if place(&good, answers[k].0) == good.len() {
                self.name(answers[k].0);
            }
        }
        Some((good, vectors))
    }

    /// A robust opening: the values, and for each member f vectors of others with all tags of true senders.
    pub(crate) fn open(&mut self, answers: &[(u32, Vec<u8>)], n: usize) -> Option<(Vec<u32>, Vec<Vec<u8>>)> {
        let f = self.shape.f;
        let (good, vectors) = self.decoded(answers, SHARES, n, 32 * (self.members.len() - 1))?;
        let mut kept = Vec::new();
        for k in 0..answers.len() {
            if place(&good, answers[k].0) < good.len() {
                kept.push(k);
            }
        }
        let mut own = Vec::new();
        for l in 0..self.members.len() {
            let (mut base, mut shares) = (Vec::new(), Vec::new());
            for k in 0..f + 1 {
                if base.len() < f && good[k] != self.members[l] {
                    base.push(good[k]);
                    shares.extend_from_slice(&answers[kept[k]].1[1..1 + packed_len(n)]);
                }
            }
            let mut out = Vec::new();
            put_parties(&mut out, &base);
            out.extend_from_slice(&shares);
            self.put_tags(&mut out, answers, &kept, 1 + packed_len(n), self.members[l]);
            own.push(out);
        }
        self.note(answers, &kept, packed_len(n), 1 + f + f * packed_len(n));
        let values = combine(&weights(&good[..f + 1], 0), &vectors, n).0.clone();
        self.view = hash::view(&self.view, OPENED, &packed(&values));
        Some((values, own))
    }

    /// True ends go out and lock the batch. False ones lead to votes.
    fn ends(&mut self, answers: &[(u32, Vec<u8>)]) -> Event {
        match self.open(answers, crate::check::END_VALUES) {
            Some((values, own)) if ends_meet(&values) => {
                if self.task.kind == Kind::Keygen && self.live == 0 {
                    return self.fail();
                }
                if self.task.kind == Kind::Keygen {
                    return self.send(alloc::vec![OPENED], own, Stage::EchoUse);
                }
                self.send(alloc::vec![OPENED], own, Stage::Idle);
                Event::Ready
            }
            _ => self.vote(),
        }
    }
}

/// The pair of parties that starts an objection, as one number.
fn head(objection: &[u8]) -> u32 {
    256 * objection[0] as u32 + objection[1] as u32
}
