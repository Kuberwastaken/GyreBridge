//! A party in one batch, up to the lock: hello, deal, test, products, check, echo, and votes on disclosure.
use crate::check::{Check, FOLD_VALUES, ends_meet};
use crate::circuit::Ready;
use crate::deal::{Dealing, Shape, deal, extract, header_parses, parcel_fits, receive};
use crate::ext::{KEM_BYTES, kem_key, valid_key};
use crate::extension::Ext;
use crate::field::Shares;
use crate::finish::{Challenge, Doubt, transformed};
use crate::hash::{self, Digest, Seed, digest};
use crate::links::{Links, Request, Topic};
use crate::message::*;
use crate::task::{Committee, Held, ID_SIG_BYTES, Identity, Kind, STACK, Share, Task};
use crate::transport::{
    OBJECTION_BYTES, SEAL_BYTES, objected, objections_at, put_answers, put_objection, seals, unseal,
    unseal_link,
};
use crate::wire::{
    digest_at, pack, packed, packed_len, parties_at, place, put_heads, put_unsigned, same, unpack,
};
use crate::work::{Work, rounds};
use alloc::boxed::Box;
use alloc::vec::Vec;
use zeroize::Zeroize;

/// Bytes of a hello before its signature (a nonce and a spare KEM key), and with it.
pub const HELLO_HEAD: usize = 64 + KEM_BYTES;
/// See [HELLO_HEAD].
pub const HELLO_BYTES: usize = HELLO_HEAD + ID_SIG_BYTES;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Stage {
    Hello,
    Dealt,
    Objected,
    Products,
    Folding,
    Last,
    EchoedView,
    ShownEnds,
    Complained,
    Voted,
    Locked,
    EchoedUse,
    ShownFirst,
    ShownSecond,
    ShownThird,
    Finished,
}

/// The state of a party in one batch. It lives in memory alone. Seeds lie in boxes, so that a move leaves no copy.
pub struct Member {
    pub(crate) task: Task,
    pub(crate) task_name: Digest,
    pub(crate) stage: Stage,
    seen: u32,
    batch_seed: Box<[u8; 64]>,
    hedge_seed: Box<[u8; 64]>,
    calls: u64,
    /// The bytes that hedge the signatures of the current call.
    pub(crate) hedge: Box<[u8; 64]>,
    seed: Box<Seed>,
    spare_seed: Box<[u8; 64]>,
    pub(crate) link: Box<[u8; 64]>,
    hello: Vec<u8>,
    pub(crate) shape: Shape,
    dealing: Option<Dealing>,
    /// The keys from the dealers, the dealers whose keys are missing, and the test that waits for them.
    received: Vec<Seed>,
    missing: Vec<u32>,
    waiting: Vec<u8>,
    pub(crate) links: Links,
    pub(crate) view: Digest,
    stated: Option<Digest>,
    earlier: Option<Digest>,
    folds: usize,
    pub(crate) fresh: Shares,
    work: Option<Work>,
    check: Option<Check>,
    /// The local values of the current round, or the shares shown last.
    pub(crate) local: Shares,
    pub(crate) ready: Vec<Ready>,
    /// The share of s1, or in key generation those of rho, s1 and s2.
    pub(crate) key: Shares,
    pub(crate) key_hat: Shares,
    pub(crate) approved: Option<Digest>,
    pub(crate) first: usize,
    pub(crate) mu: [u8; 64],
    pub(crate) challenges: Vec<Challenge>,
    pub(crate) doubts: Vec<Doubt>,
    pub(crate) rho: [u8; 32],
    pub(crate) stored: Option<Share>,
    pub(crate) certificate: Vec<u8>,
    /// The current message ends its delivery, so its answer leaves.
    last: bool,
    /// A key failed where no objection could mend it: under a spare key, or in an answer.
    failed: bool,
}

impl Drop for Member {
    fn drop(&mut self) {
        self.seed.zeroize();
        self.spare_seed.zeroize();
        self.batch_seed.zeroize();
        self.hedge_seed.zeroize();
        self.hedge.zeroize();
        self.link.zeroize();
        self.received.zeroize();
    }
}

/// Whether the hello at place at has a valid key and the signature of the party.
pub fn hello_holds(who: &Committee, task: &Digest, party: u32, bytes: &[u8], at: usize) -> bool {
    let what = hello_statement(task, party, &bytes[at..at + HELLO_HEAD]);
    valid_key(&bytes[at + 64..at + HELLO_HEAD])
        && who.signed(party, HELLO, &what, &bytes[at + HELLO_HEAD..at + HELLO_BYTES])
}

/// The digest that a hello signs.
fn hello_statement(task: &Digest, party: u32, head: &[u8]) -> Digest {
    let mut bytes = task.to_vec();
    bytes.push(party as u8);
    bytes.extend_from_slice(head);
    digest(OF_HELLO, &bytes)
}

/// The shape of the dealings, from the message that starts the batch: parties, their hellos, and objections among them.
pub fn shape_of(task: &Task, start: &[u8]) -> Option<Shape> {
    let (who, name) = (&task.committee, task.name());
    let listed = parties_at(start, 0, &who.parties())?;
    let (m, end) = (listed.len(), 1 + listed.len() * (1 + HELLO_BYTES));
    if m < who.t || m > who.t + who.f || start.len() < end {
        return None;
    }
    let objections = objections_at(who, &listed, start, end)?;
    let mut spare = Vec::with_capacity(m * KEM_BYTES);
    for k in 0..m {
        let at = 1 + m + k * HELLO_BYTES;
        if hello_holds(&task.committee, &name, listed[k], start, at) {
            spare.extend_from_slice(&start[at + 64..at + HELLO_HEAD]);
        }
    }
    if spare.len() != m * KEM_BYTES {
        return None;
    }
    let mut bytes = name.to_vec();
    put_unsigned(&mut bytes, start, 0, HELLO_HEAD, HELLO_BYTES);
    put_heads(&mut bytes, start, end, 2, OBJECTION_BYTES);
    Some(Shape {
        session: digest(OF_BATCH, &bytes),
        listed,
        spare,
        objections,
        f: task.committee.f,
        len: task.rows(m) + 16,
    })
}

impl Member {
    fn blank(task: Task, party: u32) -> Member {
        let (listed, spare, objections) = (Vec::new(), Vec::new(), Vec::new());
        let shape = Shape { session: [0; 64], listed, spare, objections, f: task.committee.f, len: 0 };
        Member {
            task_name: task.name(),
            task,
            stage: Stage::Hello,
            seen: 0,
            batch_seed: Box::new([0; 64]),
            hedge_seed: Box::new([0; 64]),
            calls: 0,
            hedge: Box::new([0; 64]),
            seed: Box::new([0; 32]),
            spare_seed: Box::new([0; 64]),
            link: Box::new([0; 64]),
            hello: Vec::new(),
            shape,
            dealing: None,
            received: Vec::new(),
            missing: Vec::new(),
            waiting: Vec::new(),
            links: Links::new(&[0; 64], party, &[], &[], &[]),
            view: [0; 64],
            stated: None,
            earlier: None,
            folds: 0,
            fresh: Shares::zeros(0),
            work: None,
            check: None,
            local: Shares::zeros(0),
            ready: Vec::new(),
            key: Shares::zeros(0),
            key_hat: Shares::zeros(0),
            approved: None,
            first: 0,
            mu: [0; 64],
            challenges: Vec::new(),
            doubts: Vec::new(),
            rho: [0; 32],
            stored: None,
            certificate: Vec::new(),
            last: true,
            failed: false,
        }
    }

    /// Joins one batch of a task that the caller approves, with 64 fresh bytes, and gives the hello. The link seed must
    /// be the one behind the record, and the share the one that the task names, with this seed in it, so that nobody can make
    /// one up without the seed. In key generation the seed must be free, since a stored share bars a second key, be it
    /// whole or damaged. Else the result is None.
    pub fn join(
        me: &Identity,
        task: Task,
        party: u32,
        link: &[u8; 64],
        held: Held<&Share>,
        fresh: &[u8; 64],
    ) -> Option<(Member, Vec<u8>)> {
        match held {
            Held::Nothing => Member::enter(me, task, party, link, None, fresh),
            Held::Whole(share) => Member::enter(me, task, party, link, Some(share), fresh),
            Held::Damaged => None,
        }
    }

    fn enter(
        me: &Identity,
        task: Task,
        party: u32,
        link: &[u8; 64],
        share: Option<&Share>,
        fresh: &[u8; 64],
    ) -> Option<(Member, Vec<u8>)> {
        ct::wiped!(STACK, {
            if !task.valid() || party == 0 || party as usize > task.committee.keys.len() {
                return None;
            }
            let linked = kem_key(&hash::link_kem_seed(link))[..] == task.committee.link_key(party)[..];
            if task.committee.keys[party as usize - 1] != me.public || !linked {
                return None;
            }
            if task.kind == Kind::Keygen && share.is_some() {
                return None;
            }
            let mut member = Member::blank(task, party);
            if let Some(sharing) = &member.task.sharing {
                let held = share?;
                let named =
                    held.sharing.name == sharing.name && held.committee == member.task.committee.name();
                if !named
                    || held.party != party
                    || held.form != member.task.form
                    || held.sharing.key.t != sharing.key.t
                    || held.sharing.key.rho != sharing.key.rho
                    || !same(&held.link, link)
                {
                    return None;
                }
                member.key = held.s1.copy();
                member.key_hat = transformed(&sharing.key, &held.s1.0);
            }
            *member.link = *link;
            *member.hedge_seed = hash::hedge_seed(link, fresh, &member.task_name);
            *member.batch_seed = hash::batch_seed(link, fresh, &member.task_name);
            *member.spare_seed = hash::spare_seed(link, fresh, &member.task_name);
            let mut hello = hash::nonce(link, fresh, &member.task_name).to_vec();
            hello.extend_from_slice(&kem_key(&member.spare_seed));
            let hedge = hash::hedge(&member.hedge_seed, 0);
            let sig = me.sign_under(HELLO, &hello_statement(&member.task_name, party, &hello), &hedge);
            hello.extend_from_slice(&sig);
            ct::open_slice(&hello);
            member.hello = hello.clone();
            Some((member, hello))
        })
    }

    /// A member as the coordinator replays it after disclosure, from its seed, its dealing and the keys toward it. It has taken
    /// one message, holds no key share and signs nothing.
    pub fn replay(
        task: Task,
        party: u32,
        shape: Shape,
        seed: Seed,
        dealing: Dealing,
        received: Vec<Seed>,
    ) -> Member {
        let mut member = Member::blank(task, party);
        member.shape = shape;
        member.dealing = Some(dealing);
        *member.seed = seed;
        member.received = received;
        member.stage = Stage::Dealt;
        member.seen = 1;
        member
    }

    /// The kind of answer, with the count of messages taken so far.
    fn count(&self, kind: u8) -> Vec<u8> {
        let mut out = alloc::vec![kind];
        out.extend_from_slice(&self.seen.to_le_bytes());
        out
    }

    /// Takes a delivery, which is a list of numbered messages, and answers the last. Messages that were taken before
    /// are skipped. An empty delivery asks how many were taken, and the number 2^32 - 1 marks a request to attest. A
    /// member that lacks valid tags, or declines a message, says so and stays where it is. An identity whose public
    /// key the task does not list for the member is refused, since its signatures would count for another party.
    pub fn step(&mut self, me: Option<&Identity>, delivery: &[u8]) -> Result<Vec<u8>, Abort> {
        if self.lists(me) { self.deliver(me, delivery) } else { Err(Abort::NotApproved) }
    }

    /// Whether the task lists the public key of this identity, if there is one, at the member's number.
    fn lists(&self, me: Option<&Identity>) -> bool {
        match me {
            Some(id) => self.task.committee.keys[self.links.me as usize - 1] == id.public,
            None => true,
        }
    }

    fn deliver(&mut self, me: Option<&Identity>, delivery: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            self.calls = self.calls.wrapping_add(1);
            *self.hedge = hash::hedge(&self.hedge_seed, self.calls);
            let mut result = if delivery.is_empty() { Ok(self.count(SEEN)) } else { Err(Abort::OutOfTurn) };
            let mut at = 0;
            while at < delivery.len() {
                let (number, len) = frame(delivery, at);
                if len > 0 && number == u32::MAX {
                    result = self.attest(me, &delivery[at + 8..at + 8 + len]);
                    at = delivery.len();
                } else if len == 0 || number > self.seen || number == u32::MAX - 1 {
                    result = Err(Abort::Malformed);
                    at = delivery.len();
                } else if number < self.seen {
                    at += 8 + len;
                } else {
                    self.last = at + 8 + len == delivery.len();
                    result = self.handle(me, delivery[at + 8], &delivery[at + 9..at + 8 + len]);
                    if result.is_ok() {
                        self.seen += 1;
                        at += 8 + len;
                    } else {
                        at = delivery.len();
                    }
                }
            }
            match result {
                Err(Abort::TooFew) | Err(Abort::NotApproved) => Ok(self.count(LACK)),
                other => other,
            }
        })
    }

    fn handle(&mut self, me: Option<&Identity>, kind: u8, body: &[u8]) -> Result<Vec<u8>, Abort> {
        if takes(self.stage, kind) {
            self.handle_early(me, kind, body)
        } else {
            self.handle_use(me, kind, body)
        }
    }

    /// A message of a kind that the member takes before its lock, at a stage that `takes` admits.
    fn handle_early(&mut self, me: Option<&Identity>, kind: u8, body: &[u8]) -> Result<Vec<u8>, Abort> {
        match kind {
            START => self.start(me, body),
            TEST => self.test(me, body),
            OBJECTED => self.answer(body),
            ANSWERED => self.answered(body),
            SUMS => self.sums(body),
            AGAIN => {
                let request = self.requested(body, 0)?;
                Ok(self.parts(&request))
            }
            ECHOED => self.echoed_view(body),
            OPENED => self.opened_ends(body),
            VOTE => {
                self.stage = Stage::Voted;
                Ok(self.echo(ON_VOTE))
            }
            _ => self.voted(body),
        }
    }

    /// What a tag of this kind covers now. Votes cover no view, since views may differ.
    pub(crate) fn topic(&self, kind: u8) -> Topic {
        let view = if kind == ON_VOTE { [0; 64] } else { self.view };
        Topic { kind, session: self.shape.session, view }
    }

    /// Appends tags on a body, and remembers the statement, which the member signs on request.
    fn vouch(&mut self, out: &mut Vec<u8>, kind: u8, body: &Digest) {
        let statement = self.topic(kind).on(body);
        self.links.tags(out, &statement);
        self.earlier = self.stated;
        self.stated = Some(statement);
    }

    pub(crate) fn echo(&mut self, kind: u8) -> Vec<u8> {
        let mut out = alloc::vec![TAGS];
        self.vouch(&mut out, kind, &[0; 64]);
        out
    }

    /// Shows shares under tags, and keeps them for the opening.
    pub(crate) fn show(&mut self, kind: u8, shares: Shares, next: Stage) -> Vec<u8> {
        ct::open_slice(&shares.0);
        let mut out = alloc::vec![SHARES];
        pack(&mut out, &shares.0, 0, shares.0.len());
        let body = digest(OF_BODY, &out[1..]);
        self.vouch(&mut out, kind, &body);
        self.local = shares;
        self.stage = next;
        out
    }

    /// Signs one of the last two statements that the member has tagged.
    fn attest(&self, me: Option<&Identity>, body: &[u8]) -> Result<Vec<u8>, Abort> {
        let identity = me.ok_or(Abort::OutOfTurn)?;
        if body.len() != 65 || body[0] != ATTEST {
            return Err(Abort::Malformed);
        }
        let asked = digest_at(body, 1);
        if self.stated != Some(asked) && self.earlier != Some(asked) {
            return Err(Abort::OutOfTurn);
        }
        let mut out = alloc::vec![ATTESTED];
        out.extend_from_slice(&identity.sign_under(STATEMENT, &asked, &self.hedge));
        Ok(out)
    }

    /// Draws the next challenge, which the view takes in at once.
    fn draw(&mut self) -> Ext {
        let challenge = hash::challenge(&self.view);
        self.view = hash::view(&self.view, CHALLENGE, &packed(&challenge));
        challenge
    }

    fn complain(&mut self) -> Vec<u8> {
        self.stage = Stage::Complained;
        alloc::vec![COMPLAINT]
    }

    /// B.2, steps 2 and 3. Checks the list, which must hold its own hello, and deals.
    fn start(&mut self, me: Option<&Identity>, body: &[u8]) -> Result<Vec<u8>, Abort> {
        let identity = me.ok_or(Abort::OutOfTurn)?;
        let shape = shape_of(&self.task, body).ok_or(Abort::Malformed)?;
        let (party, m) = (self.links.me, shape.listed.len());
        let at = 1 + m + place(&shape.listed, party) * HELLO_BYTES;
        if place(&shape.listed, party) == m || body[at..at + HELLO_HEAD] != self.hello[..HELLO_HEAD] {
            return Err(Abort::Malformed);
        }
        self.shape = shape;
        *self.seed = hash::session_seed(&self.batch_seed, &self.shape.session, party);
        self.batch_seed.zeroize();
        let sealed = seals(&self.shape, &self.task.committee, party, &self.seed, &self.link);
        let mut dealing = deal(&self.shape, party, &self.seed, &sealed);
        ct::open_slice(&dealing.header);
        let mut out = alloc::vec![DEAL];
        out.extend_from_slice(&dealing.header);
        out.extend_from_slice(&identity.sign_under(
            HEADER,
            &self.shape.named(OF_HEADER, party, &dealing.header),
            &self.hedge,
        ));
        out.extend_from_slice(&dealing.parcels);
        dealing.parcels = Vec::new();
        self.dealing = Some(dealing);
        self.stage = Stage::Dealt;
        Ok(out)
    }

    /// The request for parts that ends the body at place at.
    fn requested(&self, body: &[u8], at: usize) -> Result<Request, Abort> {
        Request::read(body, at, &self.links.members, self.shape.f).ok_or(Abort::Malformed)
    }

    fn parts(&self, request: &Request) -> Vec<u8> {
        let mut out = alloc::vec![PARTS];
        if self.last {
            self.links.parts(&mut out, &self.local.0, request, self.shape.f, &self.view);
        }
        out
    }

    /// Whether the signed header and the parcel of dealer k are well formed. The member's own header must be the one
    /// that it made.
    fn dealt(&self, own: &Dealing, dealer: u32, signed: &[u8], parcel: &[u8]) -> bool {
        let size = self.shape.header_len();
        let header = &signed[..size];
        let fits = if dealer == self.links.me {
            header[..] == own.header[..]
        } else {
            header_parses(&self.shape, header)
                && parcel_fits(&self.shape, dealer, self.links.me, header, parcel)
        };
        fits && self.task.committee.signed(
            dealer,
            HEADER,
            &self.shape.named(OF_HEADER, dealer, header),
            &signed[size..],
        )
    }

    /// The places at which the member's parcels start in a test with these dealers, with the end last.
    fn parcels(&self, dealers: &[u32]) -> Vec<usize> {
        let mut starts = alloc::vec![1 + dealers.len() * (1 + self.shape.header_len() + ID_SIG_BYTES)];
        for k in 0..dealers.len() {
            starts.push(starts[k] + self.shape.parcel_len(dealers[k], self.links.me));
        }
        starts
    }

    /// The dealers and the request of a test, if its lengths, signatures and digests hold.
    fn well_formed(&self, body: &[u8]) -> Option<(Vec<u32>, Request)> {
        let dealers = parties_at(body, 0, &self.shape.listed)?;
        let (d, size, starts) =
            (dealers.len(), self.shape.header_len() + ID_SIG_BYTES, self.parcels(&dealers));
        if d < self.task.committee.t || place(&dealers, self.links.me) == d {
            return None;
        }
        if self.task.kind == Kind::Sign && self.task.attempts_with(self.shape.listed.len(), d) == 0 {
            return None;
        }
        let request = Request::read(body, starts[d], &dealers, self.shape.f)?;
        let own = self.dealing.as_ref()?;
        let mut ok = true;
        for k in 0..d {
            let signed = &body[1 + d + k * size..1 + d + (k + 1) * size];
            if !ok || !self.dealt(own, dealers[k], signed, &body[starts[k]..starts[k + 1]]) {
                ok = false;
            }
        }
        if ok { Some((dealers, request)) } else { None }
    }

    /// The key from a dealer, out of the parcel at place at.
    fn key_from(&self, dealer: u32, body: &[u8], at: usize) -> Option<Seed> {
        let me = self.links.me;
        if dealer == me {
            return Some([0; 32]);
        }
        let (seal, name) = (&body[at..at + SEAL_BYTES], digest_at(body, at + SEAL_BYTES));
        if objected(&self.shape, dealer, me) {
            unseal(&self.shape, dealer, me, &self.spare_seed, seal, &name)
        } else {
            unseal_link(&self.shape, dealer, me, &self.link, seal, &name)
        }
    }

    /// Notes the keys from all dealers, with zeros for those that fail. A failure on a link waits for an answer.
    fn take_keys(&mut self, dealers: &[u32], body: &[u8]) {
        let starts = self.parcels(dealers);
        self.received = Vec::with_capacity(dealers.len());
        for k in 0..dealers.len() {
            match self.key_from(dealers[k], body, starts[k]) {
                Some(key) => self.received.push(key),
                None => {
                    self.received.push([0; 32]);
                    if !objected(&self.shape, dealers[k], self.links.me) {
                        self.missing.push(dealers[k]);
                    } else {
                        self.failed = true;
                    }
                }
            }
        }
    }

    /// B.2, step 4. The body holds the dealers, their signed headers, the member's parcels and a request for parts. A
    /// replayed member holds its keys already.
    fn test(&mut self, me: Option<&Identity>, body: &[u8]) -> Result<Vec<u8>, Abort> {
        let (dealers, request) = self.well_formed(body).ok_or(Abort::Malformed)?;
        if self.received.len() == dealers.len() {
            return Ok(self.test_points(&dealers, body, &request));
        }
        let identity = me.ok_or(Abort::OutOfTurn)?;
        self.take_keys(&dealers, body);
        if self.missing.is_empty() {
            return Ok(self.test_points(&dealers, body, &request));
        }
        let mut out = alloc::vec![OBJECT];
        for k in 0..self.missing.len() {
            put_objection(
                &mut out,
                identity,
                &self.task.committee,
                self.links.me,
                self.missing[k],
                &self.hedge,
            );
        }
        self.waiting = body.to_vec();
        self.stage = Stage::Objected;
        Ok(out)
    }

    /// Answers each valid objection against this member by a fresh encapsulation of the same key.
    fn answer(&self, body: &[u8]) -> Result<Vec<u8>, Abort> {
        let codes =
            objections_at(&self.task.committee, &self.shape.listed, body, 0).ok_or(Abort::Malformed)?;
        let mut out = alloc::vec![ANSWER];
        put_answers(&mut out, &self.shape, self.links.me, &self.seed, &codes);
        Ok(out)
    }

    /// The body holds the dealers that answer, their answers and a request. A member with no open objection
    /// sends parts while it multiplies, repeats its echo or complaint, and refuses after it shows its ends.
    fn answered(&mut self, body: &[u8]) -> Result<Vec<u8>, Abort> {
        let from = parties_at(body, 0, &self.shape.listed).ok_or(Abort::Malformed)?;
        let end = 1 + from.len() * (1 + SEAL_BYTES);
        if self.stage == Stage::Complained {
            return Ok(self.complain());
        } else if self.stage == Stage::EchoedView {
            return Ok(self.echo(ON_VIEW));
        } else if self.stage == Stage::ShownEnds {
            return Err(Abort::OutOfTurn);
        } else if self.stage != Stage::Objected {
            let request = self.requested(body, end)?;
            return Ok(self.parts(&request));
        }
        let dealers = parties_at(&self.waiting, 0, &self.shape.listed).ok_or(Abort::Malformed)?;
        let request = Request::read(body, end, &dealers, self.shape.f).ok_or(Abort::Malformed)?;
        if from != self.missing {
            return Err(Abort::Malformed);
        }
        let (waiting, starts) = (core::mem::take(&mut self.waiting), self.parcels(&dealers));
        for j in 0..from.len() {
            let (k, at) = (place(&dealers, from[j]), 1 + from.len() + j * SEAL_BYTES);
            let name = digest_at(&waiting, starts[k] + SEAL_BYTES);
            let seal = &body[at..at + SEAL_BYTES];
            if let Some(key) = unseal(&self.shape, from[j], self.links.me, &self.spare_seed, seal, &name) {
                self.received[k] = key;
            } else {
                self.failed = true;
            }
        }
        Ok(self.test_points(&dealers, &waiting, &request))
    }

    /// The points from dealer k, if its key has the name in the parcel and they give the dealer's sum.
    fn points_from(&self, k: usize, dealer: u32, header: &[u8], parcel: &[u8]) -> Option<Shares> {
        let name = hash::key_name(&self.received[k], &self.shape.session, dealer, self.links.me);
        if !same(&name, &digest_at(parcel, SEAL_BYTES)) {
            return None;
        }
        receive(&self.shape, dealer, self.links.me, header, parcel, &self.received[k])
    }

    /// Tests the points of a well-formed test, fixes the members and the first view, and begins or complains.
    fn test_points(&mut self, dealers: &[u32], body: &[u8], request: &Request) -> Vec<u8> {
        let (party, d, size, starts) =
            (self.links.me, dealers.len(), self.shape.header_len(), self.parcels(dealers));
        let Some(own) = self.dealing.take() else { return self.complain() };
        let (mut points, mut made) = (Vec::new(), Vec::with_capacity(d));
        for k in 0..d {
            let at = 1 + d + k * (size + ID_SIG_BYTES);
            made.push(own.links[place(&self.shape.listed, dealers[k])]);
            if dealers[k] == party {
                points.push(own.own.copy());
            } else if let Some(mine) =
                self.points_from(k, dealers[k], &body[at..at + size], &body[starts[k]..starts[k + 1]])
            {
                points.push(mine);
            }
        }
        self.links = Links::new(&self.shape.session, party, dealers, &made, &self.received);
        made.zeroize();
        self.received.zeroize();
        self.view = self.task.first_view(&self.shape.session, body, size);
        if points.len() < d || self.failed {
            return self.complain();
        }
        let attempts = self.task.attempts_with(self.shape.listed.len(), d);
        self.begin(extract(dealers, &points, self.shape.f, self.shape.len), attempts, request)
    }

    /// Starts the products, or in a resharing goes to the echo.
    fn begin(&mut self, fresh: Shares, attempts: usize, request: &Request) -> Vec<u8> {
        if self.task.kind == Kind::Reshare {
            self.fresh = fresh;
            self.stage = Stage::EchoedView;
            return self.echo(ON_VIEW);
        }
        let at = self.task.check_values();
        let mut work = Work::new(&self.task, attempts, &fresh.0, at);
        self.fresh = Shares(fresh.0[..at].to_vec());
        self.local = work.ask();
        self.work = Some(work);
        self.stage = Stage::Products;
        self.parts(request)
    }

    /// B.3 and B.4. The member takes one vector of sums a round, and answers with the parts of the next.
    fn sums(&mut self, body: &[u8]) -> Result<Vec<u8>, Abort> {
        let n = self.local.0.len();
        let opened = unpack(body, 0, n).ok_or(Abort::Malformed)?;
        let request = self.requested(body, packed_len(n))?;
        self.view = hash::view(&self.view, SUMS, &body[..packed_len(n)]);
        if self.stage == Stage::Products {
            self.products(&opened);
            return Ok(self.parts(&request));
        }
        let r = self.draw();
        let reply = match self.check.take() {
            Some(mut check) => {
                let reply = self.after_sums(&mut check, &opened, &request, &r);
                self.check = Some(check);
                reply
            }
            None => return Err(Abort::OutOfTurn),
        };
        Ok(reply)
    }

    /// B.4, steps 2 and 3: a fold, or at the last the shares of the ends.
    fn after_sums(&mut self, check: &mut Check, opened: &[u32], request: &Request, r: &Ext) -> Vec<u8> {
        if self.stage == Stage::Folding {
            check.fold(opened, &self.fresh.0, self.folds * FOLD_VALUES, r);
            self.folds += 1;
            if check.is_short() {
                self.local = check.ask_last(&self.fresh.0);
                self.stage = Stage::Last;
            } else {
                self.local = check.ask(&self.fresh.0, self.folds * FOLD_VALUES);
            }
            return self.parts(request);
        }
        match check.ends(opened, &self.fresh.0, r) {
            Some(ends) => {
                self.local = ends;
                self.stage = Stage::EchoedView;
                self.echo(ON_VIEW)
            }
            None => self.complain(),
        }
    }

    /// Moves the circuits on, and after their last round joins the claims.
    fn products(&mut self, opened: &[u32]) {
        if let Some(mut work) = self.work.take() {
            work.take(&self.task, opened);
            if work.taken() < rounds(self.task.kind) && work.live() > 0 {
                self.local = work.ask();
                self.work = Some(work);
            } else {
                self.ready = work.ready();
                if let Some(key) = work.fresh_key() {
                    self.key = key;
                }
                let check = Check::new(work.claims, &self.draw());
                self.local = check.ask(&self.fresh.0, 0);
                self.check = Some(check);
                self.stage = Stage::Folding;
            }
        }
    }

    /// B.4, step 4. With T echoes on its view the member shows its shares of the ends, or in a resharing locks.
    fn echoed_view(&mut self, body: &[u8]) -> Result<Vec<u8>, Abort> {
        if !self.links.quorum(&self.task.committee, body, &self.topic(ON_VIEW)) {
            return Err(Abort::TooFew);
        }
        self.view = hash::view(&self.view, ECHOED, &[]);
        if self.task.kind == Kind::Reshare {
            return Ok(self.lock());
        }
        let ends = self.local.copy();
        Ok(self.show(ON_ENDS, ends, Stage::ShownEnds))
    }

    /// B.4, step 5. True ends lock the batch.
    fn opened_ends(&mut self, body: &[u8]) -> Result<Vec<u8>, Abort> {
        let ends = self.opened(ON_ENDS, body)?;
        if ends_meet(&ends) { Ok(self.lock()) } else { Ok(self.complain()) }
    }

    /// A robust opening of the shares shown last. The view takes in the opened values.
    pub(crate) fn opened(&mut self, kind: u8, body: &[u8]) -> Result<Vec<u32>, Abort> {
        let values = self
            .links
            .open(&self.task.committee, body, &self.topic(kind), &self.local.0)
            .ok_or(Abort::TooFew)?;
        self.view = hash::view(&self.view, OPENED, &packed(&values));
        Ok(values)
    }

    /// Erases the seeds and the keys for pads, and keeps the keys for tags and the ready attempts. A task with one use echoes it at once.
    fn lock(&mut self) -> Vec<u8> {
        self.seed.zeroize();
        self.spare_seed.zeroize();
        self.links.forget_pads();
        self.check = None;
        self.local = Shares::zeros(0);
        if self.task.kind == Kind::Sign {
            self.fresh = Shares::zeros(0);
            self.stage = Stage::Locked;
            alloc::vec![DONE]
        } else if self.task.kind == Kind::Keygen && self.key.0.is_empty() {
            self.stage = Stage::Finished;
            alloc::vec![DONE]
        } else {
            self.stage = Stage::EchoedUse;
            self.echo(ON_USE)
        }
    }

    /// B.5. With T votes the batch can never be used, and the member shows its seed.
    fn voted(&mut self, body: &[u8]) -> Result<Vec<u8>, Abort> {
        if !self.links.quorum(&self.task.committee, body, &self.topic(ON_VOTE)) {
            return Err(Abort::TooFew);
        }
        self.stage = Stage::Finished;
        let mut out = alloc::vec![SEED];
        out.extend_from_slice(&self.seed[..]);
        Ok(out)
    }
}

/// Whether the steps before the lock get this kind at this stage. `answered` still refuses at ShownEnds.
fn takes(stage: Stage, kind: u8) -> bool {
    let multiplying = matches!(stage, Stage::Products | Stage::Folding | Stage::Last);
    let undecided = multiplying || matches!(stage, Stage::EchoedView | Stage::ShownEnds);
    match kind {
        START => stage == Stage::Hello,
        TEST => stage == Stage::Dealt,
        OBJECTED | ANSWERED => undecided || matches!(stage, Stage::Objected | Stage::Complained),
        SUMS | AGAIN => multiplying,
        ECHOED => stage == Stage::EchoedView,
        OPENED => stage == Stage::ShownEnds,
        VOTE => undecided || stage == Stage::Complained,
        VOTED => stage == Stage::Voted,
        _ => false,
    }
}

/// The number and the length of the message at place at, with length 0 if the frame is cut short.
fn frame(delivery: &[u8], at: usize) -> (u32, usize) {
    if delivery.len() - at < 9 {
        return (0, 0);
    }
    let number = u32::from_le_bytes([delivery[at], delivery[at + 1], delivery[at + 2], delivery[at + 3]]);
    let len =
        u32::from_le_bytes([delivery[at + 4], delivery[at + 5], delivery[at + 6], delivery[at + 7]]) as usize;
    if len > delivery.len() - at - 8 { (0, 0) } else { (number, len) }
}
