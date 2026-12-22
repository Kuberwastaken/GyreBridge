//! The coordinator after the lock, and its replay of a disclosed batch.
use crate::circuit::{Form, N1, N2};
use crate::coordinator::{Coordinator, Event, Stage};
use crate::deal::{Dealing, deal};
use crate::finish::{self, DIGIT_VALUES, Doubt, Key, MASK_VALUES, RESPONSE_VALUES};
use crate::hash::{self, Digest, Seed, digest};
use crate::member::Member;
use crate::message::*;
use crate::newcomer::parcel_len;
use crate::online::{approved_by, band_values, first_accepted, first_cleared, give_statement, mu_of};
use crate::poly::{combine, weights};
use crate::task::{ID_SIG_BYTES, Kind, Sharing};
use crate::transport::{put_answers, seals_again};
use crate::wire::{digest_at, place, put_parties, seed_at};
use alloc::boxed::Box;
use alloc::vec::Vec;

/// Whether count parcels of size bytes from place from have the digests that follow the first byte.
fn digests_fit(bytes: &[u8], count: usize, from: usize, size: usize) -> bool {
    let mut ok = true;
    for k in 0..count {
        if digest(OF_GIFT, &bytes[from + k * size..from + (k + 1) * size]) != digest_at(bytes, 1 + 64 * k) {
            ok = false;
        }
    }
    ok
}

impl Coordinator {
    /// The attempts that are left.
    pub fn attempts_left(&self) -> usize {
        self.d.len() - self.first
    }

    /// Asks a locked batch to sign a request (see online::request). The approvals are empty, or T parties with their
    /// signatures. False means that the batch is not ready or the approvals fail, and nothing has changed.
    pub fn sign(&mut self, request: &[u8], parties: &[u32], approvals: &[Vec<u8>]) -> bool {
        let Some(sharing) = &self.task.sharing else { return false };
        if self.stage != Stage::Idle || self.attempts_left() == 0 || parties.len() > 128 {
            return false;
        }
        let mut message = Vec::new();
        message.push(if parties.is_empty() { SIGN } else { SIGN_APPROVED });
        if !parties.is_empty() {
            put_parties(&mut message, parties);
            for k in 0..approvals.len() {
                message.extend_from_slice(&approvals[k]);
            }
        }
        let at = message.len() - 1;
        message.extend_from_slice(request);
        if !parties.is_empty() && approved_by(&self.task, &message[1..]) != Some(at) {
            return false;
        }
        self.mu = mu_of(&sharing.key, request);
        self.idle_view = self.view;
        self.view = hash::view(&self.view, SIGN, request);
        self.tried = 0;
        self.send(message, Vec::new(), Stage::EchoUse);
        true
    }

    fn set_size(&self) -> usize {
        if self.attempts_left() < self.task.at_once { self.attempts_left() } else { self.task.at_once }
    }

    pub(crate) fn in_use(&mut self, answers: &[(u32, Vec<u8>)]) -> Event {
        let signing = self.task.kind == Kind::Sign;
        match self.stage {
            Stage::EchoUse if signing && answers.len() < self.task.committee.t => self.strike(),
            Stage::EchoUse => {
                let next = if self.task.kind == Kind::Reshare { Stage::Giving } else { Stage::First };
                self.echoes(answers, next)
            }
            Stage::First => self.first_opening(answers),
            Stage::Second if signing => self.responses(answers),
            Stage::Second => self.public_vector(answers),
            Stage::Third => self.band(answers),
            Stage::Settle => self.signature(answers),
            Stage::Storing => self.stored(answers),
            Stage::Giving => self.given(answers),
            _ => self.fail(),
        }
    }

    /// Digits of a set of attempts, or rho.
    fn first_opening(&mut self, answers: &[(u32, Vec<u8>)]) -> Event {
        let signing = self.task.kind == Kind::Sign;
        let n = if signing { self.set_size() * DIGIT_VALUES } else { 16 };
        match self.open(answers, n) {
            Some((values, own)) => {
                if signing {
                    self.challenges = Vec::new();
                    for k in 0..self.set_size() {
                        let digits = &values[k * DIGIT_VALUES..(k + 1) * DIGIT_VALUES];
                        self.challenges.push(finish::challenge(&self.mu, &self.d[self.first + k], digits));
                    }
                } else {
                    self.rho = finish::seed_of(&values);
                }
                self.send(alloc::vec![OPENED], own, Stage::Second)
            }
            None => self.fail(),
        }
    }

    fn responses(&mut self, answers: &[(u32, Vec<u8>)]) -> Event {
        let size = self.set_size();
        let Some((values, own)) = self.open(answers, size * RESPONSE_VALUES) else { return self.fail() };
        let Some(sharing) = &self.task.sharing else { return self.fail() };
        if self.task.form == Form::Wide {
            self.doubts = Vec::new();
            for k in 0..size {
                let psi = &values[k * RESPONSE_VALUES..(k + 1) * RESPONSE_VALUES];
                self.doubts.push(Doubt::new(&sharing.key, &self.challenges[k], &self.d[self.first + k], psi));
            }
            return self.send(alloc::vec![OPENED], own, Stage::Third);
        }
        let chosen = first_accepted(&sharing.key, &self.challenges, &values);
        if chosen < size {
            self.psi = values[chosen * RESPONSE_VALUES..(chosen + 1) * RESPONSE_VALUES].to_vec();
        }
        self.verdict(chosen, own)
    }

    /// The masks on the bands of a set of wide attempts.
    fn band(&mut self, answers: &[(u32, Vec<u8>)]) -> Event {
        let Some((values, own)) = self.open(answers, band_values(&self.doubts)) else { return self.fail() };
        let chosen = first_cleared(&self.doubts, &values);
        if chosen < self.doubts.len() {
            self.doubts.swap(0, chosen);
        }
        self.verdict(chosen, own)
    }

    /// Sends the last opening of a set, whose first accepted attempt is the chosen one.
    fn verdict(&mut self, chosen: usize, own: Vec<Vec<u8>>) -> Event {
        let size = self.set_size();
        self.first += size;
        self.tried += size;
        let next = if chosen < size {
            self.challenges.swap(0, chosen);
            Stage::Settle
        } else if self.attempts_left() > 0 {
            Stage::First
        } else {
            self.stage = Stage::Over;
            return Event::Exhausted(self.tried);
        };
        self.send(alloc::vec![OPENED], own, next)
    }

    fn signature(&mut self, answers: &[(u32, Vec<u8>)]) -> Event {
        let f = self.shape.f;
        let wide = self.task.form == Form::Wide;
        let n = if wide { N1 } else { MASK_VALUES };
        let Some((good, vectors)) = self.decoded(answers, MASK, n, 0) else { return self.fail() };
        let mask = combine(&weights(&good[..f + 1], 0), &vectors, n);
        let made = match &self.task.sharing {
            Some(sharing) if wide => self.doubts[0].signature(&sharing.key, &self.challenges[0], &mask.0),
            Some(sharing) => finish::signature(&sharing.key, &self.challenges[0], &self.psi, &mask.0),
            None => None,
        };
        self.view = hash::view(&self.view, SIGNED, &[]);
        self.stage = Stage::Idle;
        match made {
            Some(sig) => Event::Signature(sig, self.tried),
            None => self.fail(),
        }
    }

    fn public_vector(&mut self, answers: &[(u32, Vec<u8>)]) -> Event {
        let Some((t, own)) = self.open(answers, N2) else { return self.fail() };
        self.made = Key::new(&self.rho, &t);
        self.send(alloc::vec![OPENED], own, Stage::Storing)
    }

    fn certified(&self, party: u32, what: &Digest, bytes: &[u8]) -> bool {
        bytes[0] == DONE && self.task.committee.signed(party, CERTIFICATE, what, &bytes[1..])
    }

    /// Collects the signatures of the holders of a new key. A bare answer is a refusal to store a second key.
    fn stored(&mut self, answers: &[(u32, Vec<u8>)]) -> Event {
        let Some(key) = self.made.take() else { return self.fail() };
        let sharing = Sharing::made(&self.shape.session, &self.view, key);
        let what = sharing.certificate(&self.task.name());
        let (mut parties, mut receipts) = (Vec::new(), Vec::new());
        for k in 0..answers.len() {
            let (party, bytes) = (answers[k].0, &answers[k].1);
            if self.certified(party, &what, bytes) {
                parties.push(party);
                receipts.push(bytes[1..].to_vec());
            } else if bytes.len() != 1 || bytes[0] != DONE {
                self.name(party);
            }
        }
        self.stage = Stage::Over;
        if parties.len() < self.task.committee.t {
            Event::Failed
        } else {
            Event::Key(Box::new(sharing), parties, receipts)
        }
    }

    fn gift_holds(&self, giver: u32, bytes: &[u8]) -> bool {
        let (count, size) = (self.newcomers, parcel_len());
        let from = 1 + 64 * count + ID_SIG_BYTES;
        if bytes[0] != GIVE || bytes.len() != from + count * size {
            return false;
        }
        let (name, end) = (self.task.name(), 1 + 64 * count);
        let what = give_statement(&name, &self.shape.session, &self.view, &bytes[1..end]);
        self.task.committee.signed(giver, GIVEN, &what, &bytes[end..from])
            && digests_fit(bytes, count, from, size)
    }

    fn given(&mut self, answers: &[(u32, Vec<u8>)]) -> Event {
        for k in 0..answers.len() {
            if self.gift_holds(answers[k].0, &answers[k].1) {
                self.givers.push(answers[k].0);
                self.gifts.push(answers[k].1.clone());
            } else {
                self.name(answers[k].0);
            }
        }
        self.stage = Stage::Over;
        if self.givers.len() <= 2 * self.shape.f { Event::Failed } else { Event::Gifts }
    }

    /// The batch, its view and the first count givers.
    fn gift_head(&self, count: usize) -> Vec<u8> {
        let mut out = self.shape.session.to_vec();
        out.extend_from_slice(&self.view);
        put_parties(&mut out, &self.givers[..count]);
        out
    }

    /// The message for each newcomer, after Event::Gifts. It may be kept for one that is late.
    pub fn gifts(&self) -> Vec<(u32, Vec<u8>)> {
        let (from, size) = (1 + 64 * self.newcomers + ID_SIG_BYTES, parcel_len());
        let mut out = Vec::new();
        for k in 0..self.newcomers {
            let mut message = self.gift_head(self.givers.len());
            for g in 0..self.givers.len() {
                message.extend_from_slice(&self.gifts[g][1..from]);
                message.extend_from_slice(&self.gifts[g][from + k * size..from + (k + 1) * size]);
            }
            out.push((k as u32 + 1, message));
        }
        out
    }

    /// The proof for newcomer::may_erase, from the receipts of all parties of the next committee, or None before
    /// Event::Gifts.
    pub fn erasure_proof(&self, receipts: &[Vec<u8>]) -> Option<Vec<u8>> {
        if self.givers.len() <= 2 * self.shape.f {
            return None;
        }
        let mut out = self.gift_head(self.shape.f + 1);
        for g in 0..self.shape.f + 1 {
            out.extend_from_slice(&self.gifts[g][1..1 + 64 * self.newcomers + ID_SIG_BYTES]);
        }
        for i in 0..receipts.len() {
            out.extend_from_slice(&receipts[i]);
        }
        Some(out)
    }

    /// Whether each recorded answer of a member before the call for votes is the one that its seed gives.
    fn faithful(&self, mut member: Member, party: u32) -> bool {
        let i = place(&self.shape.listed, party);
        let mut ok = true;
        for k in 1..self.log.len() - 2 {
            let mut delivery = Vec::new();
            self.frame(&mut delivery, k, party);
            let answer = member.step(None, &delivery);
            if let Some(recorded) = self.log[k].replies[i] {
                match answer {
                    Ok(bytes) => ok = ok && digest(OF_REPLY, &bytes) == recorded,
                    Err(_) => ok = false,
                }
            }
        }
        ok
    }

    /// Names in stages: first each member whose seed is missing or does not give its dealing, and if there is none,
    /// each member whose later answers differ from a replay.
    pub(crate) fn replay(&mut self, answers: &[(u32, Vec<u8>)]) -> Event {
        let members = self.members.clone();
        let (mut dealings, mut seeds) = (Vec::new(), Vec::new());
        for k in 0..members.len() {
            match self.dealt_again(k, answers) {
                Some((dealing, seed)) => {
                    dealings.push(dealing);
                    seeds.push(seed);
                }
                None => self.missed(members[k], answers),
            }
        }
        if dealings.len() == members.len() {
            let mut links = Vec::new();
            for k in 0..members.len() {
                links.push(dealings[k].links.clone());
            }
            while let Some(dealing) = dealings.pop() {
                let party = members[dealings.len()];
                let mut received = Vec::new();
                for j in 0..members.len() {
                    received.push(links[j][place(&self.shape.listed, party)]);
                }
                let seed = seeds[dealings.len()];
                let member =
                    Member::replay(self.task.clone(), party, self.shape.clone(), seed, dealing, received);
                if !self.faithful(member, party) {
                    self.name(party);
                }
            }
        }
        self.fail()
    }

    /// A false answer is a lie, and a missing one is silence.
    pub(crate) fn missed(&mut self, party: u32, answers: &[(u32, Vec<u8>)]) {
        let mut answered = false;
        for j in 0..answers.len() {
            answered = answered || answers[j].0 == party;
        }
        if answered {
            self.name(party);
        } else if !self.book.gone[party as usize - 1] {
            self.book.silent[party as usize - 1] = true;
        }
    }

    /// The dealing of member k from its disclosed seed, if it gives the header and the answers that were sent.
    fn dealt_again(&self, k: usize, answers: &[(u32, Vec<u8>)]) -> Option<(Dealing, Seed)> {
        let mut found = None;
        for j in 0..answers.len() {
            let bytes = &answers[j].1;
            if answers[j].0 == self.members[k] && bytes[0] == SEED && bytes.len() == 33 {
                found = Some(seed_at(bytes, 1));
            }
        }
        let (seed, party) = (found?, self.members[k]);
        let mut dealing =
            deal(&self.shape, party, &seed, &seals_again(&self.shape, party, &seed, &self.seals[k]));
        dealing.parcels = Vec::new();
        if dealing.header == self.headers[k] && self.answered_truly(party, &seed) {
            Some((dealing, seed))
        } else {
            None
        }
    }

    /// Whether the member's answer to objections, if there was one, is the one that its seed gives.
    fn answered_truly(&self, party: u32, seed: &Seed) -> bool {
        if self.objections.is_empty() {
            return true;
        }
        let mut expected = alloc::vec![ANSWER];
        put_answers(&mut expected, &self.shape, party, seed, &self.objections);
        match self.log[2].replies[place(&self.shape.listed, party)] {
            Some(recorded) => digest(OF_REPLY, &expected) == recorded,
            None => true,
        }
    }
}
