//! A party in one batch, after the lock: signing, opening a fresh key, and giving shares to newcomers.
use crate::band::masked;
use crate::circuit::{Form, N1, N2};
use crate::field::Shares;
use crate::finish::{self, DIGIT_VALUES, Doubt, Key, MASK_VALUES, RESPONSE_VALUES};
use crate::hash::{self, Digest, digest};
use crate::member::{Member, Stage};
use crate::message::*;
use crate::task::{Held, ID_SIG_BYTES, Identity, Kind, STACK, Share, Sharing, Task, key_name};
use crate::transport::link_to;
use crate::wire::{pack, parties_at};
use alloc::boxed::Box;
use alloc::vec::Vec;
use mldsa::Set;
use mldsa::ring::{add, mul};
use zeroize::{Zeroize, Zeroizing};

/// The body of a request to sign, which is the formatted message M' of FIPS 204 (Algorithm 2).
pub fn request(context: &[u8], message: &[u8]) -> Option<Vec<u8>> {
    if context.len() > 255 {
        return None;
    }
    let mut out = alloc::vec![0, context.len() as u8];
    out.extend_from_slice(context);
    out.extend_from_slice(message);
    Some(out)
}

/// mu of a request.
pub fn mu_of(key: &Key, request: &[u8]) -> [u8; 64] {
    mldsa::hash::mu_internal(&key.stock.tr, request)
}

/// Whether the bytes have the form of a request.
fn is_request(bytes: &[u8]) -> bool {
    bytes.len() >= 2 && bytes[0] == 0 && bytes.len() - 2 >= bytes[1] as usize
}

/// The digest that approves a request for all batches of a key under one record. Callers sign it through [approval].
pub fn approval_statement(record: &Digest, key: &Key, request: &[u8]) -> Digest {
    let mut bytes = record.to_vec();
    bytes.extend_from_slice(&key_name(key));
    bytes.extend_from_slice(request);
    digest(OF_APPROVAL, &bytes)
}

/// A party's signed approval of a message under the record with this name (see Committee::name). T of them bind all members, any number of times. The hedge is fresh.
pub fn approval(
    me: &Identity,
    record: &Digest,
    key: &Key,
    context: &[u8],
    message: &[u8],
    hedge: &[u8; 64],
) -> Option<Vec<u8>> {
    ct::wiped!(STACK, {
        let body = request(context, message)?;
        Some(me.sign_under(APPROVAL, &approval_statement(record, key, &body), hedge))
    })
}

/// The place at which the request starts, if T parties have signed their approval of it before that place.
pub(crate) fn approved_by(task: &Task, body: &[u8]) -> Option<usize> {
    let sharing = task.sharing.as_ref()?;
    let parties = parties_at(body, 0, &task.committee.parties())?;
    let end = 1 + parties.len() * (1 + ID_SIG_BYTES);
    if parties.len() != task.committee.t || body.len() <= end || !is_request(&body[end..]) {
        return None;
    }
    let what = approval_statement(&task.committee.name(), &sharing.key, &body[end..]);
    if task.committee.all_signed(&parties, APPROVAL, &what, body, 1 + parties.len()) {
        Some(end)
    } else {
        None
    }
}

/// The digest that an old member signs when it gives shares. The task's name covers the key and both records.
pub fn give_statement(task: &Digest, session: &Digest, view: &Digest, digests: &[u8]) -> Digest {
    let mut bytes = task.to_vec();
    bytes.extend_from_slice(session);
    bytes.extend_from_slice(view);
    bytes.extend_from_slice(digests);
    digest(OF_GIVEN, &bytes)
}

impl Member {
    /// Approves the next message to sign under the record with this name (see Committee::name), for one request. It
    /// gives false for a context above 255 bytes. For another record than the task's it gives false and changes nothing.
    pub fn approve(&mut self, record: &Digest, context: &[u8], message: &[u8]) -> bool {
        if *record != self.task.committee.name() {
            return false;
        }
        self.approved = match request(context, message) {
            Some(body) => Some(digest(OF_REQUEST, &body)),
            None => None,
        };
        self.approved.is_some()
    }

    /// After key generation, once: the share, to be stored, and the certificate, to be sent after that in place of the
    /// answer of step. A share that is held under the link seed, whole or damaged, bars a second one.
    pub fn take_share(&mut self, held: Held<&Share>) -> Option<(Share, Vec<u8>)> {
        let share = self.stored.take()?;
        match held {
            Held::Nothing => Some((share, core::mem::take(&mut self.certificate))),
            _ => None,
        }
    }

    pub(crate) fn handle_use(
        &mut self,
        me: Option<&Identity>,
        kind: u8,
        body: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let me = me.ok_or(Abort::OutOfTurn)?;
        if !takes_use(self.stage, kind) {
            return Err(Abort::OutOfTurn);
        }
        match kind {
            SIGN => self.asked(body),
            SIGN_APPROVED => self.asked_with_approvals(body),
            ECHOED => self.echoed_use(me, body),
            _ => self.opened_use(me, body),
        }
    }

    /// A robust opening after the lock, at the stage that shows the first, second or third vector.
    fn opened_use(&mut self, me: &Identity, body: &[u8]) -> Result<Vec<u8>, Abort> {
        match self.stage {
            Stage::ShownFirst => {
                let opened = self.opened(ON_FIRST, body)?;
                Ok(if self.task.kind == Kind::Sign {
                    self.show_responses(&opened)
                } else {
                    self.show_public(&opened)
                })
            }
            Stage::ShownSecond => {
                let opened = self.opened(ON_SECOND, body)?;
                if self.task.kind != Kind::Sign {
                    Ok(self.store(me, &opened))
                } else if self.task.form == Form::Wide {
                    Ok(self.show_band(&opened))
                } else {
                    Ok(self.settle(&opened))
                }
            }
            _ => {
                let opened = self.opened(ON_THIRD, body)?;
                Ok(self.settle(&opened))
            }
        }
    }

    /// A message that the caller has approved.
    fn asked(&mut self, body: &[u8]) -> Result<Vec<u8>, Abort> {
        if self.first >= self.ready.len() {
            return Err(Abort::OutOfTurn);
        }
        if self.approved != Some(digest(OF_REQUEST, body)) {
            return Err(Abort::NotApproved);
        }
        let out = self.bind(body)?;
        self.approved = None;
        Ok(out)
    }

    /// The signed approvals of T parties stand in for the caller's, so that all honest members judge alike.
    fn asked_with_approvals(&mut self, body: &[u8]) -> Result<Vec<u8>, Abort> {
        if self.first >= self.ready.len() {
            return Err(Abort::OutOfTurn);
        }
        let end = approved_by(&self.task, body).ok_or(Abort::NotApproved)?;
        self.bind(&body[end..])
    }

    /// Echoes a message, and binds the next attempts to it.
    fn bind(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        let sharing = self.task.sharing.as_ref().ok_or(Abort::OutOfTurn)?;
        self.mu = mu_of(&sharing.key, request);
        self.view = hash::view(&self.view, SIGN, request);
        self.stage = Stage::EchoedUse;
        Ok(self.echo(ON_USE))
    }

    /// With T echoes of locked members, the first shares leave.
    fn echoed_use(&mut self, me: &Identity, body: &[u8]) -> Result<Vec<u8>, Abort> {
        if !self.links.quorum(&self.task.committee, body, &self.topic(ON_USE)) {
            return Err(Abort::TooFew);
        }
        self.view = hash::view(&self.view, ECHOED, &[]);
        match self.task.kind {
            Kind::Sign => Ok(self.show_digits()),
            Kind::Keygen => {
                let rho = Shares(self.key.0[..16].to_vec());
                Ok(self.show(ON_FIRST, rho, Stage::ShownFirst))
            }
            Kind::Reshare => Ok(self.give(me)),
        }
    }

    /// One past the last attempt of the current set.
    fn set_end(&self) -> usize {
        let end = self.first + self.task.at_once;
        if end < self.ready.len() { end } else { self.ready.len() }
    }

    fn show_digits(&mut self) -> Vec<u8> {
        let mut shares = Shares::with_room(self.task.at_once * DIGIT_VALUES);
        for a in self.first..self.set_end() {
            shares.0.extend_from_slice(&finish::digits(&self.ready[a]).0);
        }
        self.show(ON_FIRST, shares, Stage::ShownFirst)
    }

    fn show_responses(&mut self, opened: &[u32]) -> Vec<u8> {
        let mut shares = Shares::with_room(self.task.at_once * RESPONSE_VALUES);
        self.challenges = Vec::new();
        for a in self.first..self.set_end() {
            let at = (a - self.first) * DIGIT_VALUES;
            let challenge = finish::challenge(&self.mu, &self.ready[a].d, &opened[at..at + DIGIT_VALUES]);
            let mut own = finish::responses(&self.key_hat.0, &self.ready[a], &challenge);
            if self.task.form == Form::Wide {
                masked(&mut own.0, &self.ready[a].m.0, &self.ready[a].m2.0);
            }
            shares.0.extend_from_slice(&own.0);
            self.challenges.push(challenge);
        }
        self.show(ON_SECOND, shares, Stage::ShownSecond)
    }

    /// The wide form: the masks on the bands of the set open. The list is empty if every attempt of the set stops.
    fn show_band(&mut self, opened: &[u32]) -> Vec<u8> {
        self.doubts = Vec::new();
        if let Some(sharing) = &self.task.sharing {
            for k in 0..self.challenges.len() {
                let psi = &opened[k * RESPONSE_VALUES..(k + 1) * RESPONSE_VALUES];
                let d = &self.ready[self.first + k].d;
                self.doubts.push(Doubt::new(&sharing.key, &self.challenges[k], d, psi));
            }
        }
        let mut shares = Shares::with_room(band_values(&self.doubts));
        for k in 0..self.doubts.len() {
            shares.0.extend_from_slice(&self.doubts[k].masks(&self.ready[self.first + k]).0);
        }
        self.show(ON_THIRD, shares, Stage::ShownThird)
    }

    /// Runs the public test. The mask of the first accepted attempt opens; a rejected set gives way to the next.
    fn settle(&mut self, opened: &[u32]) -> Vec<u8> {
        let end = self.set_end();
        let wide = self.task.form == Form::Wide;
        let chosen = match &self.task.sharing {
            Some(_) if wide => self.first + first_cleared(&self.doubts, opened),
            Some(sharing) => self.first + first_accepted(&sharing.key, &self.challenges, opened),
            None => end,
        };
        let mut out = Vec::new();
        if chosen < end {
            out.push(MASK);
            if wide {
                pack(&mut out, &self.ready[chosen].m.0, 0, N1);
            } else {
                pack(&mut out, &finish::mask(&self.ready[chosen]).0, 0, MASK_VALUES);
            }
            self.view = hash::view(&self.view, SIGNED, &[]);
            self.stage = Stage::Locked;
        }
        for a in self.first..end {
            self.ready[a].spend();
        }
        self.first = end;
        if chosen < end {
            out
        } else if end < self.ready.len() {
            self.show_digits()
        } else {
            self.stage = Stage::Finished;
            alloc::vec![DONE]
        }
    }

    /// Key generation: rho is open, so t = A s1 + s2 follows.
    fn show_public(&mut self, opened: &[u32]) -> Vec<u8> {
        self.rho = finish::seed_of(opened);
        let a = mldsa::sample::expand_a(Set::MlDsa65, &self.rho);
        let t = finish::public_vector(&a, &self.key.0[16..16 + N1], &self.key.0[16 + N1..16 + N1 + N2]);
        self.show(ON_SECOND, t, Stage::ShownSecond)
    }

    /// Key generation ends: the member keeps its share and signs for it.
    fn store(&mut self, me: &Identity, t: &[u32]) -> Vec<u8> {
        if let Some(key) = Key::new(&self.rho, t) {
            self.keep(me, key);
        }
        self.key = Shares::zeros(0);
        self.stage = Stage::Finished;
        alloc::vec![DONE]
    }

    /// Keeps the share of a fresh key and its certificate for take_share.
    fn keep(&mut self, me: &Identity, key: Key) {
        let sharing = Sharing::made(&self.shape.session, &self.view, key);
        let what = sharing.certificate(&self.task_name);
        let mut out = alloc::vec![DONE];
        out.extend_from_slice(&me.sign_under(CERTIFICATE, &what, &self.hedge));
        self.certificate = out;
        self.stored = Some(self.share_of(sharing));
    }

    /// What the member stores for a fresh key.
    fn share_of(&self, sharing: Sharing) -> Share {
        let s1 = Shares(self.key.0[16..16 + N1].to_vec());
        let link = Box::new(Zeroizing::new(*self.link));
        Share {
            sharing,
            committee: self.task.committee.name(),
            party: self.links.me,
            form: self.task.form,
            s1,
            link,
        }
    }

    /// This member's share of s1 + the sum of party^j v_j, added to a pad.
    fn padded(&self, party: u32, mut share: Shares) -> Shares {
        let mut power = 1;
        for c in 0..N1 {
            share.0[c] = add(share.0[c], self.key.0[c]);
        }
        for j in 0..self.task.work_values() / N1 {
            power = mul(power, party);
            for c in 0..N1 {
                share.0[c] = add(share.0[c], mul(power, self.fresh.0[j * N1 + c]));
            }
        }
        share
    }

    /// The ciphertext of the link to a newcomer, and the share for it under a stream of that link.
    fn parcel(&self, party: u32, key: &[u8]) -> Vec<u8> {
        match link_to(&self.link, key) {
            Some((mut out, secret)) => {
                let pad =
                    hash::give_pad(&secret, &out, &self.shape.session, &self.view, self.links.me, party);
                pack(&mut out, &self.padded(party, pad).0, 0, N1);
                out
            }
            None => Vec::new(),
        }
    }

    /// Resharing: the digests of all parcels under one signature, then the parcels.
    fn give(&mut self, me: &Identity) -> Vec<u8> {
        let (mut digests, mut parcels) = (Vec::new(), Vec::new());
        if let Some(next) = &self.task.target {
            for k in 0..next.keys.len() {
                let parcel = self.parcel(k as u32 + 1, next.link_key(k as u32 + 1));
                digests.extend_from_slice(&digest(OF_GIFT, &parcel));
                parcels.extend_from_slice(&parcel);
            }
        }
        let what = give_statement(&self.task_name, &self.shape.session, &self.view, &digests);
        let mut out = alloc::vec![GIVE];
        out.extend_from_slice(&digests);
        out.extend_from_slice(&me.sign_under(GIVEN, &what, &self.hedge));
        out.extend_from_slice(&parcels);
        self.fresh = Shares::zeros(0);
        self.key = Shares::zeros(0);
        self.key_hat = Shares::zeros(0);
        self.link.zeroize();
        self.stage = Stage::Finished;
        out
    }
}

/// Whether a member at this stage takes a message of this kind after its lock.
fn takes_use(stage: Stage, kind: u8) -> bool {
    match kind {
        SIGN | SIGN_APPROVED => stage == Stage::Locked,
        ECHOED => stage == Stage::EchoedUse,
        OPENED => matches!(stage, Stage::ShownFirst | Stage::ShownSecond | Stage::ShownThird),
        _ => false,
    }
}

/// The place of the first attempt of a set that passes the public test, or the size of the set.
pub fn first_accepted(key: &Key, challenges: &[finish::Challenge], opened: &[u32]) -> usize {
    let mut chosen = challenges.len();
    for k in 0..challenges.len() {
        let at = k * RESPONSE_VALUES;
        if chosen == challenges.len()
            && finish::accepts(key, &challenges[k], &opened[at..at + RESPONSE_VALUES])
        {
            chosen = k;
        }
    }
    chosen
}

/// The values of the third opening of a set of wide attempts.
pub fn band_values(doubts: &[Doubt]) -> usize {
    let mut count = 0;
    for k in 0..doubts.len() {
        count += doubts[k].opens();
    }
    count
}

/// The place of the first wide attempt of a set that passes once its band is open, or the size of the set.
pub fn first_cleared(doubts: &[Doubt], opened: &[u32]) -> usize {
    let mut chosen = doubts.len();
    let mut at = 0;
    for k in 0..doubts.len() {
        let end = at + doubts[k].opens();
        if chosen == doubts.len() && doubts[k].accepts(&opened[at..end]) {
            chosen = k;
        }
        at = end;
    }
    chosen
}
