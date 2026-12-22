//! Runs batches over the simulated network. The demo, the tests and the benchmark share this file.
#![allow(dead_code)]
use gyre::circuit::{Form, N1, N2};
use gyre::coordinator::{Book, Coordinator, Event};
use gyre::ext::kem_key;
use gyre::hash::link_kem_seed;
use gyre::member::Member;
use gyre::message::{Abort, DONE};
use gyre::newcomer::{may_erase, moved, receive};
use gyre::online::request;
use gyre::task::{Committee, Held, ID_BYTES, ID_SIG_BYTES, Identity, Kind, Share, Sharing, Task};
use gyre::transport::{LINK_BYTES, link_record};
use gyre::wire::{packed_len, same};
use harness::meter::{Replies, Tally, present};
use harness::seed::Seeds;
use harness::{Meter, Phase, To};
use std::collections::HashMap;

/// A cheater's change to its own answer. It sees the party, the delivery and the honest answer.
pub type Cheat = fn(&mut Party, &[u8], Vec<u8>) -> Option<Vec<u8>>;
/// A cheater's step ahead of its honest code. It may give the answer outright.
pub type Plot = fn(&mut Party, &[u8]) -> Option<Vec<u8>>;

pub struct Party {
    /// The identity in use, and those under other records. Key generation and resharing give each record its own.
    pub identity: Identity,
    pub others: Vec<Identity>,
    /// The share that was stored last, and earlier ones that may not be erased yet.
    pub share: Option<Share>,
    pub older: Vec<Share>,
    /// The link seeds under which the stored bytes are damaged.
    pub damaged: Vec<[u8; 64]>,
    /// Each link key that the party has drawn, with the identity key under which it was drawn.
    pub drawn: Vec<(Vec<u8>, Vec<u8>)>,
    pub member: Option<Member>,
    pub link: [u8; 64],
    /// The host has sent a notice of erasure on the link of the last batch.
    erased: bool,
    pub cheat: Option<Cheat>,
    pub plot: Option<Plot>,
    /// The task, the number and the link seed of the batch that the party joined last, and room for a cheater's notes.
    pub joined: Option<(Task, u32, [u8; 64])>,
    pub notes: Vec<Vec<u8>>,
}

/// What lies under a link seed, among these shares and the seeds of damaged ones.
fn held<'a>(
    last: &'a Option<Share>,
    older: &'a [Share],
    damaged: &[[u8; 64]],
    link: &[u8; 64],
) -> Held<&'a Share> {
    match last.iter().chain(older).find(|share| same(&share.link, link)) {
        Some(share) => Held::Whole(share),
        None if damaged.iter().any(|seed| same(seed, link)) => Held::Damaged,
        None => Held::Nothing,
    }
}

impl Party {
    /// What is stored under a link seed.
    pub fn under(&self, link: &[u8; 64]) -> Held<&Share> {
        held(&self.share, &self.older, &self.damaged, link)
    }

    /// A new start, at which the store gives these bytes for the last share, under its link seed.
    pub fn restart(&mut self, link: &[u8; 64], stored: &[u8]) {
        (self.member, self.share) = (None, None);
        match Held::read(Some(stored)) {
            Held::Whole(share) => self.share = Some(share),
            _ => self.damaged.push(*link),
        }
    }

    /// Takes up the identity with this key, if the party has it.
    pub fn act_as(&mut self, key: &[u8]) {
        if let Some(other) = self.others.iter_mut().find(|other| other.public == key) {
            std::mem::swap(&mut self.identity, other);
        }
    }

    fn holds(&self) -> bool {
        self.share.is_some() || !self.older.is_empty() || !self.damaged.is_empty()
    }

    /// Ends the batch that reads this link seed, and zeroes the party's two copies of the seed (Group::links keeps
    /// another). A key generation ends in silence, since a bare end counts there as a lie.
    fn leave(&mut self, link: &[u8; 64]) {
        if same(&self.link, link) {
            if let Some(joined) = &mut self.joined {
                self.erased = joined.0.kind != Kind::Keygen;
                joined.2.fill(0);
            }
            (self.member, self.joined, self.link) = (None, None, [0; 64]);
        }
    }

    /// One step on the proof of a move from place k of the task's record. The share, or a link seed with nothing under
    /// it that the record lists beside the identity of its draw, goes with its master seed and its batch. Damaged bytes can hold another name, so they and their seeds stay.
    /// A party that has no other identity takes one that no record lists.
    pub fn erase(&mut self, task: &Task, k: usize, link: &[u8; 64], proof: &[u8], spare: &[u8; 64]) -> bool {
        let nameless = matches!(self.under(link), Held::Nothing);
        let before = self.older.len() + self.share.iter().len();
        self.older.retain(|share| !may_erase(share, task, proof));
        self.share.take_if(|share| may_erase(share, task, proof));
        let done = self.older.len() + self.share.iter().len() < before;
        let key = task.committee.link_key(k as u32 + 1);
        let own = self.drawn.iter().any(|x| x.0 == key && x.1 == task.committee.keys[k]);
        let listed = || own && kem_key(&link_kem_seed(link))[..] == *key;
        if done || nameless && listed() && moved(task, proof) {
            self.leave(link);
            self.damaged.iter_mut().filter(|seed| same(seed, link)).for_each(|seed| seed.fill(0));
            self.damaged.retain(|seed| *seed != [0; 64]);
            self.act_as(&task.committee.keys[k]);
            if self.identity.public == task.committee.keys[k] {
                self.identity = self.others.pop().unwrap_or_else(|| Identity::new(spare).unwrap());
            }
        }
        done
    }

    fn store(&mut self, share: Share) {
        self.older.extend(self.share.replace(share));
    }

    /// The share of a fresh key is stored before its certificate leaves.
    fn certify(&mut self, answer: Vec<u8>) -> Vec<u8> {
        let held = held(&self.share, &self.older, &self.damaged, &self.link);
        match self.member.as_mut().filter(|_| answer == [DONE]).and_then(|member| member.take_share(held)) {
            Some((share, certificate)) => {
                self.store(share);
                certificate
            }
            None => answer,
        }
    }

    pub fn step(&mut self, delivery: &[u8]) -> Result<Vec<u8>, Abort> {
        if let Some(answer) = self.plot.and_then(|plot| plot(self, delivery)) {
            return Ok(self.certify(answer));
        }
        // A host sends a notice before it erases its keys, and the coordinator's host then passes this end as each reply.
        if self.erased {
            return Ok(vec![DONE]);
        }
        if let Some((task, party, _)) = &self.joined {
            self.act_as(&task.committee.keys[*party as usize - 1].clone());
        }
        let answer = self.member.as_mut().ok_or(Abort::OutOfTurn)?.step(Some(&self.identity), delivery)?;
        let answer = self.certify(answer);
        match self.cheat {
            Some(cheat) => cheat(self, delivery, answer).ok_or(Abort::OutOfTurn),
            None => Ok(answer),
        }
    }
}

/// The callers that choose the label of a record: those of its places, and then the others of the old committee.
fn callers(new: &[usize], old: &[usize]) -> Vec<usize> {
    new.iter().chain(old.iter().filter(|i| !new.contains(i))).copied().collect()
}

/// The last 24 bytes of a label, from the fresh bytes of its callers in a row.
fn label_end(drawn: &[u8]) -> [u8; 24] {
    mldsa::Xof::labelled(b"host/label").with(drawn).digest32()[..24].try_into().unwrap()
}

/// A committee as a list of places among all parties, in the order of their numbers.
#[derive(Clone)]
pub struct Group {
    pub places: Vec<usize>,
    pub committee: Committee,
    pub book: Book,
    /// The form of masks of the group's key.
    pub form: Form,
    /// The link seeds behind the record. Each party knows its own alone.
    pub links: Vec<[u8; 64]>,
    /// The bytes that each caller drew for the label.
    pub drawn: Vec<[u8; 32]>,
}

/// The bytes of a record: label, source, three counts, and the identity keys with their signed link keys.
fn record_bytes(record: &Committee) -> usize {
    32 + 128 + 3 + record.keys.len() * (ID_BYTES + LINK_BYTES)
}

/// The bytes that a party stores: its master seed, its share, the signature that came with it and the record.
fn stored(share: &Share, group: &Group) -> usize {
    64 + share.to_bytes().len() + ID_SIG_BYTES + record_bytes(&group.committee)
}

/// The bytes of ready attempts, which a member keeps in memory, at 4 bytes a value.
pub fn pool(form: Form, attempts: usize) -> usize {
    attempts * 4 * (2 * N1 + if form == Form::Wide { 4 } else { 3 } * N2)
}

/// Work that each of these parties, among n, does alone. A meter times it.
fn alone<T: Send>(
    meter: Option<&mut Meter>,
    places: &[usize],
    n: usize,
    work: impl Fn(usize) -> T + Sync,
) -> Vec<T> {
    match meter {
        Some(meter) => meter.local(places, &mut vec![(); n], |i, _| work(i)),
        None => places.iter().map(|&i| work(i)).collect(),
    }
}

pub struct Net {
    pub parties: Vec<Party>,
    pub seeds: Seeds,
    pub batches: u64,
    pub records: u64,
    pub failed: u64,
    /// Attempts in locked batches.
    pub prepared: u64,
    /// Deliveries that got no answer.
    pub unanswered: u64,
    /// Parties that start to cheat one at a time, one more at each batch.
    pub staged: Vec<(usize, Cheat)>,
    /// Each key generation makes its record anew, so that the meter times this work.
    pub renews: bool,
    /// The offline costs of the batches that failed or listed a cheater, and the attempts that they locked. The field
    /// begun counts those that locked.
    pub fault: (Tally, u64),
    /// The offline costs ahead of the last batch, if it lists a cheater.
    beside: Option<Tally>,
    /// The parties that some step of signing did not serve.
    missed: Vec<bool>,
    /// The bytes of the last proof of a move with its task, which parties store.
    pub proof: usize,
    /// The record that each identity key serves.
    serves: HashMap<Vec<u8>, [u8; 64]>,
}

impl Net {
    pub fn new(n: usize, seeds: Seeds) -> Net {
        let party = |i| {
            let identity = Identity::new(&seeds.get("identity", i, 0)).unwrap();
            let (share, member, joined) = (None, None, None);
            Party {
                identity,
                others: Vec::new(),
                share,
                older: Vec::new(),
                damaged: Vec::new(),
                drawn: Vec::new(),
                member,
                link: [0; 64],
                erased: false,
                cheat: None,
                plot: None,
                joined,
                notes: Vec::new(),
            }
        };
        Net {
            parties: (0..n).map(party).collect(),
            seeds,
            batches: 0,
            records: 0,
            failed: 0,
            prepared: 0,
            unanswered: 0,
            staged: Vec::new(),
            renews: false,
            fault: (Tally { sent: vec![0; n], cpu: vec![0.0; n], ..Tally::default() }, 0),
            beside: None,
            missed: vec![false; n],
            proof: 0,
            serves: HashMap::new(),
        }
    }

    /// A new record for key generation.
    pub fn group(&mut self, places: &[usize], t: usize, f: usize) -> Group {
        let keys = places.iter().map(|&i| self.parties[i].identity.public.clone()).collect();
        let committee =
            Committee { f, t, label: [0; 32], origin: [0; 64], parent: [0; 64], keys, links: Vec::new() };
        let mut group = Group {
            places: places.to_vec(),
            committee,
            book: Book::new(&[0; 64], places.len(), f),
            form: Form::Short,
            links: Vec::new(),
            drawn: Vec::new(),
        };
        self.link(&mut group, [0; 64], [0; 64]);
        group
    }

    /// Each party draws a master seed for the next record. It gives up the group's last label if nothing is stored
    /// under it, and keeps a master seed that serves another record.
    pub fn renew(&mut self, group: &mut Group) {
        self.renew_on(None, group);
    }

    fn renew_on(&mut self, meter: Option<&mut Meter>, group: &mut Group) {
        let draw = |i| Identity::new(&self.seeds.get("identity", i, self.records + 1)).unwrap();
        let made = alone(meter, &group.places, self.parties.len(), draw);
        for ((k, &i), new) in group.places.iter().enumerate().zip(made) {
            let (p, link) = (&mut self.parties[i], &group.links[k]);
            p.act_as(&std::mem::replace(&mut group.committee.keys[k], new.public.clone()));
            let last = std::mem::replace(&mut p.identity, new);
            let other = self.serves.get(&last.public).is_some_and(|record| *record != group.book.record);
            if other || !matches!(p.under(link), Held::Nothing) {
                p.others.push(last);
            } else {
                p.leave(link);
            }
        }
    }

    /// Each party draws a link seed, and signs its link key for a committee that takes this sharing from this record.
    /// The new record gets a book of its own, which takes over the names of those that lied or were silent. Its own
    /// callers alone choose the label here.
    pub fn link(&mut self, group: &mut Group, origin: [u8; 64], parent: [u8; 64]) {
        self.link_on(None, group, (origin, parent), &[]);
    }

    /// The label takes the number of the record and fresh bytes of each caller, those at the old places among them.
    fn link_on(
        &mut self,
        meter: Option<&mut Meter>,
        group: &mut Group,
        source: ([u8; 64], [u8; 64]),
        old: &[usize],
    ) {
        self.records += 1;
        (group.committee.origin, group.committee.parent) = source;
        let draw = |&i| ct::open(self.seeds.get("label", i, self.records));
        group.drawn = callers(&group.places, old).iter().map(draw).collect();
        group.committee.label[..8].copy_from_slice(&self.records.to_be_bytes());
        group.committee.label[8..].copy_from_slice(&label_end(group.drawn.as_flattened()));
        let made = alone(meter, &group.places, self.parties.len(), |i| {
            let (me, purpose) = (&self.parties[i].identity, group.committee.purpose()?);
            let seed = me.link_seed(&purpose, &self.seeds.get("link", i, self.records));
            let record = link_record(me, &seed, &purpose, &self.seeds.get("record", i, self.records));
            Some((seed, record))
        });
        let Some(made) = made.into_iter().collect::<Option<Vec<_>>>() else {
            return group.committee.links.clear();
        };
        group.links = made.iter().map(|made| **made.0).collect();
        group.committee.links = made.into_iter().map(|made| made.1).collect();
        for (k, &i) in group.places.iter().enumerate() {
            let p = &mut self.parties[i];
            p.drawn.push((group.committee.link_key(k as u32 + 1).to_vec(), p.identity.public.clone()));
        }
        let clean = Book::new(&group.committee.name(), group.places.len(), group.committee.f);
        let last = std::mem::replace(&mut group.book, clean);
        (group.book.lied, group.book.silent) = (last.lied, last.silent);
        for key in &group.committee.keys {
            let record = self.serves.entry(key.clone()).or_insert(last.record);
            *record = if *record == last.record { group.book.record } else { *record };
        }
    }

    /// Counts the three rounds that make a record: the callers' bytes for the label, the identity keys with label and
    /// point, and the signed link keys. All of it reaches all concerned, the label first. One caller acts for all
    /// parties here and has made the record, so no party reads these messages.
    fn publish(&mut self, meter: &mut Meter, group: &Group, others: &[usize]) {
        let (new, who, all) = (&group.places, &group.committee, callers(&group.places, others));
        let drawn = |i| group.drawn[all.iter().position(|&j| j == i).unwrap()].to_vec();
        let place = |i| new.iter().position(|&j| j == i).unwrap();
        let join =
            |sent: Replies<Abort>| -> Vec<u8> { present(sent).into_iter().flatten().flatten().collect() };
        let label = join(meter.round(&all, &mut self.parties, To::All(&[]), |i, _, _| Ok(drawn(i))));
        let key = |i| [&who.keys[place(i)][..], &who.label, &[place(i) as u8 + 1]].concat();
        let keys = join(meter.round(&all, &mut self.parties, To::All(&label), |i, _, _| {
            Ok(if new.contains(&i) { key(i) } else { vec![] })
        }));
        let links = join(
            meter.round(new, &mut self.parties, To::All(&keys), |i, _, _| Ok(who.links[place(i)].clone())),
        );
        let whole = [&keys[..], &links].concat();
        let each: Vec<_> =
            all.iter().map(|i| if new.contains(i) { &links } else { &whole }.clone()).collect();
        meter.deliver(&all, &mut self.parties, To::Each(&each), |_, _, _| Ok::<_, Abort>(()));
    }

    fn cheats(&self, i: usize) -> bool {
        let p = &self.parties[i];
        p.cheat.is_some() || p.plot.is_some() || self.staged.iter().any(|staged| staged.0 == i)
    }

    /// The parties that the batch serves next. The others and the cheaters do not count in the mean time of the phase,
    /// unless they worked since an earlier begin of it. A party that missed a step of signing stays out in later signing.
    fn served(&mut self, meter: &mut Meter, group: &Group, batch: &Coordinator, kind: Kind) -> Vec<usize> {
        let ids: Vec<_> = batch.outgoing().iter().map(|to| group.places[to.0 as usize - 1]).collect();
        for &i in &group.places {
            let idle = !ids.contains(&i) || self.cheats(i);
            self.missed[i] |= idle && kind == Kind::Sign;
            if idle || self.missed[i] && kind == Kind::Sign {
                meter.idle(i);
            }
        }
        ids
    }

    /// Adds the offline costs since an earlier count to those of faults.
    fn charge(&mut self, meter: &Meter, before: &Tally, attempts: u64) {
        let (now, fault) = (meter.of(Phase::Offline), &mut self.fault.0);
        for i in 0..fault.sent.len() {
            fault.sent[i] += now.sent[i] - before.sent[i];
            fault.cpu[i] += now.cpu[i] - before.cpu[i];
        }
        fault.coordinator_cpu += now.coordinator_cpu - before.coordinator_cpu;
        fault.rounds += now.rounds - before.rounds;
        self.fault.1 += attempts;
    }

    /// The round of hellos.
    pub fn open(&mut self, meter: &mut Meter, group: &Group, task: &Task) -> Option<Coordinator> {
        self.batches += 1;
        let before = meter.of(Phase::Offline).clone();
        if let Some((i, cheat)) = self.staged.pop() {
            self.parties[i].cheat = Some(cheat);
        }
        let (seeds, batch) = (self.seeds, self.batches);
        let hellos = meter.round(&group.places, &mut self.parties, To::All(&[]), |i, p, _| {
            let k = group.places.iter().position(|&j| j == i).unwrap();
            let (party, fresh) = (k as u32 + 1, seeds.get("join", i, batch));
            p.joined.iter_mut().for_each(|joined| joined.2.fill(0));
            (p.member, p.joined, p.link, p.erased) = (None, None, group.links[k], false);
            p.act_as(&group.committee.keys[k]);
            let joined = Member::join(
                &p.identity,
                task.clone(),
                party,
                &group.links[k],
                p.under(&group.links[k]),
                &fresh,
            );
            let (member, hello) = joined.ok_or(Abort::NotApproved)?;
            (p.member, p.joined) = (Some(member), Some((task.clone(), party, group.links[k])));
            p.notes.clear();
            Ok::<_, Abort>(hello)
        });
        let hellos = present(hellos);
        let batch = meter.coordinator(|| Coordinator::new(task.clone(), group.book.clone(), &hellos))?;
        let listed = self.served(meter, group, &batch, task.kind);
        self.beside = listed.iter().any(|&i| self.cheats(i)).then_some(before);
        Some(batch)
    }

    /// One round.
    pub fn round(&mut self, meter: &mut Meter, group: &Group, coordinator: &mut Coordinator) -> Event {
        let (parties, messages): (Vec<_>, Vec<_>) =
            meter.coordinator(|| coordinator.outgoing()).into_iter().unzip();
        let ids: Vec<_> = parties.iter().map(|&s| group.places[s as usize - 1]).collect();
        let replies = present(meter.round(&ids, &mut self.parties, To::Each(&messages), |_, p, m| p.step(m)));
        drop(messages);
        self.unanswered += replies.iter().filter(|reply| reply.is_none()).count() as u64;
        meter.coordinator(|| coordinator.incoming(parties.into_iter().zip(replies).collect()))
    }

    /// Rounds until something other than Continue happens. The group's book follows the coordinator's. A failure that
    /// marks nobody gives the silent another chance, since a liar among 2f + 1 members can stay hidden. The test
    /// counts from this call on, so it does not serve a batch that took a merge.
    pub fn drive(&mut self, meter: &mut Meter, group: &mut Group, coordinator: &mut Coordinator) -> Event {
        let marks = |book: &Book| [book.lied.clone(), book.silent.clone(), book.gone.clone()];
        let before = marks(coordinator.book());
        loop {
            let event = self.round(meter, group, coordinator);
            group.book = coordinator.book().clone();
            if !matches!(event, Event::Continue) {
                let failed = matches!(event, Event::Failed);
                self.failed += failed as u64;
                if failed && marks(&group.book) == before {
                    group.book.silent.fill(false);
                }
                return event;
            }
        }
    }

    /// Runs batches until one passes its first event. While T honest members answer, at most f fail by lies.
    pub fn until(
        &mut self,
        meter: &mut Meter,
        group: &mut Group,
        task: &Task,
    ) -> Option<(Coordinator, Event)> {
        for _ in 0..2 * group.committee.f + 2 {
            let before = meter.of(Phase::Offline).clone();
            let Some(mut coordinator) = self.open(meter, group, task) else {
                self.charge(meter, &before, 0);
                // Too few are left. A host gives the silent another chance, and would wait longer for them.
                group.book.silent.contains(&true).then_some(())?;
                group.book.silent.fill(false);
                continue;
            };
            let event = self.drive(meter, group, &mut coordinator);
            if !matches!(event, Event::Failed) {
                return Some((coordinator, event));
            }
            self.charge(meter, &before, 0);
        }
        None
    }

    pub fn task(
        group: &Group,
        kind: Kind,
        sharing: Option<&Sharing>,
        attempts: usize,
        at_once: usize,
    ) -> Task {
        Task {
            kind,
            committee: group.committee.clone(),
            sharing: sharing.cloned(),
            attempts,
            at_once,
            form: group.form,
            target: None,
        }
    }

    /// Key generation. If some party is left without a share, a resharing to the same parties follows, under a new record.
    pub fn keygen(&mut self, meter: &mut Meter, group: &mut Group) -> Option<Sharing> {
        meter.begin(Phase::Keygen);
        let lent = group.committee.keys.iter().any(|key| self.serves[key] != group.book.record);
        if self.renews || lent || group.places.iter().any(|&i| self.parties[i].holds()) {
            self.renew_on(Some(meter), group);
            self.link_on(Some(meter), group, ([0; 64], [0; 64]), &[]);
        }
        self.publish(meter, group, &[]);
        let task = Net::task(group, Kind::Keygen, None, 0, 0);
        let (_, Event::Key(sharing, holders, _)) = self.until(meter, group, &task)? else { return None };
        let sharing = *sharing;
        if holders.len() < group.places.len() {
            let mut same = self.group(&group.places, group.committee.t, group.committee.f);
            let sharing = self.hand_over(meter, group, &mut same, &sharing).map(|done| done.0);
            *group = same;
            return sharing;
        }
        meter.store(stored(self.parties[group.places[holders[0] as usize - 1]].share.as_ref()?, group));
        Some(sharing)
    }

    /// Resharing. It gives the new sharing, and whether old shares were erased.
    pub fn reshare(
        &mut self,
        meter: &mut Meter,
        old: &mut Group,
        new: &mut Group,
        sharing: &Sharing,
    ) -> Option<(Sharing, bool)> {
        meter.begin(Phase::Reshare);
        self.hand_over(meter, old, new, sharing)
    }

    fn hand_over(
        &mut self,
        meter: &mut Meter,
        old: &mut Group,
        new: &mut Group,
        sharing: &Sharing,
    ) -> Option<(Sharing, bool)> {
        self.renew_on(Some(meter), new);
        self.link_on(Some(meter), new, (sharing.name, old.committee.name()), &old.places);
        new.form = old.form;
        self.publish(meter, new, &old.places);
        let mut task = Net::task(old, Kind::Reshare, Some(sharing), 0, 0);
        task.target = Some(new.committee.clone());
        let (coordinator, Event::Gifts) = self.until(meter, old, &task)? else { return None };
        let (parties, gifts): (Vec<_>, Vec<_>) =
            meter.coordinator(|| coordinator.gifts()).into_iter().unzip();
        let ids: Vec<_> = parties.iter().map(|&s| new.places[s as usize - 1]).collect();
        let (seeds, batch) = (self.seeds, self.batches);
        let receipts = meter.round(&ids, &mut self.parties, To::Each(&gifts), |i, p, m| {
            let (k, hedge) =
                (new.places.iter().position(|&j| j == i).unwrap(), seeds.get("receipt", i, batch));
            p.act_as(&new.committee.keys[k]);
            let (share, receipt) =
                receive(&p.identity, &task, k as u32 + 1, &new.links[k], p.under(&new.links[k]), m, &hedge)?;
            p.store(share);
            Ok::<_, Abort>(receipt)
        });
        let receipts: Vec<_> = present(receipts).into_iter().flatten().collect();
        let proof = meter.coordinator(|| coordinator.erasure_proof(&receipts))?;
        // The task holds four small fields, the name, rho, t and both records.
        let records = record_bytes(&old.committee) + record_bytes(&new.committee);
        self.proof = proof.len() + 4 + 64 + 32 + packed_len(N2) + records;
        let erased = meter.deliver(&old.places, &mut self.parties, To::All(&proof), |i, p, m| {
            let k = old.places.iter().position(|&j| j == i).unwrap();
            Ok::<_, Abort>(p.erase(&task, k, &old.links[k], m, &seeds.get("unlisted", i, batch)))
        });
        for (&i, key) in new.places.iter().zip(&new.committee.keys) {
            self.parties[i].act_as(key);
        }
        let erase = erased.iter().any(|done| matches!(done, Ok(true)));
        if new.places == old.places {
            (new.book.lied, new.book.silent) = (old.book.lied.clone(), old.book.silent.clone());
        }
        let holder =
            new.places.iter().zip(&new.links).find_map(|(&i, link)| match self.parties[i].under(link) {
                Held::Whole(share) => Some(share),
                _ => None,
            })?;
        meter.store(stored(holder, new));
        Some((holder.sharing.clone(), erase))
    }

    /// A locked batch of attempts.
    pub fn prepare(&mut self, meter: &mut Meter, group: &mut Group, task: &Task) -> Option<Coordinator> {
        meter.begin(Phase::Offline);
        let batch = self.until(meter, group, task)?.0;
        self.prepared += batch.attempts_left() as u64;
        let (parties, messages): (Vec<_>, Vec<_>) =
            meter.coordinator(|| batch.outgoing()).into_iter().unzip();
        let ids: Vec<_> = parties.iter().map(|&s| group.places[s as usize - 1]).collect();
        meter.deliver(&ids, &mut self.parties, To::Each(&messages), |_, p, m| p.step(m));
        if let Some(before) = self.beside.take() {
            self.charge(meter, &before, batch.attempts_left() as u64);
            self.fault.0.begun += 1;
        }
        Some(batch)
    }

    /// The members that the batch serves approve the message, and the batch signs it or runs out.
    pub fn sign(
        &mut self,
        meter: &mut Meter,
        group: &mut Group,
        batch: &mut Coordinator,
        message: &[u8],
        limit: usize,
    ) -> Option<Vec<u8>> {
        meter.begin(Phase::Online);
        let record = group.committee.name();
        let ids = self.served(meter, group, batch, Kind::Sign);
        let approvals = meter.local(&ids[..limit], &mut self.parties, |_, p| {
            p.member.as_mut().map(|member| member.approve(&record, b"", message))
        });
        assert!(approvals.iter().all(|v| *v == Some(true)));
        assert_eq!(approvals.len(), limit);
        meter.coordinator(|| batch.sign(&request(b"", message)?, &[], &[]).then_some(()))?;
        let event = self.drive(meter, group, batch);
        if limit < group.committee.t { assert!(matches!(event, Event::Failed)); }
        match event {
            Event::Signature(sig, tried) => {
                meter.attempts(tried as u64, 1);
                Some(sig)
            }
            Event::Exhausted(tried) => {
                meter.attempts(tried as u64, 0);
                None
            }
            _ => None,
        }
    }

    /// Signs numbered messages in as many whole batches as it takes to reach count signatures.
    pub fn sign_many(
        &mut self,
        meter: &mut Meter,
        group: &mut Group,
        task: &Task,
        count: u64,
    ) -> Option<u64> {
        let (key, mut made) = (&task.sharing.as_ref()?.key, 0u64);
        while made < count {
            let mut batch = self.prepare(meter, group, task)?;
            while batch.attempts_left() > 0 {
                if let Some(sig) = self.sign(meter, group, &mut batch, &made.to_le_bytes(), group.committee.t) {
                    harness::stock::assert_verifies(key.encoded(), b"", &made.to_le_bytes(), &sig);
                    meter.signed();
                    made += 1;
                } else if batch.attempts_left() > 0 {
                    return None;
                }
            }
        }
        Some(made)
    }
}
