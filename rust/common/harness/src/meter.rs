//! A simulated network in which parties talk to one coordinator. It carries each message and counts rounds,
//! bytes and processor time, so that all designs are counted by one rule.
use rayon::prelude::*;
use rustix::time::{ClockId, clock_gettime};
use shake::{ExtendableOutput, Shake256, Update, XofReader};
use std::cell::Cell;
use std::collections::HashMap;
use std::sync::OnceLock;
use std::time::Instant;

/// The part of a key's life that a message belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    /// Key generation.
    Keygen,
    /// Signing work before the message is known.
    Offline,
    /// Signing work after the message is known.
    Online,
    /// Moving a key to new shares or a new committee.
    Reshare,
}

/// What the coordinator sends to the parties of a round.
#[derive(Clone, Copy)]
pub enum To<'a> {
    /// One message for all.
    All(&'a [u8]),
    /// One message for each party, in the order of the list of parties.
    Each(&'a [Vec<u8>]),
}

/// Why a party gave no reply.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Silence<E> {
    /// The party refused its input.
    Aborted(E),
    /// A test dropped the message to the party, or its reply.
    Dropped,
}

/// The place of one message, as a test that alters messages sees it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Hop {
    /// The current phase.
    pub phase: Phase,
    /// The number of rounds, deliveries and calls of local work since the phase began, from 0.
    pub step: usize,
    /// The party that receives or sends.
    pub party: usize,
    /// True for a reply, false for a message from the coordinator.
    pub from_party: bool,
}

/// The replies of a round, one for each listed party.
pub type Replies<E> = Vec<Result<Vec<u8>, Silence<E>>>;
/// The next states and replies of a round on states that each step consumes.
pub type Moves<Q, E> = Vec<Result<(Q, Vec<u8>), Silence<E>>>;
type Tamper = Box<dyn FnMut(Hop, Vec<u8>) -> Option<Vec<u8>>>;

/// All replies, or the place in the list and the cause of the first that is missing.
pub fn all<T, E>(replies: Vec<Result<T, Silence<E>>>) -> Result<Vec<T>, (usize, Silence<E>)> {
    replies.into_iter().enumerate().map(|(i, reply)| reply.map_err(|e| (i, e))).collect()
}

/// The replies with None for each that is missing.
pub fn present<T, E>(replies: Vec<Result<T, Silence<E>>>) -> Vec<Option<T>> {
    replies.into_iter().map(Result::ok).collect()
}

/// The counts of one phase. Times are in seconds.
#[derive(Clone, Default)]
pub struct Tally {
    /// How often the phase began.
    pub begun: u64,
    /// Rounds.
    pub rounds: u64,
    /// Bytes sent by each party.
    pub sent: Vec<u64>,
    /// Bytes received by each party.
    pub received: Vec<u64>,
    /// Bytes sent by the coordinator, with each copy counted but those to a party that hosts it.
    pub coordinator_sent: u64,
    /// Processor time of each party.
    pub cpu: Vec<f64>,
    /// The timed calls of each party, and of a coordinator that it hosts, whose time is above zero, without those of the stretches in which [`Meter::idle`] named it.
    pub busy: Vec<u64>,
    /// Processor time of the coordinator.
    pub coordinator_cpu: f64,
    /// The critical path with no network delay.
    pub wall: f64,
}

/// The network and its counts, for one run from a fresh key.
pub struct Meter {
    phase: Phase,
    booked: Phase,
    step: usize,
    tallies: [Tally; 4],
    parallel: bool,
    long: HashMap<(u8, usize), bool>,
    long_at_first: bool,
    whole_process: bool,
    on_this_thread: bool,
    host: Option<usize>,
    /// The parties that are idle in the present stretch, and the counts of busy calls at its start.
    idle: Vec<bool>,
    busy_before: Vec<u64>,
    tamper: Option<Tamper>,
    transcript: Option<Shake256>,
    pub(crate) signatures: u64,
    pub(crate) attempts: (u64, u64),
    pub(crate) first: Option<(u64, f64)>,
    pub(crate) store: Option<u64>,
    /// The online rounds and the online path of each signature.
    pub(crate) each: Vec<(f64, f64)>,
    /// The sum over signatures of the most online bytes that one party sent for that signature.
    pub(crate) peaks: u64,
    sent_before: Vec<u64>,
}

fn seconds(clock: ClockId) -> f64 {
    // The fast path to the clock does not run under Valgrind, and times mean nothing there.
    if cfg!(valgrind) {
        return 0.0;
    }
    let now = clock_gettime(clock);
    now.tv_sec as f64 + now.tv_nsec as f64 * 1e-9
}

thread_local! {
    /// What [`charge`] has added to the call that this thread is timing.
    static CHARGED: Cell<(f64, f64)> = const { Cell::new((0.0, 0.0)) };
}

/// Runs a call, and gives its processor time and its time on the critical path.
fn timed<T>(whole_process: bool, call: impl FnOnce() -> T) -> (T, f64, f64) {
    let clock = if whole_process { ClockId::ProcessCPUTime } else { ClockId::ThreadCPUTime };
    let outer = CHARGED.take();
    let (start, cpu) = (Instant::now(), seconds(clock));
    let value = call();
    let cpu = seconds(clock) - cpu;
    let path = if whole_process { start.elapsed().as_secs_f64() } else { cpu };
    let charged = CHARGED.replace(outer);
    (value, cpu + charged.0, path + charged.1)
}

/// Adds processor time and time on the critical path, in seconds, to the call that a meter is timing on this
/// thread. It serves for what the clock of the call does not see: public work that a run did once for all
/// parties, the [`thread_time`] of helper threads, or a wait for a disk. A charge outside a timed call is lost.
pub fn charge((cpu, path): (f64, f64)) {
    let (a, b) = CHARGED.get();
    CHARGED.set((a + cpu, b + path));
}

/// Runs a call, and gives the processor time of the whole process and the elapsed time, which other calls then
/// [`charge`] in place of the work. No other party may run meanwhile, as on a meter with threaded parties. A call
/// that charges its own measure counts twice what its clock sees. What the call charges is not in the measure.
pub fn measured<T>(call: impl FnOnce() -> T) -> (T, (f64, f64)) {
    let (start, cpu) = (Instant::now(), seconds(ClockId::ProcessCPUTime));
    let value = call();
    (value, (seconds(ClockId::ProcessCPUTime) - cpu, start.elapsed().as_secs_f64()))
}

/// Runs a call outside a meter, and gives the processor time of the calling thread.
pub fn thread_time<T>(call: impl FnOnce() -> T) -> (T, f64) {
    let cpu = seconds(ClockId::ThreadCPUTime);
    let value = call();
    (value, seconds(ClockId::ThreadCPUTime) - cpu)
}

impl Meter {
    /// A network of `n` parties, numbered from 0.
    ///
    /// The parties of a round run on several threads: as many as the variable `METER_THREADS` says, or as
    /// the machine offers. Each call is timed by its own thread's clock, so a party that starts a thread must [`charge`] the thread's time, unless the meter is [`Meter::with_threaded_parties`].
    pub fn new(n: usize) -> Meter {
        let (sent, cpu) = (vec![0; n], vec![0.0; n]);
        let tally = Tally { received: sent.clone(), busy: sent.clone(), sent, cpu, ..Tally::default() };
        Meter {
            phase: Phase::Keygen,
            booked: Phase::Keygen,
            step: 0,
            tallies: std::array::from_fn(|_| tally.clone()),
            parallel: true,
            long: HashMap::new(),
            long_at_first: false,
            whole_process: false,
            on_this_thread: false,
            host: None,
            idle: vec![false; n],
            busy_before: vec![0; n],
            tamper: None,
            transcript: None,
            signatures: 0,
            attempts: (0, 0),
            first: None,
            store: None,
            each: Vec::new(),
            peaks: 0,
            sent_before: vec![0; n],
        }
    }

    /// For parties that start threads of their own. They run one after another, processor time is that of
    /// the whole process, and the critical path takes elapsed time.
    pub fn with_threaded_parties(mut self) -> Meter {
        self.whole_process = true;
        self
    }

    /// For a design in which this party hosts the coordinator. The party's counts then hold the coordinator's:
    /// what it sends to the other parties, each copy counted, their replies, and its time. Messages between the
    /// host and its coordinator cross no link, and count as no bytes. The coordinator keeps its own counts, less
    /// its messages to the host, so its time and bytes stand twice.
    pub fn hosted_by(mut self, party: usize) -> Meter {
        assert!(party < self.sent_before.len(), "the host is a party");
        self.host = Some(party);
        self
    }

    /// For steps that are known to be long. Without this call, the first party of a new step runs alone, to
    /// show whether the step is worth several threads. Later runs of a step go by what the last one took.
    pub fn with_long_steps(mut self) -> Meter {
        self.long_at_first = true;
        self
    }

    /// Runs all parties in turn on the calling thread.
    pub(crate) fn on_this_thread(mut self) -> Meter {
        self.on_this_thread = true;
        self
    }

    pub(crate) fn has_threaded_parties(&self) -> bool {
        self.whole_process
    }

    /// Hashes every message from now on, for [`Meter::transcript`].
    pub fn with_transcript(mut self) -> Meter {
        self.transcript = Some(Shake256::default());
        self
    }

    /// Passes every message through a function, which returns it, alters it or drops it (None).
    pub fn tamper(&mut self, with: impl FnMut(Hop, Vec<u8>) -> Option<Vec<u8>> + 'static) {
        self.tamper = Some(Box::new(with));
    }

    /// Begins a key generation, a batch of preprocessing, a signing session or a resharing.
    pub fn begin(&mut self, phase: Phase) {
        self.restart(phase);
        self.tally().begun += 1;
    }

    /// Begins a phase that does not count as one more run of it, such as a further try after an early end. Its
    /// costs join those of the runs that [`Meter::begin`] counts.
    pub fn restart(&mut self, phase: Phase) {
        (self.phase, self.step) = (phase, 0);
        self.book(phase);
    }

    /// Counts what follows under another phase, up to the next call of this one, of begin or of restart. Hops
    /// and the transcript keep the phase that began. A refill for which a signature waits opens with restart,
    /// since it adds no run to its phase, and is booked as online.
    pub fn book(&mut self, phase: Phase) {
        self.booked = phase;
        self.idle.fill(false);
        self.busy_before = self.tally().busy.clone();
    }

    /// One round: the coordinator sends, and the listed parties reply. `parties` holds all `n` parties,
    /// and `step` takes a party's number, the party and its message.
    pub fn round<P: Send, E: Send>(
        &mut self,
        ids: &[usize],
        parties: &mut [P],
        to: To,
        step: impl Fn(usize, &mut P, &[u8]) -> Result<Vec<u8>, E> + Sync,
    ) -> Replies<E> {
        let replies = self.round_by_value(ids, pick(ids, parties), to, |i, p, m| Ok(((), step(i, p, m)?)));
        replies.into_iter().map(|reply| reply.map(|r| r.1)).collect()
    }

    /// One round on states that each step consumes. `states` holds one state for each listed party.
    pub fn round_by_value<P: Send, Q: Send, E: Send>(
        &mut self,
        ids: &[usize],
        states: Vec<P>,
        to: To,
        step: impl Fn(usize, P, &[u8]) -> Result<(Q, Vec<u8>), E> + Sync,
    ) -> Moves<Q, E> {
        self.tally().rounds += 1;
        let (hop, done) = self.run(ids, states, to, step);
        let mut replies = Vec::new();
        for (&party, result) in ids.iter().zip(done) {
            replies.push(result.and_then(|(next, reply)| {
                ct::open_slice(&reply);
                self.count(party, true, reply.len() as i64);
                let reply = self.carry(Hop { party, from_party: true, ..hop }, reply);
                Ok((next, reply.ok_or(Silence::Dropped)?))
            }));
        }
        replies
    }

    /// A last delivery, which needs no reply and counts as no round. What the step returns stays with the
    /// party or the caller. A value that the coordinator reads is a reply, and goes through [`Meter::round`],
    /// unless [`Meter::unasked`] counts it.
    pub fn deliver<P: Send, T: Send, E: Send>(
        &mut self,
        ids: &[usize],
        parties: &mut [P],
        to: To,
        step: impl Fn(usize, &mut P, &[u8]) -> Result<T, E> + Sync,
    ) -> Vec<Result<T, Silence<E>>> {
        self.run(ids, pick(ids, parties), to, step).1
    }

    /// A last delivery to states that the step consumes.
    pub fn deliver_by_value<P: Send, T: Send, E: Send>(
        &mut self,
        ids: &[usize],
        states: Vec<P>,
        to: To,
        step: impl Fn(usize, P, &[u8]) -> Result<T, E> + Sync,
    ) -> Vec<Result<T, Silence<E>>> {
        self.run(ids, states, to, step).1
    }

    /// Work that the listed parties do alone, with no message.
    pub fn local<P: Send, T: Send>(
        &mut self,
        ids: &[usize],
        parties: &mut [P],
        work: impl Fn(usize, &mut P) -> T + Sync,
    ) -> Vec<T> {
        let jobs = ids.iter().copied().zip(pick(ids, parties)).collect();
        self.step += 1;
        self.spread(jobs, |(i, p)| work(i, p), ids)
    }

    /// Work of the coordinator. `ct.sh` counts what it leaves on the stack apart from the steps of parties.
    pub fn coordinator<T>(&mut self, work: impl FnOnce() -> T) -> T {
        let name = (COORDINATOR + self.phase as usize, self.step);
        let (value, cpu, wall) = timed(self.whole_process, || ct::watch_stack(name, work));
        self.tally().coordinator_cpu += cpu;
        if let Some(host) = self.host {
            self.spent(host, cpu);
        }
        self.tally().wall += wall;
        value
    }

    /// Takes off bytes that this party sent and received, and that the driver added to frame several messages
    /// as one. The call stands under the booking of these messages, and before their signature is noted. A late
    /// call is refused only if an online count falls below its value at the last signature.
    pub fn unframe(&mut self, party: usize, sent: usize, received: usize) {
        self.count(party, true, -(sent as i64));
        self.count(party, false, -(received as i64));
        let mut both = self.of(Phase::Online).sent.iter().zip(&self.sent_before);
        assert!(both.all(|(now, before)| now >= before), "unframe comes before signed");
    }

    /// Counts bytes that the coordinator sent and no party received, as for a party that is down.
    pub fn unheard(&mut self, bytes: usize) {
        self.tally().coordinator_sent += bytes as u64;
        if let Some(host) = self.host {
            self.tally().sent[host] += bytes as u64;
        }
    }

    /// Counts bytes that a party sent with no request before them, and that add no round. The meter does not
    /// carry them, so no test alters them and no transcript holds them.
    pub fn unasked(&mut self, party: usize, bytes: usize) {
        self.count(party, true, bytes as i64);
    }

    /// Names a party that gives only short answers from the last call of begin, restart or book to the next.
    /// The mean time of the parties leaves out those that work in no other stretch of the phases of its row. A host that is left out takes its coordinator's time with it.
    pub fn idle(&mut self, party: usize) {
        self.idle[party] = true;
        self.tally().busy[party] = self.busy_before[party];
    }

    /// Notes that some attempts were made, and how many of them passed the rejection tests.
    pub fn attempts(&mut self, made: u64, passed: u64) {
        self.attempts = (self.attempts.0 + made, self.attempts.1 + passed);
    }

    /// Notes a finished signature. The caller first checks it with a stock verifier.
    pub fn signed(&mut self) {
        self.signatures += 1;
        let before = self.each.iter().fold((0.0, 0.0), |sum, one| (sum.0 + one.0, sum.1 + one.1));
        let online = self.of(Phase::Online);
        let one = (online.rounds as f64 - before.0, (online.wall - before.1).max(0.0));
        let sent = online.sent.clone();
        self.each.push(one);
        self.peaks += sent.iter().zip(&self.sent_before).map(|(now, before)| now - before).max().unwrap_or(0);
        self.sent_before = sent;
        if self.first.is_none() {
            let (offline, online) = (self.of(Phase::Offline), self.of(Phase::Online));
            let busiest = offline.sent.iter().zip(&online.sent).map(|(a, b)| a + b).max().unwrap_or(0);
            self.first = Some((busiest, offline.wall + online.wall));
        }
    }

    /// Checks an ML-DSA signature with the stock verifiers, and notes it.
    #[track_caller]
    pub fn signed_stock(&mut self, pk: &[u8], ctx: &[u8], message: &[u8], sig: &[u8]) {
        crate::stock::assert_verifies(pk, ctx, message, sig);
        self.signed();
    }

    /// Notes the bytes that a party keeps between signatures. The greatest value counts.
    pub fn store(&mut self, bytes: usize) {
        self.store = self.store.max(Some(bytes as u64));
    }

    /// The counts of a phase so far.
    pub fn of(&self, phase: Phase) -> &Tally {
        &self.tallies[phase as usize]
    }

    /// The digest of all messages so far, as they arrived, with their places and lengths.
    pub fn transcript(&self) -> [u8; 32] {
        let mut digest = [0; 32];
        let hash = self.transcript.clone().expect("the meter was made with_transcript");
        hash.finalize_xof().read(&mut digest);
        digest
    }

    fn tally(&mut self) -> &mut Tally {
        &mut self.tallies[self.booked as usize]
    }

    /// Counts the processor time of one call of this party.
    fn spent(&mut self, party: usize, cpu: f64) {
        let busy = cpu > 0.0 && !self.idle[party];
        self.tally().cpu[party] += cpu;
        self.tally().busy[party] += u64::from(busy);
    }

    /// Counts the bytes of a reply of this party, or of a message to it.
    fn count(&mut self, party: usize, from_party: bool, bytes: i64) {
        let host = self.host;
        if host == Some(party) {
            return;
        }
        let tally = self.tally();
        let add =
            |count: &mut u64| *count = count.checked_add_signed(bytes).expect("no count falls below zero");
        if from_party {
            add(&mut tally.sent[party]);
        } else {
            add(&mut tally.received[party]);
            add(&mut tally.coordinator_sent);
        }
        match host {
            Some(host) if from_party => add(&mut tally.received[host]),
            Some(host) => add(&mut tally.sent[host]),
            None => {}
        }
    }

    fn note(&mut self, hop: Hop, message: &[u8]) {
        if let Some(hash) = &mut self.transcript {
            hash.update(&[hop.phase as u8, hop.from_party as u8]);
            for number in [hop.step, hop.party, message.len()] {
                hash.update(&(number as u64).to_le_bytes());
            }
            hash.update(message);
        }
    }

    fn carry(&mut self, hop: Hop, message: Vec<u8>) -> Option<Vec<u8>> {
        let message = match &mut self.tamper {
            Some(tamper) => tamper(hop, message)?,
            None => message,
        };
        self.note(hop, &message);
        Some(message)
    }

    /// Delivers the coordinator's messages and runs the step of each party that gets one.
    fn run<P: Send, T: Send, E: Send>(
        &mut self,
        ids: &[usize],
        states: Vec<P>,
        to: To,
        step: impl Fn(usize, P, &[u8]) -> Result<T, E> + Sync,
    ) -> (Hop, Vec<Result<T, Silence<E>>>) {
        assert_eq!(ids.len(), states.len(), "one state for each listed party");
        assert!(ids.iter().enumerate().all(|(place, i)| !ids[..place].contains(i)), "a party is listed once");
        if let To::Each(messages) = to {
            assert_eq!(ids.len(), messages.len(), "one message for each listed party");
        }
        let hop = Hop { phase: self.phase, step: self.step, party: 0, from_party: false };
        self.step += 1;
        let mut jobs = Vec::new();
        for (place, (&party, state)) in ids.iter().zip(states).enumerate() {
            let message = match to {
                To::All(message) => message,
                To::Each(messages) => &messages[place],
            };
            self.count(party, false, message.len() as i64);
            let hop = Hop { party, ..hop };
            // A message is copied only where a test may alter it.
            let message = if self.tamper.is_some() {
                self.carry(hop, message.to_vec()).map(std::borrow::Cow::Owned)
            } else {
                self.note(hop, message);
                Some(std::borrow::Cow::Borrowed(message))
            };
            jobs.push((party, state, message));
        }
        let work = |(party, state, message): (usize, P, Option<std::borrow::Cow<[u8]>>)| match message {
            Some(message) => step(party, state, &message).map_err(Silence::Aborted),
            None => Err(Silence::Dropped),
        };
        (hop, self.spread(jobs, work, ids))
    }

    /// Runs one job for each listed party, and counts the times. Short jobs run in turn on one thread, since
    /// a move between cores would cost them more than their work.
    fn spread<J: Send, T: Send>(
        &mut self,
        jobs: Vec<J>,
        work: impl Fn(J) -> T + Sync,
        ids: &[usize],
    ) -> Vec<T> {
        let name = (self.phase as usize, self.step - 1);
        let work = |job| ct::watch_stack(name, || work(job));
        let done: Vec<(T, f64, f64)> = if self.whole_process || self.on_this_thread {
            jobs.into_iter().map(|job| timed(self.whole_process, || work(job))).collect()
        } else {
            let place = (self.phase as u8, self.step);
            let known = self.long.get(&place).copied().or(self.long_at_first.then_some(true));
            let parallel = self.parallel;
            let done: Vec<_> = pool().install(|| {
                let mut jobs = jobs.into_iter();
                let mut done = Vec::new();
                if known.is_none() {
                    done.extend(jobs.next().map(|job| timed(false, || work(job))));
                }
                if parallel && known.unwrap_or_else(|| done.iter().any(|d| d.1 > LONG)) {
                    let rest = jobs.collect::<Vec<_>>().into_par_iter().with_max_len(1);
                    done.par_extend(rest.map(|job| timed(false, || work(job))));
                } else {
                    done.extend(jobs.map(|job| timed(false, || work(job))));
                }
                done
            });
            self.long.insert(place, done.iter().any(|d| d.1 > LONG));
            done
        };
        self.tally().wall += done.iter().map(|d| d.2).fold(0.0, f64::max);
        for (&party, (_, cpu, _)) in ids.iter().zip(&done) {
            self.spent(party, *cpu);
        }
        done.into_iter().map(|d| d.0).collect()
    }
}

/// The number from which `ct.sh` reads a phase as the coordinator's.
const COORDINATOR: usize = 1000;

/// The seconds above which the jobs of a step run in parallel.
const LONG: f64 = 0.002;

/// The threads on which parties run. Their stacks are large, since protocol code keeps arrays there.
fn pool() -> &'static rayon::ThreadPool {
    static POOL: OnceLock<rayon::ThreadPool> = OnceLock::new();
    POOL.get_or_init(|| {
        let threads =
            std::env::var("METER_THREADS").map_or(0, |n| n.parse().expect("METER_THREADS is a number"));
        rayon::ThreadPoolBuilder::new().num_threads(threads).stack_size(64 << 20).build().expect("threads")
    })
}

/// The number of threads on which parties run.
pub(crate) fn threads() -> usize {
    pool().current_num_threads()
}

/// The listed parties, in the order of the list.
fn pick<'a, P>(ids: &[usize], parties: &'a mut [P]) -> Vec<&'a mut P> {
    let mut slots: Vec<Option<&mut P>> = parties.iter_mut().map(Some).collect();
    ids.iter().map(|&i| slots[i].take().expect("a party is listed once")).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

    fn echo(i: usize, seen: &mut usize, message: &[u8]) -> Result<Vec<u8>, &'static str> {
        *seen += message.len();
        if message.first() == Some(&0xff) { Err("refused") } else { Ok(vec![i as u8; 10 * (i + 1)]) }
    }

    #[test]
    fn rounds_and_bytes_are_counted_by_phase_and_party() {
        let (mut meter, mut parties) = (Meter::new(4), [0; 4]);
        meter.begin(Phase::Offline);
        let replies =
            all(meter.round(&[3, 1], &mut parties, To::Each(&[vec![0; 5], vec![0; 7]]), echo)).unwrap();
        assert_eq!(replies, [vec![3; 40], vec![1; 20]]);
        meter.begin(Phase::Online);
        meter.round(&[0, 1], &mut parties, To::All(&[0; 3]), echo);
        meter.signed();
        meter.deliver(&[0, 1, 2], &mut parties, To::All(&[0; 2]), echo);
        meter.round(&[3], &mut parties, To::All(&[]), echo);
        meter.signed();
        assert_eq!(parties, [5, 12, 2, 5]);
        let (offline, online) = (meter.of(Phase::Offline), meter.of(Phase::Online));
        assert_eq!((offline.rounds, online.rounds, meter.of(Phase::Keygen).rounds), (1, 2, 0));
        assert_eq!((&offline.sent[..], &offline.received[..]), (&[0, 20, 0, 40][..], &[0, 7, 0, 5][..]));
        assert_eq!((&online.sent[..], &online.received[..]), (&[10, 20, 0, 40][..], &[5, 5, 2, 0][..]));
        assert_eq!((meter.first.unwrap().0, meter.signatures), (40, 2));
    }

    #[test]
    fn a_test_can_alter_or_drop_a_message_either_way() {
        let (mut meter, mut parties) = (Meter::new(4), [0; 4]);
        meter.tamper(|hop, mut message| match (hop.step, hop.party, hop.from_party) {
            (1, 0, false) | (1, 1, true) => None,
            (1, 2, false) => Some(vec![0xff]),
            (1, 3, true) => {
                message[0] ^= 1;
                Some(message)
            }
            _ => Some(message),
        });
        assert!(all(meter.round(&[0, 1, 2, 3], &mut parties, To::All(&[1]), echo)).is_ok());
        let replies = meter.round(&[0, 1, 2, 3], &mut parties, To::All(&[1]), echo);
        assert_eq!(
            replies[..3],
            [Err(Silence::Dropped), Err(Silence::Dropped), Err(Silence::Aborted("refused"))]
        );
        assert_eq!(replies[3].as_ref().unwrap()[..2], [2, 3]);
        assert_eq!(parties, [1, 2, 2, 2]);
        assert_eq!(all(replies.clone()), Err((0, Silence::Dropped)));
        assert_eq!(present(replies).iter().flatten().count(), 1);
    }

    fn spin(seconds_of_work: f64) {
        let start = seconds(ClockId::ThreadCPUTime);
        while seconds(ClockId::ThreadCPUTime) - start < seconds_of_work {}
    }

    #[test]
    fn the_critical_path_takes_the_slowest_party_and_the_coordinator() {
        let mut meter = Meter::new(3);
        meter.begin(Phase::Online);
        meter.local(&[0, 1, 2], &mut [0.02, 0.06, 0.04], |_, work| spin(*work));
        meter.coordinator(|| spin(0.03));
        meter.coordinator(|| std::thread::sleep(std::time::Duration::from_millis(50)));
        let tally = meter.of(Phase::Online);
        let near = |value: f64, want: f64| value >= want && value < want + 0.01;
        assert!(near(tally.cpu[0], 0.02) && near(tally.cpu[1], 0.06) && near(tally.cpu[2], 0.04));
        assert!(
            near(tally.coordinator_cpu, 0.03) && near(tally.wall, 0.09),
            "a sleep takes no processor time"
        );
    }

    #[test]
    fn threads_of_a_party_count_only_on_the_clock_of_the_process() {
        let work = |_: usize, _: &mut ()| std::thread::scope(|s| drop(s.spawn(|| spin(0.05))));
        let mut meter = Meter::new(1);
        meter.local(&[0], &mut [()], work);
        assert!(meter.of(Phase::Keygen).cpu[0] < 0.02);
        let mut meter = Meter::new(1).with_threaded_parties();
        meter.local(&[0], &mut [()], work);
        assert!(meter.of(Phase::Keygen).cpu[0] >= 0.05 && meter.of(Phase::Keygen).wall >= 0.05);
    }

    #[test]
    fn a_charge_counts_in_the_call_that_makes_it() {
        let mut meter = Meter::new(2).with_threaded_parties();
        let memo = OnceLock::new();
        meter.local(&[0, 1], &mut [(); 2], |_, ()| match memo.get() {
            Some(&times) => charge(times),
            None => memo.set(measured(|| spin(0.05)).1).unwrap(),
        });
        let tally = meter.of(Phase::Keygen);
        assert!(tally.cpu[0] >= 0.05 && tally.cpu[1] >= 0.05 && tally.wall >= 0.05);
        assert!(tally.wall < 1.9 * memo.get().unwrap().1, "the path holds the work once");
        let mut meter = Meter::new(2);
        charge((7.0, 7.0));
        meter.local(&[0, 1], &mut [(); 2], |i, ()| charge((i as f64, 3.0 * i as f64)));
        meter.coordinator(|| [(4.0, 1.0), (2.0, 1.0)].map(charge));
        let tally = meter.of(Phase::Keygen);
        let whole = [tally.cpu[0], tally.cpu[1], tally.coordinator_cpu, tally.wall].map(f64::round);
        assert_eq!(whole, [0.0, 1.0, 6.0, 5.0]);
        let ((), cpu) = thread_time(|| spin(0.02));
        let ((), none) = thread_time(|| std::thread::sleep(std::time::Duration::from_millis(20)));
        assert!(cpu >= 0.02 && none < 0.01);
    }

    #[test]
    fn a_measure_sees_other_threads_and_waits_and_charges_nest() {
        let ((), (cpu, elapsed)) = measured(|| {
            std::thread::scope(|s| drop(s.spawn(|| spin(0.03))));
            std::thread::sleep(std::time::Duration::from_secs(1));
        });
        assert!(cpu >= 0.03 && elapsed >= 1.03);
        let (mut outer, mut inner) = (Meter::new(1), Meter::new(1));
        outer.coordinator(|| {
            charge((10.0, 0.0));
            inner.coordinator(|| charge((200.0, 0.0)));
            charge((30.0, 0.0));
        });
        let cpu = |meter: &Meter| meter.of(Phase::Keygen).coordinator_cpu.round();
        assert_eq!((cpu(&outer), cpu(&inner)), (40.0, 200.0));
    }

    #[test]
    #[should_panic(expected = "below zero")]
    fn no_more_framing_comes_off_than_was_counted() {
        Meter::new(1).unframe(0, 1, 0);
    }

    #[test]
    fn framing_comes_off_before_the_signature_is_noted() {
        let run = |late: bool| {
            let mut meter = Meter::new(1);
            meter.begin(Phase::Online);
            meter.round(&[0], &mut [0], To::All(&[]), echo);
            if late {
                meter.signed();
            }
            meter.unframe(0, 4, 0);
        };
        run(false);
        assert!(std::panic::catch_unwind(|| run(true)).is_err());
        // What a party received, its host sent.
        let hosted = |late: bool| {
            let mut meter = Meter::new(2).hosted_by(0);
            meter.begin(Phase::Online);
            meter.round(&[1], &mut [0, 0], To::All(&[0; 100]), echo);
            if late {
                meter.signed();
            }
            meter.unframe(1, 0, 40);
        };
        hosted(false);
        assert!(std::panic::catch_unwind(|| hosted(true)).is_err());
    }

    #[test]
    #[should_panic(expected = "the host is a party")]
    fn the_host_is_one_of_the_parties() {
        let _ = Meter::new(2).hosted_by(2);
    }

    #[test]
    fn work_that_is_booked_elsewhere_keeps_its_hops() {
        let run = |late: bool| {
            let (mut meter, mut parties) = (Meter::new(2).with_transcript(), [0; 2]);
            meter.begin(Phase::Offline);
            meter.round(&[0], &mut parties, To::All(&[0; 3]), echo);
            if late {
                meter.restart(Phase::Offline);
                meter.book(Phase::Online);
            } else {
                meter.begin(Phase::Offline);
            }
            meter.round(&[1], &mut parties, To::All(&[0; 4]), echo);
            meter.begin(Phase::Offline);
            meter.round(&[0], &mut parties, To::All(&[0; 5]), echo);
            let counts = |t: &Tally| (t.begun, t.rounds, t.sent.clone(), t.received.clone());
            (meter.transcript(), counts(meter.of(Phase::Offline)), counts(meter.of(Phase::Online)))
        };
        let mut meter = Meter::new(1);
        meter.tamper(|hop, message| (hop.step == 0).then_some(message));
        for _ in 0..2 {
            meter.restart(Phase::Keygen);
            assert!(all(meter.round(&[0], &mut [0], To::All(&[]), echo)).is_ok(), "steps count from 0 again");
        }
        let (late, early) = (run(true), run(false));
        assert_eq!(late.0, early.0);
        assert_eq!((late.1, late.2), ((2, 2, vec![20, 0], vec![8, 0]), (0, 1, vec![0, 20], vec![0, 4])));
        assert_eq!((early.1, early.2), ((3, 3, vec![20, 20], vec![8, 4]), (0, 0, vec![0, 0], vec![0, 0])));
    }

    #[test]
    fn bytes_can_be_corrected_with_and_without_a_host() {
        let run = |mut meter: Meter| {
            meter.round(&[0, 1], &mut [0; 2], To::All(&[0; 9]), echo);
            meter.unframe(0, 1, 2);
            meter.unframe(1, 3, 4);
            meter.unheard(100);
            meter.unasked(1, 1000);
            let tally = meter.of(Phase::Keygen);
            (tally.rounds, tally.sent.clone(), tally.received.clone(), tally.coordinator_sent)
        };
        assert_eq!(run(Meter::new(2)), (1, vec![9, 1017], vec![7, 5], 112));
        assert_eq!(run(Meter::new(2).hosted_by(0)), (1, vec![105, 1017], vec![1017, 5], 105));
    }

    #[test]
    fn long_steps_run_side_by_side_from_the_first_time() {
        // Each party waits up to a second for the other, so both meet only if they run at once.
        let met = |mut meter: Meter| {
            let here = AtomicUsize::new(0);
            let seen = meter.local(&[0, 1], &mut [(); 2], |_, ()| {
                let start = Instant::now();
                here.fetch_add(1, SeqCst);
                while here.load(SeqCst) < 2 && start.elapsed().as_secs() < 1 {
                    std::thread::yield_now();
                }
                here.load(SeqCst)
            });
            seen == [2, 2]
        };
        assert!(!met(Meter::new(2)));
        assert!(threads() < 2 || met(Meter::new(2).with_long_steps()));
    }

    #[test]
    fn the_transcript_follows_each_message_and_no_schedule() {
        let run = |parallel, first: u8| {
            let mut meter = Meter::new(8).with_transcript();
            meter.parallel = parallel;
            let ids: Vec<usize> = (0..8).collect();
            let states = vec![(); 8];
            let step = |i: usize, (), m: &[u8]| {
                spin(2.0 * LONG);
                Ok::<_, ()>(((), vec![i as u8 ^ m[0]]))
            };
            all(meter.round_by_value(&ids, states, To::All(&[first]), step)).unwrap();
            meter.transcript()
        };
        assert_eq!(run(false, 0), run(true, 0));
        assert_ne!(run(true, 0), run(true, 1));
    }

    #[test]
    #[should_panic(expected = "listed once")]
    fn a_state_cannot_be_listed_twice() {
        let step = |_, (), _: &[u8]| Ok::<_, ()>(((), Vec::new()));
        Meter::new(2).round_by_value(&[1, 1], vec![(); 2], To::All(&[]), step);
    }

    #[test]
    #[should_panic(expected = "refused")]
    fn a_wrong_signature_is_not_counted() {
        Meter::new(1).signed_stock(&[0; 1952], b"", b"m", &[0; 3309]);
    }

    #[test]
    #[should_panic(expected = "listed once")]
    fn a_party_cannot_be_listed_twice() {
        Meter::new(2).round(&[1, 1], &mut [0; 2], To::All(&[]), echo);
    }
}
