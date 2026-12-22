//! A campaign of altered messages. It replays one run from fixed seeds many times, and changes one message in each
//! replay, on its way to a party or to the coordinator.
//!
//! A replay may end in an error or, where the protocol bears the change, in success. It must not panic, ask for or
//! hold far more memory than an honest run on its own thread (other threads are not watched), or take far longer. The
//! run checks each signature with [crate::stock::assert_verifies], so a false signature shows as a panic.
//!
//! The variable `HOSTILE_SECONDS` sets the seconds for the replays (0 runs all; if unset, the test's own time, or 20),
//! `HOSTILE_CASE` replays one case by its number, `HOSTILE_FROM` starts at another case than the first, and `HOSTILE_LIST` lists the changes that were borne.
use crate::meter::{Hop, Meter};
use crate::seed::{Seeds, fixed};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::fmt::Debug;
use std::io::Write;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::sync::{Mutex, Once};
use std::time::{Duration, Instant};

thread_local! {
    static LARGEST: Cell<usize> = const { Cell::new(0) };
    /// The bytes that the thread took less those that it freed, whichever thread took them, and the peak.
    static HELD: Cell<(isize, isize)> = const { Cell::new((0, 0)) };
    static CASE: Cell<Option<usize>> = const { Cell::new(None) };
    static ALTERED: Cell<Option<Hop>> = const { Cell::new(None) };
    static PANIC: RefCell<String> = const { RefCell::new(String::new()) };
}

/// An allocator that notes each thread's largest request, and its bytes taken less freed. A test that runs a
/// campaign installs it with `#[global_allocator] static WATCH: harness::hostile::Watch = harness::hostile::Watch;`.
pub struct Watch;

#[allow(unsafe_code)]
// SAFETY: each call goes to the system's allocator with the same arguments.
unsafe impl GlobalAlloc for Watch {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        note(layout.size(), 0);
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        note(layout.size(), 0);
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn realloc(&self, old: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        note(size, layout.size());
        unsafe { System.realloc(old, layout, size) }
    }

    unsafe fn dealloc(&self, old: *mut u8, layout: Layout) {
        note(0, layout.size());
        unsafe { System.dealloc(old, layout) }
    }
}

fn note(size: usize, freed: usize) {
    let _ = LARGEST.try_with(|largest| largest.set(largest.get().max(size)));
    let _ = HELD.try_with(|held| {
        let now = held.get().0.saturating_add(size as isize - freed as isize).max(0);
        held.set((now, held.get().1.max(now)));
    });
    // A request of this size may end the process, so the case is named first.
    if size >= 1 << 32 {
        let _ = writeln!(std::io::stderr(), "case {:?} asks for {size} bytes", CASE.try_with(Cell::get));
    }
}

/// The place of the message that this replay changes, for a run that checks whom its end blames. It is None in an
/// honest run.
pub fn altered() -> Option<Hop> {
    ALTERED.get()
}

/// One way to change a message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Change {
    /// Drops the message.
    Drop,
    /// Keeps this many bytes.
    Cut(usize),
    /// Appends this many zero bytes.
    Extend(usize),
    /// Sets every byte to this value.
    Fill(u8),
    /// Flips one bit, by its place in the message.
    Flip(usize),
    /// Writes a number at a place, in this many bytes with the least first.
    Write(usize, usize, u32),
    /// Takes another message of this run, by its number: another party's, or one of an earlier step.
    Swap(usize),
    /// Takes the message at the same place and turn of a run on other seeds, if there is one.
    Replay,
}

/// What a campaign saw. Each line names a case by its number, its place and its change.
#[derive(Debug, Default)]
pub struct Report {
    /// The messages of the honest run.
    pub messages: usize,
    /// The cases that exist, and those that were replayed.
    pub cases: (usize, usize),
    /// The messages that no replay changed, for want of time.
    pub untouched: usize,
    /// Replays that ended in an error.
    pub refused: usize,
    /// Replays that ended in success.
    pub borne: Vec<String>,
    /// Replays that panicked, or that passed the bound on memory.
    pub faults: Vec<String>,
}

impl Report {
    /// Prints the counts, and panics if there is a fault or if no change was refused.
    #[track_caller]
    pub fn assert_clean(&self) {
        let Report { messages, cases: (all, run), untouched, refused, borne, faults } = self;
        println!(
            "{run} of {all} cases on {messages} messages ({untouched} untouched): {refused} refused, {} borne, {} faults",
            borne.len(),
            faults.len()
        );
        if std::env::var_os("HOSTILE_LIST").is_some() {
            borne.iter().for_each(|line| println!("borne: {line}"));
        }
        assert!(faults.is_empty(), "altered messages caused faults:\n{}", faults.join("\n"));
        assert!(*refused > 0, "no change was refused, so the campaign shows nothing");
    }
}

type Log = Vec<(Hop, Vec<u8>)>;

/// The changes for message k of the log.
fn changes(log: &Log, k: usize) -> Vec<Change> {
    let (hop, message) = &log[k];
    let len = message.len();
    let mut all = vec![Change::Drop, Change::Extend(1), Change::Extend(1000), Change::Replay];
    let same_way = |other: &Hop| other.from_party == hop.from_party;
    let neighbour =
        |j: &usize| log[*j].0.step == hop.step && log[*j].0.phase == hop.phase && same_way(&log[*j].0);
    let earlier = |j: &usize| log[*j].0.party == hop.party && same_way(&log[*j].0);
    let near = k.saturating_sub(200)..log.len().min(k + 200);
    all.extend(near.clone().filter(neighbour).take(3).map(Change::Swap));
    // The nearest messages of other parties at the same step belong to the same round.
    let mut beside: Vec<usize> = near.filter(|j| neighbour(j) && log[*j].0.party != hop.party).collect();
    beside.sort_by_key(|j| j.abs_diff(k));
    all.extend(beside.into_iter().take(2).map(Change::Swap));
    all.extend((0..k).rev().filter(earlier).take(2).map(Change::Swap));
    all.extend((0..k).rev().filter(|j| earlier(j) && log[*j].1.len() == len).take(2).map(Change::Swap));
    if len > 0 {
        all.extend([0, len / 2, len - 1].map(Change::Cut));
        all.extend([0, 0xff].map(Change::Fill));
        let coins: [u8; 64] = ct::open(fixed("hostile/places", k as u64));
        let random = coins.chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap()) as usize);
        all.extend(random.clone().take(8).map(|r| Change::Flip(r % (8 * len))));
        all.extend([0, 7, 8 * len - 8, 8 * len - 1].map(Change::Flip));
        // Counts, lengths and indexes tend to lie at the ends, and 8380417 is the modulus of ML-DSA.
        let ends = (0..len.min(12)).chain(len.saturating_sub(4)..len);
        for place in ends.chain(random.skip(8).map(|r| r % len)) {
            let values = [(1, 0), (1, 0xff), (2, 0xffff), (4, u32::MAX), (3, 8380417)];
            all.extend(values.map(|(width, value)| Change::Write(place, width, value)));
        }
    }
    all
}

/// The changed message, or None for a drop.
fn apply(change: Change, mut message: Vec<u8>, log: &Log, other: &Log, k: usize) -> Option<Vec<u8>> {
    match change {
        Change::Drop => return None,
        Change::Cut(len) => message.truncate(len),
        Change::Extend(more) => message.resize(message.len() + more, 0),
        Change::Fill(byte) => message.fill(byte),
        Change::Flip(bit) => message[bit / 8] ^= 1 << (bit % 8),
        Change::Write(place, width, value) => {
            message[place..].iter_mut().zip(&value.to_le_bytes()[..width]).for_each(|(to, from)| *to = *from)
        }
        Change::Swap(j) => message = log[j].1.clone(),
        Change::Replay => {
            let before = log[..k].iter().filter(|entry| entry.0 == log[k].0).count();
            if let Some(entry) = other.iter().filter(|entry| entry.0 == log[k].0).nth(before) {
                message = entry.1.clone();
            }
        }
    }
    Some(message)
}

/// All cases that alter their message, ordered so that an early stop has touched as many messages as it could.
fn cases(log: &Log, other: &Log) -> Vec<(usize, Change)> {
    let mut all = Vec::new();
    for k in 0..log.len() {
        let mut seen = vec![Some(log[k].1.clone())];
        let mut kept = Vec::new();
        for change in changes(log, k) {
            // Only short messages can meet a repeat often, and only they are cheap to compare.
            let result = apply(change, log[k].1.clone(), log, other, k);
            if !seen.contains(&result) {
                kept.push(change);
                if log[k].1.len() <= 64 {
                    seen.push(result);
                }
            }
        }
        let turn = ct::open(fixed::<1>("hostile/turn", k as u64))[0] as usize % kept.len();
        kept.rotate_left(turn);
        // A stride that is prime to the count mixes the kinds of change.
        let stride = [7, 11, 13, 17].into_iter().find(|s| !kept.len().is_multiple_of(*s)).unwrap();
        all.extend((0..kept.len()).map(|rank| (rank, k, kept[rank * stride % kept.len()])));
    }
    all.sort_by_key(|&(rank, k, _)| (rank, k.reverse_bits()));
    all.into_iter().map(|(_, k, change)| (k, change)).collect()
}

/// Runs a call on a thread with a large stack, if the system gives one.
fn on_thread<'a, T: Send + 'a>(
    scope: &'a std::thread::Scope<'a, '_>,
    call: impl FnOnce() -> T + Send + 'a,
) -> std::io::Result<std::thread::ScopedJoinHandle<'a, T>> {
    std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(scope, call)
}

fn number(name: &str) -> Option<usize> {
    std::env::var(name).ok().map(|text| text.parse().expect("the variable holds a number"))
}

/// Runs the campaign. `meter` makes a fresh meter, and `run` plays one run on it from the given seeds.
pub fn campaign<T, E: Debug>(
    meter: impl Fn() -> Meter + Sync,
    run: impl Fn(&mut Meter, Seeds) -> Result<T, E> + Sync,
) -> Report {
    campaign_for(20, meter, run)
}

/// The same for this many seconds (0 runs all cases), unless `HOSTILE_SECONDS` is set.
pub fn campaign_for<T, E: Debug>(
    seconds: usize,
    meter: impl Fn() -> Meter + Sync,
    run: impl Fn(&mut Meter, Seeds) -> Result<T, E> + Sync,
) -> Report {
    // Campaigns of one process run in turn, since each fills the machine and bounds the time of its replays.
    static TURN: Mutex<()> = Mutex::new(());
    let alone = TURN.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    static HOOK: Once = Once::new();
    HOOK.call_once(|| {
        // The hook of the seeds is set first, so that it prints nothing for a panic on the thread of a replay.
        crate::seed::root();
        let before = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| match CASE.get() {
            Some(_) => PANIC.set(info.to_string().replace('\n', " ")),
            None => before(info),
        }));
    });
    let honest = |label, keep: bool| {
        let (log, mut meter, start) =
            (Rc::new(RefCell::new(Log::new())), meter().on_this_thread(), Instant::now());
        let kept = log.clone();
        meter.tamper(move |hop, message| {
            if keep {
                kept.borrow_mut().push((hop, message.clone()));
            }
            Some(message)
        });
        LARGEST.set(0);
        HELD.set((0, 0));
        run(&mut meter, Seeds::Fixed(label)).expect("the honest run passes");
        (log.take(), LARGEST.get(), HELD.get().1, start.elapsed())
    };
    // The bounds come from a second run on one thread, alone, since the first may hold work that is done once.
    let honest = &honest;
    let (first, second) = std::thread::scope(|scope| {
        let second = on_thread(scope, || honest("hostile/second", true)).expect("a thread");
        let twice = move || {
            let first = honest("hostile/first", true);
            let second = second.join().expect("the honest run passes");
            ([first, honest("hostile/first", false)], second)
        };
        on_thread(scope, twice).expect("a thread").join().expect("the honest run passes")
    });
    let ([(log, ..), (_, largest, peak, time)], (other, ..)) = (first, second);
    assert!(largest > 0, "the test must install harness::hostile::Watch as its allocator");
    let (memory_bound, peak_bound) = (4 * largest + (1 << 20), 4 * peak + (1 << 20));
    let time_bound = 20 * time + Duration::from_secs(20);

    let cases = cases(&log, &other);
    let name = |c: usize| {
        format!("case {c}: {:?}, {} bytes, {:?}", log[cases[c].0].0, log[cases[c].0].1.len(), cases[c].1)
    };
    let all = (0, cases.len(), number("HOSTILE_FROM").unwrap_or(0));
    let (from, to, turn) = number("HOSTILE_CASE").map_or(all, |c| (c, c + 1, 0));
    assert!(to <= cases.len(), "the campaign has {} cases", cases.len());
    let budget = Duration::from_secs(number("HOSTILE_SECONDS").unwrap_or(seconds) as u64);
    let threads = if meter().has_threaded_parties() { 1 } else { crate::meter::threads() };
    let (next, done) = (AtomicUsize::new(from), AtomicBool::new(false));
    let running = Mutex::new(vec![None; threads]);
    let report = Mutex::new(Report { messages: log.len(), cases: (cases.len(), 0), ..Report::default() });
    let touched = Mutex::new(vec![false; log.len()]);
    let replay = |thread: usize| {
        // What a test keeps for each thread is made before the bounds apply.
        honest("hostile/first", false);
        let start = Instant::now();
        loop {
            let late = !budget.is_zero() && next.load(Relaxed) > from && start.elapsed() > budget;
            let Some(c) = (!late).then(|| next.fetch_add(1, Relaxed)).filter(|&c| c < to) else {
                break;
            };
            let c = (c + turn) % cases.len();
            let (k, change) = cases[c];
            let (mut altered, mut count) = (Some(apply(change, log[k].1.clone(), &log, &other, k)), 0);
            let mut meter = meter().on_this_thread();
            meter.tamper(move |_, message| {
                count += 1;
                if count == k + 1 { altered.take().unwrap() } else { Some(message) }
            });
            running.lock().unwrap()[thread] = Some((c, Instant::now()));
            CASE.set(Some(c));
            ALTERED.set(Some(log[k].0));
            LARGEST.set(0);
            HELD.set((0, 0));
            let end =
                catch_unwind(AssertUnwindSafe(|| run(&mut meter, Seeds::Fixed("hostile/first")).is_ok()));
            let (asked, held) = (LARGEST.get(), HELD.get().1);
            CASE.set(None);
            ALTERED.set(None);
            running.lock().unwrap()[thread] = None;
            touched.lock().unwrap()[k] = true;
            let mut report = report.lock().unwrap();
            report.cases.1 += 1;
            match end {
                Err(_) => report.faults.push(format!("{}: {}", name(c), PANIC.take())),
                Ok(_) if asked > memory_bound => {
                    report.faults.push(format!("{}: asked for {asked} bytes", name(c)))
                }
                Ok(_) if held > peak_bound => report.faults.push(format!("{}: held {held} bytes", name(c))),
                Ok(true) => report.borne.push(name(c)),
                Ok(false) => report.refused += 1,
            }
        }
    };
    std::thread::scope(|scope| {
        // A replay that does not end cannot be stopped, so the process ends with its name.
        scope.spawn(|| {
            while !done.load(Relaxed) {
                std::thread::sleep(Duration::from_millis(50));
                for (c, since) in running.lock().unwrap().iter().flatten() {
                    if since.elapsed() > time_bound {
                        // Written past the capture of the test's output, which an abort would lose.
                        let _ =
                            writeln!(std::io::stderr(), "{}: still running after {time_bound:?}", name(*c));
                        std::process::abort();
                    }
                }
            }
        });
        let replay = &replay;
        let workers: Vec<_> =
            (0..threads).filter_map(|thread| on_thread(scope, move || replay(thread)).ok()).collect();
        let ends: Vec<_> = workers.into_iter().map(|worker| worker.join()).collect();
        done.store(true, Relaxed);
        assert!(!ends.is_empty() && ends.iter().all(Result::is_ok), "the threads of the campaign failed");
    });
    drop(alone);
    let mut report = report.into_inner().unwrap();
    report.untouched = touched.into_inner().unwrap().iter().filter(|t| !**t).count();
    report.borne.sort();
    report.faults.sort();
    report
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Phase;

    /// The replies of three parties at these steps, one session after another. A message holds its number.
    fn log(steps: &[usize]) -> Log {
        let hop = |step, party| Hop { phase: Phase::Online, step, party, from_party: true };
        (0..3 * steps.len()).map(|k| (hop(steps[k / 3], k % 3), vec![k as u8])).collect()
    }

    #[test]
    fn a_swap_reaches_the_other_parties_of_the_round() {
        let all = changes(&log(&[0, 0, 0]), 7);
        assert!(all.contains(&Change::Swap(6)) && all.contains(&Change::Swap(8)));
    }

    #[test]
    fn a_replay_takes_the_same_place_and_turn() {
        let (ours, theirs) = (log(&[0, 1, 0, 2]), log(&[0, 1, 1, 0]));
        assert_eq!(apply(Change::Replay, vec![7], &ours, &theirs, 7), Some(vec![10]));
        assert_eq!(apply(Change::Replay, vec![9], &ours, &theirs, 9), Some(vec![9]));
    }
}
