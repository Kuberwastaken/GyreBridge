//! Benchmark rows: one line of JSON for each figure.
//!
//! A benchmark takes these arguments: `quick` for the smallest cell and few runs, and `T-of-N` (such as
//! `17-of-25`) for the named cells alone.
use crate::meter::{Meter, Phase, Tally};
use std::fmt::Write;
use std::time::Instant;

/// The common cells, as pairs of threshold and number of parties.
pub const CELLS: [(usize, usize); 5] = [(2, 3), (3, 5), (7, 10), (17, 25), (67, 100)];

/// Whether the benchmark was asked for a quick run.
pub fn quick() -> bool {
    std::env::args().any(|a| a == "quick")
}

/// The cells to run, out of those that the design supports, by the arguments of the program.
pub fn cells(supported: &[(usize, usize)]) -> Vec<(usize, usize)> {
    select(supported, &std::env::args().skip(1).collect::<Vec<_>>())
}

fn select(supported: &[(usize, usize)], args: &[String]) -> Vec<(usize, usize)> {
    let name = |(t, n): &(usize, usize)| format!("{t}-of-{n}");
    if args.iter().any(|a| a.contains("-of-")) {
        supported.iter().filter(|cell| args.contains(&name(cell))).copied().collect()
    } else if args.iter().any(|a| a == "quick") {
        supported.iter().take(1).copied().collect()
    } else {
        supported.to_vec()
    }
}

fn quoted(text: &str) -> String {
    assert!(text.bytes().all(|b| (32..127).contains(&b) && b != b'"' && b != b'\\'), "plain ASCII text");
    format!("\"{text}\"")
}

/// The parameters of a row, as the members of a JSON object.
#[derive(Clone, Default)]
pub struct Setting(Vec<String>);

impl Setting {
    /// A threshold `t` of `n` parties, of which `f` may be corrupt.
    pub fn new(t: usize, n: usize, f: usize) -> Setting {
        Setting::default().with("t", t).with("n", n).with("f", f)
    }

    /// Adds a number, such as the size of a batch.
    pub fn with(mut self, name: &str, value: usize) -> Setting {
        self.0.push(format!("{}:{value}", quoted(name)));
        self
    }

    /// Adds a word, such as the name of a variant.
    pub fn with_text(mut self, name: &str, value: &str) -> Setting {
        self.0.push(format!("{}:{}", quoted(name), quoted(value)));
        self
    }
}

/// One measured figure.
#[derive(Clone)]
pub struct Row {
    /// The identifier of the design.
    pub design: String,
    /// Its parameters.
    pub setting: Setting,
    /// The name of the cost.
    pub what: String,
    /// The mean, the median or the 90th percentile.
    pub value: f64,
    /// B, ms, bits or count.
    pub unit: &'static str,
    /// mean, median or p90 (the 90th percentile over signatures, between their median and their maximum).
    pub stat: &'static str,
    /// How many signatures, key generations, batches, attempts or calls stand behind the value.
    pub runs: u64,
    /// Beside a mean the least value over repeats, beside a median the lower quartile, and beside a
    /// percentile the median.
    pub low: f64,
    /// Beside a mean or a percentile the greatest value, and beside a median the upper quartile.
    pub high: f64,
}

/// The value at this fraction of the sorted list, between neighbours in proportion.
fn quantile(sorted: &[f64], fraction: f64) -> f64 {
    let place = fraction * (sorted.len() - 1) as f64;
    let (below, above) = (place.floor() as usize, place.ceil() as usize);
    sorted[below] + (sorted[above] - sorted[below]) * (place - below as f64)
}

/// Five significant digits, or a whole number where that is longer.
fn number(value: f64) -> String {
    assert!(value.is_finite() && value >= 0.0, "a figure is finite and not negative");
    let digits = if value == 0.0 { 0 } else { (4 - value.log10().floor() as i32).clamp(0, 9) as usize };
    let text = format!("{value:.digits$}");
    if text.contains('.') { text.trim_end_matches('0').trim_end_matches('.').into() } else { text }
}

impl Row {
    /// A size or count that does not vary.
    pub fn exact(design: &str, setting: &Setting, what: &str, value: usize, unit: &'static str) -> Row {
        Row::mean(design, setting, what, unit, &[(value as f64, 1)])
    }

    /// The mean over repeats, each given as a total and the count that divides it.
    pub fn mean(design: &str, setting: &Setting, what: &str, unit: &'static str, runs: &[(f64, u64)]) -> Row {
        let each = || runs.iter().map(|(total, count)| total / *count as f64);
        let count: u64 = runs.iter().map(|r| r.1).sum();
        Row {
            design: design.into(),
            setting: setting.clone(),
            what: what.into(),
            value: runs.iter().map(|r| r.0).sum::<f64>() / count as f64,
            unit,
            stat: "mean",
            runs: count,
            low: each().fold(f64::INFINITY, f64::min),
            high: each().fold(0.0, f64::max),
        }
    }

    /// The median over repeats, each given as a total in seconds and the count that divides it.
    pub fn median(design: &str, setting: &Setting, what: &str, runs: &[(f64, u64)]) -> Row {
        let mut each: Vec<f64> = runs.iter().map(|(total, count)| 1e3 * total / *count as f64).collect();
        each.sort_by(f64::total_cmp);
        Row {
            design: design.into(),
            setting: setting.clone(),
            what: what.into(),
            value: quantile(&each, 0.5),
            unit: "ms",
            stat: "median",
            runs: runs.iter().map(|r| r.1).sum(),
            low: quantile(&each, 0.25),
            high: quantile(&each, 0.75),
        }
    }

    /// Times a short call on one thread, such as a verification: 31 samples of at least 5 ms each.
    pub fn time<T>(design: &str, setting: &Setting, what: &str, mut call: impl FnMut() -> T) -> Row {
        let mut sample = |count: u64| {
            let start = Instant::now();
            for _ in 0..count {
                std::hint::black_box(call());
            }
            (start.elapsed().as_secs_f64(), count)
        };
        let mut count = 1;
        while sample(count).0 < 0.005 {
            count *= 2;
        }
        let samples: Vec<_> = (0..if quick() { 3 } else { 31 }).map(|_| sample(count)).collect();
        Row::median(design, setting, what, &samples)
    }

    /// The row as one line of JSON.
    pub fn json(&self) -> String {
        let mut line =
            format!("{{\"design\":{},\"setting\":{{{}}}", quoted(&self.design), self.setting.0.join(","));
        write!(line, ",\"what\":{},\"value\":{}", quoted(&self.what), number(self.value)).unwrap();
        write!(line, ",\"unit\":{},\"stat\":{}", quoted(self.unit), quoted(self.stat)).unwrap();
        write!(line, ",\"runs\":{},\"low\":{}", self.runs, number(self.low)).unwrap();
        write!(line, ",\"high\":{}}}", number(self.high)).unwrap();
        line
    }

    /// Prints the row.
    pub fn print(&self) {
        println!("{}", self.json());
    }
}

/// The greatest, over parties, of one count summed over some phases.
fn busiest(tallies: &[&Tally], count: impl Fn(&Tally, usize) -> f64) -> f64 {
    (0..tallies[0].sent.len()).map(|i| tallies.iter().map(|t| count(t, i)).sum()).fold(0.0, f64::max)
}

/// The mean time of the parties that worked in some phases, at a time when they were not idle. Where parties are
/// alike and their work varies by chance, the greatest time grows with their number, and the mean does not.
fn mean_time(tallies: &[&Tally]) -> f64 {
    let busy = (0..tallies[0].cpu.len()).filter(|&i| tallies.iter().any(|t| t.busy[i] > 0));
    let worked: Vec<f64> = busy.map(|i| tallies.iter().map(|t| t.cpu[i]).sum()).collect();
    worked.iter().sum::<f64>() / worked.len().max(1) as f64
}

/// The rows of one setting, from repeats of the whole run, each on a meter of its own.
pub fn rows(design: &str, setting: &Setting, runs: &[Meter]) -> Vec<Row> {
    use Phase::{Keygen, Offline, Online, Reshare};
    assert!(!runs.is_empty(), "at least one run");
    for meter in runs {
        for phase in [Keygen, Offline, Online, Reshare] {
            let tally = meter.of(phase);
            let none = tally.wall == 0.0 && tally.coordinator_sent == 0 && tally.sent.iter().all(|&x| x == 0);
            assert!(tally.begun > 0 || none, "work was counted before its phase began");
        }
        let signing = meter.of(Offline).begun + meter.of(Online).begun > 0;
        assert!(signing == (meter.signatures > 0), "a run that signs notes its signatures");
    }
    type Divisor = fn(&Meter) -> u64;
    let signatures: Divisor = |m| m.signatures;
    // The name of a group of phases in rows on bytes and in rows on time, and what its totals are divided by.
    let groups: [(&str, &str, &[Phase], Divisor); 5] = [
        ("-keygen", "-keygen", &[Keygen], |m| m.of(Keygen).begun),
        ("-later", "", &[Offline, Online], signatures),
        ("-online", "-online", &[Online], signatures),
        ("-offline", "-offline", &[Offline], signatures),
        ("-reshare", "-reshare", &[Reshare], |m| m.of(Reshare).begun),
    ];
    let mut rows = Vec::new();
    for (bytes, time, phases, divisor) in groups {
        if runs.iter().any(|m| divisor(m) == 0 || phases.iter().all(|&p| m.of(p).begun == 0)) {
            continue;
        }
        let over = |total: &dyn Fn(&[&Tally]) -> f64| -> Vec<(f64, u64)> {
            let of = |m: &Meter| total(&phases.iter().map(|&p| m.of(p)).collect::<Vec<_>>());
            runs.iter().map(|m| (of(m), divisor(m))).collect()
        };
        let mean = |what: &str, total: &dyn Fn(&[&Tally]) -> f64| {
            Row::mean(design, setting, &format!("{what}{bytes}"), "B", &over(total))
        };
        let median = |what: &str, total: &dyn Fn(&[&Tally]) -> f64| {
            Row::median(design, setting, &format!("{what}{time}"), &over(total))
        };
        rows.push(mean("bytes", &|t| busiest(t, |t, i| t.sent[i] as f64)));
        rows.push(mean("in-bytes", &|t| busiest(t, |t, i| t.received[i] as f64)));
        rows.push(mean("coordinator-bytes", &|t| t.iter().map(|t| t.coordinator_sent).sum::<u64>() as f64));
        rows.push(median("cpu-party", &|t| busiest(t, |t, i| t.cpu[i])));
        rows.push(median("cpu-party-mean", &|t| mean_time(t)));
        rows.push(median("cpu-coordinator", &|t| t.iter().map(|t| t.coordinator_cpu).sum()));
        rows.push(median("wall", &|t| t.iter().map(|t| t.wall).sum()));
        if let [phase] = *phases {
            // Rounds of preprocessing are those of one batch, since they do not shrink with its size.
            let divisor = |m: &Meter| if phase == Online { m.signatures } else { m.of(phase).begun };
            let each: Vec<_> = runs.iter().map(|m| (m.of(phase).rounds as f64, divisor(m))).collect();
            rows.push(Row::mean(design, setting, &format!("rounds{bytes}"), "count", &each));
        }
    }
    let each = |of: &dyn Fn(&Meter) -> Option<(f64, u64)>| runs.iter().map(of).collect::<Option<Vec<_>>>();
    if let Some(first) = each(&|m| Some((m.first?.0 as f64, 1))) {
        rows.push(Row::mean(design, setting, "bytes-first", "B", &first));
    }
    if let Some(first) = each(&|m| Some((m.first?.1, 1))) {
        rows.push(Row::median(design, setting, "wall-first", &first));
    }
    if let Some(accept) = each(&|m| (m.attempts.0 > 0).then_some((m.attempts.1 as f64, m.attempts.0))) {
        rows.push(Row::mean(design, setting, "accept", "count", &accept));
    }
    // Where parties take turns, the busiest party of a run sends less than the busiest of each signature.
    let most = |m: &Meter| m.of(Phase::Online).sent.iter().copied().max().unwrap_or(0);
    if runs.iter().any(|m| m.peaks * 10 > most(m) * 11) {
        let peaks: Vec<_> = runs.iter().map(|m| (m.peaks as f64, m.signatures)).collect();
        rows.push(Row::mean(design, setting, "bytes-online-on-turn", "B", &peaks));
    }
    // Failed attempts make the delay of a signature vary, so the mean alone says too little.
    let mut delays: Vec<(f64, f64)> = runs.iter().flat_map(|m| m.each.iter().copied()).collect();
    if delays.len() >= 50 {
        delays.sort_by(|a, b| a.0.total_cmp(&b.0));
        let rounds: Vec<f64> = delays.iter().map(|d| d.0).collect();
        delays.sort_by(|a, b| a.1.total_cmp(&b.1));
        let paths: Vec<f64> = delays.iter().map(|d| 1e3 * d.1).collect();
        for (what, unit, sorted) in [("rounds-online-p90", "count", rounds), ("wall-online-p90", "ms", paths)]
        {
            let (value, low, high) = (quantile(&sorted, 0.9), quantile(&sorted, 0.5), quantile(&sorted, 1.0));
            let runs = sorted.len() as u64;
            rows.push(Row {
                value,
                low,
                high,
                runs,
                stat: "p90",
                ..Row::exact(design, setting, what, 0, unit)
            });
        }
    }
    if let Some(store) = each(&|m| Some((m.store? as f64, 1))) {
        rows.push(Row::mean(design, setting, "store", "B", &store));
    }
    rows
}

/// The size of rayon's global pool, on which engines with threads of their own run, if called outside a step.
pub fn threads() -> usize {
    rayon::current_num_threads()
}

/// Prints the rows of one setting.
pub fn report(design: &str, setting: &Setting, runs: &[Meter]) {
    rows(design, setting, runs).iter().for_each(Row::print);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::To;

    /// One batch in two rounds, and then one round for each signature. Party i sends 100 (i + 1) bytes a round.
    fn run(signatures: u64) -> Meter {
        let (mut meter, mut parties) = (Meter::new(3), [(); 3]);
        let step = |i: usize, _: &mut (), _: &[u8]| Ok::<_, ()>(vec![0; 100 * (i + 1)]);
        meter.begin(Phase::Offline);
        meter.round(&[0, 1, 2], &mut parties, To::All(&[0; 10]), step);
        meter.round(&[0, 1, 2], &mut parties, To::All(&[0; 10]), step);
        for _ in 0..signatures {
            meter.begin(Phase::Online);
            meter.round(&[0, 1], &mut parties, To::All(&[0; 4]), step);
            meter.attempts(4, 1);
            meter.signed();
        }
        meter
    }

    #[test]
    fn rows_follow_the_rules_of_counting() {
        let rows = rows("toy", &Setting::new(2, 3, 1), &[run(2), run(4)]);
        let get = |what: &str| rows.iter().find(|r| r.what == what).map(|r| (r.value, r.low, r.high, r.runs));
        assert_eq!(get("bytes-later"), Some((2000.0 / 6.0, 300.0, 400.0, 6)));
        assert_eq!(get("bytes-online"), Some((200.0, 200.0, 200.0, 6)));
        assert_eq!(get("bytes-offline"), Some((200.0, 150.0, 300.0, 6)));
        assert_eq!(get("bytes-first"), Some((600.0, 600.0, 600.0, 2)));
        assert_eq!(get("in-bytes-online"), Some((4.0, 4.0, 4.0, 6)));
        assert_eq!(get("coordinator-bytes-later"), Some((28.0, 23.0, 38.0, 6)));
        assert_eq!(get("rounds-online"), Some((1.0, 1.0, 1.0, 6)));
        assert_eq!(get("rounds-offline"), Some((2.0, 2.0, 2.0, 2)));
        assert_eq!(get("accept"), Some((0.25, 0.25, 0.25, 24)));
        assert!(get("wall").is_some() && get("cpu-party-online").is_some());
        assert!(get("bytes-keygen").is_none() && get("rounds-later").is_none() && get("store").is_none());
    }

    #[test]
    fn a_party_that_hosts_the_coordinator_bears_its_bytes_and_time_beside_a_twin() {
        let run = |meter: Meter| {
            let (mut meter, mut parties) = (meter, [(); 3]);
            let step = |i: usize, _: &mut (), _: &[u8]| Ok::<_, ()>(vec![0; [1000, 20, 30][i]]);
            meter.begin(Phase::Offline);
            meter.round(&[0, 1, 2], &mut parties, To::All(&[0; 100]), step);
            meter.begin(Phase::Online);
            meter.deliver(&[1], &mut parties, To::All(&[0; 7]), |_, _, _| Ok::<_, ()>(()));
            meter.coordinator(|| (0..1_000_000u64).map(std::hint::black_box).sum::<u64>());
            meter.signed();
            meter
        };
        let (hosted, apart) = (run(Meter::new(3).hosted_by(0)), run(Meter::new(3)));
        let (h, a) = (hosted.of(Phase::Online), apart.of(Phase::Online));
        assert!(h.coordinator_cpu > 0.0 && h.cpu[0] == h.coordinator_cpu && a.cpu[0] == 0.0);
        assert!(h.busy[0] == 1 && a.busy[0] == 0);
        let names =
            ["bytes-later", "bytes-online", "bytes-first", "in-bytes-later", "coordinator-bytes-later"];
        let values = |meter: Meter| {
            let rows = rows("toy", &Setting::new(2, 3, 1), &[meter]);
            names.map(|what| rows.iter().find(|r| r.what == what).unwrap().value)
        };
        assert_eq!(hosted.of(Phase::Offline).received, [50, 100, 100]);
        assert_eq!(values(hosted), [207.0, 7.0, 207.0, 107.0, 207.0]);
        assert_eq!(values(apart), [1000.0, 0.0, 1000.0, 107.0, 307.0]);
    }

    #[test]
    fn parties_that_take_turns_get_a_row_of_their_own() {
        let on_turn = |order: [usize; 2]| {
            let mut meter = Meter::new(2);
            meter.begin(Phase::Online);
            for id in order {
                meter.round(&[id], &mut [(), ()], To::All(b""), |_, _, _| Ok::<_, ()>(vec![0u8; 8]));
                meter.signed();
            }
            let rows = rows("x", &Setting::default(), &[meter]);
            rows.iter().find(|row| row.what == "bytes-online-on-turn").map(|row| row.value)
        };
        assert_eq!((on_turn([0, 0]), on_turn([0, 1])), (None, Some(8.0)));
    }

    #[test]
    fn each_cost_takes_its_own_divisor() {
        let mut meter = Meter::new(1);
        let rounds = |meter: &mut Meter, phase, count, bytes| {
            meter.begin(phase);
            for _ in 0..count {
                meter.round(&[0], &mut [()], To::All(&[]), |_, _, _| Ok::<_, ()>(vec![0; bytes]));
            }
        };
        rounds(&mut meter, Phase::Keygen, 3, 10);
        rounds(&mut meter, Phase::Keygen, 1, 10);
        meter.store(70);
        meter.store(50);
        // A session fails, the next signs once, and a third signs twice.
        rounds(&mut meter, Phase::Online, 2, 6);
        rounds(&mut meter, Phase::Online, 2, 6);
        meter.signed();
        rounds(&mut meter, Phase::Online, 1, 6);
        rounds(&mut meter, Phase::Online, 1, 6);
        meter.signed();
        meter.signed();
        rounds(&mut meter, Phase::Reshare, 5, 7);
        let rows = rows("toy", &Setting::default(), &[meter]);
        let get = |what: &str| rows.iter().find(|r| r.what == what).unwrap().value;
        assert_eq!([get("rounds-keygen"), get("bytes-keygen"), get("store")], [2.0, 20.0, 70.0]);
        assert_eq!([get("rounds-online"), get("bytes-online"), get("bytes-first")], [2.0, 12.0, 24.0]);
        assert_eq!([get("rounds-reshare"), get("bytes-reshare")], [5.0, 35.0]);
    }

    #[test]
    fn work_outside_a_phase_and_runs_without_signatures_are_refused() {
        let refused = |meter: Meter| {
            let call = std::panic::AssertUnwindSafe(|| rows("toy", &Setting::default(), &[meter]));
            std::panic::catch_unwind(call).is_err()
        };
        let mut early = Meter::new(1);
        early.local(&[0], &mut [()], |_, _| crate::vectors::digest(&[0; 100_000]));
        assert!(refused(early) && refused(run(0)) && !refused(run(1)));
        let (mut unasked, mut unheard) = (run(1), run(1));
        unasked.book(Phase::Reshare);
        unasked.unasked(0, 1);
        unheard.book(Phase::Reshare);
        unheard.unheard(1);
        assert!(refused(unasked) && refused(unheard));
    }

    #[test]
    fn the_mean_time_is_over_the_parties_that_worked() {
        let tally = |cpu: [f64; 3]| {
            let busy = cpu.map(|time| time as u64).to_vec();
            Tally { cpu: cpu.to_vec(), busy, ..Tally::default() }
        };
        assert_eq!(mean_time(&[&tally([1.0, 0.0, 2.0]), &tally([3.0, 0.0, 0.0])]), 3.0);
        assert_eq!(mean_time(&[&tally([0.0; 3])]), 0.0);
        // Party 0 is idle ahead and works online, party 1 is idle ahead and absent online.
        let mut meter = Meter::new(3);
        meter.begin(Phase::Offline);
        meter.local(&[0, 1, 2], &mut [1.0, 2.0, 9.0], |_, cpu| crate::meter::charge((*cpu, 0.0)));
        meter.idle(0);
        meter.idle(1);
        meter.begin(Phase::Online);
        meter.local(&[0, 2], &mut [4.0, 0.0, 2.0], |_, cpu| crate::meter::charge((*cpu, 0.0)));
        let (ahead, online) = (meter.of(Phase::Offline), meter.of(Phase::Online));
        let means = [mean_time(&[ahead]), mean_time(&[online]), mean_time(&[ahead, online])];
        assert_eq!(means.map(f64::round), [9.0, 3.0, 8.0]);
        // A party that is idle in one session, or in a refill, and works in another counts with all its time.
        let mut meter = Meter::new(3);
        for idle in [0, 1, 3] {
            meter.begin(Phase::Online);
            (0..3).filter(|&i| i == idle || i == 2).for_each(|i| meter.idle(i));
            meter.local(&[0, 1, 2], &mut [1.0, 3.0, 50.0], |_, cpu| crate::meter::charge((*cpu, 0.0)));
        }
        meter.restart(Phase::Offline);
        meter.book(Phase::Online);
        meter.idle(0);
        assert_eq!(mean_time(&[meter.of(Phase::Online)]).round(), 6.0);
        // Short calls count too.
        let mut meter = Meter::new(3);
        meter.local(&[0, 1, 2], &mut [1e-6, 1e-6, 30.0], |_, cpu| crate::meter::charge((*cpu, 0.0)));
        assert_eq!(mean_time(&[meter.of(Phase::Keygen)]).round(), 10.0);
    }

    #[test]
    fn the_tail_of_the_delay_is_taken_over_signatures() {
        let mut meter = Meter::new(1);
        for signature in 0..100 {
            meter.begin(Phase::Online);
            for _ in 0..if signature % 5 == 0 { 7 } else { 1 } {
                meter.round(&[0], &mut [()], To::All(&[]), |_, _, _| Ok::<_, ()>(Vec::new()));
            }
            meter.signed();
        }
        let all = rows("toy", &Setting::default(), &[meter]);
        let tail = all.iter().find(|r| r.what == "rounds-online-p90").unwrap();
        assert_eq!((tail.low, tail.value, tail.high, tail.runs), (1.0, 7.0, 7.0, 100));
        assert!(rows("toy", &Setting::default(), &[run(49)]).iter().all(|r| r.stat != "p90"));
    }

    #[test]
    fn a_row_is_one_line_of_json() {
        let setting = Setting::new(17, 25, 8).with("batch", 32).with_text("form", "packed");
        let row = Row::median("toy", &setting, "wall", &[(0.003, 1), (0.001, 1), (0.004, 2), (0.010, 2)]);
        assert_eq!(
            row.json(),
            "{\"design\":\"toy\",\"setting\":{\"t\":17,\"n\":25,\"f\":8,\"batch\":32,\"form\":\"packed\"},\
             \"what\":\"wall\",\"value\":2.5,\"unit\":\"ms\",\"stat\":\"median\",\"runs\":6,\"low\":1.75,\"high\":3.5}"
        );
        assert_eq!([number(1234567.8), number(0.000123456), number(12.0)], ["1234568", "0.00012346", "12"]);
    }

    #[test]
    fn arguments_select_cells() {
        let with =
            |args: &[&str]| select(&CELLS[1..], &args.iter().map(|a| a.to_string()).collect::<Vec<_>>());
        assert_eq!(with(&["--bench"]).len(), 4);
        assert_eq!(with(&["quick"]), [(3, 5)]);
        assert_eq!(with(&["quick", "17-of-25", "2-of-3"]), [(17, 25)]);
    }

    #[test]
    fn a_timed_call_reports_its_length() {
        let sleep = || std::thread::sleep(std::time::Duration::from_millis(6));
        let row = Row::time("toy", &Setting::default(), "verify-time", sleep);
        assert!(row.value >= 6.0 && row.value < 60.0 && row.low <= row.value && row.value <= row.high);
    }
}
