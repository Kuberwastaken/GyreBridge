//! Seeds for the calls that draw randomness. Each is marked secret for `ct.sh`; a seed for a public value goes
//! through `ct::open`.
use shake::{ExtendableOutput, Shake256, Update, XofReader};
use std::collections::BTreeMap;

use std::sync::{Mutex, OnceLock};

/// Fresh per-process randomness. Do not print the root or accept a replay seed.
pub(crate) fn root() -> &'static str {
    static ROOT: OnceLock<String> = OnceLock::new();
    ROOT.get_or_init(system::<32>)
}

/// Bytes from the operating system, as hexadecimal digits.
fn system<const N: usize>() -> String {
    let mut bytes = [0; N];
    getrandom::fill(&mut bytes).expect("the operating system gives random bytes");
    crate::hex(&bytes)
}

/// A path for a temporary folder. Its name is new also in a replay, which must not find the files of the first run.
pub fn folder(name: &str) -> std::path::PathBuf {
    std::env::temp_dir().join(format!("{name}-{}", system::<8>()))
}

/// The next fresh seed under a name.
fn next<const N: usize>(name: String) -> [u8; N] {
    static DRAWN: Mutex<BTreeMap<String, u64>> = Mutex::new(BTreeMap::new());
    let label = format!("\0fresh {}/{name}", root());
    let mut drawn = DRAWN.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    let count = drawn.entry(name).or_insert(0);
    *count += 1;
    fixed(&label, *count)
}

/// A new seed for demos and benchmarks. A replay gives these seeds in the order of the calls. All follow from one
/// text, which stays in memory, which the run prints and which `HARNESS_SEED` sets, so a host takes the system's
/// source instead.
pub fn fresh<const N: usize>() -> [u8; N] {
    next(String::new())
}

/// A seed that depends on the label and the index alone, so that a test can be replayed.
pub fn fixed<const N: usize>(label: &str, index: u64) -> [u8; N] {
    ct::wiped!(4096, {
        let mut xof = Shake256::default();
        xof.update(b"harness/seed");
        xof.update(&index.to_le_bytes());
        xof.update(label.as_bytes());
        let mut seed = [0; N];
        xof.finalize_xof().read(&mut seed);
        ct::secret(seed)
    })
}

/// A source of seeds for a whole run: fresh ones, or fixed ones under a label.
///
/// A call names its purpose, the party and a counter, so that parallel parties need no shared state.
#[derive(Clone, Copy)]
pub enum Seeds {
    /// Each seed is new, and follows from the same text as those of [fresh], so a host takes neither. A replay gives those of one purpose, party and counter in the order of the calls.
    Fresh,
    /// Each seed follows from this label and the arguments of the call.
    Fixed(&'static str),
    /// As fixed seeds, for the numbered repeat of a benchmark. Its bytes and rounds then repeat on any machine.
    Run(u64),
}

impl Seeds {
    /// The seed for one purpose, party and counter. Fixed seeds repeat when all three repeat.
    pub fn get<const N: usize>(self, purpose: &str, party: usize, counter: u64) -> [u8; N] {
        match self {
            Seeds::Fresh => next(format!("{purpose}/{party}/{counter}")),
            Seeds::Fixed(label) => fixed(&format!("{label}/{purpose}/{party}"), counter),
            Seeds::Run(run) => fixed(&format!("\0run {run}/{purpose}/{party}"), counter),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixed_seeds_repeat_and_follow_each_argument() {
        let seed: [u8; 32] = fixed("a", 0);
        assert_eq!(seed, fixed("a", 0));
        assert_ne!(seed, fixed("b", 0));
        assert_ne!(seed, fixed("a", 1));
        let of = |purpose, party, counter| Seeds::Fixed("run").get::<32>(purpose, party, counter);
        assert_eq!(of("x", 1, 2), of("x", 1, 2));
        assert!(
            of("x", 1, 2) != of("y", 1, 2)
                && of("x", 1, 2) != of("x", 2, 2)
                && of("x", 1, 2) != of("x", 1, 3)
        );
    }

    #[test]
    fn runs_have_seeds_of_their_own() {
        let of = |run| Seeds::Run(run).get::<32>("x", 0, 0);
        assert!(of(0) == of(0) && of(0) != of(1) && of(0) != Seeds::Fixed("run 0").get("x", 0, 0));
    }

    /// The test runs itself in further processes, which draw and panic. In the replay the parties draw in another order.
    #[test]
    fn a_panic_prints_what_replays_the_fresh_seeds() {
        if let Ok(first) = std::env::var("FAILING_RUN") {
            let draw = |party| [0, 0, 1].map(|counter| Seeds::Fresh.get::<8>("x", party, counter));
            let mut both = [0, 1].map(|i| (i ^ first.len(), draw(i ^ first.len())));
            both.sort();
            panic!("drawn {both:?} {:?}", [fresh::<8>(), fresh()]);
        }
        let run = |first, seed: Option<&str>| {
            let mut child = std::process::Command::new(std::env::current_exe().unwrap());
            child.arg("a_panic_prints").env("FAILING_RUN", first);
            child.env_remove("HARNESS_SEED").env_remove("RUST_TEST_NOCAPTURE");
            let out = child.envs(seed.map(|x| ("HARNESS_SEED", x))).output().unwrap();
            // The runner shows captured text on standard output, and the seed must pass the capture.
            let after = |text: Vec<u8>, word| {
                let text = String::from_utf8(text).unwrap();
                text.lines().find_map(|l| l.strip_prefix(word)).expect(word).to_string()
            };
            (after(out.stdout, "drawn "), after(out.stderr, "HARNESS_SEED=")[..64].to_string())
        };
        let (first, other) = (run("", None), run("", None));
        assert!(first.0 != other.0 && first.1 != other.1);
        assert_eq!(run("1", Some(&first.1)), first);
    }

    #[test]
    fn a_first_draw_while_a_thread_unwinds_prints_it_too() {
        struct Draw;
        impl Drop for Draw {
            fn drop(&mut self) {
                fresh::<8>();
            }
        }
        if std::env::var_os("UNWINDING_RUN").is_some() {
            let _draw = Draw;
            panic!();
        }
        let mut child = std::process::Command::new(std::env::current_exe().unwrap());
        let out =
            child.arg("a_first_draw").env("UNWINDING_RUN", "").env("HARNESS_SEED", "x").output().unwrap();
        assert!(String::from_utf8(out.stderr).unwrap().contains("HARNESS_SEED=x "));
    }

    /// The lines on the seed from a further process, which draws and then panics or exits with no panic.
    fn printed(end: &str, seed: &str) -> Vec<String> {
        let mut child = std::process::Command::new(std::env::current_exe().unwrap());
        let out =
            child.arg("each_end_of_a_run").env("ENDING_RUN", end).env("HARNESS_SEED", seed).output().unwrap();
        assert!(!out.status.success());
        let text = String::from_utf8(out.stderr).unwrap();
        text.lines().filter(|line| line.starts_with("HARNESS_SEED=")).map(String::from).collect()
    }

    #[test]
    fn each_end_of_a_run_shows_the_text() {
        if let Ok(end) = std::env::var("ENDING_RUN") {
            fresh::<8>();
            assert!(end == "exit");
            std::process::exit(3);
        }
        assert_eq!((printed("exit", "x").len(), printed("panic", "x").len()), (1, 2));
    }

    #[test]
    fn an_empty_text_counts_as_none() {
        assert_ne!(printed("panic", ""), printed("panic", ""));
    }

    #[test]
    fn fresh_seeds_differ() {
        assert_ne!(fresh::<32>(), fresh::<32>());
        assert_ne!(Seeds::Fresh.get::<32>("x", 0, 0), Seeds::Fresh.get::<32>("x", 0, 0));
        let names = [("apart", 0, 0), ("aside", 0, 0), ("apart", 1, 0), ("apart", 0, 1)];
        let firsts = names.map(|(purpose, party, counter)| Seeds::Fresh.get::<32>(purpose, party, counter));
        assert_eq!(std::collections::BTreeSet::from(firsts).len(), 4);
        assert_ne!(folder("x"), folder("x"));
    }
}
