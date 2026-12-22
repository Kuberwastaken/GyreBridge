//! Turns on the barrier on masks where loops may not be vectorized, since the compiler can then form branches from
//! masks: at levels 1, s and z, and under flags that can turn the vectorizers off. Flags can override the level of
//! Cargo's profile, so both are read.

/// Words of flags that can turn the vectorizers off. The first names a file of flags.
const WORDS: [&str; 9] =
    ["@", "vector", "passes", "instrument", "profile", "sanitiz", "soft-float", "lto", "mllvm"];

/// The arguments to LLVM that .cargo/config.toml holds. Each other one asks for the barrier.
const KNOWN: [&str; 3] = ["-x86-cmov-converter=false", "-disable-cgp", "-aarch64-select-opt=false"];

/// Whether the profile's level or one of the flags, which Cargo joins by the byte 0x1f, asks for the barrier. The rule
/// errs toward the barrier, since one too many costs time alone.
pub fn barrier(level: &str, flags: &str) -> bool {
    let low = |level: &str| matches!(level, "1" | "s" | "z");
    let asks = |flag: &str| {
        let flag = flag.replace('_', "-");
        let named = flag.rsplit_once("opt-level=").is_some_and(|(_, level)| low(level));
        let after = |name: &str| flag.split_once(name).map_or("", |(_, value)| value);
        let unknown = after("llvm-args=").split_whitespace().any(|argument| !KNOWN.contains(&argument));
        let taken_away = after("target-feature=").split(',').any(|feature| feature.starts_with('-'));
        // Of the unstable flags, only that of the translation to Lean passes. Short flags can stand in one word.
        let short = flag.strip_prefix('-').map_or("", |rest| rest.trim_start_matches(['g', 'O', 'v']));
        let unstable = short.starts_with('Z') && flag != "-Zmir-opt-level=0";
        named || unknown || taken_away || unstable || WORDS.iter().any(|word| flag.contains(word))
    };
    low(level) || flags.split('\x1f').any(asks)
}

/// Cargo runs this again when the flags change.
pub fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rustc-check-cfg=cfg(barrier)");
    let read = |name| std::env::var_os(name).unwrap_or_default().to_string_lossy().into_owned();
    if barrier(&read("OPT_LEVEL"), &read("CARGO_ENCODED_RUSTFLAGS")) {
        println!("cargo::rustc-cfg=barrier");
    }
}
