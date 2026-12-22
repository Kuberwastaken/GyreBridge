//! Files of test vectors.
//!
//! A file has one line `name = value` for each value, in the order in which the test forms them. Lines that
//! start with `#` are comments. With the environment variable `WRITE_VECTORS=1` a test writes its file anew.
use crate::{hex, unhex};
use shake::{ExtendableOutput, Shake256, Update, XofReader};
use std::path::{Path, PathBuf};

/// The first 32 bytes of SHAKE256 on the input, which pin a long value.
pub fn digest(bytes: &[u8]) -> [u8; 32] {
    let mut xof = Shake256::default();
    xof.update(bytes);
    let mut out = [0; 32];
    xof.finalize_xof().read(&mut out);
    out
}

/// Reads the pairs of name and value from a file that a test takes as input, such as published vectors.
pub fn read(path: impl AsRef<Path>) -> Vec<(String, String)> {
    let path = path.as_ref();
    let text =
        std::fs::read_to_string(path).unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display()));
    text.lines()
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(|line| {
            let (name, value) =
                line.split_once(" =").unwrap_or_else(|| panic!("no \" =\" in the line {line}"));
            (name.to_string(), value.trim().to_string())
        })
        .collect()
}

/// Holds the values that a test forms against a file. The test must end with [`Vectors::finish`].
pub struct Vectors {
    path: PathBuf,
    head: String,
    stored: Option<Vec<(String, String)>>,
    formed: Vec<(String, String)>,
    finished: bool,
}

impl Vectors {
    /// Opens a file. `head` is the comment that a newly written file starts with.
    pub fn open(path: impl AsRef<Path>, head: &str) -> Vectors {
        let write = std::env::var("WRITE_VECTORS").is_ok_and(|v| v == "1");
        Vectors::with_mode(path.as_ref(), head, write)
    }

    fn with_mode(path: &Path, head: &str, write: bool) -> Vectors {
        let stored = if write { None } else { Some(read(path)) };
        Vectors { path: path.into(), head: head.into(), stored, formed: Vec::new(), finished: false }
    }

    /// Checks the next line against a text.
    #[track_caller]
    pub fn text(&mut self, name: &str, value: &str) {
        assert!(
            !name.contains(" =") && !name.starts_with('#') && !(name.contains('\n') || value.contains('\n'))
        );
        if let Some(stored) = &self.stored {
            let file = self.path.display();
            let Some(line) = stored.get(self.formed.len()) else { panic!("{file} ends before {name}") };
            assert_eq!(line.0, name, "{file} names another value at this place");
            assert!(line.1 == value.trim(), "{file}: the value {name} differs");
        }
        self.formed.push((name.into(), value.trim().into()));
    }

    /// Checks the next line against bytes, written out.
    #[track_caller]
    pub fn bytes(&mut self, name: &str, value: &[u8]) {
        self.text(name, &hex(value));
    }

    /// Checks the next line against the digest of long bytes.
    #[track_caller]
    pub fn digest(&mut self, name: &str, value: &[u8]) {
        self.bytes(name, &digest(value));
    }

    /// The stored bytes under a name, or None while the file is written anew.
    pub fn stored(&self, name: &str) -> Option<Vec<u8>> {
        self.stored.as_ref()?.iter().find(|line| line.0 == name).map(|line| unhex(&line.1))
    }

    /// Checks that no line is left over, or writes the file.
    #[track_caller]
    pub fn finish(mut self) {
        self.finished = true;
        assert!(!self.formed.is_empty(), "the test formed no value");
        match &self.stored {
            Some(stored) => {
                assert_eq!(stored.len(), self.formed.len(), "{} has lines left over", self.path.display())
            }
            None => {
                let mut text: String = self.head.lines().map(|line| format!("# {line}\n")).collect();
                for (name, value) in &self.formed {
                    text += &format!("{name} = {value}\n");
                }
                std::fs::write(&self.path, text).expect("the file can be written");
            }
        }
    }
}

impl Drop for Vectors {
    fn drop(&mut self) {
        assert!(self.finished || std::thread::panicking(), "Vectors::finish was not called");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::panic::catch_unwind;

    fn run(path: &Path, write: bool, values: &[(&str, &[u8])]) {
        let mut vectors = Vectors::with_mode(path, "A file for a test.", write);
        for (name, value) in values {
            vectors.bytes(name, value);
        }
        vectors.finish();
    }

    #[test]
    fn a_file_passes_on_its_values_and_fails_on_each_difference() {
        let path = std::env::temp_dir().join(format!("harness-vectors-{}.txt", std::process::id()));
        run(&path, true, &[("a", &[1, 2]), ("b", &[])]);
        run(&path, false, &[("a", &[1, 2]), ("b", &[])]);
        let wrong: [&[(&str, &[u8])]; 5] = [
            &[("a", &[1, 3]), ("b", &[])],
            &[("c", &[1, 2]), ("b", &[])],
            &[("a", &[1, 2])],
            &[("a", &[1, 2]), ("b", &[]), ("c", &[])],
            &[],
        ];
        for values in wrong {
            assert!(catch_unwind(|| run(&path, false, values)).is_err());
        }
        assert!(catch_unwind(|| drop(Vectors::with_mode(&path, "", false))).is_err());
        let vectors = Vectors::with_mode(&path, "", false);
        assert_eq!(vectors.stored("a"), Some(vec![1, 2]));
        std::mem::forget(vectors);
        std::fs::remove_file(&path).unwrap();
    }

    #[test]
    fn the_digest_is_shake256() {
        assert_eq!(hex(&digest(b"")), "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f");
    }
}
