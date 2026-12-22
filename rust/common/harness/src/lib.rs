//! What tests, demos and benchmarks share: public ML-DSA verifiers, a meter that carries messages between
//! parties and a coordinator and counts their cost, benchmark rows, seeds and vector files.
//!
//! No library of a design depends on this crate. `examples/list.rs` shows verifiers, meter, rows and seeds.
#![deny(unsafe_code)]

pub mod bench;
pub mod hostile;
pub mod meter;
pub mod seed;
pub mod stock;
pub mod vectors;

pub use bench::{Row, Setting};
pub use meter::{Hop, Meter, Phase, Silence, To};
pub use vectors::Vectors;

/// Writes bytes as lower-case hexadecimal digits.
pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Reads hexadecimal digits. It panics on any other input.
pub fn unhex(text: &str) -> Vec<u8> {
    assert!(
        text.len().is_multiple_of(2) && text.bytes().all(|b| b.is_ascii_hexdigit()),
        "not a string of hexadecimal pairs"
    );
    (0..text.len() / 2)
        .map(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).expect("a hexadecimal digit"))
        .collect()
}
