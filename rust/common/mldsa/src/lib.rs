//! ML-DSA (FIPS 204) for the three parameter sets, with the parts that a threshold signer needs laid open: the ring,
//! the samplers, rounding and hints, the encodings, the hashes, and the assembly of a signature from a public response.
//!
//! The crate has no unsafe code and allocates nothing. Messages are whole bytes. A vector of ring elements is
//! a slice that holds at least k or l of them. A shorter one makes assemble and assemble_for give false, and
//! can make any other call panic. Bytes of keys and signatures are tested for length by the calls that give a
//! bool or an Option. Algorithm numbers are those of FIPS 204.
#![no_std]
#![forbid(unsafe_code)]
// A remainder is written with %, the form that translates to Lean.
#![allow(clippy::manual_is_multiple_of)]

pub mod encode;
pub mod hash;
pub mod keccak;
pub mod listed;
pub mod params;
pub mod ring;
pub mod round;
pub mod sample;
pub mod sign;
pub mod verify;
pub mod wipe;

pub use keccak::{Stream, Xof};
pub use params::{MAX_K, MAX_L, Params, Set};
pub use ring::{Matrix, Poly, Q, SignedPoly};
pub use round::Hint;
pub use sign::{SigningKey, keygen, sign};
pub use verify::{PublicKey, verify, verify_hashed, verify_internal};
