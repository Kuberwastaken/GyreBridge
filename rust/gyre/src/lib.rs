//! Gyre: robust threshold signing for ML-DSA-65 with public rejection.
//!
//! A host needs the items that this page lists. The modules are open for tests and proofs, and their calls are safe
//! only in the order in which [Member] makes them. In the code, session is the batch's identifier, view is its
//! transcript hash, a link seed is the stored seed of a record, and Links holds the keys of a batch's pairs.
#![no_std]
#![forbid(unsafe_code)]
// A remainder is written with %, the form that translates to Lean.
#![allow(clippy::manual_is_multiple_of)]

extern crate alloc;

pub mod band;
pub mod check;
pub mod circuit;
pub mod conduct;
pub mod coordinator;
pub mod deal;
pub mod ext;
pub mod extension;
pub mod field;
pub mod finish;
pub mod hash;
pub mod links;
pub mod member;
pub mod message;
pub mod newcomer;
pub mod online;
pub mod poly;
pub mod task;
pub mod transport;
pub mod wire;
pub mod work;

pub use circuit::Form;
pub use coordinator::{Book, Coordinator, Event};
pub use member::Member;
pub use newcomer::{may_erase, may_erase_abandoned, moved, receive};
pub use online::{approval, request};
pub use task::{Committee, Held, Identity, Kind, Share, Sharing, Task, certified};
pub use transport::link_record;
