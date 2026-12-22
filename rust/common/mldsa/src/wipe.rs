//! Clearing of secrets, as a best effort: it cannot reach registers or copies that the caller makes.
use crate::encode::SecretParts;
use crate::keccak::{Stream, Xof};
use zeroize::Zeroize;

/// A guard that overwrites N bytes of the stack below the caller's frame when it is dropped, as zeroize's
/// zeroize_stack does. A caller makes one and then does its secret work in calls that are not inlined.
pub struct StackWipe<const N: usize>;

impl<const N: usize> Drop for StackWipe<N> {
    #[inline(never)]
    fn drop(&mut self) {
        core::hint::black_box(&mut [0u8; N]);
    }
}

impl Drop for Xof {
    fn drop(&mut self) {
        self.clear();
    }
}

impl Drop for Stream {
    fn drop(&mut self) {
        self.clear();
    }
}

impl Drop for SecretParts {
    fn drop(&mut self) {
        self.key.zeroize();
        self.s1.zeroize();
        self.s2.zeroize();
        self.t0.zeroize();
    }
}
