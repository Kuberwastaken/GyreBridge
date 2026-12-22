//! Marks for the check that no branch or memory address depends on a secret.
//!
//! A protocol calls [open] or [open_slice] wherever its specification makes a value public that was computed
//! from a secret. In an ordinary build these calls do nothing. In a build with `--cfg valgrind`, which
//! `ct.sh` makes, seeds are marked as undefined memory for Valgrind's Memcheck, and these calls mark values as
//! defined again. Memcheck then reports each branch and each address that depends on an unopened secret. With
//! `--cfg adapter` as well, they pass the values to `ct_public` of the tests in tools/ct.
//!
//! [wiped] clears the stack that a call has used.
#![no_std]
#![cfg_attr(not(valgrind), forbid(unsafe_code))]

/// Declares a value public, and returns it.
#[inline(always)]
pub fn open<T: Copy>(value: T) -> T {
    #[cfg(valgrind)]
    let value = memcheck::through_memory(memcheck::DEFINED, value);
    value
}

/// Declares the values of a slice public.
#[inline(always)]
pub fn open_slice<T: Copy>(values: &[T]) {
    #[cfg(valgrind)]
    memcheck::mark(memcheck::DEFINED, values.as_ptr().cast(), size_of_val(values));
    let _ = values;
}

/// Declares a value secret, and returns it. Tests call this on seeds and on keys that they make themselves.
#[inline(always)]
pub fn secret<T: Copy>(value: T) -> T {
    #[cfg(valgrind)]
    let value = memcheck::through_memory(memcheck::UNDEFINED, value);
    value
}

/// `wiped!(N, { body })` is the whole body of a call that handles secrets. The body runs in frames below the call,
/// and N bytes of them are overwritten when it ends. Arguments and results by value stay in the caller's frames.
/// The macro returns and the form for Lean does not, so it must be the whole body, which check.sh tests.
#[cfg(not(lean))]
#[macro_export]
macro_rules! wiped {
    ($depth:expr, $body:block) => {
        return $crate::wiping::<{ $depth }, _>(move || $body)
    };
}

/// The translation to Lean reads the body alone.
#[cfg(lean)]
#[macro_export]
macro_rules! wiped {
    ($depth:expr, $body:block) => {
        $body
    };
}

/// Runs a step in frames of its own, and then overwrites N bytes of them, as a best effort.
#[cfg(not(lean))]
#[inline(always)]
pub fn wiping<const N: usize, T>(step: impl FnOnce() -> T) -> T {
    struct Wipe<const N: usize>;
    impl<const N: usize> Drop for Wipe<N> {
        #[inline(never)]
        fn drop(&mut self) {
            core::hint::black_box(&mut [0u8; N]);
        }
    }
    #[inline(never)]
    fn below<T>(step: impl FnOnce() -> T) -> T {
        step()
    }
    let _wipe = Wipe::<N>;
    below(step)
}

/// Runs a step of a party or of the coordinator. In the build for `ct.sh` it also counts the secret bytes that the
/// step leaves on the stack below the caller, in whole words of 8, and in registers, and prints them under the step's
/// two numbers. The harness calls this.
#[inline(always)]
pub fn watch_stack<T>(name: (usize, usize), step: impl FnOnce() -> T) -> T {
    #[cfg(valgrind)]
    return memcheck::watch_stack(name, step);
    #[cfg(not(valgrind))]
    {
        let _ = name;
        step()
    }
}

#[cfg(valgrind)]
#[allow(unsafe_code)]
#[cfg_attr(adapter, allow(dead_code))]
mod memcheck {
    /// The numbers of four client requests in Valgrind's memcheck.h.
    pub const UNDEFINED: usize = 0x4d43_0001;
    pub const DEFINED: usize = 0x4d43_0002;
    const CHECK_DEFINED: usize = 0x4d43_0005;
    const READ_MARKS: usize = 0x4d43_0008;

    /// Marks a range of memory. Before a secret is opened, Memcheck notes the place, so that a reader can list them.
    #[inline(always)]
    pub fn mark(request: usize, start: *const u8, len: usize) {
        if request == DEFINED {
            // SAFETY: the range is a live value. A tool may write the bytes of an earlier run over it.
            #[cfg(adapter)]
            return unsafe { ct_public(start, len) };
            #[cfg(not(adapter))]
            send(CHECK_DEFINED, start as usize, len, 0);
        }
        send(request, start as usize, len, 0);
    }

    #[cfg(adapter)]
    unsafe extern "C" {
        fn ct_public(start: *const u8, len: usize);
    }

    /// Sends a client request. Outside Valgrind the instructions change nothing.
    #[inline(always)]
    fn send(request: usize, first: usize, second: usize, third: usize) -> usize {
        let (arguments, mut answer) = ([request, first, second, third, 0, 0], 0usize);
        // SAFETY: four rotations by 128 bits in all leave their register as it was, and so does the last instruction.
        // Valgrind reads the six words and changes only its own record, or the buffer that READ_MARKS names.
        unsafe {
            #[cfg(target_arch = "aarch64")]
            core::arch::asm!(
                "ror x12, x12, #3", "ror x12, x12, #13", "ror x12, x12, #51", "ror x12, x12, #61", "orr x10, x10, x10",
                in("x4") arguments.as_ptr(),
                inout("x3") answer,
                options(nostack),
            );
            #[cfg(target_arch = "x86_64")]
            core::arch::asm!(
                "rol rdi, 3", "rol rdi, 13", "rol rdi, 61", "rol rdi, 51", "xchg rbx, rbx",
                in("rax") arguments.as_ptr(),
                inout("rdx") answer,
                options(nostack),
            );
        }
        answer
    }

    /// Marks a copy in memory and reads it back, so that no unmarked copy in a register is used afterwards.
    #[inline(always)]
    pub fn through_memory<T: Copy>(request: usize, mut value: T) -> T {
        let place = &raw mut value;
        mark(request, place.cast(), size_of::<T>());
        // SAFETY: place points to a live local value.
        unsafe { place.read_volatile() }
    }

    /// The depth of stack that is read after a step.
    const DEPTH: usize = 2 << 20;

    #[inline(always)]
    fn stack_pointer() -> usize {
        let sp;
        // SAFETY: it copies a register.
        unsafe {
            #[cfg(target_arch = "aarch64")]
            core::arch::asm!("mov {}, sp", out(reg) sp, options(nomem, nostack));
            #[cfg(target_arch = "x86_64")]
            core::arch::asm!("mov {}, rsp", out(reg) sp, options(nomem, nostack));
        }
        sp
    }

    /// The stack of the main thread counts as written from the start, for a Valgrind that does not track stacks.
    #[cfg(not(adapter))]
    #[used]
    #[unsafe(link_section = ".init_array")]
    static START: extern "C" fn() = {
        extern "C" fn start() {
            send(DEFINED, stack_pointer() - (60 << 20), (60 << 20) + 4096, 0);
            let (top, mut mark) = (stack_pointer(), 0u8);
            below(|| core::hint::black_box([0u8; 4096]).len());
            if send(READ_MARKS, top - 2048, &raw mut mark as usize, 1) == 1 {
                std::eprintln!("stacks are kept");
            }
        }
        start
    };

    #[inline(never)]
    fn below<T>(step: impl FnOnce() -> T) -> T {
        step()
    }

    /// The thread must have this depth of stack left, as the threads of the harness have.
    #[inline(never)]
    pub fn watch_stack<T>(name: (usize, usize), step: impl FnOnce() -> T) -> T {
        let (layout, top) = (Layout::new::<[u64; DEPTH / 8]>(), stack_pointer());
        // SAFETY: the block is read as the words that were allocated, and freed once.
        let marks = unsafe { System.alloc_zeroed(layout) }.cast::<[u64; DEPTH / 8]>();
        send(DEFINED, top - DEPTH, DEPTH, 0);
        let (value, general, vector) = watch_registers(step);
        send(READ_MARKS, top - DEPTH, marks as usize, DEPTH);
        let words = unsafe { &*marks };
        if let Some(first) = words.iter().position(|&word| word != 0) {
            let count = words.iter().filter(|&&word| word != 0).count();
            std::eprintln!("stack {} {} {} {}", name.0, name.1, 8 * count, DEPTH - 8 * first);
        }
        if general + vector > 0 {
            std::eprintln!("registers {} {} {general} {vector}", name.0, name.1);
        }
        unsafe { System.dealloc(marks.cast(), layout) };
        value
    }

    /// Room for the registers that a call may change: general ones and the flags, and then the vector registers.
    const GENERAL: usize = 160;
    const REGISTERS: usize = GENERAL + 512;

    /// Runs a step on registers that hold zeros, and counts the secret bytes that it leaves in them.
    #[inline(always)]
    fn watch_registers<T, F: FnOnce() -> T>(step: F) -> (T, usize, usize) {
        extern "C" fn enter<T, F: FnOnce() -> T>(step: *mut F, value: *mut T) {
            // SAFETY: the caller gives up the step, and has room for the value.
            unsafe { value.write(step.read()()) }
        }
        let (mut step, mut value) = (ManuallyDrop::new(step), MaybeUninit::<T>::uninit());
        let (mut saved, mut marks) = ([0u8; REGISTERS], [0u8; REGISTERS]);
        // SAFETY: the code loads zeros, calls enter and stores each register within saved.
        unsafe {
            #[cfg(target_arch = "x86_64")]
            core::arch::asm!(
                "vzeroall", ".irp r, rax, rcx, rdx, r8, r9, r10, r11", r"mov \r, [r12]", ".endr",
                "call r13",
                ".set at, 0", ".irp r, rax, rcx, rdx, rsi, rdi, r8, r9, r10, r11", r"mov [r12 + at], \r", ".set at, at + 8",
                ".endr", "pushfq", "pop qword ptr [r12 + at]",
                ".irp r, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15", r"vmovdqu [r12 + 160 + 32 * \r], ymm\r", ".endr",
                in("rdi") &raw mut step, in("rsi") value.as_mut_ptr(), in("r12") saved.as_mut_ptr(),
                in("r13") enter::<T, F> as extern "C" fn(_, _), clobber_abi("C"),
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::asm!(
                ".irp r, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18", r"mov x\r, xzr", ".endr",
                ".irp r, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31",
                r"movi v\r\().16b, 0", ".endr",
                "blr x21",
                ".irp r, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18", r"str x\r, [x20, 8 * \r]", ".endr",
                "mrs x0, nzcv", "str x0, [x20, 152]",
                ".irp r, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31",
                r"str q\r, [x20, 160 + 16 * \r]", ".endr",
                in("x0") &raw mut step, in("x1") value.as_mut_ptr(), in("x20") saved.as_mut_ptr(),
                in("x21") enter::<T, F> as extern "C" fn(_, _), clobber_abi("C"),
            );
        }
        send(READ_MARKS, saved.as_ptr() as usize, marks.as_mut_ptr() as usize, REGISTERS);
        send(DEFINED, saved.as_ptr() as usize, REGISTERS, 0);
        let count = |marks: &[u8]| marks.iter().filter(|&&mark| mark != 0).count();
        // SAFETY: enter has written the value.
        (unsafe { value.assume_init() }, count(&marks[..GENERAL]), count(&marks[GENERAL..]))
    }

    extern crate std;
    use core::mem::{ManuallyDrop, MaybeUninit};
    use std::alloc::{GlobalAlloc, Layout, System};

    /// An allocator that hands out zeros, so that only secrets are undefined in a block, and that has Memcheck note
    /// each block in which 8 secret bytes are left when it is freed. A vector that grows frees its old block.
    struct Freed;

    #[cfg_attr(not(adapter), global_allocator)]
    static FREED: Freed = Freed;

    std::thread_local! {
        /// Room for the marks of a block. On the stack it would cover what a step has left there.
        static MARKS: core::cell::UnsafeCell<[u8; 512]> = const { core::cell::UnsafeCell::new([0; 512]) };
    }

    /// Memcheck keeps one report for each chain of four calls, so a later block would hide behind the first. The bits
    /// of a number pick one of many copies of the request, and each copy counts as another call.
    macro_rules! note {
        ($at:expr, $pick:expr, $copy:expr;) => {
            send(CHECK_DEFINED, $at, 1, $copy)
        };
        ($at:expr, $pick:expr, $copy:expr; $bit:literal $($rest:literal)*) => {
            if $pick & $bit == 0 { note!($at, $pick, $copy; $($rest)*) } else { note!($at, $pick, $copy + $bit; $($rest)*) }
        };
    }

    // SAFETY: each call goes to the system's allocator with the same arguments, and marks fits each request.
    unsafe impl GlobalAlloc for Freed {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            unsafe { System.alloc_zeroed(layout) }
        }

        #[inline(always)]
        unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
            let (marks, mut count) = (MARKS.with(|marks| marks.get().cast::<u8>()), 0);
            for from in (0..layout.size()).step_by(512) {
                let len = (layout.size() - from).min(512);
                send(READ_MARKS, block as usize + from, marks as usize, len);
                for i in 0..len {
                    count += (unsafe { marks.add(i).read_volatile() } != 0) as usize;
                    if count == 8 {
                        // Blocks of other sizes and calls at other depths of the stack mostly take other copies.
                        let pick = (layout.size() + 11 * (stack_pointer() >> 4)) % 197;
                        note!(block as usize + from + i, pick, 0; 1 2 4 8 16 32 64 128);
                        return unsafe { System.dealloc(block, layout) };
                    }
                }
            }
            unsafe { System.dealloc(block, layout) }
        }
    }
}
