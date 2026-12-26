//! Building a large result where the caller receives it.

#![cfg(any(
    target_arch = "x86_64",
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "x86",
    all(target_arch = "powerpc64", target_endian = "little"),
    target_arch = "riscv64"
))]

use core::mem::MaybeUninit;

/// `init()` after `fill` has written its result to it, or `fill`'s error.
///
/// A function that builds a key of several kilobytes in a local variable and
/// returns `Ok(key)` builds it on its own stack, and then copies it to its
/// caller: that takes a few percent of ML-KEM's key generation, and leaves a
/// copy of the secret key on the stack, where nothing wipes it. Here the
/// value is written once, by a function that is not inlined, through a
/// pointer that the compiler makes the one to the caller's memory (an
/// optimization, which nothing here relies on).
pub(crate) fn try_in_place<T, E>(
    init: impl FnOnce() -> T,
    fill: impl FnOnce(&mut T) -> Result<(), E>,
) -> Result<T, E> {
    let mut out = MaybeUninit::uninit();
    write(&mut out, init, fill);
    // SAFETY: `write` initializes `out`.
    unsafe { out.assume_init() }
}

/// `try_in_place`, to `out`, which it initializes.
#[inline(never)]
fn write<T, E>(
    out: &mut MaybeUninit<Result<T, E>>,
    init: impl FnOnce() -> T,
    fill: impl FnOnce(&mut T) -> Result<(), E>,
) {
    let out = out.write(Ok(init()));
    if let Err(e) = out.as_mut().map_or(Ok(()), fill) {
        *out = Err(e);
    }
}

#[cfg(test)]
mod tests {
    use super::try_in_place;

    #[test]
    fn value_or_error() {
        let fill = |x: &mut [u8; 4096]| {
            x[4095] = 7;
            Ok::<_, u8>(())
        };
        let value = try_in_place(|| [1; 4096], fill).unwrap();
        assert_eq!((value[0], value[4094], value[4095]), (1, 1, 7));
        assert_eq!(try_in_place(|| [1u8; 4096], |_| Err(3)), Err(3));
    }
}
