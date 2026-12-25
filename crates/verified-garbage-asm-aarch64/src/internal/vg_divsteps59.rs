// bench only: hand-written UNVERIFIED prototype (proto/aarch64-inv), never a PR.
//! The internal function `vg_divsteps59` for `aarch64`, whose text is in
//! `assembly/internal/vg_divsteps59.s`.
#![allow(dead_code)]

/// An internal function of the verified functions of this crate (`VG.Rust.Internal`): code that they call, which is not itself an artifact. It has no contract of its own: the proof of each function that calls it covers its code, which the model runs for the call (`Code.call`), and the emitter checks that every call of it is of this code.
///
/// # Safety
///
/// * Only the verified functions of this crate may call it, as their code does: it is not visible outside the crate.
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_divsteps59() {
    core::arch::naked_asm!(
        r"movz x13, #0x4000, lsl #16
movk x13, #0x2000, lsl #32
movk x13, #0x2000, lsl #48
movz x17, #0x4000
sub x1, x1, #1
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4000
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x8, x8, x13
add x10, x10, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x9, x10, #47
sub x9, x9, x17
ubfx x10, x10, #31, #16
sub x10, x10, x17
mul x12, x2, x8
madd x12, x3, x11, x12
mul x16, x2, x10
madd x16, x3, x9, x16
lsr x2, x12, #15
lsr x3, x16, #15
mov x4, x8
mov x5, x11
mov x6, x10
mov x7, x9
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4000
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x8, x8, x13
add x10, x10, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x9, x10, #47
sub x9, x9, x17
ubfx x10, x10, #31, #16
sub x10, x10, x17
mul x12, x2, x8
madd x12, x3, x11, x12
mul x16, x2, x10
madd x16, x3, x9, x16
lsr x2, x12, #15
lsr x3, x16, #15
mul x12, x8, x4
madd x12, x11, x6, x12
mul x16, x10, x4
madd x6, x9, x6, x16
mov x4, x12
mul x12, x8, x5
madd x12, x11, x7, x12
mul x16, x10, x5
madd x7, x9, x7, x16
mov x5, x12
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4000
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x8, x8, x13
add x10, x10, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x9, x10, #47
sub x9, x9, x17
ubfx x10, x10, #31, #16
sub x10, x10, x17
mul x12, x2, x8
madd x12, x3, x11, x12
mul x16, x2, x10
madd x16, x3, x9, x16
lsr x2, x12, #15
lsr x3, x16, #15
mul x12, x8, x4
madd x12, x11, x6, x12
mul x16, x10, x4
madd x6, x9, x6, x16
mov x4, x12
mul x12, x8, x5
madd x12, x11, x7, x12
mul x16, x10, x5
madd x7, x9, x7, x16
mov x5, x12
and x8, x2, #0x7fff
and x9, x3, #0x7fff
orr x8, x8, #0x80000000
orr x9, x9, #0x800000000000
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x4
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x8
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x10
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x20
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x40
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x80
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x100
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x200
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x400
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x800
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x10, x9, x8
sub x11, x9, x8
tst x9, #0x1000
csel x10, x10, x9, ne
ccmp x1, #0, #8, ne
csel x10, x11, x10, ge
add x16, x9, x9
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x9, x10, x8
sub x11, x10, x8
tst x10, #0x2000
csel x9, x9, x10, ne
ccmp x1, #0, #8, ne
csel x9, x11, x9, ge
add x16, x10, x10
add x8, x8, x8
csel x8, x16, x8, ge
add x12, x1, #2
csneg x1, x12, x1, lt
add x8, x8, x13
add x9, x9, x13
lsr x11, x8, #47
sub x11, x11, x17
ubfx x8, x8, #31, #16
sub x8, x8, x17
lsr x10, x9, #47
sub x10, x10, x17
ubfx x9, x9, #31, #16
sub x9, x9, x17
mul x12, x8, x4
madd x12, x11, x6, x12
mul x16, x9, x4
madd x6, x10, x6, x16
mov x4, x12
mul x12, x8, x5
madd x12, x11, x7, x12
mul x16, x9, x5
madd x7, x10, x7, x16
mov x5, x12
add x1, x1, #1
ret
.p2align 6",
    )
}
