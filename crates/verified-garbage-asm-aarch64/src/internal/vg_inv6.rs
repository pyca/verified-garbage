// bench only: hand-written UNVERIFIED prototype (proto/aarch64-inv), never a PR.
//! The internal function `vg_inv6` for `aarch64`, whose text is in
//! `assembly/internal/vg_inv6.s`.
#![allow(dead_code)]

/// An internal function of the verified functions of this crate (`VG.Rust.Internal`): code that they call, which is not itself an artifact. It has no contract of its own: the proof of each function that calls it covers its code, which the model runs for the call (`Code.call`), and the emitter checks that every call of it is of this code.
///
/// # Safety
///
/// * Only the verified functions of this crate may call it, as their code does: it is not visible outside the crate.
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_inv6() {
    core::arch::naked_asm!(
        r"stp x29, x30, [sp, #-16]!
mov x29, sp
str x19, [x0, #3656]
str x20, [x0, #3664]
str x21, [x0, #3672]
str x22, [x0, #3680]
str x23, [x0, #3688]
str x24, [x0, #3696]
str x25, [x0, #3704]
str x26, [x0, #3712]
str x27, [x0, #3720]
str x28, [x0, #3728]
mov x25, x0
movz x28, #6
30:
ldr x2, [x25, #3816]
str x2, [x25, #3384]
ldr x2, [x25, #3864]
str x2, [x25, #3448]
str xzr, [x25, #3512]
ldr x2, [x25, #3912]
str x2, [x25, #3576]
add x25, x25, #8
sub x28, x28, #1
cbnz x28, 30b
str xzr, [x25, #3384]
str xzr, [x25, #3448]
str xzr, [x25, #3512]
str xzr, [x25, #3576]
movz x1, #1
str x1, [x0, #3640]
movz x1, #15
str x1, [x0, #3648]
31:
ldr x1, [x0, #3640]
ldr x2, [x0, #3384]
ldr x3, [x0, #3448]
bl {vg_divsteps59}
str x1, [x0, #3640]
asr x9, x4, #63
asr x10, x5, #63
asr x11, x6, #63
asr x12, x7, #63
ldr x2, [x0, #3512]
ldr x3, [x0, #3576]
ldr x13, [x0, #3960]
mul x1, x4, x2
madd x1, x5, x3, x1
mul x27, x6, x2
madd x27, x7, x3, x27
mul x14, x27, x13
mul x13, x1, x13
movz x15, #0
movz x16, #0
movz x19, #0
movz x20, #0
movz x21, #0
movz x22, #0
mov x25, x0
movz x30, #6
32:
ldr x2, [x25, #3384]
ldr x3, [x25, #3448]
mul x1, x4, x2
umulh x17, x4, x2
and x28, x2, x9
sub x17, x17, x28
mul x26, x5, x3
umulh x27, x5, x3
and x28, x3, x10
sub x27, x27, x28
adds x1, x1, x26
adc x17, x17, x27
asr x28, x19, #63
adds x1, x1, x19
adc x19, x17, x28
extr x28, x1, x23, #59
str x28, [x25, #3376]
mov x23, x1
mul x1, x6, x2
umulh x17, x6, x2
and x28, x2, x11
sub x17, x17, x28
mul x26, x7, x3
umulh x27, x7, x3
and x28, x3, x12
sub x27, x27, x28
adds x1, x1, x26
adc x17, x17, x27
asr x28, x20, #63
adds x1, x1, x20
adc x20, x17, x28
extr x28, x1, x24, #59
str x28, [x25, #3440]
mov x24, x1
ldr x2, [x25, #3512]
ldr x3, [x25, #3576]
ldr x8, [x25, #3816]
mul x1, x4, x2
umulh x17, x4, x2
and x28, x2, x9
sub x17, x17, x28
mul x26, x5, x3
umulh x27, x5, x3
and x28, x3, x10
sub x27, x27, x28
adds x1, x1, x26
adc x17, x17, x27
mul x26, x13, x8
umulh x27, x13, x8
adds x26, x26, x15
adc x15, x27, xzr
adds x1, x1, x26
adc x17, x17, xzr
asr x28, x21, #63
adds x1, x1, x21
adc x21, x17, x28
str x1, [x25, #3504]
mul x1, x6, x2
umulh x17, x6, x2
and x28, x2, x11
sub x17, x17, x28
mul x26, x7, x3
umulh x27, x7, x3
and x28, x3, x12
sub x27, x27, x28
adds x1, x1, x26
adc x17, x17, x27
mul x26, x14, x8
umulh x27, x14, x8
adds x26, x26, x16
adc x16, x27, xzr
adds x1, x1, x26
adc x17, x17, xzr
asr x28, x22, #63
adds x1, x1, x22
adc x22, x17, x28
str x1, [x25, #3568]
add x25, x25, #8
sub x30, x30, #1
cbnz x30, 32b
ldr x2, [x25, #3384]
ldr x3, [x25, #3448]
and x28, x4, x2
sub x19, x19, x28
and x28, x5, x3
sub x19, x19, x28
extr x28, x19, x23, #59
str x28, [x25, #3376]
asr x28, x19, #59
str x28, [x25, #3384]
and x28, x6, x2
sub x20, x20, x28
and x28, x7, x3
sub x20, x20, x28
extr x28, x20, x24, #59
str x28, [x25, #3440]
asr x28, x20, #59
str x28, [x25, #3448]
ldr x2, [x25, #3512]
ldr x3, [x25, #3576]
asr x17, x21, #63
adds x1, x21, x15
adc x17, x17, xzr
mul x26, x4, x2
madd x26, x5, x3, x26
asr x27, x26, #63
adds x1, x1, x26
adc x17, x17, x27
str x1, [x25, #3504]
str x17, [x25, #3512]
asr x17, x22, #63
adds x1, x22, x16
adc x17, x17, xzr
mul x26, x6, x2
madd x26, x7, x3, x26
asr x27, x26, #63
adds x1, x1, x26
adc x17, x17, x27
str x1, [x25, #3568]
str x17, [x25, #3576]
ldr x28, [x0, #3648]
sub x28, x28, #1
str x28, [x0, #3648]
cbnz x28, 31b
ldr x9, [x0, #3432]
ldr x2, [x0, #3512]
eor x2, x2, x9
ldr x3, [x0, #3520]
eor x3, x3, x9
ldr x4, [x0, #3528]
eor x4, x4, x9
ldr x5, [x0, #3536]
eor x5, x5, x9
ldr x6, [x0, #3544]
eor x6, x6, x9
ldr x7, [x0, #3552]
eor x7, x7, x9
ldr x8, [x0, #3560]
eor x8, x8, x9
subs x2, x2, x9
sbcs x3, x3, x9
sbcs x4, x4, x9
sbcs x5, x5, x9
sbcs x6, x6, x9
sbcs x7, x7, x9
sbcs x8, x8, x9
ldr x10, [x0, #3816]
and x10, x10, x9
adds x2, x2, x10
ldr x10, [x0, #3824]
and x10, x10, x9
adcs x3, x3, x10
ldr x10, [x0, #3832]
and x10, x10, x9
adcs x4, x4, x10
ldr x10, [x0, #3840]
and x10, x10, x9
adcs x5, x5, x10
ldr x10, [x0, #3848]
and x10, x10, x9
adcs x6, x6, x10
ldr x10, [x0, #3856]
and x10, x10, x9
adcs x7, x7, x10
adc x8, x8, xzr
asr x9, x8, #63
ldr x10, [x0, #3816]
and x10, x10, x9
adds x2, x2, x10
ldr x10, [x0, #3824]
and x10, x10, x9
adcs x3, x3, x10
ldr x10, [x0, #3832]
and x10, x10, x9
adcs x4, x4, x10
ldr x10, [x0, #3840]
and x10, x10, x9
adcs x5, x5, x10
ldr x10, [x0, #3848]
and x10, x10, x9
adcs x6, x6, x10
ldr x10, [x0, #3856]
and x10, x10, x9
adcs x7, x7, x10
adc x8, x8, xzr
ldr x10, [x0, #3816]
subs x2, x2, x10
ldr x10, [x0, #3824]
sbcs x3, x3, x10
ldr x10, [x0, #3832]
sbcs x4, x4, x10
ldr x10, [x0, #3840]
sbcs x5, x5, x10
ldr x10, [x0, #3848]
sbcs x6, x6, x10
ldr x10, [x0, #3856]
sbcs x7, x7, x10
sbc x8, x8, xzr
asr x9, x8, #63
ldr x10, [x0, #3816]
and x10, x10, x9
adds x2, x2, x10
ldr x10, [x0, #3824]
and x10, x10, x9
adcs x3, x3, x10
ldr x10, [x0, #3832]
and x10, x10, x9
adcs x4, x4, x10
ldr x10, [x0, #3840]
and x10, x10, x9
adcs x5, x5, x10
ldr x10, [x0, #3848]
and x10, x10, x9
adcs x6, x6, x10
ldr x10, [x0, #3856]
and x10, x10, x9
adcs x7, x7, x10
adc x8, x8, xzr
str x2, [x0, #1456]
str x3, [x0, #1464]
str x4, [x0, #1472]
str x5, [x0, #1480]
str x6, [x0, #1488]
str x7, [x0, #1496]
ldr x19, [x0, #3656]
ldr x20, [x0, #3664]
ldr x21, [x0, #3672]
ldr x22, [x0, #3680]
ldr x23, [x0, #3688]
ldr x24, [x0, #3696]
ldr x25, [x0, #3704]
ldr x26, [x0, #3712]
ldr x27, [x0, #3720]
ldr x28, [x0, #3728]
ldp x29, x30, [sp], #16
ret
.p2align 6",
        vg_divsteps59 = sym crate::ec_brainpoolp224r1::vg_divsteps59::vg_divsteps59,
    )
}
