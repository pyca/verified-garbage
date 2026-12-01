// The functions of `src/internal/vg_inv6.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv6:
	str x19, [x0, #3808]
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	movz x1, #1, lsl #0
	movz x19, #15, lsl #0
	ldr x2, [x0, #3816]
	str x2, [x0, #3376]
	ldr x2, [x0, #3824]
	str x2, [x0, #3384]
	ldr x2, [x0, #3832]
	str x2, [x0, #3392]
	ldr x2, [x0, #3840]
	str x2, [x0, #3400]
	ldr x2, [x0, #3848]
	str x2, [x0, #3408]
	ldr x2, [x0, #3856]
	str x2, [x0, #3416]
	str x12, [x0, #3424]
	ldr x2, [x0, #3864]
	str x2, [x0, #3432]
	ldr x2, [x0, #3872]
	str x2, [x0, #3440]
	ldr x2, [x0, #3880]
	str x2, [x0, #3448]
	ldr x2, [x0, #3888]
	str x2, [x0, #3456]
	ldr x2, [x0, #3896]
	str x2, [x0, #3464]
	ldr x2, [x0, #3904]
	str x2, [x0, #3472]
	str x12, [x0, #3480]
	str x12, [x0, #3488]
	str x12, [x0, #3496]
	str x12, [x0, #3504]
	str x12, [x0, #3512]
	str x12, [x0, #3520]
	str x12, [x0, #3528]
	str x12, [x0, #3536]
	ldr x2, [x0, #3912]
	str x2, [x0, #3544]
	ldr x2, [x0, #3920]
	str x2, [x0, #3552]
	ldr x2, [x0, #3928]
	str x2, [x0, #3560]
	ldr x2, [x0, #3936]
	str x2, [x0, #3568]
	ldr x2, [x0, #3944]
	str x2, [x0, #3576]
	ldr x2, [x0, #3952]
	str x2, [x0, #3584]
	str x12, [x0, #3592]
20:
	sub x19, x19, #1
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	ldr x2, [x0, #3376]
	ldr x3, [x0, #3432]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #1, lsl #0
	movz x13, #0, lsl #0
	sub x1, x13, x1
	sub x1, x1, #1
	movz x13, #32767, lsl #0
	and x8, x2, x13
	and x9, x3, x13
	movz x16, #32768, lsl #16
	add x8, x8, x16
	movz x16, #32768, lsl #32
	add x9, x9, x16
	movz x12, #1, lsl #0
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	movz x13, #16384, lsl #16
	movk x13, #8192, lsl #32
	movk x13, #8192, lsl #48
	movz x17, #16384, lsl #0
	add x8, x8, x13
	add x10, x10, x13
	lsr x11, x8, #47
	sub x11, x11, x17
	lsl x8, x8, #17
	lsr x8, x8, #48
	sub x8, x8, x17
	lsr x9, x10, #47
	sub x9, x9, x17
	lsl x10, x10, #17
	lsr x10, x10, #48
	sub x10, x10, x17
	mul x13, x2, x8
	madd x13, x3, x11, x13
	mul x16, x2, x10
	madd x16, x3, x9, x16
	lsr x2, x13, #15
	lsr x3, x16, #15
	orr x4, x8, x8
	orr x5, x11, x11
	orr x6, x10, x10
	orr x7, x9, x9
	movz x13, #32767, lsl #0
	and x8, x2, x13
	and x9, x3, x13
	movz x16, #32768, lsl #16
	add x8, x8, x16
	movz x16, #32768, lsl #32
	add x9, x9, x16
	movz x12, #1, lsl #0
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	movz x13, #16384, lsl #16
	movk x13, #8192, lsl #32
	movk x13, #8192, lsl #48
	movz x17, #16384, lsl #0
	add x8, x8, x13
	add x10, x10, x13
	lsr x11, x8, #47
	sub x11, x11, x17
	lsl x8, x8, #17
	lsr x8, x8, #48
	sub x8, x8, x17
	lsr x9, x10, #47
	sub x9, x9, x17
	lsl x10, x10, #17
	lsr x10, x10, #48
	sub x10, x10, x17
	mul x13, x2, x8
	madd x13, x3, x11, x13
	mul x16, x2, x10
	madd x16, x3, x9, x16
	lsr x2, x13, #15
	lsr x3, x16, #15
	mul x13, x8, x4
	madd x13, x11, x6, x13
	mul x16, x10, x4
	madd x6, x9, x6, x16
	mul x17, x8, x5
	madd x17, x11, x7, x17
	mul x16, x10, x5
	madd x7, x9, x7, x16
	orr x4, x13, x13
	orr x5, x17, x17
	movz x13, #32767, lsl #0
	and x8, x2, x13
	and x9, x3, x13
	movz x16, #32768, lsl #16
	add x8, x8, x16
	movz x16, #32768, lsl #32
	add x9, x9, x16
	movz x12, #1, lsl #0
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	movz x13, #16384, lsl #16
	movk x13, #8192, lsl #32
	movk x13, #8192, lsl #48
	movz x17, #16384, lsl #0
	add x8, x8, x13
	add x10, x10, x13
	lsr x11, x8, #47
	sub x11, x11, x17
	lsl x8, x8, #17
	lsr x8, x8, #48
	sub x8, x8, x17
	lsr x9, x10, #47
	sub x9, x9, x17
	lsl x10, x10, #17
	lsr x10, x10, #48
	sub x10, x10, x17
	mul x13, x2, x8
	madd x13, x3, x11, x13
	mul x16, x2, x10
	madd x16, x3, x9, x16
	lsr x2, x13, #15
	lsr x3, x16, #15
	mul x13, x8, x4
	madd x13, x11, x6, x13
	mul x16, x10, x4
	madd x6, x9, x6, x16
	mul x17, x8, x5
	madd x17, x11, x7, x17
	mul x16, x10, x5
	madd x7, x9, x7, x16
	orr x4, x13, x13
	orr x5, x17, x17
	movz x13, #32767, lsl #0
	and x8, x2, x13
	and x9, x3, x13
	movz x16, #32768, lsl #16
	add x8, x8, x16
	movz x16, #32768, lsl #32
	add x9, x9, x16
	movz x12, #1, lsl #0
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	movz x13, #16384, lsl #16
	movk x13, #8192, lsl #32
	movk x13, #8192, lsl #48
	movz x17, #16384, lsl #0
	add x8, x8, x13
	add x9, x9, x13
	lsr x11, x8, #47
	sub x11, x11, x17
	lsl x8, x8, #17
	lsr x8, x8, #48
	sub x8, x8, x17
	lsr x10, x9, #47
	sub x10, x10, x17
	lsl x9, x9, #17
	lsr x9, x9, #48
	sub x9, x9, x17
	mul x13, x8, x4
	madd x13, x11, x6, x13
	mul x16, x9, x4
	madd x6, x10, x6, x16
	mul x17, x8, x5
	madd x17, x11, x7, x17
	mul x16, x9, x5
	madd x7, x10, x7, x16
	orr x4, x13, x13
	orr x5, x17, x17
	movz x13, #0, lsl #0
	sub x1, x13, x1
	sub x1, x1, #1
	movz x12, #0, lsl #0
	lsr x16, x4, #63
	sub x16, x12, x16
	lsr x17, x5, #63
	sub x17, x12, x17
	ldr x2, [x0, #3376]
	mul x8, x4, x2
	umulh x10, x4, x2
	str x8, [x0, #3712]
	ldr x2, [x0, #3384]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3720]
	ldr x2, [x0, #3392]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3728]
	ldr x2, [x0, #3400]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3736]
	ldr x2, [x0, #3408]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3744]
	ldr x2, [x0, #3416]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3752]
	ldr x2, [x0, #3424]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3760]
	movz x10, #0, lsl #0
	ldr x2, [x0, #3432]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3712]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3712]
	ldr x2, [x0, #3440]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3720]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3720]
	ldr x2, [x0, #3448]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3728]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3728]
	ldr x2, [x0, #3456]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3736]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3736]
	ldr x2, [x0, #3464]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3744]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3744]
	ldr x2, [x0, #3472]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3752]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3752]
	ldr x2, [x0, #3480]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3760]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3760]
	ldr x3, [x0, #3720]
	ldr x2, [x0, #3376]
	and x2, x2, x16
	subs x3, x3, x2
	str x3, [x0, #3720]
	ldr x3, [x0, #3728]
	ldr x2, [x0, #3384]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3728]
	ldr x3, [x0, #3736]
	ldr x2, [x0, #3392]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3736]
	ldr x3, [x0, #3744]
	ldr x2, [x0, #3400]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3744]
	ldr x3, [x0, #3752]
	ldr x2, [x0, #3408]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3752]
	ldr x3, [x0, #3760]
	ldr x2, [x0, #3416]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3760]
	ldr x3, [x0, #3720]
	ldr x2, [x0, #3432]
	and x2, x2, x17
	subs x3, x3, x2
	str x3, [x0, #3720]
	ldr x3, [x0, #3728]
	ldr x2, [x0, #3440]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3728]
	ldr x3, [x0, #3736]
	ldr x2, [x0, #3448]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3736]
	ldr x3, [x0, #3744]
	ldr x2, [x0, #3456]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3744]
	ldr x3, [x0, #3752]
	ldr x2, [x0, #3464]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3752]
	ldr x3, [x0, #3760]
	ldr x2, [x0, #3472]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3760]
	ldr x2, [x0, #3712]
	ldr x3, [x0, #3720]
	extr x8, x3, x2, #59
	str x8, [x0, #3600]
	ldr x2, [x0, #3720]
	ldr x3, [x0, #3728]
	extr x8, x3, x2, #59
	str x8, [x0, #3608]
	ldr x2, [x0, #3728]
	ldr x3, [x0, #3736]
	extr x8, x3, x2, #59
	str x8, [x0, #3616]
	ldr x2, [x0, #3736]
	ldr x3, [x0, #3744]
	extr x8, x3, x2, #59
	str x8, [x0, #3624]
	ldr x2, [x0, #3744]
	ldr x3, [x0, #3752]
	extr x8, x3, x2, #59
	str x8, [x0, #3632]
	ldr x2, [x0, #3752]
	ldr x3, [x0, #3760]
	extr x8, x3, x2, #59
	str x8, [x0, #3640]
	ldr x3, [x0, #3760]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #3648]
	lsr x16, x6, #63
	sub x16, x12, x16
	lsr x17, x7, #63
	sub x17, x12, x17
	ldr x2, [x0, #3376]
	mul x8, x6, x2
	umulh x10, x6, x2
	str x8, [x0, #3712]
	ldr x2, [x0, #3384]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3720]
	ldr x2, [x0, #3392]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3728]
	ldr x2, [x0, #3400]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3736]
	ldr x2, [x0, #3408]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3744]
	ldr x2, [x0, #3416]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3752]
	ldr x2, [x0, #3424]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3760]
	movz x10, #0, lsl #0
	ldr x2, [x0, #3432]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3712]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3712]
	ldr x2, [x0, #3440]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3720]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3720]
	ldr x2, [x0, #3448]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3728]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3728]
	ldr x2, [x0, #3456]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3736]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3736]
	ldr x2, [x0, #3464]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3744]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3744]
	ldr x2, [x0, #3472]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3752]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3752]
	ldr x2, [x0, #3480]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3760]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3760]
	ldr x3, [x0, #3720]
	ldr x2, [x0, #3376]
	and x2, x2, x16
	subs x3, x3, x2
	str x3, [x0, #3720]
	ldr x3, [x0, #3728]
	ldr x2, [x0, #3384]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3728]
	ldr x3, [x0, #3736]
	ldr x2, [x0, #3392]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3736]
	ldr x3, [x0, #3744]
	ldr x2, [x0, #3400]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3744]
	ldr x3, [x0, #3752]
	ldr x2, [x0, #3408]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3752]
	ldr x3, [x0, #3760]
	ldr x2, [x0, #3416]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3760]
	ldr x3, [x0, #3720]
	ldr x2, [x0, #3432]
	and x2, x2, x17
	subs x3, x3, x2
	str x3, [x0, #3720]
	ldr x3, [x0, #3728]
	ldr x2, [x0, #3440]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3728]
	ldr x3, [x0, #3736]
	ldr x2, [x0, #3448]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3736]
	ldr x3, [x0, #3744]
	ldr x2, [x0, #3456]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3744]
	ldr x3, [x0, #3752]
	ldr x2, [x0, #3464]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3752]
	ldr x3, [x0, #3760]
	ldr x2, [x0, #3472]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3760]
	ldr x2, [x0, #3712]
	ldr x3, [x0, #3720]
	extr x8, x3, x2, #59
	str x8, [x0, #3656]
	ldr x2, [x0, #3720]
	ldr x3, [x0, #3728]
	extr x8, x3, x2, #59
	str x8, [x0, #3664]
	ldr x2, [x0, #3728]
	ldr x3, [x0, #3736]
	extr x8, x3, x2, #59
	str x8, [x0, #3672]
	ldr x2, [x0, #3736]
	ldr x3, [x0, #3744]
	extr x8, x3, x2, #59
	str x8, [x0, #3680]
	ldr x2, [x0, #3744]
	ldr x3, [x0, #3752]
	extr x8, x3, x2, #59
	str x8, [x0, #3688]
	ldr x2, [x0, #3752]
	ldr x3, [x0, #3760]
	extr x8, x3, x2, #59
	str x8, [x0, #3696]
	ldr x3, [x0, #3760]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #3704]
	ldr x2, [x0, #3600]
	str x2, [x0, #3376]
	ldr x2, [x0, #3608]
	str x2, [x0, #3384]
	ldr x2, [x0, #3616]
	str x2, [x0, #3392]
	ldr x2, [x0, #3624]
	str x2, [x0, #3400]
	ldr x2, [x0, #3632]
	str x2, [x0, #3408]
	ldr x2, [x0, #3640]
	str x2, [x0, #3416]
	ldr x2, [x0, #3648]
	str x2, [x0, #3424]
	ldr x2, [x0, #3656]
	str x2, [x0, #3432]
	ldr x2, [x0, #3664]
	str x2, [x0, #3440]
	ldr x2, [x0, #3672]
	str x2, [x0, #3448]
	ldr x2, [x0, #3680]
	str x2, [x0, #3456]
	ldr x2, [x0, #3688]
	str x2, [x0, #3464]
	ldr x2, [x0, #3696]
	str x2, [x0, #3472]
	ldr x2, [x0, #3704]
	str x2, [x0, #3480]
	lsr x16, x4, #63
	sub x16, x12, x16
	lsr x17, x5, #63
	sub x17, x12, x17
	ldr x2, [x0, #3488]
	mul x8, x4, x2
	umulh x10, x4, x2
	str x8, [x0, #3712]
	ldr x2, [x0, #3496]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3720]
	ldr x2, [x0, #3504]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3728]
	ldr x2, [x0, #3512]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3736]
	ldr x2, [x0, #3520]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3744]
	ldr x2, [x0, #3528]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3752]
	ldr x2, [x0, #3536]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3760]
	movz x10, #0, lsl #0
	ldr x2, [x0, #3544]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3712]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3712]
	ldr x2, [x0, #3552]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3720]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3720]
	ldr x2, [x0, #3560]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3728]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3728]
	ldr x2, [x0, #3568]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3736]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3736]
	ldr x2, [x0, #3576]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3744]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3744]
	ldr x2, [x0, #3584]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3752]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3752]
	ldr x2, [x0, #3592]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3760]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3760]
	ldr x3, [x0, #3720]
	ldr x2, [x0, #3488]
	and x2, x2, x16
	subs x3, x3, x2
	str x3, [x0, #3720]
	ldr x3, [x0, #3728]
	ldr x2, [x0, #3496]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3728]
	ldr x3, [x0, #3736]
	ldr x2, [x0, #3504]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3736]
	ldr x3, [x0, #3744]
	ldr x2, [x0, #3512]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3744]
	ldr x3, [x0, #3752]
	ldr x2, [x0, #3520]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3752]
	ldr x3, [x0, #3760]
	ldr x2, [x0, #3528]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3760]
	ldr x3, [x0, #3720]
	ldr x2, [x0, #3544]
	and x2, x2, x17
	subs x3, x3, x2
	str x3, [x0, #3720]
	ldr x3, [x0, #3728]
	ldr x2, [x0, #3552]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3728]
	ldr x3, [x0, #3736]
	ldr x2, [x0, #3560]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3736]
	ldr x3, [x0, #3744]
	ldr x2, [x0, #3568]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3744]
	ldr x3, [x0, #3752]
	ldr x2, [x0, #3576]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3752]
	ldr x3, [x0, #3760]
	ldr x2, [x0, #3584]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3760]
	ldr x2, [x0, #3712]
	ldr x17, [x0, #3960]
	mul x16, x2, x17
	ldr x3, [x0, #3760]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #3768]
	movz x10, #0, lsl #0
	ldr x2, [x0, #3816]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3712]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3712]
	ldr x2, [x0, #3824]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3720]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3720]
	ldr x2, [x0, #3832]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3728]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3728]
	ldr x2, [x0, #3840]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3736]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3736]
	ldr x2, [x0, #3848]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3744]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3744]
	ldr x2, [x0, #3856]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3752]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3752]
	ldr x3, [x0, #3760]
	adds x3, x3, x10
	str x3, [x0, #3760]
	ldr x3, [x0, #3768]
	adcs x3, x3, x12
	str x3, [x0, #3768]
	ldr x2, [x0, #3720]
	str x2, [x0, #3600]
	ldr x2, [x0, #3728]
	str x2, [x0, #3608]
	ldr x2, [x0, #3736]
	str x2, [x0, #3616]
	ldr x2, [x0, #3744]
	str x2, [x0, #3624]
	ldr x2, [x0, #3752]
	str x2, [x0, #3632]
	ldr x2, [x0, #3760]
	str x2, [x0, #3640]
	ldr x2, [x0, #3768]
	str x2, [x0, #3648]
	lsr x16, x6, #63
	sub x16, x12, x16
	lsr x17, x7, #63
	sub x17, x12, x17
	ldr x2, [x0, #3488]
	mul x8, x6, x2
	umulh x10, x6, x2
	str x8, [x0, #3712]
	ldr x2, [x0, #3496]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3720]
	ldr x2, [x0, #3504]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3728]
	ldr x2, [x0, #3512]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3736]
	ldr x2, [x0, #3520]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3744]
	ldr x2, [x0, #3528]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3752]
	ldr x2, [x0, #3536]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3760]
	movz x10, #0, lsl #0
	ldr x2, [x0, #3544]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3712]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3712]
	ldr x2, [x0, #3552]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3720]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3720]
	ldr x2, [x0, #3560]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3728]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3728]
	ldr x2, [x0, #3568]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3736]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3736]
	ldr x2, [x0, #3576]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3744]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3744]
	ldr x2, [x0, #3584]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3752]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3752]
	ldr x2, [x0, #3592]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3760]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3760]
	ldr x3, [x0, #3720]
	ldr x2, [x0, #3488]
	and x2, x2, x16
	subs x3, x3, x2
	str x3, [x0, #3720]
	ldr x3, [x0, #3728]
	ldr x2, [x0, #3496]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3728]
	ldr x3, [x0, #3736]
	ldr x2, [x0, #3504]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3736]
	ldr x3, [x0, #3744]
	ldr x2, [x0, #3512]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3744]
	ldr x3, [x0, #3752]
	ldr x2, [x0, #3520]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3752]
	ldr x3, [x0, #3760]
	ldr x2, [x0, #3528]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3760]
	ldr x3, [x0, #3720]
	ldr x2, [x0, #3544]
	and x2, x2, x17
	subs x3, x3, x2
	str x3, [x0, #3720]
	ldr x3, [x0, #3728]
	ldr x2, [x0, #3552]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3728]
	ldr x3, [x0, #3736]
	ldr x2, [x0, #3560]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3736]
	ldr x3, [x0, #3744]
	ldr x2, [x0, #3568]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3744]
	ldr x3, [x0, #3752]
	ldr x2, [x0, #3576]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3752]
	ldr x3, [x0, #3760]
	ldr x2, [x0, #3584]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3760]
	ldr x2, [x0, #3712]
	ldr x17, [x0, #3960]
	mul x16, x2, x17
	ldr x3, [x0, #3760]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #3768]
	movz x10, #0, lsl #0
	ldr x2, [x0, #3816]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3712]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3712]
	ldr x2, [x0, #3824]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3720]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3720]
	ldr x2, [x0, #3832]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3728]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3728]
	ldr x2, [x0, #3840]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3736]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3736]
	ldr x2, [x0, #3848]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3744]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3744]
	ldr x2, [x0, #3856]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3752]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3752]
	ldr x3, [x0, #3760]
	adds x3, x3, x10
	str x3, [x0, #3760]
	ldr x3, [x0, #3768]
	adcs x3, x3, x12
	str x3, [x0, #3768]
	ldr x2, [x0, #3720]
	str x2, [x0, #3544]
	ldr x2, [x0, #3728]
	str x2, [x0, #3552]
	ldr x2, [x0, #3736]
	str x2, [x0, #3560]
	ldr x2, [x0, #3744]
	str x2, [x0, #3568]
	ldr x2, [x0, #3752]
	str x2, [x0, #3576]
	ldr x2, [x0, #3760]
	str x2, [x0, #3584]
	ldr x2, [x0, #3768]
	str x2, [x0, #3592]
	ldr x2, [x0, #3600]
	str x2, [x0, #3488]
	ldr x2, [x0, #3608]
	str x2, [x0, #3496]
	ldr x2, [x0, #3616]
	str x2, [x0, #3504]
	ldr x2, [x0, #3624]
	str x2, [x0, #3512]
	ldr x2, [x0, #3632]
	str x2, [x0, #3520]
	ldr x2, [x0, #3640]
	str x2, [x0, #3528]
	ldr x2, [x0, #3648]
	str x2, [x0, #3536]
	cbnz x19, 20b
	movz x12, #0, lsl #0
	ldr x3, [x0, #3536]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #3488]
	ldr x2, [x0, #3816]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #3488]
	ldr x3, [x0, #3496]
	ldr x2, [x0, #3824]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3496]
	ldr x3, [x0, #3504]
	ldr x2, [x0, #3832]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3504]
	ldr x3, [x0, #3512]
	ldr x2, [x0, #3840]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3512]
	ldr x3, [x0, #3520]
	ldr x2, [x0, #3848]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3520]
	ldr x3, [x0, #3528]
	ldr x2, [x0, #3856]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3528]
	ldr x3, [x0, #3536]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #3536]
	ldr x3, [x0, #3488]
	ldr x2, [x0, #3816]
	subs x3, x3, x2
	str x3, [x0, #3488]
	ldr x3, [x0, #3496]
	ldr x2, [x0, #3824]
	sbcs x3, x3, x2
	str x3, [x0, #3496]
	ldr x3, [x0, #3504]
	ldr x2, [x0, #3832]
	sbcs x3, x3, x2
	str x3, [x0, #3504]
	ldr x3, [x0, #3512]
	ldr x2, [x0, #3840]
	sbcs x3, x3, x2
	str x3, [x0, #3512]
	ldr x3, [x0, #3520]
	ldr x2, [x0, #3848]
	sbcs x3, x3, x2
	str x3, [x0, #3520]
	ldr x3, [x0, #3528]
	ldr x2, [x0, #3856]
	sbcs x3, x3, x2
	str x3, [x0, #3528]
	ldr x3, [x0, #3536]
	add x2, x12, x12
	sbcs x3, x3, x2
	str x3, [x0, #3536]
	ldr x3, [x0, #3536]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #3488]
	ldr x2, [x0, #3816]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #3488]
	ldr x3, [x0, #3496]
	ldr x2, [x0, #3824]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3496]
	ldr x3, [x0, #3504]
	ldr x2, [x0, #3832]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3504]
	ldr x3, [x0, #3512]
	ldr x2, [x0, #3840]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3512]
	ldr x3, [x0, #3520]
	ldr x2, [x0, #3848]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3520]
	ldr x3, [x0, #3528]
	ldr x2, [x0, #3856]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3528]
	ldr x3, [x0, #3536]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #3536]
	str x12, [x0, #3432]
	str x12, [x0, #3440]
	str x12, [x0, #3448]
	str x12, [x0, #3456]
	str x12, [x0, #3464]
	str x12, [x0, #3472]
	movz x7, #0, lsl #0
	ldr x8, [x0, #3432]
	ldr x9, [x0, #3440]
	ldr x10, [x0, #3448]
	ldr x11, [x0, #3456]
	ldr x12, [x0, #3464]
	ldr x13, [x0, #3472]
	ldr x2, [x0, #3488]
	subs x8, x8, x2
	ldr x2, [x0, #3496]
	sbcs x9, x9, x2
	ldr x2, [x0, #3504]
	sbcs x10, x10, x2
	ldr x2, [x0, #3512]
	sbcs x11, x11, x2
	ldr x2, [x0, #3520]
	sbcs x12, x12, x2
	ldr x2, [x0, #3528]
	sbcs x13, x13, x2
	sbc x17, x7, x7
	ldr x2, [x0, #3816]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #3824]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #3832]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #3840]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #3848]
	and x2, x2, x17
	adcs x12, x12, x2
	ldr x2, [x0, #3856]
	and x2, x2, x17
	adcs x13, x13, x2
	str x8, [x0, #1456]
	str x9, [x0, #1464]
	str x10, [x0, #1472]
	str x11, [x0, #1480]
	str x12, [x0, #1488]
	str x13, [x0, #1496]
	movz x12, #0, lsl #0
	ldr x3, [x0, #3424]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #3488]
	ldr x2, [x0, #1456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1456]
	ldr x1, [x0, #3496]
	ldr x2, [x0, #1464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1464]
	ldr x1, [x0, #3504]
	ldr x2, [x0, #1472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1472]
	ldr x1, [x0, #3512]
	ldr x2, [x0, #1480]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1480]
	ldr x1, [x0, #3520]
	ldr x2, [x0, #1488]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1488]
	ldr x1, [x0, #3528]
	ldr x2, [x0, #1496]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1496]
	ldr x19, [x0, #3808]
	ret
	.p2align 6
