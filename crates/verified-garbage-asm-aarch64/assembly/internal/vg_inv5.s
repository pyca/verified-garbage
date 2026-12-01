// The functions of `src/internal/vg_inv5.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv5:
	str x19, [x0, #3184]
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	movz x1, #1, lsl #0
	movz x19, #15, lsl #0
	ldr x2, [x0, #3192]
	str x2, [x0, #2824]
	ldr x2, [x0, #3200]
	str x2, [x0, #2832]
	ldr x2, [x0, #3208]
	str x2, [x0, #2840]
	ldr x2, [x0, #3216]
	str x2, [x0, #2848]
	ldr x2, [x0, #3224]
	str x2, [x0, #2856]
	str x12, [x0, #2864]
	ldr x2, [x0, #3232]
	str x2, [x0, #2872]
	ldr x2, [x0, #3240]
	str x2, [x0, #2880]
	ldr x2, [x0, #3248]
	str x2, [x0, #2888]
	ldr x2, [x0, #3256]
	str x2, [x0, #2896]
	ldr x2, [x0, #3264]
	str x2, [x0, #2904]
	str x12, [x0, #2912]
	str x12, [x0, #2920]
	str x12, [x0, #2928]
	str x12, [x0, #2936]
	str x12, [x0, #2944]
	str x12, [x0, #2952]
	str x12, [x0, #2960]
	ldr x2, [x0, #3272]
	str x2, [x0, #2968]
	ldr x2, [x0, #3280]
	str x2, [x0, #2976]
	ldr x2, [x0, #3288]
	str x2, [x0, #2984]
	ldr x2, [x0, #3296]
	str x2, [x0, #2992]
	ldr x2, [x0, #3304]
	str x2, [x0, #3000]
	str x12, [x0, #3008]
20:
	sub x19, x19, #1
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	ldr x2, [x0, #2824]
	ldr x3, [x0, #2872]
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
	ldr x2, [x0, #2824]
	mul x8, x4, x2
	umulh x10, x4, x2
	str x8, [x0, #3112]
	ldr x2, [x0, #2832]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3120]
	ldr x2, [x0, #2840]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3128]
	ldr x2, [x0, #2848]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3136]
	ldr x2, [x0, #2856]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3144]
	ldr x2, [x0, #2864]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3152]
	movz x10, #0, lsl #0
	ldr x2, [x0, #2872]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3112]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3112]
	ldr x2, [x0, #2880]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3120]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3120]
	ldr x2, [x0, #2888]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3128]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3128]
	ldr x2, [x0, #2896]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3136]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3136]
	ldr x2, [x0, #2904]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3144]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3144]
	ldr x2, [x0, #2912]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3152]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3152]
	ldr x3, [x0, #3120]
	ldr x2, [x0, #2824]
	and x2, x2, x16
	subs x3, x3, x2
	str x3, [x0, #3120]
	ldr x3, [x0, #3128]
	ldr x2, [x0, #2832]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3128]
	ldr x3, [x0, #3136]
	ldr x2, [x0, #2840]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3136]
	ldr x3, [x0, #3144]
	ldr x2, [x0, #2848]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3144]
	ldr x3, [x0, #3152]
	ldr x2, [x0, #2856]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3152]
	ldr x3, [x0, #3120]
	ldr x2, [x0, #2872]
	and x2, x2, x17
	subs x3, x3, x2
	str x3, [x0, #3120]
	ldr x3, [x0, #3128]
	ldr x2, [x0, #2880]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3128]
	ldr x3, [x0, #3136]
	ldr x2, [x0, #2888]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3136]
	ldr x3, [x0, #3144]
	ldr x2, [x0, #2896]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3144]
	ldr x3, [x0, #3152]
	ldr x2, [x0, #2904]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3152]
	ldr x2, [x0, #3112]
	ldr x3, [x0, #3120]
	extr x8, x3, x2, #59
	str x8, [x0, #3016]
	ldr x2, [x0, #3120]
	ldr x3, [x0, #3128]
	extr x8, x3, x2, #59
	str x8, [x0, #3024]
	ldr x2, [x0, #3128]
	ldr x3, [x0, #3136]
	extr x8, x3, x2, #59
	str x8, [x0, #3032]
	ldr x2, [x0, #3136]
	ldr x3, [x0, #3144]
	extr x8, x3, x2, #59
	str x8, [x0, #3040]
	ldr x2, [x0, #3144]
	ldr x3, [x0, #3152]
	extr x8, x3, x2, #59
	str x8, [x0, #3048]
	ldr x3, [x0, #3152]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #3056]
	lsr x16, x6, #63
	sub x16, x12, x16
	lsr x17, x7, #63
	sub x17, x12, x17
	ldr x2, [x0, #2824]
	mul x8, x6, x2
	umulh x10, x6, x2
	str x8, [x0, #3112]
	ldr x2, [x0, #2832]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3120]
	ldr x2, [x0, #2840]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3128]
	ldr x2, [x0, #2848]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3136]
	ldr x2, [x0, #2856]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3144]
	ldr x2, [x0, #2864]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3152]
	movz x10, #0, lsl #0
	ldr x2, [x0, #2872]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3112]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3112]
	ldr x2, [x0, #2880]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3120]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3120]
	ldr x2, [x0, #2888]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3128]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3128]
	ldr x2, [x0, #2896]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3136]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3136]
	ldr x2, [x0, #2904]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3144]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3144]
	ldr x2, [x0, #2912]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3152]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3152]
	ldr x3, [x0, #3120]
	ldr x2, [x0, #2824]
	and x2, x2, x16
	subs x3, x3, x2
	str x3, [x0, #3120]
	ldr x3, [x0, #3128]
	ldr x2, [x0, #2832]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3128]
	ldr x3, [x0, #3136]
	ldr x2, [x0, #2840]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3136]
	ldr x3, [x0, #3144]
	ldr x2, [x0, #2848]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3144]
	ldr x3, [x0, #3152]
	ldr x2, [x0, #2856]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3152]
	ldr x3, [x0, #3120]
	ldr x2, [x0, #2872]
	and x2, x2, x17
	subs x3, x3, x2
	str x3, [x0, #3120]
	ldr x3, [x0, #3128]
	ldr x2, [x0, #2880]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3128]
	ldr x3, [x0, #3136]
	ldr x2, [x0, #2888]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3136]
	ldr x3, [x0, #3144]
	ldr x2, [x0, #2896]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3144]
	ldr x3, [x0, #3152]
	ldr x2, [x0, #2904]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3152]
	ldr x2, [x0, #3112]
	ldr x3, [x0, #3120]
	extr x8, x3, x2, #59
	str x8, [x0, #3064]
	ldr x2, [x0, #3120]
	ldr x3, [x0, #3128]
	extr x8, x3, x2, #59
	str x8, [x0, #3072]
	ldr x2, [x0, #3128]
	ldr x3, [x0, #3136]
	extr x8, x3, x2, #59
	str x8, [x0, #3080]
	ldr x2, [x0, #3136]
	ldr x3, [x0, #3144]
	extr x8, x3, x2, #59
	str x8, [x0, #3088]
	ldr x2, [x0, #3144]
	ldr x3, [x0, #3152]
	extr x8, x3, x2, #59
	str x8, [x0, #3096]
	ldr x3, [x0, #3152]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #3104]
	ldr x2, [x0, #3016]
	str x2, [x0, #2824]
	ldr x2, [x0, #3024]
	str x2, [x0, #2832]
	ldr x2, [x0, #3032]
	str x2, [x0, #2840]
	ldr x2, [x0, #3040]
	str x2, [x0, #2848]
	ldr x2, [x0, #3048]
	str x2, [x0, #2856]
	ldr x2, [x0, #3056]
	str x2, [x0, #2864]
	ldr x2, [x0, #3064]
	str x2, [x0, #2872]
	ldr x2, [x0, #3072]
	str x2, [x0, #2880]
	ldr x2, [x0, #3080]
	str x2, [x0, #2888]
	ldr x2, [x0, #3088]
	str x2, [x0, #2896]
	ldr x2, [x0, #3096]
	str x2, [x0, #2904]
	ldr x2, [x0, #3104]
	str x2, [x0, #2912]
	lsr x16, x4, #63
	sub x16, x12, x16
	lsr x17, x5, #63
	sub x17, x12, x17
	ldr x2, [x0, #2920]
	mul x8, x4, x2
	umulh x10, x4, x2
	str x8, [x0, #3112]
	ldr x2, [x0, #2928]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3120]
	ldr x2, [x0, #2936]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3128]
	ldr x2, [x0, #2944]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3136]
	ldr x2, [x0, #2952]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3144]
	ldr x2, [x0, #2960]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3152]
	movz x10, #0, lsl #0
	ldr x2, [x0, #2968]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3112]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3112]
	ldr x2, [x0, #2976]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3120]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3120]
	ldr x2, [x0, #2984]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3128]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3128]
	ldr x2, [x0, #2992]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3136]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3136]
	ldr x2, [x0, #3000]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3144]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3144]
	ldr x2, [x0, #3008]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3152]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3152]
	ldr x3, [x0, #3120]
	ldr x2, [x0, #2920]
	and x2, x2, x16
	subs x3, x3, x2
	str x3, [x0, #3120]
	ldr x3, [x0, #3128]
	ldr x2, [x0, #2928]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3128]
	ldr x3, [x0, #3136]
	ldr x2, [x0, #2936]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3136]
	ldr x3, [x0, #3144]
	ldr x2, [x0, #2944]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3144]
	ldr x3, [x0, #3152]
	ldr x2, [x0, #2952]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3152]
	ldr x3, [x0, #3120]
	ldr x2, [x0, #2968]
	and x2, x2, x17
	subs x3, x3, x2
	str x3, [x0, #3120]
	ldr x3, [x0, #3128]
	ldr x2, [x0, #2976]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3128]
	ldr x3, [x0, #3136]
	ldr x2, [x0, #2984]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3136]
	ldr x3, [x0, #3144]
	ldr x2, [x0, #2992]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3144]
	ldr x3, [x0, #3152]
	ldr x2, [x0, #3000]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3152]
	ldr x2, [x0, #3112]
	ldr x17, [x0, #3312]
	mul x16, x2, x17
	ldr x3, [x0, #3152]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #3160]
	movz x10, #0, lsl #0
	ldr x2, [x0, #3192]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3112]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3112]
	ldr x2, [x0, #3200]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3120]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3120]
	ldr x2, [x0, #3208]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3128]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3128]
	ldr x2, [x0, #3216]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3136]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3136]
	ldr x2, [x0, #3224]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3144]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3144]
	ldr x3, [x0, #3152]
	adds x3, x3, x10
	str x3, [x0, #3152]
	ldr x3, [x0, #3160]
	adcs x3, x3, x12
	str x3, [x0, #3160]
	ldr x2, [x0, #3120]
	str x2, [x0, #3016]
	ldr x2, [x0, #3128]
	str x2, [x0, #3024]
	ldr x2, [x0, #3136]
	str x2, [x0, #3032]
	ldr x2, [x0, #3144]
	str x2, [x0, #3040]
	ldr x2, [x0, #3152]
	str x2, [x0, #3048]
	ldr x2, [x0, #3160]
	str x2, [x0, #3056]
	lsr x16, x6, #63
	sub x16, x12, x16
	lsr x17, x7, #63
	sub x17, x12, x17
	ldr x2, [x0, #2920]
	mul x8, x6, x2
	umulh x10, x6, x2
	str x8, [x0, #3112]
	ldr x2, [x0, #2928]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3120]
	ldr x2, [x0, #2936]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3128]
	ldr x2, [x0, #2944]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3136]
	ldr x2, [x0, #2952]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3144]
	ldr x2, [x0, #2960]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #3152]
	movz x10, #0, lsl #0
	ldr x2, [x0, #2968]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3112]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3112]
	ldr x2, [x0, #2976]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3120]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3120]
	ldr x2, [x0, #2984]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3128]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3128]
	ldr x2, [x0, #2992]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3136]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3136]
	ldr x2, [x0, #3000]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3144]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3144]
	ldr x2, [x0, #3008]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3152]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3152]
	ldr x3, [x0, #3120]
	ldr x2, [x0, #2920]
	and x2, x2, x16
	subs x3, x3, x2
	str x3, [x0, #3120]
	ldr x3, [x0, #3128]
	ldr x2, [x0, #2928]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3128]
	ldr x3, [x0, #3136]
	ldr x2, [x0, #2936]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3136]
	ldr x3, [x0, #3144]
	ldr x2, [x0, #2944]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3144]
	ldr x3, [x0, #3152]
	ldr x2, [x0, #2952]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #3152]
	ldr x3, [x0, #3120]
	ldr x2, [x0, #2968]
	and x2, x2, x17
	subs x3, x3, x2
	str x3, [x0, #3120]
	ldr x3, [x0, #3128]
	ldr x2, [x0, #2976]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3128]
	ldr x3, [x0, #3136]
	ldr x2, [x0, #2984]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3136]
	ldr x3, [x0, #3144]
	ldr x2, [x0, #2992]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3144]
	ldr x3, [x0, #3152]
	ldr x2, [x0, #3000]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #3152]
	ldr x2, [x0, #3112]
	ldr x17, [x0, #3312]
	mul x16, x2, x17
	ldr x3, [x0, #3152]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #3160]
	movz x10, #0, lsl #0
	ldr x2, [x0, #3192]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3112]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3112]
	ldr x2, [x0, #3200]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3120]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3120]
	ldr x2, [x0, #3208]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3128]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3128]
	ldr x2, [x0, #3216]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3136]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3136]
	ldr x2, [x0, #3224]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3144]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3144]
	ldr x3, [x0, #3152]
	adds x3, x3, x10
	str x3, [x0, #3152]
	ldr x3, [x0, #3160]
	adcs x3, x3, x12
	str x3, [x0, #3160]
	ldr x2, [x0, #3120]
	str x2, [x0, #2968]
	ldr x2, [x0, #3128]
	str x2, [x0, #2976]
	ldr x2, [x0, #3136]
	str x2, [x0, #2984]
	ldr x2, [x0, #3144]
	str x2, [x0, #2992]
	ldr x2, [x0, #3152]
	str x2, [x0, #3000]
	ldr x2, [x0, #3160]
	str x2, [x0, #3008]
	ldr x2, [x0, #3016]
	str x2, [x0, #2920]
	ldr x2, [x0, #3024]
	str x2, [x0, #2928]
	ldr x2, [x0, #3032]
	str x2, [x0, #2936]
	ldr x2, [x0, #3040]
	str x2, [x0, #2944]
	ldr x2, [x0, #3048]
	str x2, [x0, #2952]
	ldr x2, [x0, #3056]
	str x2, [x0, #2960]
	cbnz x19, 20b
	movz x12, #0, lsl #0
	ldr x3, [x0, #2960]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #2920]
	ldr x2, [x0, #3192]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #2920]
	ldr x3, [x0, #2928]
	ldr x2, [x0, #3200]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2928]
	ldr x3, [x0, #2936]
	ldr x2, [x0, #3208]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2936]
	ldr x3, [x0, #2944]
	ldr x2, [x0, #3216]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2944]
	ldr x3, [x0, #2952]
	ldr x2, [x0, #3224]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2952]
	ldr x3, [x0, #2960]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #2960]
	ldr x3, [x0, #2920]
	ldr x2, [x0, #3192]
	subs x3, x3, x2
	str x3, [x0, #2920]
	ldr x3, [x0, #2928]
	ldr x2, [x0, #3200]
	sbcs x3, x3, x2
	str x3, [x0, #2928]
	ldr x3, [x0, #2936]
	ldr x2, [x0, #3208]
	sbcs x3, x3, x2
	str x3, [x0, #2936]
	ldr x3, [x0, #2944]
	ldr x2, [x0, #3216]
	sbcs x3, x3, x2
	str x3, [x0, #2944]
	ldr x3, [x0, #2952]
	ldr x2, [x0, #3224]
	sbcs x3, x3, x2
	str x3, [x0, #2952]
	ldr x3, [x0, #2960]
	add x2, x12, x12
	sbcs x3, x3, x2
	str x3, [x0, #2960]
	ldr x3, [x0, #2960]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #2920]
	ldr x2, [x0, #3192]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #2920]
	ldr x3, [x0, #2928]
	ldr x2, [x0, #3200]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2928]
	ldr x3, [x0, #2936]
	ldr x2, [x0, #3208]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2936]
	ldr x3, [x0, #2944]
	ldr x2, [x0, #3216]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2944]
	ldr x3, [x0, #2952]
	ldr x2, [x0, #3224]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2952]
	ldr x3, [x0, #2960]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #2960]
	str x12, [x0, #2872]
	str x12, [x0, #2880]
	str x12, [x0, #2888]
	str x12, [x0, #2896]
	str x12, [x0, #2904]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2872]
	ldr x9, [x0, #2880]
	ldr x10, [x0, #2888]
	ldr x11, [x0, #2896]
	ldr x12, [x0, #2904]
	ldr x2, [x0, #2920]
	subs x8, x8, x2
	ldr x2, [x0, #2928]
	sbcs x9, x9, x2
	ldr x2, [x0, #2936]
	sbcs x10, x10, x2
	ldr x2, [x0, #2944]
	sbcs x11, x11, x2
	ldr x2, [x0, #2952]
	sbcs x12, x12, x2
	sbc x17, x7, x7
	ldr x2, [x0, #3192]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #3200]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #3208]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #3216]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #3224]
	and x2, x2, x17
	adcs x12, x12, x2
	str x8, [x0, #1224]
	str x9, [x0, #1232]
	str x10, [x0, #1240]
	str x11, [x0, #1248]
	str x12, [x0, #1256]
	movz x12, #0, lsl #0
	ldr x3, [x0, #2864]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #2920]
	ldr x2, [x0, #1224]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1224]
	ldr x1, [x0, #2928]
	ldr x2, [x0, #1232]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1232]
	ldr x1, [x0, #2936]
	ldr x2, [x0, #1240]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1240]
	ldr x1, [x0, #2944]
	ldr x2, [x0, #1248]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1248]
	ldr x1, [x0, #2952]
	ldr x2, [x0, #1256]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1256]
	ldr x19, [x0, #3184]
	ret
	.p2align 6
