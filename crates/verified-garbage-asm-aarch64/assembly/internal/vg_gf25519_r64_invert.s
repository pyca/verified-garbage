// The functions of `src/internal/vg_gf25519_r64_invert.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_gf25519_r64_invert:
	movz x2, #65517, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #65535, lsl #48
	movz x3, #65535, lsl #0
	movk x3, #65535, lsl #16
	movk x3, #65535, lsl #32
	movk x3, #65535, lsl #48
	movz x8, #65535, lsl #0
	movk x8, #65535, lsl #16
	movk x8, #65535, lsl #32
	movk x8, #65535, lsl #48
	movz x9, #65535, lsl #0
	movk x9, #65535, lsl #16
	movk x9, #65535, lsl #32
	movk x9, #32767, lsl #48
	stp x2, x3, [x0, #192]
	stp x8, x9, [x0, #208]
	movz x2, #0, lsl #0
	movk x2, #0, lsl #16
	movk x2, #0, lsl #32
	movk x2, #0, lsl #48
	movz x3, #0, lsl #0
	movk x3, #0, lsl #16
	movk x3, #0, lsl #32
	movk x3, #0, lsl #48
	movz x8, #0, lsl #0
	movk x8, #0, lsl #16
	movk x8, #0, lsl #32
	movk x8, #0, lsl #48
	movz x9, #0, lsl #0
	movk x9, #0, lsl #16
	movk x9, #0, lsl #32
	movk x9, #0, lsl #48
	stp x2, x3, [x0, #256]
	stp x8, x9, [x0, #272]
	movz x2, #8345, lsl #0
	movk x2, #29954, lsl #16
	movk x2, #40483, lsl #32
	movk x2, #41209, lsl #48
	movz x3, #9621, lsl #0
	movk x3, #7443, lsl #16
	movk x3, #36671, lsl #32
	movk x3, #43206, lsl #48
	movz x8, #21058, lsl #0
	movk x8, #1452, lsl #16
	movk x8, #35128, lsl #32
	movk x8, #27756, lsl #48
	movz x9, #1557, lsl #0
	movk x9, #16759, lsl #16
	movk x9, #2226, lsl #32
	movk x9, #10085, lsl #48
	stp x2, x3, [x0, #288]
	stp x8, x9, [x0, #304]
	ldp x2, x3, [x0, #128]
	ldp x8, x9, [x0, #144]
	movz x16, #0, lsl #0
	movz x17, #19, lsl #0
	adds x9, x9, x9
	lsr x9, x9, #1
	csel x11, x17, x16, hs
	adds x2, x2, x11
	adcs x3, x3, x16
	adcs x8, x8, x16
	adc x9, x9, x16
	adds x11, x2, x17
	adcs x12, x3, x16
	adcs x13, x8, x16
	adc x14, x9, x16
	tst x14, x14
	add x14, x14, x14
	lsr x14, x14, #1
	csel x2, x11, x2, mi
	csel x3, x12, x3, mi
	csel x8, x13, x8, mi
	csel x9, x14, x9, mi
	stp x2, x3, [x0, #224]
	stp x8, x9, [x0, #240]
	movz x20, #0, lsl #0
	movz x19, #10, lsl #0
20:
	sub x19, x19, #1
	ldr x2, [x0, #192]
	ldr x3, [x0, #224]
	movz x14, #16384, lsl #16
	movk x14, #8192, lsl #32
	movk x14, #8192, lsl #48
	movz x15, #32767, lsl #0
	movz x17, #16384, lsl #0
	and x8, x2, x15
	and x9, x3, x15
	movk x8, #32768, lsl #16
	movk x9, #32768, lsl #32
	movz x12, #1, lsl #0
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x8, x8, x14
	lsr x5, x8, #47
	lsl x4, x8, #17
	lsr x4, x4, #48
	sub x5, x5, x17
	sub x4, x4, x17
	add x10, x10, x14
	lsr x7, x10, #47
	lsl x6, x10, #17
	lsr x6, x6, #48
	sub x7, x7, x17
	sub x6, x6, x17
	mul x13, x2, x4
	mul x16, x2, x6
	madd x2, x3, x5, x13
	madd x3, x3, x7, x16
	lsr x2, x2, #15
	lsr x3, x3, #15
	and x8, x2, x15
	and x9, x3, x15
	movk x8, #32768, lsl #16
	movk x9, #32768, lsl #32
	movz x12, #1, lsl #0
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x8, x8, x14
	lsr x11, x8, #47
	lsl x8, x8, #17
	lsr x8, x8, #48
	sub x11, x11, x17
	sub x8, x8, x17
	add x10, x10, x14
	lsr x9, x10, #47
	lsl x10, x10, #17
	lsr x10, x10, #48
	sub x9, x9, x17
	sub x10, x10, x17
	mul x13, x2, x8
	mul x16, x2, x10
	madd x2, x3, x11, x13
	madd x3, x3, x9, x16
	lsr x2, x2, #15
	lsr x3, x3, #15
	mul x13, x8, x4
	mul x16, x10, x4
	madd x4, x11, x6, x13
	madd x6, x9, x6, x16
	mul x13, x8, x5
	mul x16, x10, x5
	madd x5, x11, x7, x13
	madd x7, x9, x7, x16
	and x8, x2, x15
	and x9, x3, x15
	movk x8, #32768, lsl #16
	movk x9, #32768, lsl #32
	movz x12, #1, lsl #0
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x8, x8, x14
	lsr x11, x8, #47
	lsl x8, x8, #17
	lsr x8, x8, #48
	sub x11, x11, x17
	sub x8, x8, x17
	add x10, x10, x14
	lsr x9, x10, #47
	lsl x10, x10, #17
	lsr x10, x10, #48
	sub x9, x9, x17
	sub x10, x10, x17
	mul x13, x2, x8
	mul x16, x2, x10
	madd x2, x3, x11, x13
	madd x3, x3, x9, x16
	lsr x2, x2, #15
	lsr x3, x3, #15
	mul x13, x8, x4
	mul x16, x10, x4
	madd x4, x11, x6, x13
	madd x6, x9, x6, x16
	mul x13, x8, x5
	mul x16, x10, x5
	madd x5, x11, x7, x13
	madd x7, x9, x7, x16
	and x8, x2, x15
	and x9, x3, x15
	movk x8, #32768, lsl #16
	movk x9, #32768, lsl #32
	movz x12, #1, lsl #0
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x20, #0, #8, ne
	csel x10, x11, x10, pl
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x20, #0, #8, ne
	csel x9, x11, x9, pl
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, pl
	add x13, x20, #1
	csneg x20, x13, x20, mi
	add x12, x12, x12
	add x8, x8, x14
	lsr x11, x8, #47
	lsl x8, x8, #17
	lsr x8, x8, #48
	sub x11, x11, x17
	sub x8, x8, x17
	add x9, x9, x14
	lsr x10, x9, #47
	lsl x9, x9, #17
	lsr x9, x9, #48
	sub x10, x10, x17
	sub x9, x9, x17
	mul x13, x8, x4
	mul x16, x9, x4
	madd x4, x11, x6, x13
	madd x6, x10, x6, x16
	mul x13, x8, x5
	mul x16, x9, x5
	madd x5, x11, x7, x13
	madd x7, x10, x7, x16
	movz x16, #2048, lsl #48
	add x4, x4, x16
	add x5, x5, x16
	add x6, x6, x16
	add x7, x7, x16
	movz x16, #0, lsl #0
	ldp x2, x3, [x0, #192]
	ldp x8, x9, [x0, #208]
	ldp x11, x12, [x0, #224]
	ldp x13, x14, [x0, #240]
	adds x2, x2, x11
	adcs x3, x3, x12
	adcs x8, x8, x13
	adc x9, x9, x14
	stp x2, x3, [x0, #320]
	stp x8, x9, [x0, #336]
	ldp x11, x12, [x0, #192]
	ldp x13, x14, [x0, #208]
	mul x2, x4, x11
	umulh x3, x4, x11
	mul x15, x4, x12
	adds x3, x3, x15
	umulh x8, x4, x12
	mul x15, x4, x13
	adcs x8, x8, x15
	umulh x9, x4, x13
	mul x15, x4, x14
	adcs x9, x9, x15
	umulh x10, x4, x14
	adc x10, x10, x16
	tst x14, x14
	csel x15, x4, x16, mi
	sub x10, x10, x15
	ldp x11, x12, [x0, #224]
	ldp x13, x14, [x0, #240]
	mul x15, x5, x11
	adds x2, x2, x15
	mul x15, x5, x12
	adcs x3, x3, x15
	mul x15, x5, x13
	adcs x8, x8, x15
	mul x15, x5, x14
	adcs x9, x9, x15
	adc x10, x10, x16
	umulh x15, x5, x11
	adds x3, x3, x15
	umulh x15, x5, x12
	adcs x8, x8, x15
	umulh x15, x5, x13
	adcs x9, x9, x15
	umulh x15, x5, x14
	adc x10, x10, x15
	tst x14, x14
	csel x15, x5, x16, mi
	sub x10, x10, x15
	ldp x11, x12, [x0, #320]
	ldp x13, x14, [x0, #336]
	extr x2, x3, x2, #59
	extr x3, x8, x3, #59
	extr x8, x9, x8, #59
	extr x9, x10, x9, #59
	subs x2, x2, x11
	sbcs x3, x3, x12
	sbcs x8, x8, x13
	sbc x9, x9, x14
	stp x2, x3, [x0, #352]
	stp x8, x9, [x0, #368]
	ldp x11, x12, [x0, #192]
	ldp x13, x14, [x0, #208]
	mul x2, x6, x11
	umulh x3, x6, x11
	mul x15, x6, x12
	adds x3, x3, x15
	umulh x8, x6, x12
	mul x15, x6, x13
	adcs x8, x8, x15
	umulh x9, x6, x13
	mul x15, x6, x14
	adcs x9, x9, x15
	umulh x10, x6, x14
	adc x10, x10, x16
	tst x14, x14
	csel x15, x6, x16, mi
	sub x10, x10, x15
	ldp x11, x12, [x0, #224]
	ldp x13, x14, [x0, #240]
	mul x15, x7, x11
	adds x2, x2, x15
	mul x15, x7, x12
	adcs x3, x3, x15
	mul x15, x7, x13
	adcs x8, x8, x15
	mul x15, x7, x14
	adcs x9, x9, x15
	adc x10, x10, x16
	umulh x15, x7, x11
	adds x3, x3, x15
	umulh x15, x7, x12
	adcs x8, x8, x15
	umulh x15, x7, x13
	adcs x9, x9, x15
	umulh x15, x7, x14
	adc x10, x10, x15
	tst x14, x14
	csel x15, x7, x16, mi
	sub x10, x10, x15
	ldp x11, x12, [x0, #320]
	ldp x13, x14, [x0, #336]
	extr x2, x3, x2, #59
	extr x3, x8, x3, #59
	extr x8, x9, x8, #59
	extr x9, x10, x9, #59
	subs x2, x2, x11
	sbcs x3, x3, x12
	sbcs x8, x8, x13
	sbc x9, x9, x14
	stp x2, x3, [x0, #224]
	stp x8, x9, [x0, #240]
	ldp x11, x12, [x0, #352]
	ldp x13, x14, [x0, #368]
	stp x11, x12, [x0, #192]
	stp x13, x14, [x0, #208]
	ldp x2, x3, [x0, #256]
	ldp x8, x9, [x0, #272]
	ldp x11, x12, [x0, #288]
	ldp x13, x14, [x0, #304]
	movz x17, #38, lsl #0
	sub x15, x16, x17
	sub x17, x16, #1
	subs x2, x15, x2
	sbcs x3, x17, x3
	sbcs x8, x17, x8
	sbcs x9, x17, x9
	subs x2, x2, x11
	sbcs x3, x3, x12
	sbcs x8, x8, x13
	sbcs x9, x9, x14
	sbc x10, x16, x16
	lsl x11, x2, #59
	extr x12, x3, x2, #5
	extr x13, x8, x3, #5
	extr x14, x9, x8, #5
	extr x15, x10, x9, #5
	movz x17, #19, lsl #0
	stp x11, x12, [x0, #384]
	stp x13, x14, [x0, #400]
	str x15, [x0, #416]
	ldp x11, x12, [x0, #256]
	ldp x13, x14, [x0, #272]
	mul x2, x4, x11
	umulh x3, x4, x11
	mul x15, x4, x12
	adds x3, x3, x15
	umulh x8, x4, x12
	mul x15, x4, x13
	adcs x8, x8, x15
	umulh x9, x4, x13
	mul x15, x4, x14
	adcs x9, x9, x15
	umulh x10, x4, x14
	adc x10, x10, x16
	ldp x11, x12, [x0, #288]
	ldp x13, x14, [x0, #304]
	mul x15, x5, x11
	adds x2, x2, x15
	mul x15, x5, x12
	adcs x3, x3, x15
	mul x15, x5, x13
	adcs x8, x8, x15
	mul x15, x5, x14
	adcs x9, x9, x15
	adc x10, x10, x16
	umulh x15, x5, x11
	adds x3, x3, x15
	umulh x15, x5, x12
	adcs x8, x8, x15
	umulh x15, x5, x13
	adcs x9, x9, x15
	umulh x15, x5, x14
	adc x10, x10, x15
	ldp x11, x12, [x0, #384]
	ldp x13, x14, [x0, #400]
	ldr x15, [x0, #416]
	adds x2, x2, x11
	adcs x3, x3, x12
	adcs x8, x8, x13
	adcs x9, x9, x14
	adc x10, x10, x15
	adds x9, x9, x9
	adc x10, x10, x10
	lsr x9, x9, #1
	mul x11, x10, x17
	umulh x12, x10, x17
	adds x2, x2, x11
	adcs x3, x3, x12
	adcs x8, x8, x16
	adc x9, x9, x16
	stp x2, x3, [x0, #352]
	stp x8, x9, [x0, #368]
	ldp x11, x12, [x0, #256]
	ldp x13, x14, [x0, #272]
	mul x2, x6, x11
	umulh x3, x6, x11
	mul x15, x6, x12
	adds x3, x3, x15
	umulh x8, x6, x12
	mul x15, x6, x13
	adcs x8, x8, x15
	umulh x9, x6, x13
	mul x15, x6, x14
	adcs x9, x9, x15
	umulh x10, x6, x14
	adc x10, x10, x16
	ldp x11, x12, [x0, #288]
	ldp x13, x14, [x0, #304]
	mul x15, x7, x11
	adds x2, x2, x15
	mul x15, x7, x12
	adcs x3, x3, x15
	mul x15, x7, x13
	adcs x8, x8, x15
	mul x15, x7, x14
	adcs x9, x9, x15
	adc x10, x10, x16
	umulh x15, x7, x11
	adds x3, x3, x15
	umulh x15, x7, x12
	adcs x8, x8, x15
	umulh x15, x7, x13
	adcs x9, x9, x15
	umulh x15, x7, x14
	adc x10, x10, x15
	ldp x11, x12, [x0, #384]
	ldp x13, x14, [x0, #400]
	ldr x15, [x0, #416]
	adds x2, x2, x11
	adcs x3, x3, x12
	adcs x8, x8, x13
	adcs x9, x9, x14
	adc x10, x10, x15
	adds x9, x9, x9
	adc x10, x10, x10
	lsr x9, x9, #1
	mul x11, x10, x17
	umulh x12, x10, x17
	adds x2, x2, x11
	adcs x3, x3, x12
	adcs x8, x8, x16
	adc x9, x9, x16
	stp x2, x3, [x0, #288]
	stp x8, x9, [x0, #304]
	ldp x11, x12, [x0, #352]
	ldp x13, x14, [x0, #368]
	stp x11, x12, [x0, #256]
	stp x13, x14, [x0, #272]
	cbnz x19, 20b
	ldp x2, x3, [x0, #256]
	ldp x8, x9, [x0, #272]
	ldp x11, x12, [x0, #256]
	ldp x13, x14, [x0, #272]
	ldr x10, [x0, #216]
	movz x16, #0, lsl #0
	movz x17, #38, lsl #0
	sub x15, x16, x17
	sub x17, x16, #1
	subs x2, x15, x2
	sbcs x3, x17, x3
	sbcs x8, x17, x8
	sbcs x9, x17, x9
	tst x10, x10
	csel x2, x2, x11, mi
	csel x3, x3, x12, mi
	csel x8, x8, x13, mi
	csel x9, x9, x14, mi
	str x2, [x0, #544]
	str x3, [x0, #552]
	str x8, [x0, #560]
	str x9, [x0, #568]
	ret
	.p2align 6
