// The functions of `src/internal/vg_p256_verify_inv_batch.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_verify_inv_batch:
	mov v31.d[0], x30
	sub x19, x19, #1
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	ldr x2, [x0, #2272]
	ldr x3, [x0, #2312]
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
	lsr x2, x4, #63
	lsr x3, x5, #63
	ldr x8, [x0, #2312]
	mul x9, x5, x8
	ldr x10, [x0, #2272]
	mul x11, x4, x10
	umulh x12, x4, x10
	umulh x13, x5, x8
	ldr x14, [x0, #2280]
	mul x15, x4, x14
	movz x16, #0, lsl #0
	sub x2, x16, x2
	sub x3, x16, x3
	ldr x17, [x0, #2320]
	umulh x20, x5, x17
	mul x21, x5, x17
	umulh x22, x4, x14
	ldr x23, [x0, #2328]
	mul x24, x5, x23
	ldr x25, [x0, #2288]
	mul x26, x4, x25
	umulh x27, x5, x23
	adds x15, x15, x12
	umulh x28, x4, x25
	adc x22, x22, x16
	adds x26, x26, x22
	ldr x30, [x0, #2296]
	mul x12, x4, x30
	adc x28, x28, x16
	adds x12, x12, x28
	umulh x22, x4, x30
	adc x22, x22, x16
	adds x9, x9, x16
	adc x13, x13, x16
	adds x9, x11, x9
	adc x13, x13, x16
	adds x13, x21, x13
	ldr x28, [x0, #2336]
	umulh x11, x5, x28
	adc x20, x20, x16
	adds x15, x15, x13
	adc x20, x20, x16
	adds x24, x24, x20
	mul x21, x5, x28
	adc x27, x27, x16
	adds x26, x26, x24
	ldr x13, [x0, #2344]
	mul x20, x5, x13
	adc x27, x27, x16
	adds x21, x21, x27
	adc x11, x11, x16
	adds x12, x12, x21
	and x24, x10, x2
	adc x11, x11, x16
	adds x20, x20, x11
	ldr x27, [x0, #2304]
	mul x21, x4, x27
	adds x21, x21, x22
	adds x20, x21, x20
	lsr x11, x6, #63
	subs x15, x15, x24
	lsr x22, x7, #63
	mul x27, x6, x27
	sub x11, x16, x11
	sub x22, x16, x22
	and x21, x14, x2
	sbcs x21, x26, x21
	and x24, x25, x2
	sbcs x24, x12, x24
	and x26, x30, x2
	sbcs x20, x20, x26
	and x12, x8, x3
	subs x15, x15, x12
	extr x9, x15, x9, #59
	and x26, x17, x3
	sbcs x21, x21, x26
	mul x13, x7, x13
	extr x15, x21, x15, #59
	and x12, x23, x3
	sbcs x12, x24, x12
	extr x21, x12, x21, #59
	and x26, x28, x3
	sbcs x20, x20, x26
	extr x12, x20, x12, #59
	lsr x24, x20, #63
	sub x24, x16, x24
	extr x20, x24, x20, #59
	str x20, [x0, #2304]
	umulh x26, x7, x8
	mul x24, x6, x10
	umulh x20, x6, x10
	and x10, x10, x11
	str x9, [x0, #2272]
	mul x9, x6, x14
	adds x20, x9, x20
	umulh x9, x6, x14
	and x14, x14, x11
	str x15, [x0, #2280]
	adc x9, x9, x16
	mul x15, x6, x25
	adds x15, x15, x9
	umulh x9, x6, x25
	adc x9, x9, x16
	str x3, [x0, #7104]
	mul x3, x6, x30
	adds x9, x3, x9
	umulh x3, x6, x30
	adc x3, x3, x16
	adds x27, x27, x3
	mul x3, x7, x8
	adds x3, x3, x16
	adc x26, x26, x16
	adds x24, x24, x3
	adc x26, x26, x16
	mul x3, x7, x17
	adds x3, x3, x26
	umulh x26, x7, x17
	adc x26, x26, x16
	adds x20, x20, x3
	adc x26, x26, x16
	mul x3, x7, x23
	adds x3, x3, x26
	umulh x26, x7, x23
	adc x26, x26, x16
	adds x15, x15, x3
	adc x26, x26, x16
	mul x3, x7, x28
	adds x3, x3, x26
	umulh x26, x7, x28
	adc x26, x26, x16
	adds x3, x9, x3
	adc x26, x26, x16
	adds x26, x13, x26
	adds x27, x27, x26
	subs x10, x20, x10
	sbcs x14, x15, x14
	and x25, x25, x11
	str x21, [x0, #2288]
	sbcs x3, x3, x25
	and x30, x30, x11
	str x12, [x0, #2296]
	ldr x9, [x0, #2352]
	mul x13, x4, x9
	ldr x26, [x0, #2384]
	mul x20, x5, x26
	umulh x15, x5, x26
	sbcs x27, x27, x30
	ldr x21, [x0, #2360]
	mul x25, x4, x21
	and x23, x23, x22
	and x17, x17, x22
	and x8, x8, x22
	subs x10, x10, x8
	sbcs x14, x14, x17
	umulh x12, x4, x9
	sbcs x3, x3, x23
	ldr x30, [x0, #2392]
	umulh x8, x5, x30
	and x28, x28, x22
	sbcs x27, x27, x28
	adds x12, x25, x12
	umulh x17, x4, x21
	extr x24, x10, x24, #59
	str x24, [x0, #2312]
	mul x23, x5, x30
	adc x17, x17, x16
	adds x20, x20, x16
	adc x15, x15, x16
	adds x13, x13, x20
	ldr x28, [x0, #2400]
	umulh x25, x5, x28
	adc x15, x15, x16
	adds x23, x23, x15
	extr x10, x14, x10, #59
	str x10, [x0, #2320]
	ldr x24, [x0, #2368]
	mul x20, x4, x24
	adc x8, x8, x16
	adds x20, x20, x17
	extr x14, x3, x14, #59
	str x14, [x0, #2328]
	mul x15, x5, x28
	extr x3, x27, x3, #59
	str x3, [x0, #2336]
	and x10, x9, x2
	lsr x17, x27, #63
	sub x17, x16, x17
	extr x27, x17, x27, #59
	str x27, [x0, #2344]
	movz x14, #48207, lsl #0
	movk x14, #60928, lsl #16
	movk x14, #51370, lsl #32
	movk x14, #52433, lsl #48
	umulh x3, x4, x24
	adc x3, x3, x16
	adds x12, x12, x23
	adc x8, x8, x16
	adds x15, x15, x8
	ldr x17, [x0, #7104]
	and x27, x26, x17
	adc x25, x25, x16
	adds x15, x20, x15
	ldr x23, [x0, #2408]
	mul x8, x5, x23
	umulh x5, x5, x23
	adc x25, x25, x16
	adds x8, x8, x25
	adc x5, x5, x16
	ldr x20, [x0, #2376]
	mul x25, x4, x20
	adds x25, x25, x3
	umulh x4, x4, x20
	adc x4, x4, x16
	adds x8, x25, x8
	adc x5, x5, x16
	adds x4, x4, x5
	mul x3, x13, x14
	subs x10, x12, x10
	and x25, x30, x17
	and x5, x21, x2
	sbcs x5, x15, x5
	and x12, x24, x2
	sbcs x8, x8, x12
	and x2, x20, x2
	sbcs x4, x4, x2
	subs x10, x10, x27
	and x15, x28, x17
	and x17, x23, x17
	add x12, x16, x16
	sbcs x5, x5, x25
	ldr x2, [x0, #96]
	mul x27, x3, x2
	sbcs x8, x8, x15
	sbcs x4, x4, x17
	umulh x25, x3, x2
	adds x27, x27, x16
	adc x25, x25, x16
	adds x27, x13, x27
	ldr x15, [x0, #104]
	umulh x17, x3, x15
	adc x25, x25, x16
	lsr x13, x4, #63
	sub x13, x16, x13
	mul x27, x3, x15
	adds x27, x27, x25
	adc x17, x17, x16
	adds x10, x10, x27
	adc x17, x17, x16
	ldr x25, [x0, #112]
	mul x27, x3, x25
	adds x27, x27, x17
	umulh x17, x3, x25
	adc x17, x17, x16
	adds x5, x5, x27
	adc x17, x17, x16
	ldr x27, [x0, #120]
	mul x23, x3, x27
	adds x17, x23, x17
	umulh x3, x3, x27
	adc x3, x3, x16
	adds x17, x8, x17
	adc x3, x3, x16
	adds x3, x4, x3
	adcs x13, x13, x16
	lsr x23, x13, #63
	sub x23, x16, x23
	and x8, x2, x23
	adds x10, x10, x8
	and x4, x15, x23
	adcs x5, x5, x4
	and x8, x25, x23
	adcs x8, x17, x8
	and x23, x27, x23
	adcs x3, x3, x23
	adcs x13, x13, x12
	subs x10, x10, x2
	sbcs x5, x5, x15
	sbcs x8, x8, x25
	sbcs x3, x3, x27
	sbcs x13, x13, x12
	lsr x13, x13, #63
	sub x13, x16, x13
	and x4, x2, x13
	adds x10, x10, x4
	and x17, x15, x13
	adcs x17, x5, x17
	and x23, x25, x13
	adcs x8, x8, x23
	and x13, x27, x13
	adcs x13, x3, x13
	mul x4, x7, x26
	adds x4, x4, x16
	mul x5, x6, x9
	umulh x23, x6, x9
	and x9, x9, x11
	str x10, [x0, #2352]
	mul x3, x6, x21
	umulh x10, x6, x21
	and x21, x21, x11
	str x17, [x0, #2360]
	mul x17, x6, x24
	umulh x27, x6, x24
	and x24, x24, x11
	str x8, [x0, #2368]
	and x11, x20, x11
	mul x8, x6, x20
	umulh x6, x6, x20
	str x13, [x0, #2376]
	umulh x20, x7, x26
	and x26, x26, x22
	adc x20, x20, x16
	adds x5, x5, x4
	adc x20, x20, x16
	adds x3, x3, x23
	mul x14, x5, x14
	adc x10, x10, x16
	adds x17, x17, x10
	adc x27, x27, x16
	adds x8, x8, x27
	umulh x13, x7, x30
	adc x6, x6, x16
	mul x4, x7, x30
	adds x4, x4, x20
	and x30, x30, x22
	adc x13, x13, x16
	adds x4, x3, x4
	mul x23, x7, x28
	adc x13, x13, x16
	adds x23, x23, x13
	umulh x10, x7, x28
	and x28, x28, x22
	ldr x27, [x0, #2408]
	and x22, x27, x22
	adc x10, x10, x16
	adds x17, x17, x23
	mul x20, x14, x2
	adc x10, x10, x16
	adds x20, x20, x16
	mul x3, x7, x27
	umulh x27, x7, x27
	umulh x13, x14, x2
	adc x13, x13, x16
	adds x5, x5, x20
	mul x23, x14, x15
	adc x13, x13, x16
	adds x23, x23, x13
	umulh x7, x14, x15
	adc x7, x7, x16
	adds x3, x3, x10
	mul x20, x14, x25
	adc x27, x27, x16
	adds x3, x8, x3
	umulh x5, x14, x25
	adc x27, x27, x16
	adds x27, x6, x27
	subs x4, x4, x9
	ldr x13, [x0, #120]
	umulh x10, x14, x13
	mul x14, x14, x13
	sbcs x21, x17, x21
	sbcs x3, x3, x24
	sbcs x27, x27, x11
	subs x4, x4, x26
	sbcs x21, x21, x30
	sbcs x3, x3, x28
	sbcs x27, x27, x22
	adds x23, x4, x23
	adc x7, x7, x16
	adds x20, x20, x7
	adc x5, x5, x16
	adds x21, x21, x20
	adc x5, x5, x16
	adds x14, x14, x5
	lsr x8, x27, #63
	adc x10, x10, x16
	adds x14, x3, x14
	sub x8, x16, x8
	adc x10, x10, x16
	adds x10, x27, x10
	adcs x8, x8, x16
	lsr x6, x8, #63
	sub x6, x16, x6
	and x9, x2, x6
	and x17, x15, x6
	and x24, x13, x6
	and x6, x25, x6
	adds x9, x23, x9
	adcs x21, x21, x17
	adcs x6, x14, x6
	adcs x10, x10, x24
	adcs x8, x8, x12
	subs x9, x9, x2
	sbcs x21, x21, x15
	sbcs x6, x6, x25
	sbcs x10, x10, x13
	sbcs x8, x8, x12
	lsr x8, x8, #63
	sub x16, x16, x8
	and x2, x2, x16
	and x15, x15, x16
	and x25, x25, x16
	and x16, x13, x16
	adds x9, x9, x2
	adcs x15, x21, x15
	str x9, [x0, #2384]
	adcs x25, x6, x25
	str x15, [x0, #2392]
	adcs x10, x10, x16
	str x25, [x0, #2400]
	str x10, [x0, #2408]
	umov x30, v31.d[0]
	ret
	.p2align 6
