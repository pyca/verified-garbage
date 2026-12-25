// The functions of `src/internal/vg_divsteps59.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_divsteps59:
	movz x13, #16384, lsl #16
	movk x13, #8192, lsl #32
	movk x13, #8192, lsl #48
	movz x17, #16384, lsl #0
	movz x12, #1, lsl #0
	sub x1, x12, x1
	and x8, x2, #0x7fff
	and x9, x3, #0x7fff
	orr x8, x8, #0x80000000
	orr x9, x9, #0x800000000000
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x8
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x10
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x20
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x40
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x80
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x100
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x200
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x400
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x800
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1000
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2000
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4000
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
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
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x8
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x10
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x20
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x40
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x80
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x100
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x200
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x400
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x800
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1000
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2000
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4000
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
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
	mul x16, x10, x4
	mul x12, x11, x6
	madd x4, x8, x4, x12
	madd x6, x9, x6, x16
	mul x16, x10, x5
	mul x12, x11, x7
	madd x5, x8, x5, x12
	madd x7, x9, x7, x16
	and x8, x2, #0x7fff
	and x9, x3, #0x7fff
	orr x8, x8, #0x80000000
	orr x9, x9, #0x800000000000
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x8
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x10
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x20
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x40
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x80
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x100
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x200
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x400
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x800
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1000
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2000
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4000
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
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
	mul x16, x10, x4
	mul x12, x11, x6
	madd x4, x8, x4, x12
	madd x6, x9, x6, x16
	mul x16, x10, x5
	mul x12, x11, x7
	madd x5, x8, x5, x12
	madd x7, x9, x7, x16
	and x8, x2, #0x7fff
	and x9, x3, #0x7fff
	orr x8, x8, #0x80000000
	orr x9, x9, #0x800000000000
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x8
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x10
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x20
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x40
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x80
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x100
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x200
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x400
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x800
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1000
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2000
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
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
	mul x16, x9, x4
	mul x12, x11, x6
	madd x4, x8, x4, x12
	madd x6, x10, x6, x16
	mul x16, x9, x5
	mul x12, x11, x7
	madd x5, x8, x5, x12
	madd x7, x10, x7, x16
	movz x12, #1, lsl #0
	sub x1, x12, x1
	ret
	.p2align 6
