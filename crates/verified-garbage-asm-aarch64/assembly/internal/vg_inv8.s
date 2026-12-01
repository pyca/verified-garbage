// The functions of `src/internal/vg_inv8.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv8:
	str x19, [x0, #5056]
	str x21, [x0, #5064]
	str x22, [x0, #5072]
	str x23, [x0, #5080]
	str x24, [x0, #5088]
	str x25, [x0, #5096]
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	movz x1, #1, lsl #0
	movz x19, #23, lsl #0
	ldr x2, [x0, #5104]
	str x2, [x0, #4480]
	ldr x2, [x0, #5112]
	str x2, [x0, #4488]
	ldr x2, [x0, #5120]
	str x2, [x0, #4496]
	ldr x2, [x0, #5128]
	str x2, [x0, #4504]
	ldr x2, [x0, #5136]
	str x2, [x0, #4512]
	ldr x2, [x0, #5144]
	str x2, [x0, #4520]
	ldr x2, [x0, #5152]
	str x2, [x0, #4528]
	ldr x2, [x0, #5160]
	str x2, [x0, #4536]
	str x12, [x0, #4544]
	ldr x2, [x0, #5168]
	str x2, [x0, #4552]
	ldr x2, [x0, #5176]
	str x2, [x0, #4560]
	ldr x2, [x0, #5184]
	str x2, [x0, #4568]
	ldr x2, [x0, #5192]
	str x2, [x0, #4576]
	ldr x2, [x0, #5200]
	str x2, [x0, #4584]
	ldr x2, [x0, #5208]
	str x2, [x0, #4592]
	ldr x2, [x0, #5216]
	str x2, [x0, #4600]
	ldr x2, [x0, #5224]
	str x2, [x0, #4608]
	str x12, [x0, #4616]
	str x12, [x0, #4624]
	str x12, [x0, #4632]
	str x12, [x0, #4640]
	str x12, [x0, #4648]
	str x12, [x0, #4656]
	str x12, [x0, #4664]
	str x12, [x0, #4672]
	str x12, [x0, #4680]
	str x12, [x0, #4688]
	ldr x2, [x0, #5232]
	str x2, [x0, #4696]
	ldr x2, [x0, #5240]
	str x2, [x0, #4704]
	ldr x2, [x0, #5248]
	str x2, [x0, #4712]
	ldr x2, [x0, #5256]
	str x2, [x0, #4720]
	ldr x2, [x0, #5264]
	str x2, [x0, #4728]
	ldr x2, [x0, #5272]
	str x2, [x0, #4736]
	ldr x2, [x0, #5280]
	str x2, [x0, #4744]
	ldr x2, [x0, #5288]
	str x2, [x0, #4752]
	str x12, [x0, #4760]
20:
	sub x19, x19, #1
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	ldr x2, [x0, #4480]
	ldr x3, [x0, #4552]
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
	ldr x2, [x0, #4480]
	mul x8, x4, x2
	umulh x10, x4, x2
	str x8, [x0, #4912]
	ldr x2, [x0, #4488]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4920]
	ldr x2, [x0, #4496]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4928]
	ldr x2, [x0, #4504]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4936]
	ldr x2, [x0, #4512]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4944]
	ldr x2, [x0, #4520]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4952]
	ldr x2, [x0, #4528]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4960]
	ldr x2, [x0, #4536]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4968]
	ldr x2, [x0, #4544]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4976]
	movz x10, #0, lsl #0
	ldr x2, [x0, #4552]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4912]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4912]
	ldr x2, [x0, #4560]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4920]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4920]
	ldr x2, [x0, #4568]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4928]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4928]
	ldr x2, [x0, #4576]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4936]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4936]
	ldr x2, [x0, #4584]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4944]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4944]
	ldr x2, [x0, #4592]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4952]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4952]
	ldr x2, [x0, #4600]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4960]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4960]
	ldr x2, [x0, #4608]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4968]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4968]
	ldr x2, [x0, #4616]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4976]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4976]
	ldr x3, [x0, #4920]
	ldr x2, [x0, #4480]
	and x2, x2, x16
	subs x3, x3, x2
	str x3, [x0, #4920]
	ldr x3, [x0, #4928]
	ldr x2, [x0, #4488]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4928]
	ldr x3, [x0, #4936]
	ldr x2, [x0, #4496]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4936]
	ldr x3, [x0, #4944]
	ldr x2, [x0, #4504]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4944]
	ldr x3, [x0, #4952]
	ldr x2, [x0, #4512]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4952]
	ldr x3, [x0, #4960]
	ldr x2, [x0, #4520]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4960]
	ldr x3, [x0, #4968]
	ldr x2, [x0, #4528]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4968]
	ldr x3, [x0, #4976]
	ldr x2, [x0, #4536]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4976]
	ldr x3, [x0, #4920]
	ldr x2, [x0, #4552]
	and x2, x2, x17
	subs x3, x3, x2
	str x3, [x0, #4920]
	ldr x3, [x0, #4928]
	ldr x2, [x0, #4560]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4928]
	ldr x3, [x0, #4936]
	ldr x2, [x0, #4568]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4936]
	ldr x3, [x0, #4944]
	ldr x2, [x0, #4576]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4944]
	ldr x3, [x0, #4952]
	ldr x2, [x0, #4584]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4952]
	ldr x3, [x0, #4960]
	ldr x2, [x0, #4592]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4960]
	ldr x3, [x0, #4968]
	ldr x2, [x0, #4600]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4968]
	ldr x3, [x0, #4976]
	ldr x2, [x0, #4608]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4976]
	ldr x2, [x0, #4912]
	ldr x3, [x0, #4920]
	extr x8, x3, x2, #59
	str x8, [x0, #4768]
	ldr x2, [x0, #4920]
	ldr x3, [x0, #4928]
	extr x8, x3, x2, #59
	str x8, [x0, #4776]
	ldr x2, [x0, #4928]
	ldr x3, [x0, #4936]
	extr x8, x3, x2, #59
	str x8, [x0, #4784]
	ldr x2, [x0, #4936]
	ldr x3, [x0, #4944]
	extr x8, x3, x2, #59
	str x8, [x0, #4792]
	ldr x2, [x0, #4944]
	ldr x3, [x0, #4952]
	extr x8, x3, x2, #59
	str x8, [x0, #4800]
	ldr x2, [x0, #4952]
	ldr x3, [x0, #4960]
	extr x8, x3, x2, #59
	str x8, [x0, #4808]
	ldr x2, [x0, #4960]
	ldr x3, [x0, #4968]
	extr x8, x3, x2, #59
	str x8, [x0, #4816]
	ldr x2, [x0, #4968]
	ldr x3, [x0, #4976]
	extr x8, x3, x2, #59
	str x8, [x0, #4824]
	ldr x3, [x0, #4976]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #4832]
	lsr x16, x6, #63
	sub x16, x12, x16
	lsr x17, x7, #63
	sub x17, x12, x17
	ldr x2, [x0, #4480]
	mul x8, x6, x2
	umulh x10, x6, x2
	str x8, [x0, #4912]
	ldr x2, [x0, #4488]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4920]
	ldr x2, [x0, #4496]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4928]
	ldr x2, [x0, #4504]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4936]
	ldr x2, [x0, #4512]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4944]
	ldr x2, [x0, #4520]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4952]
	ldr x2, [x0, #4528]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4960]
	ldr x2, [x0, #4536]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4968]
	ldr x2, [x0, #4544]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4976]
	movz x10, #0, lsl #0
	ldr x2, [x0, #4552]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4912]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4912]
	ldr x2, [x0, #4560]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4920]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4920]
	ldr x2, [x0, #4568]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4928]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4928]
	ldr x2, [x0, #4576]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4936]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4936]
	ldr x2, [x0, #4584]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4944]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4944]
	ldr x2, [x0, #4592]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4952]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4952]
	ldr x2, [x0, #4600]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4960]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4960]
	ldr x2, [x0, #4608]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4968]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4968]
	ldr x2, [x0, #4616]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4976]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4976]
	ldr x3, [x0, #4920]
	ldr x2, [x0, #4480]
	and x2, x2, x16
	subs x3, x3, x2
	str x3, [x0, #4920]
	ldr x3, [x0, #4928]
	ldr x2, [x0, #4488]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4928]
	ldr x3, [x0, #4936]
	ldr x2, [x0, #4496]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4936]
	ldr x3, [x0, #4944]
	ldr x2, [x0, #4504]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4944]
	ldr x3, [x0, #4952]
	ldr x2, [x0, #4512]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4952]
	ldr x3, [x0, #4960]
	ldr x2, [x0, #4520]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4960]
	ldr x3, [x0, #4968]
	ldr x2, [x0, #4528]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4968]
	ldr x3, [x0, #4976]
	ldr x2, [x0, #4536]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4976]
	ldr x3, [x0, #4920]
	ldr x2, [x0, #4552]
	and x2, x2, x17
	subs x3, x3, x2
	str x3, [x0, #4920]
	ldr x3, [x0, #4928]
	ldr x2, [x0, #4560]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4928]
	ldr x3, [x0, #4936]
	ldr x2, [x0, #4568]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4936]
	ldr x3, [x0, #4944]
	ldr x2, [x0, #4576]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4944]
	ldr x3, [x0, #4952]
	ldr x2, [x0, #4584]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4952]
	ldr x3, [x0, #4960]
	ldr x2, [x0, #4592]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4960]
	ldr x3, [x0, #4968]
	ldr x2, [x0, #4600]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4968]
	ldr x3, [x0, #4976]
	ldr x2, [x0, #4608]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4976]
	ldr x2, [x0, #4912]
	ldr x3, [x0, #4920]
	extr x8, x3, x2, #59
	str x8, [x0, #4840]
	ldr x2, [x0, #4920]
	ldr x3, [x0, #4928]
	extr x8, x3, x2, #59
	str x8, [x0, #4848]
	ldr x2, [x0, #4928]
	ldr x3, [x0, #4936]
	extr x8, x3, x2, #59
	str x8, [x0, #4856]
	ldr x2, [x0, #4936]
	ldr x3, [x0, #4944]
	extr x8, x3, x2, #59
	str x8, [x0, #4864]
	ldr x2, [x0, #4944]
	ldr x3, [x0, #4952]
	extr x8, x3, x2, #59
	str x8, [x0, #4872]
	ldr x2, [x0, #4952]
	ldr x3, [x0, #4960]
	extr x8, x3, x2, #59
	str x8, [x0, #4880]
	ldr x2, [x0, #4960]
	ldr x3, [x0, #4968]
	extr x8, x3, x2, #59
	str x8, [x0, #4888]
	ldr x2, [x0, #4968]
	ldr x3, [x0, #4976]
	extr x8, x3, x2, #59
	str x8, [x0, #4896]
	ldr x3, [x0, #4976]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #4904]
	ldr x2, [x0, #4768]
	str x2, [x0, #4480]
	ldr x2, [x0, #4776]
	str x2, [x0, #4488]
	ldr x2, [x0, #4784]
	str x2, [x0, #4496]
	ldr x2, [x0, #4792]
	str x2, [x0, #4504]
	ldr x2, [x0, #4800]
	str x2, [x0, #4512]
	ldr x2, [x0, #4808]
	str x2, [x0, #4520]
	ldr x2, [x0, #4816]
	str x2, [x0, #4528]
	ldr x2, [x0, #4824]
	str x2, [x0, #4536]
	ldr x2, [x0, #4832]
	str x2, [x0, #4544]
	ldr x2, [x0, #4840]
	str x2, [x0, #4552]
	ldr x2, [x0, #4848]
	str x2, [x0, #4560]
	ldr x2, [x0, #4856]
	str x2, [x0, #4568]
	ldr x2, [x0, #4864]
	str x2, [x0, #4576]
	ldr x2, [x0, #4872]
	str x2, [x0, #4584]
	ldr x2, [x0, #4880]
	str x2, [x0, #4592]
	ldr x2, [x0, #4888]
	str x2, [x0, #4600]
	ldr x2, [x0, #4896]
	str x2, [x0, #4608]
	ldr x2, [x0, #4904]
	str x2, [x0, #4616]
	lsr x16, x4, #63
	sub x16, x12, x16
	lsr x17, x5, #63
	sub x17, x12, x17
	ldr x2, [x0, #4624]
	mul x8, x4, x2
	umulh x10, x4, x2
	str x8, [x0, #4912]
	ldr x2, [x0, #4632]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4920]
	ldr x2, [x0, #4640]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4928]
	ldr x2, [x0, #4648]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4936]
	ldr x2, [x0, #4656]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4944]
	ldr x2, [x0, #4664]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4952]
	ldr x2, [x0, #4672]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4960]
	ldr x2, [x0, #4680]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4968]
	ldr x2, [x0, #4688]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4976]
	movz x10, #0, lsl #0
	ldr x2, [x0, #4696]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4912]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4912]
	ldr x2, [x0, #4704]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4920]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4920]
	ldr x2, [x0, #4712]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4928]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4928]
	ldr x2, [x0, #4720]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4936]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4936]
	ldr x2, [x0, #4728]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4944]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4944]
	ldr x2, [x0, #4736]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4952]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4952]
	ldr x2, [x0, #4744]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4960]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4960]
	ldr x2, [x0, #4752]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4968]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4968]
	ldr x2, [x0, #4760]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4976]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4976]
	ldr x3, [x0, #4920]
	ldr x2, [x0, #4624]
	and x2, x2, x16
	subs x3, x3, x2
	str x3, [x0, #4920]
	ldr x3, [x0, #4928]
	ldr x2, [x0, #4632]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4928]
	ldr x3, [x0, #4936]
	ldr x2, [x0, #4640]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4936]
	ldr x3, [x0, #4944]
	ldr x2, [x0, #4648]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4944]
	ldr x3, [x0, #4952]
	ldr x2, [x0, #4656]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4952]
	ldr x3, [x0, #4960]
	ldr x2, [x0, #4664]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4960]
	ldr x3, [x0, #4968]
	ldr x2, [x0, #4672]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4968]
	ldr x3, [x0, #4976]
	ldr x2, [x0, #4680]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4976]
	ldr x3, [x0, #4920]
	ldr x2, [x0, #4696]
	and x2, x2, x17
	subs x3, x3, x2
	str x3, [x0, #4920]
	ldr x3, [x0, #4928]
	ldr x2, [x0, #4704]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4928]
	ldr x3, [x0, #4936]
	ldr x2, [x0, #4712]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4936]
	ldr x3, [x0, #4944]
	ldr x2, [x0, #4720]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4944]
	ldr x3, [x0, #4952]
	ldr x2, [x0, #4728]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4952]
	ldr x3, [x0, #4960]
	ldr x2, [x0, #4736]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4960]
	ldr x3, [x0, #4968]
	ldr x2, [x0, #4744]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4968]
	ldr x3, [x0, #4976]
	ldr x2, [x0, #4752]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4976]
	ldr x2, [x0, #4912]
	ldr x17, [x0, #5296]
	mul x16, x2, x17
	ldr x3, [x0, #4976]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #4984]
	movz x10, #0, lsl #0
	ldr x2, [x0, #5104]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4912]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4912]
	ldr x2, [x0, #5112]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4920]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4920]
	ldr x2, [x0, #5120]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4928]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4928]
	ldr x2, [x0, #5128]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4936]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4936]
	ldr x2, [x0, #5136]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4944]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4944]
	ldr x2, [x0, #5144]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4952]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4952]
	ldr x2, [x0, #5152]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4960]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4960]
	ldr x2, [x0, #5160]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4968]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4968]
	ldr x3, [x0, #4976]
	adds x3, x3, x10
	str x3, [x0, #4976]
	ldr x3, [x0, #4984]
	adcs x3, x3, x12
	str x3, [x0, #4984]
	ldr x2, [x0, #4920]
	str x2, [x0, #4768]
	ldr x2, [x0, #4928]
	str x2, [x0, #4776]
	ldr x2, [x0, #4936]
	str x2, [x0, #4784]
	ldr x2, [x0, #4944]
	str x2, [x0, #4792]
	ldr x2, [x0, #4952]
	str x2, [x0, #4800]
	ldr x2, [x0, #4960]
	str x2, [x0, #4808]
	ldr x2, [x0, #4968]
	str x2, [x0, #4816]
	ldr x2, [x0, #4976]
	str x2, [x0, #4824]
	ldr x2, [x0, #4984]
	str x2, [x0, #4832]
	lsr x16, x6, #63
	sub x16, x12, x16
	lsr x17, x7, #63
	sub x17, x12, x17
	ldr x2, [x0, #4624]
	mul x8, x6, x2
	umulh x10, x6, x2
	str x8, [x0, #4912]
	ldr x2, [x0, #4632]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4920]
	ldr x2, [x0, #4640]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4928]
	ldr x2, [x0, #4648]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4936]
	ldr x2, [x0, #4656]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4944]
	ldr x2, [x0, #4664]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4952]
	ldr x2, [x0, #4672]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4960]
	ldr x2, [x0, #4680]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4968]
	ldr x2, [x0, #4688]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #4976]
	movz x10, #0, lsl #0
	ldr x2, [x0, #4696]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4912]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4912]
	ldr x2, [x0, #4704]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4920]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4920]
	ldr x2, [x0, #4712]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4928]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4928]
	ldr x2, [x0, #4720]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4936]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4936]
	ldr x2, [x0, #4728]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4944]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4944]
	ldr x2, [x0, #4736]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4952]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4952]
	ldr x2, [x0, #4744]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4960]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4960]
	ldr x2, [x0, #4752]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4968]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4968]
	ldr x2, [x0, #4760]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4976]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4976]
	ldr x3, [x0, #4920]
	ldr x2, [x0, #4624]
	and x2, x2, x16
	subs x3, x3, x2
	str x3, [x0, #4920]
	ldr x3, [x0, #4928]
	ldr x2, [x0, #4632]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4928]
	ldr x3, [x0, #4936]
	ldr x2, [x0, #4640]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4936]
	ldr x3, [x0, #4944]
	ldr x2, [x0, #4648]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4944]
	ldr x3, [x0, #4952]
	ldr x2, [x0, #4656]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4952]
	ldr x3, [x0, #4960]
	ldr x2, [x0, #4664]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4960]
	ldr x3, [x0, #4968]
	ldr x2, [x0, #4672]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4968]
	ldr x3, [x0, #4976]
	ldr x2, [x0, #4680]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #4976]
	ldr x3, [x0, #4920]
	ldr x2, [x0, #4696]
	and x2, x2, x17
	subs x3, x3, x2
	str x3, [x0, #4920]
	ldr x3, [x0, #4928]
	ldr x2, [x0, #4704]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4928]
	ldr x3, [x0, #4936]
	ldr x2, [x0, #4712]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4936]
	ldr x3, [x0, #4944]
	ldr x2, [x0, #4720]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4944]
	ldr x3, [x0, #4952]
	ldr x2, [x0, #4728]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4952]
	ldr x3, [x0, #4960]
	ldr x2, [x0, #4736]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4960]
	ldr x3, [x0, #4968]
	ldr x2, [x0, #4744]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4968]
	ldr x3, [x0, #4976]
	ldr x2, [x0, #4752]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #4976]
	ldr x2, [x0, #4912]
	ldr x17, [x0, #5296]
	mul x16, x2, x17
	ldr x3, [x0, #4976]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #4984]
	movz x10, #0, lsl #0
	ldr x2, [x0, #5104]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4912]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4912]
	ldr x2, [x0, #5112]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4920]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4920]
	ldr x2, [x0, #5120]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4928]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4928]
	ldr x2, [x0, #5128]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4936]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4936]
	ldr x2, [x0, #5136]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4944]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4944]
	ldr x2, [x0, #5144]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4952]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4952]
	ldr x2, [x0, #5152]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4960]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4960]
	ldr x2, [x0, #5160]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4968]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4968]
	ldr x3, [x0, #4976]
	adds x3, x3, x10
	str x3, [x0, #4976]
	ldr x3, [x0, #4984]
	adcs x3, x3, x12
	str x3, [x0, #4984]
	ldr x2, [x0, #4920]
	str x2, [x0, #4696]
	ldr x2, [x0, #4928]
	str x2, [x0, #4704]
	ldr x2, [x0, #4936]
	str x2, [x0, #4712]
	ldr x2, [x0, #4944]
	str x2, [x0, #4720]
	ldr x2, [x0, #4952]
	str x2, [x0, #4728]
	ldr x2, [x0, #4960]
	str x2, [x0, #4736]
	ldr x2, [x0, #4968]
	str x2, [x0, #4744]
	ldr x2, [x0, #4976]
	str x2, [x0, #4752]
	ldr x2, [x0, #4984]
	str x2, [x0, #4760]
	ldr x2, [x0, #4768]
	str x2, [x0, #4624]
	ldr x2, [x0, #4776]
	str x2, [x0, #4632]
	ldr x2, [x0, #4784]
	str x2, [x0, #4640]
	ldr x2, [x0, #4792]
	str x2, [x0, #4648]
	ldr x2, [x0, #4800]
	str x2, [x0, #4656]
	ldr x2, [x0, #4808]
	str x2, [x0, #4664]
	ldr x2, [x0, #4816]
	str x2, [x0, #4672]
	ldr x2, [x0, #4824]
	str x2, [x0, #4680]
	ldr x2, [x0, #4832]
	str x2, [x0, #4688]
	cbnz x19, 20b
	movz x12, #0, lsl #0
	ldr x3, [x0, #4688]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #4624]
	ldr x2, [x0, #5104]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #4624]
	ldr x3, [x0, #4632]
	ldr x2, [x0, #5112]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4632]
	ldr x3, [x0, #4640]
	ldr x2, [x0, #5120]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4640]
	ldr x3, [x0, #4648]
	ldr x2, [x0, #5128]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4648]
	ldr x3, [x0, #4656]
	ldr x2, [x0, #5136]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4656]
	ldr x3, [x0, #4664]
	ldr x2, [x0, #5144]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4664]
	ldr x3, [x0, #4672]
	ldr x2, [x0, #5152]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4672]
	ldr x3, [x0, #4680]
	ldr x2, [x0, #5160]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4680]
	ldr x3, [x0, #4688]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #4688]
	ldr x3, [x0, #4624]
	ldr x2, [x0, #5104]
	subs x3, x3, x2
	str x3, [x0, #4624]
	ldr x3, [x0, #4632]
	ldr x2, [x0, #5112]
	sbcs x3, x3, x2
	str x3, [x0, #4632]
	ldr x3, [x0, #4640]
	ldr x2, [x0, #5120]
	sbcs x3, x3, x2
	str x3, [x0, #4640]
	ldr x3, [x0, #4648]
	ldr x2, [x0, #5128]
	sbcs x3, x3, x2
	str x3, [x0, #4648]
	ldr x3, [x0, #4656]
	ldr x2, [x0, #5136]
	sbcs x3, x3, x2
	str x3, [x0, #4656]
	ldr x3, [x0, #4664]
	ldr x2, [x0, #5144]
	sbcs x3, x3, x2
	str x3, [x0, #4664]
	ldr x3, [x0, #4672]
	ldr x2, [x0, #5152]
	sbcs x3, x3, x2
	str x3, [x0, #4672]
	ldr x3, [x0, #4680]
	ldr x2, [x0, #5160]
	sbcs x3, x3, x2
	str x3, [x0, #4680]
	ldr x3, [x0, #4688]
	add x2, x12, x12
	sbcs x3, x3, x2
	str x3, [x0, #4688]
	ldr x3, [x0, #4688]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #4624]
	ldr x2, [x0, #5104]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #4624]
	ldr x3, [x0, #4632]
	ldr x2, [x0, #5112]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4632]
	ldr x3, [x0, #4640]
	ldr x2, [x0, #5120]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4640]
	ldr x3, [x0, #4648]
	ldr x2, [x0, #5128]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4648]
	ldr x3, [x0, #4656]
	ldr x2, [x0, #5136]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4656]
	ldr x3, [x0, #4664]
	ldr x2, [x0, #5144]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4664]
	ldr x3, [x0, #4672]
	ldr x2, [x0, #5152]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4672]
	ldr x3, [x0, #4680]
	ldr x2, [x0, #5160]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4680]
	ldr x3, [x0, #4688]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #4688]
	str x12, [x0, #4552]
	str x12, [x0, #4560]
	str x12, [x0, #4568]
	str x12, [x0, #4576]
	str x12, [x0, #4584]
	str x12, [x0, #4592]
	str x12, [x0, #4600]
	str x12, [x0, #4608]
	movz x7, #0, lsl #0
	ldr x8, [x0, #4552]
	ldr x9, [x0, #4560]
	ldr x10, [x0, #4568]
	ldr x11, [x0, #4576]
	ldr x12, [x0, #4584]
	ldr x13, [x0, #4592]
	ldr x14, [x0, #4600]
	ldr x15, [x0, #4608]
	ldr x2, [x0, #4624]
	subs x8, x8, x2
	ldr x2, [x0, #4632]
	sbcs x9, x9, x2
	ldr x2, [x0, #4640]
	sbcs x10, x10, x2
	ldr x2, [x0, #4648]
	sbcs x11, x11, x2
	ldr x2, [x0, #4656]
	sbcs x12, x12, x2
	ldr x2, [x0, #4664]
	sbcs x13, x13, x2
	ldr x2, [x0, #4672]
	sbcs x14, x14, x2
	ldr x2, [x0, #4680]
	sbcs x15, x15, x2
	sbc x17, x7, x7
	ldr x2, [x0, #5104]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #5112]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #5120]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #5128]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #5136]
	and x2, x2, x17
	adcs x12, x12, x2
	ldr x2, [x0, #5144]
	and x2, x2, x17
	adcs x13, x13, x2
	ldr x2, [x0, #5152]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #5160]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x0, #1920]
	str x9, [x0, #1928]
	str x10, [x0, #1936]
	str x11, [x0, #1944]
	str x12, [x0, #1952]
	str x13, [x0, #1960]
	str x14, [x0, #1968]
	str x15, [x0, #1976]
	movz x12, #0, lsl #0
	ldr x3, [x0, #4544]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #4624]
	ldr x2, [x0, #1920]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1920]
	ldr x1, [x0, #4632]
	ldr x2, [x0, #1928]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1928]
	ldr x1, [x0, #4640]
	ldr x2, [x0, #1936]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1936]
	ldr x1, [x0, #4648]
	ldr x2, [x0, #1944]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1944]
	ldr x1, [x0, #4656]
	ldr x2, [x0, #1952]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1952]
	ldr x1, [x0, #4664]
	ldr x2, [x0, #1960]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1960]
	ldr x1, [x0, #4672]
	ldr x2, [x0, #1968]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1968]
	ldr x1, [x0, #4680]
	ldr x2, [x0, #1976]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1976]
	ldr x19, [x0, #5056]
	ldr x21, [x0, #5064]
	ldr x22, [x0, #5072]
	ldr x23, [x0, #5080]
	ldr x24, [x0, #5088]
	ldr x25, [x0, #5096]
	ret
	.p2align 6
