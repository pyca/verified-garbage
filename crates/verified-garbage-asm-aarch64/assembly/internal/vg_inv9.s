// The functions of `src/internal/vg_inv9.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv9:
	str x19, [x0, #5680]
	str x21, [x0, #5688]
	str x22, [x0, #5696]
	str x23, [x0, #5704]
	str x24, [x0, #5712]
	str x25, [x0, #5720]
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	movz x1, #1, lsl #0
	movz x19, #23, lsl #0
	ldr x2, [x0, #5728]
	str x2, [x0, #5032]
	ldr x2, [x0, #5736]
	str x2, [x0, #5040]
	ldr x2, [x0, #5744]
	str x2, [x0, #5048]
	ldr x2, [x0, #5752]
	str x2, [x0, #5056]
	ldr x2, [x0, #5760]
	str x2, [x0, #5064]
	ldr x2, [x0, #5768]
	str x2, [x0, #5072]
	ldr x2, [x0, #5776]
	str x2, [x0, #5080]
	ldr x2, [x0, #5784]
	str x2, [x0, #5088]
	ldr x2, [x0, #5792]
	str x2, [x0, #5096]
	str x12, [x0, #5104]
	ldr x2, [x0, #5800]
	str x2, [x0, #5112]
	ldr x2, [x0, #5808]
	str x2, [x0, #5120]
	ldr x2, [x0, #5816]
	str x2, [x0, #5128]
	ldr x2, [x0, #5824]
	str x2, [x0, #5136]
	ldr x2, [x0, #5832]
	str x2, [x0, #5144]
	ldr x2, [x0, #5840]
	str x2, [x0, #5152]
	ldr x2, [x0, #5848]
	str x2, [x0, #5160]
	ldr x2, [x0, #5856]
	str x2, [x0, #5168]
	ldr x2, [x0, #5864]
	str x2, [x0, #5176]
	str x12, [x0, #5184]
	str x12, [x0, #5192]
	str x12, [x0, #5200]
	str x12, [x0, #5208]
	str x12, [x0, #5216]
	str x12, [x0, #5224]
	str x12, [x0, #5232]
	str x12, [x0, #5240]
	str x12, [x0, #5248]
	str x12, [x0, #5256]
	str x12, [x0, #5264]
	ldr x2, [x0, #5872]
	str x2, [x0, #5272]
	ldr x2, [x0, #5880]
	str x2, [x0, #5280]
	ldr x2, [x0, #5888]
	str x2, [x0, #5288]
	ldr x2, [x0, #5896]
	str x2, [x0, #5296]
	ldr x2, [x0, #5904]
	str x2, [x0, #5304]
	ldr x2, [x0, #5912]
	str x2, [x0, #5312]
	ldr x2, [x0, #5920]
	str x2, [x0, #5320]
	ldr x2, [x0, #5928]
	str x2, [x0, #5328]
	ldr x2, [x0, #5936]
	str x2, [x0, #5336]
	str x12, [x0, #5344]
20:
	sub x19, x19, #1
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	ldr x2, [x0, #5032]
	ldr x3, [x0, #5112]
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
	ldr x2, [x0, #5032]
	mul x8, x4, x2
	umulh x10, x4, x2
	str x8, [x0, #5512]
	ldr x2, [x0, #5040]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5520]
	ldr x2, [x0, #5048]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5528]
	ldr x2, [x0, #5056]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5536]
	ldr x2, [x0, #5064]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5544]
	ldr x2, [x0, #5072]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5552]
	ldr x2, [x0, #5080]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5560]
	ldr x2, [x0, #5088]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5568]
	ldr x2, [x0, #5096]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5576]
	ldr x2, [x0, #5104]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5584]
	movz x10, #0, lsl #0
	ldr x2, [x0, #5112]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5512]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5512]
	ldr x2, [x0, #5120]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5520]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5520]
	ldr x2, [x0, #5128]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5528]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5528]
	ldr x2, [x0, #5136]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5536]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5536]
	ldr x2, [x0, #5144]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5544]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5544]
	ldr x2, [x0, #5152]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5552]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5552]
	ldr x2, [x0, #5160]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5560]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5560]
	ldr x2, [x0, #5168]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5568]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5568]
	ldr x2, [x0, #5176]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5576]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5576]
	ldr x2, [x0, #5184]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5584]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5584]
	ldr x3, [x0, #5520]
	ldr x2, [x0, #5032]
	and x2, x2, x16
	subs x3, x3, x2
	str x3, [x0, #5520]
	ldr x3, [x0, #5528]
	ldr x2, [x0, #5040]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5528]
	ldr x3, [x0, #5536]
	ldr x2, [x0, #5048]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5536]
	ldr x3, [x0, #5544]
	ldr x2, [x0, #5056]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5544]
	ldr x3, [x0, #5552]
	ldr x2, [x0, #5064]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5552]
	ldr x3, [x0, #5560]
	ldr x2, [x0, #5072]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5560]
	ldr x3, [x0, #5568]
	ldr x2, [x0, #5080]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5568]
	ldr x3, [x0, #5576]
	ldr x2, [x0, #5088]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5576]
	ldr x3, [x0, #5584]
	ldr x2, [x0, #5096]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5584]
	ldr x3, [x0, #5520]
	ldr x2, [x0, #5112]
	and x2, x2, x17
	subs x3, x3, x2
	str x3, [x0, #5520]
	ldr x3, [x0, #5528]
	ldr x2, [x0, #5120]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5528]
	ldr x3, [x0, #5536]
	ldr x2, [x0, #5128]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5536]
	ldr x3, [x0, #5544]
	ldr x2, [x0, #5136]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5544]
	ldr x3, [x0, #5552]
	ldr x2, [x0, #5144]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5552]
	ldr x3, [x0, #5560]
	ldr x2, [x0, #5152]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5560]
	ldr x3, [x0, #5568]
	ldr x2, [x0, #5160]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5568]
	ldr x3, [x0, #5576]
	ldr x2, [x0, #5168]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5576]
	ldr x3, [x0, #5584]
	ldr x2, [x0, #5176]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5584]
	ldr x2, [x0, #5512]
	ldr x3, [x0, #5520]
	extr x8, x3, x2, #59
	str x8, [x0, #5352]
	ldr x2, [x0, #5520]
	ldr x3, [x0, #5528]
	extr x8, x3, x2, #59
	str x8, [x0, #5360]
	ldr x2, [x0, #5528]
	ldr x3, [x0, #5536]
	extr x8, x3, x2, #59
	str x8, [x0, #5368]
	ldr x2, [x0, #5536]
	ldr x3, [x0, #5544]
	extr x8, x3, x2, #59
	str x8, [x0, #5376]
	ldr x2, [x0, #5544]
	ldr x3, [x0, #5552]
	extr x8, x3, x2, #59
	str x8, [x0, #5384]
	ldr x2, [x0, #5552]
	ldr x3, [x0, #5560]
	extr x8, x3, x2, #59
	str x8, [x0, #5392]
	ldr x2, [x0, #5560]
	ldr x3, [x0, #5568]
	extr x8, x3, x2, #59
	str x8, [x0, #5400]
	ldr x2, [x0, #5568]
	ldr x3, [x0, #5576]
	extr x8, x3, x2, #59
	str x8, [x0, #5408]
	ldr x2, [x0, #5576]
	ldr x3, [x0, #5584]
	extr x8, x3, x2, #59
	str x8, [x0, #5416]
	ldr x3, [x0, #5584]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #5424]
	lsr x16, x6, #63
	sub x16, x12, x16
	lsr x17, x7, #63
	sub x17, x12, x17
	ldr x2, [x0, #5032]
	mul x8, x6, x2
	umulh x10, x6, x2
	str x8, [x0, #5512]
	ldr x2, [x0, #5040]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5520]
	ldr x2, [x0, #5048]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5528]
	ldr x2, [x0, #5056]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5536]
	ldr x2, [x0, #5064]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5544]
	ldr x2, [x0, #5072]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5552]
	ldr x2, [x0, #5080]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5560]
	ldr x2, [x0, #5088]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5568]
	ldr x2, [x0, #5096]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5576]
	ldr x2, [x0, #5104]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5584]
	movz x10, #0, lsl #0
	ldr x2, [x0, #5112]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5512]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5512]
	ldr x2, [x0, #5120]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5520]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5520]
	ldr x2, [x0, #5128]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5528]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5528]
	ldr x2, [x0, #5136]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5536]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5536]
	ldr x2, [x0, #5144]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5544]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5544]
	ldr x2, [x0, #5152]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5552]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5552]
	ldr x2, [x0, #5160]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5560]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5560]
	ldr x2, [x0, #5168]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5568]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5568]
	ldr x2, [x0, #5176]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5576]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5576]
	ldr x2, [x0, #5184]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5584]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5584]
	ldr x3, [x0, #5520]
	ldr x2, [x0, #5032]
	and x2, x2, x16
	subs x3, x3, x2
	str x3, [x0, #5520]
	ldr x3, [x0, #5528]
	ldr x2, [x0, #5040]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5528]
	ldr x3, [x0, #5536]
	ldr x2, [x0, #5048]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5536]
	ldr x3, [x0, #5544]
	ldr x2, [x0, #5056]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5544]
	ldr x3, [x0, #5552]
	ldr x2, [x0, #5064]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5552]
	ldr x3, [x0, #5560]
	ldr x2, [x0, #5072]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5560]
	ldr x3, [x0, #5568]
	ldr x2, [x0, #5080]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5568]
	ldr x3, [x0, #5576]
	ldr x2, [x0, #5088]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5576]
	ldr x3, [x0, #5584]
	ldr x2, [x0, #5096]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5584]
	ldr x3, [x0, #5520]
	ldr x2, [x0, #5112]
	and x2, x2, x17
	subs x3, x3, x2
	str x3, [x0, #5520]
	ldr x3, [x0, #5528]
	ldr x2, [x0, #5120]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5528]
	ldr x3, [x0, #5536]
	ldr x2, [x0, #5128]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5536]
	ldr x3, [x0, #5544]
	ldr x2, [x0, #5136]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5544]
	ldr x3, [x0, #5552]
	ldr x2, [x0, #5144]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5552]
	ldr x3, [x0, #5560]
	ldr x2, [x0, #5152]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5560]
	ldr x3, [x0, #5568]
	ldr x2, [x0, #5160]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5568]
	ldr x3, [x0, #5576]
	ldr x2, [x0, #5168]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5576]
	ldr x3, [x0, #5584]
	ldr x2, [x0, #5176]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5584]
	ldr x2, [x0, #5512]
	ldr x3, [x0, #5520]
	extr x8, x3, x2, #59
	str x8, [x0, #5432]
	ldr x2, [x0, #5520]
	ldr x3, [x0, #5528]
	extr x8, x3, x2, #59
	str x8, [x0, #5440]
	ldr x2, [x0, #5528]
	ldr x3, [x0, #5536]
	extr x8, x3, x2, #59
	str x8, [x0, #5448]
	ldr x2, [x0, #5536]
	ldr x3, [x0, #5544]
	extr x8, x3, x2, #59
	str x8, [x0, #5456]
	ldr x2, [x0, #5544]
	ldr x3, [x0, #5552]
	extr x8, x3, x2, #59
	str x8, [x0, #5464]
	ldr x2, [x0, #5552]
	ldr x3, [x0, #5560]
	extr x8, x3, x2, #59
	str x8, [x0, #5472]
	ldr x2, [x0, #5560]
	ldr x3, [x0, #5568]
	extr x8, x3, x2, #59
	str x8, [x0, #5480]
	ldr x2, [x0, #5568]
	ldr x3, [x0, #5576]
	extr x8, x3, x2, #59
	str x8, [x0, #5488]
	ldr x2, [x0, #5576]
	ldr x3, [x0, #5584]
	extr x8, x3, x2, #59
	str x8, [x0, #5496]
	ldr x3, [x0, #5584]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #5504]
	ldr x2, [x0, #5352]
	str x2, [x0, #5032]
	ldr x2, [x0, #5360]
	str x2, [x0, #5040]
	ldr x2, [x0, #5368]
	str x2, [x0, #5048]
	ldr x2, [x0, #5376]
	str x2, [x0, #5056]
	ldr x2, [x0, #5384]
	str x2, [x0, #5064]
	ldr x2, [x0, #5392]
	str x2, [x0, #5072]
	ldr x2, [x0, #5400]
	str x2, [x0, #5080]
	ldr x2, [x0, #5408]
	str x2, [x0, #5088]
	ldr x2, [x0, #5416]
	str x2, [x0, #5096]
	ldr x2, [x0, #5424]
	str x2, [x0, #5104]
	ldr x2, [x0, #5432]
	str x2, [x0, #5112]
	ldr x2, [x0, #5440]
	str x2, [x0, #5120]
	ldr x2, [x0, #5448]
	str x2, [x0, #5128]
	ldr x2, [x0, #5456]
	str x2, [x0, #5136]
	ldr x2, [x0, #5464]
	str x2, [x0, #5144]
	ldr x2, [x0, #5472]
	str x2, [x0, #5152]
	ldr x2, [x0, #5480]
	str x2, [x0, #5160]
	ldr x2, [x0, #5488]
	str x2, [x0, #5168]
	ldr x2, [x0, #5496]
	str x2, [x0, #5176]
	ldr x2, [x0, #5504]
	str x2, [x0, #5184]
	lsr x16, x4, #63
	sub x16, x12, x16
	lsr x17, x5, #63
	sub x17, x12, x17
	ldr x2, [x0, #5192]
	mul x8, x4, x2
	umulh x10, x4, x2
	str x8, [x0, #5512]
	ldr x2, [x0, #5200]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5520]
	ldr x2, [x0, #5208]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5528]
	ldr x2, [x0, #5216]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5536]
	ldr x2, [x0, #5224]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5544]
	ldr x2, [x0, #5232]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5552]
	ldr x2, [x0, #5240]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5560]
	ldr x2, [x0, #5248]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5568]
	ldr x2, [x0, #5256]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5576]
	ldr x2, [x0, #5264]
	mul x8, x4, x2
	umulh x9, x4, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5584]
	movz x10, #0, lsl #0
	ldr x2, [x0, #5272]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5512]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5512]
	ldr x2, [x0, #5280]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5520]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5520]
	ldr x2, [x0, #5288]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5528]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5528]
	ldr x2, [x0, #5296]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5536]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5536]
	ldr x2, [x0, #5304]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5544]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5544]
	ldr x2, [x0, #5312]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5552]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5552]
	ldr x2, [x0, #5320]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5560]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5560]
	ldr x2, [x0, #5328]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5568]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5568]
	ldr x2, [x0, #5336]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5576]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5576]
	ldr x2, [x0, #5344]
	mul x8, x5, x2
	umulh x9, x5, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5584]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5584]
	ldr x3, [x0, #5520]
	ldr x2, [x0, #5192]
	and x2, x2, x16
	subs x3, x3, x2
	str x3, [x0, #5520]
	ldr x3, [x0, #5528]
	ldr x2, [x0, #5200]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5528]
	ldr x3, [x0, #5536]
	ldr x2, [x0, #5208]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5536]
	ldr x3, [x0, #5544]
	ldr x2, [x0, #5216]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5544]
	ldr x3, [x0, #5552]
	ldr x2, [x0, #5224]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5552]
	ldr x3, [x0, #5560]
	ldr x2, [x0, #5232]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5560]
	ldr x3, [x0, #5568]
	ldr x2, [x0, #5240]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5568]
	ldr x3, [x0, #5576]
	ldr x2, [x0, #5248]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5576]
	ldr x3, [x0, #5584]
	ldr x2, [x0, #5256]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5584]
	ldr x3, [x0, #5520]
	ldr x2, [x0, #5272]
	and x2, x2, x17
	subs x3, x3, x2
	str x3, [x0, #5520]
	ldr x3, [x0, #5528]
	ldr x2, [x0, #5280]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5528]
	ldr x3, [x0, #5536]
	ldr x2, [x0, #5288]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5536]
	ldr x3, [x0, #5544]
	ldr x2, [x0, #5296]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5544]
	ldr x3, [x0, #5552]
	ldr x2, [x0, #5304]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5552]
	ldr x3, [x0, #5560]
	ldr x2, [x0, #5312]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5560]
	ldr x3, [x0, #5568]
	ldr x2, [x0, #5320]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5568]
	ldr x3, [x0, #5576]
	ldr x2, [x0, #5328]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5576]
	ldr x3, [x0, #5584]
	ldr x2, [x0, #5336]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5584]
	ldr x2, [x0, #5512]
	ldr x17, [x0, #5944]
	mul x16, x2, x17
	ldr x3, [x0, #5584]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #5592]
	movz x10, #0, lsl #0
	ldr x2, [x0, #5728]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5512]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5512]
	ldr x2, [x0, #5736]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5520]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5520]
	ldr x2, [x0, #5744]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5528]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5528]
	ldr x2, [x0, #5752]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5536]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5536]
	ldr x2, [x0, #5760]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5544]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5544]
	ldr x2, [x0, #5768]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5552]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5552]
	ldr x2, [x0, #5776]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5560]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5560]
	ldr x2, [x0, #5784]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5568]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5568]
	ldr x2, [x0, #5792]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5576]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5576]
	ldr x3, [x0, #5584]
	adds x3, x3, x10
	str x3, [x0, #5584]
	ldr x3, [x0, #5592]
	adcs x3, x3, x12
	str x3, [x0, #5592]
	ldr x2, [x0, #5520]
	str x2, [x0, #5352]
	ldr x2, [x0, #5528]
	str x2, [x0, #5360]
	ldr x2, [x0, #5536]
	str x2, [x0, #5368]
	ldr x2, [x0, #5544]
	str x2, [x0, #5376]
	ldr x2, [x0, #5552]
	str x2, [x0, #5384]
	ldr x2, [x0, #5560]
	str x2, [x0, #5392]
	ldr x2, [x0, #5568]
	str x2, [x0, #5400]
	ldr x2, [x0, #5576]
	str x2, [x0, #5408]
	ldr x2, [x0, #5584]
	str x2, [x0, #5416]
	ldr x2, [x0, #5592]
	str x2, [x0, #5424]
	lsr x16, x6, #63
	sub x16, x12, x16
	lsr x17, x7, #63
	sub x17, x12, x17
	ldr x2, [x0, #5192]
	mul x8, x6, x2
	umulh x10, x6, x2
	str x8, [x0, #5512]
	ldr x2, [x0, #5200]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5520]
	ldr x2, [x0, #5208]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5528]
	ldr x2, [x0, #5216]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5536]
	ldr x2, [x0, #5224]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5544]
	ldr x2, [x0, #5232]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5552]
	ldr x2, [x0, #5240]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5560]
	ldr x2, [x0, #5248]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5568]
	ldr x2, [x0, #5256]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5576]
	ldr x2, [x0, #5264]
	mul x8, x6, x2
	umulh x9, x6, x2
	adds x8, x8, x10
	adc x10, x9, x12
	str x8, [x0, #5584]
	movz x10, #0, lsl #0
	ldr x2, [x0, #5272]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5512]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5512]
	ldr x2, [x0, #5280]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5520]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5520]
	ldr x2, [x0, #5288]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5528]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5528]
	ldr x2, [x0, #5296]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5536]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5536]
	ldr x2, [x0, #5304]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5544]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5544]
	ldr x2, [x0, #5312]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5552]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5552]
	ldr x2, [x0, #5320]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5560]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5560]
	ldr x2, [x0, #5328]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5568]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5568]
	ldr x2, [x0, #5336]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5576]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5576]
	ldr x2, [x0, #5344]
	mul x8, x7, x2
	umulh x9, x7, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5584]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5584]
	ldr x3, [x0, #5520]
	ldr x2, [x0, #5192]
	and x2, x2, x16
	subs x3, x3, x2
	str x3, [x0, #5520]
	ldr x3, [x0, #5528]
	ldr x2, [x0, #5200]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5528]
	ldr x3, [x0, #5536]
	ldr x2, [x0, #5208]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5536]
	ldr x3, [x0, #5544]
	ldr x2, [x0, #5216]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5544]
	ldr x3, [x0, #5552]
	ldr x2, [x0, #5224]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5552]
	ldr x3, [x0, #5560]
	ldr x2, [x0, #5232]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5560]
	ldr x3, [x0, #5568]
	ldr x2, [x0, #5240]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5568]
	ldr x3, [x0, #5576]
	ldr x2, [x0, #5248]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5576]
	ldr x3, [x0, #5584]
	ldr x2, [x0, #5256]
	and x2, x2, x16
	sbcs x3, x3, x2
	str x3, [x0, #5584]
	ldr x3, [x0, #5520]
	ldr x2, [x0, #5272]
	and x2, x2, x17
	subs x3, x3, x2
	str x3, [x0, #5520]
	ldr x3, [x0, #5528]
	ldr x2, [x0, #5280]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5528]
	ldr x3, [x0, #5536]
	ldr x2, [x0, #5288]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5536]
	ldr x3, [x0, #5544]
	ldr x2, [x0, #5296]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5544]
	ldr x3, [x0, #5552]
	ldr x2, [x0, #5304]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5552]
	ldr x3, [x0, #5560]
	ldr x2, [x0, #5312]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5560]
	ldr x3, [x0, #5568]
	ldr x2, [x0, #5320]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5568]
	ldr x3, [x0, #5576]
	ldr x2, [x0, #5328]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5576]
	ldr x3, [x0, #5584]
	ldr x2, [x0, #5336]
	and x2, x2, x17
	sbcs x3, x3, x2
	str x3, [x0, #5584]
	ldr x2, [x0, #5512]
	ldr x17, [x0, #5944]
	mul x16, x2, x17
	ldr x3, [x0, #5584]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #5592]
	movz x10, #0, lsl #0
	ldr x2, [x0, #5728]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5512]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5512]
	ldr x2, [x0, #5736]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5520]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5520]
	ldr x2, [x0, #5744]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5528]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5528]
	ldr x2, [x0, #5752]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5536]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5536]
	ldr x2, [x0, #5760]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5544]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5544]
	ldr x2, [x0, #5768]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5552]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5552]
	ldr x2, [x0, #5776]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5560]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5560]
	ldr x2, [x0, #5784]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5568]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5568]
	ldr x2, [x0, #5792]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5576]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5576]
	ldr x3, [x0, #5584]
	adds x3, x3, x10
	str x3, [x0, #5584]
	ldr x3, [x0, #5592]
	adcs x3, x3, x12
	str x3, [x0, #5592]
	ldr x2, [x0, #5520]
	str x2, [x0, #5272]
	ldr x2, [x0, #5528]
	str x2, [x0, #5280]
	ldr x2, [x0, #5536]
	str x2, [x0, #5288]
	ldr x2, [x0, #5544]
	str x2, [x0, #5296]
	ldr x2, [x0, #5552]
	str x2, [x0, #5304]
	ldr x2, [x0, #5560]
	str x2, [x0, #5312]
	ldr x2, [x0, #5568]
	str x2, [x0, #5320]
	ldr x2, [x0, #5576]
	str x2, [x0, #5328]
	ldr x2, [x0, #5584]
	str x2, [x0, #5336]
	ldr x2, [x0, #5592]
	str x2, [x0, #5344]
	ldr x2, [x0, #5352]
	str x2, [x0, #5192]
	ldr x2, [x0, #5360]
	str x2, [x0, #5200]
	ldr x2, [x0, #5368]
	str x2, [x0, #5208]
	ldr x2, [x0, #5376]
	str x2, [x0, #5216]
	ldr x2, [x0, #5384]
	str x2, [x0, #5224]
	ldr x2, [x0, #5392]
	str x2, [x0, #5232]
	ldr x2, [x0, #5400]
	str x2, [x0, #5240]
	ldr x2, [x0, #5408]
	str x2, [x0, #5248]
	ldr x2, [x0, #5416]
	str x2, [x0, #5256]
	ldr x2, [x0, #5424]
	str x2, [x0, #5264]
	cbnz x19, 20b
	movz x12, #0, lsl #0
	ldr x3, [x0, #5264]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #5192]
	ldr x2, [x0, #5728]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #5192]
	ldr x3, [x0, #5200]
	ldr x2, [x0, #5736]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5200]
	ldr x3, [x0, #5208]
	ldr x2, [x0, #5744]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5208]
	ldr x3, [x0, #5216]
	ldr x2, [x0, #5752]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5216]
	ldr x3, [x0, #5224]
	ldr x2, [x0, #5760]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5224]
	ldr x3, [x0, #5232]
	ldr x2, [x0, #5768]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5232]
	ldr x3, [x0, #5240]
	ldr x2, [x0, #5776]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5240]
	ldr x3, [x0, #5248]
	ldr x2, [x0, #5784]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5248]
	ldr x3, [x0, #5256]
	ldr x2, [x0, #5792]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5256]
	ldr x3, [x0, #5264]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #5264]
	ldr x3, [x0, #5192]
	ldr x2, [x0, #5728]
	subs x3, x3, x2
	str x3, [x0, #5192]
	ldr x3, [x0, #5200]
	ldr x2, [x0, #5736]
	sbcs x3, x3, x2
	str x3, [x0, #5200]
	ldr x3, [x0, #5208]
	ldr x2, [x0, #5744]
	sbcs x3, x3, x2
	str x3, [x0, #5208]
	ldr x3, [x0, #5216]
	ldr x2, [x0, #5752]
	sbcs x3, x3, x2
	str x3, [x0, #5216]
	ldr x3, [x0, #5224]
	ldr x2, [x0, #5760]
	sbcs x3, x3, x2
	str x3, [x0, #5224]
	ldr x3, [x0, #5232]
	ldr x2, [x0, #5768]
	sbcs x3, x3, x2
	str x3, [x0, #5232]
	ldr x3, [x0, #5240]
	ldr x2, [x0, #5776]
	sbcs x3, x3, x2
	str x3, [x0, #5240]
	ldr x3, [x0, #5248]
	ldr x2, [x0, #5784]
	sbcs x3, x3, x2
	str x3, [x0, #5248]
	ldr x3, [x0, #5256]
	ldr x2, [x0, #5792]
	sbcs x3, x3, x2
	str x3, [x0, #5256]
	ldr x3, [x0, #5264]
	add x2, x12, x12
	sbcs x3, x3, x2
	str x3, [x0, #5264]
	ldr x3, [x0, #5264]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #5192]
	ldr x2, [x0, #5728]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #5192]
	ldr x3, [x0, #5200]
	ldr x2, [x0, #5736]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5200]
	ldr x3, [x0, #5208]
	ldr x2, [x0, #5744]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5208]
	ldr x3, [x0, #5216]
	ldr x2, [x0, #5752]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5216]
	ldr x3, [x0, #5224]
	ldr x2, [x0, #5760]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5224]
	ldr x3, [x0, #5232]
	ldr x2, [x0, #5768]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5232]
	ldr x3, [x0, #5240]
	ldr x2, [x0, #5776]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5240]
	ldr x3, [x0, #5248]
	ldr x2, [x0, #5784]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5248]
	ldr x3, [x0, #5256]
	ldr x2, [x0, #5792]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5256]
	ldr x3, [x0, #5264]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #5264]
	str x12, [x0, #5112]
	str x12, [x0, #5120]
	str x12, [x0, #5128]
	str x12, [x0, #5136]
	str x12, [x0, #5144]
	str x12, [x0, #5152]
	str x12, [x0, #5160]
	str x12, [x0, #5168]
	str x12, [x0, #5176]
	movz x7, #0, lsl #0
	ldr x8, [x0, #5112]
	ldr x9, [x0, #5120]
	ldr x10, [x0, #5128]
	ldr x11, [x0, #5136]
	ldr x12, [x0, #5144]
	ldr x13, [x0, #5152]
	ldr x14, [x0, #5160]
	ldr x15, [x0, #5168]
	ldr x21, [x0, #5176]
	ldr x2, [x0, #5192]
	subs x8, x8, x2
	ldr x2, [x0, #5200]
	sbcs x9, x9, x2
	ldr x2, [x0, #5208]
	sbcs x10, x10, x2
	ldr x2, [x0, #5216]
	sbcs x11, x11, x2
	ldr x2, [x0, #5224]
	sbcs x12, x12, x2
	ldr x2, [x0, #5232]
	sbcs x13, x13, x2
	ldr x2, [x0, #5240]
	sbcs x14, x14, x2
	ldr x2, [x0, #5248]
	sbcs x15, x15, x2
	ldr x2, [x0, #5256]
	sbcs x21, x21, x2
	sbc x17, x7, x7
	ldr x2, [x0, #5728]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #5736]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #5744]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #5752]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #5760]
	and x2, x2, x17
	adcs x12, x12, x2
	ldr x2, [x0, #5768]
	and x2, x2, x17
	adcs x13, x13, x2
	ldr x2, [x0, #5776]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #5784]
	and x2, x2, x17
	adcs x15, x15, x2
	ldr x2, [x0, #5792]
	and x2, x2, x17
	adcs x21, x21, x2
	str x8, [x0, #2152]
	str x9, [x0, #2160]
	str x10, [x0, #2168]
	str x11, [x0, #2176]
	str x12, [x0, #2184]
	str x13, [x0, #2192]
	str x14, [x0, #2200]
	str x15, [x0, #2208]
	str x21, [x0, #2216]
	movz x12, #0, lsl #0
	ldr x3, [x0, #5104]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #5192]
	ldr x2, [x0, #2152]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2152]
	ldr x1, [x0, #5200]
	ldr x2, [x0, #2160]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2160]
	ldr x1, [x0, #5208]
	ldr x2, [x0, #2168]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2168]
	ldr x1, [x0, #5216]
	ldr x2, [x0, #2176]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2176]
	ldr x1, [x0, #5224]
	ldr x2, [x0, #2184]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2184]
	ldr x1, [x0, #5232]
	ldr x2, [x0, #2192]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2192]
	ldr x1, [x0, #5240]
	ldr x2, [x0, #2200]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2200]
	ldr x1, [x0, #5248]
	ldr x2, [x0, #2208]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2208]
	ldr x1, [x0, #5256]
	ldr x2, [x0, #2216]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2216]
	ldr x19, [x0, #5680]
	ldr x21, [x0, #5688]
	ldr x22, [x0, #5696]
	ldr x23, [x0, #5704]
	ldr x24, [x0, #5712]
	ldr x25, [x0, #5720]
	ret
	.p2align 6
