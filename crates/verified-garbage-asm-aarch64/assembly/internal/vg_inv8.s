// The functions of `src/internal/vg_inv8.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv8:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #5056]
	str x21, [x0, #5064]
	str x22, [x0, #5072]
	str x23, [x0, #5080]
	str x24, [x0, #5088]
	str x25, [x0, #5096]
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	movz x1, #1, lsl #0
	movz x19, #20, lsl #0
	ldr x2, [x0, #5104]
	str x2, [x0, #4488]
	ldr x2, [x0, #5112]
	str x2, [x0, #4496]
	ldr x2, [x0, #5120]
	str x2, [x0, #4504]
	ldr x2, [x0, #5128]
	str x2, [x0, #4512]
	ldr x2, [x0, #5136]
	str x2, [x0, #4520]
	ldr x2, [x0, #5144]
	str x2, [x0, #4528]
	ldr x2, [x0, #5152]
	str x2, [x0, #4536]
	ldr x2, [x0, #5160]
	str x2, [x0, #4544]
	str x12, [x0, #4552]
	ldr x2, [x0, #5168]
	str x2, [x0, #4568]
	ldr x2, [x0, #5176]
	str x2, [x0, #4576]
	ldr x2, [x0, #5184]
	str x2, [x0, #4584]
	ldr x2, [x0, #5192]
	str x2, [x0, #4592]
	ldr x2, [x0, #5200]
	str x2, [x0, #4600]
	ldr x2, [x0, #5208]
	str x2, [x0, #4608]
	ldr x2, [x0, #5216]
	str x2, [x0, #4616]
	ldr x2, [x0, #5224]
	str x2, [x0, #4624]
	str x12, [x0, #4632]
	str x12, [x0, #4648]
	str x12, [x0, #4656]
	str x12, [x0, #4664]
	str x12, [x0, #4672]
	str x12, [x0, #4680]
	str x12, [x0, #4688]
	str x12, [x0, #4696]
	str x12, [x0, #4704]
	str x12, [x0, #4712]
	ldr x2, [x0, #5232]
	str x2, [x0, #4728]
	ldr x2, [x0, #5240]
	str x2, [x0, #4736]
	ldr x2, [x0, #5248]
	str x2, [x0, #4744]
	ldr x2, [x0, #5256]
	str x2, [x0, #4752]
	ldr x2, [x0, #5264]
	str x2, [x0, #4760]
	ldr x2, [x0, #5272]
	str x2, [x0, #4768]
	ldr x2, [x0, #5280]
	str x2, [x0, #4776]
	ldr x2, [x0, #5288]
	str x2, [x0, #4784]
	str x12, [x0, #4792]
	str x21, [x0, #4808]
	str x22, [x0, #4816]
	str x23, [x0, #4824]
	str x24, [x0, #4832]
	str x25, [x0, #4840]
20:
	sub x19, x19, #1
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	ldr x2, [x0, #4488]
	ldr x3, [x0, #4568]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #1, lsl #0
	mov v31.d[0], x30
	bl {vg_divsteps59}
	umov x30, v31.d[0]
	movz x24, #4480, lsl #0
	add x24, x24, x0
	movz x21, #4560, lsl #0
	add x21, x21, x0
	movz x22, #9, lsl #0
	mov v31.d[0], x30
	bl {vg_inv_fg}
	umov x30, v31.d[0]
	str x1, [x0, #4800]
	movz x21, #4720, lsl #0
	add x21, x21, x0
	movz x1, #5104, lsl #0
	add x1, x1, x0
	movz x22, #8, lsl #0
	ldr x8, [x0, #5296]
	movz x24, #4640, lsl #0
	add x0, x0, x24
	mov v31.d[0], x30
	bl {vg_inv_ab}
	umov x30, v31.d[0]
	movz x17, #4704, lsl #0
	sub x0, x0, x17
	ldr x1, [x0, #4800]
	cbnz x19, 20b
	ldr x21, [x0, #4808]
	ldr x22, [x0, #4816]
	ldr x23, [x0, #4824]
	ldr x24, [x0, #4832]
	ldr x25, [x0, #4840]
	movz x12, #0, lsl #0
	ldr x3, [x0, #4712]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #4648]
	ldr x2, [x0, #5104]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #4648]
	ldr x3, [x0, #4656]
	ldr x2, [x0, #5112]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4656]
	ldr x3, [x0, #4664]
	ldr x2, [x0, #5120]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4664]
	ldr x3, [x0, #4672]
	ldr x2, [x0, #5128]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4672]
	ldr x3, [x0, #4680]
	ldr x2, [x0, #5136]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4680]
	ldr x3, [x0, #4688]
	ldr x2, [x0, #5144]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4688]
	ldr x3, [x0, #4696]
	ldr x2, [x0, #5152]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4696]
	ldr x3, [x0, #4704]
	ldr x2, [x0, #5160]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4704]
	ldr x3, [x0, #4712]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #4712]
	ldr x3, [x0, #4648]
	ldr x2, [x0, #5104]
	subs x3, x3, x2
	str x3, [x0, #4648]
	ldr x3, [x0, #4656]
	ldr x2, [x0, #5112]
	sbcs x3, x3, x2
	str x3, [x0, #4656]
	ldr x3, [x0, #4664]
	ldr x2, [x0, #5120]
	sbcs x3, x3, x2
	str x3, [x0, #4664]
	ldr x3, [x0, #4672]
	ldr x2, [x0, #5128]
	sbcs x3, x3, x2
	str x3, [x0, #4672]
	ldr x3, [x0, #4680]
	ldr x2, [x0, #5136]
	sbcs x3, x3, x2
	str x3, [x0, #4680]
	ldr x3, [x0, #4688]
	ldr x2, [x0, #5144]
	sbcs x3, x3, x2
	str x3, [x0, #4688]
	ldr x3, [x0, #4696]
	ldr x2, [x0, #5152]
	sbcs x3, x3, x2
	str x3, [x0, #4696]
	ldr x3, [x0, #4704]
	ldr x2, [x0, #5160]
	sbcs x3, x3, x2
	str x3, [x0, #4704]
	ldr x3, [x0, #4712]
	add x2, x12, x12
	sbcs x3, x3, x2
	str x3, [x0, #4712]
	ldr x3, [x0, #4712]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #4648]
	ldr x2, [x0, #5104]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #4648]
	ldr x3, [x0, #4656]
	ldr x2, [x0, #5112]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4656]
	ldr x3, [x0, #4664]
	ldr x2, [x0, #5120]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4664]
	ldr x3, [x0, #4672]
	ldr x2, [x0, #5128]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4672]
	ldr x3, [x0, #4680]
	ldr x2, [x0, #5136]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4680]
	ldr x3, [x0, #4688]
	ldr x2, [x0, #5144]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4688]
	ldr x3, [x0, #4696]
	ldr x2, [x0, #5152]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4696]
	ldr x3, [x0, #4704]
	ldr x2, [x0, #5160]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4704]
	ldr x3, [x0, #4712]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #4712]
	str x12, [x0, #4568]
	str x12, [x0, #4576]
	str x12, [x0, #4584]
	str x12, [x0, #4592]
	str x12, [x0, #4600]
	str x12, [x0, #4608]
	str x12, [x0, #4616]
	str x12, [x0, #4624]
	movz x7, #0, lsl #0
	ldr x8, [x0, #4568]
	ldr x9, [x0, #4576]
	ldr x10, [x0, #4584]
	ldr x11, [x0, #4592]
	ldr x12, [x0, #4600]
	ldr x13, [x0, #4608]
	ldr x14, [x0, #4616]
	ldr x15, [x0, #4624]
	ldr x2, [x0, #4648]
	subs x8, x8, x2
	ldr x2, [x0, #4656]
	sbcs x9, x9, x2
	ldr x2, [x0, #4664]
	sbcs x10, x10, x2
	ldr x2, [x0, #4672]
	sbcs x11, x11, x2
	ldr x2, [x0, #4680]
	sbcs x12, x12, x2
	ldr x2, [x0, #4688]
	sbcs x13, x13, x2
	ldr x2, [x0, #4696]
	sbcs x14, x14, x2
	ldr x2, [x0, #4704]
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
	ldr x3, [x0, #4552]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #4648]
	ldr x2, [x0, #1920]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1920]
	ldr x1, [x0, #4656]
	ldr x2, [x0, #1928]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1928]
	ldr x1, [x0, #4664]
	ldr x2, [x0, #1936]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1936]
	ldr x1, [x0, #4672]
	ldr x2, [x0, #1944]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1944]
	ldr x1, [x0, #4680]
	ldr x2, [x0, #1952]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1952]
	ldr x1, [x0, #4688]
	ldr x2, [x0, #1960]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1960]
	ldr x1, [x0, #4696]
	ldr x2, [x0, #1968]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1968]
	ldr x1, [x0, #4704]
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
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
