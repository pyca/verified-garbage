// The functions of `src/internal/vg_inv9.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv9:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #5680]
	str x21, [x0, #5688]
	str x22, [x0, #5696]
	str x23, [x0, #5704]
	str x24, [x0, #5712]
	str x25, [x0, #5720]
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	movz x1, #1, lsl #0
	movz x19, #21, lsl #0
	ldr x2, [x0, #5728]
	str x2, [x0, #5040]
	ldr x2, [x0, #5736]
	str x2, [x0, #5048]
	ldr x2, [x0, #5744]
	str x2, [x0, #5056]
	ldr x2, [x0, #5752]
	str x2, [x0, #5064]
	ldr x2, [x0, #5760]
	str x2, [x0, #5072]
	ldr x2, [x0, #5768]
	str x2, [x0, #5080]
	ldr x2, [x0, #5776]
	str x2, [x0, #5088]
	ldr x2, [x0, #5784]
	str x2, [x0, #5096]
	ldr x2, [x0, #5792]
	str x2, [x0, #5104]
	str x12, [x0, #5112]
	ldr x2, [x0, #5800]
	str x2, [x0, #5128]
	ldr x2, [x0, #5808]
	str x2, [x0, #5136]
	ldr x2, [x0, #5816]
	str x2, [x0, #5144]
	ldr x2, [x0, #5824]
	str x2, [x0, #5152]
	ldr x2, [x0, #5832]
	str x2, [x0, #5160]
	ldr x2, [x0, #5840]
	str x2, [x0, #5168]
	ldr x2, [x0, #5848]
	str x2, [x0, #5176]
	ldr x2, [x0, #5856]
	str x2, [x0, #5184]
	ldr x2, [x0, #5864]
	str x2, [x0, #5192]
	str x12, [x0, #5200]
	str x12, [x0, #5216]
	str x12, [x0, #5224]
	str x12, [x0, #5232]
	str x12, [x0, #5240]
	str x12, [x0, #5248]
	str x12, [x0, #5256]
	str x12, [x0, #5264]
	str x12, [x0, #5272]
	str x12, [x0, #5280]
	str x12, [x0, #5288]
	ldr x2, [x0, #5872]
	str x2, [x0, #5304]
	ldr x2, [x0, #5880]
	str x2, [x0, #5312]
	ldr x2, [x0, #5888]
	str x2, [x0, #5320]
	ldr x2, [x0, #5896]
	str x2, [x0, #5328]
	ldr x2, [x0, #5904]
	str x2, [x0, #5336]
	ldr x2, [x0, #5912]
	str x2, [x0, #5344]
	ldr x2, [x0, #5920]
	str x2, [x0, #5352]
	ldr x2, [x0, #5928]
	str x2, [x0, #5360]
	ldr x2, [x0, #5936]
	str x2, [x0, #5368]
	str x12, [x0, #5376]
20:
	sub x19, x19, #1
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	ldr x2, [x0, #5040]
	ldr x3, [x0, #5128]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #1, lsl #0
	mov v31.d[0], x30
	bl {vg_divsteps59}
	umov x30, v31.d[0]
	movz x24, #5032, lsl #0
	add x24, x24, x0
	movz x21, #5120, lsl #0
	add x21, x21, x0
	movz x22, #10, lsl #0
	mov v31.d[0], x30
	bl {vg_inv_fg}
	umov x30, v31.d[0]
	str x1, [x0, #5384]
	movz x21, #5296, lsl #0
	add x21, x21, x0
	movz x1, #5728, lsl #0
	add x1, x1, x0
	movz x22, #9, lsl #0
	ldr x8, [x0, #5944]
	movz x24, #5208, lsl #0
	add x0, x0, x24
	mov v31.d[0], x30
	bl {vg_inv_ab}
	umov x30, v31.d[0]
	movz x17, #5280, lsl #0
	sub x0, x0, x17
	ldr x1, [x0, #5384]
	cbnz x19, 20b
	movz x12, #0, lsl #0
	ldr x3, [x0, #5288]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #5216]
	ldr x2, [x0, #5728]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #5216]
	ldr x3, [x0, #5224]
	ldr x2, [x0, #5736]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5224]
	ldr x3, [x0, #5232]
	ldr x2, [x0, #5744]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5232]
	ldr x3, [x0, #5240]
	ldr x2, [x0, #5752]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5240]
	ldr x3, [x0, #5248]
	ldr x2, [x0, #5760]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5248]
	ldr x3, [x0, #5256]
	ldr x2, [x0, #5768]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5256]
	ldr x3, [x0, #5264]
	ldr x2, [x0, #5776]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5264]
	ldr x3, [x0, #5272]
	ldr x2, [x0, #5784]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5272]
	ldr x3, [x0, #5280]
	ldr x2, [x0, #5792]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5280]
	ldr x3, [x0, #5288]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #5288]
	ldr x3, [x0, #5216]
	ldr x2, [x0, #5728]
	subs x3, x3, x2
	str x3, [x0, #5216]
	ldr x3, [x0, #5224]
	ldr x2, [x0, #5736]
	sbcs x3, x3, x2
	str x3, [x0, #5224]
	ldr x3, [x0, #5232]
	ldr x2, [x0, #5744]
	sbcs x3, x3, x2
	str x3, [x0, #5232]
	ldr x3, [x0, #5240]
	ldr x2, [x0, #5752]
	sbcs x3, x3, x2
	str x3, [x0, #5240]
	ldr x3, [x0, #5248]
	ldr x2, [x0, #5760]
	sbcs x3, x3, x2
	str x3, [x0, #5248]
	ldr x3, [x0, #5256]
	ldr x2, [x0, #5768]
	sbcs x3, x3, x2
	str x3, [x0, #5256]
	ldr x3, [x0, #5264]
	ldr x2, [x0, #5776]
	sbcs x3, x3, x2
	str x3, [x0, #5264]
	ldr x3, [x0, #5272]
	ldr x2, [x0, #5784]
	sbcs x3, x3, x2
	str x3, [x0, #5272]
	ldr x3, [x0, #5280]
	ldr x2, [x0, #5792]
	sbcs x3, x3, x2
	str x3, [x0, #5280]
	ldr x3, [x0, #5288]
	add x2, x12, x12
	sbcs x3, x3, x2
	str x3, [x0, #5288]
	ldr x3, [x0, #5288]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #5216]
	ldr x2, [x0, #5728]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #5216]
	ldr x3, [x0, #5224]
	ldr x2, [x0, #5736]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5224]
	ldr x3, [x0, #5232]
	ldr x2, [x0, #5744]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5232]
	ldr x3, [x0, #5240]
	ldr x2, [x0, #5752]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5240]
	ldr x3, [x0, #5248]
	ldr x2, [x0, #5760]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5248]
	ldr x3, [x0, #5256]
	ldr x2, [x0, #5768]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5256]
	ldr x3, [x0, #5264]
	ldr x2, [x0, #5776]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5264]
	ldr x3, [x0, #5272]
	ldr x2, [x0, #5784]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5272]
	ldr x3, [x0, #5280]
	ldr x2, [x0, #5792]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5280]
	ldr x3, [x0, #5288]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #5288]
	str x12, [x0, #5128]
	str x12, [x0, #5136]
	str x12, [x0, #5144]
	str x12, [x0, #5152]
	str x12, [x0, #5160]
	str x12, [x0, #5168]
	str x12, [x0, #5176]
	str x12, [x0, #5184]
	str x12, [x0, #5192]
	movz x7, #0, lsl #0
	ldr x8, [x0, #5128]
	ldr x9, [x0, #5136]
	ldr x10, [x0, #5144]
	ldr x11, [x0, #5152]
	ldr x12, [x0, #5160]
	ldr x13, [x0, #5168]
	ldr x14, [x0, #5176]
	ldr x15, [x0, #5184]
	ldr x21, [x0, #5192]
	ldr x2, [x0, #5216]
	subs x8, x8, x2
	ldr x2, [x0, #5224]
	sbcs x9, x9, x2
	ldr x2, [x0, #5232]
	sbcs x10, x10, x2
	ldr x2, [x0, #5240]
	sbcs x11, x11, x2
	ldr x2, [x0, #5248]
	sbcs x12, x12, x2
	ldr x2, [x0, #5256]
	sbcs x13, x13, x2
	ldr x2, [x0, #5264]
	sbcs x14, x14, x2
	ldr x2, [x0, #5272]
	sbcs x15, x15, x2
	ldr x2, [x0, #5280]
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
	ldr x3, [x0, #5112]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #5216]
	ldr x2, [x0, #2152]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2152]
	ldr x1, [x0, #5224]
	ldr x2, [x0, #2160]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2160]
	ldr x1, [x0, #5232]
	ldr x2, [x0, #2168]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2168]
	ldr x1, [x0, #5240]
	ldr x2, [x0, #2176]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2176]
	ldr x1, [x0, #5248]
	ldr x2, [x0, #2184]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2184]
	ldr x1, [x0, #5256]
	ldr x2, [x0, #2192]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2192]
	ldr x1, [x0, #5264]
	ldr x2, [x0, #2200]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2200]
	ldr x1, [x0, #5272]
	ldr x2, [x0, #2208]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2208]
	ldr x1, [x0, #5280]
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
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
