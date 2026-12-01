// The functions of `src/internal/vg_aes_ccm_seal_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_ccm_seal_core:
	sub sp, sp, #2592
	add x16, sp, #0
	ldr x17, [sp, #2592]
	str x17, [x16, #0]
	ldr x17, [sp, #2600]
	str x17, [x16, #8]
	add x17, sp, #32
	str x17, [x16, #16]
	ldr x9, [sp, #16]
	ldr x10, [sp, #8]
	ldr x11, [sp, #0]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
	str x19, [x9, #128]
	add x19, x9, #0
	add x20, x10, #0
	add x21, x0, #0
	add x22, x1, #0
	str x4, [x19, #216]
	str x5, [x19, #224]
	str x3, [x19, #232]
	str x11, [x19, #240]
	add x27, x6, #0
	add x28, x7, #0
	movz x9, #0, lsl #0
	str x9, [x19, #48]
	str x9, [x19, #56]
	movz x9, #14, lsl #0
	sub x9, x9, x3
	strb w9, [x19, #48]
	add x11, x19, #49
	add x12, x2, #0
	add x13, x3, #0
20:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 20b
	ldr x23, [x19, #216]
	ldr x24, [x19, #224]
	sub x9, x20, #2
	lsl x9, x9, #2
	ldr x10, [x19, #232]
	movz x11, #14, lsl #0
	sub x11, x11, x10
	add x9, x9, x11
	cbz x24, 21f
	add x9, x9, #64
21:
	ldr x10, [x19, #48]
	ldr x11, [x19, #56]
	str x10, [x19, #32]
	strb w9, [x19, #32]
	rev x12, x28
	orr x11, x11, x12
	str x11, [x19, #40]
	movz x9, #0, lsl #0
	str x9, [x19, #0]
	str x9, [x19, #8]
	add x0, x21, #0
	add x1, x22, #0
	add x2, x19, #0
	add x5, x19, #384
	add x3, x19, #32
	movz x4, #1, lsl #0
	bl {vg_cmac_aes_update_core}
	cbz x24, 22f
	movz x9, #0, lsl #0
	str x9, [x19, #32]
	str x9, [x19, #40]
	lsr x9, x24, #32
	cbz x9, 23f
	movz x9, #65535, lsl #0
	str x9, [x19, #32]
	rev x9, x24
	add x10, x19, #34
	str x9, [x10, #0]
	movz x25, #10, lsl #0
	b 24f
23:
	lsr x9, x24, #8
	sub x9, x9, #255
	lsr x9, x9, #63
	cbz x9, 25f
	rev x9, x24
	lsr x9, x9, #48
	str x9, [x19, #32]
	movz x25, #2, lsl #0
	b 26f
25:
	rev x9, x24
	lsr x9, x9, #16
	movz x10, #65279, lsl #0
	orr x9, x9, x10
	str x9, [x19, #32]
	movz x25, #6, lsl #0
26:
24:
	movz x9, #16, lsl #0
	sub x9, x9, x25
	lsr x10, x24, #4
	cbnz x10, 27f
	sub x11, x9, x24
	lsr x11, x11, #63
	cbz x11, 29f
	add x10, x9, #0
	b 210f
29:
	add x10, x24, #0
210:
	b 28f
27:
	add x10, x9, #0
28:
	add x11, x19, x25
	add x11, x11, #32
	add x12, x23, #0
	add x13, x10, #0
211:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 211b
	add x23, x23, x10
	sub x24, x24, x10
	add x0, x21, #0
	add x1, x22, #0
	add x2, x19, #0
	add x5, x19, #384
	add x3, x19, #32
	movz x4, #1, lsl #0
	bl {vg_cmac_aes_update_core}
	add x0, x21, #0
	add x1, x22, #0
	add x2, x19, #0
	add x5, x19, #384
	add x3, x23, #0
	lsr x4, x24, #4
	bl {vg_cmac_aes_update_core}
	movz x9, #15, lsl #0
	and x13, x24, x9
	cbz x13, 212f
	movz x9, #0, lsl #0
	str x9, [x19, #32]
	str x9, [x19, #40]
	lsr x10, x24, #4
	lsl x10, x10, #4
	add x12, x23, x10
	add x11, x19, #32
213:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 213b
	add x0, x21, #0
	add x1, x22, #0
	add x2, x19, #0
	add x5, x19, #384
	add x3, x19, #32
	movz x4, #1, lsl #0
	bl {vg_cmac_aes_update_core}
212:
22:
	add x23, x27, #0
	add x24, x28, #0
	add x0, x21, #0
	add x1, x22, #0
	add x2, x19, #0
	add x5, x19, #384
	add x3, x23, #0
	lsr x4, x24, #4
	bl {vg_cmac_aes_update_core}
	movz x9, #15, lsl #0
	and x13, x24, x9
	cbz x13, 214f
	movz x9, #0, lsl #0
	str x9, [x19, #32]
	str x9, [x19, #40]
	lsr x10, x24, #4
	lsl x10, x10, #4
	add x12, x23, x10
	add x11, x19, #32
215:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 215b
	add x0, x21, #0
	add x1, x22, #0
	add x2, x19, #0
	add x5, x19, #384
	add x3, x19, #32
	movz x4, #1, lsl #0
	bl {vg_cmac_aes_update_core}
214:
	movz x9, #0, lsl #0
	ldr x10, [x19, #48]
	ldr x11, [x19, #56]
	str x10, [x19, #64]
	rev x9, x9
	orr x11, x11, x9
	str x11, [x19, #72]
	add x0, x21, #0
	add x1, x22, #0
	add x2, x19, #64
	add x5, x19, #384
	add x3, x19, #0
	movz x4, #1, lsl #0
	umov x16, v8.d[0]
	blr x16
	add x23, x27, #0
	lsr x24, x28, #4
	movz x25, #1, lsl #0
	cbz x24, 216f
217:
	add w9, w25, #0
	movz x10, #1, lsl #32
	sub x10, x10, x9
	sub x11, x24, x10
	lsr x11, x11, #63
	cbz x11, 218f
	add x26, x24, #0
	b 219f
218:
	add x26, x10, #0
219:
	add x9, x25, #0
	ldr x10, [x19, #48]
	ldr x11, [x19, #56]
	str x10, [x19, #64]
	rev x9, x9
	orr x11, x11, x9
	str x11, [x19, #72]
	add x0, x21, #0
	add x1, x22, #0
	add x2, x19, #64
	add x5, x19, #384
	add x3, x23, #0
	add x4, x26, #0
	umov x16, v8.d[0]
	blr x16
	sub x24, x24, x26
	add x25, x25, x26
	lsl x9, x26, #4
	add x23, x23, x9
	cbnz x24, 217b
216:
	movz x9, #15, lsl #0
	and x26, x28, x9
	cbz x26, 220f
	add x9, x25, #0
	ldr x10, [x19, #48]
	ldr x11, [x19, #56]
	str x10, [x19, #64]
	rev x9, x9
	orr x11, x11, x9
	str x11, [x19, #72]
	movz x9, #0, lsl #0
	str x9, [x19, #80]
	str x9, [x19, #88]
	add x0, x21, #0
	add x1, x22, #0
	add x2, x19, #64
	add x5, x19, #384
	add x3, x19, #80
	movz x4, #1, lsl #0
	umov x16, v8.d[0]
	blr x16
	add x11, x19, #80
	add x12, x23, #0
	add x13, x26, #0
221:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 221b
220:
	ldr x11, [x19, #240]
	add x12, x19, #0
	add x13, x20, #0
222:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 222b
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #2592
	ret
	.p2align 6
