// The functions of `src/internal/vg_aes_gcm_siv_seal_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_siv_seal_core:
	sub sp, sp, #3824
	add x16, sp, #0
	add x17, sp, #16
	str x17, [x16, #0]
	ldr x9, [sp, #0]
	stp x20, x21, [x9, #136]
	stp x22, x23, [x9, #152]
	stp x24, x25, [x9, #168]
	stp x26, x27, [x9, #184]
	stp x28, x30, [x9, #200]
	str x19, [x9, #128]
	add x19, x9, #0
	add x20, x2, #0
	add x21, x0, #0
	add x22, x1, #0
	add x23, x3, #0
	add x24, x4, #0
	add x25, x5, #0
	add x26, x6, #0
	str x7, [x19, #216]
	movz x27, #0, lsl #0
20:
	ldr w9, [x20, #0]
	ldr w10, [x20, #4]
	ldr w11, [x20, #8]
	str w27, [x19, #112]
	str w9, [x19, #116]
	str w10, [x19, #120]
	str w11, [x19, #124]
	movz x9, #0, lsl #0
	str x9, [x19, #224]
	str x9, [x19, #232]
	add x0, x21, #0
	add x1, x22, #0
	add x2, x19, #112
	add x3, x19, #224
	movz x4, #1, lsl #0
	add x5, x19, #1760
	ldr x16, [sp, #3824]
	blr x16
	ldr x9, [x19, #224]
	lsl x10, x27, #3
	add x10, x19, x10
	str x9, [x10, #16]
	add x27, x27, #1
	lsr x10, x22, #1
	sub x10, x10, #1
	sub x10, x10, x27
	cbnz x10, 20b
	add x0, x19, #32
	sub x1, x22, #6
	lsl x1, x1, #2
	add x2, x19, #240
	add x3, x19, #1760
	bl {vg_aes_expand_key_scratch}
	ldr x9, [x19, #16]
	ldr x10, [x19, #24]
	movz x11, #1, lsl #0
	and x12, x9, x11
	movz x13, #0, lsl #0
	sub x12, x13, x12
	lsr x9, x9, #1
	and x13, x10, x11
	ror x13, x13, #1
	orr x9, x9, x13
	lsr x10, x10, #1
	movz x11, #57600, lsl #48
	and x11, x11, x12
	eor x10, x10, x11
	rev x10, x10
	rev x9, x9
	str x10, [x19, #64]
	str x9, [x19, #72]
	movz x9, #0, lsl #0
	str x9, [x19, #80]
	str x9, [x19, #88]
	add x27, x23, #0
	add x28, x24, #0
	lsr x9, x28, #4
	cbz x9, 21f
22:
	lsr x10, x28, #10
	cbz x10, 23f
	movz x10, #64, lsl #0
	b 24f
23:
	lsr x10, x28, #4
24:
	add x11, x27, #0
	add x14, x19, #480
	add x15, x10, #0
25:
	ldr x12, [x11, #0]
	ldr x13, [x11, #8]
	rev x12, x12
	rev x13, x13
	str x13, [x14, #0]
	str x12, [x14, #8]
	add x11, x11, #16
	add x14, x14, #16
	sub x15, x15, #1
	cbnz x15, 25b
	lsl x9, x10, #4
	add x27, x27, x9
	sub x28, x28, x9
	add x0, x19, #64
	add x1, x19, #80
	add x4, x19, #1504
	add x2, x19, #480
	add x3, x10, #0
	bl {vg_ghash_neon}
	lsr x9, x28, #4
	cbnz x9, 22b
21:
	cbz x28, 26f
	movz x9, #0, lsl #0
	str x9, [x19, #224]
	str x9, [x19, #232]
	add x11, x19, #224
	add x12, x27, #0
	add x13, x28, #0
27:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 27b
	add x27, x19, #224
	movz x28, #16, lsl #0
	lsr x10, x28, #10
	cbz x10, 28f
	movz x10, #64, lsl #0
	b 29f
28:
	lsr x10, x28, #4
29:
	add x11, x27, #0
	add x14, x19, #480
	add x15, x10, #0
210:
	ldr x12, [x11, #0]
	ldr x13, [x11, #8]
	rev x12, x12
	rev x13, x13
	str x13, [x14, #0]
	str x12, [x14, #8]
	add x11, x11, #16
	add x14, x14, #16
	sub x15, x15, #1
	cbnz x15, 210b
	lsl x9, x10, #4
	add x27, x27, x9
	sub x28, x28, x9
	add x0, x19, #64
	add x1, x19, #80
	add x4, x19, #1504
	add x2, x19, #480
	add x3, x10, #0
	bl {vg_ghash_neon}
	lsr x9, x28, #4
26:
	add x27, x25, #0
	add x28, x26, #0
	lsr x9, x28, #4
	cbz x9, 211f
212:
	lsr x10, x28, #10
	cbz x10, 213f
	movz x10, #64, lsl #0
	b 214f
213:
	lsr x10, x28, #4
214:
	add x11, x27, #0
	add x14, x19, #480
	add x15, x10, #0
215:
	ldr x12, [x11, #0]
	ldr x13, [x11, #8]
	rev x12, x12
	rev x13, x13
	str x13, [x14, #0]
	str x12, [x14, #8]
	add x11, x11, #16
	add x14, x14, #16
	sub x15, x15, #1
	cbnz x15, 215b
	lsl x9, x10, #4
	add x27, x27, x9
	sub x28, x28, x9
	add x0, x19, #64
	add x1, x19, #80
	add x4, x19, #1504
	add x2, x19, #480
	add x3, x10, #0
	bl {vg_ghash_neon}
	lsr x9, x28, #4
	cbnz x9, 212b
211:
	cbz x28, 216f
	movz x9, #0, lsl #0
	str x9, [x19, #224]
	str x9, [x19, #232]
	add x11, x19, #224
	add x12, x27, #0
	add x13, x28, #0
217:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 217b
	add x27, x19, #224
	movz x28, #16, lsl #0
	lsr x10, x28, #10
	cbz x10, 218f
	movz x10, #64, lsl #0
	b 219f
218:
	lsr x10, x28, #4
219:
	add x11, x27, #0
	add x14, x19, #480
	add x15, x10, #0
220:
	ldr x12, [x11, #0]
	ldr x13, [x11, #8]
	rev x12, x12
	rev x13, x13
	str x13, [x14, #0]
	str x12, [x14, #8]
	add x11, x11, #16
	add x14, x14, #16
	sub x15, x15, #1
	cbnz x15, 220b
	lsl x9, x10, #4
	add x27, x27, x9
	sub x28, x28, x9
	add x0, x19, #64
	add x1, x19, #80
	add x4, x19, #1504
	add x2, x19, #480
	add x3, x10, #0
	bl {vg_ghash_neon}
	lsr x9, x28, #4
216:
	lsl x9, x24, #3
	str x9, [x19, #224]
	lsl x9, x26, #3
	str x9, [x19, #232]
	add x27, x19, #224
	movz x28, #16, lsl #0
	lsr x10, x28, #10
	cbz x10, 221f
	movz x10, #64, lsl #0
	b 222f
221:
	lsr x10, x28, #4
222:
	add x11, x27, #0
	add x14, x19, #480
	add x15, x10, #0
223:
	ldr x12, [x11, #0]
	ldr x13, [x11, #8]
	rev x12, x12
	rev x13, x13
	str x13, [x14, #0]
	str x12, [x14, #8]
	add x11, x11, #16
	add x14, x14, #16
	sub x15, x15, #1
	cbnz x15, 223b
	lsl x9, x10, #4
	add x27, x27, x9
	sub x28, x28, x9
	add x0, x19, #64
	add x1, x19, #80
	add x4, x19, #1504
	add x2, x19, #480
	add x3, x10, #0
	bl {vg_ghash_neon}
	lsr x9, x28, #4
	ldr x9, [x19, #88]
	rev x9, x9
	ldr x10, [x19, #80]
	rev x10, x10
	ldr x11, [x20, #0]
	eor x9, x9, x11
	ldr w11, [x20, #8]
	eor x10, x10, x11
	lsl x10, x10, #1
	lsr x10, x10, #1
	str x9, [x19, #96]
	str x10, [x19, #104]
	ldr x9, [x19, #96]
	str x9, [x19, #112]
	ldr x9, [x19, #104]
	str x9, [x19, #120]
	movz x9, #0, lsl #0
	str x9, [x19, #0]
	str x9, [x19, #8]
	add x0, x19, #240
	add x1, x22, #0
	add x2, x19, #112
	movz x4, #1, lsl #0
	add x5, x19, #1760
	add x3, x19, #0
	ldr x16, [sp, #3824]
	blr x16
	ldr x9, [x19, #0]
	str x9, [x19, #96]
	ldr x9, [x19, #8]
	movz x10, #32768, lsl #48
	orr x9, x9, x10
	str x9, [x19, #104]
	add x27, x25, #0
	add x28, x26, #0
	lsr x9, x28, #4
	cbz x9, 224f
225:
	ldr x9, [x19, #96]
	str x9, [x19, #112]
	ldr x9, [x19, #104]
	str x9, [x19, #120]
	add x0, x19, #240
	add x1, x22, #0
	add x2, x19, #112
	movz x4, #1, lsl #0
	add x5, x19, #1760
	add x3, x27, #0
	ldr x16, [sp, #3824]
	blr x16
	ldr w9, [x19, #96]
	add w9, w9, #1
	str w9, [x19, #96]
	add x27, x27, #16
	sub x28, x28, #16
	lsr x9, x28, #4
	cbnz x9, 225b
224:
	cbz x28, 226f
	ldr x9, [x19, #96]
	str x9, [x19, #112]
	ldr x9, [x19, #104]
	str x9, [x19, #120]
	movz x9, #0, lsl #0
	str x9, [x19, #224]
	str x9, [x19, #232]
	add x0, x19, #240
	add x1, x22, #0
	add x2, x19, #112
	movz x4, #1, lsl #0
	add x5, x19, #1760
	add x3, x19, #224
	ldr x16, [sp, #3824]
	blr x16
	add x11, x19, #224
	add x12, x27, #0
	add x13, x28, #0
227:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 227b
226:
	ldr x9, [x19, #216]
	ldr x10, [x19, #0]
	str x10, [x9, #0]
	ldr x10, [x19, #8]
	str x10, [x9, #8]
	ldp x20, x21, [x19, #136]
	ldp x22, x23, [x19, #152]
	ldp x24, x25, [x19, #168]
	ldp x26, x27, [x19, #184]
	ldp x28, x30, [x19, #200]
	ldr x19, [x19, #128]
	add sp, sp, #3824
	ret
	.p2align 6
