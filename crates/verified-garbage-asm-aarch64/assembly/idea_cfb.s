// The functions of `src/idea_cfb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_idea_cfb64_encrypt:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #208
	ldr xzr, [sp]
	add x4, sp, #0
	add x5, x4, #0
	str x19, [x5, #112]
	str x20, [x5, #120]
	str x21, [x5, #128]
	str x22, [x5, #136]
	str x23, [x5, #144]
	str x24, [x5, #152]
	str x25, [x5, #160]
	str x26, [x5, #168]
	str x27, [x5, #176]
	str x28, [x5, #184]
	add x25, x1, #0
	add x23, x2, #0
	add x24, x3, #0
	ldr x6, [x0, #0]
	str x6, [x5, #8]
	ldr x6, [x0, #8]
	str x6, [x5, #16]
	ldr x6, [x0, #16]
	str x6, [x5, #24]
	ldr x6, [x0, #24]
	str x6, [x5, #32]
	ldr x6, [x0, #32]
	str x6, [x5, #40]
	ldr x6, [x0, #40]
	str x6, [x5, #48]
	ldr x6, [x0, #48]
	str x6, [x5, #56]
	ldr x6, [x0, #56]
	str x6, [x5, #64]
	ldr x6, [x0, #64]
	str x6, [x5, #72]
	ldr x6, [x0, #72]
	str x6, [x5, #80]
	ldr x6, [x0, #80]
	str x6, [x5, #88]
	ldr x6, [x0, #88]
	str x6, [x5, #96]
	ldr x6, [x0, #96]
	str x6, [x5, #104]
	ldr x6, [x25, #0]
	str x6, [x5, #0]
	cbz x24, 20f
21:
	add x2, x5, #0
	add x0, x5, #8
	add x1, x5, #0
	movz x15, #65535, lsl #0
	dup v0.2d, x30
	bl {vg_idea_crypt}
	umov x30, v0.d[0]
	add x5, x2, #0
	ldr x6, [x23, #0]
	ldr x7, [x5, #0]
	eor x6, x6, x7
	str x6, [x23, #0]
	ldr x6, [x23, #0]
	str x6, [x5, #0]
	add x23, x23, #8
	sub x24, x24, #1
	cbnz x24, 21b
20:
	ldr x6, [x5, #0]
	str x6, [x25, #0]
	ldr x19, [x5, #112]
	ldr x20, [x5, #120]
	ldr x21, [x5, #128]
	ldr x22, [x5, #136]
	ldr x23, [x5, #144]
	ldr x24, [x5, #152]
	ldr x25, [x5, #160]
	ldr x26, [x5, #168]
	ldr x27, [x5, #176]
	ldr x28, [x5, #184]
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	add sp, sp, #208
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_idea_cfb64_decrypt:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #208
	ldr xzr, [sp]
	add x4, sp, #0
	add x5, x4, #0
	str x19, [x5, #112]
	str x20, [x5, #120]
	str x21, [x5, #128]
	str x22, [x5, #136]
	str x23, [x5, #144]
	str x24, [x5, #152]
	str x25, [x5, #160]
	str x26, [x5, #168]
	str x27, [x5, #176]
	str x28, [x5, #184]
	add x25, x1, #0
	add x23, x2, #0
	add x24, x3, #0
	ldr x6, [x0, #0]
	str x6, [x5, #8]
	ldr x6, [x0, #8]
	str x6, [x5, #16]
	ldr x6, [x0, #16]
	str x6, [x5, #24]
	ldr x6, [x0, #24]
	str x6, [x5, #32]
	ldr x6, [x0, #32]
	str x6, [x5, #40]
	ldr x6, [x0, #40]
	str x6, [x5, #48]
	ldr x6, [x0, #48]
	str x6, [x5, #56]
	ldr x6, [x0, #56]
	str x6, [x5, #64]
	ldr x6, [x0, #64]
	str x6, [x5, #72]
	ldr x6, [x0, #72]
	str x6, [x5, #80]
	ldr x6, [x0, #80]
	str x6, [x5, #88]
	ldr x6, [x0, #88]
	str x6, [x5, #96]
	ldr x6, [x0, #96]
	str x6, [x5, #104]
	ldr x6, [x25, #0]
	str x6, [x5, #0]
	cbz x24, 20f
21:
	add x2, x5, #0
	add x0, x5, #8
	add x1, x5, #0
	movz x15, #65535, lsl #0
	dup v0.2d, x30
	bl {vg_idea_crypt}
	umov x30, v0.d[0]
	add x5, x2, #0
	ldr x6, [x23, #0]
	ldr x7, [x5, #0]
	eor x6, x6, x7
	str x6, [x23, #0]
	ldr x6, [x5, #0]
	ldr x7, [x23, #0]
	eor x6, x6, x7
	str x6, [x5, #0]
	add x23, x23, #8
	sub x24, x24, #1
	cbnz x24, 21b
20:
	ldr x6, [x5, #0]
	str x6, [x25, #0]
	ldr x19, [x5, #112]
	ldr x20, [x5, #120]
	ldr x21, [x5, #128]
	ldr x22, [x5, #136]
	ldr x23, [x5, #144]
	ldr x24, [x5, #152]
	ldr x25, [x5, #160]
	ldr x26, [x5, #168]
	ldr x27, [x5, #176]
	ldr x28, [x5, #184]
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	add sp, sp, #208
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_idea_cfb64_encrypt_final:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #208
	ldr xzr, [sp]
	add x4, sp, #0
	add x5, x4, #0
	str x19, [x5, #112]
	str x20, [x5, #120]
	str x21, [x5, #128]
	str x22, [x5, #136]
	str x23, [x5, #144]
	str x24, [x5, #152]
	str x25, [x5, #160]
	str x26, [x5, #168]
	str x27, [x5, #176]
	str x28, [x5, #184]
	add x25, x1, #0
	add x23, x2, #0
	add x24, x3, #0
	ldr x6, [x0, #0]
	str x6, [x5, #8]
	ldr x6, [x0, #8]
	str x6, [x5, #16]
	ldr x6, [x0, #16]
	str x6, [x5, #24]
	ldr x6, [x0, #24]
	str x6, [x5, #32]
	ldr x6, [x0, #32]
	str x6, [x5, #40]
	ldr x6, [x0, #40]
	str x6, [x5, #48]
	ldr x6, [x0, #48]
	str x6, [x5, #56]
	ldr x6, [x0, #56]
	str x6, [x5, #64]
	ldr x6, [x0, #64]
	str x6, [x5, #72]
	ldr x6, [x0, #72]
	str x6, [x5, #80]
	ldr x6, [x0, #80]
	str x6, [x5, #88]
	ldr x6, [x0, #88]
	str x6, [x5, #96]
	ldr x6, [x0, #96]
	str x6, [x5, #104]
	ldr x6, [x25, #0]
	str x6, [x5, #0]
	cbz x24, 20f
21:
	add x2, x5, #0
	add x0, x5, #8
	add x1, x5, #0
	movz x15, #65535, lsl #0
	dup v0.2d, x30
	bl {vg_idea_crypt}
	umov x30, v0.d[0]
	add x5, x2, #0
	lsr x8, x24, #3
	cbz x8, 22f
	ldr x6, [x23, #0]
	ldr x7, [x5, #0]
	eor x6, x6, x7
	str x6, [x23, #0]
	ldr x6, [x23, #0]
	str x6, [x5, #0]
	add x23, x23, #8
	sub x24, x24, #8
	b 23f
22:
	add x9, x5, #0
24:
	ldrb w6, [x9, #0]
	ldrb w7, [x23, #0]
	eor x7, x7, x6
	strb w7, [x23, #0]
	add x9, x9, #1
	add x23, x23, #1
	sub x24, x24, #1
	cbnz x24, 24b
23:
	cbnz x24, 21b
20:
	ldr x6, [x5, #0]
	str x6, [x25, #0]
	ldr x19, [x5, #112]
	ldr x20, [x5, #120]
	ldr x21, [x5, #128]
	ldr x22, [x5, #136]
	ldr x23, [x5, #144]
	ldr x24, [x5, #152]
	ldr x25, [x5, #160]
	ldr x26, [x5, #168]
	ldr x27, [x5, #176]
	ldr x28, [x5, #184]
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	add sp, sp, #208
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_idea_cfb64_decrypt_final:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #208
	ldr xzr, [sp]
	add x4, sp, #0
	add x5, x4, #0
	str x19, [x5, #112]
	str x20, [x5, #120]
	str x21, [x5, #128]
	str x22, [x5, #136]
	str x23, [x5, #144]
	str x24, [x5, #152]
	str x25, [x5, #160]
	str x26, [x5, #168]
	str x27, [x5, #176]
	str x28, [x5, #184]
	add x25, x1, #0
	add x23, x2, #0
	add x24, x3, #0
	ldr x6, [x0, #0]
	str x6, [x5, #8]
	ldr x6, [x0, #8]
	str x6, [x5, #16]
	ldr x6, [x0, #16]
	str x6, [x5, #24]
	ldr x6, [x0, #24]
	str x6, [x5, #32]
	ldr x6, [x0, #32]
	str x6, [x5, #40]
	ldr x6, [x0, #40]
	str x6, [x5, #48]
	ldr x6, [x0, #48]
	str x6, [x5, #56]
	ldr x6, [x0, #56]
	str x6, [x5, #64]
	ldr x6, [x0, #64]
	str x6, [x5, #72]
	ldr x6, [x0, #72]
	str x6, [x5, #80]
	ldr x6, [x0, #80]
	str x6, [x5, #88]
	ldr x6, [x0, #88]
	str x6, [x5, #96]
	ldr x6, [x0, #96]
	str x6, [x5, #104]
	ldr x6, [x25, #0]
	str x6, [x5, #0]
	cbz x24, 20f
21:
	add x2, x5, #0
	add x0, x5, #8
	add x1, x5, #0
	movz x15, #65535, lsl #0
	dup v0.2d, x30
	bl {vg_idea_crypt}
	umov x30, v0.d[0]
	add x5, x2, #0
	lsr x8, x24, #3
	cbz x8, 22f
	ldr x6, [x23, #0]
	ldr x7, [x5, #0]
	eor x6, x6, x7
	str x6, [x23, #0]
	ldr x6, [x5, #0]
	ldr x7, [x23, #0]
	eor x6, x6, x7
	str x6, [x5, #0]
	add x23, x23, #8
	sub x24, x24, #8
	b 23f
22:
	add x9, x5, #0
24:
	ldrb w6, [x9, #0]
	ldrb w7, [x23, #0]
	eor x7, x7, x6
	strb w7, [x23, #0]
	add x9, x9, #1
	add x23, x23, #1
	sub x24, x24, #1
	cbnz x24, 24b
23:
	cbnz x24, 21b
20:
	ldr x6, [x5, #0]
	str x6, [x25, #0]
	ldr x19, [x5, #112]
	ldr x20, [x5, #120]
	ldr x21, [x5, #128]
	ldr x22, [x5, #136]
	ldr x23, [x5, #144]
	ldr x24, [x5, #152]
	ldr x25, [x5, #160]
	ldr x26, [x5, #168]
	ldr x27, [x5, #176]
	ldr x28, [x5, #184]
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	add sp, sp, #208
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
