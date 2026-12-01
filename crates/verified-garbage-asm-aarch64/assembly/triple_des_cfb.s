// The functions of `src/triple_des_cfb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_cfb64_encrypt:
	sub sp, sp, #560
	add x4, sp, #0
	add x5, x4, #0
	str x19, [x5, #464]
	str x20, [x5, #472]
	str x21, [x5, #480]
	str x22, [x5, #488]
	str x23, [x5, #496]
	str x24, [x5, #504]
	str x25, [x5, #512]
	str x26, [x5, #520]
	str x27, [x5, #528]
	str x28, [x5, #536]
	add x28, x1, #0
	add x2, x2, #0
	add x3, x3, #0
	add x4, x0, #0
	ldr x6, [x28, #0]
	str x6, [x5, #456]
	cbz x3, 20f
21:
	add x14, x4, #0
	add x15, x5, #0
	ldr x5, [x15, #456]
	rev x5, x5
	add x9, x30, #0
	bl {vg_triple_des_prep}
	add x30, x9, #0
	add x10, x15, #0
	movz x13, #8, lsl #0
	dup v7.2d, x30
	bl {vg_triple_des_crypt}
	umov x30, v7.d[0]
	ldr x19, [x15, #384]
	ldr x20, [x15, #392]
	ldr x21, [x15, #400]
	ldr x22, [x15, #408]
	ldr x23, [x15, #416]
	ldr x24, [x15, #424]
	ldr x25, [x15, #432]
	ldr x26, [x15, #440]
	ldr x27, [x15, #448]
	rev x5, x5
	str x5, [x15, #456]
	add x5, x15, #0
	ldr x6, [x2, #0]
	ldr x7, [x5, #456]
	eor x6, x6, x7
	str x6, [x2, #0]
	ldr x6, [x2, #0]
	str x6, [x5, #456]
	add x2, x2, #8
	sub x3, x3, #1
	cbnz x3, 21b
20:
	ldr x6, [x5, #456]
	str x6, [x28, #0]
	ldr x19, [x5, #464]
	ldr x20, [x5, #472]
	ldr x21, [x5, #480]
	ldr x22, [x5, #488]
	ldr x23, [x5, #496]
	ldr x24, [x5, #504]
	ldr x25, [x5, #512]
	ldr x26, [x5, #520]
	ldr x27, [x5, #528]
	ldr x28, [x5, #536]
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
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #512
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	add sp, sp, #560
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x9, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	ret
	.p2align 6

vg_triple_des_cfb64_decrypt:
	sub sp, sp, #1120
	add x4, sp, #0
	add x13, x3, #5
	lsr x13, x13, #4
	cbz x13, 20f
	add x5, x4, #0
	str x19, [x5, #1024]
	str x20, [x5, #1032]
	str x21, [x5, #1040]
	str x22, [x5, #1048]
	str x23, [x5, #1056]
	str x24, [x5, #1064]
	str x25, [x5, #1072]
	str x26, [x5, #1080]
	str x27, [x5, #1088]
	str x28, [x5, #1096]
	ldr x6, [x1, #0]
	str x6, [x5, #1104]
	cbz x3, 22f
	sub x7, x3, #1
	lsl x7, x7, #3
	add x7, x7, x2
	ldr x6, [x7, #0]
	str x6, [x1, #0]
22:
	add x23, x2, #0
	add x24, x3, #0
	cbz x24, 23f
24:
	lsr x13, x24, #7
	cbnz x13, 25f
	add x16, x24, #0
	b 26f
25:
	movz x16, #128, lsl #0
26:
	ldr x8, [x5, #1104]
	str x8, [x5, #0]
	add x14, x5, #0
	add x14, x14, #8
	add x15, x23, #0
	sub x17, x16, #1
	cbz x17, 27f
28:
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	add x14, x14, #8
	add x15, x15, #8
	sub x17, x17, #1
	cbnz x17, 28b
27:
	ldr x8, [x15, #0]
	str x8, [x5, #1104]
	add x15, x5, #0
	add x4, x5, #0
	add x5, x0, #0
	movz x7, #8, lsl #0
	add x14, x30, #0
	bl {vg_triple_des_batch}
	add x30, x14, #0
	add x5, x15, #0
	lsr x13, x24, #7
	cbnz x13, 29f
	add x16, x24, #0
	b 210f
29:
	movz x16, #128, lsl #0
210:
	add x14, x5, #0
	add x14, x14, #0
	add x15, x23, #0
	add x17, x16, #0
211:
	ldr x8, [x14, #0]
	ldr x9, [x15, #0]
	eor x8, x8, x9
	str x8, [x15, #0]
	add x14, x14, #8
	add x15, x15, #8
	sub x17, x17, #1
	cbnz x17, 211b
	add x23, x15, #0
	sub x24, x24, x16
	cbnz x24, 24b
23:
	ldr x19, [x5, #1024]
	ldr x20, [x5, #1032]
	ldr x21, [x5, #1040]
	ldr x22, [x5, #1048]
	ldr x23, [x5, #1056]
	ldr x24, [x5, #1064]
	ldr x25, [x5, #1072]
	ldr x26, [x5, #1080]
	ldr x27, [x5, #1088]
	ldr x28, [x5, #1096]
	b 21f
20:
	add x14, x0, #0
	add x15, x4, #0
	cbz x3, 212f
	add x9, x30, #0
	bl {vg_triple_des_prep}
	add x30, x9, #0
213:
	ldr x5, [x1, #0]
	rev x5, x5
	add x10, x15, #0
	movz x13, #8, lsl #0
	dup v7.2d, x30
	bl {vg_triple_des_crypt}
	umov x30, v7.d[0]
	rev x5, x5
	ldr x6, [x2, #0]
	str x6, [x1, #0]
	eor x5, x5, x6
	str x5, [x2, #0]
	add x2, x2, #8
	sub x3, x3, #1
	cbnz x3, 213b
	ldr x19, [x15, #384]
	ldr x20, [x15, #392]
	ldr x21, [x15, #400]
	ldr x22, [x15, #408]
	ldr x23, [x15, #416]
	ldr x24, [x15, #424]
	ldr x25, [x15, #432]
	ldr x26, [x15, #440]
	ldr x27, [x15, #448]
212:
21:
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
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #512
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
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #1024
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	add sp, sp, #1120
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	ret
	.p2align 6

vg_triple_des_cfb64_encrypt_final:
	sub sp, sp, #560
	add x4, sp, #0
	add x5, x4, #0
	str x19, [x5, #464]
	str x20, [x5, #472]
	str x21, [x5, #480]
	str x22, [x5, #488]
	str x23, [x5, #496]
	str x24, [x5, #504]
	str x25, [x5, #512]
	str x26, [x5, #520]
	str x27, [x5, #528]
	str x28, [x5, #536]
	add x28, x1, #0
	add x2, x2, #0
	add x3, x3, #0
	add x4, x0, #0
	ldr x6, [x28, #0]
	str x6, [x5, #456]
	cbz x3, 20f
21:
	add x14, x4, #0
	add x15, x5, #0
	ldr x5, [x15, #456]
	rev x5, x5
	add x9, x30, #0
	bl {vg_triple_des_prep}
	add x30, x9, #0
	add x10, x15, #0
	movz x13, #8, lsl #0
	dup v7.2d, x30
	bl {vg_triple_des_crypt}
	umov x30, v7.d[0]
	ldr x19, [x15, #384]
	ldr x20, [x15, #392]
	ldr x21, [x15, #400]
	ldr x22, [x15, #408]
	ldr x23, [x15, #416]
	ldr x24, [x15, #424]
	ldr x25, [x15, #432]
	ldr x26, [x15, #440]
	ldr x27, [x15, #448]
	rev x5, x5
	str x5, [x15, #456]
	add x5, x15, #0
	lsr x8, x3, #3
	cbz x8, 22f
	ldr x6, [x2, #0]
	ldr x7, [x5, #456]
	eor x6, x6, x7
	str x6, [x2, #0]
	ldr x6, [x2, #0]
	str x6, [x5, #456]
	add x2, x2, #8
	sub x3, x3, #8
	b 23f
22:
	add x9, x5, #456
24:
	ldrb w6, [x9, #0]
	ldrb w7, [x2, #0]
	eor x7, x7, x6
	strb w7, [x2, #0]
	add x9, x9, #1
	add x2, x2, #1
	sub x3, x3, #1
	cbnz x3, 24b
23:
	cbnz x3, 21b
20:
	ldr x6, [x5, #456]
	str x6, [x28, #0]
	ldr x19, [x5, #464]
	ldr x20, [x5, #472]
	ldr x21, [x5, #480]
	ldr x22, [x5, #488]
	ldr x23, [x5, #496]
	ldr x24, [x5, #504]
	ldr x25, [x5, #512]
	ldr x26, [x5, #520]
	ldr x27, [x5, #528]
	ldr x28, [x5, #536]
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
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #512
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	add sp, sp, #560
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x9, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	ret
	.p2align 6

vg_triple_des_cfb64_decrypt_final:
	sub sp, sp, #560
	add x4, sp, #0
	add x5, x4, #0
	str x19, [x5, #464]
	str x20, [x5, #472]
	str x21, [x5, #480]
	str x22, [x5, #488]
	str x23, [x5, #496]
	str x24, [x5, #504]
	str x25, [x5, #512]
	str x26, [x5, #520]
	str x27, [x5, #528]
	str x28, [x5, #536]
	add x28, x1, #0
	add x2, x2, #0
	add x3, x3, #0
	add x4, x0, #0
	ldr x6, [x28, #0]
	str x6, [x5, #456]
	cbz x3, 20f
21:
	add x14, x4, #0
	add x15, x5, #0
	ldr x5, [x15, #456]
	rev x5, x5
	add x9, x30, #0
	bl {vg_triple_des_prep}
	add x30, x9, #0
	add x10, x15, #0
	movz x13, #8, lsl #0
	dup v7.2d, x30
	bl {vg_triple_des_crypt}
	umov x30, v7.d[0]
	ldr x19, [x15, #384]
	ldr x20, [x15, #392]
	ldr x21, [x15, #400]
	ldr x22, [x15, #408]
	ldr x23, [x15, #416]
	ldr x24, [x15, #424]
	ldr x25, [x15, #432]
	ldr x26, [x15, #440]
	ldr x27, [x15, #448]
	rev x5, x5
	str x5, [x15, #456]
	add x5, x15, #0
	lsr x8, x3, #3
	cbz x8, 22f
	ldr x6, [x2, #0]
	ldr x7, [x5, #456]
	eor x6, x6, x7
	str x6, [x2, #0]
	ldr x6, [x5, #456]
	ldr x7, [x2, #0]
	eor x6, x6, x7
	str x6, [x5, #456]
	add x2, x2, #8
	sub x3, x3, #8
	b 23f
22:
	add x9, x5, #456
24:
	ldrb w6, [x9, #0]
	ldrb w7, [x2, #0]
	eor x7, x7, x6
	strb w7, [x2, #0]
	add x9, x9, #1
	add x2, x2, #1
	sub x3, x3, #1
	cbnz x3, 24b
23:
	cbnz x3, 21b
20:
	ldr x6, [x5, #456]
	str x6, [x28, #0]
	ldr x19, [x5, #464]
	ldr x20, [x5, #472]
	ldr x21, [x5, #480]
	ldr x22, [x5, #488]
	ldr x23, [x5, #496]
	ldr x24, [x5, #504]
	ldr x25, [x5, #512]
	ldr x26, [x5, #520]
	ldr x27, [x5, #528]
	ldr x28, [x5, #536]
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
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #512
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	add sp, sp, #560
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x9, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	ret
	.p2align 6
