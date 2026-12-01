// The functions of `src/aes_ocb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_ocb_init_aes:
	sub sp, sp, #1024
	add x3, sp, #0
	stp x20, x21, [x3, #168]
	stp x22, x23, [x3, #184]
	stp x24, x25, [x3, #200]
	stp x26, x27, [x3, #216]
	stp x28, x30, [x3, #232]
	str x19, [x3, #160]
	add x19, x3, #0
	add x20, x2, #0
	lsr x22, x1, #2
	add x22, x22, #6
	add x3, x19, #512
	bl {vg_aes_expand_key_scratch_aes}
	movz x9, #0, lsl #0
	stp x9, x9, [x20, #240]
	add x2, x20, #240
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_aes}
	ldp x20, x21, [x19, #168]
	ldp x22, x23, [x19, #184]
	ldp x24, x25, [x19, #200]
	ldp x26, x27, [x19, #216]
	ldp x28, x30, [x19, #232]
	ldr x19, [x19, #160]
	add sp, sp, #1024
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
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
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #1024
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	add sp, sp, #1024
	ret
	.p2align 6

vg_aes_ocb_seal_aes:
	sub sp, sp, #544
	add x16, sp, #0
	ldr x17, [sp, #544]
	str x17, [x16, #0]
	ldr x17, [sp, #552]
	str x17, [x16, #8]
	add x17, sp, #32
	str x17, [x16, #16]
	ldr x9, [sp, #16]
	stp x20, x21, [x9, #168]
	stp x22, x23, [x9, #184]
	stp x24, x25, [x9, #200]
	stp x26, x27, [x9, #216]
	stp x28, x30, [x9, #232]
	str x19, [x9, #160]
	add x19, x9, #0
	add x20, x0, #0
	add x21, x6, #0
	add x22, x1, #0
	add x28, x7, #0
	stp x2, x3, [x19, #272]
	stp x4, x5, [x19, #256]
	ldr x10, [sp, #8]
	str x10, [x19, #248]
	ldp x9, x10, [x20, #240]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #64]
	ldp x9, x10, [x19, #64]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #80]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #32]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #112]
	ldp x12, x13, [x19, #272]
	add x11, x19, #128
	sub x11, x11, x13
	sub x14, x11, #1
	movz x9, #1, lsl #0
	strb w9, [x14, #0]
20:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 20b
	ldr x10, [x19, #248]
	movz x11, #15, lsl #0
	and x10, x10, x11
	lsl x10, x10, #4
	ldrb w9, [x19, #112]
	orr x9, x9, x10
	strb w9, [x19, #112]
	ldrb w9, [x19, #127]
	movz x11, #63, lsl #0
	and x10, x9, x11
	str x10, [x19, #288]
	movz x11, #192, lsl #0
	and x9, x9, x11
	strb w9, [x19, #127]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_aes}
	ldp x9, x10, [x19, #112]
	rev x9, x9
	rev x10, x10
	lsl x11, x9, #8
	lsr x13, x10, #56
	orr x11, x11, x13
	eor x11, x11, x9
	ldr x12, [x19, #288]
	movz x13, #1, lsl #0
	extr x14, x9, x10, #63
	extr x15, x10, x11, #63
	tst x12, x13
	lsl x13, x11, #1
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #2, lsl #0
	extr x14, x9, x10, #62
	extr x15, x10, x11, #62
	tst x12, x13
	lsl x13, x11, #2
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #4, lsl #0
	extr x14, x9, x10, #60
	extr x15, x10, x11, #60
	tst x12, x13
	lsl x13, x11, #4
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #8, lsl #0
	extr x14, x9, x10, #56
	extr x15, x10, x11, #56
	tst x12, x13
	lsl x13, x11, #8
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #16, lsl #0
	extr x14, x9, x10, #48
	extr x15, x10, x11, #48
	tst x12, x13
	lsl x13, x11, #16
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #32, lsl #0
	extr x14, x9, x10, #32
	extr x15, x10, x11, #32
	tst x12, x13
	lsl x13, x11, #32
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #16]
	stp x9, x10, [x19, #304]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #48]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #144]
	ldp x23, x26, [x19, #256]
	lsr x26, x26, #4
	movz x25, #1, lsl #0
	cbz x26, 21f
22:
	sub x9, x26, #8
	lsr x9, x9, #63
	add x24, x26, #0
	cbz x9, 23f
	b 24f
23:
	movz x24, #8, lsl #0
24:
	add x27, x19, #384
	add x15, x24, #0
25:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 26f
	b 27f
26:
28:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 28b
27:
	ldp x9, x10, [x19, #144]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #144]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #144]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x27, #0]
	add x27, x27, #16
	add x23, x23, #16
	add x25, x25, #1
	sub x15, x15, #1
	cbnz x15, 25b
	add x2, x19, #384
	add x3, x24, #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_aes}
	add x27, x19, #384
	add x15, x24, #0
29:
	ldp x9, x10, [x19, #48]
	ldp x11, x12, [x27, #0]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #48]
	add x27, x27, #16
	sub x15, x15, #1
	cbnz x15, 29b
	sub x26, x26, x24
	cbnz x26, 22b
21:
	ldr x24, [x19, #264]
	movz x10, #15, lsl #0
	and x24, x24, x10
	cbz x24, 210f
	ldp x9, x10, [x19, #144]
	ldp x11, x12, [x20, #240]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #144]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #384]
	add x11, x19, #384
	add x12, x23, #0
	add x13, x24, #0
211:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 211b
	movz x9, #128, lsl #0
	strb w9, [x11, #0]
	ldp x9, x10, [x19, #384]
	ldp x11, x12, [x19, #144]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #384]
	add x2, x19, #384
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_aes}
	ldp x9, x10, [x19, #48]
	ldp x11, x12, [x19, #384]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #48]
210:
	lsr x26, x28, #4
	cbz x26, 212f
	add x23, x21, #0
	add x24, x26, #0
	movz x25, #1, lsl #0
	lsr x9, x24, #3
	cbz x9, 213f
	ldr q0, [x19, #80]
	ldp x9, x10, [x19, #80]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q1, [x19, #96]
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q2, [x19, #96]
	ldr q3, [x19, #16]
	ldr q5, [x19, #32]
214:
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v2.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	umov x9, v2.d[0]
	umov x10, v2.d[1]
	stp x9, x10, [x19, #96]
	lsr x14, x25, #2
215:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 215b
	ldr q6, [x19, #96]
	eor v3.16b, v3.16b, v6.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	lsr x9, x24, #3
	cbnz x9, 214b
	str q3, [x19, #16]
	str q5, [x19, #32]
213:
	cbz x24, 216f
217:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 218f
	b 219f
218:
220:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 220b
219:
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x19, #32]
	ldp x11, x12, [x23, #0]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #32]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	cbnz x24, 217b
216:
	add x2, x21, #0
	add x3, x26, #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_aes}
	ldp x9, x10, [x19, #304]
	stp x9, x10, [x19, #16]
	add x23, x21, #0
	add x24, x26, #0
	movz x25, #1, lsl #0
	lsr x9, x24, #3
	cbz x9, 221f
	ldr q0, [x19, #80]
	ldp x9, x10, [x19, #80]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q1, [x19, #96]
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q2, [x19, #96]
	ldr q3, [x19, #16]
	ldr q5, [x19, #32]
222:
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v2.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	umov x9, v2.d[0]
	umov x10, v2.d[1]
	stp x9, x10, [x19, #96]
	lsr x14, x25, #2
223:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 223b
	ldr q6, [x19, #96]
	eor v3.16b, v3.16b, v6.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	lsr x9, x24, #3
	cbnz x9, 222b
	str q3, [x19, #16]
	str q5, [x19, #32]
221:
	cbz x24, 224f
225:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 226f
	b 227f
226:
228:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 228b
227:
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	cbnz x24, 225b
224:
212:
	movz x10, #15, lsl #0
	and x24, x28, x10
	sub x9, x28, x24
	add x23, x21, x9
	cbz x24, 229f
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x20, #240]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x19, #16]
	stp x9, x10, [x19, #112]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_aes}
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #128]
	add x11, x19, #128
	add x12, x23, #0
	add x13, x24, #0
230:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 230b
	movz x9, #128, lsl #0
	strb w9, [x11, #0]
	ldp x9, x10, [x19, #32]
	ldp x11, x12, [x19, #128]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #32]
	add x11, x19, #112
	add x12, x23, #0
	add x13, x24, #0
231:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 231b
229:
	ldp x9, x10, [x19, #32]
	stp x9, x10, [x19, #112]
	ldp x9, x10, [x19, #112]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #112]
	ldp x9, x10, [x19, #112]
	ldp x11, x12, [x19, #64]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #112]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_aes}
	ldp x9, x10, [x19, #112]
	stp x9, x10, [x19, #0]
	ldp x9, x10, [x19, #0]
	ldp x11, x12, [x19, #48]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #0]
	ldr x11, [sp, #0]
	add x12, x19, #0
	ldr x13, [x19, #248]
232:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 232b
	ldp x20, x21, [x19, #168]
	ldp x22, x23, [x19, #184]
	ldp x24, x25, [x19, #200]
	ldp x26, x27, [x19, #216]
	ldp x28, x30, [x19, #232]
	ldr x19, [x19, #160]
	add sp, sp, #544
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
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
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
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
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #544
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #8, lsl #0
233:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 233b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #544
	ret
	.p2align 6

vg_aes_ocb_open_aes:
	sub sp, sp, #544
	add x16, sp, #0
	ldr x17, [sp, #544]
	str x17, [x16, #0]
	ldr x17, [sp, #552]
	str x17, [x16, #8]
	add x17, sp, #32
	str x17, [x16, #16]
	ldr x9, [sp, #16]
	stp x20, x21, [x9, #168]
	stp x22, x23, [x9, #184]
	stp x24, x25, [x9, #200]
	stp x26, x27, [x9, #216]
	stp x28, x30, [x9, #232]
	str x19, [x9, #160]
	add x19, x9, #0
	add x20, x0, #0
	add x21, x6, #0
	add x22, x1, #0
	add x28, x7, #0
	stp x2, x3, [x19, #272]
	stp x4, x5, [x19, #256]
	ldr x10, [sp, #8]
	str x10, [x19, #248]
	ldp x9, x10, [x20, #240]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #64]
	ldp x9, x10, [x19, #64]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #80]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #32]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #112]
	ldp x12, x13, [x19, #272]
	add x11, x19, #128
	sub x11, x11, x13
	sub x14, x11, #1
	movz x9, #1, lsl #0
	strb w9, [x14, #0]
20:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 20b
	ldr x10, [x19, #248]
	movz x11, #15, lsl #0
	and x10, x10, x11
	lsl x10, x10, #4
	ldrb w9, [x19, #112]
	orr x9, x9, x10
	strb w9, [x19, #112]
	ldrb w9, [x19, #127]
	movz x11, #63, lsl #0
	and x10, x9, x11
	str x10, [x19, #288]
	movz x11, #192, lsl #0
	and x9, x9, x11
	strb w9, [x19, #127]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_aes}
	ldp x9, x10, [x19, #112]
	rev x9, x9
	rev x10, x10
	lsl x11, x9, #8
	lsr x13, x10, #56
	orr x11, x11, x13
	eor x11, x11, x9
	ldr x12, [x19, #288]
	movz x13, #1, lsl #0
	extr x14, x9, x10, #63
	extr x15, x10, x11, #63
	tst x12, x13
	lsl x13, x11, #1
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #2, lsl #0
	extr x14, x9, x10, #62
	extr x15, x10, x11, #62
	tst x12, x13
	lsl x13, x11, #2
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #4, lsl #0
	extr x14, x9, x10, #60
	extr x15, x10, x11, #60
	tst x12, x13
	lsl x13, x11, #4
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #8, lsl #0
	extr x14, x9, x10, #56
	extr x15, x10, x11, #56
	tst x12, x13
	lsl x13, x11, #8
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #16, lsl #0
	extr x14, x9, x10, #48
	extr x15, x10, x11, #48
	tst x12, x13
	lsl x13, x11, #16
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #32, lsl #0
	extr x14, x9, x10, #32
	extr x15, x10, x11, #32
	tst x12, x13
	lsl x13, x11, #32
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #16]
	stp x9, x10, [x19, #304]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #48]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #144]
	ldp x23, x26, [x19, #256]
	lsr x26, x26, #4
	movz x25, #1, lsl #0
	cbz x26, 21f
22:
	sub x9, x26, #8
	lsr x9, x9, #63
	add x24, x26, #0
	cbz x9, 23f
	b 24f
23:
	movz x24, #8, lsl #0
24:
	add x27, x19, #384
	add x15, x24, #0
25:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 26f
	b 27f
26:
28:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 28b
27:
	ldp x9, x10, [x19, #144]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #144]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #144]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x27, #0]
	add x27, x27, #16
	add x23, x23, #16
	add x25, x25, #1
	sub x15, x15, #1
	cbnz x15, 25b
	add x2, x19, #384
	add x3, x24, #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_aes}
	add x27, x19, #384
	add x15, x24, #0
29:
	ldp x9, x10, [x19, #48]
	ldp x11, x12, [x27, #0]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #48]
	add x27, x27, #16
	sub x15, x15, #1
	cbnz x15, 29b
	sub x26, x26, x24
	cbnz x26, 22b
21:
	ldr x24, [x19, #264]
	movz x10, #15, lsl #0
	and x24, x24, x10
	cbz x24, 210f
	ldp x9, x10, [x19, #144]
	ldp x11, x12, [x20, #240]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #144]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #384]
	add x11, x19, #384
	add x12, x23, #0
	add x13, x24, #0
211:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 211b
	movz x9, #128, lsl #0
	strb w9, [x11, #0]
	ldp x9, x10, [x19, #384]
	ldp x11, x12, [x19, #144]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #384]
	add x2, x19, #384
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_aes}
	ldp x9, x10, [x19, #48]
	ldp x11, x12, [x19, #384]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #48]
210:
	lsr x26, x28, #4
	cbz x26, 212f
	add x23, x21, #0
	add x24, x26, #0
	movz x25, #1, lsl #0
	lsr x9, x24, #3
	cbz x9, 213f
	ldr q0, [x19, #80]
	ldp x9, x10, [x19, #80]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q1, [x19, #96]
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q2, [x19, #96]
	ldr q3, [x19, #16]
	ldr q5, [x19, #32]
214:
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v2.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	umov x9, v2.d[0]
	umov x10, v2.d[1]
	stp x9, x10, [x19, #96]
	lsr x14, x25, #2
215:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 215b
	ldr q6, [x19, #96]
	eor v3.16b, v3.16b, v6.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	lsr x9, x24, #3
	cbnz x9, 214b
	str q3, [x19, #16]
	str q5, [x19, #32]
213:
	cbz x24, 216f
217:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 218f
	b 219f
218:
220:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 220b
219:
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	cbnz x24, 217b
216:
	add x2, x21, #0
	add x3, x26, #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_decrypt_blocks_aes}
	ldp x9, x10, [x19, #304]
	stp x9, x10, [x19, #16]
	add x23, x21, #0
	add x24, x26, #0
	movz x25, #1, lsl #0
	lsr x9, x24, #3
	cbz x9, 221f
	ldr q0, [x19, #80]
	ldp x9, x10, [x19, #80]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q1, [x19, #96]
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q2, [x19, #96]
	ldr q3, [x19, #16]
	ldr q5, [x19, #32]
222:
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v2.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	umov x9, v2.d[0]
	umov x10, v2.d[1]
	stp x9, x10, [x19, #96]
	lsr x14, x25, #2
223:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 223b
	ldr q6, [x19, #96]
	eor v3.16b, v3.16b, v6.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	lsr x9, x24, #3
	cbnz x9, 222b
	str q3, [x19, #16]
	str q5, [x19, #32]
221:
	cbz x24, 224f
225:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 226f
	b 227f
226:
228:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 228b
227:
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x23, #0]
	ldp x9, x10, [x19, #32]
	ldp x11, x12, [x23, #0]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #32]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	cbnz x24, 225b
224:
212:
	movz x10, #15, lsl #0
	and x24, x28, x10
	sub x9, x28, x24
	add x23, x21, x9
	cbz x24, 229f
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x20, #240]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x19, #16]
	stp x9, x10, [x19, #112]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_aes}
	add x11, x19, #112
	add x12, x23, #0
	add x13, x24, #0
230:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 230b
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #128]
	add x11, x19, #128
	add x12, x23, #0
	add x13, x24, #0
231:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 231b
	movz x9, #128, lsl #0
	strb w9, [x11, #0]
	ldp x9, x10, [x19, #32]
	ldp x11, x12, [x19, #128]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #32]
229:
	ldp x9, x10, [x19, #32]
	stp x9, x10, [x19, #112]
	ldp x9, x10, [x19, #112]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #112]
	ldp x9, x10, [x19, #112]
	ldp x11, x12, [x19, #64]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #112]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_aes}
	ldp x9, x10, [x19, #112]
	stp x9, x10, [x19, #128]
	ldp x9, x10, [x19, #128]
	ldp x11, x12, [x19, #48]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #128]
	add x11, x19, #0
	ldr x12, [sp, #0]
	ldr x13, [x19, #248]
232:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 232b
	movz x13, #0, lsl #0
	add x11, x19, #0
	add x12, x19, #128
	ldr x24, [x19, #248]
233:
	ldrb w9, [x11, #0]
	ldrb w10, [x12, #0]
	eor x9, x9, x10
	orr x13, x13, x9
	add x11, x11, #1
	add x12, x12, #1
	sub x24, x24, #1
	cbnz x24, 233b
	sub x13, x13, #1
	lsr x13, x13, #63
	str x13, [x19, #0]
	add x23, x21, #0
	add x24, x28, #0
	ldr x9, [x19, #0]
	movz x10, #0, lsl #0
	sub x10, x10, x9
	cbz x24, 234f
235:
	lsr x9, x24, #6
	cbz x9, 236f
	dup v0.2d, x10
	ldr q1, [x23, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x23, #0]
	add x23, x23, #16
	sub x24, x24, #16
	dup v0.2d, x10
	ldr q1, [x23, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x23, #0]
	add x23, x23, #16
	sub x24, x24, #16
	dup v0.2d, x10
	ldr q1, [x23, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x23, #0]
	add x23, x23, #16
	sub x24, x24, #16
	dup v0.2d, x10
	ldr q1, [x23, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x23, #0]
	add x23, x23, #16
	sub x24, x24, #16
	b 237f
236:
	lsr x9, x24, #4
	cbz x9, 238f
	dup v0.2d, x10
	ldr q1, [x23, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x23, #0]
	add x23, x23, #16
	sub x24, x24, #16
	b 239f
238:
	ldrb w9, [x23, #0]
	and w9, w9, w10
	strb w9, [x23, #0]
	add x23, x23, #1
	sub x24, x24, #1
239:
237:
	cbnz x24, 235b
234:
	ldr x0, [x19, #0]
	ldp x20, x21, [x19, #168]
	ldp x22, x23, [x19, #184]
	ldp x24, x25, [x19, #200]
	ldp x26, x27, [x19, #216]
	ldp x28, x30, [x19, #232]
	ldr x19, [x19, #160]
	add sp, sp, #544
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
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
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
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
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	tst x1, x1
	add w0, w0, #0
	sub sp, sp, #544
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #8, lsl #0
240:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 240b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #544
	ret
	.p2align 6

vg_aes_ocb_init_neon:
	sub sp, sp, #2560
	add x3, sp, #0
	stp x20, x21, [x3, #168]
	stp x22, x23, [x3, #184]
	stp x24, x25, [x3, #200]
	stp x26, x27, [x3, #216]
	stp x28, x30, [x3, #232]
	str x19, [x3, #160]
	add x19, x3, #0
	add x20, x2, #0
	lsr x22, x1, #2
	add x22, x22, #6
	add x3, x19, #512
	bl {vg_aes_expand_key_scratch}
	movz x9, #0, lsl #0
	stp x9, x9, [x20, #240]
	add x2, x20, #240
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_neon}
	ldp x20, x21, [x19, #168]
	ldp x22, x23, [x19, #184]
	ldp x24, x25, [x19, #200]
	ldp x26, x27, [x19, #216]
	ldp x28, x30, [x19, #232]
	ldr x19, [x19, #160]
	add sp, sp, #2560
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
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
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #2560
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	add sp, sp, #2560
	ret
	.p2align 6

vg_aes_ocb_seal_neon:
	sub sp, sp, #2592
	add x16, sp, #0
	ldr x17, [sp, #2592]
	str x17, [x16, #0]
	ldr x17, [sp, #2600]
	str x17, [x16, #8]
	add x17, sp, #32
	str x17, [x16, #16]
	ldr x9, [sp, #16]
	stp x20, x21, [x9, #168]
	stp x22, x23, [x9, #184]
	stp x24, x25, [x9, #200]
	stp x26, x27, [x9, #216]
	stp x28, x30, [x9, #232]
	str x19, [x9, #160]
	add x19, x9, #0
	add x20, x0, #0
	add x21, x6, #0
	add x22, x1, #0
	add x28, x7, #0
	stp x2, x3, [x19, #272]
	stp x4, x5, [x19, #256]
	ldr x10, [sp, #8]
	str x10, [x19, #248]
	ldp x9, x10, [x20, #240]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #64]
	ldp x9, x10, [x19, #64]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #80]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #32]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #112]
	ldp x12, x13, [x19, #272]
	add x11, x19, #128
	sub x11, x11, x13
	sub x14, x11, #1
	movz x9, #1, lsl #0
	strb w9, [x14, #0]
20:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 20b
	ldr x10, [x19, #248]
	movz x11, #15, lsl #0
	and x10, x10, x11
	lsl x10, x10, #4
	ldrb w9, [x19, #112]
	orr x9, x9, x10
	strb w9, [x19, #112]
	ldrb w9, [x19, #127]
	movz x11, #63, lsl #0
	and x10, x9, x11
	str x10, [x19, #288]
	movz x11, #192, lsl #0
	and x9, x9, x11
	strb w9, [x19, #127]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_neon}
	ldp x9, x10, [x19, #112]
	rev x9, x9
	rev x10, x10
	lsl x11, x9, #8
	lsr x13, x10, #56
	orr x11, x11, x13
	eor x11, x11, x9
	ldr x12, [x19, #288]
	movz x13, #1, lsl #0
	extr x14, x9, x10, #63
	extr x15, x10, x11, #63
	tst x12, x13
	lsl x13, x11, #1
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #2, lsl #0
	extr x14, x9, x10, #62
	extr x15, x10, x11, #62
	tst x12, x13
	lsl x13, x11, #2
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #4, lsl #0
	extr x14, x9, x10, #60
	extr x15, x10, x11, #60
	tst x12, x13
	lsl x13, x11, #4
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #8, lsl #0
	extr x14, x9, x10, #56
	extr x15, x10, x11, #56
	tst x12, x13
	lsl x13, x11, #8
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #16, lsl #0
	extr x14, x9, x10, #48
	extr x15, x10, x11, #48
	tst x12, x13
	lsl x13, x11, #16
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #32, lsl #0
	extr x14, x9, x10, #32
	extr x15, x10, x11, #32
	tst x12, x13
	lsl x13, x11, #32
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #16]
	stp x9, x10, [x19, #304]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #48]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #144]
	ldp x23, x26, [x19, #256]
	lsr x26, x26, #4
	movz x25, #1, lsl #0
	cbz x26, 21f
22:
	sub x9, x26, #8
	lsr x9, x9, #63
	add x24, x26, #0
	cbz x9, 23f
	b 24f
23:
	movz x24, #8, lsl #0
24:
	add x27, x19, #384
	add x15, x24, #0
25:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 26f
	b 27f
26:
28:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 28b
27:
	ldp x9, x10, [x19, #144]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #144]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #144]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x27, #0]
	add x27, x27, #16
	add x23, x23, #16
	add x25, x25, #1
	sub x15, x15, #1
	cbnz x15, 25b
	add x2, x19, #384
	add x3, x24, #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_neon}
	add x27, x19, #384
	add x15, x24, #0
29:
	ldp x9, x10, [x19, #48]
	ldp x11, x12, [x27, #0]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #48]
	add x27, x27, #16
	sub x15, x15, #1
	cbnz x15, 29b
	sub x26, x26, x24
	cbnz x26, 22b
21:
	ldr x24, [x19, #264]
	movz x10, #15, lsl #0
	and x24, x24, x10
	cbz x24, 210f
	ldp x9, x10, [x19, #144]
	ldp x11, x12, [x20, #240]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #144]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #384]
	add x11, x19, #384
	add x12, x23, #0
	add x13, x24, #0
211:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 211b
	movz x9, #128, lsl #0
	strb w9, [x11, #0]
	ldp x9, x10, [x19, #384]
	ldp x11, x12, [x19, #144]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #384]
	add x2, x19, #384
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_neon}
	ldp x9, x10, [x19, #48]
	ldp x11, x12, [x19, #384]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #48]
210:
	lsr x26, x28, #4
	cbz x26, 212f
	add x23, x21, #0
	add x24, x26, #0
	movz x25, #1, lsl #0
	lsr x9, x24, #3
	cbz x9, 213f
	ldr q0, [x19, #80]
	ldp x9, x10, [x19, #80]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q1, [x19, #96]
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q2, [x19, #96]
	ldr q3, [x19, #16]
	ldr q5, [x19, #32]
214:
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v2.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	umov x9, v2.d[0]
	umov x10, v2.d[1]
	stp x9, x10, [x19, #96]
	lsr x14, x25, #2
215:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 215b
	ldr q6, [x19, #96]
	eor v3.16b, v3.16b, v6.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	lsr x9, x24, #3
	cbnz x9, 214b
	str q3, [x19, #16]
	str q5, [x19, #32]
213:
	cbz x24, 216f
217:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 218f
	b 219f
218:
220:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 220b
219:
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x19, #32]
	ldp x11, x12, [x23, #0]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #32]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	cbnz x24, 217b
216:
	add x2, x21, #0
	add x3, x26, #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_neon}
	ldp x9, x10, [x19, #304]
	stp x9, x10, [x19, #16]
	add x23, x21, #0
	add x24, x26, #0
	movz x25, #1, lsl #0
	lsr x9, x24, #3
	cbz x9, 221f
	ldr q0, [x19, #80]
	ldp x9, x10, [x19, #80]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q1, [x19, #96]
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q2, [x19, #96]
	ldr q3, [x19, #16]
	ldr q5, [x19, #32]
222:
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v2.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	umov x9, v2.d[0]
	umov x10, v2.d[1]
	stp x9, x10, [x19, #96]
	lsr x14, x25, #2
223:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 223b
	ldr q6, [x19, #96]
	eor v3.16b, v3.16b, v6.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	lsr x9, x24, #3
	cbnz x9, 222b
	str q3, [x19, #16]
	str q5, [x19, #32]
221:
	cbz x24, 224f
225:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 226f
	b 227f
226:
228:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 228b
227:
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	cbnz x24, 225b
224:
212:
	movz x10, #15, lsl #0
	and x24, x28, x10
	sub x9, x28, x24
	add x23, x21, x9
	cbz x24, 229f
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x20, #240]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x19, #16]
	stp x9, x10, [x19, #112]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_neon}
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #128]
	add x11, x19, #128
	add x12, x23, #0
	add x13, x24, #0
230:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 230b
	movz x9, #128, lsl #0
	strb w9, [x11, #0]
	ldp x9, x10, [x19, #32]
	ldp x11, x12, [x19, #128]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #32]
	add x11, x19, #112
	add x12, x23, #0
	add x13, x24, #0
231:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 231b
229:
	ldp x9, x10, [x19, #32]
	stp x9, x10, [x19, #112]
	ldp x9, x10, [x19, #112]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #112]
	ldp x9, x10, [x19, #112]
	ldp x11, x12, [x19, #64]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #112]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_neon}
	ldp x9, x10, [x19, #112]
	stp x9, x10, [x19, #0]
	ldp x9, x10, [x19, #0]
	ldp x11, x12, [x19, #48]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #0]
	ldr x11, [sp, #0]
	add x12, x19, #0
	ldr x13, [x19, #248]
232:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 232b
	ldp x20, x21, [x19, #168]
	ldp x22, x23, [x19, #184]
	ldp x24, x25, [x19, #200]
	ldp x26, x27, [x19, #216]
	ldp x28, x30, [x19, #232]
	ldr x19, [x19, #160]
	add sp, sp, #2592
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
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
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
233:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 233b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	ret
	.p2align 6

vg_aes_ocb_open_neon:
	sub sp, sp, #2592
	add x16, sp, #0
	ldr x17, [sp, #2592]
	str x17, [x16, #0]
	ldr x17, [sp, #2600]
	str x17, [x16, #8]
	add x17, sp, #32
	str x17, [x16, #16]
	ldr x9, [sp, #16]
	stp x20, x21, [x9, #168]
	stp x22, x23, [x9, #184]
	stp x24, x25, [x9, #200]
	stp x26, x27, [x9, #216]
	stp x28, x30, [x9, #232]
	str x19, [x9, #160]
	add x19, x9, #0
	add x20, x0, #0
	add x21, x6, #0
	add x22, x1, #0
	add x28, x7, #0
	stp x2, x3, [x19, #272]
	stp x4, x5, [x19, #256]
	ldr x10, [sp, #8]
	str x10, [x19, #248]
	ldp x9, x10, [x20, #240]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #64]
	ldp x9, x10, [x19, #64]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #80]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #32]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #112]
	ldp x12, x13, [x19, #272]
	add x11, x19, #128
	sub x11, x11, x13
	sub x14, x11, #1
	movz x9, #1, lsl #0
	strb w9, [x14, #0]
20:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 20b
	ldr x10, [x19, #248]
	movz x11, #15, lsl #0
	and x10, x10, x11
	lsl x10, x10, #4
	ldrb w9, [x19, #112]
	orr x9, x9, x10
	strb w9, [x19, #112]
	ldrb w9, [x19, #127]
	movz x11, #63, lsl #0
	and x10, x9, x11
	str x10, [x19, #288]
	movz x11, #192, lsl #0
	and x9, x9, x11
	strb w9, [x19, #127]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_neon}
	ldp x9, x10, [x19, #112]
	rev x9, x9
	rev x10, x10
	lsl x11, x9, #8
	lsr x13, x10, #56
	orr x11, x11, x13
	eor x11, x11, x9
	ldr x12, [x19, #288]
	movz x13, #1, lsl #0
	extr x14, x9, x10, #63
	extr x15, x10, x11, #63
	tst x12, x13
	lsl x13, x11, #1
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #2, lsl #0
	extr x14, x9, x10, #62
	extr x15, x10, x11, #62
	tst x12, x13
	lsl x13, x11, #2
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #4, lsl #0
	extr x14, x9, x10, #60
	extr x15, x10, x11, #60
	tst x12, x13
	lsl x13, x11, #4
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #8, lsl #0
	extr x14, x9, x10, #56
	extr x15, x10, x11, #56
	tst x12, x13
	lsl x13, x11, #8
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #16, lsl #0
	extr x14, x9, x10, #48
	extr x15, x10, x11, #48
	tst x12, x13
	lsl x13, x11, #16
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #32, lsl #0
	extr x14, x9, x10, #32
	extr x15, x10, x11, #32
	tst x12, x13
	lsl x13, x11, #32
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #16]
	stp x9, x10, [x19, #304]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #48]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #144]
	ldp x23, x26, [x19, #256]
	lsr x26, x26, #4
	movz x25, #1, lsl #0
	cbz x26, 21f
22:
	sub x9, x26, #8
	lsr x9, x9, #63
	add x24, x26, #0
	cbz x9, 23f
	b 24f
23:
	movz x24, #8, lsl #0
24:
	add x27, x19, #384
	add x15, x24, #0
25:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 26f
	b 27f
26:
28:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 28b
27:
	ldp x9, x10, [x19, #144]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #144]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #144]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x27, #0]
	add x27, x27, #16
	add x23, x23, #16
	add x25, x25, #1
	sub x15, x15, #1
	cbnz x15, 25b
	add x2, x19, #384
	add x3, x24, #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_neon}
	add x27, x19, #384
	add x15, x24, #0
29:
	ldp x9, x10, [x19, #48]
	ldp x11, x12, [x27, #0]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #48]
	add x27, x27, #16
	sub x15, x15, #1
	cbnz x15, 29b
	sub x26, x26, x24
	cbnz x26, 22b
21:
	ldr x24, [x19, #264]
	movz x10, #15, lsl #0
	and x24, x24, x10
	cbz x24, 210f
	ldp x9, x10, [x19, #144]
	ldp x11, x12, [x20, #240]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #144]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #384]
	add x11, x19, #384
	add x12, x23, #0
	add x13, x24, #0
211:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 211b
	movz x9, #128, lsl #0
	strb w9, [x11, #0]
	ldp x9, x10, [x19, #384]
	ldp x11, x12, [x19, #144]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #384]
	add x2, x19, #384
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_neon}
	ldp x9, x10, [x19, #48]
	ldp x11, x12, [x19, #384]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #48]
210:
	lsr x26, x28, #4
	cbz x26, 212f
	add x23, x21, #0
	add x24, x26, #0
	movz x25, #1, lsl #0
	lsr x9, x24, #3
	cbz x9, 213f
	ldr q0, [x19, #80]
	ldp x9, x10, [x19, #80]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q1, [x19, #96]
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q2, [x19, #96]
	ldr q3, [x19, #16]
	ldr q5, [x19, #32]
214:
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v2.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	umov x9, v2.d[0]
	umov x10, v2.d[1]
	stp x9, x10, [x19, #96]
	lsr x14, x25, #2
215:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 215b
	ldr q6, [x19, #96]
	eor v3.16b, v3.16b, v6.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	lsr x9, x24, #3
	cbnz x9, 214b
	str q3, [x19, #16]
	str q5, [x19, #32]
213:
	cbz x24, 216f
217:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 218f
	b 219f
218:
220:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 220b
219:
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	cbnz x24, 217b
216:
	add x2, x21, #0
	add x3, x26, #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_decrypt_blocks_neon}
	ldp x9, x10, [x19, #304]
	stp x9, x10, [x19, #16]
	add x23, x21, #0
	add x24, x26, #0
	movz x25, #1, lsl #0
	lsr x9, x24, #3
	cbz x9, 221f
	ldr q0, [x19, #80]
	ldp x9, x10, [x19, #80]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q1, [x19, #96]
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q2, [x19, #96]
	ldr q3, [x19, #16]
	ldr q5, [x19, #32]
222:
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v2.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	umov x9, v2.d[0]
	umov x10, v2.d[1]
	stp x9, x10, [x19, #96]
	lsr x14, x25, #2
223:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 223b
	ldr q6, [x19, #96]
	eor v3.16b, v3.16b, v6.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	lsr x9, x24, #3
	cbnz x9, 222b
	str q3, [x19, #16]
	str q5, [x19, #32]
221:
	cbz x24, 224f
225:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 226f
	b 227f
226:
228:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 228b
227:
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x23, #0]
	ldp x9, x10, [x19, #32]
	ldp x11, x12, [x23, #0]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #32]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	cbnz x24, 225b
224:
212:
	movz x10, #15, lsl #0
	and x24, x28, x10
	sub x9, x28, x24
	add x23, x21, x9
	cbz x24, 229f
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x20, #240]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x19, #16]
	stp x9, x10, [x19, #112]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_neon}
	add x11, x19, #112
	add x12, x23, #0
	add x13, x24, #0
230:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 230b
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #128]
	add x11, x19, #128
	add x12, x23, #0
	add x13, x24, #0
231:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 231b
	movz x9, #128, lsl #0
	strb w9, [x11, #0]
	ldp x9, x10, [x19, #32]
	ldp x11, x12, [x19, #128]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #32]
229:
	ldp x9, x10, [x19, #32]
	stp x9, x10, [x19, #112]
	ldp x9, x10, [x19, #112]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #112]
	ldp x9, x10, [x19, #112]
	ldp x11, x12, [x19, #64]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #112]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks_neon}
	ldp x9, x10, [x19, #112]
	stp x9, x10, [x19, #128]
	ldp x9, x10, [x19, #128]
	ldp x11, x12, [x19, #48]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #128]
	add x11, x19, #0
	ldr x12, [sp, #0]
	ldr x13, [x19, #248]
232:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 232b
	movz x13, #0, lsl #0
	add x11, x19, #0
	add x12, x19, #128
	ldr x24, [x19, #248]
233:
	ldrb w9, [x11, #0]
	ldrb w10, [x12, #0]
	eor x9, x9, x10
	orr x13, x13, x9
	add x11, x11, #1
	add x12, x12, #1
	sub x24, x24, #1
	cbnz x24, 233b
	sub x13, x13, #1
	lsr x13, x13, #63
	str x13, [x19, #0]
	add x23, x21, #0
	add x24, x28, #0
	ldr x9, [x19, #0]
	movz x10, #0, lsl #0
	sub x10, x10, x9
	cbz x24, 234f
235:
	lsr x9, x24, #6
	cbz x9, 236f
	dup v0.2d, x10
	ldr q1, [x23, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x23, #0]
	add x23, x23, #16
	sub x24, x24, #16
	dup v0.2d, x10
	ldr q1, [x23, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x23, #0]
	add x23, x23, #16
	sub x24, x24, #16
	dup v0.2d, x10
	ldr q1, [x23, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x23, #0]
	add x23, x23, #16
	sub x24, x24, #16
	dup v0.2d, x10
	ldr q1, [x23, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x23, #0]
	add x23, x23, #16
	sub x24, x24, #16
	b 237f
236:
	lsr x9, x24, #4
	cbz x9, 238f
	dup v0.2d, x10
	ldr q1, [x23, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x23, #0]
	add x23, x23, #16
	sub x24, x24, #16
	b 239f
238:
	ldrb w9, [x23, #0]
	and w9, w9, w10
	strb w9, [x23, #0]
	add x23, x23, #1
	sub x24, x24, #1
239:
237:
	cbnz x24, 235b
234:
	ldr x0, [x19, #0]
	ldp x20, x21, [x19, #168]
	ldp x22, x23, [x19, #184]
	ldp x24, x25, [x19, #200]
	ldp x26, x27, [x19, #216]
	ldp x28, x30, [x19, #232]
	ldr x19, [x19, #160]
	add sp, sp, #2592
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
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
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
240:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 240b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	ret
	.p2align 6

vg_aes_ocb_init:
	sub sp, sp, #2560
	add x3, sp, #0
	stp x20, x21, [x3, #168]
	stp x22, x23, [x3, #184]
	stp x24, x25, [x3, #200]
	stp x26, x27, [x3, #216]
	stp x28, x30, [x3, #232]
	str x19, [x3, #160]
	add x19, x3, #0
	add x20, x2, #0
	lsr x22, x1, #2
	add x22, x22, #6
	add x3, x19, #512
	bl {vg_aes_expand_key_scratch}
	movz x9, #0, lsl #0
	stp x9, x9, [x20, #240]
	add x2, x20, #240
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks}
	ldp x20, x21, [x19, #168]
	ldp x22, x23, [x19, #184]
	ldp x24, x25, [x19, #200]
	ldp x26, x27, [x19, #216]
	ldp x28, x30, [x19, #232]
	ldr x19, [x19, #160]
	add sp, sp, #2560
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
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
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #2560
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	add sp, sp, #2560
	ret
	.p2align 6

vg_aes_ocb_seal:
	sub sp, sp, #2592
	add x16, sp, #0
	ldr x17, [sp, #2592]
	str x17, [x16, #0]
	ldr x17, [sp, #2600]
	str x17, [x16, #8]
	add x17, sp, #32
	str x17, [x16, #16]
	ldr x9, [sp, #16]
	stp x20, x21, [x9, #168]
	stp x22, x23, [x9, #184]
	stp x24, x25, [x9, #200]
	stp x26, x27, [x9, #216]
	stp x28, x30, [x9, #232]
	str x19, [x9, #160]
	add x19, x9, #0
	add x20, x0, #0
	add x21, x6, #0
	add x22, x1, #0
	add x28, x7, #0
	stp x2, x3, [x19, #272]
	stp x4, x5, [x19, #256]
	ldr x10, [sp, #8]
	str x10, [x19, #248]
	ldp x9, x10, [x20, #240]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #64]
	ldp x9, x10, [x19, #64]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #80]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #32]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #112]
	ldp x12, x13, [x19, #272]
	add x11, x19, #128
	sub x11, x11, x13
	sub x14, x11, #1
	movz x9, #1, lsl #0
	strb w9, [x14, #0]
20:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 20b
	ldr x10, [x19, #248]
	movz x11, #15, lsl #0
	and x10, x10, x11
	lsl x10, x10, #4
	ldrb w9, [x19, #112]
	orr x9, x9, x10
	strb w9, [x19, #112]
	ldrb w9, [x19, #127]
	movz x11, #63, lsl #0
	and x10, x9, x11
	str x10, [x19, #288]
	movz x11, #192, lsl #0
	and x9, x9, x11
	strb w9, [x19, #127]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks}
	ldp x9, x10, [x19, #112]
	rev x9, x9
	rev x10, x10
	lsl x11, x9, #8
	lsr x13, x10, #56
	orr x11, x11, x13
	eor x11, x11, x9
	ldr x12, [x19, #288]
	movz x13, #1, lsl #0
	extr x14, x9, x10, #63
	extr x15, x10, x11, #63
	tst x12, x13
	lsl x13, x11, #1
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #2, lsl #0
	extr x14, x9, x10, #62
	extr x15, x10, x11, #62
	tst x12, x13
	lsl x13, x11, #2
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #4, lsl #0
	extr x14, x9, x10, #60
	extr x15, x10, x11, #60
	tst x12, x13
	lsl x13, x11, #4
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #8, lsl #0
	extr x14, x9, x10, #56
	extr x15, x10, x11, #56
	tst x12, x13
	lsl x13, x11, #8
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #16, lsl #0
	extr x14, x9, x10, #48
	extr x15, x10, x11, #48
	tst x12, x13
	lsl x13, x11, #16
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #32, lsl #0
	extr x14, x9, x10, #32
	extr x15, x10, x11, #32
	tst x12, x13
	lsl x13, x11, #32
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #16]
	stp x9, x10, [x19, #304]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #48]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #144]
	ldp x23, x26, [x19, #256]
	lsr x26, x26, #4
	movz x25, #1, lsl #0
	cbz x26, 21f
22:
	sub x9, x26, #8
	lsr x9, x9, #63
	add x24, x26, #0
	cbz x9, 23f
	b 24f
23:
	movz x24, #8, lsl #0
24:
	add x27, x19, #384
	add x15, x24, #0
25:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 26f
	b 27f
26:
28:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 28b
27:
	ldp x9, x10, [x19, #144]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #144]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #144]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x27, #0]
	add x27, x27, #16
	add x23, x23, #16
	add x25, x25, #1
	sub x15, x15, #1
	cbnz x15, 25b
	add x2, x19, #384
	add x3, x24, #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks}
	add x27, x19, #384
	add x15, x24, #0
29:
	ldp x9, x10, [x19, #48]
	ldp x11, x12, [x27, #0]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #48]
	add x27, x27, #16
	sub x15, x15, #1
	cbnz x15, 29b
	sub x26, x26, x24
	cbnz x26, 22b
21:
	ldr x24, [x19, #264]
	movz x10, #15, lsl #0
	and x24, x24, x10
	cbz x24, 210f
	ldp x9, x10, [x19, #144]
	ldp x11, x12, [x20, #240]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #144]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #384]
	add x11, x19, #384
	add x12, x23, #0
	add x13, x24, #0
211:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 211b
	movz x9, #128, lsl #0
	strb w9, [x11, #0]
	ldp x9, x10, [x19, #384]
	ldp x11, x12, [x19, #144]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #384]
	add x2, x19, #384
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks}
	ldp x9, x10, [x19, #48]
	ldp x11, x12, [x19, #384]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #48]
210:
	lsr x26, x28, #4
	cbz x26, 212f
	add x23, x21, #0
	add x24, x26, #0
	movz x25, #1, lsl #0
	lsr x9, x24, #3
	cbz x9, 213f
	ldr q0, [x19, #80]
	ldp x9, x10, [x19, #80]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q1, [x19, #96]
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q2, [x19, #96]
	ldr q3, [x19, #16]
	ldr q5, [x19, #32]
214:
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v2.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	umov x9, v2.d[0]
	umov x10, v2.d[1]
	stp x9, x10, [x19, #96]
	lsr x14, x25, #2
215:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 215b
	ldr q6, [x19, #96]
	eor v3.16b, v3.16b, v6.16b
	ldr q4, [x23, #0]
	eor v5.16b, v5.16b, v4.16b
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	lsr x9, x24, #3
	cbnz x9, 214b
	str q3, [x19, #16]
	str q5, [x19, #32]
213:
	cbz x24, 216f
217:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 218f
	b 219f
218:
220:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 220b
219:
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x19, #32]
	ldp x11, x12, [x23, #0]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #32]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	cbnz x24, 217b
216:
	add x2, x21, #0
	add x3, x26, #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks}
	ldp x9, x10, [x19, #304]
	stp x9, x10, [x19, #16]
	add x23, x21, #0
	add x24, x26, #0
	movz x25, #1, lsl #0
	lsr x9, x24, #3
	cbz x9, 221f
	ldr q0, [x19, #80]
	ldp x9, x10, [x19, #80]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q1, [x19, #96]
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q2, [x19, #96]
	ldr q3, [x19, #16]
	ldr q5, [x19, #32]
222:
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v2.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	umov x9, v2.d[0]
	umov x10, v2.d[1]
	stp x9, x10, [x19, #96]
	lsr x14, x25, #2
223:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 223b
	ldr q6, [x19, #96]
	eor v3.16b, v3.16b, v6.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	lsr x9, x24, #3
	cbnz x9, 222b
	str q3, [x19, #16]
	str q5, [x19, #32]
221:
	cbz x24, 224f
225:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 226f
	b 227f
226:
228:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 228b
227:
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	cbnz x24, 225b
224:
212:
	movz x10, #15, lsl #0
	and x24, x28, x10
	sub x9, x28, x24
	add x23, x21, x9
	cbz x24, 229f
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x20, #240]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x19, #16]
	stp x9, x10, [x19, #112]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks}
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #128]
	add x11, x19, #128
	add x12, x23, #0
	add x13, x24, #0
230:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 230b
	movz x9, #128, lsl #0
	strb w9, [x11, #0]
	ldp x9, x10, [x19, #32]
	ldp x11, x12, [x19, #128]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #32]
	add x11, x19, #112
	add x12, x23, #0
	add x13, x24, #0
231:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 231b
229:
	ldp x9, x10, [x19, #32]
	stp x9, x10, [x19, #112]
	ldp x9, x10, [x19, #112]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #112]
	ldp x9, x10, [x19, #112]
	ldp x11, x12, [x19, #64]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #112]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks}
	ldp x9, x10, [x19, #112]
	stp x9, x10, [x19, #0]
	ldp x9, x10, [x19, #0]
	ldp x11, x12, [x19, #48]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #0]
	ldr x11, [sp, #0]
	add x12, x19, #0
	ldr x13, [x19, #248]
232:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 232b
	ldp x20, x21, [x19, #168]
	ldp x22, x23, [x19, #184]
	ldp x24, x25, [x19, #200]
	ldp x26, x27, [x19, #216]
	ldp x28, x30, [x19, #232]
	ldr x19, [x19, #160]
	add sp, sp, #2592
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x6, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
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
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
233:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 233b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	ret
	.p2align 6

vg_aes_ocb_open:
	sub sp, sp, #2592
	add x16, sp, #0
	ldr x17, [sp, #2592]
	str x17, [x16, #0]
	ldr x17, [sp, #2600]
	str x17, [x16, #8]
	add x17, sp, #32
	str x17, [x16, #16]
	ldr x9, [sp, #16]
	stp x20, x21, [x9, #168]
	stp x22, x23, [x9, #184]
	stp x24, x25, [x9, #200]
	stp x26, x27, [x9, #216]
	stp x28, x30, [x9, #232]
	str x19, [x9, #160]
	add x19, x9, #0
	add x20, x0, #0
	add x21, x6, #0
	add x22, x1, #0
	add x28, x7, #0
	stp x2, x3, [x19, #272]
	stp x4, x5, [x19, #256]
	ldr x10, [sp, #8]
	str x10, [x19, #248]
	ldp x9, x10, [x20, #240]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #64]
	ldp x9, x10, [x19, #64]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #80]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #32]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #112]
	ldp x12, x13, [x19, #272]
	add x11, x19, #128
	sub x11, x11, x13
	sub x14, x11, #1
	movz x9, #1, lsl #0
	strb w9, [x14, #0]
20:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 20b
	ldr x10, [x19, #248]
	movz x11, #15, lsl #0
	and x10, x10, x11
	lsl x10, x10, #4
	ldrb w9, [x19, #112]
	orr x9, x9, x10
	strb w9, [x19, #112]
	ldrb w9, [x19, #127]
	movz x11, #63, lsl #0
	and x10, x9, x11
	str x10, [x19, #288]
	movz x11, #192, lsl #0
	and x9, x9, x11
	strb w9, [x19, #127]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks}
	ldp x9, x10, [x19, #112]
	rev x9, x9
	rev x10, x10
	lsl x11, x9, #8
	lsr x13, x10, #56
	orr x11, x11, x13
	eor x11, x11, x9
	ldr x12, [x19, #288]
	movz x13, #1, lsl #0
	extr x14, x9, x10, #63
	extr x15, x10, x11, #63
	tst x12, x13
	lsl x13, x11, #1
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #2, lsl #0
	extr x14, x9, x10, #62
	extr x15, x10, x11, #62
	tst x12, x13
	lsl x13, x11, #2
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #4, lsl #0
	extr x14, x9, x10, #60
	extr x15, x10, x11, #60
	tst x12, x13
	lsl x13, x11, #4
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #8, lsl #0
	extr x14, x9, x10, #56
	extr x15, x10, x11, #56
	tst x12, x13
	lsl x13, x11, #8
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #16, lsl #0
	extr x14, x9, x10, #48
	extr x15, x10, x11, #48
	tst x12, x13
	lsl x13, x11, #16
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	movz x13, #32, lsl #0
	extr x14, x9, x10, #32
	extr x15, x10, x11, #32
	tst x12, x13
	lsl x13, x11, #32
	csel x9, x14, x9, ne
	csel x10, x15, x10, ne
	csel x11, x13, x11, ne
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #16]
	stp x9, x10, [x19, #304]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #48]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #144]
	ldp x23, x26, [x19, #256]
	lsr x26, x26, #4
	movz x25, #1, lsl #0
	cbz x26, 21f
22:
	sub x9, x26, #8
	lsr x9, x9, #63
	add x24, x26, #0
	cbz x9, 23f
	b 24f
23:
	movz x24, #8, lsl #0
24:
	add x27, x19, #384
	add x15, x24, #0
25:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 26f
	b 27f
26:
28:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 28b
27:
	ldp x9, x10, [x19, #144]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #144]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #144]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x27, #0]
	add x27, x27, #16
	add x23, x23, #16
	add x25, x25, #1
	sub x15, x15, #1
	cbnz x15, 25b
	add x2, x19, #384
	add x3, x24, #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks}
	add x27, x19, #384
	add x15, x24, #0
29:
	ldp x9, x10, [x19, #48]
	ldp x11, x12, [x27, #0]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #48]
	add x27, x27, #16
	sub x15, x15, #1
	cbnz x15, 29b
	sub x26, x26, x24
	cbnz x26, 22b
21:
	ldr x24, [x19, #264]
	movz x10, #15, lsl #0
	and x24, x24, x10
	cbz x24, 210f
	ldp x9, x10, [x19, #144]
	ldp x11, x12, [x20, #240]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #144]
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #384]
	add x11, x19, #384
	add x12, x23, #0
	add x13, x24, #0
211:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 211b
	movz x9, #128, lsl #0
	strb w9, [x11, #0]
	ldp x9, x10, [x19, #384]
	ldp x11, x12, [x19, #144]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #384]
	add x2, x19, #384
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks}
	ldp x9, x10, [x19, #48]
	ldp x11, x12, [x19, #384]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #48]
210:
	lsr x26, x28, #4
	cbz x26, 212f
	add x23, x21, #0
	add x24, x26, #0
	movz x25, #1, lsl #0
	lsr x9, x24, #3
	cbz x9, 213f
	ldr q0, [x19, #80]
	ldp x9, x10, [x19, #80]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q1, [x19, #96]
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q2, [x19, #96]
	ldr q3, [x19, #16]
	ldr q5, [x19, #32]
214:
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v2.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	umov x9, v2.d[0]
	umov x10, v2.d[1]
	stp x9, x10, [x19, #96]
	lsr x14, x25, #2
215:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 215b
	ldr q6, [x19, #96]
	eor v3.16b, v3.16b, v6.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	lsr x9, x24, #3
	cbnz x9, 214b
	str q3, [x19, #16]
	str q5, [x19, #32]
213:
	cbz x24, 216f
217:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 218f
	b 219f
218:
220:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 220b
219:
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	cbnz x24, 217b
216:
	add x2, x21, #0
	add x3, x26, #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_decrypt_blocks}
	ldp x9, x10, [x19, #304]
	stp x9, x10, [x19, #16]
	add x23, x21, #0
	add x24, x26, #0
	movz x25, #1, lsl #0
	lsr x9, x24, #3
	cbz x9, 221f
	ldr q0, [x19, #80]
	ldp x9, x10, [x19, #80]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q1, [x19, #96]
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	ldr q2, [x19, #96]
	ldr q3, [x19, #16]
	ldr q5, [x19, #32]
222:
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v2.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v1.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	eor v3.16b, v3.16b, v0.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	umov x9, v2.d[0]
	umov x10, v2.d[1]
	stp x9, x10, [x19, #96]
	lsr x14, x25, #2
223:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 223b
	ldr q6, [x19, #96]
	eor v3.16b, v3.16b, v6.16b
	ldr q4, [x23, #0]
	eor v4.16b, v4.16b, v3.16b
	eor v5.16b, v5.16b, v4.16b
	str q4, [x23, #0]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	lsr x9, x24, #3
	cbnz x9, 222b
	str q3, [x19, #16]
	str q5, [x19, #32]
221:
	cbz x24, 224f
225:
	ldp x9, x10, [x19, #80]
	stp x9, x10, [x19, #96]
	add x14, x25, #0
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 226f
	b 227f
226:
228:
	ldp x9, x10, [x19, #96]
	rev x9, x9
	rev x10, x10
	movz x13, #135, lsl #0
	lsr x11, x9, #63
	mul x12, x11, x13
	extr x9, x9, x10, #63
	lsl x10, x10, #1
	eor x10, x10, x12
	rev x9, x9
	rev x10, x10
	stp x9, x10, [x19, #96]
	lsr x14, x14, #1
	movz x12, #1, lsl #0
	and x12, x14, x12
	cbz x12, 228b
227:
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x19, #96]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x23, #0]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x23, #0]
	ldp x9, x10, [x19, #32]
	ldp x11, x12, [x23, #0]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #32]
	add x23, x23, #16
	add x25, x25, #1
	sub x24, x24, #1
	cbnz x24, 225b
224:
212:
	movz x10, #15, lsl #0
	and x24, x28, x10
	sub x9, x28, x24
	add x23, x21, x9
	cbz x24, 229f
	ldp x9, x10, [x19, #16]
	ldp x11, x12, [x20, #240]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x19, #16]
	stp x9, x10, [x19, #112]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks}
	add x11, x19, #112
	add x12, x23, #0
	add x13, x24, #0
230:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 230b
	movz x9, #0, lsl #0
	stp x9, x9, [x19, #128]
	add x11, x19, #128
	add x12, x23, #0
	add x13, x24, #0
231:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 231b
	movz x9, #128, lsl #0
	strb w9, [x11, #0]
	ldp x9, x10, [x19, #32]
	ldp x11, x12, [x19, #128]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #32]
229:
	ldp x9, x10, [x19, #32]
	stp x9, x10, [x19, #112]
	ldp x9, x10, [x19, #112]
	ldp x11, x12, [x19, #16]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #112]
	ldp x9, x10, [x19, #112]
	ldp x11, x12, [x19, #64]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #112]
	add x2, x19, #112
	movz x3, #1, lsl #0
	add x0, x20, #0
	add x1, x22, #0
	add x4, x19, #512
	bl {vg_aes_encrypt_blocks}
	ldp x9, x10, [x19, #112]
	stp x9, x10, [x19, #128]
	ldp x9, x10, [x19, #128]
	ldp x11, x12, [x19, #48]
	eor x9, x9, x11
	eor x10, x10, x12
	stp x9, x10, [x19, #128]
	add x11, x19, #0
	ldr x12, [sp, #0]
	ldr x13, [x19, #248]
232:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 232b
	movz x13, #0, lsl #0
	add x11, x19, #0
	add x12, x19, #128
	ldr x24, [x19, #248]
233:
	ldrb w9, [x11, #0]
	ldrb w10, [x12, #0]
	eor x9, x9, x10
	orr x13, x13, x9
	add x11, x11, #1
	add x12, x12, #1
	sub x24, x24, #1
	cbnz x24, 233b
	sub x13, x13, #1
	lsr x13, x13, #63
	str x13, [x19, #0]
	add x23, x21, #0
	add x24, x28, #0
	ldr x9, [x19, #0]
	movz x10, #0, lsl #0
	sub x10, x10, x9
	cbz x24, 234f
235:
	lsr x9, x24, #6
	cbz x9, 236f
	dup v0.2d, x10
	ldr q1, [x23, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x23, #0]
	add x23, x23, #16
	sub x24, x24, #16
	dup v0.2d, x10
	ldr q1, [x23, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x23, #0]
	add x23, x23, #16
	sub x24, x24, #16
	dup v0.2d, x10
	ldr q1, [x23, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x23, #0]
	add x23, x23, #16
	sub x24, x24, #16
	dup v0.2d, x10
	ldr q1, [x23, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x23, #0]
	add x23, x23, #16
	sub x24, x24, #16
	b 237f
236:
	lsr x9, x24, #4
	cbz x9, 238f
	dup v0.2d, x10
	ldr q1, [x23, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x23, #0]
	add x23, x23, #16
	sub x24, x24, #16
	b 239f
238:
	ldrb w9, [x23, #0]
	and w9, w9, w10
	strb w9, [x23, #0]
	add x23, x23, #1
	sub x24, x24, #1
239:
237:
	cbnz x24, 235b
234:
	ldr x0, [x19, #0]
	ldp x20, x21, [x19, #168]
	ldp x22, x23, [x19, #184]
	ldp x24, x25, [x19, #200]
	ldp x26, x27, [x19, #216]
	ldp x28, x30, [x19, #232]
	ldr x19, [x19, #160]
	add sp, sp, #2592
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x6, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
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
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
240:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 240b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	ret
	.p2align 6
