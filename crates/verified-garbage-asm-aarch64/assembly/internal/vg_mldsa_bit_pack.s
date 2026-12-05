// The functions of `src/internal/vg_mldsa_bit_pack.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_bit_pack:
	sub x9, x4, #576
	cbz x9, 20f
	sub x9, x4, #640
	cbz x9, 22f
	add x2, x3, #0
	movz x13, #57345, lsl #0
	movk x13, #127, lsl #16
	sub x9, x4, #96
	cbz x9, 24f
	sub x9, x4, #128
	cbz x9, 26f
	sub x9, x4, #416
	cbz x9, 28f
	sub x9, x4, #576
	cbz x9, 210f
	movz x12, #0, lsl #0
	movk x12, #8, lsl #16
	movz x11, #128, lsl #0
212:
	movz x9, #0, lsl #0
	ldr w10, [x0, #0]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	add x9, x9, x10
	strb w9, [x2, #0]
	lsr x9, x9, #8
	strb w9, [x2, #1]
	lsr x9, x9, #8
	ldr w10, [x0, #4]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #4
	add x9, x9, x10
	strb w9, [x2, #2]
	lsr x9, x9, #8
	strb w9, [x2, #3]
	lsr x9, x9, #8
	strb w9, [x2, #4]
	lsr x9, x9, #8
	add x0, x0, #8
	add x2, x2, #5
	sub x11, x11, #1
	cbnz x11, 212b
	b 211f
210:
	movz x12, #0, lsl #0
	movk x12, #2, lsl #16
	movz x11, #64, lsl #0
213:
	movz x9, #0, lsl #0
	ldr w10, [x0, #0]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	add x9, x9, x10
	strb w9, [x2, #0]
	lsr x9, x9, #8
	strb w9, [x2, #1]
	lsr x9, x9, #8
	ldr w10, [x0, #4]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #2
	add x9, x9, x10
	strb w9, [x2, #2]
	lsr x9, x9, #8
	strb w9, [x2, #3]
	lsr x9, x9, #8
	ldr w10, [x0, #8]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #4
	add x9, x9, x10
	strb w9, [x2, #4]
	lsr x9, x9, #8
	strb w9, [x2, #5]
	lsr x9, x9, #8
	ldr w10, [x0, #12]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #6
	add x9, x9, x10
	strb w9, [x2, #6]
	lsr x9, x9, #8
	strb w9, [x2, #7]
	lsr x9, x9, #8
	strb w9, [x2, #8]
	lsr x9, x9, #8
	add x0, x0, #16
	add x2, x2, #9
	sub x11, x11, #1
	cbnz x11, 213b
211:
	b 29f
28:
	movz x12, #4096, lsl #0
	movz x11, #32, lsl #0
214:
	movz x9, #0, lsl #0
	ldr w10, [x0, #0]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	add x9, x9, x10
	strb w9, [x2, #0]
	lsr x9, x9, #8
	ldr w10, [x0, #4]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #5
	add x9, x9, x10
	strb w9, [x2, #1]
	lsr x9, x9, #8
	strb w9, [x2, #2]
	lsr x9, x9, #8
	ldr w10, [x0, #8]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #2
	add x9, x9, x10
	strb w9, [x2, #3]
	lsr x9, x9, #8
	ldr w10, [x0, #12]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #7
	add x9, x9, x10
	strb w9, [x2, #4]
	lsr x9, x9, #8
	strb w9, [x2, #5]
	lsr x9, x9, #8
	ldr w10, [x0, #16]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #4
	add x9, x9, x10
	strb w9, [x2, #6]
	lsr x9, x9, #8
	strb w9, [x2, #7]
	lsr x9, x9, #8
	ldr w10, [x0, #20]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #1
	add x9, x9, x10
	strb w9, [x2, #8]
	lsr x9, x9, #8
	ldr w10, [x0, #24]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #6
	add x9, x9, x10
	strb w9, [x2, #9]
	lsr x9, x9, #8
	strb w9, [x2, #10]
	lsr x9, x9, #8
	ldr w10, [x0, #28]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #3
	add x9, x9, x10
	strb w9, [x2, #11]
	lsr x9, x9, #8
	strb w9, [x2, #12]
	lsr x9, x9, #8
	add x0, x0, #32
	add x2, x2, #13
	sub x11, x11, #1
	cbnz x11, 214b
29:
	b 27f
26:
	movz x12, #4, lsl #0
	movz x11, #128, lsl #0
215:
	movz x9, #0, lsl #0
	ldr w10, [x0, #0]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	add x9, x9, x10
	ldr w10, [x0, #4]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #4
	add x9, x9, x10
	strb w9, [x2, #0]
	lsr x9, x9, #8
	add x0, x0, #8
	add x2, x2, #1
	sub x11, x11, #1
	cbnz x11, 215b
27:
	b 25f
24:
	movz x12, #2, lsl #0
	movz x11, #32, lsl #0
216:
	movz x9, #0, lsl #0
	ldr w10, [x0, #0]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	add x9, x9, x10
	ldr w10, [x0, #4]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #3
	add x9, x9, x10
	ldr w10, [x0, #8]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #6
	add x9, x9, x10
	strb w9, [x2, #0]
	lsr x9, x9, #8
	ldr w10, [x0, #12]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #1
	add x9, x9, x10
	ldr w10, [x0, #16]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #4
	add x9, x9, x10
	ldr w10, [x0, #20]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #7
	add x9, x9, x10
	strb w9, [x2, #1]
	lsr x9, x9, #8
	ldr w10, [x0, #24]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #2
	add x9, x9, x10
	ldr w10, [x0, #28]
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	lsl x10, x10, #5
	add x9, x9, x10
	strb w9, [x2, #2]
	lsr x9, x9, #8
	add x0, x0, #32
	add x2, x2, #3
	sub x11, x11, #1
	cbnz x11, 216b
25:
	b 23f
22:
	add x2, x3, #0
	movz x9, #0, lsl #0
	movk x9, #8, lsl #16
	dup v16.4s, w9
	movz x9, #57345, lsl #0
	movk x9, #127, lsl #16
	dup v17.4s, w9
	movz x15, #64, lsl #0
217:
	ldr q0, [x0, #0]
	sub v0.4s, v16.4s, v0.4s
	sshr v4.4s, v0.4s, #31
	and v4.16b, v4.16b, v17.16b
	add v0.4s, v0.4s, v4.4s
	umov w10, v0.s[0]
	add x9, x10, #0
	umov w10, v0.s[1]
	lsl x11, x10, #20
	orr x9, x9, x11
	umov w10, v0.s[2]
	lsl x11, x10, #40
	orr x9, x9, x11
	umov w10, v0.s[3]
	lsl x11, x10, #60
	orr x9, x9, x11
	str x9, [x2, #0]
	lsr x9, x10, #4
	strb w9, [x2, #8]
	lsr x9, x9, #8
	strb w9, [x2, #9]
	lsr x9, x9, #8
	add x0, x0, #16
	add x2, x2, #10
	sub x15, x15, #1
	cbnz x15, 217b
23:
	b 21f
20:
	add x2, x3, #0
	movz x9, #0, lsl #0
	movk x9, #2, lsl #16
	dup v16.4s, w9
	movz x9, #57345, lsl #0
	movk x9, #127, lsl #16
	dup v17.4s, w9
	movz x15, #64, lsl #0
218:
	ldr q0, [x0, #0]
	sub v0.4s, v16.4s, v0.4s
	sshr v4.4s, v0.4s, #31
	and v4.16b, v4.16b, v17.16b
	add v0.4s, v0.4s, v4.4s
	umov w10, v0.s[0]
	add x9, x10, #0
	umov w10, v0.s[1]
	lsl x11, x10, #18
	orr x9, x9, x11
	umov w10, v0.s[2]
	lsl x11, x10, #36
	orr x9, x9, x11
	umov w10, v0.s[3]
	lsl x11, x10, #54
	orr x9, x9, x11
	str x9, [x2, #0]
	lsr x9, x10, #10
	strb w9, [x2, #8]
	add x0, x0, #16
	add x2, x2, #9
	sub x15, x15, #1
	cbnz x15, 218b
21:
	ret
	.p2align 6
