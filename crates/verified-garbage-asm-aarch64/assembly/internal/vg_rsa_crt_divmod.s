// The functions of `src/internal/vg_rsa_crt_divmod.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_crt_divmod:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
20:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 20b
	lsl x6, x12, #6
21:
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	add x16, x0, #256
	add x16, x16, x11
	add x16, x16, x11
22:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 22b
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x14, x12, #1
23:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 23b
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	movz x13, #8, lsl #0
	madd x13, x13, x11, x0
	add x13, x13, #256
24:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 24b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x13, #0]
	sub x4, x7, #1
	csel x15, x4, x7, hs
	movz x16, #8, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #1
	movz x3, #1, lsl #0
	subs x3, x15, x3
25:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	csel x4, x3, x4, hs
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 25b
	add x16, x0, #256
	add x16, x16, x11
	add x16, x16, x11
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	and x4, x4, x15
	orr x3, x3, x4
	str x3, [x16, #0]
	sub x6, x6, #1
	cbnz x6, 21b
	ret
	.p2align 6
