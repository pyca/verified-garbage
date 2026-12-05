// The functions of `src/internal/vg_mldsa_norm_lt.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_norm_lt:
	movz w9, #57345, lsl #0
	movk w9, #127, lsl #16
	add w1, w1, #0
	movz x11, #16, lsl #0
	dup v1.4s, w1
	movi v0.2d, #0
	not v2.16b, v0.16b
	not v3.16b, v0.16b
	not v4.16b, v0.16b
	not v5.16b, v0.16b
20:
	ldr q0, [x0, #0]
	sub v0.4s, v0.4s, v1.4s
	umin v2.4s, v2.4s, v0.4s
	ldr q0, [x0, #16]
	sub v0.4s, v0.4s, v1.4s
	umin v3.4s, v3.4s, v0.4s
	ldr q0, [x0, #32]
	sub v0.4s, v0.4s, v1.4s
	umin v4.4s, v4.4s, v0.4s
	ldr q0, [x0, #48]
	sub v0.4s, v0.4s, v1.4s
	umin v5.4s, v5.4s, v0.4s
	add x0, x0, #64
	sub x11, x11, #1
	cbnz x11, 20b
	umin v2.4s, v2.4s, v3.4s
	umin v4.4s, v4.4s, v5.4s
	umin v2.4s, v2.4s, v4.4s
	uzp1 v0.4s, v2.4s, v2.4s
	uzp2 v3.4s, v2.4s, v2.4s
	umin v2.4s, v0.4s, v3.4s
	uzp1 v0.4s, v2.4s, v2.4s
	uzp2 v3.4s, v2.4s, v2.4s
	umin v2.4s, v0.4s, v3.4s
	umov w10, v2.s[0]
	sub x9, x9, x1
	sub x9, x9, x1
	sub x9, x9, x10
	lsr x0, x9, #63
	ret
	.p2align 6
