// The functions of `src/internal/vg_mldsa_eta2_pack3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_eta2_pack3:
	adrp x2, {VG_MLDSA_ETA2_PACK}
	add x2, x2, {VG_MLDSA_ETA2_PACK}
	ldr q16, [x2, #0]
	ldr q17, [x2, #16]
	ldr q18, [x2, #32]
	movz x3, #24, lsl #0
20:
	ldp q0, q1, [x0, #0]
	tbl v0.16b, {v16.16b}, v0.16b
	tbl v1.16b, {v16.16b}, v1.16b
	uzp2 v2.16b, v0.16b, v1.16b
	uzp1 v0.16b, v0.16b, v1.16b
	sli v0.16b, v2.16b, #3
	ushr v1.8h, v0.8h, #8
	sli v0.8h, v1.8h, #6
	ushr v1.4s, v0.4s, #16
	sli v0.4s, v1.4s, #12
	eor v0.16b, v0.16b, v17.16b
	tbl v0.16b, {v0.16b}, v18.16b
	str q0, [x1, #0]
	add x0, x0, #32
	add x1, x1, #12
	sub x3, x3, #1
	cbnz x3, 20b
	ret
	.p2align 6
