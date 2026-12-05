// The functions of `src/internal/vg_mldsa_eta4_pack3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_eta4_pack3:
	adrp x2, {VG_MLDSA_ETA4_PACK}
	add x2, x2, {VG_MLDSA_ETA4_PACK}
	ldr q16, [x2, #0]
	ldr q17, [x2, #16]
	movz x3, #24, lsl #0
20:
	ldp q0, q1, [x0, #0]
	tbl v0.16b, {v16.16b}, v0.16b
	tbl v1.16b, {v16.16b}, v1.16b
	uzp2 v2.16b, v0.16b, v1.16b
	uzp1 v0.16b, v0.16b, v1.16b
	sli v0.16b, v2.16b, #4
	eor v0.16b, v0.16b, v17.16b
	str q0, [x1, #0]
	add x0, x0, #32
	add x1, x1, #16
	sub x3, x3, #1
	cbnz x3, 20b
	ret
	.p2align 6
