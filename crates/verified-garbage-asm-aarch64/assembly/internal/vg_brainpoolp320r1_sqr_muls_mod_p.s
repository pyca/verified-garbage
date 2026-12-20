// The functions of `src/internal/vg_brainpoolp320r1_sqr_muls_mod_p.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_sqr_muls_mod_p:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v29.d[1], x30
20:
	movz x1, #31, lsl #0
	and x1, x1, x19
	lsr x2, x19, #5
	movz x3, #7, lsl #0
	and x2, x2, x3
	movz x3, #40, lsl #0
	mul x2, x2, x3
	movz x3, #624, lsl #0
	add x2, x2, x3
	bl {vg_brainpoolp320r1_sqr_mul_mod_p}
	lsr x19, x19, #8
	cbnz x19, 20b
	umov x30, v29.d[1]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
