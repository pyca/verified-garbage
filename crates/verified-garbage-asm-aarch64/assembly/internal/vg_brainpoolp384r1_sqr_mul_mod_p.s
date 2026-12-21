// The functions of `src/internal/vg_brainpoolp384r1_sqr_mul_mod_p.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_sqr_mul_mod_p:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v16.d[0], x19
	mov v16.d[1], x30
	mov v17.d[0], x21
	mov v17.d[1], x22
	mov v18.d[0], x23
	mov v18.d[1], x24
	mov v19.d[0], x25
	lsl x19, x2, #16
	add x19, x19, x1
20:
	sub x1, x1, #2
	lsr x1, x1, #63
	lsr x2, x19, #16
	sub x2, x2, #1456
	mul x1, x1, x2
	add x23, x0, #1456
	add x23, x23, x1
	add x21, x0, #1456
	add x22, x0, #1456
	bl {vg_brainpoolp384r1_prod}
	sub x19, x19, #1
	movz x1, #65535, lsl #0
	and x1, x1, x19
	cbnz x1, 20b
	umov x19, v16.d[0]
	umov x30, v16.d[1]
	umov x21, v17.d[0]
	umov x22, v17.d[1]
	umov x23, v18.d[0]
	umov x24, v18.d[1]
	umov x25, v19.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
