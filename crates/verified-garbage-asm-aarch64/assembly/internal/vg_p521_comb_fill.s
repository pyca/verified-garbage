// The functions of `src/internal/vg_p521_comb_fill.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_comb_fill:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v31.d[0], x30
	movz x16, #4, lsl #0
	mov v28.d[0], x16
20:
	bl {vg_p521_comb_scan}
	bl {vg_p521_comb_scan}
	bl {vg_p521_comb_scan}
	bl {vg_p521_comb_scan}
	bl {vg_p521_comb_scan}
	bl {vg_p521_comb_scan}
	bl {vg_p521_comb_scan}
	bl {vg_p521_comb_point}
	umov x16, v28.d[0]
	sub x16, x16, #1
	mov v28.d[0], x16
	cbnz x16, 20b
	umov x30, v31.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
