// The functions of `src/internal/vg_gf448_r56_pow_p34.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_gf448_r56_pow_p34:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x3, x0, #0
	movz x12, #65535, lsl #0
	movk x12, #4095, lsl #16
	mov v16.d[0], x21
	mov v16.d[1], x22
	mov v17.d[0], x23
	mov v17.d[1], x24
	mov v18.d[0], x25
	mov v18.d[1], x26
	mov v19.d[0], x27
	mov v19.d[1], x28
	mov v20.d[1], x30
	mov v20.d[0], x19
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #1856, lsl #0
	movz x2, #1600, lsl #0
	movz x3, #1, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #1856, lsl #0
	movz x2, #1856, lsl #0
	movz x3, #1600, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #1984, lsl #0
	movz x2, #1856, lsl #0
	movz x3, #2, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #1984, lsl #0
	movz x2, #1984, lsl #0
	movz x3, #1856, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2112, lsl #0
	movz x2, #1984, lsl #0
	movz x3, #4, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2112, lsl #0
	movz x2, #2112, lsl #0
	movz x3, #1984, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2240, lsl #0
	movz x2, #2112, lsl #0
	movz x3, #8, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2240, lsl #0
	movz x2, #2240, lsl #0
	movz x3, #2112, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2368, lsl #0
	movz x2, #2240, lsl #0
	movz x3, #16, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2368, lsl #0
	movz x2, #2368, lsl #0
	movz x3, #2240, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2496, lsl #0
	movz x2, #2368, lsl #0
	movz x3, #32, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2496, lsl #0
	movz x2, #2496, lsl #0
	movz x3, #2368, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2624, lsl #0
	movz x2, #2496, lsl #0
	movz x3, #64, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2624, lsl #0
	movz x2, #2624, lsl #0
	movz x3, #2496, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2624, lsl #0
	movz x2, #2624, lsl #0
	movz x3, #64, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2624, lsl #0
	movz x2, #2624, lsl #0
	movz x3, #2496, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2624, lsl #0
	movz x2, #2624, lsl #0
	movz x3, #16, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2624, lsl #0
	movz x2, #2624, lsl #0
	movz x3, #2240, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2624, lsl #0
	movz x2, #2624, lsl #0
	movz x3, #8, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2624, lsl #0
	movz x2, #2624, lsl #0
	movz x3, #2112, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2624, lsl #0
	movz x2, #2624, lsl #0
	movz x3, #4, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2624, lsl #0
	movz x2, #2624, lsl #0
	movz x3, #1984, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2624, lsl #0
	movz x2, #2624, lsl #0
	movz x3, #2, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2624, lsl #0
	movz x2, #2624, lsl #0
	movz x3, #1856, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2752, lsl #0
	movz x2, #2624, lsl #0
	movz x3, #1, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2752, lsl #0
	movz x2, #2752, lsl #0
	movz x3, #1600, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2752, lsl #0
	movz x2, #2752, lsl #0
	movz x3, #223, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2752, lsl #0
	movz x2, #2752, lsl #0
	movz x3, #2624, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	umov x21, v16.d[0]
	umov x22, v16.d[1]
	umov x23, v17.d[0]
	umov x24, v17.d[1]
	umov x25, v18.d[0]
	umov x26, v18.d[1]
	umov x27, v19.d[0]
	umov x28, v19.d[1]
	umov x30, v20.d[1]
	umov x19, v20.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
