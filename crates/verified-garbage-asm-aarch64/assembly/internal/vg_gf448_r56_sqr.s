// The functions of `src/internal/vg_gf448_r56_sqr.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_gf448_r56_sqr:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v21.d[0], x30
	mov v21.d[1], x21
	mov v22.d[0], x22
	mov v22.d[1], x23
	mov v23.d[0], x24
	mov v23.d[1], x25
	mov v24.d[0], x26
	mov v24.d[1], x27
	mov v25.d[0], x28
	add x10, x0, x2
	add x12, x3, #0
	add x1, x0, x1
	add x3, x0, #0
20:
	bl {vg_gf448_r56_square}
	add x10, x1, #0
	sub x12, x12, #1
	cbnz x12, 20b
	movz x12, #65535, lsl #0
	movk x12, #4095, lsl #16
	umov x30, v21.d[0]
	umov x21, v21.d[1]
	umov x22, v22.d[0]
	umov x23, v22.d[1]
	umov x24, v23.d[0]
	umov x25, v23.d[1]
	umov x26, v24.d[0]
	umov x27, v24.d[1]
	umov x28, v25.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
