// The functions of `src/internal/vg_mldsa_montgomery_dot8.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_montgomery_dot8:
	add x13, x1, #0
	add x14, x2, #0
	movz w10, #8193, lsl #0
	movk w10, #896, lsl #16
	dup v30.4s, w10
	movz w9, #57345, lsl #0
	movk w9, #127, lsl #16
	dup v31.4s, w9
	movz x12, #64, lsl #0
20:
	ldr q16, [x13, #0]
	ldr q17, [x14, #0]
	smull v18.2d, v16.2s, v17.2s
	smull2 v19.2d, v16.4s, v17.4s
	ldr q16, [x13, #1024]
	ldr q17, [x14, #1024]
	smlal v18.2d, v16.2s, v17.2s
	smlal2 v19.2d, v16.4s, v17.4s
	ldr q16, [x13, #2048]
	ldr q17, [x14, #2048]
	smlal v18.2d, v16.2s, v17.2s
	smlal2 v19.2d, v16.4s, v17.4s
	ldr q16, [x13, #3072]
	ldr q17, [x14, #3072]
	smlal v18.2d, v16.2s, v17.2s
	smlal2 v19.2d, v16.4s, v17.4s
	ldr q16, [x13, #4096]
	ldr q17, [x14, #4096]
	smlal v18.2d, v16.2s, v17.2s
	smlal2 v19.2d, v16.4s, v17.4s
	ldr q16, [x13, #5120]
	ldr q17, [x14, #5120]
	smlal v18.2d, v16.2s, v17.2s
	smlal2 v19.2d, v16.4s, v17.4s
	ldr q16, [x13, #6144]
	ldr q17, [x14, #6144]
	smlal v18.2d, v16.2s, v17.2s
	smlal2 v19.2d, v16.4s, v17.4s
	ldr q16, [x13, #7168]
	ldr q17, [x14, #7168]
	smlal v18.2d, v16.2s, v17.2s
	smlal2 v19.2d, v16.4s, v17.4s
	uzp1 v20.4s, v18.4s, v19.4s
	uzp2 v16.4s, v18.4s, v19.4s
	mul v20.4s, v20.4s, v30.4s
	sqdmulh v20.4s, v20.4s, v31.4s
	sshr v20.4s, v20.4s, #1
	sub v16.4s, v16.4s, v20.4s
	str q16, [x0, #0]
	add x0, x0, #16
	add x13, x13, #16
	add x14, x14, #16
	sub x12, x12, #1
	cbnz x12, 20b
	ret
	.p2align 6
