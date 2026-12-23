// The functions of `src/internal/vg_mlkem_decode12.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_decode12:
	movz x9, #4095, lsl #0
	movk x9, #4095, lsl #32
	dup v16.2d, x9
	movz x9, #3329, lsl #0
	movk x9, #3329, lsl #16
	movk x9, #3329, lsl #32
	movk x9, #3329, lsl #48
	dup v17.2d, x9
	movz x9, #256, lsl #0
	movk x9, #513, lsl #16
	movk x9, #1027, lsl #32
	movk x9, #1284, lsl #48
	dup v20.2d, x9
	movz x9, #1798, lsl #0
	movk x9, #2055, lsl #16
	movk x9, #2569, lsl #32
	movk x9, #2826, lsl #48
	mov v20.d[1], x9
	movz x9, #1284, lsl #0
	movk x9, #1541, lsl #16
	movk x9, #2055, lsl #32
	movk x9, #2312, lsl #48
	dup v21.2d, x9
	movz x9, #2826, lsl #0
	movk x9, #3083, lsl #16
	movk x9, #3597, lsl #32
	movk x9, #3854, lsl #48
	mov v21.d[1], x9
	movz x11, #16, lsl #0
20:
	ldr q4, [x0, #0]
	add x9, x0, #8
	ldr q5, [x9, #0]
	tbl v0.16b, {v4.16b}, v20.16b
	ushr v22.8h, v0.8h, #4
	bit v22.16b, v0.16b, v16.16b
	tbl v1.16b, {v5.16b}, v21.16b
	ushr v23.8h, v1.8h, #4
	bit v23.16b, v1.16b, v16.16b
	cmhs v0.8h, v22.8h, v17.8h
	and v0.16b, v0.16b, v17.16b
	sub v0.8h, v22.8h, v0.8h
	cmhs v1.8h, v23.8h, v17.8h
	and v1.16b, v1.16b, v17.16b
	sub v1.8h, v23.8h, v1.8h
	str q0, [x1, #0]
	str q1, [x1, #16]
	add x0, x0, #24
	add x1, x1, #32
	sub x11, x11, #1
	cbnz x11, 20b
	ret
	.p2align 6
