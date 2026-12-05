// The functions of `src/internal/vg_mldsa_row_pack.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_row_pack:
	adrp x9, {VG_MLDSA_ROW_PACK}
	add x9, x9, {VG_MLDSA_ROW_PACK}
	ldr q16, [x9, #0]
	ldr q17, [x9, #16]
	ldr q18, [x9, #32]
	ldr q19, [x9, #48]
	ldr q20, [x9, #64]
	ldr q21, [x9, #80]
	ldr q22, [x9, #96]
	movz x10, #16, lsl #0
20:
	ldr q0, [x0, #0]
	ldr q4, [x1, #0]
	add v0.4s, v0.4s, v4.4s
	sub v4.4s, v0.4s, v16.4s
	umin v0.4s, v0.4s, v4.4s
	add v4.4s, v0.4s, v17.4s
	ushr v4.4s, v4.4s, #13
	ldr q1, [x0, #16]
	ldr q5, [x1, #16]
	add v1.4s, v1.4s, v5.4s
	sub v5.4s, v1.4s, v16.4s
	umin v1.4s, v1.4s, v5.4s
	add v5.4s, v1.4s, v17.4s
	ushr v5.4s, v5.4s, #13
	ldr q2, [x0, #32]
	ldr q6, [x1, #32]
	add v2.4s, v2.4s, v6.4s
	sub v6.4s, v2.4s, v16.4s
	umin v2.4s, v2.4s, v6.4s
	add v6.4s, v2.4s, v17.4s
	ushr v6.4s, v6.4s, #13
	ldr q3, [x0, #48]
	ldr q7, [x1, #48]
	add v3.4s, v3.4s, v7.4s
	sub v7.4s, v3.4s, v16.4s
	umin v3.4s, v3.4s, v7.4s
	add v7.4s, v3.4s, v17.4s
	ushr v7.4s, v7.4s, #13
	uzp1 v4.8h, v4.8h, v5.8h
	uzp1 v5.8h, v6.8h, v7.8h
	rev32 v6.8h, v4.8h
	sli v4.4s, v6.4s, #10
	rev64 v6.4s, v4.4s
	sli v4.2d, v6.2d, #20
	rev32 v7.8h, v5.8h
	sli v5.4s, v7.4s, #10
	rev64 v7.4s, v5.4s
	sli v5.2d, v7.2d, #20
	tbl v6.16b, {v4.16b, v5.16b}, v19.16b
	tbl v7.16b, {v4.16b, v5.16b}, v20.16b
	str q6, [x2, #0]
	add x2, x2, #4
	str q7, [x2, #0]
	add x2, x2, #16
	uzp1 v0.8h, v0.8h, v1.8h
	uzp1 v1.8h, v2.8h, v3.8h
	sub v0.8h, v18.8h, v0.8h
	sub v1.8h, v18.8h, v1.8h
	rev32 v2.8h, v0.8h
	sli v0.4s, v2.4s, #13
	rev64 v2.4s, v0.4s
	sli v0.2d, v2.2d, #26
	rev32 v3.8h, v1.8h
	sli v1.4s, v3.4s, #13
	rev64 v3.4s, v1.4s
	sli v1.2d, v3.2d, #26
	zip1 v2.2d, v0.2d, v1.2d
	zip2 v1.2d, v0.2d, v1.2d
	ushr v3.2d, v2.2d, #48
	sli v3.2d, v1.2d, #4
	tbl v0.16b, {v2.16b, v3.16b}, v21.16b
	tbl v1.16b, {v2.16b, v3.16b}, v22.16b
	str q0, [x3, #0]
	add x3, x3, #10
	str q1, [x3, #0]
	add x3, x3, #16
	add x0, x0, #64
	add x1, x1, #64
	sub x10, x10, #1
	cbnz x10, 20b
	ret
	.p2align 6
