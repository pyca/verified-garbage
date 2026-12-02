// The functions of `src/internal/vg_p384_window_add.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_window_add:
	mov v30.d[0], x30
	mov v29.d[0], x30
	movz x1, #1168, lsl #0
	movz x2, #736, lsl #0
	movz x3, #1024, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1216, lsl #0
	movz x2, #784, lsl #0
	movz x3, #1072, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1264, lsl #0
	movz x2, #832, lsl #0
	movz x3, #1120, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	add x15, x0, #1312
	add x1, x0, #736
	add x3, x0, #784
	bl {vg_p384_add_mod_p}
	add x15, x0, #1360
	add x1, x0, #1024
	add x3, x0, #1072
	bl {vg_p384_add_mod_p}
	mov v29.d[0], x30
	movz x1, #1312, lsl #0
	movz x2, #1312, lsl #0
	movz x3, #1360, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	add x15, x0, #1360
	add x1, x0, #1168
	add x3, x0, #1216
	bl {vg_p384_add_mod_p}
	add x15, x0, #1312
	add x1, x0, #1312
	add x3, x0, #1360
	bl {vg_p384_sub_mod_p}
	add x15, x0, #1360
	add x1, x0, #784
	add x3, x0, #832
	bl {vg_p384_add_mod_p}
	add x15, x0, #880
	add x1, x0, #1072
	add x3, x0, #1120
	bl {vg_p384_add_mod_p}
	mov v29.d[0], x30
	movz x1, #1360, lsl #0
	movz x2, #1360, lsl #0
	movz x3, #880, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	add x15, x0, #880
	add x1, x0, #1216
	add x3, x0, #1264
	bl {vg_p384_add_mod_p}
	add x15, x0, #1360
	add x1, x0, #1360
	add x3, x0, #880
	bl {vg_p384_sub_mod_p}
	add x15, x0, #880
	add x1, x0, #736
	add x3, x0, #832
	bl {vg_p384_add_mod_p}
	add x15, x0, #928
	add x1, x0, #1024
	add x3, x0, #1120
	bl {vg_p384_add_mod_p}
	mov v29.d[0], x30
	movz x1, #880, lsl #0
	movz x2, #880, lsl #0
	movz x3, #928, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	add x15, x0, #928
	add x1, x0, #1168
	add x3, x0, #1264
	bl {vg_p384_add_mod_p}
	add x15, x0, #928
	add x1, x0, #880
	add x3, x0, #928
	bl {vg_p384_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #976, lsl #0
	movz x2, #400, lsl #0
	movz x3, #1264, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	add x15, x0, #880
	add x1, x0, #928
	add x3, x0, #976
	bl {vg_p384_sub_mod_p}
	add x15, x0, #976
	add x1, x0, #880
	add x3, x0, #880
	bl {vg_p384_add_mod_p}
	add x15, x0, #880
	add x1, x0, #880
	add x3, x0, #976
	bl {vg_p384_add_mod_p}
	add x15, x0, #976
	add x1, x0, #1216
	add x3, x0, #880
	bl {vg_p384_sub_mod_p}
	add x15, x0, #880
	add x1, x0, #1216
	add x3, x0, #880
	bl {vg_p384_add_mod_p}
	mov v29.d[0], x30
	movz x1, #928, lsl #0
	movz x2, #400, lsl #0
	movz x3, #928, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	add x15, x0, #1216
	add x1, x0, #1264
	add x3, x0, #1264
	bl {vg_p384_add_mod_p}
	add x15, x0, #1264
	add x1, x0, #1216
	add x3, x0, #1264
	bl {vg_p384_add_mod_p}
	add x15, x0, #928
	add x1, x0, #928
	add x3, x0, #1264
	bl {vg_p384_sub_mod_p}
	add x15, x0, #928
	add x1, x0, #928
	add x3, x0, #1168
	bl {vg_p384_sub_mod_p}
	add x15, x0, #1216
	add x1, x0, #928
	add x3, x0, #928
	bl {vg_p384_add_mod_p}
	add x15, x0, #928
	add x1, x0, #1216
	add x3, x0, #928
	bl {vg_p384_add_mod_p}
	add x15, x0, #1216
	add x1, x0, #1168
	add x3, x0, #1168
	bl {vg_p384_add_mod_p}
	add x15, x0, #1168
	add x1, x0, #1216
	add x3, x0, #1168
	bl {vg_p384_add_mod_p}
	add x15, x0, #1168
	add x1, x0, #1168
	add x3, x0, #1264
	bl {vg_p384_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1216, lsl #0
	movz x2, #1360, lsl #0
	movz x3, #928, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1264, lsl #0
	movz x2, #1168, lsl #0
	movz x3, #928, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #928, lsl #0
	movz x2, #880, lsl #0
	movz x3, #976, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	add x15, x0, #928
	add x1, x0, #928
	add x3, x0, #1264
	bl {vg_p384_add_mod_p}
	mov v29.d[0], x30
	movz x1, #880, lsl #0
	movz x2, #1312, lsl #0
	movz x3, #880, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	add x15, x0, #880
	add x1, x0, #880
	add x3, x0, #1216
	bl {vg_p384_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #976, lsl #0
	movz x2, #1360, lsl #0
	movz x3, #976, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1216, lsl #0
	movz x2, #1312, lsl #0
	movz x3, #1168, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	add x15, x0, #976
	add x1, x0, #976
	add x3, x0, #1216
	bl {vg_p384_add_mod_p}
	umov x30, v30.d[0]
	ret
	.p2align 6
