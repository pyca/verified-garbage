// The functions of `src/internal/vg_p521_window_double.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_window_double:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v28.d[0], x30
	mov v29.d[0], x30
	movz x1, #1720, lsl #0
	movz x2, #1216, lsl #0
	movz x3, #1216, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1792, lsl #0
	movz x2, #1144, lsl #0
	movz x3, #1144, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1216
	add x3, x0, #1144
	add x4, x0, #1216
	bl {vg_p521_add_mod_p}
	add x5, x0, #1936
	add x3, x0, #1072
	add x4, x0, #1720
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1864, lsl #0
	movz x2, #1072, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1072
	add x3, x0, #1072
	add x4, x0, #1720
	bl {vg_p521_add_mod_p}
	mov v29.d[0], x30
	movz x1, #1216, lsl #0
	movz x2, #1216, lsl #0
	movz x3, #1216, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1936, lsl #0
	movz x2, #1936, lsl #0
	movz x3, #1072, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1216
	add x3, x0, #1216
	add x4, x0, #1792
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1216
	add x3, x0, #1216
	add x4, x0, #1720
	bl {vg_p521_sub_mod_p}
	add x5, x0, #2080
	add x3, x0, #1936
	add x4, x0, #1936
	bl {vg_p521_add_mod_p}
	add x5, x0, #1936
	add x3, x0, #2080
	add x4, x0, #1936
	bl {vg_p521_add_mod_p}
	mov v29.d[0], x30
	movz x1, #1792, lsl #0
	movz x2, #1792, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #2008
	add x3, x0, #1864
	add x4, x0, #1864
	bl {vg_p521_add_mod_p}
	add x5, x0, #2008
	add x3, x0, #2008
	add x4, x0, #2008
	bl {vg_p521_add_mod_p}
	add x5, x0, #2008
	add x3, x0, #2008
	add x4, x0, #2008
	bl {vg_p521_add_mod_p}
	mov v29.d[0], x30
	movz x1, #1072, lsl #0
	movz x2, #1936, lsl #0
	movz x3, #1936, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1864
	add x3, x0, #1864
	add x4, x0, #1864
	bl {vg_p521_add_mod_p}
	add x5, x0, #1864
	add x3, x0, #1864
	add x4, x0, #1864
	bl {vg_p521_add_mod_p}
	add x5, x0, #1072
	add x3, x0, #1072
	add x4, x0, #2008
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1792
	add x3, x0, #1792
	add x4, x0, #1792
	bl {vg_p521_add_mod_p}
	add x5, x0, #1792
	add x3, x0, #1792
	add x4, x0, #1792
	bl {vg_p521_add_mod_p}
	add x5, x0, #1792
	add x3, x0, #1792
	add x4, x0, #1792
	bl {vg_p521_add_mod_p}
	add x5, x0, #1144
	add x3, x0, #1864
	add x4, x0, #1072
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1144, lsl #0
	movz x2, #1936, lsl #0
	movz x3, #1144, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1144
	add x3, x0, #1144
	add x4, x0, #1792
	bl {vg_p521_sub_mod_p}
	umov x30, v28.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
