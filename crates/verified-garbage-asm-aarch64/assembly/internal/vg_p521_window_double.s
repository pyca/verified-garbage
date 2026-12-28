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
	movz x1, #2800, lsl #0
	movz x2, #2296, lsl #0
	movz x3, #2296, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2872, lsl #0
	movz x2, #2224, lsl #0
	movz x3, #2224, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #2296
	add x3, x0, #2224
	add x4, x0, #2296
	bl {vg_p521_add_mod_p}
	add x5, x0, #3016
	add x3, x0, #2152
	add x4, x0, #2800
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #2944, lsl #0
	movz x2, #2152, lsl #0
	movz x3, #2872, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #2152
	add x3, x0, #2152
	add x4, x0, #2800
	bl {vg_p521_add_mod_p}
	mov v29.d[0], x30
	movz x1, #2296, lsl #0
	movz x2, #2296, lsl #0
	movz x3, #2296, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3016, lsl #0
	movz x2, #3016, lsl #0
	movz x3, #2152, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #2296
	add x3, x0, #2296
	add x4, x0, #2872
	bl {vg_p521_sub_mod_p}
	add x5, x0, #2296
	add x3, x0, #2296
	add x4, x0, #2800
	bl {vg_p521_sub_mod_p}
	add x5, x0, #3160
	add x3, x0, #3016
	add x4, x0, #3016
	bl {vg_p521_add_mod_p}
	add x5, x0, #3016
	add x3, x0, #3160
	add x4, x0, #3016
	bl {vg_p521_add_mod_p}
	mov v29.d[0], x30
	movz x1, #2872, lsl #0
	movz x2, #2872, lsl #0
	movz x3, #2872, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #3088
	add x3, x0, #2944
	add x4, x0, #2944
	bl {vg_p521_add_mod_p}
	add x5, x0, #3088
	add x3, x0, #3088
	add x4, x0, #3088
	bl {vg_p521_add_mod_p}
	add x5, x0, #3088
	add x3, x0, #3088
	add x4, x0, #3088
	bl {vg_p521_add_mod_p}
	mov v29.d[0], x30
	movz x1, #2152, lsl #0
	movz x2, #3016, lsl #0
	movz x3, #3016, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #2944
	add x3, x0, #2944
	add x4, x0, #2944
	bl {vg_p521_add_mod_p}
	add x5, x0, #2944
	add x3, x0, #2944
	add x4, x0, #2944
	bl {vg_p521_add_mod_p}
	add x5, x0, #2152
	add x3, x0, #2152
	add x4, x0, #3088
	bl {vg_p521_sub_mod_p}
	add x5, x0, #2872
	add x3, x0, #2872
	add x4, x0, #2872
	bl {vg_p521_add_mod_p}
	add x5, x0, #2872
	add x3, x0, #2872
	add x4, x0, #2872
	bl {vg_p521_add_mod_p}
	add x5, x0, #2872
	add x3, x0, #2872
	add x4, x0, #2872
	bl {vg_p521_add_mod_p}
	add x5, x0, #2224
	add x3, x0, #2944
	add x4, x0, #2152
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #2224, lsl #0
	movz x2, #3016, lsl #0
	movz x3, #2224, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #2224
	add x3, x0, #2224
	add x4, x0, #2872
	bl {vg_p521_sub_mod_p}
	umov x30, v28.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
