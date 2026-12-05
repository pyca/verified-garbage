// The functions of `src/internal/vg_p384_plain_double.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_plain_double:
	mov v31.d[0], x30
	add x28, x0, #144
	add x26, x0, #96
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x28, x0, #192
	add x26, x0, #48
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x28, x0, #240
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_mul_neg}
	add x28, x0, #288
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_sub}
	add x28, x0, #336
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_add}
	add x28, x0, #288
	add x26, x0, #288
	add x27, x0, #336
	bl {vg_p384_plain_mul_3_2}
	add x28, x0, #96
	add x26, x0, #48
	add x27, x0, #96
	bl {vg_p384_plain_mul_neg}
	add x28, x0, #0
	add x26, x0, #288
	add x27, x0, #240
	bl {vg_p384_plain_sqr_add}
	add x28, x0, #336
	add x26, x0, #0
	add x27, x0, #240
	bl {vg_p384_plain_add}
	add x28, x0, #384
	add x26, x0, #192
	add x27, x0, #0
	bl {vg_p384_plain_sqr_wide}
	add x28, x0, #48
	add x26, x0, #288
	add x27, x0, #336
	bl {vg_p384_plain_mul_add}
	umov x30, v31.d[0]
	ret
	.p2align 6
