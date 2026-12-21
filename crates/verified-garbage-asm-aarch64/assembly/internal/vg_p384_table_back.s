// The functions of `src/internal/vg_p384_table_back.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_table_back:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v31.d[0], x30
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2208
	mov v22.d[0], x26
	add x26, x0, #2208
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #2256
	mov v22.d[0], x26
	add x26, x0, #2256
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #1104
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2112
	mov v22.d[0], x26
	add x26, x0, #2112
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #2160
	mov v22.d[0], x26
	add x26, x0, #2160
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #1056
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2016
	mov v22.d[0], x26
	add x26, x0, #2016
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #2064
	mov v22.d[0], x26
	add x26, x0, #2064
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #1008
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1920
	mov v22.d[0], x26
	add x26, x0, #1920
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #1968
	mov v22.d[0], x26
	add x26, x0, #1968
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #960
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1824
	mov v22.d[0], x26
	add x26, x0, #1824
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #1872
	mov v22.d[0], x26
	add x26, x0, #1872
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #912
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1728
	mov v22.d[0], x26
	add x26, x0, #1728
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #1776
	mov v22.d[0], x26
	add x26, x0, #1776
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #864
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1632
	mov v22.d[0], x26
	add x26, x0, #1632
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #1680
	mov v22.d[0], x26
	add x26, x0, #1680
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #816
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1536
	mov v22.d[0], x26
	add x26, x0, #1536
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #1584
	mov v22.d[0], x26
	add x26, x0, #1584
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	umov x30, v31.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
