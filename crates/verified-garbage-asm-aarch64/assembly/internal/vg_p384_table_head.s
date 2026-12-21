// The functions of `src/internal/vg_p384_table_head.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_table_head:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v31.d[0], x30
	add x26, x0, #624
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	add x26, x0, #96
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #672
	add x27, x0, #624
	bl {vg_p384_plain_mul}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #720
	add x27, x0, #624
	bl {vg_p384_plain_mul}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #624
	bl {vg_p384_plain_mul}
	add x26, x0, #1536
	mov v22.d[0], x26
	add x26, x0, #672
	add x27, x0, #624
	bl {vg_p384_plain_mul}
	bl {vg_p384_plain_double}
	add x26, x0, #1536
	mov v22.d[0], x26
	add x26, x0, #1536
	add x27, x0, #192
	bl {vg_p384_plain_mul}
	add x26, x0, #1584
	mov v22.d[0], x26
	add x26, x0, #192
	add x27, x0, #192
	bl {vg_p384_plain_mul_neg}
	add x26, x0, #816
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1536
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #816
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #1536
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #1584
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #336
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1632
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1632
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #1680
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #816
	bl {vg_p384_plain_mul}
	add x26, x0, #864
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1632
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #864
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #1632
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #1680
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #336
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1728
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1728
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #1776
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #864
	bl {vg_p384_plain_mul}
	add x26, x0, #912
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1728
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #912
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #1728
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #1776
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #336
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1824
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1824
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #1872
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #912
	bl {vg_p384_plain_mul}
	add x26, x0, #960
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1824
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #960
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #1824
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #1872
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #336
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1920
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1920
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #1968
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #960
	bl {vg_p384_plain_mul}
	add x26, x0, #1008
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1920
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #1008
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #1920
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #1968
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #336
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2016
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2016
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #2064
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #1008
	bl {vg_p384_plain_mul}
	add x26, x0, #1056
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2016
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #1056
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #2016
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #2064
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #336
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2112
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2112
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #2160
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #1056
	bl {vg_p384_plain_mul}
	add x26, x0, #1104
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2112
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #1104
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #2112
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #2160
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #336
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2208
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2208
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #2256
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #1104
	bl {vg_p384_plain_mul}
	umov x30, v31.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
