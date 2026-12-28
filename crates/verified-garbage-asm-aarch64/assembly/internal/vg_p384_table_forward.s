// The functions of `src/internal/vg_p384_table_forward.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_table_forward:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v31.d[0], x30
	mov v31.d[1], x19
	add x1, x1, x0
	mov v19.d[0], x1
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
	add x5, x0, #48
	add x26, x0, #48
	add x27, x0, #48
	bl {vg_p384_plain_add}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x5, x0, #192
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_sub}
	add x5, x0, #240
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_add}
	add x5, x0, #144
	add x26, x0, #192
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x5, x0, #192
	add x26, x0, #144
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #384
	mov v22.d[0], x26
	add x26, x0, #192
	add x27, x0, #240
	bl {vg_p384_plain_mul_wide}
	add x5, x0, #144
	add x26, x0, #144
	add x27, x0, #144
	bl {vg_p384_plain_sub}
	add x26, x0, #1584
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1536
	mov v22.d[0], x26
	add x26, x0, #1536
	add x27, x0, #1584
	bl {vg_p384_plain_mul}
	add x26, x0, #1584
	mov v22.d[0], x26
	add x26, x0, #1584
	add x27, x0, #1584
	bl {vg_p384_plain_mul_neg}
	add x26, x0, #1584
	mov v22.d[0], x26
	add x26, x0, #1584
	add x27, x0, #0
	bl {vg_p384_plain_half}
	bl {vg_p384_plain_double}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #0
	bl {vg_p384_plain_half}
	add x19, x0, #0
20:
	sub x5, x19, x0
	lsr x5, x5, #1
	add x5, x5, x0
	add x5, x5, #816
	add x26, x0, #0
	add x27, x19, #1536
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	sub x26, x19, x0
	lsr x26, x26, #1
	add x26, x26, x0
	add x26, x26, #816
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x19, #1536
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x5, x0, #240
	add x26, x0, #48
	add x27, x19, #1584
	bl {vg_p384_plain_sub}
	add x5, x0, #288
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x5, x0, #336
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x5, x19, #1632
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x5, x0, #288
	add x26, x0, #0
	add x27, x19, #1632
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x5, x19, #1680
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	sub x27, x19, x0
	lsr x27, x27, #1
	add x27, x27, x0
	add x27, x27, #816
	bl {vg_p384_plain_mul}
	add x19, x19, #96
	umov x16, v19.d[0]
	sub x16, x16, x19
	cbnz x16, 20b
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #624
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #624
	bl {vg_p384_plain_mul}
	umov x30, v31.d[0]
	umov x19, v31.d[1]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
