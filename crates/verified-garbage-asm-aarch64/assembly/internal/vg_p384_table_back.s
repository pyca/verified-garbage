// The functions of `src/internal/vg_p384_table_back.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_table_back:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v31.d[0], x30
	mov v31.d[1], x19
	add x19, x1, x0
20:
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x19, #1536
	mov v22.d[0], x26
	add x26, x19, #1536
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x19, #1584
	mov v22.d[0], x26
	add x26, x19, #1584
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x5, x19, #1584
	add x26, x19, #1584
	add x27, x19, #1584
	bl {vg_p384_plain_add}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	sub x27, x19, x0
	lsr x27, x27, #1
	add x27, x27, x0
	add x27, x27, #768
	bl {vg_p384_plain_mul}
	sub x19, x19, #96
	sub x16, x19, x0
	cbnz x16, 20b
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
	add x5, x0, #1584
	add x26, x0, #1584
	add x27, x0, #1584
	bl {vg_p384_plain_add}
	umov x30, v31.d[0]
	umov x19, v31.d[1]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
