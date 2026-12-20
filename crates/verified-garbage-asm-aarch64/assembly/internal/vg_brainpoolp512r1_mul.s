// The functions of `src/internal/vg_brainpoolp512r1_mul.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_mul:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x30, [x0, #7168]
	str x19, [x0, #7176]
	str x21, [x0, #7184]
	str x22, [x0, #7192]
	str x23, [x0, #7200]
	str x24, [x0, #7208]
	str x25, [x0, #7216]
	movz x3, #8, lsl #0
	bl {vg_ecw_init}
	movz x19, #14, lsl #0
20:
	bl {vg_brainpoolp512r1_verify_add}
	movz x3, #8, lsl #0
	bl {vg_ecw_store}
	sub x19, x19, #1
	cbnz x19, 20b
	movz x3, #8, lsl #0
	bl {vg_ecw_set_o}
	movz x19, #128, lsl #0
21:
	sub x19, x19, #1
	movz x2, #4, lsl #32
	add x19, x19, x2
22:
	movz x3, #8, lsl #0
	bl {vg_ecw_dbl}
	bl {vg_brainpoolp512r1_verify_add}
	movz x2, #1, lsl #32
	sub x19, x19, x2
	lsr x2, x19, #32
	cbnz x2, 22b
	movz x3, #8, lsl #0
	add x2, x19, #0
	bl {vg_ecw_select}
	bl {vg_brainpoolp512r1_verify_add}
	cbnz x19, 21b
	ldr x30, [x0, #7168]
	ldr x19, [x0, #7176]
	ldr x21, [x0, #7184]
	ldr x22, [x0, #7192]
	ldr x23, [x0, #7200]
	ldr x24, [x0, #7208]
	ldr x25, [x0, #7216]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
