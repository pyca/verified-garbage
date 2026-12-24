// The functions of `src/internal/vg_mlkem1024_pair_prf_840_1176_3768_944_15192_12_6_3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_pair_prf_840_1176_3768_944_15192_12_6_3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x2, x27, #1176
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
	add x8, x27, #840
	movz x9, #768, lsl #0
	movz x10, #769, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	add x1, x27, #944
	movz x2, #7942, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_prf_block}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #40]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x2, #16200, lsl #0
	add x2, x27, x2
	str x30, [x19, #1664]
	bl {vg_mlkem_prf_out}
	ldr x30, [x19, #1664]
	add x1, x27, #944
	movz x2, #7943, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_prf_block}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #40]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x2, #16368, lsl #0
	add x2, x27, x2
	str x30, [x19, #1664]
	bl {vg_mlkem_prf_out}
	ldr x30, [x19, #1664]
	add x1, x27, #944
	movz x2, #7944, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_prf_block}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #40]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x2, #16536, lsl #0
	add x2, x27, x2
	str x30, [x19, #1664]
	bl {vg_mlkem_prf_out}
	ldr x30, [x19, #1664]
	movz x21, #10296, lsl #0
	add x21, x27, x21
	movz x23, #10840, lsl #0
	add x23, x27, x23
	add x20, x19, #400
	add x1, x19, #1680
	movz x22, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_reject_both_w16}
	ldr x30, [x19, #1664]
	cbz x6, 20f
	b 21f
20:
	bl {vg_mlkem_extra_pair_w16_nested}
21:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
