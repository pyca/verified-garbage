// The functions of `src/internal/vg_mldsa87_sign_message_deterministic_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_sign_message_deterministic_core:
	add x7, x6, #0
	add x6, x5, #0
	adrp x5, {VG_MLDSA_ZERO_RND}
	add x5, x5, {VG_MLDSA_ZERO_RND}
	lsr x9, x4, #8
	cbnz x9, 20f
	movz x9, #13312, lsl #0
	movk x9, #2, lsl #16
	add x9, x7, x9
	str x26, [x9, #904]
	str x30, [x9, #912]
	add x26, x9, #0
	str x0, [x26, #920]
	str x1, [x26, #928]
	str x2, [x26, #936]
	str x3, [x26, #944]
	str x4, [x26, #952]
	str x5, [x26, #960]
	str x6, [x26, #968]
	str x7, [x26, #976]
	movz x9, #0, lsl #0
	strb w9, [x26, #984]
	strb w4, [x26, #985]
	add x0, x26, #0
	movz x9, #0, lsl #0
	stp x9, x9, [x0, #0]
	stp x9, x9, [x0, #16]
	stp x9, x9, [x0, #32]
	stp x9, x9, [x0, #48]
	stp x9, x9, [x0, #64]
	stp x9, x9, [x0, #80]
	stp x9, x9, [x0, #96]
	stp x9, x9, [x0, #112]
	stp x9, x9, [x0, #128]
	stp x9, x9, [x0, #144]
	stp x9, x9, [x0, #160]
	stp x9, x9, [x0, #176]
	str x9, [x0, #192]
	movz x2, #0, lsl #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	ldr x3, [x26, #920]
	add x3, x3, #64
	movz x4, #64, lsl #0
	add x5, x26, #200
	ldr x16, [sp, #0]
	blr x16
	movz x2, #64, lsl #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x3, x26, #984
	movz x4, #2, lsl #0
	add x5, x26, #200
	ldr x16, [sp, #0]
	blr x16
	movz x2, #66, lsl #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	ldr x3, [x26, #944]
	ldr x4, [x26, #952]
	add x5, x26, #200
	ldr x16, [sp, #0]
	blr x16
	add x2, x0, #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	ldr x3, [x26, #928]
	ldr x4, [x26, #936]
	add x5, x26, #200
	ldr x16, [sp, #0]
	blr x16
	add x2, x0, #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	movz x3, #31, lsl #0
	add x4, x26, #200
	ldr x16, [sp, #8]
	blr x16
	add x0, x26, #0
	movz x1, #136, lsl #0
	movz x2, #0, lsl #0
	add x3, x26, #840
	movz x4, #64, lsl #0
	add x5, x26, #200
	ldr x16, [sp, #16]
	blr x16
	ldr x0, [x26, #920]
	add x1, x26, #840
	ldr x2, [x26, #960]
	ldr x3, [x26, #968]
	ldr x4, [x26, #976]
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x26, #912]
	ldr x26, [x26, #904]
	b 21f
20:
	movz x0, #2, lsl #0
21:
	ret
	.p2align 6
