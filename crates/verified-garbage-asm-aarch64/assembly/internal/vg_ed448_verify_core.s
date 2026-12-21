// The functions of `src/internal/vg_ed448_verify_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_verify_core:
	lsr x9, x2, #8
	cbz x9, 20f
	movz x0, #0, lsl #0
	b 21f
20:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #320
	ldr xzr, [sp]
	add x15, sp, #256
	str x0, [x15, #0]
	add x15, sp, #264
	str x1, [x15, #0]
	add x15, sp, #272
	str x2, [x15, #0]
	add x15, sp, #280
	str x3, [x15, #0]
	add x15, sp, #288
	str x4, [x15, #0]
	add x15, sp, #296
	str x5, [x15, #0]
	add x15, sp, #248
	str x6, [x15, #0]
	movz x9, #26963, lsl #0
	movk x9, #17767, lsl #16
	movk x9, #13412, lsl #32
	movk x9, #14388, lsl #48
	add x15, sp, #0
	str x9, [x15, #0]
	ldr x9, [sp, #272]
	add x9, x9, #0
	lsl x9, x9, #8
	str x9, [x15, #8]
	ldr x15, [sp, #248]
	add x15, x15, #0
	movz x14, #0, lsl #0
	stp x14, x14, [x15, #0]
	stp x14, x14, [x15, #16]
	stp x14, x14, [x15, #32]
	stp x14, x14, [x15, #48]
	stp x14, x14, [x15, #64]
	stp x14, x14, [x15, #80]
	stp x14, x14, [x15, #96]
	stp x14, x14, [x15, #112]
	stp x14, x14, [x15, #128]
	stp x14, x14, [x15, #144]
	stp x14, x14, [x15, #160]
	stp x14, x14, [x15, #176]
	str x14, [x15, #192]
	movz x2, #0, lsl #0
	ldr x0, [sp, #248]
	add x0, x0, #0
	movz x1, #136, lsl #0
	add x3, sp, #0
	movz x4, #10, lsl #0
	ldr x5, [sp, #248]
	add x5, x5, #256
	ldr x16, [sp, #336]
	blr x16
	add x2, x0, #0
	ldr x0, [sp, #248]
	add x0, x0, #0
	movz x1, #136, lsl #0
	ldr x3, [sp, #264]
	add x3, x3, #0
	ldr x4, [sp, #272]
	add x4, x4, #0
	ldr x5, [sp, #248]
	add x5, x5, #256
	ldr x16, [sp, #336]
	blr x16
	add x2, x0, #0
	ldr x0, [sp, #248]
	add x0, x0, #0
	movz x1, #136, lsl #0
	ldr x3, [sp, #296]
	add x3, x3, #0
	movz x4, #57, lsl #0
	ldr x5, [sp, #248]
	add x5, x5, #256
	ldr x16, [sp, #336]
	blr x16
	add x2, x0, #0
	ldr x0, [sp, #248]
	add x0, x0, #0
	movz x1, #136, lsl #0
	ldr x3, [sp, #256]
	add x3, x3, #0
	movz x4, #57, lsl #0
	ldr x5, [sp, #248]
	add x5, x5, #256
	ldr x16, [sp, #336]
	blr x16
	add x2, x0, #0
	ldr x0, [sp, #248]
	add x0, x0, #0
	movz x1, #136, lsl #0
	ldr x3, [sp, #280]
	add x3, x3, #0
	ldr x4, [sp, #288]
	add x4, x4, #0
	ldr x5, [sp, #248]
	add x5, x5, #256
	ldr x16, [sp, #336]
	blr x16
	add x2, x0, #0
	ldr x0, [sp, #248]
	add x0, x0, #0
	movz x1, #136, lsl #0
	movz x3, #31, lsl #0
	ldr x4, [sp, #248]
	add x4, x4, #256
	ldr x16, [sp, #344]
	blr x16
	ldr x0, [sp, #248]
	add x0, x0, #0
	movz x1, #136, lsl #0
	movz x2, #0, lsl #0
	add x3, sp, #16
	movz x4, #114, lsl #0
	ldr x5, [sp, #248]
	add x5, x5, #256
	ldr x16, [sp, #352]
	blr x16
	add x0, sp, #136
	add x1, sp, #16
	ldr x2, [sp, #248]
	add x2, x2, #0
	bl {vg_ed448_scalar_reduce}
	ldr x0, [sp, #256]
	add x0, x0, #0
	ldr x1, [sp, #296]
	add x1, x1, #0
	add x2, sp, #136
	ldr x3, [sp, #248]
	add x3, x3, #0
	bl {vg_ed448_verify_equation}
	add sp, sp, #320
	ldp x29, x30, [sp], #16
21:
	ret
	.p2align 6
