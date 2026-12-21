// The functions of `src/internal/vg_ed25519_verify_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_verify_core:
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
	ldr x0, [sp, #288]
	add x0, x0, #0
	bl {vg_sha512_init}
	ldr x0, [sp, #288]
	add x0, x0, #0
	movz x1, #0, lsl #0
	ldr x2, [sp, #280]
	add x2, x2, #0
	movz x3, #32, lsl #0
	ldr x4, [sp, #288]
	add x4, x4, #192
	ldr x16, [sp, #336]
	blr x16
	ldr x0, [sp, #288]
	add x0, x0, #0
	movz x1, #32, lsl #0
	ldr x2, [sp, #256]
	add x2, x2, #0
	movz x3, #32, lsl #0
	ldr x4, [sp, #288]
	add x4, x4, #192
	ldr x16, [sp, #336]
	blr x16
	ldr x0, [sp, #288]
	add x0, x0, #0
	movz x1, #64, lsl #0
	ldr x2, [sp, #264]
	add x2, x2, #0
	ldr x3, [sp, #272]
	add x3, x3, #0
	ldr x4, [sp, #288]
	add x4, x4, #192
	ldr x16, [sp, #336]
	blr x16
	ldr x0, [sp, #288]
	add x0, x0, #0
	ldr x1, [sp, #272]
	add x1, x1, #64
	add x2, sp, #192
	ldr x3, [sp, #288]
	add x3, x3, #192
	ldr x16, [sp, #344]
	blr x16
	add x0, sp, #128
	add x1, sp, #192
	ldr x2, [sp, #288]
	add x2, x2, #0
	bl {vg_ed25519_scalar_reduce}
	add x15, sp, #0
	movz x14, #0, lsl #0
	str x14, [x15, #160]
	add x15, sp, #0
	movz x14, #0, lsl #0
	str x14, [x15, #168]
	add x15, sp, #0
	movz x14, #0, lsl #0
	str x14, [x15, #176]
	add x15, sp, #0
	movz x14, #0, lsl #0
	str x14, [x15, #184]
	ldr x0, [sp, #256]
	add x0, x0, #0
	ldr x1, [sp, #280]
	add x1, x1, #0
	add x2, sp, #128
	ldr x3, [sp, #288]
	add x3, x3, #0
	bl {vg_ed25519_verify_equation}
	add sp, sp, #320
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
