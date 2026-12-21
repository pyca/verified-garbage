// The functions of `src/internal/vg_dsa_probable_prime_3072.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_probable_prime_3072:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #272
	ldr xzr, [sp]
	str x30, [sp, #144]
	str x0, [sp, #40]
	str x2, [sp, #112]
	str x3, [sp, #120]
	str x4, [sp, #136]
	movz x3, #0, lsl #0
	str x3, [sp, #128]
	ldr x0, [sp, #40]
	movz x3, #28672, lsl #0
	add x0, x0, x3
	movz x12, #48, lsl #0
	str x12, [x0, #48]
	movz x3, #0, lsl #0
	str x3, [x0, #56]
	add x3, x12, #2
	lsl x3, x3, #3
	add x4, x0, #256
	str x4, [x0, #64]
	add x4, x4, x3
	str x4, [x0, #72]
	add x4, x4, x3
	str x4, [x0, #80]
	add x4, x4, x3
	str x4, [x0, #88]
	add x4, x4, x3
	str x4, [x0, #96]
	add x4, x4, x3
	str x4, [x0, #104]
	add x4, x4, x3
	str x4, [x0, #112]
	add x4, x4, x3
	str x4, [x0, #120]
	add x4, x4, x3
	movz x3, #400, lsl #0
	str x3, [x0, #224]
	ldr x3, [sp, #40]
	movz x4, #26624, lsl #0
	add x3, x3, x4
	str x3, [x0, #128]
	movz x3, #384, lsl #0
	str x3, [x0, #136]
	movz x3, #384, lsl #0
	str x3, [x0, #144]
	movz x3, #128, lsl #0
	str x3, [x0, #152]
	ldr x3, [sp, #40]
	movz x4, #25472, lsl #0
	add x3, x3, x4
	str x3, [x0, #160]
	ldr x3, [sp, #112]
	movz x4, #0, lsl #0
	add x3, x3, x4
	str x3, [x0, #192]
	ldr x3, [sp, #120]
	movz x4, #0, lsl #0
	add x3, x3, x4
	str x3, [x0, #200]
	ldr x3, [sp, #128]
	movz x4, #0, lsl #0
	add x3, x3, x4
	str x3, [x0, #216]
	bl {vg_dsa_prime_bytes}
	ldr x3, [x0, #216]
	ldr x4, [sp, #136]
	str x3, [x4, #0]
	ldr x0, [x0, #248]
	lsr x3, x0, #1
	sub x0, x0, x3
	ldr x30, [sp, #144]
	add sp, sp, #272
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
