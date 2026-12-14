// The functions of `src/internal/vg_mldsa_mask3_sha3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_mask3_sha3:
	str x19, [x3, #736]
	str x20, [x3, #744]
	str x21, [x3, #752]
	str x22, [x3, #760]
	str x23, [x3, #768]
	add x19, x3, #0
	add x20, x0, #0
	add x21, x1, #0
	add x22, x2, #0
	add x23, x4, #0
	movz x6, #0, lsl #0
	movi v0.2d, #0
	stp q0, q0, [x19, #0]
	stp q0, q0, [x19, #32]
	stp q0, q0, [x19, #64]
	stp q0, q0, [x19, #96]
	stp q0, q0, [x19, #128]
	stp q0, q0, [x19, #160]
	stp q0, q0, [x19, #192]
	stp q0, q0, [x19, #224]
	stp q0, q0, [x19, #256]
	stp q0, q0, [x19, #288]
	stp q0, q0, [x19, #320]
	stp q0, q0, [x19, #352]
	stp q0, q0, [x19, #384]
	stp q0, q0, [x19, #416]
	stp q0, q0, [x19, #448]
	stp q0, q0, [x19, #480]
	stp q0, q0, [x19, #512]
	stp q0, q0, [x19, #544]
	str q0, [x19, #576]
	str x6, [x19, #592]
	add x2, x19, #0
	add x3, x20, #0
	add x4, x3, #66
	ldr x6, [x3, #0]
	ldr x7, [x4, #0]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #0]
	ldr x6, [x3, #8]
	ldr x7, [x4, #8]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #16]
	ldr x6, [x3, #16]
	ldr x7, [x4, #16]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #32]
	ldr x6, [x3, #24]
	ldr x7, [x4, #24]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #48]
	ldr x6, [x3, #32]
	ldr x7, [x4, #32]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #64]
	ldr x6, [x3, #40]
	ldr x7, [x4, #40]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #80]
	ldr x6, [x3, #48]
	ldr x7, [x4, #48]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #96]
	ldr x6, [x3, #56]
	ldr x7, [x4, #56]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #112]
	ldrb w6, [x3, #64]
	ldrb w8, [x3, #65]
	lsl x8, x8, #8
	add x6, x6, x8
	ldrb w7, [x4, #64]
	ldrb w8, [x4, #65]
	lsl x8, x8, #8
	add x7, x7, x8
	movz x9, #31, lsl #16
	add x6, x6, x9
	add x7, x7, x9
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #128]
	movz x9, #32768, lsl #48
	dup v0.2d, x9
	str q0, [x2, #256]
20:
	add x5, x19, #400
	ldp x6, x7, [x21, #0]
	ldp x8, x9, [x5, #0]
	eor x6, x6, x8
	eor x7, x7, x9
	stp x6, x7, [x5, #0]
	ldp x6, x7, [x21, #16]
	ldp x8, x9, [x5, #16]
	eor x6, x6, x8
	eor x7, x7, x9
	stp x6, x7, [x5, #16]
	ldp x6, x7, [x21, #32]
	ldp x8, x9, [x5, #32]
	eor x6, x6, x8
	eor x7, x7, x9
	stp x6, x7, [x5, #32]
	ldp x6, x7, [x21, #48]
	ldp x8, x9, [x5, #48]
	eor x6, x6, x8
	eor x7, x7, x9
	stp x6, x7, [x5, #48]
	ldp x6, x7, [x21, #64]
	ldp x8, x9, [x5, #64]
	eor x6, x6, x8
	eor x7, x7, x9
	stp x6, x7, [x5, #64]
	ldp x6, x7, [x21, #80]
	ldp x8, x9, [x5, #80]
	eor x6, x6, x8
	eor x7, x7, x9
	stp x6, x7, [x5, #80]
	ldp x6, x7, [x21, #96]
	ldp x8, x9, [x5, #96]
	eor x6, x6, x8
	eor x7, x7, x9
	stp x6, x7, [x5, #96]
	ldp x6, x7, [x21, #112]
	ldp x8, x9, [x5, #112]
	eor x6, x6, x8
	eor x7, x7, x9
	stp x6, x7, [x5, #112]
	ldr x6, [x21, #128]
	ldr x8, [x5, #128]
	eor x6, x6, x8
	str x6, [x5, #128]
	add x2, x19, #600
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x19, #400
	bl {vg_keccak_f1600_x3_sha3}
	ldr x30, [x19, #728]
	add x3, x22, #680
	add x4, x22, #1360
	add x5, x19, #400
	ldp x6, x7, [x19, #0]
	ldp x8, x9, [x19, #16]
	stp x6, x8, [x22, #0]
	stp x7, x9, [x3, #0]
	ldp x6, x7, [x19, #32]
	ldp x8, x9, [x19, #48]
	stp x6, x8, [x22, #16]
	stp x7, x9, [x3, #16]
	ldp x6, x7, [x19, #64]
	ldp x8, x9, [x19, #80]
	stp x6, x8, [x22, #32]
	stp x7, x9, [x3, #32]
	ldp x6, x7, [x19, #96]
	ldp x8, x9, [x19, #112]
	stp x6, x8, [x22, #48]
	stp x7, x9, [x3, #48]
	ldp x6, x7, [x19, #128]
	ldp x8, x9, [x19, #144]
	stp x6, x8, [x22, #64]
	stp x7, x9, [x3, #64]
	ldp x6, x7, [x19, #160]
	ldp x8, x9, [x19, #176]
	stp x6, x8, [x22, #80]
	stp x7, x9, [x3, #80]
	ldp x6, x7, [x19, #192]
	ldp x8, x9, [x19, #208]
	stp x6, x8, [x22, #96]
	stp x7, x9, [x3, #96]
	ldp x6, x7, [x19, #224]
	ldp x8, x9, [x19, #240]
	stp x6, x8, [x22, #112]
	stp x7, x9, [x3, #112]
	ldp x6, x7, [x19, #256]
	str x6, [x22, #128]
	str x7, [x3, #128]
	ldp x6, x7, [x5, #0]
	stp x6, x7, [x4, #0]
	ldp x6, x7, [x5, #16]
	stp x6, x7, [x4, #16]
	ldp x6, x7, [x5, #32]
	stp x6, x7, [x4, #32]
	ldp x6, x7, [x5, #48]
	stp x6, x7, [x4, #48]
	ldp x6, x7, [x5, #64]
	stp x6, x7, [x4, #64]
	ldp x6, x7, [x5, #80]
	stp x6, x7, [x4, #80]
	ldp x6, x7, [x5, #96]
	stp x6, x7, [x4, #96]
	ldp x6, x7, [x5, #112]
	stp x6, x7, [x4, #112]
	ldr x6, [x5, #128]
	str x6, [x4, #128]
	add x21, x21, #136
	add x22, x22, #136
	sub x23, x23, #1
	cbnz x23, 20b
	ldr x20, [x19, #744]
	ldr x21, [x19, #752]
	ldr x22, [x19, #760]
	ldr x23, [x19, #768]
	ldr x19, [x19, #736]
	ret
	.p2align 6
