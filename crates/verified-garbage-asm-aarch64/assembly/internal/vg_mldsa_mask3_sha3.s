// The functions of `src/internal/vg_mldsa_mask3_sha3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_mask3_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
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
	str x6, [x19, #0]
	str x6, [x19, #8]
	str x6, [x19, #16]
	str x6, [x19, #24]
	str x6, [x19, #32]
	str x6, [x19, #40]
	str x6, [x19, #48]
	str x6, [x19, #56]
	str x6, [x19, #64]
	str x6, [x19, #72]
	str x6, [x19, #80]
	str x6, [x19, #88]
	str x6, [x19, #96]
	str x6, [x19, #104]
	str x6, [x19, #112]
	str x6, [x19, #120]
	str x6, [x19, #128]
	str x6, [x19, #136]
	str x6, [x19, #144]
	str x6, [x19, #152]
	str x6, [x19, #160]
	str x6, [x19, #168]
	str x6, [x19, #176]
	str x6, [x19, #184]
	str x6, [x19, #192]
	str x6, [x19, #200]
	str x6, [x19, #208]
	str x6, [x19, #216]
	str x6, [x19, #224]
	str x6, [x19, #232]
	str x6, [x19, #240]
	str x6, [x19, #248]
	str x6, [x19, #256]
	str x6, [x19, #264]
	str x6, [x19, #272]
	str x6, [x19, #280]
	str x6, [x19, #288]
	str x6, [x19, #296]
	str x6, [x19, #304]
	str x6, [x19, #312]
	str x6, [x19, #320]
	str x6, [x19, #328]
	str x6, [x19, #336]
	str x6, [x19, #344]
	str x6, [x19, #352]
	str x6, [x19, #360]
	str x6, [x19, #368]
	str x6, [x19, #376]
	str x6, [x19, #384]
	str x6, [x19, #392]
	str x6, [x19, #400]
	str x6, [x19, #408]
	str x6, [x19, #416]
	str x6, [x19, #424]
	str x6, [x19, #432]
	str x6, [x19, #440]
	str x6, [x19, #448]
	str x6, [x19, #456]
	str x6, [x19, #464]
	str x6, [x19, #472]
	str x6, [x19, #480]
	str x6, [x19, #488]
	str x6, [x19, #496]
	str x6, [x19, #504]
	str x6, [x19, #512]
	str x6, [x19, #520]
	str x6, [x19, #528]
	str x6, [x19, #536]
	str x6, [x19, #544]
	str x6, [x19, #552]
	str x6, [x19, #560]
	str x6, [x19, #568]
	str x6, [x19, #576]
	str x6, [x19, #584]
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
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
