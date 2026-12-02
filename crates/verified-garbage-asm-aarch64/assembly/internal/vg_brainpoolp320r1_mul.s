// The functions of `src/internal/vg_brainpoolp320r1_mul.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_mul:
	str x30, [x0, #2184]
	str x19, [x0, #2192]
	movz x19, #40, lsl #0
	movz x5, #1, lsl #0
20:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #1304]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #1864]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #1865]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #1866]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #1867]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #1868]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #1869]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #1870]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #1871]
	cbnz x19, 20b
	ldr x1, [x0, #624]
	str x1, [x0, #1224]
	ldr x1, [x0, #632]
	str x1, [x0, #1232]
	ldr x1, [x0, #640]
	str x1, [x0, #1240]
	ldr x1, [x0, #648]
	str x1, [x0, #1248]
	ldr x1, [x0, #656]
	str x1, [x0, #1256]
	ldr x1, [x0, #664]
	str x1, [x0, #1264]
	ldr x1, [x0, #672]
	str x1, [x0, #1272]
	ldr x1, [x0, #680]
	str x1, [x0, #1280]
	ldr x1, [x0, #688]
	str x1, [x0, #1288]
	ldr x1, [x0, #696]
	str x1, [x0, #1296]
	ldr x1, [x0, #184]
	str x1, [x0, #624]
	ldr x1, [x0, #192]
	str x1, [x0, #632]
	ldr x1, [x0, #200]
	str x1, [x0, #640]
	ldr x1, [x0, #208]
	str x1, [x0, #648]
	ldr x1, [x0, #216]
	str x1, [x0, #656]
	ldr x1, [x0, #264]
	str x1, [x0, #664]
	ldr x1, [x0, #272]
	str x1, [x0, #672]
	ldr x1, [x0, #280]
	str x1, [x0, #680]
	ldr x1, [x0, #288]
	str x1, [x0, #688]
	ldr x1, [x0, #296]
	str x1, [x0, #696]
	ldr x1, [x0, #184]
	str x1, [x0, #704]
	ldr x1, [x0, #192]
	str x1, [x0, #712]
	ldr x1, [x0, #200]
	str x1, [x0, #720]
	ldr x1, [x0, #208]
	str x1, [x0, #728]
	ldr x1, [x0, #216]
	str x1, [x0, #736]
	movz x19, #320, lsl #0
21:
	sub x19, x19, #1
	ldr q31, [x0, #624]
	str q31, [x0, #864]
	ldr q31, [x0, #640]
	str q31, [x0, #880]
	ldr q31, [x0, #656]
	str q31, [x0, #896]
	ldr q31, [x0, #672]
	str q31, [x0, #912]
	ldr q31, [x0, #688]
	str q31, [x0, #928]
	ldr q31, [x0, #704]
	str q31, [x0, #944]
	ldr q31, [x0, #720]
	str q31, [x0, #960]
	ldr x1, [x0, #736]
	str x1, [x0, #976]
	bl {vg_brainpoolp320r1_verify_add}
	movz x7, #0, lsl #0
	add x16, x0, x19
	ldrb w1, [x16, #1864]
	sub x3, x7, x1
	ldr x1, [x0, #1224]
	and x1, x1, x3
	str x1, [x0, #864]
	ldr x1, [x0, #1232]
	and x1, x1, x3
	str x1, [x0, #872]
	ldr x1, [x0, #1240]
	and x1, x1, x3
	str x1, [x0, #880]
	ldr x1, [x0, #1248]
	and x1, x1, x3
	str x1, [x0, #888]
	ldr x1, [x0, #1256]
	and x1, x1, x3
	str x1, [x0, #896]
	ldr x1, [x0, #264]
	ldr x2, [x0, #1264]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #904]
	ldr x1, [x0, #272]
	ldr x2, [x0, #1272]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #912]
	ldr x1, [x0, #280]
	ldr x2, [x0, #1280]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #920]
	ldr x1, [x0, #288]
	ldr x2, [x0, #1288]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #928]
	ldr x1, [x0, #296]
	ldr x2, [x0, #1296]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #936]
	ldr x1, [x0, #264]
	and x1, x1, x3
	str x1, [x0, #944]
	ldr x1, [x0, #272]
	and x1, x1, x3
	str x1, [x0, #952]
	ldr x1, [x0, #280]
	and x1, x1, x3
	str x1, [x0, #960]
	ldr x1, [x0, #288]
	and x1, x1, x3
	str x1, [x0, #968]
	ldr x1, [x0, #296]
	and x1, x1, x3
	str x1, [x0, #976]
	bl {vg_brainpoolp320r1_verify_add}
	cbnz x19, 21b
	ldr x30, [x0, #2184]
	ldr x19, [x0, #2192]
	ret
	.p2align 6
