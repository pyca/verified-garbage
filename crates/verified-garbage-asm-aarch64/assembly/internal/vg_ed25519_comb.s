// The functions of `src/internal/vg_ed25519_comb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_comb:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	movz x4, #40230, lsl #0
	movk x4, #35392, lsl #16
	movk x4, #35050, lsl #32
	movk x4, #36456, lsl #48
	movz x5, #52138, lsl #0
	movk x5, #41636, lsl #16
	movk x5, #39791, lsl #32
	movk x5, #18177, lsl #48
	movz x6, #36511, lsl #0
	movk x6, #38684, lsl #16
	movk x6, #4248, lsl #32
	movk x6, #64669, lsl #48
	movz x7, #55668, lsl #0
	movk x7, #12077, lsl #16
	movk x7, #26175, lsl #32
	movk x7, #18838, lsl #48
	stp x4, x5, [x0, #64]
	stp x6, x7, [x0, #80]
	movz x4, #60794, lsl #0
	movk x4, #2591, lsl #16
	movk x4, #10565, lsl #32
	movk x4, #57259, lsl #48
	movz x5, #11707, lsl #0
	movk x5, #2026, lsl #16
	movk x5, #41784, lsl #32
	movk x5, #59263, lsl #48
	movz x6, #13992, lsl #0
	movk x6, #1167, lsl #16
	movk x6, #64320, lsl #32
	movk x6, #18267, lsl #48
	movz x7, #16166, lsl #0
	movk x7, #29248, lsl #16
	movk x7, #49466, lsl #32
	movk x7, #11204, lsl #48
	stp x4, x5, [x0, #96]
	stp x6, x7, [x0, #112]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	stp x4, x5, [x0, #128]
	stp x6, x7, [x0, #144]
	movz x4, #30244, lsl #0
	movk x4, #46776, lsl #16
	movk x4, #64442, lsl #32
	movk x4, #4912, lsl #48
	movz x5, #8756, lsl #0
	movk x5, #32932, lsl #16
	movk x5, #36798, lsl #32
	movk x5, #45598, lsl #48
	movz x6, #2587, lsl #0
	movk x6, #35545, lsl #16
	movk x6, #2947, lsl #32
	movk x6, #62131, lsl #48
	movz x7, #14632, lsl #0
	movk x7, #9107, lsl #16
	movk x7, #18964, lsl #32
	movk x7, #10002, lsl #48
	stp x4, x5, [x0, #160]
	stp x6, x7, [x0, #176]
	movz w11, #1, lsl #0
	movz w2, #0, lsl #0
20:
	add x4, x0, x2
	ldrb w3, [x4, #768]
	lsl x6, x2, #2
	add x5, x0, x6
	lsr x7, x3, #0
	and x7, x7, x11
	strb w7, [x5, #544]
	lsr x7, x3, #1
	and x7, x7, x11
	strb w7, [x5, #545]
	lsr x7, x3, #2
	and x7, x7, x11
	strb w7, [x5, #546]
	lsr x7, x3, #3
	and x7, x7, x11
	strb w7, [x5, #547]
	add x2, x2, #1
	sub x8, x2, #64
	cbnz x8, 20b
	movz w10, #0, lsl #0
	str w10, [x0, #800]
	movz w19, #3, lsl #0
21:
	movz w10, #0, lsl #0
	ldp x12, x13, [x0, #64]
	ldp x14, x15, [x0, #80]
	mul x5, x12, x13
	mul x6, x12, x14
	mul x7, x12, x15
	umulh x2, x12, x13
	umulh x8, x12, x14
	umulh x9, x12, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adc x21, x9, x10
	mul x2, x13, x14
	mul x8, x13, x15
	umulh x9, x13, x14
	umulh x16, x13, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adc x22, x16, x10
	adds x21, x21, x9
	adc x22, x22, x10
	mul x2, x14, x15
	umulh x8, x14, x15
	adds x22, x22, x2
	adc x23, x8, x10
	adds x5, x5, x5
	adcs x6, x6, x6
	adcs x7, x7, x7
	adcs x21, x21, x21
	adcs x22, x22, x22
	adcs x23, x23, x23
	adc x24, x10, x10
	mul x4, x12, x12
	umulh x2, x12, x12
	mul x8, x13, x13
	umulh x9, x13, x13
	mul x16, x14, x14
	umulh x17, x14, x14
	mul x3, x15, x15
	umulh x11, x15, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adcs x22, x22, x17
	adcs x23, x23, x3
	adc x24, x24, x11
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	stp x4, x5, [x0, #320]
	stp x6, x7, [x0, #336]
	movz w10, #0, lsl #0
	ldp x12, x13, [x0, #96]
	ldp x14, x15, [x0, #112]
	mul x5, x12, x13
	mul x6, x12, x14
	mul x7, x12, x15
	umulh x2, x12, x13
	umulh x8, x12, x14
	umulh x9, x12, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adc x21, x9, x10
	mul x2, x13, x14
	mul x8, x13, x15
	umulh x9, x13, x14
	umulh x16, x13, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adc x22, x16, x10
	adds x21, x21, x9
	adc x22, x22, x10
	mul x2, x14, x15
	umulh x8, x14, x15
	adds x22, x22, x2
	adc x23, x8, x10
	adds x5, x5, x5
	adcs x6, x6, x6
	adcs x7, x7, x7
	adcs x21, x21, x21
	adcs x22, x22, x22
	adcs x23, x23, x23
	adc x24, x10, x10
	mul x4, x12, x12
	umulh x2, x12, x12
	mul x8, x13, x13
	umulh x9, x13, x13
	mul x16, x14, x14
	umulh x17, x14, x14
	mul x3, x15, x15
	umulh x11, x15, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adcs x22, x22, x17
	adcs x23, x23, x3
	adc x24, x24, x11
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	stp x4, x5, [x0, #352]
	stp x6, x7, [x0, #368]
	movz w10, #0, lsl #0
	ldp x12, x13, [x0, #128]
	ldp x14, x15, [x0, #144]
	mul x5, x12, x13
	mul x6, x12, x14
	mul x7, x12, x15
	umulh x2, x12, x13
	umulh x8, x12, x14
	umulh x9, x12, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adc x21, x9, x10
	mul x2, x13, x14
	mul x8, x13, x15
	umulh x9, x13, x14
	umulh x16, x13, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adc x22, x16, x10
	adds x21, x21, x9
	adc x22, x22, x10
	mul x2, x14, x15
	umulh x8, x14, x15
	adds x22, x22, x2
	adc x23, x8, x10
	adds x5, x5, x5
	adcs x6, x6, x6
	adcs x7, x7, x7
	adcs x21, x21, x21
	adcs x22, x22, x22
	adcs x23, x23, x23
	adc x24, x10, x10
	mul x4, x12, x12
	umulh x2, x12, x12
	mul x8, x13, x13
	umulh x9, x13, x13
	mul x16, x14, x14
	umulh x17, x14, x14
	mul x3, x15, x15
	umulh x11, x15, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adcs x22, x22, x17
	adcs x23, x23, x3
	adc x24, x24, x11
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	stp x4, x5, [x0, #384]
	stp x6, x7, [x0, #400]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #384]
	ldr x9, [x0, #384]
	adds x4, x4, x9
	ldr x5, [x0, #392]
	ldr x9, [x0, #392]
	adcs x5, x5, x9
	ldr x6, [x0, #400]
	ldr x9, [x0, #400]
	adcs x6, x6, x9
	ldr x7, [x0, #408]
	ldr x9, [x0, #408]
	adcs x7, x7, x9
	csel x8, x11, x10, hs
	adds x4, x4, x8
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	stp x4, x5, [x0, #384]
	stp x6, x7, [x0, #400]
	movz w10, #0, lsl #0
	ldp x12, x13, [x0, #96]
	ldp x14, x15, [x0, #112]
	ldr x3, [x0, #64]
	mul x4, x3, x12
	mul x5, x3, x13
	mul x6, x3, x14
	mul x7, x3, x15
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adc x21, x16, x10
	ldr x3, [x0, #72]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adc x22, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adc x22, x22, x16
	ldr x3, [x0, #80]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adcs x22, x22, x16
	adc x23, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adc x23, x23, x16
	ldr x3, [x0, #88]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adcs x23, x23, x16
	adc x24, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x21, x21, x2
	adcs x22, x22, x8
	adcs x23, x23, x9
	adc x24, x24, x16
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	stp x4, x5, [x0, #416]
	stp x6, x7, [x0, #432]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #416]
	ldr x9, [x0, #416]
	adds x4, x4, x9
	ldr x5, [x0, #424]
	ldr x9, [x0, #424]
	adcs x5, x5, x9
	ldr x6, [x0, #432]
	ldr x9, [x0, #432]
	adcs x6, x6, x9
	ldr x7, [x0, #440]
	ldr x9, [x0, #440]
	adcs x7, x7, x9
	csel x8, x11, x10, hs
	adds x4, x4, x8
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	stp x4, x5, [x0, #416]
	stp x6, x7, [x0, #432]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #352]
	ldr x9, [x0, #320]
	subs x4, x4, x9
	ldr x5, [x0, #360]
	ldr x9, [x0, #328]
	sbcs x5, x5, x9
	ldr x6, [x0, #368]
	ldr x9, [x0, #336]
	sbcs x6, x6, x9
	ldr x7, [x0, #376]
	ldr x9, [x0, #344]
	sbcs x7, x7, x9
	sbcs x8, x10, x10
	and x8, x8, x11
	subs x4, x4, x8
	sbcs x5, x5, x10
	sbcs x6, x6, x10
	sbcs x7, x7, x10
	stp x4, x5, [x0, #448]
	stp x6, x7, [x0, #464]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #384]
	ldr x9, [x0, #448]
	subs x4, x4, x9
	ldr x5, [x0, #392]
	ldr x9, [x0, #456]
	sbcs x5, x5, x9
	ldr x6, [x0, #400]
	ldr x9, [x0, #464]
	sbcs x6, x6, x9
	ldr x7, [x0, #408]
	ldr x9, [x0, #472]
	sbcs x7, x7, x9
	sbcs x8, x10, x10
	and x8, x8, x11
	subs x4, x4, x8
	sbcs x5, x5, x10
	sbcs x6, x6, x10
	sbcs x7, x7, x10
	sbcs x8, x10, x10
	and x8, x8, x11
	sub x4, x4, x8
	stp x4, x5, [x0, #480]
	stp x6, x7, [x0, #496]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #320]
	ldr x9, [x0, #352]
	adds x4, x4, x9
	ldr x5, [x0, #328]
	ldr x9, [x0, #360]
	adcs x5, x5, x9
	ldr x6, [x0, #336]
	ldr x9, [x0, #368]
	adcs x6, x6, x9
	ldr x7, [x0, #344]
	ldr x9, [x0, #376]
	adcs x7, x7, x9
	csel x8, x11, x10, hs
	adds x4, x4, x8
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	str x4, [x0, #512]
	str x5, [x0, #520]
	str x6, [x0, #528]
	str x7, [x0, #536]
	movz w10, #0, lsl #0
	ldp x12, x13, [x0, #480]
	ldp x14, x15, [x0, #496]
	ldr x3, [x0, #416]
	mul x4, x3, x12
	mul x5, x3, x13
	mul x6, x3, x14
	mul x7, x3, x15
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adc x21, x16, x10
	ldr x3, [x0, #424]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adc x22, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adc x22, x22, x16
	ldr x3, [x0, #432]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adcs x22, x22, x16
	adc x23, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adc x23, x23, x16
	ldr x3, [x0, #440]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adcs x23, x23, x16
	adc x24, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x21, x21, x2
	adcs x22, x22, x8
	adcs x23, x23, x9
	adc x24, x24, x16
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	stp x4, x5, [x0, #64]
	stp x6, x7, [x0, #80]
	movz w10, #0, lsl #0
	ldr x12, [x0, #512]
	ldr x13, [x0, #520]
	ldr x14, [x0, #528]
	ldr x15, [x0, #536]
	ldr x3, [x0, #448]
	mul x4, x3, x12
	mul x5, x3, x13
	mul x6, x3, x14
	mul x7, x3, x15
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adc x21, x16, x10
	ldr x3, [x0, #456]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adc x22, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adc x22, x22, x16
	ldr x3, [x0, #464]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adcs x22, x22, x16
	adc x23, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adc x23, x23, x16
	ldr x3, [x0, #472]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adcs x23, x23, x16
	adc x24, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x21, x21, x2
	adcs x22, x22, x8
	adcs x23, x23, x9
	adc x24, x24, x16
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	stp x4, x5, [x0, #96]
	stp x6, x7, [x0, #112]
	movz w10, #0, lsl #0
	ldp x12, x13, [x0, #448]
	ldp x14, x15, [x0, #464]
	ldr x3, [x0, #480]
	mul x4, x3, x12
	mul x5, x3, x13
	mul x6, x3, x14
	mul x7, x3, x15
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adc x21, x16, x10
	ldr x3, [x0, #488]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adc x22, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adc x22, x22, x16
	ldr x3, [x0, #496]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adcs x22, x22, x16
	adc x23, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adc x23, x23, x16
	ldr x3, [x0, #504]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adcs x23, x23, x16
	adc x24, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x21, x21, x2
	adcs x22, x22, x8
	adcs x23, x23, x9
	adc x24, x24, x16
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	stp x4, x5, [x0, #128]
	stp x6, x7, [x0, #144]
	movz w10, #0, lsl #0
	ldr x12, [x0, #512]
	ldr x13, [x0, #520]
	ldr x14, [x0, #528]
	ldr x15, [x0, #536]
	ldr x3, [x0, #416]
	mul x4, x3, x12
	mul x5, x3, x13
	mul x6, x3, x14
	mul x7, x3, x15
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adc x21, x16, x10
	ldr x3, [x0, #424]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adc x22, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adc x22, x22, x16
	ldr x3, [x0, #432]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adcs x22, x22, x16
	adc x23, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adc x23, x23, x16
	ldr x3, [x0, #440]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adcs x23, x23, x16
	adc x24, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x21, x21, x2
	adcs x22, x22, x8
	adcs x23, x23, x9
	adc x24, x24, x16
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	stp x4, x5, [x0, #160]
	stp x6, x7, [x0, #176]
	movz w10, #0, lsl #0
	adrp x1, {VG_ED25519_COMB}
	add x1, x1, {VG_ED25519_COMB}
22:
	dup v1.2d, x30
	bl {vg_ed25519_comb_step}
	umov x30, v1.d[0]
	add x19, x19, #20
	sub x8, x19, #260
	lsr x8, x8, #63
	cbnz x8, 22b
	sub x8, x19, #260
	sub x19, x19, #261
	cbnz x8, 21b
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
