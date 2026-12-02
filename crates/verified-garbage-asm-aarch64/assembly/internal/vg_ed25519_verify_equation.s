// The functions of `src/internal/vg_ed25519_verify_equation.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_verify_equation:
	add x8, x2, #0
	add x2, x3, #0
	str x19, [x2, #0]
	str x20, [x2, #8]
	str x21, [x2, #16]
	str x22, [x2, #24]
	str x23, [x2, #32]
	str x24, [x2, #40]
	str x0, [x2, #7936]
	str x1, [x2, #7944]
	str x8, [x2, #7952]
	add x0, x2, #0
	ldr x2, [x0, #7944]
	add x2, x2, #32
	movz w10, #0, lsl #0
	ldr x4, [x2, #0]
	ldr x5, [x2, #8]
	ldr x6, [x2, #16]
	ldr x7, [x2, #24]
	add x21, x4, #0
	add x22, x5, #0
	add x23, x6, #0
	add x24, x7, #0
	movz x3, #54253, lsl #0
	movk x3, #23797, lsl #16
	movk x3, #25370, lsl #32
	movk x3, #22546, lsl #48
	subs x4, x4, x3
	movz x3, #40150, lsl #0
	movk x3, #41719, lsl #16
	movk x3, #63966, lsl #32
	movk x3, #5342, lsl #48
	sbcs x5, x5, x3
	sbcs x6, x6, x10
	movz x3, #0, lsl #0
	movk x3, #0, lsl #16
	movk x3, #0, lsl #32
	movk x3, #4096, lsl #48
	sbcs x7, x7, x3
	sbcs x8, x10, x10
	cbnz x8, 20f
	movz w8, #0, lsl #0
	b 21f
20:
	movz w19, #1, lsl #0
	str x19, [x0, #7680]
22:
	ldr x19, [x0, #7680]
	lsl x2, x19, #3
	add x2, x2, x0
	ldr x2, [x2, #7936]
	ldr x1, [x2, #24]
	lsr x1, x1, #63
	ldr x4, [x2, #0]
	ldr x5, [x2, #8]
	ldr x6, [x2, #16]
	ldr x7, [x2, #24]
	movz x8, #65535, lsl #0
	movk x8, #65535, lsl #16
	movk x8, #65535, lsl #32
	movk x8, #32767, lsl #48
	and x7, x7, x8
	str x4, [x0, #96]
	str x5, [x0, #104]
	str x6, [x0, #112]
	str x7, [x0, #120]
	movz w10, #0, lsl #0
	movz w11, #19, lsl #0
	adds x21, x4, x11
	adcs x22, x5, x10
	adcs x23, x6, x10
	adcs x24, x7, x10
	lsr x8, x24, #63
	cbz x8, 23f
	movz w8, #0, lsl #0
	b 24f
23:
	movz x4, #30883, lsl #0
	movk x4, #4953, lsl #16
	movk x4, #19914, lsl #32
	movk x4, #30187, lsl #48
	movz x5, #55467, lsl #0
	movk x5, #16705, lsl #16
	movk x5, #2637, lsl #32
	movk x5, #112, lsl #48
	movz x6, #59544, lsl #0
	movk x6, #30585, lsl #16
	movk x6, #16505, lsl #32
	movk x6, #36039, lsl #48
	movz x7, #65139, lsl #0
	movk x7, #11119, lsl #16
	movk x7, #27886, lsl #32
	movk x7, #20995, lsl #48
	str x4, [x0, #576]
	str x5, [x0, #584]
	str x6, [x0, #592]
	str x7, [x0, #600]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	str x4, [x0, #192]
	str x5, [x0, #200]
	str x6, [x0, #208]
	str x7, [x0, #216]
	movz w10, #0, lsl #0
	ldr x12, [x0, #96]
	ldr x13, [x0, #104]
	ldr x14, [x0, #112]
	ldr x15, [x0, #120]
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
	str x4, [x0, #224]
	str x5, [x0, #232]
	str x6, [x0, #240]
	str x7, [x0, #248]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #224]
	ldr x9, [x0, #192]
	subs x4, x4, x9
	ldr x5, [x0, #232]
	ldr x9, [x0, #200]
	sbcs x5, x5, x9
	ldr x6, [x0, #240]
	ldr x9, [x0, #208]
	sbcs x6, x6, x9
	ldr x7, [x0, #248]
	ldr x9, [x0, #216]
	sbcs x7, x7, x9
	sbcs x8, x10, x10
	and x8, x8, x11
	subs x4, x4, x8
	sbcs x5, x5, x10
	sbcs x6, x6, x10
	sbcs x7, x7, x10
	str x4, [x0, #256]
	str x5, [x0, #264]
	str x6, [x0, #272]
	str x7, [x0, #280]
	movz w10, #0, lsl #0
	ldr x12, [x0, #96]
	ldr x13, [x0, #104]
	ldr x14, [x0, #112]
	ldr x15, [x0, #120]
	ldr x3, [x0, #576]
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
	ldr x3, [x0, #584]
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
	ldr x3, [x0, #592]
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
	ldr x3, [x0, #600]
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
	str x4, [x0, #288]
	str x5, [x0, #296]
	str x6, [x0, #304]
	str x7, [x0, #312]
	movz w10, #0, lsl #0
	ldr x12, [x0, #96]
	ldr x13, [x0, #104]
	ldr x14, [x0, #112]
	ldr x15, [x0, #120]
	ldr x3, [x0, #288]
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
	ldr x3, [x0, #296]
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
	ldr x3, [x0, #304]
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
	ldr x3, [x0, #312]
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
	str x4, [x0, #288]
	str x5, [x0, #296]
	str x6, [x0, #304]
	str x7, [x0, #312]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #288]
	ldr x9, [x0, #192]
	adds x4, x4, x9
	ldr x5, [x0, #296]
	ldr x9, [x0, #200]
	adcs x5, x5, x9
	ldr x6, [x0, #304]
	ldr x9, [x0, #208]
	adcs x6, x6, x9
	ldr x7, [x0, #312]
	ldr x9, [x0, #216]
	adcs x7, x7, x9
	csel x8, x11, x10, hs
	adds x4, x4, x8
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	str x4, [x0, #288]
	str x5, [x0, #296]
	str x6, [x0, #304]
	str x7, [x0, #312]
	movz w10, #0, lsl #0
	ldr x12, [x0, #288]
	ldr x13, [x0, #296]
	ldr x14, [x0, #304]
	ldr x15, [x0, #312]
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
	str x4, [x0, #320]
	str x5, [x0, #328]
	str x6, [x0, #336]
	str x7, [x0, #344]
	movz w10, #0, lsl #0
	ldr x12, [x0, #288]
	ldr x13, [x0, #296]
	ldr x14, [x0, #304]
	ldr x15, [x0, #312]
	ldr x3, [x0, #320]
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
	ldr x3, [x0, #328]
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
	ldr x3, [x0, #336]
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
	ldr x3, [x0, #344]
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
	str x4, [x0, #352]
	str x5, [x0, #360]
	str x6, [x0, #368]
	str x7, [x0, #376]
	movz w10, #0, lsl #0
	ldr x12, [x0, #352]
	ldr x13, [x0, #360]
	ldr x14, [x0, #368]
	ldr x15, [x0, #376]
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
	str x4, [x0, #384]
	str x5, [x0, #392]
	str x6, [x0, #400]
	str x7, [x0, #408]
	movz w10, #0, lsl #0
	ldr x12, [x0, #288]
	ldr x13, [x0, #296]
	ldr x14, [x0, #304]
	ldr x15, [x0, #312]
	ldr x3, [x0, #384]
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
	ldr x3, [x0, #392]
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
	ldr x3, [x0, #400]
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
	ldr x3, [x0, #408]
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
	str x4, [x0, #384]
	str x5, [x0, #392]
	str x6, [x0, #400]
	str x7, [x0, #408]
	movz w10, #0, lsl #0
	ldr x12, [x0, #384]
	ldr x13, [x0, #392]
	ldr x14, [x0, #400]
	ldr x15, [x0, #408]
	ldr x3, [x0, #256]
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
	ldr x3, [x0, #264]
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
	ldr x3, [x0, #272]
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
	ldr x3, [x0, #280]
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
	str x4, [x0, #128]
	str x5, [x0, #136]
	str x6, [x0, #144]
	str x7, [x0, #152]
	mov v31.d[0], x30
	bl {vg_gf25519_r64_pow250}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	ldr x12, [x0, #544]
	ldr x13, [x0, #552]
	ldr x14, [x0, #560]
	ldr x15, [x0, #568]
	movz w19, #2, lsl #0
	bl {vg_gf25519_r64_sqrn}
	ldr x3, [x0, #128]
	ldr x11, [x0, #136]
	ldr x20, [x0, #144]
	ldr x24, [x0, #152]
	bl {vg_gf25519_r64_mul}
	str x4, [x0, #544]
	str x5, [x0, #552]
	str x6, [x0, #560]
	str x7, [x0, #568]
	umov x30, v31.d[0]
	movz x4, #0, lsl #48
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	str x4, [x0, #224]
	str x5, [x0, #232]
	str x6, [x0, #240]
	str x7, [x0, #248]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #224]
	ldr x9, [x0, #256]
	subs x4, x4, x9
	ldr x5, [x0, #232]
	ldr x9, [x0, #264]
	sbcs x5, x5, x9
	ldr x6, [x0, #240]
	ldr x9, [x0, #272]
	sbcs x6, x6, x9
	ldr x7, [x0, #248]
	ldr x9, [x0, #280]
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
	str x4, [x0, #448]
	str x5, [x0, #456]
	str x6, [x0, #464]
	str x7, [x0, #472]
	movz w10, #0, lsl #0
	ldr x12, [x0, #352]
	ldr x13, [x0, #360]
	ldr x14, [x0, #368]
	ldr x15, [x0, #376]
	ldr x3, [x0, #256]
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
	ldr x3, [x0, #264]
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
	ldr x3, [x0, #272]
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
	ldr x3, [x0, #280]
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
	str x4, [x0, #64]
	str x5, [x0, #72]
	str x6, [x0, #80]
	str x7, [x0, #88]
	movz w10, #0, lsl #0
	ldr x12, [x0, #544]
	ldr x13, [x0, #552]
	ldr x14, [x0, #560]
	ldr x15, [x0, #568]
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
	str x4, [x0, #64]
	str x5, [x0, #72]
	str x6, [x0, #80]
	str x7, [x0, #88]
	movz w10, #0, lsl #0
	ldr x12, [x0, #64]
	ldr x13, [x0, #72]
	ldr x14, [x0, #80]
	ldr x15, [x0, #88]
	ldr x3, [x0, #288]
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
	ldr x3, [x0, #296]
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
	ldr x3, [x0, #304]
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
	ldr x3, [x0, #312]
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
	str x4, [x0, #416]
	str x5, [x0, #424]
	str x6, [x0, #432]
	str x7, [x0, #440]
	movz w10, #0, lsl #0
	ldr x12, [x0, #64]
	ldr x13, [x0, #72]
	ldr x14, [x0, #80]
	ldr x15, [x0, #88]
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
	str x4, [x0, #416]
	str x5, [x0, #424]
	str x6, [x0, #432]
	str x7, [x0, #440]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #416]
	ldr x9, [x0, #256]
	subs x4, x4, x9
	ldr x5, [x0, #424]
	ldr x9, [x0, #264]
	sbcs x5, x5, x9
	ldr x6, [x0, #432]
	ldr x9, [x0, #272]
	sbcs x6, x6, x9
	ldr x7, [x0, #440]
	ldr x9, [x0, #280]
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
	str x4, [x0, #736]
	str x5, [x0, #744]
	str x6, [x0, #752]
	str x7, [x0, #760]
	movz w10, #0, lsl #0
	movz w11, #19, lsl #0
	movz x2, #65535, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #32767, lsl #48
	ldr x4, [x0, #736]
	ldr x5, [x0, #744]
	ldr x6, [x0, #752]
	ldr x7, [x0, #760]
	lsr x8, x7, #63
	and x7, x7, x2
	mul x3, x8, x11
	adds x4, x4, x3
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adds x21, x4, x11
	adcs x22, x5, x10
	adcs x23, x6, x10
	adcs x24, x7, x10
	lsr x8, x24, #63
	and x24, x24, x2
	sub x3, x10, x8
	eor x21, x21, x4
	and x21, x21, x3
	eor x4, x4, x21
	eor x22, x22, x5
	and x22, x22, x3
	eor x5, x5, x22
	eor x23, x23, x6
	and x23, x23, x3
	eor x6, x6, x23
	eor x24, x24, x7
	and x24, x24, x3
	eor x7, x7, x24
	orr x8, x4, x5
	orr x8, x8, x6
	orr x8, x8, x7
	cbz x8, 25f
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #416]
	ldr x9, [x0, #448]
	subs x4, x4, x9
	ldr x5, [x0, #424]
	ldr x9, [x0, #456]
	sbcs x5, x5, x9
	ldr x6, [x0, #432]
	ldr x9, [x0, #464]
	sbcs x6, x6, x9
	ldr x7, [x0, #440]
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
	str x4, [x0, #736]
	str x5, [x0, #744]
	str x6, [x0, #752]
	str x7, [x0, #760]
	movz w10, #0, lsl #0
	movz w11, #19, lsl #0
	movz x2, #65535, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #32767, lsl #48
	ldr x4, [x0, #736]
	ldr x5, [x0, #744]
	ldr x6, [x0, #752]
	ldr x7, [x0, #760]
	lsr x8, x7, #63
	and x7, x7, x2
	mul x3, x8, x11
	adds x4, x4, x3
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adds x21, x4, x11
	adcs x22, x5, x10
	adcs x23, x6, x10
	adcs x24, x7, x10
	lsr x8, x24, #63
	and x24, x24, x2
	sub x3, x10, x8
	eor x21, x21, x4
	and x21, x21, x3
	eor x4, x4, x21
	eor x22, x22, x5
	and x22, x22, x3
	eor x5, x5, x22
	eor x23, x23, x6
	and x23, x23, x3
	eor x6, x6, x23
	eor x24, x24, x7
	and x24, x24, x3
	eor x7, x7, x24
	orr x8, x4, x5
	orr x8, x8, x6
	orr x8, x8, x7
	cbz x8, 27f
	movz w8, #0, lsl #0
	b 28f
27:
	movz x4, #41136, lsl #0
	movk x4, #18958, lsl #16
	movk x4, #6951, lsl #32
	movk x4, #50414, lsl #48
	movz x5, #58488, lsl #0
	movk x5, #44335, lsl #16
	movk x5, #6150, lsl #32
	movk x5, #12099, lsl #48
	movz x6, #55207, lsl #0
	movk x6, #15867, lsl #16
	movk x6, #153, lsl #32
	movk x6, #11085, lsl #48
	movz x7, #57099, lsl #0
	movk x7, #20417, lsl #16
	movk x7, #9344, lsl #32
	movk x7, #11139, lsl #48
	str x4, [x0, #640]
	str x5, [x0, #648]
	str x6, [x0, #656]
	str x7, [x0, #664]
	movz w10, #0, lsl #0
	ldr x12, [x0, #640]
	ldr x13, [x0, #648]
	ldr x14, [x0, #656]
	ldr x15, [x0, #664]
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
	str x4, [x0, #64]
	str x5, [x0, #72]
	str x6, [x0, #80]
	str x7, [x0, #88]
	movz w10, #0, lsl #0
	movz w11, #19, lsl #0
	movz x2, #65535, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #32767, lsl #48
	ldr x4, [x0, #64]
	ldr x5, [x0, #72]
	ldr x6, [x0, #80]
	ldr x7, [x0, #88]
	lsr x8, x7, #63
	and x7, x7, x2
	mul x3, x8, x11
	adds x4, x4, x3
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adds x21, x4, x11
	adcs x22, x5, x10
	adcs x23, x6, x10
	adcs x24, x7, x10
	lsr x8, x24, #63
	and x24, x24, x2
	sub x3, x10, x8
	eor x21, x21, x4
	and x21, x21, x3
	eor x4, x4, x21
	eor x22, x22, x5
	and x22, x22, x3
	eor x5, x5, x22
	eor x23, x23, x6
	and x23, x23, x3
	eor x6, x6, x23
	eor x24, x24, x7
	and x24, x24, x3
	eor x7, x7, x24
	orr x8, x4, x5
	orr x8, x8, x6
	orr x8, x8, x7
	cbz x8, 29f
	movz w10, #0, lsl #0
	movz w11, #19, lsl #0
	movz x2, #65535, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #32767, lsl #48
	ldr x4, [x0, #64]
	ldr x5, [x0, #72]
	ldr x6, [x0, #80]
	ldr x7, [x0, #88]
	lsr x8, x7, #63
	and x7, x7, x2
	mul x3, x8, x11
	adds x4, x4, x3
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adds x21, x4, x11
	adcs x22, x5, x10
	adcs x23, x6, x10
	adcs x24, x7, x10
	lsr x8, x24, #63
	and x24, x24, x2
	sub x3, x10, x8
	eor x21, x21, x4
	and x21, x21, x3
	eor x4, x4, x21
	eor x22, x22, x5
	and x22, x22, x3
	eor x5, x5, x22
	eor x23, x23, x6
	and x23, x23, x3
	eor x6, x6, x23
	eor x24, x24, x7
	and x24, x24, x3
	eor x7, x7, x24
	movz w9, #1, lsl #0
	and x8, x4, x9
	eor x8, x8, x1
	cbz x8, 211f
	movz x4, #0, lsl #48
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	str x4, [x0, #224]
	str x5, [x0, #232]
	str x6, [x0, #240]
	str x7, [x0, #248]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #224]
	ldr x9, [x0, #64]
	subs x4, x4, x9
	ldr x5, [x0, #232]
	ldr x9, [x0, #72]
	sbcs x5, x5, x9
	ldr x6, [x0, #240]
	ldr x9, [x0, #80]
	sbcs x6, x6, x9
	ldr x7, [x0, #248]
	ldr x9, [x0, #88]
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
	str x4, [x0, #64]
	str x5, [x0, #72]
	str x6, [x0, #80]
	str x7, [x0, #88]
211:
	movz x4, #1, lsl #0
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	str x4, [x0, #128]
	str x5, [x0, #136]
	str x6, [x0, #144]
	str x7, [x0, #152]
	movz w10, #0, lsl #0
	ldr x12, [x0, #96]
	ldr x13, [x0, #104]
	ldr x14, [x0, #112]
	ldr x15, [x0, #120]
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
	str x4, [x0, #160]
	str x5, [x0, #168]
	str x6, [x0, #176]
	str x7, [x0, #184]
	movz w8, #1, lsl #0
	b 210f
29:
	cbnz x1, 212f
	movz w10, #0, lsl #0
	movz w11, #19, lsl #0
	movz x2, #65535, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #32767, lsl #48
	ldr x4, [x0, #64]
	ldr x5, [x0, #72]
	ldr x6, [x0, #80]
	ldr x7, [x0, #88]
	lsr x8, x7, #63
	and x7, x7, x2
	mul x3, x8, x11
	adds x4, x4, x3
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adds x21, x4, x11
	adcs x22, x5, x10
	adcs x23, x6, x10
	adcs x24, x7, x10
	lsr x8, x24, #63
	and x24, x24, x2
	sub x3, x10, x8
	eor x21, x21, x4
	and x21, x21, x3
	eor x4, x4, x21
	eor x22, x22, x5
	and x22, x22, x3
	eor x5, x5, x22
	eor x23, x23, x6
	and x23, x23, x3
	eor x6, x6, x23
	eor x24, x24, x7
	and x24, x24, x3
	eor x7, x7, x24
	movz w9, #1, lsl #0
	and x8, x4, x9
	eor x8, x8, x1
	cbz x8, 214f
	movz x4, #0, lsl #48
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	str x4, [x0, #224]
	str x5, [x0, #232]
	str x6, [x0, #240]
	str x7, [x0, #248]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #224]
	ldr x9, [x0, #64]
	subs x4, x4, x9
	ldr x5, [x0, #232]
	ldr x9, [x0, #72]
	sbcs x5, x5, x9
	ldr x6, [x0, #240]
	ldr x9, [x0, #80]
	sbcs x6, x6, x9
	ldr x7, [x0, #248]
	ldr x9, [x0, #88]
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
	str x4, [x0, #64]
	str x5, [x0, #72]
	str x6, [x0, #80]
	str x7, [x0, #88]
214:
	movz x4, #1, lsl #0
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	str x4, [x0, #128]
	str x5, [x0, #136]
	str x6, [x0, #144]
	str x7, [x0, #152]
	movz w10, #0, lsl #0
	ldr x12, [x0, #96]
	ldr x13, [x0, #104]
	ldr x14, [x0, #112]
	ldr x15, [x0, #120]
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
	str x4, [x0, #160]
	str x5, [x0, #168]
	str x6, [x0, #176]
	str x7, [x0, #184]
	movz w8, #1, lsl #0
	b 213f
212:
	movz w8, #0, lsl #0
213:
210:
28:
	b 26f
25:
	movz w10, #0, lsl #0
	movz w11, #19, lsl #0
	movz x2, #65535, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #32767, lsl #48
	ldr x4, [x0, #64]
	ldr x5, [x0, #72]
	ldr x6, [x0, #80]
	ldr x7, [x0, #88]
	lsr x8, x7, #63
	and x7, x7, x2
	mul x3, x8, x11
	adds x4, x4, x3
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adds x21, x4, x11
	adcs x22, x5, x10
	adcs x23, x6, x10
	adcs x24, x7, x10
	lsr x8, x24, #63
	and x24, x24, x2
	sub x3, x10, x8
	eor x21, x21, x4
	and x21, x21, x3
	eor x4, x4, x21
	eor x22, x22, x5
	and x22, x22, x3
	eor x5, x5, x22
	eor x23, x23, x6
	and x23, x23, x3
	eor x6, x6, x23
	eor x24, x24, x7
	and x24, x24, x3
	eor x7, x7, x24
	orr x8, x4, x5
	orr x8, x8, x6
	orr x8, x8, x7
	cbz x8, 215f
	movz w10, #0, lsl #0
	movz w11, #19, lsl #0
	movz x2, #65535, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #32767, lsl #48
	ldr x4, [x0, #64]
	ldr x5, [x0, #72]
	ldr x6, [x0, #80]
	ldr x7, [x0, #88]
	lsr x8, x7, #63
	and x7, x7, x2
	mul x3, x8, x11
	adds x4, x4, x3
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adds x21, x4, x11
	adcs x22, x5, x10
	adcs x23, x6, x10
	adcs x24, x7, x10
	lsr x8, x24, #63
	and x24, x24, x2
	sub x3, x10, x8
	eor x21, x21, x4
	and x21, x21, x3
	eor x4, x4, x21
	eor x22, x22, x5
	and x22, x22, x3
	eor x5, x5, x22
	eor x23, x23, x6
	and x23, x23, x3
	eor x6, x6, x23
	eor x24, x24, x7
	and x24, x24, x3
	eor x7, x7, x24
	movz w9, #1, lsl #0
	and x8, x4, x9
	eor x8, x8, x1
	cbz x8, 217f
	movz x4, #0, lsl #48
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	str x4, [x0, #224]
	str x5, [x0, #232]
	str x6, [x0, #240]
	str x7, [x0, #248]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #224]
	ldr x9, [x0, #64]
	subs x4, x4, x9
	ldr x5, [x0, #232]
	ldr x9, [x0, #72]
	sbcs x5, x5, x9
	ldr x6, [x0, #240]
	ldr x9, [x0, #80]
	sbcs x6, x6, x9
	ldr x7, [x0, #248]
	ldr x9, [x0, #88]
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
	str x4, [x0, #64]
	str x5, [x0, #72]
	str x6, [x0, #80]
	str x7, [x0, #88]
217:
	movz x4, #1, lsl #0
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	str x4, [x0, #128]
	str x5, [x0, #136]
	str x6, [x0, #144]
	str x7, [x0, #152]
	movz w10, #0, lsl #0
	ldr x12, [x0, #96]
	ldr x13, [x0, #104]
	ldr x14, [x0, #112]
	ldr x15, [x0, #120]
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
	str x4, [x0, #160]
	str x5, [x0, #168]
	str x6, [x0, #176]
	str x7, [x0, #184]
	movz w8, #1, lsl #0
	b 216f
215:
	cbnz x1, 218f
	movz w10, #0, lsl #0
	movz w11, #19, lsl #0
	movz x2, #65535, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #32767, lsl #48
	ldr x4, [x0, #64]
	ldr x5, [x0, #72]
	ldr x6, [x0, #80]
	ldr x7, [x0, #88]
	lsr x8, x7, #63
	and x7, x7, x2
	mul x3, x8, x11
	adds x4, x4, x3
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adds x21, x4, x11
	adcs x22, x5, x10
	adcs x23, x6, x10
	adcs x24, x7, x10
	lsr x8, x24, #63
	and x24, x24, x2
	sub x3, x10, x8
	eor x21, x21, x4
	and x21, x21, x3
	eor x4, x4, x21
	eor x22, x22, x5
	and x22, x22, x3
	eor x5, x5, x22
	eor x23, x23, x6
	and x23, x23, x3
	eor x6, x6, x23
	eor x24, x24, x7
	and x24, x24, x3
	eor x7, x7, x24
	movz w9, #1, lsl #0
	and x8, x4, x9
	eor x8, x8, x1
	cbz x8, 220f
	movz x4, #0, lsl #48
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	str x4, [x0, #224]
	str x5, [x0, #232]
	str x6, [x0, #240]
	str x7, [x0, #248]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #224]
	ldr x9, [x0, #64]
	subs x4, x4, x9
	ldr x5, [x0, #232]
	ldr x9, [x0, #72]
	sbcs x5, x5, x9
	ldr x6, [x0, #240]
	ldr x9, [x0, #80]
	sbcs x6, x6, x9
	ldr x7, [x0, #248]
	ldr x9, [x0, #88]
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
	str x4, [x0, #64]
	str x5, [x0, #72]
	str x6, [x0, #80]
	str x7, [x0, #88]
220:
	movz x4, #1, lsl #0
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	str x4, [x0, #128]
	str x5, [x0, #136]
	str x6, [x0, #144]
	str x7, [x0, #152]
	movz w10, #0, lsl #0
	ldr x12, [x0, #96]
	ldr x13, [x0, #104]
	ldr x14, [x0, #112]
	ldr x15, [x0, #120]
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
	str x4, [x0, #160]
	str x5, [x0, #168]
	str x6, [x0, #176]
	str x7, [x0, #184]
	movz w8, #1, lsl #0
	b 219f
218:
	movz w8, #0, lsl #0
219:
216:
26:
24:
	cbnz x8, 221f
	movz w8, #0, lsl #0
	movz w19, #0, lsl #0
	b 222f
221:
	ldr x19, [x0, #7680]
	lsl x8, x19, #7
	add x8, x8, x0
	movz x3, #7424, lsl #0
	movk x3, #0, lsl #16
	movk x3, #0, lsl #32
	movk x3, #0, lsl #48
	add x8, x8, x3
	ldr x4, [x0, #64]
	ldr x5, [x0, #72]
	ldr x6, [x0, #80]
	ldr x7, [x0, #88]
	str x4, [x8, #0]
	str x5, [x8, #8]
	str x6, [x8, #16]
	str x7, [x8, #24]
	ldr x4, [x0, #96]
	ldr x5, [x0, #104]
	ldr x6, [x0, #112]
	ldr x7, [x0, #120]
	str x4, [x8, #32]
	str x5, [x8, #40]
	str x6, [x8, #48]
	str x7, [x8, #56]
	ldr x4, [x0, #128]
	ldr x5, [x0, #136]
	ldr x6, [x0, #144]
	ldr x7, [x0, #152]
	str x4, [x8, #64]
	str x5, [x8, #72]
	str x6, [x8, #80]
	str x7, [x8, #88]
	ldr x4, [x0, #160]
	ldr x5, [x0, #168]
	ldr x6, [x0, #176]
	ldr x7, [x0, #184]
	str x4, [x8, #96]
	str x5, [x8, #104]
	str x6, [x8, #112]
	str x7, [x8, #120]
	sub x9, x19, #1
	str x9, [x0, #7680]
	movz w8, #1, lsl #0
222:
	cbnz x19, 22b
	cbnz x8, 223f
	movz w8, #0, lsl #0
	b 224f
223:
	movz x4, #30883, lsl #0
	movk x4, #4953, lsl #16
	movk x4, #19914, lsl #32
	movk x4, #30187, lsl #48
	movz x5, #55467, lsl #0
	movk x5, #16705, lsl #16
	movk x5, #2637, lsl #32
	movk x5, #112, lsl #48
	movz x6, #59544, lsl #0
	movk x6, #30585, lsl #16
	movk x6, #16505, lsl #32
	movk x6, #36039, lsl #48
	movz x7, #65139, lsl #0
	movk x7, #11119, lsl #16
	movk x7, #27886, lsl #32
	movk x7, #20995, lsl #48
	str x4, [x0, #576]
	str x5, [x0, #584]
	str x6, [x0, #592]
	str x7, [x0, #600]
	movz w19, #0, lsl #0
	lsl x8, x19, #7
	add x8, x8, x0
	movz x3, #7424, lsl #0
	movk x3, #0, lsl #16
	movk x3, #0, lsl #32
	movk x3, #0, lsl #48
	add x8, x8, x3
	ldr x4, [x8, #0]
	ldr x5, [x8, #8]
	ldr x6, [x8, #16]
	ldr x7, [x8, #24]
	str x4, [x0, #64]
	str x5, [x0, #72]
	str x6, [x0, #80]
	str x7, [x0, #88]
	ldr x4, [x8, #32]
	ldr x5, [x8, #40]
	ldr x6, [x8, #48]
	ldr x7, [x8, #56]
	str x4, [x0, #96]
	str x5, [x0, #104]
	str x6, [x0, #112]
	str x7, [x0, #120]
	ldr x4, [x8, #64]
	ldr x5, [x8, #72]
	ldr x6, [x8, #80]
	ldr x7, [x8, #88]
	str x4, [x0, #128]
	str x5, [x0, #136]
	str x6, [x0, #144]
	str x7, [x0, #152]
	ldr x4, [x8, #96]
	ldr x5, [x8, #104]
	ldr x6, [x8, #112]
	ldr x7, [x8, #120]
	str x4, [x0, #160]
	str x5, [x0, #168]
	str x6, [x0, #176]
	str x7, [x0, #184]
	movz w19, #0, lsl #0
	ldr x4, [x0, #64]
	ldr x5, [x0, #72]
	ldr x6, [x0, #80]
	ldr x7, [x0, #88]
	str x4, [x0, #608]
	str x5, [x0, #616]
	str x6, [x0, #624]
	str x7, [x0, #632]
	ldr x4, [x0, #96]
	ldr x5, [x0, #104]
	ldr x6, [x0, #112]
	ldr x7, [x0, #120]
	str x4, [x0, #640]
	str x5, [x0, #648]
	str x6, [x0, #656]
	str x7, [x0, #664]
	ldr x4, [x0, #128]
	ldr x5, [x0, #136]
	ldr x6, [x0, #144]
	ldr x7, [x0, #152]
	str x4, [x0, #672]
	str x5, [x0, #680]
	str x6, [x0, #688]
	str x7, [x0, #696]
	ldr x4, [x0, #160]
	ldr x5, [x0, #168]
	ldr x6, [x0, #176]
	ldr x7, [x0, #184]
	str x4, [x0, #704]
	str x5, [x0, #712]
	str x6, [x0, #720]
	str x7, [x0, #728]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #640]
	ldr x9, [x0, #608]
	subs x4, x4, x9
	ldr x5, [x0, #648]
	ldr x9, [x0, #616]
	sbcs x5, x5, x9
	ldr x6, [x0, #656]
	ldr x9, [x0, #624]
	sbcs x6, x6, x9
	ldr x7, [x0, #664]
	ldr x9, [x0, #632]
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
	str x4, [x0, #64]
	str x5, [x0, #72]
	str x6, [x0, #80]
	str x7, [x0, #88]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #640]
	ldr x9, [x0, #608]
	adds x4, x4, x9
	ldr x5, [x0, #648]
	ldr x9, [x0, #616]
	adcs x5, x5, x9
	ldr x6, [x0, #656]
	ldr x9, [x0, #624]
	adcs x6, x6, x9
	ldr x7, [x0, #664]
	ldr x9, [x0, #632]
	adcs x7, x7, x9
	csel x8, x11, x10, hs
	adds x4, x4, x8
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	csel x8, x11, x10, hs
	add x4, x4, x8
	str x4, [x0, #96]
	str x5, [x0, #104]
	str x6, [x0, #112]
	str x7, [x0, #120]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #704]
	ldr x9, [x0, #704]
	adds x4, x4, x9
	ldr x5, [x0, #712]
	ldr x9, [x0, #712]
	adcs x5, x5, x9
	ldr x6, [x0, #720]
	ldr x9, [x0, #720]
	adcs x6, x6, x9
	ldr x7, [x0, #728]
	ldr x9, [x0, #728]
	adcs x7, x7, x9
	csel x8, x11, x10, hs
	adds x4, x4, x8
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	csel x8, x11, x10, hs
	add x4, x4, x8
	str x4, [x0, #128]
	str x5, [x0, #136]
	str x6, [x0, #144]
	str x7, [x0, #152]
	movz w10, #0, lsl #0
	ldr x12, [x0, #576]
	ldr x13, [x0, #584]
	ldr x14, [x0, #592]
	ldr x15, [x0, #600]
	ldr x3, [x0, #128]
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
	ldr x3, [x0, #136]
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
	ldr x3, [x0, #144]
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
	ldr x3, [x0, #152]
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
	str x4, [x0, #128]
	str x5, [x0, #136]
	str x6, [x0, #144]
	str x7, [x0, #152]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #672]
	ldr x9, [x0, #672]
	adds x4, x4, x9
	ldr x5, [x0, #680]
	ldr x9, [x0, #680]
	adcs x5, x5, x9
	ldr x6, [x0, #688]
	ldr x9, [x0, #688]
	adcs x6, x6, x9
	ldr x7, [x0, #696]
	ldr x9, [x0, #696]
	adcs x7, x7, x9
	csel x8, x11, x10, hs
	adds x4, x4, x8
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	csel x8, x11, x10, hs
	add x4, x4, x8
	str x4, [x0, #160]
	str x5, [x0, #168]
	str x6, [x0, #176]
	str x7, [x0, #184]
	lsl x8, x19, #7
	add x8, x8, x0
	movz x3, #5376, lsl #0
	movk x3, #0, lsl #16
	movk x3, #0, lsl #32
	movk x3, #0, lsl #48
	add x8, x8, x3
	ldr x4, [x0, #64]
	ldr x5, [x0, #72]
	ldr x6, [x0, #80]
	ldr x7, [x0, #88]
	str x4, [x8, #0]
	str x5, [x8, #8]
	str x6, [x8, #16]
	str x7, [x8, #24]
	ldr x4, [x0, #96]
	ldr x5, [x0, #104]
	ldr x6, [x0, #112]
	ldr x7, [x0, #120]
	str x4, [x8, #32]
	str x5, [x8, #40]
	str x6, [x8, #48]
	str x7, [x8, #56]
	ldr x4, [x0, #128]
	ldr x5, [x0, #136]
	ldr x6, [x0, #144]
	ldr x7, [x0, #152]
	str x4, [x8, #64]
	str x5, [x8, #72]
	str x6, [x8, #80]
	str x7, [x8, #88]
	ldr x4, [x0, #160]
	ldr x5, [x0, #168]
	ldr x6, [x0, #176]
	ldr x7, [x0, #184]
	str x4, [x8, #96]
	str x5, [x8, #104]
	str x6, [x8, #112]
	str x7, [x8, #120]
	ldr x4, [x0, #608]
	ldr x5, [x0, #616]
	ldr x6, [x0, #624]
	ldr x7, [x0, #632]
	str x4, [x0, #64]
	str x5, [x0, #72]
	str x6, [x0, #80]
	str x7, [x0, #88]
	ldr x4, [x0, #640]
	ldr x5, [x0, #648]
	ldr x6, [x0, #656]
	ldr x7, [x0, #664]
	str x4, [x0, #96]
	str x5, [x0, #104]
	str x6, [x0, #112]
	str x7, [x0, #120]
	ldr x4, [x0, #672]
	ldr x5, [x0, #680]
	ldr x6, [x0, #688]
	ldr x7, [x0, #696]
	str x4, [x0, #128]
	str x5, [x0, #136]
	str x6, [x0, #144]
	str x7, [x0, #152]
	ldr x4, [x0, #704]
	ldr x5, [x0, #712]
	ldr x6, [x0, #720]
	ldr x7, [x0, #728]
	str x4, [x0, #160]
	str x5, [x0, #168]
	str x6, [x0, #176]
	str x7, [x0, #184]
	lsl x8, x19, #7
	add x8, x8, x0
	movz x3, #5376, lsl #0
	movk x3, #0, lsl #16
	movk x3, #0, lsl #32
	movk x3, #0, lsl #48
	add x8, x8, x3
	ldr x4, [x8, #0]
	ldr x5, [x8, #8]
	ldr x6, [x8, #16]
	ldr x7, [x8, #24]
	str x4, [x0, #192]
	str x5, [x0, #200]
	str x6, [x0, #208]
	str x7, [x0, #216]
	ldr x4, [x8, #32]
	ldr x5, [x8, #40]
	ldr x6, [x8, #48]
	ldr x7, [x8, #56]
	str x4, [x0, #224]
	str x5, [x0, #232]
	str x6, [x0, #240]
	str x7, [x0, #248]
	ldr x4, [x8, #64]
	ldr x5, [x8, #72]
	ldr x6, [x8, #80]
	ldr x7, [x8, #88]
	str x4, [x0, #256]
	str x5, [x0, #264]
	str x6, [x0, #272]
	str x7, [x0, #280]
	ldr x4, [x8, #96]
	ldr x5, [x8, #104]
	ldr x6, [x8, #112]
	ldr x7, [x8, #120]
	str x4, [x0, #288]
	str x5, [x0, #296]
	str x6, [x0, #304]
	str x7, [x0, #312]
	movz w19, #1, lsl #0
225:
	mov v31.d[0], x30
	bl {vg_ed25519_add_cached}
	ldr x12, [x0, #544]
	ldr x13, [x0, #552]
	ldr x14, [x0, #560]
	ldr x15, [x0, #568]
	ldr x3, [x0, #448]
	ldr x11, [x0, #456]
	ldr x20, [x0, #464]
	ldr x24, [x0, #472]
	bl {vg_gf25519_r64_mul}
	str x4, [x0, #160]
	str x5, [x0, #168]
	str x6, [x0, #176]
	str x7, [x0, #184]
	umov x30, v31.d[0]
	ldr x4, [x0, #64]
	ldr x5, [x0, #72]
	ldr x6, [x0, #80]
	ldr x7, [x0, #88]
	str x4, [x0, #608]
	str x5, [x0, #616]
	str x6, [x0, #624]
	str x7, [x0, #632]
	ldr x4, [x0, #96]
	ldr x5, [x0, #104]
	ldr x6, [x0, #112]
	ldr x7, [x0, #120]
	str x4, [x0, #640]
	str x5, [x0, #648]
	str x6, [x0, #656]
	str x7, [x0, #664]
	ldr x4, [x0, #128]
	ldr x5, [x0, #136]
	ldr x6, [x0, #144]
	ldr x7, [x0, #152]
	str x4, [x0, #672]
	str x5, [x0, #680]
	str x6, [x0, #688]
	str x7, [x0, #696]
	ldr x4, [x0, #160]
	ldr x5, [x0, #168]
	ldr x6, [x0, #176]
	ldr x7, [x0, #184]
	str x4, [x0, #704]
	str x5, [x0, #712]
	str x6, [x0, #720]
	str x7, [x0, #728]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #640]
	ldr x9, [x0, #608]
	subs x4, x4, x9
	ldr x5, [x0, #648]
	ldr x9, [x0, #616]
	sbcs x5, x5, x9
	ldr x6, [x0, #656]
	ldr x9, [x0, #624]
	sbcs x6, x6, x9
	ldr x7, [x0, #664]
	ldr x9, [x0, #632]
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
	str x4, [x0, #64]
	str x5, [x0, #72]
	str x6, [x0, #80]
	str x7, [x0, #88]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #640]
	ldr x9, [x0, #608]
	adds x4, x4, x9
	ldr x5, [x0, #648]
	ldr x9, [x0, #616]
	adcs x5, x5, x9
	ldr x6, [x0, #656]
	ldr x9, [x0, #624]
	adcs x6, x6, x9
	ldr x7, [x0, #664]
	ldr x9, [x0, #632]
	adcs x7, x7, x9
	csel x8, x11, x10, hs
	adds x4, x4, x8
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	csel x8, x11, x10, hs
	add x4, x4, x8
	str x4, [x0, #96]
	str x5, [x0, #104]
	str x6, [x0, #112]
	str x7, [x0, #120]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #704]
	ldr x9, [x0, #704]
	adds x4, x4, x9
	ldr x5, [x0, #712]
	ldr x9, [x0, #712]
	adcs x5, x5, x9
	ldr x6, [x0, #720]
	ldr x9, [x0, #720]
	adcs x6, x6, x9
	ldr x7, [x0, #728]
	ldr x9, [x0, #728]
	adcs x7, x7, x9
	csel x8, x11, x10, hs
	adds x4, x4, x8
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	csel x8, x11, x10, hs
	add x4, x4, x8
	str x4, [x0, #128]
	str x5, [x0, #136]
	str x6, [x0, #144]
	str x7, [x0, #152]
	movz w10, #0, lsl #0
	ldr x12, [x0, #576]
	ldr x13, [x0, #584]
	ldr x14, [x0, #592]
	ldr x15, [x0, #600]
	ldr x3, [x0, #128]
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
	ldr x3, [x0, #136]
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
	ldr x3, [x0, #144]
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
	ldr x3, [x0, #152]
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
	str x4, [x0, #128]
	str x5, [x0, #136]
	str x6, [x0, #144]
	str x7, [x0, #152]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #672]
	ldr x9, [x0, #672]
	adds x4, x4, x9
	ldr x5, [x0, #680]
	ldr x9, [x0, #680]
	adcs x5, x5, x9
	ldr x6, [x0, #688]
	ldr x9, [x0, #688]
	adcs x6, x6, x9
	ldr x7, [x0, #696]
	ldr x9, [x0, #696]
	adcs x7, x7, x9
	csel x8, x11, x10, hs
	adds x4, x4, x8
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	csel x8, x11, x10, hs
	add x4, x4, x8
	str x4, [x0, #160]
	str x5, [x0, #168]
	str x6, [x0, #176]
	str x7, [x0, #184]
	lsl x8, x19, #7
	add x8, x8, x0
	movz x3, #5376, lsl #0
	movk x3, #0, lsl #16
	movk x3, #0, lsl #32
	movk x3, #0, lsl #48
	add x8, x8, x3
	ldr x4, [x0, #64]
	ldr x5, [x0, #72]
	ldr x6, [x0, #80]
	ldr x7, [x0, #88]
	str x4, [x8, #0]
	str x5, [x8, #8]
	str x6, [x8, #16]
	str x7, [x8, #24]
	ldr x4, [x0, #96]
	ldr x5, [x0, #104]
	ldr x6, [x0, #112]
	ldr x7, [x0, #120]
	str x4, [x8, #32]
	str x5, [x8, #40]
	str x6, [x8, #48]
	str x7, [x8, #56]
	ldr x4, [x0, #128]
	ldr x5, [x0, #136]
	ldr x6, [x0, #144]
	ldr x7, [x0, #152]
	str x4, [x8, #64]
	str x5, [x8, #72]
	str x6, [x8, #80]
	str x7, [x8, #88]
	ldr x4, [x0, #160]
	ldr x5, [x0, #168]
	ldr x6, [x0, #176]
	ldr x7, [x0, #184]
	str x4, [x8, #96]
	str x5, [x8, #104]
	str x6, [x8, #112]
	str x7, [x8, #120]
	ldr x4, [x0, #608]
	ldr x5, [x0, #616]
	ldr x6, [x0, #624]
	ldr x7, [x0, #632]
	str x4, [x0, #64]
	str x5, [x0, #72]
	str x6, [x0, #80]
	str x7, [x0, #88]
	ldr x4, [x0, #640]
	ldr x5, [x0, #648]
	ldr x6, [x0, #656]
	ldr x7, [x0, #664]
	str x4, [x0, #96]
	str x5, [x0, #104]
	str x6, [x0, #112]
	str x7, [x0, #120]
	ldr x4, [x0, #672]
	ldr x5, [x0, #680]
	ldr x6, [x0, #688]
	ldr x7, [x0, #696]
	str x4, [x0, #128]
	str x5, [x0, #136]
	str x6, [x0, #144]
	str x7, [x0, #152]
	ldr x4, [x0, #704]
	ldr x5, [x0, #712]
	ldr x6, [x0, #720]
	ldr x7, [x0, #728]
	str x4, [x0, #160]
	str x5, [x0, #168]
	str x6, [x0, #176]
	str x7, [x0, #184]
	add x19, x19, #1
	sub x8, x19, #15
	cbnz x8, 225b
	adrp x9, {VG_ED25519_VERIFY_NEG_BASE}
	add x9, x9, {VG_ED25519_VERIFY_NEG_BASE}
	movz w19, #0, lsl #0
226:
	lsl x8, x19, #7
	add x8, x8, x0
	movz x3, #2048, lsl #0
	movk x3, #0, lsl #16
	movk x3, #0, lsl #32
	movk x3, #0, lsl #48
	add x8, x8, x3
	ldr x4, [x9, #0]
	ldr x5, [x9, #8]
	ldr x6, [x9, #16]
	ldr x7, [x9, #24]
	str x4, [x8, #0]
	str x5, [x8, #8]
	str x6, [x8, #16]
	str x7, [x8, #24]
	ldr x4, [x9, #32]
	ldr x5, [x9, #40]
	ldr x6, [x9, #48]
	ldr x7, [x9, #56]
	str x4, [x8, #32]
	str x5, [x8, #40]
	str x6, [x8, #48]
	str x7, [x8, #56]
	ldr x4, [x9, #64]
	ldr x5, [x9, #72]
	ldr x6, [x9, #80]
	ldr x7, [x9, #88]
	str x4, [x8, #64]
	str x5, [x8, #72]
	str x6, [x8, #80]
	str x7, [x8, #88]
	ldr x4, [x9, #96]
	ldr x5, [x9, #104]
	ldr x6, [x9, #112]
	ldr x7, [x9, #120]
	str x4, [x8, #96]
	str x5, [x8, #104]
	str x6, [x8, #112]
	str x7, [x8, #120]
	add x9, x9, #128
	add x19, x19, #1
	sub x8, x19, #15
	cbnz x8, 226b
	movz x4, #0, lsl #48
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	str x4, [x0, #64]
	str x5, [x0, #72]
	str x6, [x0, #80]
	str x7, [x0, #88]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	str x4, [x0, #96]
	str x5, [x0, #104]
	str x6, [x0, #112]
	str x7, [x0, #120]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	str x4, [x0, #128]
	str x5, [x0, #136]
	str x6, [x0, #144]
	str x7, [x0, #152]
	movz x4, #0, lsl #48
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	str x4, [x0, #160]
	str x5, [x0, #168]
	str x6, [x0, #176]
	str x7, [x0, #184]
	movz x8, #128, lsl #0
	movk x8, #0, lsl #16
	movk x8, #0, lsl #32
	movk x8, #0, lsl #48
	str x8, [x0, #56]
	ldr x2, [x0, #7952]
	movz w8, #15, lsl #0
	dup v7.16b, w8
	ldr q0, [x2, #0]
	ushr v1.16b, v0.16b, #4
	and v0.16b, v0.16b, v7.16b
	zip1 v2.16b, v0.16b, v1.16b
	zip2 v3.16b, v0.16b, v1.16b
	str q2, [x0, #768]
	str q3, [x0, #784]
	ldr q0, [x2, #16]
	ushr v1.16b, v0.16b, #4
	and v0.16b, v0.16b, v7.16b
	zip1 v2.16b, v0.16b, v1.16b
	zip2 v3.16b, v0.16b, v1.16b
	str q2, [x0, #800]
	str q3, [x0, #816]
	ldr q0, [x2, #32]
	ushr v1.16b, v0.16b, #4
	and v0.16b, v0.16b, v7.16b
	zip1 v2.16b, v0.16b, v1.16b
	zip2 v3.16b, v0.16b, v1.16b
	str q2, [x0, #832]
	str q3, [x0, #848]
	ldr q0, [x2, #48]
	ushr v1.16b, v0.16b, #4
	and v0.16b, v0.16b, v7.16b
	zip1 v2.16b, v0.16b, v1.16b
	zip2 v3.16b, v0.16b, v1.16b
	str q2, [x0, #864]
	str q3, [x0, #880]
	ldr x2, [x0, #7944]
	ldr q0, [x2, #32]
	ushr v1.16b, v0.16b, #4
	and v0.16b, v0.16b, v7.16b
	zip1 v2.16b, v0.16b, v1.16b
	zip2 v3.16b, v0.16b, v1.16b
	str q2, [x0, #896]
	str q3, [x0, #912]
	ldr q0, [x2, #48]
	ushr v1.16b, v0.16b, #4
	and v0.16b, v0.16b, v7.16b
	zip1 v2.16b, v0.16b, v1.16b
	zip2 v3.16b, v0.16b, v1.16b
	str q2, [x0, #928]
	str q3, [x0, #944]
	movi v0.2d, #0
	str q0, [x0, #960]
	str q0, [x0, #976]
	str q0, [x0, #992]
	str q0, [x0, #1008]
227:
	ldr x8, [x0, #56]
	sub x8, x8, #1
	add x2, x0, x8
	ldrb w19, [x2, #768]
	cbnz x19, 228f
	str x8, [x0, #56]
	sub x19, x8, #64
	b 229f
228:
	movz w19, #0, lsl #0
229:
	cbnz x19, 227b
230:
	ldr x19, [x0, #56]
	sub x19, x19, #1
	str x19, [x0, #56]
	movz w1, #4, lsl #0
231:
	movz w10, #0, lsl #0
	ldr x12, [x0, #64]
	ldr x13, [x0, #72]
	ldr x14, [x0, #80]
	ldr x15, [x0, #88]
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
	str x4, [x0, #320]
	str x5, [x0, #328]
	str x6, [x0, #336]
	str x7, [x0, #344]
	movz w10, #0, lsl #0
	ldr x12, [x0, #96]
	ldr x13, [x0, #104]
	ldr x14, [x0, #112]
	ldr x15, [x0, #120]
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
	str x4, [x0, #352]
	str x5, [x0, #360]
	str x6, [x0, #368]
	str x7, [x0, #376]
	movz w10, #0, lsl #0
	ldr x12, [x0, #128]
	ldr x13, [x0, #136]
	ldr x14, [x0, #144]
	ldr x15, [x0, #152]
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
	str x4, [x0, #384]
	str x5, [x0, #392]
	str x6, [x0, #400]
	str x7, [x0, #408]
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
	str x4, [x0, #384]
	str x5, [x0, #392]
	str x6, [x0, #400]
	str x7, [x0, #408]
	movz w10, #0, lsl #0
	ldr x12, [x0, #96]
	ldr x13, [x0, #104]
	ldr x14, [x0, #112]
	ldr x15, [x0, #120]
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
	str x4, [x0, #416]
	str x5, [x0, #424]
	str x6, [x0, #432]
	str x7, [x0, #440]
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
	str x4, [x0, #416]
	str x5, [x0, #424]
	str x6, [x0, #432]
	str x7, [x0, #440]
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
	str x4, [x0, #448]
	str x5, [x0, #456]
	str x6, [x0, #464]
	str x7, [x0, #472]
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
	str x4, [x0, #480]
	str x5, [x0, #488]
	str x6, [x0, #496]
	str x7, [x0, #504]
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
	ldr x12, [x0, #480]
	ldr x13, [x0, #488]
	ldr x14, [x0, #496]
	ldr x15, [x0, #504]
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
	str x4, [x0, #64]
	str x5, [x0, #72]
	str x6, [x0, #80]
	str x7, [x0, #88]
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
	str x4, [x0, #96]
	str x5, [x0, #104]
	str x6, [x0, #112]
	str x7, [x0, #120]
	movz w10, #0, lsl #0
	ldr x12, [x0, #448]
	ldr x13, [x0, #456]
	ldr x14, [x0, #464]
	ldr x15, [x0, #472]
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
	str x4, [x0, #128]
	str x5, [x0, #136]
	str x6, [x0, #144]
	str x7, [x0, #152]
	sub x1, x1, #1
	cbnz x1, 231b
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
	str x4, [x0, #160]
	str x5, [x0, #168]
	str x6, [x0, #176]
	str x7, [x0, #184]
	ldr x8, [x0, #56]
	add x8, x0, x8
	ldrb w19, [x8, #768]
	cbnz x19, 232f
	b 233f
232:
	sub x19, x19, #1
	lsl x8, x19, #7
	add x8, x8, x0
	movz x3, #5376, lsl #0
	movk x3, #0, lsl #16
	movk x3, #0, lsl #32
	movk x3, #0, lsl #48
	add x8, x8, x3
	ldr x4, [x8, #0]
	ldr x5, [x8, #8]
	ldr x6, [x8, #16]
	ldr x7, [x8, #24]
	str x4, [x0, #192]
	str x5, [x0, #200]
	str x6, [x0, #208]
	str x7, [x0, #216]
	ldr x4, [x8, #32]
	ldr x5, [x8, #40]
	ldr x6, [x8, #48]
	ldr x7, [x8, #56]
	str x4, [x0, #224]
	str x5, [x0, #232]
	str x6, [x0, #240]
	str x7, [x0, #248]
	ldr x4, [x8, #64]
	ldr x5, [x8, #72]
	ldr x6, [x8, #80]
	ldr x7, [x8, #88]
	str x4, [x0, #256]
	str x5, [x0, #264]
	str x6, [x0, #272]
	str x7, [x0, #280]
	ldr x4, [x8, #96]
	ldr x5, [x8, #104]
	ldr x6, [x8, #112]
	ldr x7, [x8, #120]
	str x4, [x0, #288]
	str x5, [x0, #296]
	str x6, [x0, #304]
	str x7, [x0, #312]
	mov v31.d[0], x30
	bl {vg_ed25519_add_cached}
	ldr x12, [x0, #544]
	ldr x13, [x0, #552]
	ldr x14, [x0, #560]
	ldr x15, [x0, #568]
	ldr x3, [x0, #448]
	ldr x11, [x0, #456]
	ldr x20, [x0, #464]
	ldr x24, [x0, #472]
	bl {vg_gf25519_r64_mul}
	str x4, [x0, #160]
	str x5, [x0, #168]
	str x6, [x0, #176]
	str x7, [x0, #184]
	umov x30, v31.d[0]
233:
	ldr x8, [x0, #56]
	add x8, x0, x8
	ldrb w19, [x8, #896]
	cbnz x19, 234f
	b 235f
234:
	sub x19, x19, #1
	lsl x8, x19, #7
	add x8, x8, x0
	movz x3, #2048, lsl #0
	movk x3, #0, lsl #16
	movk x3, #0, lsl #32
	movk x3, #0, lsl #48
	add x8, x8, x3
	ldr x4, [x8, #0]
	ldr x5, [x8, #8]
	ldr x6, [x8, #16]
	ldr x7, [x8, #24]
	str x4, [x0, #192]
	str x5, [x0, #200]
	str x6, [x0, #208]
	str x7, [x0, #216]
	ldr x4, [x8, #32]
	ldr x5, [x8, #40]
	ldr x6, [x8, #48]
	ldr x7, [x8, #56]
	str x4, [x0, #224]
	str x5, [x0, #232]
	str x6, [x0, #240]
	str x7, [x0, #248]
	ldr x4, [x8, #64]
	ldr x5, [x8, #72]
	ldr x6, [x8, #80]
	ldr x7, [x8, #88]
	str x4, [x0, #256]
	str x5, [x0, #264]
	str x6, [x0, #272]
	str x7, [x0, #280]
	ldr x4, [x8, #96]
	ldr x5, [x8, #104]
	ldr x6, [x8, #112]
	ldr x7, [x8, #120]
	str x4, [x0, #288]
	str x5, [x0, #296]
	str x6, [x0, #304]
	str x7, [x0, #312]
	mov v31.d[0], x30
	bl {vg_ed25519_add_cached}
	umov x30, v31.d[0]
235:
	ldr x19, [x0, #56]
	cbnz x19, 230b
	movz w19, #0, lsl #0
	lsl x8, x19, #7
	add x8, x8, x0
	movz x3, #7552, lsl #0
	movk x3, #0, lsl #16
	movk x3, #0, lsl #32
	movk x3, #0, lsl #48
	add x8, x8, x3
	ldr x4, [x8, #0]
	ldr x5, [x8, #8]
	ldr x6, [x8, #16]
	ldr x7, [x8, #24]
	str x4, [x0, #192]
	str x5, [x0, #200]
	str x6, [x0, #208]
	str x7, [x0, #216]
	ldr x4, [x8, #32]
	ldr x5, [x8, #40]
	ldr x6, [x8, #48]
	ldr x7, [x8, #56]
	str x4, [x0, #224]
	str x5, [x0, #232]
	str x6, [x0, #240]
	str x7, [x0, #248]
	ldr x4, [x8, #64]
	ldr x5, [x8, #72]
	ldr x6, [x8, #80]
	ldr x7, [x8, #88]
	str x4, [x0, #256]
	str x5, [x0, #264]
	str x6, [x0, #272]
	str x7, [x0, #280]
	ldr x4, [x8, #96]
	ldr x5, [x8, #104]
	ldr x6, [x8, #112]
	ldr x7, [x8, #120]
	str x4, [x0, #288]
	str x5, [x0, #296]
	str x6, [x0, #304]
	str x7, [x0, #312]
	movz x4, #0, lsl #48
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	str x4, [x0, #320]
	str x5, [x0, #328]
	str x6, [x0, #336]
	str x7, [x0, #344]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #320]
	ldr x9, [x0, #192]
	subs x4, x4, x9
	ldr x5, [x0, #328]
	ldr x9, [x0, #200]
	sbcs x5, x5, x9
	ldr x6, [x0, #336]
	ldr x9, [x0, #208]
	sbcs x6, x6, x9
	ldr x7, [x0, #344]
	ldr x9, [x0, #216]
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
	str x4, [x0, #192]
	str x5, [x0, #200]
	str x6, [x0, #208]
	str x7, [x0, #216]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #320]
	ldr x9, [x0, #288]
	subs x4, x4, x9
	ldr x5, [x0, #328]
	ldr x9, [x0, #296]
	sbcs x5, x5, x9
	ldr x6, [x0, #336]
	ldr x9, [x0, #304]
	sbcs x6, x6, x9
	ldr x7, [x0, #344]
	ldr x9, [x0, #312]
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
	str x4, [x0, #288]
	str x5, [x0, #296]
	str x6, [x0, #304]
	str x7, [x0, #312]
	movz w10, #0, lsl #0
	ldr x12, [x0, #256]
	ldr x13, [x0, #264]
	ldr x14, [x0, #272]
	ldr x15, [x0, #280]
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
	str x4, [x0, #320]
	str x5, [x0, #328]
	str x6, [x0, #336]
	str x7, [x0, #344]
	movz w10, #0, lsl #0
	ldr x12, [x0, #128]
	ldr x13, [x0, #136]
	ldr x14, [x0, #144]
	ldr x15, [x0, #152]
	ldr x3, [x0, #192]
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
	ldr x3, [x0, #200]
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
	ldr x3, [x0, #208]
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
	ldr x3, [x0, #216]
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
	str x4, [x0, #352]
	str x5, [x0, #360]
	str x6, [x0, #368]
	str x7, [x0, #376]
	movz w10, #0, lsl #0
	ldr x12, [x0, #256]
	ldr x13, [x0, #264]
	ldr x14, [x0, #272]
	ldr x15, [x0, #280]
	ldr x3, [x0, #96]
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
	ldr x3, [x0, #104]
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
	ldr x3, [x0, #112]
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
	ldr x3, [x0, #120]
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
	str x4, [x0, #384]
	str x5, [x0, #392]
	str x6, [x0, #400]
	str x7, [x0, #408]
	movz w10, #0, lsl #0
	ldr x12, [x0, #128]
	ldr x13, [x0, #136]
	ldr x14, [x0, #144]
	ldr x15, [x0, #152]
	ldr x3, [x0, #224]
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
	ldr x3, [x0, #232]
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
	ldr x3, [x0, #240]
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
	ldr x3, [x0, #248]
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
	str x4, [x0, #416]
	str x5, [x0, #424]
	str x6, [x0, #432]
	str x7, [x0, #440]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #320]
	ldr x9, [x0, #352]
	subs x4, x4, x9
	ldr x5, [x0, #328]
	ldr x9, [x0, #360]
	sbcs x5, x5, x9
	ldr x6, [x0, #336]
	ldr x9, [x0, #368]
	sbcs x6, x6, x9
	ldr x7, [x0, #344]
	ldr x9, [x0, #376]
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
	str x4, [x0, #736]
	str x5, [x0, #744]
	str x6, [x0, #752]
	str x7, [x0, #760]
	movz w10, #0, lsl #0
	movz w11, #19, lsl #0
	movz x2, #65535, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #32767, lsl #48
	ldr x4, [x0, #736]
	ldr x5, [x0, #744]
	ldr x6, [x0, #752]
	ldr x7, [x0, #760]
	lsr x8, x7, #63
	and x7, x7, x2
	mul x3, x8, x11
	adds x4, x4, x3
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adds x21, x4, x11
	adcs x22, x5, x10
	adcs x23, x6, x10
	adcs x24, x7, x10
	lsr x8, x24, #63
	and x24, x24, x2
	sub x3, x10, x8
	eor x21, x21, x4
	and x21, x21, x3
	eor x4, x4, x21
	eor x22, x22, x5
	and x22, x22, x3
	eor x5, x5, x22
	eor x23, x23, x6
	and x23, x23, x3
	eor x6, x6, x23
	eor x24, x24, x7
	and x24, x24, x3
	eor x7, x7, x24
	orr x8, x4, x5
	orr x8, x8, x6
	orr x8, x8, x7
	cbz x8, 236f
	movz w8, #0, lsl #0
	b 237f
236:
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #384]
	ldr x9, [x0, #416]
	subs x4, x4, x9
	ldr x5, [x0, #392]
	ldr x9, [x0, #424]
	sbcs x5, x5, x9
	ldr x6, [x0, #400]
	ldr x9, [x0, #432]
	sbcs x6, x6, x9
	ldr x7, [x0, #408]
	ldr x9, [x0, #440]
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
	str x4, [x0, #736]
	str x5, [x0, #744]
	str x6, [x0, #752]
	str x7, [x0, #760]
	movz w10, #0, lsl #0
	movz w11, #19, lsl #0
	movz x2, #65535, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #32767, lsl #48
	ldr x4, [x0, #736]
	ldr x5, [x0, #744]
	ldr x6, [x0, #752]
	ldr x7, [x0, #760]
	lsr x8, x7, #63
	and x7, x7, x2
	mul x3, x8, x11
	adds x4, x4, x3
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adds x21, x4, x11
	adcs x22, x5, x10
	adcs x23, x6, x10
	adcs x24, x7, x10
	lsr x8, x24, #63
	and x24, x24, x2
	sub x3, x10, x8
	eor x21, x21, x4
	and x21, x21, x3
	eor x4, x4, x21
	eor x22, x22, x5
	and x22, x22, x3
	eor x5, x5, x22
	eor x23, x23, x6
	and x23, x23, x3
	eor x6, x6, x23
	eor x24, x24, x7
	and x24, x24, x3
	eor x7, x7, x24
	orr x8, x4, x5
	orr x8, x8, x6
	orr x8, x8, x7
	cbz x8, 238f
	movz w8, #0, lsl #0
	b 239f
238:
	movz w8, #1, lsl #0
239:
237:
224:
21:
	add x2, x0, #0
	add x0, x8, #0
	ldr x19, [x2, #0]
	ldr x20, [x2, #8]
	ldr x21, [x2, #16]
	ldr x22, [x2, #24]
	ldr x23, [x2, #32]
	ldr x24, [x2, #40]
	ret
	.p2align 6
