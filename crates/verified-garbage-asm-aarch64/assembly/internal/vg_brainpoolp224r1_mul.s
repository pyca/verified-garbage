// The functions of `src/internal/vg_brainpoolp224r1_mul.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_mul:
	str x30, [x0, #1760]
	str x19, [x0, #1768]
	movz x19, #32, lsl #0
	movz x5, #1, lsl #0
20:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #1056]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #1504]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #1505]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #1506]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #1507]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #1508]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #1509]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #1510]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #1511]
	cbnz x19, 20b
	ldr x1, [x0, #512]
	str x1, [x0, #992]
	ldr x1, [x0, #520]
	str x1, [x0, #1000]
	ldr x1, [x0, #528]
	str x1, [x0, #1008]
	ldr x1, [x0, #536]
	str x1, [x0, #1016]
	ldr x1, [x0, #544]
	str x1, [x0, #1024]
	ldr x1, [x0, #552]
	str x1, [x0, #1032]
	ldr x1, [x0, #560]
	str x1, [x0, #1040]
	ldr x1, [x0, #568]
	str x1, [x0, #1048]
	ldr x1, [x0, #160]
	str x1, [x0, #512]
	ldr x1, [x0, #168]
	str x1, [x0, #520]
	ldr x1, [x0, #176]
	str x1, [x0, #528]
	ldr x1, [x0, #184]
	str x1, [x0, #536]
	ldr x1, [x0, #224]
	str x1, [x0, #544]
	ldr x1, [x0, #232]
	str x1, [x0, #552]
	ldr x1, [x0, #240]
	str x1, [x0, #560]
	ldr x1, [x0, #248]
	str x1, [x0, #568]
	ldr x1, [x0, #160]
	str x1, [x0, #576]
	ldr x1, [x0, #168]
	str x1, [x0, #584]
	ldr x1, [x0, #176]
	str x1, [x0, #592]
	ldr x1, [x0, #184]
	str x1, [x0, #600]
	movz x19, #256, lsl #0
21:
	sub x19, x19, #1
	ldr x1, [x0, #512]
	str x1, [x0, #704]
	ldr x1, [x0, #520]
	str x1, [x0, #712]
	ldr x1, [x0, #528]
	str x1, [x0, #720]
	ldr x1, [x0, #536]
	str x1, [x0, #728]
	ldr x1, [x0, #544]
	str x1, [x0, #736]
	ldr x1, [x0, #552]
	str x1, [x0, #744]
	ldr x1, [x0, #560]
	str x1, [x0, #752]
	ldr x1, [x0, #568]
	str x1, [x0, #760]
	ldr x1, [x0, #576]
	str x1, [x0, #768]
	ldr x1, [x0, #584]
	str x1, [x0, #776]
	ldr x1, [x0, #592]
	str x1, [x0, #784]
	ldr x1, [x0, #600]
	str x1, [x0, #792]
	bl {vg_brainpoolp224r1_verify_add}
	movz x7, #0, lsl #0
	add x16, x0, x19
	ldrb w1, [x16, #1504]
	sub x3, x7, x1
	ldr x1, [x0, #160]
	ldr x2, [x0, #992]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #704]
	ldr x1, [x0, #168]
	ldr x2, [x0, #1000]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #712]
	ldr x1, [x0, #176]
	ldr x2, [x0, #1008]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #720]
	ldr x1, [x0, #184]
	ldr x2, [x0, #1016]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #728]
	ldr x1, [x0, #224]
	ldr x2, [x0, #1024]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #736]
	ldr x1, [x0, #232]
	ldr x2, [x0, #1032]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #744]
	ldr x1, [x0, #240]
	ldr x2, [x0, #1040]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #752]
	ldr x1, [x0, #248]
	ldr x2, [x0, #1048]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #760]
	ldr x1, [x0, #160]
	ldr x2, [x0, #224]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #768]
	ldr x1, [x0, #168]
	ldr x2, [x0, #232]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #776]
	ldr x1, [x0, #176]
	ldr x2, [x0, #240]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #784]
	ldr x1, [x0, #184]
	ldr x2, [x0, #248]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #792]
	bl {vg_brainpoolp224r1_verify_add}
	cbnz x19, 21b
	ldr x30, [x0, #1760]
	ldr x19, [x0, #1768]
	ret
	.p2align 6
