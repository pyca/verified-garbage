// The functions of `src/internal/vg_keccak_f1600_rounds_out4.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_keccak_f1600_rounds_out4:
	str r4, [r1, #396]
	str r5, [r1, #400]
	str r6, [r1, #404]
	str r7, [r1, #408]
	str r8, [r1, #412]
	str r9, [r1, #416]
	str r10, [r1, #420]
	str r11, [r1, #424]
	str lr, [r1, #428]
	bl {vg_keccak_f1600_rounds}
	movw r4, #65535
	movw r5, #255
	movt r5, #255
	movw r6, #3855
	movt r6, #3855
	movw r7, #13107
	movt r7, #13107
	movw r8, #21845
	movt r8, #21845
	ldr r2, [r1, #0]
	ldr r3, [r1, #4]
	eor r12, r3, r2, lsr #1
	and r12, r12, r8
	eor r3, r3, r12
	eor r2, r2, r12, ror #31
	eor r12, r3, r2, lsr #2
	and r12, r12, r7
	eor r3, r3, r12
	eor r2, r2, r12, ror #30
	eor r12, r3, r2, lsr #4
	and r12, r12, r6
	eor r3, r3, r12
	eor r2, r2, r12, ror #28
	eor r12, r3, r2, lsr #8
	and r12, r12, r5
	eor r3, r3, r12
	eor r2, r2, r12, ror #24
	eor r12, r3, r2, lsr #16
	and r12, r12, r4
	eor r3, r3, r12
	eor r2, r2, r12, ror #16
	str r2, [r0, #0]
	str r3, [r0, #4]
	ldr r2, [r1, #8]
	ldr r3, [r1, #12]
	ror r2, r2, #10
	ror r3, r3, #10
	eor r12, r3, r2, lsr #1
	and r12, r12, r8
	eor r3, r3, r12
	eor r2, r2, r12, ror #31
	eor r12, r3, r2, lsr #2
	and r12, r12, r7
	eor r3, r3, r12
	eor r2, r2, r12, ror #30
	eor r12, r3, r2, lsr #4
	and r12, r12, r6
	eor r3, r3, r12
	eor r2, r2, r12, ror #28
	eor r12, r3, r2, lsr #8
	and r12, r12, r5
	eor r3, r3, r12
	eor r2, r2, r12, ror #24
	eor r12, r3, r2, lsr #16
	and r12, r12, r4
	eor r3, r3, r12
	eor r2, r2, r12, ror #16
	str r2, [r0, #8]
	str r3, [r0, #12]
	ldr r2, [r1, #16]
	ldr r3, [r1, #20]
	ror r2, r2, #20
	ror r3, r3, #21
	eor r12, r3, r2, lsr #1
	and r12, r12, r8
	eor r3, r3, r12
	eor r2, r2, r12, ror #31
	eor r12, r3, r2, lsr #2
	and r12, r12, r7
	eor r3, r3, r12
	eor r2, r2, r12, ror #30
	eor r12, r3, r2, lsr #4
	and r12, r12, r6
	eor r3, r3, r12
	eor r2, r2, r12, ror #28
	eor r12, r3, r2, lsr #8
	and r12, r12, r5
	eor r3, r3, r12
	eor r2, r2, r12, ror #24
	eor r12, r3, r2, lsr #16
	and r12, r12, r4
	eor r3, r3, r12
	eor r2, r2, r12, ror #16
	str r2, [r0, #16]
	str r3, [r0, #20]
	ldr r2, [r1, #24]
	ldr r3, [r1, #28]
	ror r2, r2, #16
	ror r3, r3, #17
	eor r12, r3, r2, lsr #1
	and r12, r12, r8
	eor r3, r3, r12
	eor r2, r2, r12, ror #31
	eor r12, r3, r2, lsr #2
	and r12, r12, r7
	eor r3, r3, r12
	eor r2, r2, r12, ror #30
	eor r12, r3, r2, lsr #4
	and r12, r12, r6
	eor r3, r3, r12
	eor r2, r2, r12, ror #28
	eor r12, r3, r2, lsr #8
	and r12, r12, r5
	eor r3, r3, r12
	eor r2, r2, r12, ror #24
	eor r12, r3, r2, lsr #16
	and r12, r12, r4
	eor r3, r3, r12
	eor r2, r2, r12, ror #16
	str r2, [r0, #24]
	str r3, [r0, #28]
	ldr r4, [r1, #396]
	ldr r5, [r1, #400]
	ldr r6, [r1, #404]
	ldr r7, [r1, #408]
	ldr r8, [r1, #412]
	ldr r9, [r1, #416]
	ldr r10, [r1, #420]
	ldr r11, [r1, #424]
	ldr lr, [r1, #428]
	bx lr
	.p2align 6
