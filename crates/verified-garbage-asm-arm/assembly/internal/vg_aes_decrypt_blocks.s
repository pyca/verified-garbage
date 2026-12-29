// The functions of `src/internal/vg_aes_decrypt_blocks.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_decrypt_blocks:
	ldr r12, [sp, #0]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str r11, [r12, #156]
	str lr, [r12, #160]
	add r9, r12, #672
	add r12, r0, r1, lsl #4
	lsl lr, r3, #4
	add lr, lr, r1
	add lr, lr, #1
	mov r8, r2
20:
	ldr r1, [r12, #0]
	ldr r3, [r12, #4]
	ldr r5, [r12, #8]
	ldr r7, [r12, #12]
	and r10, lr, #15
	cmp r10, #1
	bne 21f
	b 22f
21:
	movw r10, #25443
	movt r10, #25443
	eor r1, r1, r10
	eor r3, r3, r10
	eor r5, r5, r10
	eor r7, r7, r10
22:
	and r10, lr, #1
	cmp r10, #0
	beq 23f
	b 24f
23:
	eor r10, r1, r5
	lsr r10, r10, #16
	eor r1, r1, r10, ror #16
	eor r5, r5, r10, ror #16
	eor r10, r3, r7
	lsr r10, r10, #16
	eor r3, r3, r10, ror #16
	eor r7, r7, r10, ror #16
	movw r2, #65280
	movt r2, #65280
	eor r0, r1, r7
	and r0, r0, r2
	eor r10, r7, r5
	and r10, r10, r2
	eor r7, r7, r10
	eor r10, r5, r3
	and r10, r10, r2
	eor r5, r5, r10
	eor r10, r3, r1
	and r10, r10, r2
	eor r3, r3, r10
	eor r1, r1, r0
24:
	sub r10, lr, #1
	and r10, r10, #2
	cmp r10, #0
	bne 25f
	b 26f
25:
	movw r2, #65280
	movt r2, #65280
	eor r10, r1, r5
	and r10, r10, r2
	eor r1, r1, r10
	eor r5, r5, r10
	eor r10, r3, r7
	and r10, r10, r2
	eor r3, r3, r10
	eor r7, r7, r10
26:
	movw r0, #3855
	movt r0, #3855
	eor r10, r5, r1, lsr #4
	and r10, r10, r0
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r0
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r0, #13107
	movt r0, #13107
	eor r10, r3, r1, lsr #2
	and r10, r10, r0
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r0
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r10, #21845
	movt r10, #21845
	and r0, r1, r10
	eor r1, r1, r0
	eor r0, r0, r0, ror #31
	eor r1, r1, r1, lsr #1
	and r2, r3, r10
	eor r3, r3, r2
	eor r2, r2, r2, ror #31
	eor r3, r3, r3, lsr #1
	and r4, r5, r10
	eor r5, r5, r4
	eor r4, r4, r4, ror #31
	eor r5, r5, r5, lsr #1
	and r6, r7, r10
	eor r7, r7, r6
	eor r6, r6, r6, ror #31
	eor r7, r7, r7, lsr #1
	str r0, [r9, #0]
	str r1, [r9, #4]
	str r2, [r9, #8]
	str r3, [r9, #12]
	str r4, [r9, #16]
	str r5, [r9, #20]
	str r6, [r9, #24]
	str r7, [r9, #28]
	sub r12, r12, #16
	sub r9, r9, #32
	sub lr, lr, #1
	and r10, lr, #15
	cmp r10, #0
	bne 20b
	add r9, r9, #32
	mov r10, r8
	ldr r8, [sp, #0]
	lsr r12, lr, #4
	cmp r12, #0
	beq 27f
28:
	str r10, [r8, #180]
	str r12, [r8, #184]
	str r9, [r8, #188]
	lsr lr, r12, #1
	cmp lr, #0
	bne 29f
	ldr r0, [r10, #0]
	ldr r2, [r10, #4]
	ldr r4, [r10, #8]
	ldr r6, [r10, #12]
	b 210f
29:
	ldr r0, [r10, #0]
	ldr r2, [r10, #4]
	ldr r4, [r10, #8]
	ldr r6, [r10, #12]
	ldr r1, [r10, #16]
	ldr r3, [r10, #20]
	ldr r5, [r10, #24]
	ldr r7, [r10, #28]
210:
	sub r10, r9, r8
	and r10, r10, #64
	cmp r10, #0
	bne 211f
	b 212f
211:
	movw r12, #65280
	movt r12, #65280
	eor r10, r0, r4
	and r10, r10, r12
	eor r0, r0, r10
	eor r4, r4, r10
	eor r10, r1, r5
	and r10, r10, r12
	eor r1, r1, r10
	eor r5, r5, r10
	eor r10, r2, r6
	and r10, r10, r12
	eor r2, r2, r10
	eor r6, r6, r10
	eor r10, r3, r7
	and r10, r10, r12
	eor r3, r3, r10
	eor r7, r7, r10
212:
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
	add r9, r8, #672
	str r9, [r8, #124]
	ldr r10, [r9, #0]
	eor r0, r0, r10
	ldr r10, [r9, #4]
	eor r1, r1, r10
	ldr r10, [r9, #8]
	eor r2, r2, r10
	ldr r10, [r9, #12]
	eor r3, r3, r10
	ldr r10, [r9, #16]
	eor r4, r4, r10
	ldr r10, [r9, #20]
	eor r5, r5, r10
	ldr r10, [r9, #24]
	eor r6, r6, r10
	ldr r10, [r9, #28]
	eor r7, r7, r10
213:
	ldr r9, [r8, #124]
	ldr r10, [r8, #188]
	sub r10, r9, r10
	and r10, r10, #64
	cmp r10, #0
	beq 214f
	b 215f
214:
	eor lr, r7, r6
	eor r10, r4, r2
	eor r9, r5, r4
	eor r4, r9, r1
	eor r1, r4, r6
	str r1, [r8, #0]
	eor r6, r1, r5
	str r6, [r8, #4]
	eor r12, lr, r0
	str r12, [r8, #8]
	eor r5, r4, r2
	eor r3, r4, r3
	str r3, [r8, #12]
	and r4, r6, r12
	eor r6, r3, r6
	str r6, [r8, #16]
	eor r12, r12, r1
	str r12, [r8, #20]
	and r1, r3, r1
	and r12, r6, r12
	eor r0, r10, r0
	eor r4, r1, r4
	eor lr, r0, lr
	str lr, [r8, #24]
	eor r7, r6, r7
	str r7, [r8, #28]
	eor r1, r12, r1
	eor r12, r1, r9
	eor r1, r1, r5
	eor r5, r7, r5
	eor r9, r4, r2
	eor r4, r0, r4
	eor r2, lr, r2
	eor r0, r7, lr
	str r0, [r8, #32]
	eor r3, r2, r3
	str r3, [r8, #36]
	eor r6, r5, r6
	and r7, r3, r7
	eor r3, r3, r6
	str r3, [r8, #40]
	and lr, r3, lr
	eor r3, r2, r5
	eor r1, r7, r1
	ldr r7, [r8, #20]
	eor r7, r0, r7
	and r5, r5, r7
	eor r1, lr, r1
	eor r4, r5, r4
	and r5, r6, r0
	eor lr, lr, r9
	and r0, r3, r10
	eor r7, r7, r10
	and r9, r2, r7
	eor r5, r5, lr
	eor r4, r4, r0
	and lr, r4, r5
	eor r12, r0, r12
	eor r9, r12, r9
	eor r0, r5, r1
	eor r4, r4, r9
	eor r12, r9, lr
	eor lr, lr, r1
	and r12, r12, r0
	and r0, r4, lr
	eor r12, r12, r1
	eor r9, r0, r9
	eor r0, r12, lr
	and r1, r1, r0
	eor r5, r1, r5
	eor r1, lr, r1
	eor lr, r3, r2
	and lr, r5, lr
	and r1, r9, r1
	eor r0, r7, r10
	and r0, r5, r0
	eor r5, r5, r12
	and r2, r5, r2
	and r10, r12, r10
	eor r1, r1, r4
	eor r4, r1, r9
	and r3, r12, r3
	eor r12, r9, r12
	and r7, r5, r7
	and r6, r4, r6
	eor r0, r0, r7
	str r0, [r8, #44]
	eor r0, lr, r3
	eor r10, r7, r10
	eor r7, r2, r3
	eor r5, r1, r5
	ldr r3, [r8, #24]
	and r3, r9, r3
	eor r6, lr, r6
	eor lr, r3, r10
	ldr r10, [r8, #40]
	and r9, r9, r10
	eor r10, r6, r2
	ldr r2, [r8, #0]
	and r2, r5, r2
	ldr r6, [r8, #32]
	and r4, r4, r6
	eor r6, r2, r3
	ldr r2, [r8, #36]
	and r2, r1, r2
	eor r3, lr, r2
	ldr lr, [r8, #28]
	and r1, r1, lr
	eor lr, r3, r1
	eor r3, r10, lr
	eor r6, r6, r4
	eor lr, lr, r9
	eor r9, r1, r4
	ldr r1, [r8, #4]
	and r4, r12, r1
	eor r1, lr, r7
	eor r4, r4, r0
	eor r7, r5, r12
	ldr r0, [r8, #12]
	and r0, r5, r0
	ldr r5, [r8, #16]
	and r5, r7, r5
	eor lr, r5, lr
	ldr r5, [r8, #8]
	and r12, r12, r5
	ldr r5, [r8, #20]
	and r5, r7, r5
	eor r12, r1, r12
	eor r7, r5, r12
	eor r4, r0, r4
	eor r5, r9, r7
	ldr r9, [r8, #44]
	eor r9, r4, r9
	eor r7, r7, r9
	eor r6, r12, r6
	eor r12, r6, r2
	eor r2, r6, r7
	eor r6, lr, r0
	eor lr, r12, r10
	ldr r9, [r8, #124]
	sub r9, r9, #64
	str r9, [r8, #124]
	ldr r10, [r9, #32]
	eor r1, r1, r10
	ldr r10, [r9, #36]
	eor r2, r2, r10
	ldr r10, [r9, #40]
	eor r3, r3, r10
	ldr r10, [r9, #44]
	eor r4, r4, r10
	ldr r10, [r9, #48]
	eor r5, r5, r10
	ldr r10, [r9, #52]
	eor r6, r6, r10
	ldr r10, [r9, #56]
	eor r7, r7, r10
	ldr r10, [r9, #60]
	eor lr, lr, r10
	movw r10, #3855
	movt r10, #3855
	and r0, lr, r10
	eor r0, r0, r0, ror #24
	eor r0, r0, lr
	eor r0, lr, r0, ror #20
	and r9, r7, r10
	eor r9, r9, r9, ror #24
	eor r9, r9, r7
	eor r9, r7, r9, ror #20
	and r12, r6, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r6
	eor lr, lr, r6
	eor lr, lr, r12, ror #20
	and r12, r5, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r5
	eor r7, r7, r5
	eor r7, r7, r12, ror #20
	and r12, r4, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r4
	eor r6, r6, r4
	eor r6, r6, r12, ror #20
	eor r6, r6, r0
	and r12, r3, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r3
	eor r5, r5, r3
	eor r5, r5, r12, ror #20
	eor r5, r5, r0
	eor r5, r5, r9
	and r12, r2, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r2
	eor r4, r4, r2
	eor r4, r4, r12, ror #20
	eor r4, r4, r9
	and r12, r1, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r1
	eor r3, r3, r1
	eor r3, r3, r12, ror #20
	eor r3, r3, r0
	eor r0, r0, r9
	eor r2, r2, r0
	eor r1, r1, r9
	orr r9, r10, r10, ror #30
	and r12, lr, r9
	eor r12, r12, r12, ror #24
	eor r12, r12, lr
	ror r0, r12, #14
	eor lr, lr, r0
	and r12, lr, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, lr
	eor r0, r0, r12, ror #20
	str r0, [r8, #0]
	and r12, r1, r9
	eor r12, r12, r12, ror #24
	eor r12, r12, r1
	eor r0, lr, r12, ror #14
	eor r1, r1, r12, ror #14
	and r12, r1, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r1
	eor r0, r0, r12, ror #20
	and r12, r2, r9
	eor r12, r12, r12, ror #24
	eor r12, r12, r2
	eor r1, r1, r12, ror #14
	eor r2, r2, r12, ror #14
	and r12, r2, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r2
	eor r1, r1, r12, ror #20
	eor r1, r1, lr
	and r12, r3, r9
	eor r12, r12, r12, ror #24
	eor r12, r12, r3
	eor r2, r2, r12, ror #14
	eor r3, r3, r12, ror #14
	and r12, r3, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r3
	eor r2, r2, r12, ror #20
	and r12, r4, r9
	eor r12, r12, r12, ror #24
	eor r12, r12, r4
	eor r3, r3, r12, ror #14
	eor r4, r4, r12, ror #14
	and r12, r4, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r4
	eor r3, r3, r12, ror #20
	eor r3, r3, lr
	and r12, r5, r9
	eor r12, r12, r12, ror #24
	eor r12, r12, r5
	eor r4, r4, r12, ror #14
	eor r5, r5, r12, ror #14
	and r12, r5, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r5
	eor r4, r4, r12, ror #20
	eor r4, r4, lr
	and r12, r6, r9
	eor r12, r12, r12, ror #24
	eor r12, r12, r6
	eor r5, r5, r12, ror #14
	eor r6, r6, r12, ror #14
	and r12, r6, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r6
	eor r5, r5, r12, ror #20
	and r12, r7, r9
	eor r12, r12, r12, ror #24
	eor r12, r12, r7
	eor r6, r6, r12, ror #14
	eor r7, r7, r12, ror #14
	and r12, r7, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r7
	eor r6, r6, r12, ror #20
	ldr r12, [r8, #0]
	eor r7, r7, r12
	eor lr, r7, r6
	eor r10, r4, r2
	eor r9, r5, r4
	eor r4, r9, r1
	eor r1, r4, r6
	str r1, [r8, #0]
	eor r6, r1, r5
	str r6, [r8, #4]
	eor r12, lr, r0
	str r12, [r8, #8]
	eor r5, r4, r2
	eor r3, r4, r3
	str r3, [r8, #12]
	and r4, r6, r12
	eor r6, r3, r6
	str r6, [r8, #16]
	eor r12, r12, r1
	str r12, [r8, #20]
	and r1, r3, r1
	and r12, r6, r12
	eor r0, r10, r0
	eor r4, r1, r4
	eor lr, r0, lr
	str lr, [r8, #24]
	eor r7, r6, r7
	str r7, [r8, #28]
	eor r1, r12, r1
	eor r12, r1, r9
	eor r1, r1, r5
	eor r5, r7, r5
	eor r9, r4, r2
	eor r4, r0, r4
	eor r2, lr, r2
	eor r0, r7, lr
	str r0, [r8, #32]
	eor r3, r2, r3
	str r3, [r8, #36]
	eor r6, r5, r6
	and r7, r3, r7
	eor r3, r3, r6
	str r3, [r8, #40]
	and lr, r3, lr
	eor r3, r2, r5
	eor r1, r7, r1
	ldr r7, [r8, #20]
	eor r7, r0, r7
	and r5, r5, r7
	eor r1, lr, r1
	eor r4, r5, r4
	and r5, r6, r0
	eor lr, lr, r9
	and r0, r3, r10
	eor r7, r7, r10
	and r9, r2, r7
	eor r5, r5, lr
	eor r4, r4, r0
	and lr, r4, r5
	eor r12, r0, r12
	eor r9, r12, r9
	eor r0, r5, r1
	eor r4, r4, r9
	eor r12, r9, lr
	eor lr, lr, r1
	and r12, r12, r0
	and r0, r4, lr
	eor r12, r12, r1
	eor r9, r0, r9
	eor r0, r12, lr
	and r1, r1, r0
	eor r5, r1, r5
	eor r1, lr, r1
	eor lr, r3, r2
	and lr, r5, lr
	and r1, r9, r1
	eor r0, r7, r10
	and r0, r5, r0
	eor r5, r5, r12
	and r2, r5, r2
	and r10, r12, r10
	eor r1, r1, r4
	eor r4, r1, r9
	and r3, r12, r3
	eor r12, r9, r12
	and r7, r5, r7
	and r6, r4, r6
	eor r0, r0, r7
	str r0, [r8, #44]
	eor r0, lr, r3
	eor r10, r7, r10
	eor r7, r2, r3
	eor r5, r1, r5
	ldr r3, [r8, #24]
	and r3, r9, r3
	eor r6, lr, r6
	eor lr, r3, r10
	ldr r10, [r8, #40]
	and r9, r9, r10
	eor r10, r6, r2
	ldr r2, [r8, #0]
	and r2, r5, r2
	ldr r6, [r8, #32]
	and r4, r4, r6
	eor r6, r2, r3
	ldr r2, [r8, #36]
	and r2, r1, r2
	eor r3, lr, r2
	ldr lr, [r8, #28]
	and r1, r1, lr
	eor lr, r3, r1
	eor r3, r10, lr
	eor r6, r6, r4
	eor lr, lr, r9
	eor r9, r1, r4
	ldr r1, [r8, #4]
	and r4, r12, r1
	eor r1, lr, r7
	eor r4, r4, r0
	eor r7, r5, r12
	ldr r0, [r8, #12]
	and r0, r5, r0
	ldr r5, [r8, #16]
	and r5, r7, r5
	eor lr, r5, lr
	ldr r5, [r8, #8]
	and r12, r12, r5
	ldr r5, [r8, #20]
	and r5, r7, r5
	eor r12, r1, r12
	eor r7, r5, r12
	eor r4, r0, r4
	eor r5, r9, r7
	ldr r9, [r8, #44]
	eor r9, r4, r9
	eor r7, r7, r9
	eor r6, r12, r6
	eor r12, r6, r2
	eor r2, r6, r7
	eor r6, lr, r0
	eor lr, r12, r10
	ldr r9, [r8, #124]
	ldr r10, [r9, #0]
	eor r1, r1, r10
	ldr r10, [r9, #4]
	eor r2, r2, r10
	ldr r10, [r9, #8]
	eor r3, r3, r10
	ldr r10, [r9, #12]
	eor r4, r4, r10
	ldr r10, [r9, #16]
	eor r5, r5, r10
	ldr r10, [r9, #20]
	eor r6, r6, r10
	ldr r10, [r9, #24]
	eor r7, r7, r10
	ldr r10, [r9, #28]
	eor lr, lr, r10
	movw r10, #3855
	movt r10, #3855
	eor r0, lr, lr, ror #16
	eor r9, r7, r7, ror #16
	eor lr, lr, r6
	eor lr, lr, r6, ror #16
	eor r7, r7, r5
	eor r7, r7, r5, ror #16
	eor r6, r6, r4
	eor r6, r6, r4, ror #16
	eor r6, r6, r0
	eor r5, r5, r3
	eor r5, r5, r3, ror #16
	eor r5, r5, r0
	eor r5, r5, r9
	eor r4, r4, r2
	eor r4, r4, r2, ror #16
	eor r4, r4, r9
	eor r3, r3, r1
	eor r3, r3, r1, ror #16
	eor r3, r3, r0
	eor r0, r0, r9
	eor r2, r2, r0
	eor r1, r1, r9
	and r12, lr, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, lr
	ror r9, r12, #12
	eor lr, lr, r9
	eor r9, r9, lr, ror #16
	and r12, r1, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r1
	eor r0, lr, r12, ror #12
	eor r1, r1, r12, ror #12
	eor r0, r0, r1, ror #16
	and r12, r2, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r2
	eor r1, r1, r12, ror #12
	eor r2, r2, r12, ror #12
	eor r1, r1, r2, ror #16
	eor r1, r1, lr
	and r12, r3, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r3
	eor r2, r2, r12, ror #12
	eor r3, r3, r12, ror #12
	eor r2, r2, r3, ror #16
	and r12, r4, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r4
	eor r3, r3, r12, ror #12
	eor r4, r4, r12, ror #12
	eor r3, r3, r4, ror #16
	eor r3, r3, lr
	and r12, r5, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r5
	eor r4, r4, r12, ror #12
	eor r5, r5, r12, ror #12
	eor r4, r4, r5, ror #16
	eor r4, r4, lr
	and r12, r6, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r6
	eor r5, r5, r12, ror #12
	eor r6, r6, r12, ror #12
	eor r5, r5, r6, ror #16
	and r12, r7, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r7
	eor r6, r6, r12, ror #12
	eor r7, r7, r12, ror #12
	eor r6, r6, r7, ror #16
	eor r7, r7, r9
215:
	eor lr, r7, r6
	eor r10, r4, r2
	eor r9, r5, r4
	eor r4, r9, r1
	eor r1, r4, r6
	str r1, [r8, #0]
	eor r6, r1, r5
	str r6, [r8, #4]
	eor r12, lr, r0
	str r12, [r8, #8]
	eor r5, r4, r2
	eor r3, r4, r3
	str r3, [r8, #12]
	and r4, r6, r12
	eor r6, r3, r6
	str r6, [r8, #16]
	eor r12, r12, r1
	str r12, [r8, #20]
	and r1, r3, r1
	and r12, r6, r12
	eor r0, r10, r0
	eor r4, r1, r4
	eor lr, r0, lr
	str lr, [r8, #24]
	eor r7, r6, r7
	str r7, [r8, #28]
	eor r1, r12, r1
	eor r12, r1, r9
	eor r1, r1, r5
	eor r5, r7, r5
	eor r9, r4, r2
	eor r4, r0, r4
	eor r2, lr, r2
	eor r0, r7, lr
	str r0, [r8, #32]
	eor r3, r2, r3
	str r3, [r8, #36]
	eor r6, r5, r6
	and r7, r3, r7
	eor r3, r3, r6
	str r3, [r8, #40]
	and lr, r3, lr
	eor r3, r2, r5
	eor r1, r7, r1
	ldr r7, [r8, #20]
	eor r7, r0, r7
	and r5, r5, r7
	eor r1, lr, r1
	eor r4, r5, r4
	and r5, r6, r0
	eor lr, lr, r9
	and r0, r3, r10
	eor r7, r7, r10
	and r9, r2, r7
	eor r5, r5, lr
	eor r4, r4, r0
	and lr, r4, r5
	eor r12, r0, r12
	eor r9, r12, r9
	eor r0, r5, r1
	eor r4, r4, r9
	eor r12, r9, lr
	eor lr, lr, r1
	and r12, r12, r0
	and r0, r4, lr
	eor r12, r12, r1
	eor r9, r0, r9
	eor r0, r12, lr
	and r1, r1, r0
	eor r5, r1, r5
	eor r1, lr, r1
	eor lr, r3, r2
	and lr, r5, lr
	and r1, r9, r1
	eor r0, r7, r10
	and r0, r5, r0
	eor r5, r5, r12
	and r2, r5, r2
	and r10, r12, r10
	eor r1, r1, r4
	eor r4, r1, r9
	and r3, r12, r3
	eor r12, r9, r12
	and r7, r5, r7
	and r6, r4, r6
	eor r0, r0, r7
	str r0, [r8, #44]
	eor r0, lr, r3
	eor r10, r7, r10
	eor r7, r2, r3
	eor r5, r1, r5
	ldr r3, [r8, #24]
	and r3, r9, r3
	eor r6, lr, r6
	eor lr, r3, r10
	ldr r10, [r8, #40]
	and r9, r9, r10
	eor r10, r6, r2
	ldr r2, [r8, #0]
	and r2, r5, r2
	ldr r6, [r8, #32]
	and r4, r4, r6
	eor r6, r2, r3
	ldr r2, [r8, #36]
	and r2, r1, r2
	eor r3, lr, r2
	ldr lr, [r8, #28]
	and r1, r1, lr
	eor lr, r3, r1
	eor r3, r10, lr
	eor r6, r6, r4
	eor lr, lr, r9
	eor r9, r1, r4
	ldr r1, [r8, #4]
	and r4, r12, r1
	eor r1, lr, r7
	eor r4, r4, r0
	eor r7, r5, r12
	ldr r0, [r8, #12]
	and r0, r5, r0
	ldr r5, [r8, #16]
	and r5, r7, r5
	eor lr, r5, lr
	ldr r5, [r8, #8]
	and r12, r12, r5
	ldr r5, [r8, #20]
	and r5, r7, r5
	eor r12, r1, r12
	eor r7, r5, r12
	eor r4, r0, r4
	eor r5, r9, r7
	ldr r9, [r8, #44]
	eor r9, r4, r9
	eor r7, r7, r9
	eor r6, r12, r6
	eor r12, r6, r2
	eor r2, r6, r7
	eor r6, lr, r0
	eor lr, r12, r10
	ldr r9, [r8, #124]
	sub r9, r9, #64
	str r9, [r8, #124]
	ldr r10, [r9, #32]
	eor r1, r1, r10
	ldr r10, [r9, #36]
	eor r2, r2, r10
	ldr r10, [r9, #40]
	eor r3, r3, r10
	ldr r10, [r9, #44]
	eor r4, r4, r10
	ldr r10, [r9, #48]
	eor r5, r5, r10
	ldr r10, [r9, #52]
	eor r6, r6, r10
	ldr r10, [r9, #56]
	eor r7, r7, r10
	ldr r10, [r9, #60]
	eor lr, lr, r10
	movw r10, #3855
	movt r10, #3855
	and r0, lr, r10
	eor r0, r0, r0, ror #24
	eor r0, r0, lr
	eor r0, lr, r0, ror #20
	and r9, r7, r10
	eor r9, r9, r9, ror #24
	eor r9, r9, r7
	eor r9, r7, r9, ror #20
	and r12, r6, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r6
	eor lr, lr, r6
	eor lr, lr, r12, ror #20
	and r12, r5, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r5
	eor r7, r7, r5
	eor r7, r7, r12, ror #20
	and r12, r4, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r4
	eor r6, r6, r4
	eor r6, r6, r12, ror #20
	eor r6, r6, r0
	and r12, r3, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r3
	eor r5, r5, r3
	eor r5, r5, r12, ror #20
	eor r5, r5, r0
	eor r5, r5, r9
	and r12, r2, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r2
	eor r4, r4, r2
	eor r4, r4, r12, ror #20
	eor r4, r4, r9
	and r12, r1, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r1
	eor r3, r3, r1
	eor r3, r3, r12, ror #20
	eor r3, r3, r0
	eor r0, r0, r9
	eor r2, r2, r0
	eor r1, r1, r9
	and r9, r10, r10, ror #2
	and r12, lr, r9
	eor r12, r12, r12, ror #24
	eor r12, r12, lr
	ror r0, r12, #10
	eor lr, lr, r0
	and r12, lr, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, lr
	eor r0, r0, r12, ror #20
	str r0, [r8, #0]
	and r12, r1, r9
	eor r12, r12, r12, ror #24
	eor r12, r12, r1
	eor r0, lr, r12, ror #10
	eor r1, r1, r12, ror #10
	and r12, r1, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r1
	eor r0, r0, r12, ror #20
	and r12, r2, r9
	eor r12, r12, r12, ror #24
	eor r12, r12, r2
	eor r1, r1, r12, ror #10
	eor r2, r2, r12, ror #10
	and r12, r2, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r2
	eor r1, r1, r12, ror #20
	eor r1, r1, lr
	and r12, r3, r9
	eor r12, r12, r12, ror #24
	eor r12, r12, r3
	eor r2, r2, r12, ror #10
	eor r3, r3, r12, ror #10
	and r12, r3, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r3
	eor r2, r2, r12, ror #20
	and r12, r4, r9
	eor r12, r12, r12, ror #24
	eor r12, r12, r4
	eor r3, r3, r12, ror #10
	eor r4, r4, r12, ror #10
	and r12, r4, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r4
	eor r3, r3, r12, ror #20
	eor r3, r3, lr
	and r12, r5, r9
	eor r12, r12, r12, ror #24
	eor r12, r12, r5
	eor r4, r4, r12, ror #10
	eor r5, r5, r12, ror #10
	and r12, r5, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r5
	eor r4, r4, r12, ror #20
	eor r4, r4, lr
	and r12, r6, r9
	eor r12, r12, r12, ror #24
	eor r12, r12, r6
	eor r5, r5, r12, ror #10
	eor r6, r6, r12, ror #10
	and r12, r6, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r6
	eor r5, r5, r12, ror #20
	and r12, r7, r9
	eor r12, r12, r12, ror #24
	eor r12, r12, r7
	eor r6, r6, r12, ror #10
	eor r7, r7, r12, ror #10
	and r12, r7, r10
	eor r12, r12, r12, ror #24
	eor r12, r12, r7
	eor r6, r6, r12, ror #20
	ldr r12, [r8, #0]
	eor r7, r7, r12
	eor lr, r7, r6
	eor r10, r4, r2
	eor r9, r5, r4
	eor r4, r9, r1
	eor r1, r4, r6
	str r1, [r8, #0]
	eor r6, r1, r5
	str r6, [r8, #4]
	eor r12, lr, r0
	str r12, [r8, #8]
	eor r5, r4, r2
	eor r3, r4, r3
	str r3, [r8, #12]
	and r4, r6, r12
	eor r6, r3, r6
	str r6, [r8, #16]
	eor r12, r12, r1
	str r12, [r8, #20]
	and r1, r3, r1
	and r12, r6, r12
	eor r0, r10, r0
	eor r4, r1, r4
	eor lr, r0, lr
	str lr, [r8, #24]
	eor r7, r6, r7
	str r7, [r8, #28]
	eor r1, r12, r1
	eor r12, r1, r9
	eor r1, r1, r5
	eor r5, r7, r5
	eor r9, r4, r2
	eor r4, r0, r4
	eor r2, lr, r2
	eor r0, r7, lr
	str r0, [r8, #32]
	eor r3, r2, r3
	str r3, [r8, #36]
	eor r6, r5, r6
	and r7, r3, r7
	eor r3, r3, r6
	str r3, [r8, #40]
	and lr, r3, lr
	eor r3, r2, r5
	eor r1, r7, r1
	ldr r7, [r8, #20]
	eor r7, r0, r7
	and r5, r5, r7
	eor r1, lr, r1
	eor r4, r5, r4
	and r5, r6, r0
	eor lr, lr, r9
	and r0, r3, r10
	eor r7, r7, r10
	and r9, r2, r7
	eor r5, r5, lr
	eor r4, r4, r0
	and lr, r4, r5
	eor r12, r0, r12
	eor r9, r12, r9
	eor r0, r5, r1
	eor r4, r4, r9
	eor r12, r9, lr
	eor lr, lr, r1
	and r12, r12, r0
	and r0, r4, lr
	eor r12, r12, r1
	eor r9, r0, r9
	eor r0, r12, lr
	and r1, r1, r0
	eor r5, r1, r5
	eor r1, lr, r1
	eor lr, r3, r2
	and lr, r5, lr
	and r1, r9, r1
	eor r0, r7, r10
	and r0, r5, r0
	eor r5, r5, r12
	and r2, r5, r2
	and r10, r12, r10
	eor r1, r1, r4
	eor r4, r1, r9
	and r3, r12, r3
	eor r12, r9, r12
	and r7, r5, r7
	and r6, r4, r6
	eor r0, r0, r7
	str r0, [r8, #44]
	eor r0, lr, r3
	eor r10, r7, r10
	eor r7, r2, r3
	eor r5, r1, r5
	ldr r3, [r8, #24]
	and r3, r9, r3
	eor r6, lr, r6
	eor lr, r3, r10
	ldr r10, [r8, #40]
	and r9, r9, r10
	eor r10, r6, r2
	ldr r2, [r8, #0]
	and r2, r5, r2
	ldr r6, [r8, #32]
	and r4, r4, r6
	eor r6, r2, r3
	ldr r2, [r8, #36]
	and r2, r1, r2
	eor r3, lr, r2
	ldr lr, [r8, #28]
	and r1, r1, lr
	eor lr, r3, r1
	eor r3, r10, lr
	eor r6, r6, r4
	eor lr, lr, r9
	eor r9, r1, r4
	ldr r1, [r8, #4]
	and r4, r12, r1
	eor r1, lr, r7
	eor r4, r4, r0
	eor r7, r5, r12
	ldr r0, [r8, #12]
	and r0, r5, r0
	ldr r5, [r8, #16]
	and r5, r7, r5
	eor lr, r5, lr
	ldr r5, [r8, #8]
	and r12, r12, r5
	ldr r5, [r8, #20]
	and r5, r7, r5
	eor r12, r1, r12
	eor r7, r5, r12
	eor r4, r0, r4
	eor r5, r9, r7
	ldr r9, [r8, #44]
	eor r9, r4, r9
	eor r7, r7, r9
	eor r6, r12, r6
	eor r12, r6, r2
	eor r2, r6, r7
	eor r6, lr, r0
	eor lr, r12, r10
	ldr r9, [r8, #124]
	ldr r10, [r8, #188]
	cmp r9, r10
	beq 216f
	ldr r10, [r9, #0]
	eor r1, r1, r10
	ldr r10, [r9, #4]
	eor r2, r2, r10
	ldr r10, [r9, #8]
	eor r3, r3, r10
	ldr r10, [r9, #12]
	eor r4, r4, r10
	ldr r10, [r9, #16]
	eor r5, r5, r10
	ldr r10, [r9, #20]
	eor r6, r6, r10
	ldr r10, [r9, #24]
	eor r7, r7, r10
	ldr r10, [r9, #28]
	eor lr, lr, r10
	eor r0, lr, lr, ror #16
	eor r9, r7, r7, ror #16
	eor lr, lr, r6
	eor lr, lr, r6, ror #16
	eor r7, r7, r5
	eor r7, r7, r5, ror #16
	eor r6, r6, r4
	eor r6, r6, r4, ror #16
	eor r6, r6, r0
	eor r5, r5, r3
	eor r5, r5, r3, ror #16
	eor r5, r5, r0
	eor r5, r5, r9
	eor r4, r4, r2
	eor r4, r4, r2, ror #16
	eor r4, r4, r9
	eor r3, r3, r1
	eor r3, r3, r1, ror #16
	eor r3, r3, r0
	eor r0, r0, r9
	eor r2, r2, r0
	eor r1, r1, r9
	ror r10, lr, #8
	eor lr, lr, r10
	eor r10, r10, lr, ror #16
	eor r0, lr, r1, ror #8
	eor r1, r1, r1, ror #8
	eor r0, r0, r1, ror #16
	eor r1, r1, r2, ror #8
	eor r2, r2, r2, ror #8
	eor r1, r1, r2, ror #16
	eor r1, r1, lr
	eor r2, r2, r3, ror #8
	eor r3, r3, r3, ror #8
	eor r2, r2, r3, ror #16
	eor r3, r3, r4, ror #8
	eor r4, r4, r4, ror #8
	eor r3, r3, r4, ror #16
	eor r3, r3, lr
	eor r4, r4, r5, ror #8
	eor r5, r5, r5, ror #8
	eor r4, r4, r5, ror #16
	eor r4, r4, lr
	eor r5, r5, r6, ror #8
	eor r6, r6, r6, ror #8
	eor r5, r5, r6, ror #16
	eor r6, r6, r7, ror #8
	eor r7, r7, r7, ror #8
	eor r6, r6, r7, ror #16
	eor r7, r7, r10
	b 217f
216:
	ldr r10, [r9, #0]
	eor r0, r1, r10
	ldr r10, [r9, #4]
	eor r1, r2, r10
	ldr r10, [r9, #8]
	eor r2, r3, r10
	ldr r10, [r9, #12]
	eor r3, r4, r10
	ldr r10, [r9, #16]
	eor r4, r5, r10
	ldr r10, [r9, #20]
	eor r5, r6, r10
	ldr r10, [r9, #24]
	eor r6, r7, r10
	ldr r10, [r9, #28]
	eor r7, lr, r10
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
217:
	bne 213b
	ldr r10, [r8, #180]
	ldr r12, [r8, #184]
	ldr lr, [r8, #188]
	lsr r9, r12, #1
	cmp r9, #0
	bne 218f
	str r0, [r10, #0]
	str r2, [r10, #4]
	str r4, [r10, #8]
	str r6, [r10, #12]
	mov r12, #0
	b 219f
218:
	str r0, [r10, #0]
	str r2, [r10, #4]
	str r4, [r10, #8]
	str r6, [r10, #12]
	str r1, [r10, #16]
	str r3, [r10, #20]
	str r5, [r10, #24]
	str r7, [r10, #28]
	add r10, r10, #32
	sub r12, r12, #2
219:
	mov r9, lr
	cmp r12, #0
	bne 28b
27:
	ldr r12, [sp, #0]
	ldr r4, [r12, #128]
	ldr r5, [r12, #132]
	ldr r6, [r12, #136]
	ldr r7, [r12, #140]
	ldr r8, [r12, #144]
	ldr r9, [r12, #148]
	ldr r10, [r12, #152]
	ldr r11, [r12, #156]
	ldr lr, [r12, #160]
	bx lr
	.p2align 6
