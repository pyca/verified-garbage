// The functions of `src/idea.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_idea_expand_key:
	ldr r2, [r0, #0]
	movw r3, #255
	movt r3, #255
	and r12, r3, r2, ror #8
	ldr r2, [r0, #0]
	movw r3, #65280
	movt r3, #65280
	and r2, r3, r2, ror #24
	eor r12, r12, r2
	str r12, [r1, #0]
	ldr r2, [r0, #4]
	movw r3, #255
	movt r3, #255
	and r12, r3, r2, ror #8
	ldr r2, [r0, #4]
	movw r3, #65280
	movt r3, #65280
	and r2, r3, r2, ror #24
	eor r12, r12, r2
	str r12, [r1, #4]
	ldr r2, [r0, #8]
	movw r3, #255
	movt r3, #255
	and r12, r3, r2, ror #8
	ldr r2, [r0, #8]
	movw r3, #65280
	movt r3, #65280
	and r2, r3, r2, ror #24
	eor r12, r12, r2
	str r12, [r1, #8]
	ldr r2, [r0, #12]
	movw r3, #255
	movt r3, #255
	and r12, r3, r2, ror #8
	ldr r2, [r0, #12]
	movw r3, #65280
	movt r3, #65280
	and r2, r3, r2, ror #24
	eor r12, r12, r2
	str r12, [r1, #12]
	ldr r2, [r0, #4]
	movw r3, #1
	movt r3, #65025
	and r12, r3, r2, ror #15
	ldr r2, [r0, #4]
	movw r3, #510
	movt r3, #510
	and r2, r3, r2, ror #31
	eor r12, r12, r2
	ldr r2, [r0, #0]
	movw r3, #65024
	and r2, r3, r2, ror #15
	eor r12, r12, r2
	str r12, [r1, #16]
	ldr r2, [r0, #8]
	movw r3, #1
	movt r3, #65025
	and r12, r3, r2, ror #15
	ldr r2, [r0, #8]
	movw r3, #510
	movt r3, #510
	and r2, r3, r2, ror #31
	eor r12, r12, r2
	ldr r2, [r0, #4]
	movw r3, #65024
	and r2, r3, r2, ror #15
	eor r12, r12, r2
	str r12, [r1, #20]
	ldr r2, [r0, #12]
	movw r3, #1
	movt r3, #65025
	and r12, r3, r2, ror #15
	ldr r2, [r0, #12]
	movw r3, #510
	movt r3, #510
	and r2, r3, r2, ror #31
	eor r12, r12, r2
	ldr r2, [r0, #8]
	movw r3, #65024
	and r2, r3, r2, ror #15
	eor r12, r12, r2
	str r12, [r1, #24]
	ldr r2, [r0, #0]
	movw r3, #1
	movt r3, #65025
	and r12, r3, r2, ror #15
	ldr r2, [r0, #0]
	movw r3, #510
	movt r3, #510
	and r2, r3, r2, ror #31
	eor r12, r12, r2
	ldr r2, [r0, #12]
	movw r3, #65024
	and r2, r3, r2, ror #15
	eor r12, r12, r2
	str r12, [r1, #28]
	ldr r2, [r0, #8]
	movw r3, #3
	movt r3, #64515
	and r12, r3, r2, ror #6
	ldr r2, [r0, #4]
	movw r3, #1020
	and r2, r3, r2, ror #22
	eor r12, r12, r2
	ldr r2, [r0, #4]
	movw r3, #64512
	and r2, r3, r2, ror #6
	eor r12, r12, r2
	ldr r2, [r0, #8]
	movw r3, #0
	movt r3, #1020
	and r2, r3, r2, ror #22
	eor r12, r12, r2
	str r12, [r1, #32]
	ldr r2, [r0, #12]
	movw r3, #3
	movt r3, #64515
	and r12, r3, r2, ror #6
	ldr r2, [r0, #8]
	movw r3, #1020
	and r2, r3, r2, ror #22
	eor r12, r12, r2
	ldr r2, [r0, #8]
	movw r3, #64512
	and r2, r3, r2, ror #6
	eor r12, r12, r2
	ldr r2, [r0, #12]
	movw r3, #0
	movt r3, #1020
	and r2, r3, r2, ror #22
	eor r12, r12, r2
	str r12, [r1, #36]
	ldr r2, [r0, #0]
	movw r3, #3
	movt r3, #64515
	and r12, r3, r2, ror #6
	ldr r2, [r0, #12]
	movw r3, #1020
	and r2, r3, r2, ror #22
	eor r12, r12, r2
	ldr r2, [r0, #12]
	movw r3, #64512
	and r2, r3, r2, ror #6
	eor r12, r12, r2
	ldr r2, [r0, #0]
	movw r3, #0
	movt r3, #1020
	and r2, r3, r2, ror #22
	eor r12, r12, r2
	str r12, [r1, #40]
	ldr r2, [r0, #4]
	movw r3, #3
	movt r3, #64515
	and r12, r3, r2, ror #6
	ldr r2, [r0, #0]
	movw r3, #1020
	and r2, r3, r2, ror #22
	eor r12, r12, r2
	ldr r2, [r0, #0]
	movw r3, #64512
	and r2, r3, r2, ror #6
	eor r12, r12, r2
	ldr r2, [r0, #4]
	movw r3, #0
	movt r3, #1020
	and r2, r3, r2, ror #22
	eor r12, r12, r2
	str r12, [r1, #44]
	ldr r2, [r0, #8]
	movw r3, #63495
	movt r3, #63488
	and r12, r3, r2, ror #29
	ldr r2, [r0, #8]
	movw r3, #2040
	and r2, r3, r2, ror #13
	eor r12, r12, r2
	ldr r2, [r0, #12]
	movw r3, #0
	movt r3, #7
	and r2, r3, r2, ror #29
	eor r12, r12, r2
	ldr r2, [r0, #12]
	movw r3, #0
	movt r3, #2040
	and r2, r3, r2, ror #13
	eor r12, r12, r2
	str r12, [r1, #48]
	ldr r2, [r0, #12]
	movw r3, #63495
	movt r3, #63488
	and r12, r3, r2, ror #29
	ldr r2, [r0, #12]
	movw r3, #2040
	and r2, r3, r2, ror #13
	eor r12, r12, r2
	ldr r2, [r0, #0]
	movw r3, #0
	movt r3, #7
	and r2, r3, r2, ror #29
	eor r12, r12, r2
	ldr r2, [r0, #0]
	movw r3, #0
	movt r3, #2040
	and r2, r3, r2, ror #13
	eor r12, r12, r2
	str r12, [r1, #52]
	ldr r2, [r0, #0]
	movw r3, #63495
	movt r3, #63488
	and r12, r3, r2, ror #29
	ldr r2, [r0, #0]
	movw r3, #2040
	and r2, r3, r2, ror #13
	eor r12, r12, r2
	ldr r2, [r0, #4]
	movw r3, #0
	movt r3, #7
	and r2, r3, r2, ror #29
	eor r12, r12, r2
	ldr r2, [r0, #4]
	movw r3, #0
	movt r3, #2040
	and r2, r3, r2, ror #13
	eor r12, r12, r2
	str r12, [r1, #56]
	ldr r2, [r0, #4]
	movw r3, #63495
	movt r3, #63488
	and r12, r3, r2, ror #29
	ldr r2, [r0, #4]
	movw r3, #2040
	and r2, r3, r2, ror #13
	eor r12, r12, r2
	ldr r2, [r0, #8]
	movw r3, #0
	movt r3, #7
	and r2, r3, r2, ror #29
	eor r12, r12, r2
	ldr r2, [r0, #8]
	movw r3, #0
	movt r3, #2040
	and r2, r3, r2, ror #13
	eor r12, r12, r2
	str r12, [r1, #60]
	ldr r2, [r0, #12]
	movw r3, #61455
	movt r3, #61440
	and r12, r3, r2, ror #20
	ldr r2, [r0, #12]
	movw r3, #4080
	movt r3, #4080
	and r2, r3, r2, ror #4
	eor r12, r12, r2
	ldr r2, [r0, #0]
	movw r3, #0
	movt r3, #15
	and r2, r3, r2, ror #20
	eor r12, r12, r2
	str r12, [r1, #64]
	ldr r2, [r0, #0]
	movw r3, #61455
	movt r3, #61440
	and r12, r3, r2, ror #20
	ldr r2, [r0, #0]
	movw r3, #4080
	movt r3, #4080
	and r2, r3, r2, ror #4
	eor r12, r12, r2
	ldr r2, [r0, #4]
	movw r3, #0
	movt r3, #15
	and r2, r3, r2, ror #20
	eor r12, r12, r2
	str r12, [r1, #68]
	ldr r2, [r0, #4]
	movw r3, #61455
	movt r3, #61440
	and r12, r3, r2, ror #20
	ldr r2, [r0, #4]
	movw r3, #4080
	movt r3, #4080
	and r2, r3, r2, ror #4
	eor r12, r12, r2
	ldr r2, [r0, #8]
	movw r3, #0
	movt r3, #15
	and r2, r3, r2, ror #20
	eor r12, r12, r2
	str r12, [r1, #72]
	ldr r2, [r0, #8]
	movw r3, #61455
	movt r3, #61440
	and r12, r3, r2, ror #20
	ldr r2, [r0, #8]
	movw r3, #4080
	movt r3, #4080
	and r2, r3, r2, ror #4
	eor r12, r12, r2
	ldr r2, [r0, #12]
	movw r3, #0
	movt r3, #15
	and r2, r3, r2, ror #20
	eor r12, r12, r2
	str r12, [r1, #76]
	ldr r2, [r0, #0]
	movw r3, #31
	movt r3, #57375
	and r12, r3, r2, ror #11
	ldr r2, [r0, #0]
	movw r3, #8160
	movt r3, #8160
	and r2, r3, r2, ror #27
	eor r12, r12, r2
	ldr r2, [r0, #12]
	movw r3, #57344
	and r2, r3, r2, ror #11
	eor r12, r12, r2
	str r12, [r1, #80]
	ldr r2, [r0, #4]
	movw r3, #31
	movt r3, #57375
	and r12, r3, r2, ror #11
	ldr r2, [r0, #4]
	movw r3, #8160
	movt r3, #8160
	and r2, r3, r2, ror #27
	eor r12, r12, r2
	ldr r2, [r0, #0]
	movw r3, #57344
	and r2, r3, r2, ror #11
	eor r12, r12, r2
	str r12, [r1, #84]
	ldr r2, [r0, #8]
	movw r3, #31
	movt r3, #57375
	and r12, r3, r2, ror #11
	ldr r2, [r0, #8]
	movw r3, #8160
	movt r3, #8160
	and r2, r3, r2, ror #27
	eor r12, r12, r2
	ldr r2, [r0, #4]
	movw r3, #57344
	and r2, r3, r2, ror #11
	eor r12, r12, r2
	str r12, [r1, #88]
	ldr r2, [r0, #12]
	movw r3, #31
	movt r3, #57375
	and r12, r3, r2, ror #11
	ldr r2, [r0, #12]
	movw r3, #8160
	movt r3, #8160
	and r2, r3, r2, ror #27
	eor r12, r12, r2
	ldr r2, [r0, #8]
	movw r3, #57344
	and r2, r3, r2, ror #11
	eor r12, r12, r2
	str r12, [r1, #92]
	ldr r2, [r0, #4]
	movw r3, #63
	movt r3, #49215
	and r12, r3, r2, ror #2
	ldr r2, [r0, #0]
	movw r3, #16320
	and r2, r3, r2, ror #18
	eor r12, r12, r2
	ldr r2, [r0, #0]
	movw r3, #49152
	and r2, r3, r2, ror #2
	eor r12, r12, r2
	ldr r2, [r0, #4]
	movw r3, #0
	movt r3, #16320
	and r2, r3, r2, ror #18
	eor r12, r12, r2
	str r12, [r1, #96]
	ldr r2, [r0, #8]
	movw r3, #63
	movt r3, #49215
	and r12, r3, r2, ror #2
	ldr r2, [r0, #4]
	movw r3, #16320
	and r2, r3, r2, ror #18
	eor r12, r12, r2
	ldr r2, [r0, #4]
	movw r3, #49152
	and r2, r3, r2, ror #2
	eor r12, r12, r2
	ldr r2, [r0, #8]
	movw r3, #0
	movt r3, #16320
	and r2, r3, r2, ror #18
	eor r12, r12, r2
	str r12, [r1, #100]
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_idea_invert_key:
	sub sp, sp, #24
	add r2, sp, #0
	str r4, [r2, #0]
	str r5, [r2, #4]
	str r6, [r2, #8]
	str r7, [r2, #12]
	str r8, [r2, #16]
	str r9, [r2, #20]
	movw r12, #65535
	ldr r4, [r0, #96]
	mov r5, r4
	mov r6, #15
20:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 20b
	mov r3, r5
	mov r7, r3
	ldr r3, [r0, #98]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	orr r7, r7, r3, lsl #16
	str r7, [r1, #0]
	ldr r3, [r0, #100]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	mov r7, r3
	ldr r4, [r0, #100]
	lsr r4, r4, #16
	mov r5, r4
	mov r6, #15
21:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 21b
	mov r3, r5
	orr r7, r7, r3, lsl #16
	str r7, [r1, #4]
	ldr r3, [r0, #92]
	and r3, r3, r12
	mov r7, r3
	ldr r3, [r0, #94]
	and r3, r3, r12
	orr r7, r7, r3, lsl #16
	str r7, [r1, #8]
	ldr r4, [r0, #84]
	mov r5, r4
	mov r6, #15
22:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 22b
	mov r3, r5
	mov r7, r3
	ldr r3, [r0, #88]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	orr r7, r7, r3, lsl #16
	str r7, [r1, #12]
	ldr r3, [r0, #86]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	mov r7, r3
	ldr r4, [r0, #90]
	mov r5, r4
	mov r6, #15
23:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 23b
	mov r3, r5
	orr r7, r7, r3, lsl #16
	str r7, [r1, #16]
	ldr r3, [r0, #80]
	and r3, r3, r12
	mov r7, r3
	ldr r3, [r0, #82]
	and r3, r3, r12
	orr r7, r7, r3, lsl #16
	str r7, [r1, #20]
	ldr r4, [r0, #72]
	mov r5, r4
	mov r6, #15
24:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 24b
	mov r3, r5
	mov r7, r3
	ldr r3, [r0, #76]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	orr r7, r7, r3, lsl #16
	str r7, [r1, #24]
	ldr r3, [r0, #74]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	mov r7, r3
	ldr r4, [r0, #78]
	mov r5, r4
	mov r6, #15
25:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 25b
	mov r3, r5
	orr r7, r7, r3, lsl #16
	str r7, [r1, #28]
	ldr r3, [r0, #68]
	and r3, r3, r12
	mov r7, r3
	ldr r3, [r0, #70]
	and r3, r3, r12
	orr r7, r7, r3, lsl #16
	str r7, [r1, #32]
	ldr r4, [r0, #60]
	mov r5, r4
	mov r6, #15
26:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 26b
	mov r3, r5
	mov r7, r3
	ldr r3, [r0, #64]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	orr r7, r7, r3, lsl #16
	str r7, [r1, #36]
	ldr r3, [r0, #62]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	mov r7, r3
	ldr r4, [r0, #66]
	mov r5, r4
	mov r6, #15
27:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 27b
	mov r3, r5
	orr r7, r7, r3, lsl #16
	str r7, [r1, #40]
	ldr r3, [r0, #56]
	and r3, r3, r12
	mov r7, r3
	ldr r3, [r0, #58]
	and r3, r3, r12
	orr r7, r7, r3, lsl #16
	str r7, [r1, #44]
	ldr r4, [r0, #48]
	mov r5, r4
	mov r6, #15
28:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 28b
	mov r3, r5
	mov r7, r3
	ldr r3, [r0, #52]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	orr r7, r7, r3, lsl #16
	str r7, [r1, #48]
	ldr r3, [r0, #50]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	mov r7, r3
	ldr r4, [r0, #54]
	mov r5, r4
	mov r6, #15
29:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 29b
	mov r3, r5
	orr r7, r7, r3, lsl #16
	str r7, [r1, #52]
	ldr r3, [r0, #44]
	and r3, r3, r12
	mov r7, r3
	ldr r3, [r0, #46]
	and r3, r3, r12
	orr r7, r7, r3, lsl #16
	str r7, [r1, #56]
	ldr r4, [r0, #36]
	mov r5, r4
	mov r6, #15
210:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 210b
	mov r3, r5
	mov r7, r3
	ldr r3, [r0, #40]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	orr r7, r7, r3, lsl #16
	str r7, [r1, #60]
	ldr r3, [r0, #38]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	mov r7, r3
	ldr r4, [r0, #42]
	mov r5, r4
	mov r6, #15
211:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 211b
	mov r3, r5
	orr r7, r7, r3, lsl #16
	str r7, [r1, #64]
	ldr r3, [r0, #32]
	and r3, r3, r12
	mov r7, r3
	ldr r3, [r0, #34]
	and r3, r3, r12
	orr r7, r7, r3, lsl #16
	str r7, [r1, #68]
	ldr r4, [r0, #24]
	mov r5, r4
	mov r6, #15
212:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 212b
	mov r3, r5
	mov r7, r3
	ldr r3, [r0, #28]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	orr r7, r7, r3, lsl #16
	str r7, [r1, #72]
	ldr r3, [r0, #26]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	mov r7, r3
	ldr r4, [r0, #30]
	mov r5, r4
	mov r6, #15
213:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 213b
	mov r3, r5
	orr r7, r7, r3, lsl #16
	str r7, [r1, #76]
	ldr r3, [r0, #20]
	and r3, r3, r12
	mov r7, r3
	ldr r3, [r0, #22]
	and r3, r3, r12
	orr r7, r7, r3, lsl #16
	str r7, [r1, #80]
	ldr r4, [r0, #12]
	mov r5, r4
	mov r6, #15
214:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 214b
	mov r3, r5
	mov r7, r3
	ldr r3, [r0, #16]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	orr r7, r7, r3, lsl #16
	str r7, [r1, #84]
	ldr r3, [r0, #14]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	mov r7, r3
	ldr r4, [r0, #18]
	mov r5, r4
	mov r6, #15
215:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 215b
	mov r3, r5
	orr r7, r7, r3, lsl #16
	str r7, [r1, #88]
	ldr r3, [r0, #8]
	and r3, r3, r12
	mov r7, r3
	ldr r3, [r0, #10]
	and r3, r3, r12
	orr r7, r7, r3, lsl #16
	str r7, [r1, #92]
	ldr r4, [r0, #0]
	mov r5, r4
	mov r6, #15
216:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 216b
	mov r3, r5
	mov r7, r3
	ldr r3, [r0, #2]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	orr r7, r7, r3, lsl #16
	str r7, [r1, #96]
	ldr r3, [r0, #4]
	mov r9, #0
	sub r3, r9, r3
	and r3, r3, r12
	mov r7, r3
	ldr r4, [r0, #6]
	mov r5, r4
	mov r6, #15
217:
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r5, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	sub r8, r5, #1
	and r8, r8, r12
	add r8, r8, #1
	sub r9, r4, #1
	and r9, r9, r12
	add r9, r9, #1
	mul r8, r8, r9
	sub r8, r8, #1
	and r9, r8, r12
	add r9, r9, #1
	sub r9, r9, r8, lsr #16
	add r9, r9, r9, lsr #31
	and r5, r9, r12
	subs r6, r6, #1
	bne 217b
	mov r3, r5
	orr r7, r7, r3, lsl #16
	str r7, [r1, #100]
	ldr r4, [r2, #0]
	ldr r5, [r2, #4]
	ldr r6, [r2, #8]
	ldr r7, [r2, #12]
	ldr r8, [r2, #16]
	ldr r9, [r2, #20]
	add sp, sp, #24
	sub sp, sp, #24
	add r12, sp, #0
	mov r2, #0
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	add sp, sp, #24
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_idea_ecb:
	push {r4, lr}
	mov r4, lr
	bl {vg_idea_ecb_entry}
	mov lr, r4
	ldr r4, [sp], #8
	sub sp, sp, #40
	add r12, sp, #0
	mov r2, #0
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	str r2, [r12, #32]
	str r2, [r12, #36]
	add sp, sp, #40
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6
