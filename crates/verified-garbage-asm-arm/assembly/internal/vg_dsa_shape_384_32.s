// The functions of `src/internal/vg_dsa_shape_384_32.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_shape_384_32:
	mov r12, r0
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
20:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 20b
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4952
	add r9, r12, r9
	mov r7, #0
21:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 21b
	movw r10, #4568
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #124]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #4568
	add r1, r12, r1
	movw r9, #640
	add r9, r12, r9
22:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 22b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4952
	add r9, r12, r9
	mov r7, #0
23:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 23b
	movw r10, #4568
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #128]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #4568
	add r1, r12, r1
	movw r9, #640
	add r9, r12, r9
24:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 24b
	sub r2, r3, #1
	and r2, r2, r11
	str r2, [r12, #8]
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4952
	add r9, r12, r9
	mov r7, #0
25:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 25b
	movw r10, #4568
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #252]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #4568
	add r1, r12, r1
	movw r9, #640
	add r9, r12, r9
26:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 26b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4952
	add r9, r12, r9
	mov r7, #0
27:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 27b
	movw r10, #4568
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #256]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #4568
	add r1, r12, r1
	movw r9, #640
	add r9, r12, r9
28:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 28b
	sub r2, r3, #1
	and r2, r2, r11
	str r2, [r12, #12]
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4952
	add r9, r12, r9
	mov r7, #0
29:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 29b
	movw r10, #4568
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #380]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #4568
	add r1, r12, r1
	movw r9, #640
	add r9, r12, r9
210:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 210b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	mov r2, r11
	str r2, [r12, #16]
	movw r10, #256
	add r10, r12, r10
	ldr r4, [r10, #0]
	str r4, [r12, #32]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
211:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 211b
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
212:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 212b
	movw r10, #696
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #16]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
213:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 213b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
214:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 214b
	movw r10, #696
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #20]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
215:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 215b
	sub r2, r3, #1
	and r2, r2, r11
	str r2, [r12, #20]
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
216:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 216b
	movw r10, #696
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #24]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
217:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 217b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
218:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 218b
	movw r10, #696
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #28]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
219:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 219b
	sub r2, r3, #1
	and r2, r2, r11
	str r2, [r12, #24]
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
220:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 220b
	movw r10, #696
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #28]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
221:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 221b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	mov r2, r11
	str r2, [r12, #28]
	movw r10, #256
	add r10, r12, r10
	ldr r2, [r10, #0]
	ldr r4, [r12, #32]
	and r2, r2, r4
	and r2, r2, #1
	mov r4, #0
	sub r4, r4, r2
	str r4, [r12, #32]
	ldr r4, [r12, #8]
	ldr r5, [r12, #20]
	and r4, r4, r5
	ldr r5, [r12, #24]
	ldr r7, [r12, #28]
	orr r5, r5, r7
	ldr r7, [r12, #20]
	orr r5, r5, r7
	ldr r7, [r12, #12]
	and r5, r5, r7
	orr r4, r4, r5
	ldr r5, [r12, #16]
	ldr r7, [r12, #28]
	and r5, r5, r7
	orr r4, r4, r5
	ldr r5, [r12, #32]
	and r4, r4, r5
	str r4, [r12, #116]
	ldr r4, [r12, #20]
	and r4, r4, #20
	ldr r2, [r12, #24]
	and r2, r2, #28
	orr r2, r2, r4
	ldr r4, [r12, #28]
	and r4, r4, #32
	orr r2, r2, r4
	ldr r7, [r12, #108]
	movw r6, #65535
	mov r3, #1
	mov r5, r2
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	sub r3, r3, #1
	eor r7, r7, r2
	and r7, r7, r3
	eor r2, r2, r7
	str r2, [r12, #112]
	bx lr
	.p2align 6
