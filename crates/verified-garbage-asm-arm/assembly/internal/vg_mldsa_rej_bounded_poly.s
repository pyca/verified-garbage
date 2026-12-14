// The functions of `src/internal/vg_mldsa_rej_bounded_poly.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_rej_bounded_poly:
	str r4, [r3, #2012]
	str r5, [r3, #2016]
	str r6, [r3, #2020]
	str r7, [r3, #2024]
	str r8, [r3, #2028]
	str r9, [r3, #2032]
	str r10, [r3, #2036]
	str r11, [r3, #2040]
	str lr, [r3, #2044]
	mov r5, r2
	mov r6, r3
	mov r7, r1
	mov r8, r0
	mov r9, #66
	mov r0, r6
	mov r12, #0
	mov r1, #10
20:
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	str r12, [r0, #16]
	add r0, r0, #20
	subs r1, r1, #1
	bne 20b
	mov r0, r6
	mov r1, #136
	mov r2, #0
	mov r3, r8
	mov r12, r9
	add lr, r6, #200
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	mov r0, r6
	mov r1, #136
	mov r3, #31
	add lr, r6, #200
	push {lr}
	bl {vg_keccak_pad_scratch}
	ldr r12, [sp], #4
	mov r0, r6
	mov r1, #136
	mov r2, #0
	add r3, r6, #840
	mov r12, #272
	add lr, r6, #200
	push {r12, lr}
	bl {vg_keccak_squeeze_scratch}
	ldr r12, [sp], #8
	cmp r7, #2
	beq 21f
	add r0, r6, #840
	mov r2, #0
	mov r3, #272
23:
	ldrb r4, [r0, #0]
	lsl r12, r4, #28
	lsr r12, r12, #28
	sub r11, r2, #256
	lsr r11, r11, #31
	cmp r11, #0
	beq 24f
	sub r11, r12, #9
	lsr r11, r11, #31
	cmp r11, #0
	beq 25f
	mov r10, #4
	sub r10, r10, r12
	lsr r11, r10, #31
	add r10, r10, r11
	add r10, r10, r11, lsl #23
	sub r10, r10, r11, lsl #13
	add r11, r5, r2, lsl #2
	str r10, [r11, #0]
	add r2, r2, #1
25:
	lsr r12, r4, #4
	sub r11, r2, #256
	lsr r11, r11, #31
	cmp r11, #0
	beq 26f
	sub r11, r12, #9
	lsr r11, r11, #31
	cmp r11, #0
	beq 27f
	mov r10, #4
	sub r10, r10, r12
	lsr r11, r10, #31
	add r10, r10, r11
	add r10, r10, r11, lsl #23
	sub r10, r10, r11, lsl #13
	add r11, r5, r2, lsl #2
	str r10, [r11, #0]
	add r2, r2, #1
27:
26:
24:
	add r0, r0, #1
	subs r3, r3, #1
	bne 23b
	b 22f
21:
	add r0, r6, #840
	mov r2, #0
	mov r3, #272
28:
	ldrb r4, [r0, #0]
	lsl r12, r4, #28
	lsr r12, r12, #28
	sub r11, r2, #256
	lsr r11, r11, #31
	cmp r11, #0
	beq 29f
	sub r11, r12, #15
	lsr r11, r11, #31
	cmp r11, #0
	beq 210f
	sub r12, r12, #10
	lsr r11, r12, #31
	add r12, r12, r11, lsl #3
	add r12, r12, r11, lsl #1
	sub r12, r12, #5
	lsr r11, r12, #31
	add r12, r12, r11, lsl #2
	add r12, r12, r11
	mov r10, #2
	sub r10, r10, r12
	lsr r11, r10, #31
	add r10, r10, r11
	add r10, r10, r11, lsl #23
	sub r10, r10, r11, lsl #13
	add r11, r5, r2, lsl #2
	str r10, [r11, #0]
	add r2, r2, #1
210:
	lsr r12, r4, #4
	sub r11, r2, #256
	lsr r11, r11, #31
	cmp r11, #0
	beq 211f
	sub r11, r12, #15
	lsr r11, r11, #31
	cmp r11, #0
	beq 212f
	sub r12, r12, #10
	lsr r11, r12, #31
	add r12, r12, r11, lsl #3
	add r12, r12, r11, lsl #1
	sub r12, r12, #5
	lsr r11, r12, #31
	add r12, r12, r11, lsl #2
	add r12, r12, r11
	mov r10, #2
	sub r10, r10, r12
	lsr r11, r10, #31
	add r10, r10, r11
	add r10, r10, r11, lsl #23
	sub r10, r10, r11, lsl #13
	add r11, r5, r2, lsl #2
	str r10, [r11, #0]
	add r2, r2, #1
212:
211:
29:
	add r0, r0, #1
	subs r3, r3, #1
	bne 28b
22:
	cmp r2, #256
	beq 213f
	mov r0, r6
	mov r12, #0
	mov r1, #10
214:
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	str r12, [r0, #16]
	add r0, r0, #20
	subs r1, r1, #1
	bne 214b
	mov r0, r6
	mov r1, #136
	mov r2, #0
	mov r3, r8
	mov r12, r9
	add lr, r6, #200
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	mov r0, r6
	mov r1, #136
	mov r3, #31
	add lr, r6, #200
	push {lr}
	bl {vg_keccak_pad_scratch}
	ldr r12, [sp], #4
	mov r0, r6
	mov r1, #136
	mov r2, #0
	add r3, r6, #840
	mov r12, #544
	add lr, r6, #200
	push {r12, lr}
	bl {vg_keccak_squeeze_scratch}
	ldr r12, [sp], #8
	cmp r7, #2
	beq 215f
	add r0, r6, #840
	mov r2, #0
	mov r3, #544
217:
	ldrb r4, [r0, #0]
	lsl r12, r4, #28
	lsr r12, r12, #28
	sub r11, r2, #256
	lsr r11, r11, #31
	cmp r11, #0
	beq 218f
	sub r11, r12, #9
	lsr r11, r11, #31
	cmp r11, #0
	beq 219f
	mov r10, #4
	sub r10, r10, r12
	lsr r11, r10, #31
	add r10, r10, r11
	add r10, r10, r11, lsl #23
	sub r10, r10, r11, lsl #13
	add r11, r5, r2, lsl #2
	str r10, [r11, #0]
	add r2, r2, #1
219:
	lsr r12, r4, #4
	sub r11, r2, #256
	lsr r11, r11, #31
	cmp r11, #0
	beq 220f
	sub r11, r12, #9
	lsr r11, r11, #31
	cmp r11, #0
	beq 221f
	mov r10, #4
	sub r10, r10, r12
	lsr r11, r10, #31
	add r10, r10, r11
	add r10, r10, r11, lsl #23
	sub r10, r10, r11, lsl #13
	add r11, r5, r2, lsl #2
	str r10, [r11, #0]
	add r2, r2, #1
221:
220:
218:
	add r0, r0, #1
	subs r3, r3, #1
	bne 217b
	b 216f
215:
	add r0, r6, #840
	mov r2, #0
	mov r3, #544
222:
	ldrb r4, [r0, #0]
	lsl r12, r4, #28
	lsr r12, r12, #28
	sub r11, r2, #256
	lsr r11, r11, #31
	cmp r11, #0
	beq 223f
	sub r11, r12, #15
	lsr r11, r11, #31
	cmp r11, #0
	beq 224f
	sub r12, r12, #10
	lsr r11, r12, #31
	add r12, r12, r11, lsl #3
	add r12, r12, r11, lsl #1
	sub r12, r12, #5
	lsr r11, r12, #31
	add r12, r12, r11, lsl #2
	add r12, r12, r11
	mov r10, #2
	sub r10, r10, r12
	lsr r11, r10, #31
	add r10, r10, r11
	add r10, r10, r11, lsl #23
	sub r10, r10, r11, lsl #13
	add r11, r5, r2, lsl #2
	str r10, [r11, #0]
	add r2, r2, #1
224:
	lsr r12, r4, #4
	sub r11, r2, #256
	lsr r11, r11, #31
	cmp r11, #0
	beq 225f
	sub r11, r12, #15
	lsr r11, r11, #31
	cmp r11, #0
	beq 226f
	sub r12, r12, #10
	lsr r11, r12, #31
	add r12, r12, r11, lsl #3
	add r12, r12, r11, lsl #1
	sub r12, r12, #5
	lsr r11, r12, #31
	add r12, r12, r11, lsl #2
	add r12, r12, r11
	mov r10, #2
	sub r10, r10, r12
	lsr r11, r10, #31
	add r10, r10, r11
	add r10, r10, r11, lsl #23
	sub r10, r10, r11, lsl #13
	add r11, r5, r2, lsl #2
	str r10, [r11, #0]
	add r2, r2, #1
226:
225:
223:
	add r0, r0, #1
	subs r3, r3, #1
	bne 222b
216:
	cmp r2, #256
	beq 227f
	mov r12, #0
	mov r0, r5
	mov r3, #256
228:
	str r12, [r0, #0]
	add r0, r0, #4
	subs r3, r3, #1
	bne 228b
227:
213:
	lsr r0, r2, #8
	mov r3, r6
	ldr r4, [r3, #2012]
	ldr r5, [r3, #2016]
	ldr r6, [r3, #2020]
	ldr r7, [r3, #2024]
	ldr r8, [r3, #2028]
	ldr r9, [r3, #2032]
	ldr r10, [r3, #2036]
	ldr r11, [r3, #2040]
	ldr lr, [r3, #2044]
	bx lr
	.p2align 6
