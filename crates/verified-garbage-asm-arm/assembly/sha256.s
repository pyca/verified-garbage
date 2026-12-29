// The functions of `src/sha256.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha224_init:
	movw r12, #40664
	movt r12, #49413
	str r12, [r0, #0]
	movw r12, #54535
	movt r12, #13948
	str r12, [r0, #4]
	movw r12, #56599
	movt r12, #12400
	str r12, [r0, #8]
	movw r12, #22841
	movt r12, #63246
	str r12, [r0, #12]
	movw r12, #2865
	movt r12, #65472
	str r12, [r0, #16]
	movw r12, #5393
	movt r12, #26712
	str r12, [r0, #20]
	movw r12, #36775
	movt r12, #25849
	str r12, [r0, #24]
	movw r12, #20388
	movt r12, #48890
	str r12, [r0, #28]
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_sha224_finalize:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #12]
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #8]
	ldr lr, [sp, #176]
	str lr, [r12, #0]
	add lr, sp, #12
	str lr, [r12, #4]
	ldr lr, [sp, #8]
	ldr r12, [sp, #4]
	str r4, [r12, #112]
	str r5, [r12, #116]
	str r6, [r12, #120]
	str r7, [r12, #124]
	str r8, [r12, #128]
	str r9, [r12, #132]
	str r10, [r12, #136]
	str r11, [r12, #140]
	str lr, [r12, #144]
	mov r4, r2
	mov r5, r3
	mov r3, r12
	ldr r6, [sp, #0]
	and r7, r4, #63
	mov r12, #128
	add r1, r0, r7
	strb r12, [r1, #32]
	add r7, r7, #1
	add r8, r7, #7
	lsr r8, r8, #6
20:
	mov r9, #64
	cmp r8, #0
	beq 21f
	b 22f
21:
	mov r9, #56
22:
	mov r12, #0
	subs r9, r9, r7
	beq 23f
24:
	add r1, r0, r7
	strb r12, [r1, #32]
	add r7, r7, #1
	subs r9, r9, #1
	bne 24b
23:
	cmp r8, #0
	beq 25f
	b 26f
25:
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #88]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #92]
26:
	add r1, r0, #32
	mov r2, #1
	bl {vg_sha256_compress}
	mov r7, #0
	subs r8, r8, #1
	beq 20b
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r4, [r3, #112]
	ldr r5, [r3, #116]
	ldr r6, [r3, #120]
	ldr r7, [r3, #124]
	ldr r8, [r3, #128]
	ldr r9, [r3, #132]
	ldr r10, [r3, #136]
	ldr r11, [r3, #140]
	ldr lr, [r3, #144]
	add sp, sp, #176
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #5
27:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 27b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #176
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_sha224_digest:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #328
	ldr r12, [sp]
	mov r12, #0
	add r3, sp, #0
	mov r12, r3
	str r4, [r12, #160]
	str r5, [r12, #164]
	str r6, [r12, #168]
	str r7, [r12, #172]
	str r8, [r12, #176]
	str r9, [r12, #180]
	str r11, [r12, #184]
	str lr, [r12, #188]
	str r10, [r12, #192]
	mov r10, r12
	mov r8, r0
	mov r9, r1
	mov r5, r2
	movw r12, #196
	add r4, r10, r12
	mov r0, r4
	bl {vg_sha224_init_core}
	mov r0, r4
	mov r1, r8
	mov r7, r9
	mov r2, #0
	mov r3, #0
	push {r1, r7, r10, r12}
	bl {vg_sha256_update_scratch}
	ldr r1, [sp], #16
	mov r0, r4
	mov r2, r9
	mov r3, #0
	movw r12, #292
	add r1, r10, r12
	mov r12, r10
	push {r1, r12}
	bl {vg_sha256_finalize_scratch}
	ldr r1, [sp], #8
	mov r8, #0
	movw r9, #28
20:
	add r2, r10, r8
	ldrb r12, [r2, #292]
	add r2, r5, r8
	strb r12, [r2, #0]
	add r8, r8, #1
	subs r9, r9, #1
	bne 20b
	ldr r4, [r10, #160]
	ldr r5, [r10, #164]
	ldr r6, [r10, #168]
	ldr r7, [r10, #172]
	ldr r8, [r10, #176]
	ldr r9, [r10, #180]
	ldr r11, [r10, #184]
	ldr lr, [r10, #188]
	ldr r10, [r10, #192]
	add sp, sp, #328
	sub sp, sp, #344
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #10
21:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 21b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	add sp, sp, #344
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_sha256_init:
	movw r12, #58983
	movt r12, #27145
	str r12, [r0, #0]
	movw r12, #44677
	movt r12, #47975
	str r12, [r0, #4]
	movw r12, #62322
	movt r12, #15470
	str r12, [r0, #8]
	movw r12, #62778
	movt r12, #42319
	str r12, [r0, #12]
	movw r12, #21119
	movt r12, #20750
	str r12, [r0, #16]
	movw r12, #26764
	movt r12, #39685
	str r12, [r0, #20]
	movw r12, #55723
	movt r12, #8067
	str r12, [r0, #24]
	movw r12, #52505
	movt r12, #23520
	str r12, [r0, #28]
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_sha256_update:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #20]
	str lr, [r12, #4]
	ldr lr, [sp, #12]
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #12]
	ldr lr, [sp, #176]
	str lr, [r12, #0]
	ldr lr, [sp, #180]
	str lr, [r12, #4]
	add lr, sp, #16
	str lr, [r12, #8]
	ldr lr, [sp, #12]
	ldr r12, [sp, #8]
	str r4, [r12, #112]
	str r5, [r12, #116]
	str r6, [r12, #120]
	str r7, [r12, #124]
	str r8, [r12, #128]
	str r9, [r12, #132]
	str r10, [r12, #136]
	str r11, [r12, #140]
	str lr, [r12, #144]
	mov r3, r12
	and r4, r2, #63
	ldr r5, [sp, #0]
	ldr r6, [sp, #4]
	cmp r6, #0
	beq 20f
21:
	mov r7, #0
	cmp r4, #0
	beq 22f
	mov r8, #64
	sub r8, r8, r4
	lsr r12, r6, #6
	cmp r12, #0
	beq 24f
	b 25f
24:
	add r12, r6, r4
	lsr r12, r12, #6
	cmp r12, #0
	beq 26f
	b 27f
26:
	mov r8, r6
27:
25:
	sub r6, r6, r8
28:
	ldrb r12, [r5, #0]
	add r1, r0, r4
	strb r12, [r1, #32]
	add r5, r5, #1
	add r4, r4, #1
	subs r8, r8, #1
	bne 28b
	cmp r4, #64
	beq 29f
	b 210f
29:
	add r1, r0, #32
	mov r4, #0
	mov r7, #1
210:
	b 23f
22:
	lsr r12, r6, #6
	cmp r12, #0
	beq 211f
	mov r1, r5
	lsr r7, r6, #6
	lsl r12, r7, #6
	add r5, r5, r12
	sub r6, r6, r12
	b 212f
211:
	mov r8, #64
	sub r8, r8, r4
	lsr r12, r6, #6
	cmp r12, #0
	beq 213f
	b 214f
213:
	add r12, r6, r4
	lsr r12, r12, #6
	cmp r12, #0
	beq 215f
	b 216f
215:
	mov r8, r6
216:
214:
	sub r6, r6, r8
217:
	ldrb r12, [r5, #0]
	add r1, r0, r4
	strb r12, [r1, #32]
	add r5, r5, #1
	add r4, r4, #1
	subs r8, r8, #1
	bne 217b
	cmp r4, #64
	beq 218f
	b 219f
218:
	add r1, r0, #32
	mov r4, #0
	mov r7, #1
219:
212:
23:
	cmp r7, #0
	beq 220f
	mov r2, r7
	bl {vg_sha256_compress}
220:
	cmp r6, #0
	bne 21b
20:
	ldr r4, [r3, #112]
	ldr r5, [r3, #116]
	ldr r6, [r3, #120]
	ldr r7, [r3, #124]
	ldr r8, [r3, #128]
	ldr r9, [r3, #132]
	ldr r10, [r3, #136]
	ldr r11, [r3, #140]
	ldr lr, [r3, #144]
	add sp, sp, #176
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #5
221:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 221b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #176
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_sha256_finalize:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #12]
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #8]
	ldr lr, [sp, #176]
	str lr, [r12, #0]
	add lr, sp, #12
	str lr, [r12, #4]
	ldr lr, [sp, #8]
	ldr r12, [sp, #4]
	str r4, [r12, #112]
	str r5, [r12, #116]
	str r6, [r12, #120]
	str r7, [r12, #124]
	str r8, [r12, #128]
	str r9, [r12, #132]
	str r10, [r12, #136]
	str r11, [r12, #140]
	str lr, [r12, #144]
	mov r4, r2
	mov r5, r3
	mov r3, r12
	ldr r6, [sp, #0]
	and r7, r4, #63
	mov r12, #128
	add r1, r0, r7
	strb r12, [r1, #32]
	add r7, r7, #1
	add r8, r7, #7
	lsr r8, r8, #6
20:
	mov r9, #64
	cmp r8, #0
	beq 21f
	b 22f
21:
	mov r9, #56
22:
	mov r12, #0
	subs r9, r9, r7
	beq 23f
24:
	add r1, r0, r7
	strb r12, [r1, #32]
	add r7, r7, #1
	subs r9, r9, #1
	bne 24b
23:
	cmp r8, #0
	beq 25f
	b 26f
25:
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #88]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #92]
26:
	add r1, r0, #32
	mov r2, #1
	bl {vg_sha256_compress}
	mov r7, #0
	subs r8, r8, #1
	beq 20b
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	ldr r4, [r3, #112]
	ldr r5, [r3, #116]
	ldr r6, [r3, #120]
	ldr r7, [r3, #124]
	ldr r8, [r3, #128]
	ldr r9, [r3, #132]
	ldr r10, [r3, #136]
	ldr r11, [r3, #140]
	ldr lr, [r3, #144]
	add sp, sp, #176
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #5
27:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 27b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #176
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_sha256_digest:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #328
	ldr r12, [sp]
	mov r12, #0
	add r3, sp, #0
	mov r12, r3
	str r4, [r12, #160]
	str r5, [r12, #164]
	str r6, [r12, #168]
	str r7, [r12, #172]
	str r8, [r12, #176]
	str r9, [r12, #180]
	str r11, [r12, #184]
	str lr, [r12, #188]
	str r10, [r12, #192]
	mov r10, r12
	mov r8, r0
	mov r9, r1
	mov r5, r2
	movw r12, #196
	add r4, r10, r12
	mov r0, r4
	bl {vg_sha256_init_core}
	mov r0, r4
	mov r1, r8
	mov r7, r9
	mov r2, #0
	mov r3, #0
	push {r1, r7, r10, r12}
	bl {vg_sha256_update_scratch}
	ldr r1, [sp], #16
	mov r0, r4
	mov r2, r9
	mov r3, #0
	movw r12, #292
	add r1, r10, r12
	mov r12, r10
	push {r1, r12}
	bl {vg_sha256_finalize_scratch}
	ldr r1, [sp], #8
	mov r8, #0
	movw r9, #32
20:
	add r2, r10, r8
	ldrb r12, [r2, #292]
	add r2, r5, r8
	strb r12, [r2, #0]
	add r8, r8, #1
	subs r9, r9, #1
	bne 20b
	ldr r4, [r10, #160]
	ldr r5, [r10, #164]
	ldr r6, [r10, #168]
	ldr r7, [r10, #172]
	ldr r8, [r10, #176]
	ldr r9, [r10, #180]
	ldr r11, [r10, #184]
	ldr lr, [r10, #188]
	ldr r10, [r10, #192]
	add sp, sp, #328
	sub sp, sp, #344
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #10
21:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 21b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	add sp, sp, #344
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6
