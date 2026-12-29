// The functions of `src/aes_gcm_siv.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_siv_seal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	ldr lr, [sp, #28]
	str lr, [r12, #4]
	ldr lr, [sp, #32]
	str lr, [r12, #8]
	ldr lr, [sp, #36]
	str lr, [r12, #12]
	ldr lr, [sp, #20]
	sub sp, sp, #3792
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #20]
	ldr lr, [sp, #3792]
	str lr, [r12, #0]
	ldr lr, [sp, #3796]
	str lr, [r12, #4]
	ldr lr, [sp, #3800]
	str lr, [r12, #8]
	ldr lr, [sp, #3804]
	str lr, [r12, #12]
	add lr, sp, #24
	str lr, [r12, #16]
	ldr lr, [sp, #20]
	ldr r12, [sp, #16]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str lr, [r12, #160]
	mov r7, r12
	mov r10, r2
	mov r6, r0
	mov r8, r1
	mov r9, r3
	mov r4, #0
20:
	ldr r0, [r10, #0]
	ldr r1, [r10, #4]
	ldr r2, [r10, #8]
	str r4, [r7, #112]
	str r0, [r7, #116]
	str r1, [r7, #120]
	str r2, [r7, #124]
	mov r0, #0
	str r0, [r7, #176]
	str r0, [r7, #180]
	str r0, [r7, #184]
	str r0, [r7, #188]
	mov r0, r6
	mov r1, r8
	add r2, r7, #112
	add r3, r7, #176
	mov r12, #1
	add lr, r7, #1712
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	ldr r0, [r7, #176]
	ldr r1, [r7, #180]
	add r2, r7, r4, lsl #3
	str r0, [r2, #16]
	str r1, [r2, #20]
	add r4, r4, #1
	lsr r12, r8, #1
	sub r12, r12, #1
	subs r12, r12, r4
	bne 20b
	add r0, r7, #32
	sub r1, r8, #6
	lsl r1, r1, #2
	add r2, r7, #192
	add r3, r7, #1712
	bl {vg_aes_expand_key_scratch}
	ldr r0, [r7, #16]
	ldr r1, [r7, #20]
	ldr r2, [r7, #24]
	ldr r3, [r7, #28]
	and r12, r0, #1
	mov lr, #0
	sub r12, lr, r12
	lsr r0, r0, #1
	orr r0, r0, r1, lsl #31
	lsr r1, r1, #1
	orr r1, r1, r2, lsl #31
	lsr r2, r2, #1
	orr r2, r2, r3, lsl #31
	lsr r3, r3, #1
	and r12, r12, #3774873600
	eor r3, r3, r12
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	str r3, [r7, #64]
	str r2, [r7, #68]
	str r1, [r7, #72]
	str r0, [r7, #76]
	mov r0, #0
	str r0, [r7, #80]
	str r0, [r7, #84]
	str r0, [r7, #88]
	str r0, [r7, #92]
	mov r4, r9
	ldr r5, [sp, #0]
	lsr r12, r5, #4
	cmp r12, #0
	beq 21f
22:
	lsr r6, r5, #10
	cmp r6, #0
	beq 23f
	mov r6, #64
	b 24f
23:
	lsr r6, r5, #4
24:
	add r2, r7, #432
	mov r3, r6
25:
	ldr r0, [r4, #12]
	ldr r1, [r4, #8]
	ldr r12, [r4, #4]
	ldr lr, [r4, #0]
	rev r0, r0
	rev r1, r1
	rev r12, r12
	rev lr, lr
	str r0, [r2, #0]
	str r1, [r2, #4]
	str r12, [r2, #8]
	str lr, [r2, #12]
	add r4, r4, #16
	add r2, r2, #16
	subs r3, r3, #1
	bne 25b
	sub r5, r5, r6, lsl #4
	add r0, r7, #64
	add r1, r7, #80
	add r2, r7, #432
	mov r3, r6
	add r12, r7, #1456
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	lsr r12, r5, #4
	cmp r12, #0
	bne 22b
21:
	cmp r5, #0
	beq 26f
	mov r0, #0
	str r0, [r7, #176]
	str r0, [r7, #180]
	str r0, [r7, #184]
	str r0, [r7, #188]
	mov r1, r4
	add r2, r7, #176
	mov r3, r5
27:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 27b
	add r4, r7, #176
	mov r5, #16
	lsr r6, r5, #10
	cmp r6, #0
	beq 28f
	mov r6, #64
	b 29f
28:
	lsr r6, r5, #4
29:
	add r2, r7, #432
	mov r3, r6
210:
	ldr r0, [r4, #12]
	ldr r1, [r4, #8]
	ldr r12, [r4, #4]
	ldr lr, [r4, #0]
	rev r0, r0
	rev r1, r1
	rev r12, r12
	rev lr, lr
	str r0, [r2, #0]
	str r1, [r2, #4]
	str r12, [r2, #8]
	str lr, [r2, #12]
	add r4, r4, #16
	add r2, r2, #16
	subs r3, r3, #1
	bne 210b
	sub r5, r5, r6, lsl #4
	add r0, r7, #64
	add r1, r7, #80
	add r2, r7, #432
	mov r3, r6
	add r12, r7, #1456
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	lsr r12, r5, #4
	cmp r12, #0
26:
	ldr r4, [sp, #4]
	ldr r5, [sp, #8]
	lsr r12, r5, #4
	cmp r12, #0
	beq 211f
212:
	lsr r6, r5, #10
	cmp r6, #0
	beq 213f
	mov r6, #64
	b 214f
213:
	lsr r6, r5, #4
214:
	add r2, r7, #432
	mov r3, r6
215:
	ldr r0, [r4, #12]
	ldr r1, [r4, #8]
	ldr r12, [r4, #4]
	ldr lr, [r4, #0]
	rev r0, r0
	rev r1, r1
	rev r12, r12
	rev lr, lr
	str r0, [r2, #0]
	str r1, [r2, #4]
	str r12, [r2, #8]
	str lr, [r2, #12]
	add r4, r4, #16
	add r2, r2, #16
	subs r3, r3, #1
	bne 215b
	sub r5, r5, r6, lsl #4
	add r0, r7, #64
	add r1, r7, #80
	add r2, r7, #432
	mov r3, r6
	add r12, r7, #1456
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	lsr r12, r5, #4
	cmp r12, #0
	bne 212b
211:
	cmp r5, #0
	beq 216f
	mov r0, #0
	str r0, [r7, #176]
	str r0, [r7, #180]
	str r0, [r7, #184]
	str r0, [r7, #188]
	mov r1, r4
	add r2, r7, #176
	mov r3, r5
217:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 217b
	add r4, r7, #176
	mov r5, #16
	lsr r6, r5, #10
	cmp r6, #0
	beq 218f
	mov r6, #64
	b 219f
218:
	lsr r6, r5, #4
219:
	add r2, r7, #432
	mov r3, r6
220:
	ldr r0, [r4, #12]
	ldr r1, [r4, #8]
	ldr r12, [r4, #4]
	ldr lr, [r4, #0]
	rev r0, r0
	rev r1, r1
	rev r12, r12
	rev lr, lr
	str r0, [r2, #0]
	str r1, [r2, #4]
	str r12, [r2, #8]
	str lr, [r2, #12]
	add r4, r4, #16
	add r2, r2, #16
	subs r3, r3, #1
	bne 220b
	sub r5, r5, r6, lsl #4
	add r0, r7, #64
	add r1, r7, #80
	add r2, r7, #432
	mov r3, r6
	add r12, r7, #1456
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	lsr r12, r5, #4
	cmp r12, #0
216:
	ldr r0, [sp, #0]
	ldr r2, [sp, #8]
	lsl r1, r0, #3
	str r1, [r7, #176]
	lsr r1, r0, #29
	str r1, [r7, #180]
	lsl r1, r2, #3
	str r1, [r7, #184]
	lsr r1, r2, #29
	str r1, [r7, #188]
	add r4, r7, #176
	mov r5, #16
	lsr r6, r5, #10
	cmp r6, #0
	beq 221f
	mov r6, #64
	b 222f
221:
	lsr r6, r5, #4
222:
	add r2, r7, #432
	mov r3, r6
223:
	ldr r0, [r4, #12]
	ldr r1, [r4, #8]
	ldr r12, [r4, #4]
	ldr lr, [r4, #0]
	rev r0, r0
	rev r1, r1
	rev r12, r12
	rev lr, lr
	str r0, [r2, #0]
	str r1, [r2, #4]
	str r12, [r2, #8]
	str lr, [r2, #12]
	add r4, r4, #16
	add r2, r2, #16
	subs r3, r3, #1
	bne 223b
	sub r5, r5, r6, lsl #4
	add r0, r7, #64
	add r1, r7, #80
	add r2, r7, #432
	mov r3, r6
	add r12, r7, #1456
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	lsr r12, r5, #4
	cmp r12, #0
	ldr r0, [r7, #92]
	ldr r1, [r7, #88]
	ldr r2, [r7, #84]
	ldr r3, [r7, #80]
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	ldr r12, [r10, #0]
	eor r0, r0, r12
	ldr r12, [r10, #4]
	eor r1, r1, r12
	ldr r12, [r10, #8]
	eor r2, r2, r12
	lsl r3, r3, #1
	lsr r3, r3, #1
	str r0, [r7, #96]
	str r1, [r7, #100]
	str r2, [r7, #104]
	str r3, [r7, #108]
	ldr r0, [r7, #96]
	ldr r1, [r7, #100]
	ldr r2, [r7, #104]
	ldr r3, [r7, #108]
	str r0, [r7, #112]
	str r1, [r7, #116]
	str r2, [r7, #120]
	str r3, [r7, #124]
	mov r0, #0
	str r0, [r7, #0]
	str r0, [r7, #4]
	str r0, [r7, #8]
	str r0, [r7, #12]
	add r0, r7, #192
	mov r1, r8
	add r2, r7, #112
	mov r12, #1
	add lr, r7, #1712
	add r3, r7, #0
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	ldr r4, [sp, #4]
	ldr r5, [sp, #8]
	ldr r0, [r7, #0]
	ldr r1, [r7, #4]
	ldr r2, [r7, #8]
	ldr r3, [r7, #12]
	orr r3, r3, #2147483648
	str r0, [r7, #96]
	str r1, [r7, #100]
	str r2, [r7, #104]
	str r3, [r7, #108]
	lsr r12, r5, #4
	cmp r12, #0
	beq 224f
225:
	ldr r0, [r7, #96]
	ldr r1, [r7, #100]
	ldr r2, [r7, #104]
	ldr r3, [r7, #108]
	str r0, [r7, #112]
	str r1, [r7, #116]
	str r2, [r7, #120]
	str r3, [r7, #124]
	add r0, r7, #192
	mov r1, r8
	add r2, r7, #112
	mov r12, #1
	add lr, r7, #1712
	mov r3, r4
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	ldr r0, [r7, #96]
	add r0, r0, #1
	str r0, [r7, #96]
	add r4, r4, #16
	sub r5, r5, #16
	lsr r12, r5, #4
	cmp r12, #0
	bne 225b
224:
	cmp r5, #0
	beq 226f
	ldr r0, [r7, #96]
	ldr r1, [r7, #100]
	ldr r2, [r7, #104]
	ldr r3, [r7, #108]
	str r0, [r7, #112]
	str r1, [r7, #116]
	str r2, [r7, #120]
	str r3, [r7, #124]
	mov r0, #0
	str r0, [r7, #176]
	str r0, [r7, #180]
	str r0, [r7, #184]
	str r0, [r7, #188]
	add r0, r7, #192
	mov r1, r8
	add r2, r7, #112
	mov r12, #1
	add lr, r7, #1712
	add r3, r7, #176
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	add r1, r7, #176
	mov r2, r4
	mov r3, r5
227:
	ldrb r12, [r2, #0]
	ldrb r0, [r1, #0]
	eor r12, r12, r0
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 227b
226:
	ldr r1, [sp, #12]
	ldr r0, [r7, #0]
	ldr r2, [r7, #4]
	ldr r3, [r7, #8]
	ldr r12, [r7, #12]
	str r0, [r1, #0]
	str r2, [r1, #4]
	str r3, [r1, #8]
	str r12, [r1, #12]
	ldr r4, [r7, #128]
	ldr r5, [r7, #132]
	ldr r6, [r7, #136]
	ldr r8, [r7, #144]
	ldr r9, [r7, #148]
	ldr r10, [r7, #152]
	ldr lr, [r7, #160]
	ldr r7, [r7, #140]
	add sp, sp, #3792
	sub sp, sp, #3808
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #119
228:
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
	bne 228b
	add sp, sp, #3808
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #16
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_aes_gcm_siv_open:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	ldr lr, [sp, #28]
	str lr, [r12, #4]
	ldr lr, [sp, #32]
	str lr, [r12, #8]
	ldr lr, [sp, #36]
	str lr, [r12, #12]
	ldr lr, [sp, #20]
	sub sp, sp, #3792
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #20]
	ldr lr, [sp, #3792]
	str lr, [r12, #0]
	ldr lr, [sp, #3796]
	str lr, [r12, #4]
	ldr lr, [sp, #3800]
	str lr, [r12, #8]
	ldr lr, [sp, #3804]
	str lr, [r12, #12]
	add lr, sp, #24
	str lr, [r12, #16]
	ldr lr, [sp, #20]
	ldr r12, [sp, #16]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str lr, [r12, #160]
	mov r7, r12
	mov r10, r2
	mov r6, r0
	mov r8, r1
	mov r9, r3
	ldr r1, [sp, #12]
	ldr r0, [r1, #0]
	ldr r2, [r1, #4]
	ldr r3, [r1, #8]
	ldr r12, [r1, #12]
	str r0, [r7, #0]
	str r2, [r7, #4]
	str r3, [r7, #8]
	str r12, [r7, #12]
	mov r4, #0
20:
	ldr r0, [r10, #0]
	ldr r1, [r10, #4]
	ldr r2, [r10, #8]
	str r4, [r7, #112]
	str r0, [r7, #116]
	str r1, [r7, #120]
	str r2, [r7, #124]
	mov r0, #0
	str r0, [r7, #176]
	str r0, [r7, #180]
	str r0, [r7, #184]
	str r0, [r7, #188]
	mov r0, r6
	mov r1, r8
	add r2, r7, #112
	add r3, r7, #176
	mov r12, #1
	add lr, r7, #1712
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	ldr r0, [r7, #176]
	ldr r1, [r7, #180]
	add r2, r7, r4, lsl #3
	str r0, [r2, #16]
	str r1, [r2, #20]
	add r4, r4, #1
	lsr r12, r8, #1
	sub r12, r12, #1
	subs r12, r12, r4
	bne 20b
	add r0, r7, #32
	sub r1, r8, #6
	lsl r1, r1, #2
	add r2, r7, #192
	add r3, r7, #1712
	bl {vg_aes_expand_key_scratch}
	ldr r0, [r7, #16]
	ldr r1, [r7, #20]
	ldr r2, [r7, #24]
	ldr r3, [r7, #28]
	and r12, r0, #1
	mov lr, #0
	sub r12, lr, r12
	lsr r0, r0, #1
	orr r0, r0, r1, lsl #31
	lsr r1, r1, #1
	orr r1, r1, r2, lsl #31
	lsr r2, r2, #1
	orr r2, r2, r3, lsl #31
	lsr r3, r3, #1
	and r12, r12, #3774873600
	eor r3, r3, r12
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	str r3, [r7, #64]
	str r2, [r7, #68]
	str r1, [r7, #72]
	str r0, [r7, #76]
	mov r0, #0
	str r0, [r7, #80]
	str r0, [r7, #84]
	str r0, [r7, #88]
	str r0, [r7, #92]
	ldr r4, [sp, #4]
	ldr r5, [sp, #8]
	ldr r0, [r7, #0]
	ldr r1, [r7, #4]
	ldr r2, [r7, #8]
	ldr r3, [r7, #12]
	orr r3, r3, #2147483648
	str r0, [r7, #96]
	str r1, [r7, #100]
	str r2, [r7, #104]
	str r3, [r7, #108]
	lsr r12, r5, #4
	cmp r12, #0
	beq 21f
22:
	ldr r0, [r7, #96]
	ldr r1, [r7, #100]
	ldr r2, [r7, #104]
	ldr r3, [r7, #108]
	str r0, [r7, #112]
	str r1, [r7, #116]
	str r2, [r7, #120]
	str r3, [r7, #124]
	add r0, r7, #192
	mov r1, r8
	add r2, r7, #112
	mov r12, #1
	add lr, r7, #1712
	mov r3, r4
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	ldr r0, [r7, #96]
	add r0, r0, #1
	str r0, [r7, #96]
	add r4, r4, #16
	sub r5, r5, #16
	lsr r12, r5, #4
	cmp r12, #0
	bne 22b
21:
	cmp r5, #0
	beq 23f
	ldr r0, [r7, #96]
	ldr r1, [r7, #100]
	ldr r2, [r7, #104]
	ldr r3, [r7, #108]
	str r0, [r7, #112]
	str r1, [r7, #116]
	str r2, [r7, #120]
	str r3, [r7, #124]
	mov r0, #0
	str r0, [r7, #176]
	str r0, [r7, #180]
	str r0, [r7, #184]
	str r0, [r7, #188]
	add r0, r7, #192
	mov r1, r8
	add r2, r7, #112
	mov r12, #1
	add lr, r7, #1712
	add r3, r7, #176
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	add r1, r7, #176
	mov r2, r4
	mov r3, r5
24:
	ldrb r12, [r2, #0]
	ldrb r0, [r1, #0]
	eor r12, r12, r0
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 24b
23:
	mov r4, r9
	ldr r5, [sp, #0]
	lsr r12, r5, #4
	cmp r12, #0
	beq 25f
26:
	lsr r6, r5, #10
	cmp r6, #0
	beq 27f
	mov r6, #64
	b 28f
27:
	lsr r6, r5, #4
28:
	add r2, r7, #432
	mov r3, r6
29:
	ldr r0, [r4, #12]
	ldr r1, [r4, #8]
	ldr r12, [r4, #4]
	ldr lr, [r4, #0]
	rev r0, r0
	rev r1, r1
	rev r12, r12
	rev lr, lr
	str r0, [r2, #0]
	str r1, [r2, #4]
	str r12, [r2, #8]
	str lr, [r2, #12]
	add r4, r4, #16
	add r2, r2, #16
	subs r3, r3, #1
	bne 29b
	sub r5, r5, r6, lsl #4
	add r0, r7, #64
	add r1, r7, #80
	add r2, r7, #432
	mov r3, r6
	add r12, r7, #1456
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	lsr r12, r5, #4
	cmp r12, #0
	bne 26b
25:
	cmp r5, #0
	beq 210f
	mov r0, #0
	str r0, [r7, #176]
	str r0, [r7, #180]
	str r0, [r7, #184]
	str r0, [r7, #188]
	mov r1, r4
	add r2, r7, #176
	mov r3, r5
211:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 211b
	add r4, r7, #176
	mov r5, #16
	lsr r6, r5, #10
	cmp r6, #0
	beq 212f
	mov r6, #64
	b 213f
212:
	lsr r6, r5, #4
213:
	add r2, r7, #432
	mov r3, r6
214:
	ldr r0, [r4, #12]
	ldr r1, [r4, #8]
	ldr r12, [r4, #4]
	ldr lr, [r4, #0]
	rev r0, r0
	rev r1, r1
	rev r12, r12
	rev lr, lr
	str r0, [r2, #0]
	str r1, [r2, #4]
	str r12, [r2, #8]
	str lr, [r2, #12]
	add r4, r4, #16
	add r2, r2, #16
	subs r3, r3, #1
	bne 214b
	sub r5, r5, r6, lsl #4
	add r0, r7, #64
	add r1, r7, #80
	add r2, r7, #432
	mov r3, r6
	add r12, r7, #1456
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	lsr r12, r5, #4
	cmp r12, #0
210:
	ldr r4, [sp, #4]
	ldr r5, [sp, #8]
	lsr r12, r5, #4
	cmp r12, #0
	beq 215f
216:
	lsr r6, r5, #10
	cmp r6, #0
	beq 217f
	mov r6, #64
	b 218f
217:
	lsr r6, r5, #4
218:
	add r2, r7, #432
	mov r3, r6
219:
	ldr r0, [r4, #12]
	ldr r1, [r4, #8]
	ldr r12, [r4, #4]
	ldr lr, [r4, #0]
	rev r0, r0
	rev r1, r1
	rev r12, r12
	rev lr, lr
	str r0, [r2, #0]
	str r1, [r2, #4]
	str r12, [r2, #8]
	str lr, [r2, #12]
	add r4, r4, #16
	add r2, r2, #16
	subs r3, r3, #1
	bne 219b
	sub r5, r5, r6, lsl #4
	add r0, r7, #64
	add r1, r7, #80
	add r2, r7, #432
	mov r3, r6
	add r12, r7, #1456
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	lsr r12, r5, #4
	cmp r12, #0
	bne 216b
215:
	cmp r5, #0
	beq 220f
	mov r0, #0
	str r0, [r7, #176]
	str r0, [r7, #180]
	str r0, [r7, #184]
	str r0, [r7, #188]
	mov r1, r4
	add r2, r7, #176
	mov r3, r5
221:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 221b
	add r4, r7, #176
	mov r5, #16
	lsr r6, r5, #10
	cmp r6, #0
	beq 222f
	mov r6, #64
	b 223f
222:
	lsr r6, r5, #4
223:
	add r2, r7, #432
	mov r3, r6
224:
	ldr r0, [r4, #12]
	ldr r1, [r4, #8]
	ldr r12, [r4, #4]
	ldr lr, [r4, #0]
	rev r0, r0
	rev r1, r1
	rev r12, r12
	rev lr, lr
	str r0, [r2, #0]
	str r1, [r2, #4]
	str r12, [r2, #8]
	str lr, [r2, #12]
	add r4, r4, #16
	add r2, r2, #16
	subs r3, r3, #1
	bne 224b
	sub r5, r5, r6, lsl #4
	add r0, r7, #64
	add r1, r7, #80
	add r2, r7, #432
	mov r3, r6
	add r12, r7, #1456
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	lsr r12, r5, #4
	cmp r12, #0
220:
	ldr r0, [sp, #0]
	ldr r2, [sp, #8]
	lsl r1, r0, #3
	str r1, [r7, #176]
	lsr r1, r0, #29
	str r1, [r7, #180]
	lsl r1, r2, #3
	str r1, [r7, #184]
	lsr r1, r2, #29
	str r1, [r7, #188]
	add r4, r7, #176
	mov r5, #16
	lsr r6, r5, #10
	cmp r6, #0
	beq 225f
	mov r6, #64
	b 226f
225:
	lsr r6, r5, #4
226:
	add r2, r7, #432
	mov r3, r6
227:
	ldr r0, [r4, #12]
	ldr r1, [r4, #8]
	ldr r12, [r4, #4]
	ldr lr, [r4, #0]
	rev r0, r0
	rev r1, r1
	rev r12, r12
	rev lr, lr
	str r0, [r2, #0]
	str r1, [r2, #4]
	str r12, [r2, #8]
	str lr, [r2, #12]
	add r4, r4, #16
	add r2, r2, #16
	subs r3, r3, #1
	bne 227b
	sub r5, r5, r6, lsl #4
	add r0, r7, #64
	add r1, r7, #80
	add r2, r7, #432
	mov r3, r6
	add r12, r7, #1456
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	lsr r12, r5, #4
	cmp r12, #0
	ldr r0, [r7, #92]
	ldr r1, [r7, #88]
	ldr r2, [r7, #84]
	ldr r3, [r7, #80]
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	ldr r12, [r10, #0]
	eor r0, r0, r12
	ldr r12, [r10, #4]
	eor r1, r1, r12
	ldr r12, [r10, #8]
	eor r2, r2, r12
	lsl r3, r3, #1
	lsr r3, r3, #1
	str r0, [r7, #96]
	str r1, [r7, #100]
	str r2, [r7, #104]
	str r3, [r7, #108]
	ldr r0, [r7, #96]
	ldr r1, [r7, #100]
	ldr r2, [r7, #104]
	ldr r3, [r7, #108]
	str r0, [r7, #112]
	str r1, [r7, #116]
	str r2, [r7, #120]
	str r3, [r7, #124]
	mov r0, #0
	str r0, [r7, #176]
	str r0, [r7, #180]
	str r0, [r7, #184]
	str r0, [r7, #188]
	add r0, r7, #192
	mov r1, r8
	add r2, r7, #112
	mov r12, #1
	add lr, r7, #1712
	add r3, r7, #176
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	ldr r0, [r7, #0]
	ldr r2, [r7, #176]
	eor r0, r0, r2
	ldr r1, [r7, #4]
	ldr r2, [r7, #180]
	eor r1, r1, r2
	orr r0, r0, r1
	ldr r1, [r7, #8]
	ldr r2, [r7, #184]
	eor r1, r1, r2
	orr r0, r0, r1
	ldr r1, [r7, #12]
	ldr r2, [r7, #188]
	eor r1, r1, r2
	orr r0, r0, r1
	mov r1, #0
	sub r1, r1, r0
	orr r0, r0, r1
	lsr r0, r0, #31
	mov r1, #1
	sub r0, r1, r0
	ldr r4, [sp, #4]
	ldr r5, [sp, #8]
	mov r1, #0
	sub r1, r1, r0
	cmp r5, #0
	beq 228f
229:
	ldrb r12, [r4, #0]
	and r12, r12, r1
	strb r12, [r4, #0]
	add r4, r4, #1
	subs r5, r5, #1
	bne 229b
228:
	ldr r4, [r7, #128]
	ldr r5, [r7, #132]
	ldr r6, [r7, #136]
	ldr r8, [r7, #144]
	ldr r9, [r7, #148]
	ldr r10, [r7, #152]
	ldr lr, [r7, #160]
	ldr r7, [r7, #140]
	add sp, sp, #3792
	sub sp, sp, #3808
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #119
230:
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
	bne 230b
	add sp, sp, #3808
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #16
	ldr r11, [sp], #8
	bx lr
	.p2align 6
