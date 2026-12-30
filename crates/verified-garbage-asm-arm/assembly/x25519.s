// The functions of `src/x25519.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_x25519_exchange:
	push {r11, lr}
	add r11, sp, #0
	push {lr}
	push {r0}
	bl {vg_x25519}
	ldr r1, [sp], #4
	movw r3, #0
	ldrb r2, [r1, #0]
	orr r3, r3, r2
	ldrb r2, [r1, #1]
	orr r3, r3, r2
	ldrb r2, [r1, #2]
	orr r3, r3, r2
	ldrb r2, [r1, #3]
	orr r3, r3, r2
	ldrb r2, [r1, #4]
	orr r3, r3, r2
	ldrb r2, [r1, #5]
	orr r3, r3, r2
	ldrb r2, [r1, #6]
	orr r3, r3, r2
	ldrb r2, [r1, #7]
	orr r3, r3, r2
	ldrb r2, [r1, #8]
	orr r3, r3, r2
	ldrb r2, [r1, #9]
	orr r3, r3, r2
	ldrb r2, [r1, #10]
	orr r3, r3, r2
	ldrb r2, [r1, #11]
	orr r3, r3, r2
	ldrb r2, [r1, #12]
	orr r3, r3, r2
	ldrb r2, [r1, #13]
	orr r3, r3, r2
	ldrb r2, [r1, #14]
	orr r3, r3, r2
	ldrb r2, [r1, #15]
	orr r3, r3, r2
	ldrb r2, [r1, #16]
	orr r3, r3, r2
	ldrb r2, [r1, #17]
	orr r3, r3, r2
	ldrb r2, [r1, #18]
	orr r3, r3, r2
	ldrb r2, [r1, #19]
	orr r3, r3, r2
	ldrb r2, [r1, #20]
	orr r3, r3, r2
	ldrb r2, [r1, #21]
	orr r3, r3, r2
	ldrb r2, [r1, #22]
	orr r3, r3, r2
	ldrb r2, [r1, #23]
	orr r3, r3, r2
	ldrb r2, [r1, #24]
	orr r3, r3, r2
	ldrb r2, [r1, #25]
	orr r3, r3, r2
	ldrb r2, [r1, #26]
	orr r3, r3, r2
	ldrb r2, [r1, #27]
	orr r3, r3, r2
	ldrb r2, [r1, #28]
	orr r3, r3, r2
	ldrb r2, [r1, #29]
	orr r3, r3, r2
	ldrb r2, [r1, #30]
	orr r3, r3, r2
	ldrb r2, [r1, #31]
	orr r3, r3, r2
	sub r3, r3, #1
	lsr r0, r3, #31
	eor r0, r0, #1
	ldr lr, [sp], #4
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	str r2, [r12, #0]
	str r2, [r12, #4]
	add sp, sp, #8
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_x25519_exchange_umaal:
	push {r11, lr}
	add r11, sp, #0
	push {lr}
	push {r0}
	bl {vg_x25519_umaal}
	ldr r1, [sp], #4
	movw r3, #0
	ldrb r2, [r1, #0]
	orr r3, r3, r2
	ldrb r2, [r1, #1]
	orr r3, r3, r2
	ldrb r2, [r1, #2]
	orr r3, r3, r2
	ldrb r2, [r1, #3]
	orr r3, r3, r2
	ldrb r2, [r1, #4]
	orr r3, r3, r2
	ldrb r2, [r1, #5]
	orr r3, r3, r2
	ldrb r2, [r1, #6]
	orr r3, r3, r2
	ldrb r2, [r1, #7]
	orr r3, r3, r2
	ldrb r2, [r1, #8]
	orr r3, r3, r2
	ldrb r2, [r1, #9]
	orr r3, r3, r2
	ldrb r2, [r1, #10]
	orr r3, r3, r2
	ldrb r2, [r1, #11]
	orr r3, r3, r2
	ldrb r2, [r1, #12]
	orr r3, r3, r2
	ldrb r2, [r1, #13]
	orr r3, r3, r2
	ldrb r2, [r1, #14]
	orr r3, r3, r2
	ldrb r2, [r1, #15]
	orr r3, r3, r2
	ldrb r2, [r1, #16]
	orr r3, r3, r2
	ldrb r2, [r1, #17]
	orr r3, r3, r2
	ldrb r2, [r1, #18]
	orr r3, r3, r2
	ldrb r2, [r1, #19]
	orr r3, r3, r2
	ldrb r2, [r1, #20]
	orr r3, r3, r2
	ldrb r2, [r1, #21]
	orr r3, r3, r2
	ldrb r2, [r1, #22]
	orr r3, r3, r2
	ldrb r2, [r1, #23]
	orr r3, r3, r2
	ldrb r2, [r1, #24]
	orr r3, r3, r2
	ldrb r2, [r1, #25]
	orr r3, r3, r2
	ldrb r2, [r1, #26]
	orr r3, r3, r2
	ldrb r2, [r1, #27]
	orr r3, r3, r2
	ldrb r2, [r1, #28]
	orr r3, r3, r2
	ldrb r2, [r1, #29]
	orr r3, r3, r2
	ldrb r2, [r1, #30]
	orr r3, r3, r2
	ldrb r2, [r1, #31]
	orr r3, r3, r2
	sub r3, r3, #1
	lsr r0, r3, #31
	eor r0, r0, #1
	ldr lr, [sp], #4
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	str r2, [r12, #0]
	str r2, [r12, #4]
	add sp, sp, #8
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_x25519_base_umaal:
	.p2align 5
	push {r11, lr}
	add r11, sp, #0
	str r4, [r2, #0]
	str r5, [r2, #4]
	str r6, [r2, #8]
	str r7, [r2, #12]
	str r8, [r2, #16]
	str r9, [r2, #20]
	str r10, [r2, #24]
	str lr, [r2, #28]
	str r0, [r2, #48]
	mov r0, r2
	mov r12, r1
	mov r3, #0
	add r2, r0, #64
	mov r1, #88
20:
	str r3, [r2, #0]
	str r3, [r2, #4]
	str r3, [r2, #8]
	str r3, [r2, #12]
	add r2, r2, #16
	subs r1, r1, #1
	bne 20b
	ldrb r1, [r12, #0]
	strb r1, [r0, #2048]
	ldrb r1, [r12, #1]
	strb r1, [r0, #2049]
	ldrb r1, [r12, #2]
	strb r1, [r0, #2050]
	ldrb r1, [r12, #3]
	strb r1, [r0, #2051]
	ldrb r1, [r12, #4]
	strb r1, [r0, #2052]
	ldrb r1, [r12, #5]
	strb r1, [r0, #2053]
	ldrb r1, [r12, #6]
	strb r1, [r0, #2054]
	ldrb r1, [r12, #7]
	strb r1, [r0, #2055]
	ldrb r1, [r12, #8]
	strb r1, [r0, #2056]
	ldrb r1, [r12, #9]
	strb r1, [r0, #2057]
	ldrb r1, [r12, #10]
	strb r1, [r0, #2058]
	ldrb r1, [r12, #11]
	strb r1, [r0, #2059]
	ldrb r1, [r12, #12]
	strb r1, [r0, #2060]
	ldrb r1, [r12, #13]
	strb r1, [r0, #2061]
	ldrb r1, [r12, #14]
	strb r1, [r0, #2062]
	ldrb r1, [r12, #15]
	strb r1, [r0, #2063]
	ldrb r1, [r12, #16]
	strb r1, [r0, #2064]
	ldrb r1, [r12, #17]
	strb r1, [r0, #2065]
	ldrb r1, [r12, #18]
	strb r1, [r0, #2066]
	ldrb r1, [r12, #19]
	strb r1, [r0, #2067]
	ldrb r1, [r12, #20]
	strb r1, [r0, #2068]
	ldrb r1, [r12, #21]
	strb r1, [r0, #2069]
	ldrb r1, [r12, #22]
	strb r1, [r0, #2070]
	ldrb r1, [r12, #23]
	strb r1, [r0, #2071]
	ldrb r1, [r12, #24]
	strb r1, [r0, #2072]
	ldrb r1, [r12, #25]
	strb r1, [r0, #2073]
	ldrb r1, [r12, #26]
	strb r1, [r0, #2074]
	ldrb r1, [r12, #27]
	strb r1, [r0, #2075]
	ldrb r1, [r12, #28]
	strb r1, [r0, #2076]
	ldrb r1, [r12, #29]
	strb r1, [r0, #2077]
	ldrb r1, [r12, #30]
	strb r1, [r0, #2078]
	ldrb r1, [r12, #31]
	strb r1, [r0, #2079]
	ldrb r1, [r0, #2048]
	and r1, r1, #248
	strb r1, [r0, #2048]
	ldrb r1, [r0, #2079]
	and r1, r1, #127
	orr r1, r1, #64
	strb r1, [r0, #2079]
	movw r12, #2048
	add r12, r0, r12
	str r12, [r0, #60]
	bl {vg_ed25519_comb_multiply_umaal}
	movw r1, #64
	movw r2, #192
	movw r3, #128
	bl {vg_gf25519_r16_add}
	movw r1, #192
	movw r2, #192
	movw r3, #128
	bl {vg_gf25519_r16_sub}
	movw r1, #960
	movw r2, #192
	movw r3, #192
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1024
	movw r2, #960
	movw r3, #960
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1024
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1024
	movw r2, #192
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #960
	movw r2, #960
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1088
	movw r2, #960
	movw r3, #960
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1024
	movw r2, #1024
	movw r3, #1088
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1088
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r10, #4
	bl {vg_gf25519_r16_sqr16_umaal}
	movw r1, #1024
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1088
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r10, #9
	bl {vg_gf25519_r16_sqr16_umaal}
	movw r1, #1088
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1152
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul_umaal}
	movw r10, #19
	bl {vg_gf25519_r16_sqr17_umaal}
	movw r1, #1088
	movw r2, #1152
	movw r3, #1088
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul_umaal}
	movw r10, #9
	bl {vg_gf25519_r16_sqr16_umaal}
	movw r1, #1024
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1088
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r10, #49
	bl {vg_gf25519_r16_sqr16_umaal}
	movw r1, #1088
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1152
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul_umaal}
	movw r10, #99
	bl {vg_gf25519_r16_sqr17_umaal}
	movw r1, #1088
	movw r2, #1152
	movw r3, #1088
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul_umaal}
	movw r10, #49
	bl {vg_gf25519_r16_sqr16_umaal}
	movw r1, #1024
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r10, #5
	bl {vg_gf25519_r16_sqr15_umaal}
	movw r1, #1024
	movw r2, #1024
	movw r3, #960
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #64
	movw r2, #64
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	movw r1, #128
	movw r2, #128
	movw r3, #1024
	bl {vg_gf25519_r16_mul_umaal}
	ldr r3, [r0, #64]
	str r3, [r0, #1472]
	ldr r3, [r0, #68]
	str r3, [r0, #1476]
	ldr r3, [r0, #72]
	str r3, [r0, #1480]
	ldr r3, [r0, #76]
	str r3, [r0, #1484]
	ldr r3, [r0, #80]
	str r3, [r0, #1488]
	ldr r3, [r0, #84]
	str r3, [r0, #1492]
	ldr r3, [r0, #88]
	str r3, [r0, #1496]
	ldr r3, [r0, #92]
	str r3, [r0, #1500]
	ldr r3, [r0, #96]
	str r3, [r0, #1504]
	ldr r3, [r0, #100]
	str r3, [r0, #1508]
	ldr r3, [r0, #104]
	str r3, [r0, #1512]
	ldr r3, [r0, #108]
	str r3, [r0, #1516]
	ldr r3, [r0, #112]
	str r3, [r0, #1520]
	ldr r3, [r0, #116]
	str r3, [r0, #1524]
	ldr r3, [r0, #120]
	str r3, [r0, #1528]
	ldr r3, [r0, #124]
	str r3, [r0, #1532]
	bl {vg_gf25519_r16_freeze}
	ldr r12, [r0, #48]
	ldr r3, [r0, #1472]
	strb r3, [r12, #0]
	lsr r3, r3, #8
	strb r3, [r12, #1]
	ldr r3, [r0, #1476]
	strb r3, [r12, #2]
	lsr r3, r3, #8
	strb r3, [r12, #3]
	ldr r3, [r0, #1480]
	strb r3, [r12, #4]
	lsr r3, r3, #8
	strb r3, [r12, #5]
	ldr r3, [r0, #1484]
	strb r3, [r12, #6]
	lsr r3, r3, #8
	strb r3, [r12, #7]
	ldr r3, [r0, #1488]
	strb r3, [r12, #8]
	lsr r3, r3, #8
	strb r3, [r12, #9]
	ldr r3, [r0, #1492]
	strb r3, [r12, #10]
	lsr r3, r3, #8
	strb r3, [r12, #11]
	ldr r3, [r0, #1496]
	strb r3, [r12, #12]
	lsr r3, r3, #8
	strb r3, [r12, #13]
	ldr r3, [r0, #1500]
	strb r3, [r12, #14]
	lsr r3, r3, #8
	strb r3, [r12, #15]
	ldr r3, [r0, #1504]
	strb r3, [r12, #16]
	lsr r3, r3, #8
	strb r3, [r12, #17]
	ldr r3, [r0, #1508]
	strb r3, [r12, #18]
	lsr r3, r3, #8
	strb r3, [r12, #19]
	ldr r3, [r0, #1512]
	strb r3, [r12, #20]
	lsr r3, r3, #8
	strb r3, [r12, #21]
	ldr r3, [r0, #1516]
	strb r3, [r12, #22]
	lsr r3, r3, #8
	strb r3, [r12, #23]
	ldr r3, [r0, #1520]
	strb r3, [r12, #24]
	lsr r3, r3, #8
	strb r3, [r12, #25]
	ldr r3, [r0, #1524]
	strb r3, [r12, #26]
	lsr r3, r3, #8
	strb r3, [r12, #27]
	ldr r3, [r0, #1528]
	strb r3, [r12, #28]
	lsr r3, r3, #8
	strb r3, [r12, #29]
	ldr r3, [r0, #1532]
	strb r3, [r12, #30]
	lsr r3, r3, #8
	strb r3, [r12, #31]
	ldr r4, [r0, #0]
	ldr r5, [r0, #4]
	ldr r6, [r0, #8]
	ldr r7, [r0, #12]
	ldr r8, [r0, #16]
	ldr r9, [r0, #20]
	ldr r10, [r0, #24]
	ldr lr, [r0, #28]
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_x25519_base:
	.p2align 5
	push {r11, lr}
	add r11, sp, #0
	str r4, [r2, #0]
	str r5, [r2, #4]
	str r6, [r2, #8]
	str r7, [r2, #12]
	str r8, [r2, #16]
	str r9, [r2, #20]
	str r10, [r2, #24]
	str lr, [r2, #28]
	str r0, [r2, #48]
	mov r0, r2
	mov r12, r1
	mov r3, #0
	add r2, r0, #64
	mov r1, #88
20:
	str r3, [r2, #0]
	str r3, [r2, #4]
	str r3, [r2, #8]
	str r3, [r2, #12]
	add r2, r2, #16
	subs r1, r1, #1
	bne 20b
	ldrb r1, [r12, #0]
	strb r1, [r0, #2048]
	ldrb r1, [r12, #1]
	strb r1, [r0, #2049]
	ldrb r1, [r12, #2]
	strb r1, [r0, #2050]
	ldrb r1, [r12, #3]
	strb r1, [r0, #2051]
	ldrb r1, [r12, #4]
	strb r1, [r0, #2052]
	ldrb r1, [r12, #5]
	strb r1, [r0, #2053]
	ldrb r1, [r12, #6]
	strb r1, [r0, #2054]
	ldrb r1, [r12, #7]
	strb r1, [r0, #2055]
	ldrb r1, [r12, #8]
	strb r1, [r0, #2056]
	ldrb r1, [r12, #9]
	strb r1, [r0, #2057]
	ldrb r1, [r12, #10]
	strb r1, [r0, #2058]
	ldrb r1, [r12, #11]
	strb r1, [r0, #2059]
	ldrb r1, [r12, #12]
	strb r1, [r0, #2060]
	ldrb r1, [r12, #13]
	strb r1, [r0, #2061]
	ldrb r1, [r12, #14]
	strb r1, [r0, #2062]
	ldrb r1, [r12, #15]
	strb r1, [r0, #2063]
	ldrb r1, [r12, #16]
	strb r1, [r0, #2064]
	ldrb r1, [r12, #17]
	strb r1, [r0, #2065]
	ldrb r1, [r12, #18]
	strb r1, [r0, #2066]
	ldrb r1, [r12, #19]
	strb r1, [r0, #2067]
	ldrb r1, [r12, #20]
	strb r1, [r0, #2068]
	ldrb r1, [r12, #21]
	strb r1, [r0, #2069]
	ldrb r1, [r12, #22]
	strb r1, [r0, #2070]
	ldrb r1, [r12, #23]
	strb r1, [r0, #2071]
	ldrb r1, [r12, #24]
	strb r1, [r0, #2072]
	ldrb r1, [r12, #25]
	strb r1, [r0, #2073]
	ldrb r1, [r12, #26]
	strb r1, [r0, #2074]
	ldrb r1, [r12, #27]
	strb r1, [r0, #2075]
	ldrb r1, [r12, #28]
	strb r1, [r0, #2076]
	ldrb r1, [r12, #29]
	strb r1, [r0, #2077]
	ldrb r1, [r12, #30]
	strb r1, [r0, #2078]
	ldrb r1, [r12, #31]
	strb r1, [r0, #2079]
	ldrb r1, [r0, #2048]
	and r1, r1, #248
	strb r1, [r0, #2048]
	ldrb r1, [r0, #2079]
	and r1, r1, #127
	orr r1, r1, #64
	strb r1, [r0, #2079]
	movw r12, #2048
	add r12, r0, r12
	str r12, [r0, #60]
	bl {vg_ed25519_comb_multiply}
	movw r1, #64
	movw r2, #192
	movw r3, #128
	bl {vg_gf25519_r16_add}
	movw r1, #192
	movw r2, #192
	movw r3, #128
	bl {vg_gf25519_r16_sub}
	movw r1, #960
	movw r2, #192
	movw r3, #192
	bl {vg_gf25519_r16_mul}
	movw r1, #1024
	movw r2, #960
	movw r3, #960
	bl {vg_gf25519_r16_mul}
	movw r1, #1024
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1024
	movw r2, #192
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #960
	movw r2, #960
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #960
	movw r3, #960
	bl {vg_gf25519_r16_mul}
	movw r1, #1024
	movw r2, #1024
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r10, #4
21:
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	subs r10, r10, #1
	bne 21b
	movw r1, #1024
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r10, #9
22:
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	subs r10, r10, #1
	bne 22b
	movw r1, #1088
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1152
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r10, #19
23:
	movw r1, #1152
	movw r2, #1152
	movw r3, #1152
	bl {vg_gf25519_r16_mul}
	subs r10, r10, #1
	bne 23b
	movw r1, #1088
	movw r2, #1152
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r10, #9
24:
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	subs r10, r10, #1
	bne 24b
	movw r1, #1024
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r10, #49
25:
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	subs r10, r10, #1
	bne 25b
	movw r1, #1088
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1152
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r10, #99
26:
	movw r1, #1152
	movw r2, #1152
	movw r3, #1152
	bl {vg_gf25519_r16_mul}
	subs r10, r10, #1
	bne 26b
	movw r1, #1088
	movw r2, #1152
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r10, #49
27:
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	subs r10, r10, #1
	bne 27b
	movw r1, #1024
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r10, #5
28:
	movw r1, #1024
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	subs r10, r10, #1
	bne 28b
	movw r1, #1024
	movw r2, #1024
	movw r3, #960
	bl {vg_gf25519_r16_mul}
	movw r1, #64
	movw r2, #64
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #128
	movw r2, #128
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	ldr r3, [r0, #64]
	str r3, [r0, #1472]
	ldr r3, [r0, #68]
	str r3, [r0, #1476]
	ldr r3, [r0, #72]
	str r3, [r0, #1480]
	ldr r3, [r0, #76]
	str r3, [r0, #1484]
	ldr r3, [r0, #80]
	str r3, [r0, #1488]
	ldr r3, [r0, #84]
	str r3, [r0, #1492]
	ldr r3, [r0, #88]
	str r3, [r0, #1496]
	ldr r3, [r0, #92]
	str r3, [r0, #1500]
	ldr r3, [r0, #96]
	str r3, [r0, #1504]
	ldr r3, [r0, #100]
	str r3, [r0, #1508]
	ldr r3, [r0, #104]
	str r3, [r0, #1512]
	ldr r3, [r0, #108]
	str r3, [r0, #1516]
	ldr r3, [r0, #112]
	str r3, [r0, #1520]
	ldr r3, [r0, #116]
	str r3, [r0, #1524]
	ldr r3, [r0, #120]
	str r3, [r0, #1528]
	ldr r3, [r0, #124]
	str r3, [r0, #1532]
	bl {vg_gf25519_r16_freeze}
	ldr r12, [r0, #48]
	ldr r3, [r0, #1472]
	strb r3, [r12, #0]
	lsr r3, r3, #8
	strb r3, [r12, #1]
	ldr r3, [r0, #1476]
	strb r3, [r12, #2]
	lsr r3, r3, #8
	strb r3, [r12, #3]
	ldr r3, [r0, #1480]
	strb r3, [r12, #4]
	lsr r3, r3, #8
	strb r3, [r12, #5]
	ldr r3, [r0, #1484]
	strb r3, [r12, #6]
	lsr r3, r3, #8
	strb r3, [r12, #7]
	ldr r3, [r0, #1488]
	strb r3, [r12, #8]
	lsr r3, r3, #8
	strb r3, [r12, #9]
	ldr r3, [r0, #1492]
	strb r3, [r12, #10]
	lsr r3, r3, #8
	strb r3, [r12, #11]
	ldr r3, [r0, #1496]
	strb r3, [r12, #12]
	lsr r3, r3, #8
	strb r3, [r12, #13]
	ldr r3, [r0, #1500]
	strb r3, [r12, #14]
	lsr r3, r3, #8
	strb r3, [r12, #15]
	ldr r3, [r0, #1504]
	strb r3, [r12, #16]
	lsr r3, r3, #8
	strb r3, [r12, #17]
	ldr r3, [r0, #1508]
	strb r3, [r12, #18]
	lsr r3, r3, #8
	strb r3, [r12, #19]
	ldr r3, [r0, #1512]
	strb r3, [r12, #20]
	lsr r3, r3, #8
	strb r3, [r12, #21]
	ldr r3, [r0, #1516]
	strb r3, [r12, #22]
	lsr r3, r3, #8
	strb r3, [r12, #23]
	ldr r3, [r0, #1520]
	strb r3, [r12, #24]
	lsr r3, r3, #8
	strb r3, [r12, #25]
	ldr r3, [r0, #1524]
	strb r3, [r12, #26]
	lsr r3, r3, #8
	strb r3, [r12, #27]
	ldr r3, [r0, #1528]
	strb r3, [r12, #28]
	lsr r3, r3, #8
	strb r3, [r12, #29]
	ldr r3, [r0, #1532]
	strb r3, [r12, #30]
	lsr r3, r3, #8
	strb r3, [r12, #31]
	ldr r4, [r0, #0]
	ldr r5, [r0, #4]
	ldr r6, [r0, #8]
	ldr r7, [r0, #12]
	ldr r8, [r0, #16]
	ldr r9, [r0, #20]
	ldr r10, [r0, #24]
	ldr lr, [r0, #28]
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6
