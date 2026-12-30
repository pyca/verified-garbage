// The functions of `src/internal/vg_ed25519_scalar_base.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_scalar_base:
	.p2align 5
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
	str r12, [r0, #60]
	bl {vg_ed25519_comb_multiply}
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
	ldr r3, [r0, #1472]
	and r10, r3, #1
	lsl r10, r10, #15
	ldr r3, [r0, #128]
	str r3, [r0, #1472]
	ldr r3, [r0, #132]
	str r3, [r0, #1476]
	ldr r3, [r0, #136]
	str r3, [r0, #1480]
	ldr r3, [r0, #140]
	str r3, [r0, #1484]
	ldr r3, [r0, #144]
	str r3, [r0, #1488]
	ldr r3, [r0, #148]
	str r3, [r0, #1492]
	ldr r3, [r0, #152]
	str r3, [r0, #1496]
	ldr r3, [r0, #156]
	str r3, [r0, #1500]
	ldr r3, [r0, #160]
	str r3, [r0, #1504]
	ldr r3, [r0, #164]
	str r3, [r0, #1508]
	ldr r3, [r0, #168]
	str r3, [r0, #1512]
	ldr r3, [r0, #172]
	str r3, [r0, #1516]
	ldr r3, [r0, #176]
	str r3, [r0, #1520]
	ldr r3, [r0, #180]
	str r3, [r0, #1524]
	ldr r3, [r0, #184]
	str r3, [r0, #1528]
	ldr r3, [r0, #188]
	str r3, [r0, #1532]
	bl {vg_gf25519_r16_freeze}
	ldr r3, [r0, #1532]
	add r3, r3, r10
	str r3, [r0, #1532]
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
	bx lr
	.p2align 6
