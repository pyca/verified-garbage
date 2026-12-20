// The functions of `src/internal/vg_slhdsa_shake_xmss_256s.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_xmss_256s:
	str r4, [r0, #1088]
	str r5, [r0, #1092]
	str r6, [r0, #1096]
	str r7, [r0, #1100]
	str lr, [r0, #1104]
	mov r4, r0
	mov r5, r1
	mov r6, r2
	mov r2, #0
	add r3, r4, #1664
	add r12, r4, #1536
20:
	ldrb r0, [r3, #0]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r12, #0]
	strb r0, [r12, #1]
	add r2, r2, r1
	add r2, r2, r0
	add r3, r3, #1
	add r12, r12, #2
	sub r1, r3, r12
	cmp r1, #96
	bne 20b
	mov r3, #960
	sub r3, r3, r2
	lsr r1, r3, #8
	and r1, r1, #15
	strb r1, [r4, #1600]
	lsr r1, r3, #4
	and r1, r1, #15
	strb r1, [r4, #1601]
	and r1, r3, #15
	strb r1, [r4, #1602]
	mov r7, #0
21:
	mov r0, r4
	mov r1, r7
	mov r2, r5
	mov r3, r6
	bl {vg_slhdsa_shake_wots4_n32}
	add r7, r7, #4
	subs r0, r7, #256
	bne 21b
	mov r3, r6
	add r3, r3, #2144
	mov r12, #0
	str r12, [r3, #0]
	str r12, [r3, #4]
	str r12, [r3, #8]
	str r12, [r3, #12]
	str r12, [r3, #16]
	str r12, [r3, #20]
	str r12, [r3, #24]
	str r12, [r3, #28]
	str r12, [r3, #32]
	str r12, [r3, #36]
	str r12, [r3, #40]
	str r12, [r3, #44]
	str r12, [r3, #48]
	str r12, [r3, #52]
	str r12, [r3, #56]
	str r12, [r3, #60]
	str r12, [r3, #64]
	str r12, [r3, #68]
	str r12, [r3, #72]
	str r12, [r3, #76]
	str r12, [r3, #80]
	str r12, [r3, #84]
	str r12, [r3, #88]
	str r12, [r3, #92]
	str r12, [r3, #96]
	str r12, [r3, #100]
	str r12, [r3, #104]
	str r12, [r3, #108]
	str r12, [r3, #112]
	str r12, [r3, #116]
	str r12, [r3, #120]
	str r12, [r3, #124]
	str r12, [r3, #128]
	str r12, [r3, #132]
	str r12, [r3, #136]
	str r12, [r3, #140]
	str r12, [r3, #144]
	str r12, [r3, #148]
	str r12, [r3, #152]
	str r12, [r3, #156]
	str r12, [r3, #160]
	str r12, [r3, #164]
	str r12, [r3, #168]
	str r12, [r3, #172]
	str r12, [r3, #176]
	str r12, [r3, #180]
	str r12, [r3, #184]
	str r12, [r3, #188]
	str r12, [r3, #192]
	str r12, [r3, #196]
	str r12, [r3, #200]
	str r12, [r3, #204]
	str r12, [r3, #208]
	str r12, [r3, #212]
	str r12, [r3, #216]
	str r12, [r3, #220]
	str r12, [r3, #224]
	str r12, [r3, #228]
	str r12, [r3, #232]
	str r12, [r3, #236]
	str r12, [r3, #240]
	str r12, [r3, #244]
	str r12, [r3, #248]
	str r12, [r3, #252]
	mov r12, #0
	str r12, [r4, #1256]
	mov r12, #0
	str r12, [r4, #1260]
	mov r12, #2
	str r12, [r4, #1264]
	mov r12, #0
	str r12, [r4, #1268]
	str r5, [r4, #1272]
	mov r0, r4
	mov r1, #256
	mov r2, #0
	bl {vg_slhdsa_shake_levels_n32}
	add r0, r4, #12096
	ldr r12, [r0, #0]
	str r12, [r4, #1664]
	ldr r12, [r0, #4]
	str r12, [r4, #1668]
	ldr r12, [r0, #8]
	str r12, [r4, #1672]
	ldr r12, [r0, #12]
	str r12, [r4, #1676]
	ldr r12, [r0, #16]
	str r12, [r4, #1680]
	ldr r12, [r0, #20]
	str r12, [r4, #1684]
	ldr r12, [r0, #24]
	str r12, [r4, #1688]
	ldr r12, [r0, #28]
	str r12, [r4, #1692]
	ldr r5, [r4, #1092]
	ldr r6, [r4, #1096]
	ldr r7, [r4, #1100]
	ldr lr, [r4, #1104]
	ldr r4, [r4, #1088]
	bx lr
	.p2align 6
