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
	mov r0, r3
	mov r12, #0
	mov r1, #8
22:
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	str r12, [r0, #16]
	str r12, [r0, #20]
	str r12, [r0, #24]
	str r12, [r0, #28]
	add r0, r0, #32
	subs r1, r1, #1
	bne 22b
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
