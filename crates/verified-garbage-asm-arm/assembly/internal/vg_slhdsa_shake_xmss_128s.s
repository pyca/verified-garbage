// The functions of `src/internal/vg_slhdsa_shake_xmss_128s.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_xmss_128s:
	str r4, [r0, #1088]
	str r5, [r0, #1092]
	str r6, [r0, #1096]
	str r7, [r0, #1100]
	str lr, [r0, #1104]
	mov r4, r0
	mov r5, r1
	mov r6, r2
	mov r2, #0
	ldrb r0, [r4, #1664]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r4, #1536]
	strb r0, [r4, #1537]
	add r2, r2, r1
	add r2, r2, r0
	ldrb r0, [r4, #1665]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r4, #1538]
	strb r0, [r4, #1539]
	add r2, r2, r1
	add r2, r2, r0
	ldrb r0, [r4, #1666]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r4, #1540]
	strb r0, [r4, #1541]
	add r2, r2, r1
	add r2, r2, r0
	ldrb r0, [r4, #1667]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r4, #1542]
	strb r0, [r4, #1543]
	add r2, r2, r1
	add r2, r2, r0
	ldrb r0, [r4, #1668]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r4, #1544]
	strb r0, [r4, #1545]
	add r2, r2, r1
	add r2, r2, r0
	ldrb r0, [r4, #1669]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r4, #1546]
	strb r0, [r4, #1547]
	add r2, r2, r1
	add r2, r2, r0
	ldrb r0, [r4, #1670]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r4, #1548]
	strb r0, [r4, #1549]
	add r2, r2, r1
	add r2, r2, r0
	ldrb r0, [r4, #1671]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r4, #1550]
	strb r0, [r4, #1551]
	add r2, r2, r1
	add r2, r2, r0
	ldrb r0, [r4, #1672]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r4, #1552]
	strb r0, [r4, #1553]
	add r2, r2, r1
	add r2, r2, r0
	ldrb r0, [r4, #1673]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r4, #1554]
	strb r0, [r4, #1555]
	add r2, r2, r1
	add r2, r2, r0
	ldrb r0, [r4, #1674]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r4, #1556]
	strb r0, [r4, #1557]
	add r2, r2, r1
	add r2, r2, r0
	ldrb r0, [r4, #1675]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r4, #1558]
	strb r0, [r4, #1559]
	add r2, r2, r1
	add r2, r2, r0
	ldrb r0, [r4, #1676]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r4, #1560]
	strb r0, [r4, #1561]
	add r2, r2, r1
	add r2, r2, r0
	ldrb r0, [r4, #1677]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r4, #1562]
	strb r0, [r4, #1563]
	add r2, r2, r1
	add r2, r2, r0
	ldrb r0, [r4, #1678]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r4, #1564]
	strb r0, [r4, #1565]
	add r2, r2, r1
	add r2, r2, r0
	ldrb r0, [r4, #1679]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r4, #1566]
	strb r0, [r4, #1567]
	add r2, r2, r1
	add r2, r2, r0
	mov r3, #480
	sub r3, r3, r2
	lsr r1, r3, #8
	and r1, r1, #15
	strb r1, [r4, #1568]
	lsr r1, r3, #4
	and r1, r1, #15
	strb r1, [r4, #1569]
	and r1, r3, #15
	strb r1, [r4, #1570]
	mov r7, #0
20:
	mov r0, r4
	mov r1, r7
	mov r2, r5
	mov r3, r6
	bl {vg_slhdsa_shake_wots4_n16}
	add r7, r7, #4
	subs r0, r7, #512
	bne 20b
	mov r3, r6
	add r3, r3, #560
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
	mov r1, #512
	mov r2, #0
	bl {vg_slhdsa_shake_levels_n16}
	add r0, r4, #12096
	ldr r12, [r0, #0]
	str r12, [r4, #1664]
	ldr r12, [r0, #4]
	str r12, [r4, #1668]
	ldr r12, [r0, #8]
	str r12, [r4, #1672]
	ldr r12, [r0, #12]
	str r12, [r4, #1676]
	ldr r5, [r4, #1092]
	ldr r6, [r4, #1096]
	ldr r7, [r4, #1100]
	ldr lr, [r4, #1104]
	ldr r4, [r4, #1088]
	bx lr
	.p2align 6
