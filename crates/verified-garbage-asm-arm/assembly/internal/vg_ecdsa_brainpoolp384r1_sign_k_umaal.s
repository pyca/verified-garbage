// The functions of `src/internal/vg_ecdsa_brainpoolp384r1_sign_k_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp384r1_sign_k_umaal:
	ldr r12, [sp, #0]
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	mov lr, r0
	ldr r4, [r3, #44]
	rev r4, r4
	str r4, [r12, #1552]
	ldr r4, [r3, #40]
	rev r4, r4
	str r4, [r12, #1556]
	ldr r4, [r3, #36]
	rev r4, r4
	str r4, [r12, #1560]
	ldr r4, [r3, #32]
	rev r4, r4
	str r4, [r12, #1564]
	ldr r4, [r3, #28]
	rev r4, r4
	str r4, [r12, #1568]
	ldr r4, [r3, #24]
	rev r4, r4
	str r4, [r12, #1572]
	ldr r4, [r3, #20]
	rev r4, r4
	str r4, [r12, #1576]
	ldr r4, [r3, #16]
	rev r4, r4
	str r4, [r12, #1580]
	ldr r4, [r3, #12]
	rev r4, r4
	str r4, [r12, #1584]
	ldr r4, [r3, #8]
	rev r4, r4
	str r4, [r12, #1588]
	ldr r4, [r3, #4]
	rev r4, r4
	str r4, [r12, #1592]
	ldr r4, [r3, #0]
	rev r4, r4
	str r4, [r12, #1596]
	ldr r4, [r1, #44]
	rev r4, r4
	str r4, [r12, #1600]
	ldr r4, [r1, #40]
	rev r4, r4
	str r4, [r12, #1604]
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #1608]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #1612]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #1616]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #1620]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #1624]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #1628]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #1632]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #1636]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #1640]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #1644]
	ldr r4, [r2, #44]
	rev r4, r4
	str r4, [r12, #1648]
	ldr r4, [r2, #40]
	rev r4, r4
	str r4, [r12, #1652]
	ldr r4, [r2, #36]
	rev r4, r4
	str r4, [r12, #1656]
	ldr r4, [r2, #32]
	rev r4, r4
	str r4, [r12, #1660]
	ldr r4, [r2, #28]
	rev r4, r4
	str r4, [r12, #1664]
	ldr r4, [r2, #24]
	rev r4, r4
	str r4, [r12, #1668]
	ldr r4, [r2, #20]
	rev r4, r4
	str r4, [r12, #1672]
	ldr r4, [r2, #16]
	rev r4, r4
	str r4, [r12, #1676]
	ldr r4, [r2, #12]
	rev r4, r4
	str r4, [r12, #1680]
	ldr r4, [r2, #8]
	rev r4, r4
	str r4, [r12, #1684]
	ldr r4, [r2, #4]
	rev r4, r4
	str r4, [r12, #1688]
	ldr r4, [r2, #0]
	rev r4, r4
	str r4, [r12, #1692]
	movw r10, #:lower16:({VG_BRAINPOOLP384R1_FRAME_CONSTS}
	movt r10, #:upper16:({VG_BRAINPOOLP384R1_FRAME_CONSTS}
2:
	add r10, pc
3:
	mov r9, r12
	mov r11, #17
20:
	sub r11, r11, #1
	ldr r4, [r10, #0]
	ldr r5, [r10, #4]
	str r4, [r9, #64]
	str r5, [r9, #68]
	ldr r4, [r10, #8]
	ldr r5, [r10, #12]
	str r4, [r9, #72]
	str r5, [r9, #76]
	ldr r4, [r10, #16]
	ldr r5, [r10, #20]
	str r4, [r9, #80]
	str r5, [r9, #84]
	ldr r4, [r10, #24]
	ldr r5, [r10, #28]
	str r4, [r9, #88]
	str r5, [r9, #92]
	ldr r4, [r10, #32]
	ldr r5, [r10, #36]
	str r4, [r9, #96]
	str r5, [r9, #100]
	ldr r4, [r10, #40]
	ldr r5, [r10, #44]
	str r4, [r9, #104]
	str r5, [r9, #108]
	add r10, r10, #48
	add r9, r9, #48
	cmp r11, #0
	bne 20b
	mov r4, #0
	sub r4, r4, #1
	str r4, [r12, #2176]
	mov r11, #48
21:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #1552]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #0]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #1]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #2]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #3]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #4]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #5]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #6]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #7]
	cmp r11, #0
	bne 21b
	mov r11, #48
22:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #640]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #384]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #385]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #386]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #387]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #388]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #389]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #390]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #391]
	cmp r11, #0
	bne 22b
	mov r11, #48
23:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #688]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #768]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #769]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #770]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #771]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #772]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #773]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #774]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #775]
	cmp r11, #0
	bne 23b
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp384r1_mul_g_umaal}
	mov lr, r10
	ldr r4, [r12, #304]
	str r4, [r12, #1456]
	ldr r4, [r12, #308]
	str r4, [r12, #1460]
	ldr r4, [r12, #312]
	str r4, [r12, #1464]
	ldr r4, [r12, #316]
	str r4, [r12, #1468]
	ldr r4, [r12, #320]
	str r4, [r12, #1472]
	ldr r4, [r12, #324]
	str r4, [r12, #1476]
	ldr r4, [r12, #328]
	str r4, [r12, #1480]
	ldr r4, [r12, #332]
	str r4, [r12, #1484]
	ldr r4, [r12, #336]
	str r4, [r12, #1488]
	ldr r4, [r12, #340]
	str r4, [r12, #1492]
	ldr r4, [r12, #344]
	str r4, [r12, #1496]
	ldr r4, [r12, #348]
	str r4, [r12, #1500]
	mov r11, #384
24:
	sub r11, r11, #1
	mov r10, lr
	mov r0, r12
	movw r1, #1456
	movw r2, #1456
	movw r3, #1456
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1504
	movw r2, #1456
	movw r3, #832
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	add r4, r12, r11
	add r4, r4, #4096
	ldrb r4, [r4, #384]
	mov r5, #0
	sub r10, r5, r4
	ldr r4, [r12, #1456]
	ldr r5, [r12, #1504]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1456]
	ldr r4, [r12, #1460]
	ldr r5, [r12, #1508]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1460]
	ldr r4, [r12, #1464]
	ldr r5, [r12, #1512]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1464]
	ldr r4, [r12, #1468]
	ldr r5, [r12, #1516]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1468]
	ldr r4, [r12, #1472]
	ldr r5, [r12, #1520]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1472]
	ldr r4, [r12, #1476]
	ldr r5, [r12, #1524]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1476]
	ldr r4, [r12, #1480]
	ldr r5, [r12, #1528]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1480]
	ldr r4, [r12, #1484]
	ldr r5, [r12, #1532]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1484]
	ldr r4, [r12, #1488]
	ldr r5, [r12, #1536]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1488]
	ldr r4, [r12, #1492]
	ldr r5, [r12, #1540]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1492]
	ldr r4, [r12, #1496]
	ldr r5, [r12, #1544]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1496]
	ldr r4, [r12, #1500]
	ldr r5, [r12, #1548]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1500]
	cmp r11, #0
	bne 24b
	mov r10, lr
	mov r0, r12
	movw r1, #1696
	movw r2, #736
	movw r3, #1456
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1744
	movw r2, #1696
	movw r3, #256
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1792
	movw r2, #1744
	movw r3, #208
	bl {vg_brainpoolp384r1_add_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1840
	movw r2, #1552
	movw r3, #544
	bl {vg_brainpoolp384r1_mul_mod_n_umaal}
	mov lr, r10
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #1600]
	ldr r8, [r12, #112]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1604]
	ldr r8, [r12, #116]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1608]
	ldr r8, [r12, #120]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1612]
	ldr r8, [r12, #124]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1616]
	ldr r8, [r12, #128]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1620]
	ldr r8, [r12, #132]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1624]
	ldr r8, [r12, #136]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1628]
	ldr r8, [r12, #140]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1632]
	ldr r8, [r12, #144]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1636]
	ldr r8, [r12, #148]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1640]
	ldr r8, [r12, #152]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1644]
	ldr r8, [r12, #156]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	sub r5, r3, #1
	mov r9, r5
	ldr r5, [r12, #1600]
	ldr r4, [r12, #1604]
	orr r5, r5, r4
	ldr r4, [r12, #1608]
	orr r5, r5, r4
	ldr r4, [r12, #1612]
	orr r5, r5, r4
	ldr r4, [r12, #1616]
	orr r5, r5, r4
	ldr r4, [r12, #1620]
	orr r5, r5, r4
	ldr r4, [r12, #1624]
	orr r5, r5, r4
	ldr r4, [r12, #1628]
	orr r5, r5, r4
	ldr r4, [r12, #1632]
	orr r5, r5, r4
	ldr r4, [r12, #1636]
	orr r5, r5, r4
	ldr r4, [r12, #1640]
	orr r5, r5, r4
	ldr r4, [r12, #1644]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r5, r5, r9
	ldr r4, [r12, #2176]
	and r4, r4, r5
	str r4, [r12, #2176]
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #1552]
	ldr r8, [r12, #112]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1556]
	ldr r8, [r12, #116]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1560]
	ldr r8, [r12, #120]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1564]
	ldr r8, [r12, #124]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1568]
	ldr r8, [r12, #128]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1572]
	ldr r8, [r12, #132]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1576]
	ldr r8, [r12, #136]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1580]
	ldr r8, [r12, #140]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1584]
	ldr r8, [r12, #144]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1588]
	ldr r8, [r12, #148]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1592]
	ldr r8, [r12, #152]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	ldr r7, [r12, #1596]
	ldr r8, [r12, #156]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r6
	sub r4, r4, r5
	add r4, r4, r3
	lsr r3, r4, #16
	sub r5, r3, #1
	mov r9, r5
	ldr r5, [r12, #1552]
	ldr r4, [r12, #1556]
	orr r5, r5, r4
	ldr r4, [r12, #1560]
	orr r5, r5, r4
	ldr r4, [r12, #1564]
	orr r5, r5, r4
	ldr r4, [r12, #1568]
	orr r5, r5, r4
	ldr r4, [r12, #1572]
	orr r5, r5, r4
	ldr r4, [r12, #1576]
	orr r5, r5, r4
	ldr r4, [r12, #1580]
	orr r5, r5, r4
	ldr r4, [r12, #1584]
	orr r5, r5, r4
	ldr r4, [r12, #1588]
	orr r5, r5, r4
	ldr r4, [r12, #1592]
	orr r5, r5, r4
	ldr r4, [r12, #1596]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r5, r5, r9
	ldr r4, [r12, #2176]
	and r4, r4, r5
	str r4, [r12, #2176]
	ldr r5, [r12, #1792]
	ldr r4, [r12, #1796]
	orr r5, r5, r4
	ldr r4, [r12, #1800]
	orr r5, r5, r4
	ldr r4, [r12, #1804]
	orr r5, r5, r4
	ldr r4, [r12, #1808]
	orr r5, r5, r4
	ldr r4, [r12, #1812]
	orr r5, r5, r4
	ldr r4, [r12, #1816]
	orr r5, r5, r4
	ldr r4, [r12, #1820]
	orr r5, r5, r4
	ldr r4, [r12, #1824]
	orr r5, r5, r4
	ldr r4, [r12, #1828]
	orr r5, r5, r4
	ldr r4, [r12, #1832]
	orr r5, r5, r4
	ldr r4, [r12, #1836]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #2176]
	and r4, r4, r5
	str r4, [r12, #2176]
	ldr r4, [r12, #592]
	str r4, [r12, #1456]
	ldr r4, [r12, #596]
	str r4, [r12, #1460]
	ldr r4, [r12, #600]
	str r4, [r12, #1464]
	ldr r4, [r12, #604]
	str r4, [r12, #1468]
	ldr r4, [r12, #608]
	str r4, [r12, #1472]
	ldr r4, [r12, #612]
	str r4, [r12, #1476]
	ldr r4, [r12, #616]
	str r4, [r12, #1480]
	ldr r4, [r12, #620]
	str r4, [r12, #1484]
	ldr r4, [r12, #624]
	str r4, [r12, #1488]
	ldr r4, [r12, #628]
	str r4, [r12, #1492]
	ldr r4, [r12, #632]
	str r4, [r12, #1496]
	ldr r4, [r12, #636]
	str r4, [r12, #1500]
	mov r11, #384
25:
	sub r11, r11, #1
	mov r10, lr
	mov r0, r12
	movw r1, #1456
	movw r2, #1456
	movw r3, #1456
	bl {vg_brainpoolp384r1_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1504
	movw r2, #1456
	movw r3, #1840
	bl {vg_brainpoolp384r1_mul_mod_n_umaal}
	mov lr, r10
	add r4, r12, r11
	add r4, r4, #4096
	ldrb r4, [r4, #768]
	mov r5, #0
	sub r10, r5, r4
	ldr r4, [r12, #1456]
	ldr r5, [r12, #1504]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1456]
	ldr r4, [r12, #1460]
	ldr r5, [r12, #1508]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1460]
	ldr r4, [r12, #1464]
	ldr r5, [r12, #1512]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1464]
	ldr r4, [r12, #1468]
	ldr r5, [r12, #1516]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1468]
	ldr r4, [r12, #1472]
	ldr r5, [r12, #1520]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1472]
	ldr r4, [r12, #1476]
	ldr r5, [r12, #1524]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1476]
	ldr r4, [r12, #1480]
	ldr r5, [r12, #1528]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1480]
	ldr r4, [r12, #1484]
	ldr r5, [r12, #1532]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1484]
	ldr r4, [r12, #1488]
	ldr r5, [r12, #1536]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1488]
	ldr r4, [r12, #1492]
	ldr r5, [r12, #1540]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1492]
	ldr r4, [r12, #1496]
	ldr r5, [r12, #1544]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1496]
	ldr r4, [r12, #1500]
	ldr r5, [r12, #1548]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1500]
	cmp r11, #0
	bne 25b
	mov r10, lr
	mov r0, r12
	movw r1, #1888
	movw r2, #1792
	movw r3, #544
	bl {vg_brainpoolp384r1_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1936
	movw r2, #1600
	movw r3, #544
	bl {vg_brainpoolp384r1_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1984
	movw r2, #1648
	movw r3, #544
	bl {vg_brainpoolp384r1_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2032
	movw r2, #1888
	movw r3, #1936
	bl {vg_brainpoolp384r1_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2032
	movw r2, #2032
	movw r3, #1984
	bl {vg_brainpoolp384r1_add_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2080
	movw r2, #1456
	movw r3, #2032
	bl {vg_brainpoolp384r1_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2128
	movw r2, #2080
	movw r3, #256
	bl {vg_brainpoolp384r1_mul_mod_n_umaal}
	mov lr, r10
	ldr r5, [r12, #2128]
	ldr r4, [r12, #2132]
	orr r5, r5, r4
	ldr r4, [r12, #2136]
	orr r5, r5, r4
	ldr r4, [r12, #2140]
	orr r5, r5, r4
	ldr r4, [r12, #2144]
	orr r5, r5, r4
	ldr r4, [r12, #2148]
	orr r5, r5, r4
	ldr r4, [r12, #2152]
	orr r5, r5, r4
	ldr r4, [r12, #2156]
	orr r5, r5, r4
	ldr r4, [r12, #2160]
	orr r5, r5, r4
	ldr r4, [r12, #2164]
	orr r5, r5, r4
	ldr r4, [r12, #2168]
	orr r5, r5, r4
	ldr r4, [r12, #2172]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #2176]
	and r4, r4, r5
	str r4, [r12, #2176]
	ldr r10, [r12, #2176]
	ldr r4, [r12, #1792]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #44]
	ldr r4, [r12, #1796]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #40]
	ldr r4, [r12, #1800]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #36]
	ldr r4, [r12, #1804]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #32]
	ldr r4, [r12, #1808]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #28]
	ldr r4, [r12, #1812]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #24]
	ldr r4, [r12, #1816]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #20]
	ldr r4, [r12, #1820]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #16]
	ldr r4, [r12, #1824]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #12]
	ldr r4, [r12, #1828]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #8]
	ldr r4, [r12, #1832]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #4]
	ldr r4, [r12, #1836]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #0]
	ldr r4, [r12, #2128]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #92]
	ldr r4, [r12, #2132]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #88]
	ldr r4, [r12, #2136]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #84]
	ldr r4, [r12, #2140]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #80]
	ldr r4, [r12, #2144]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #76]
	ldr r4, [r12, #2148]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #72]
	ldr r4, [r12, #2152]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #68]
	ldr r4, [r12, #2156]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #64]
	ldr r4, [r12, #2160]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #60]
	ldr r4, [r12, #2164]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #56]
	ldr r4, [r12, #2168]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #52]
	ldr r4, [r12, #2172]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #48]
	and r0, r10, #1
	ldr r4, [r12, #0]
	ldr r5, [r12, #4]
	ldr r6, [r12, #8]
	ldr r7, [r12, #12]
	ldr r8, [r12, #16]
	ldr r9, [r12, #20]
	ldr r10, [r12, #24]
	ldr r11, [r12, #28]
	ldr lr, [r12, #32]
	bx lr
	.p2align 5
