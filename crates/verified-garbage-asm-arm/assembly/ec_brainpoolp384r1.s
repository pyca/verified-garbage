// The functions of `src/ec_brainpoolp384r1.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp384r1_public_key:
	mov r12, r2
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
	ldr r4, [r1, #44]
	rev r4, r4
	str r4, [r12, #1552]
	ldr r4, [r1, #40]
	rev r4, r4
	str r4, [r12, #1556]
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #1560]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #1564]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #1568]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #1572]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #1576]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #1580]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #1584]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #1588]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #1592]
	ldr r4, [r1, #0]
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
	ldr r4, [r1, #44]
	rev r4, r4
	str r4, [r12, #1648]
	ldr r4, [r1, #40]
	rev r4, r4
	str r4, [r12, #1652]
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #1656]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #1660]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #1664]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #1668]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #1672]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #1676]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #1680]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #1684]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #1688]
	ldr r4, [r1, #0]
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
	bl {vg_brainpoolp384r1_mul_g}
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
	bl {vg_brainpoolp384r1_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1504
	movw r2, #1456
	movw r3, #832
	bl {vg_brainpoolp384r1_mul_mod_p}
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
	bl {vg_brainpoolp384r1_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1744
	movw r2, #1696
	movw r3, #256
	bl {vg_brainpoolp384r1_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1888
	movw r2, #784
	movw r3, #1456
	bl {vg_brainpoolp384r1_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2128
	movw r2, #1888
	movw r3, #256
	bl {vg_brainpoolp384r1_mul_mod_p}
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
	ldr r5, [r12, #832]
	ldr r4, [r12, #836]
	orr r5, r5, r4
	ldr r4, [r12, #840]
	orr r5, r5, r4
	ldr r4, [r12, #844]
	orr r5, r5, r4
	ldr r4, [r12, #848]
	orr r5, r5, r4
	ldr r4, [r12, #852]
	orr r5, r5, r4
	ldr r4, [r12, #856]
	orr r5, r5, r4
	ldr r4, [r12, #860]
	orr r5, r5, r4
	ldr r4, [r12, #864]
	orr r5, r5, r4
	ldr r4, [r12, #868]
	orr r5, r5, r4
	ldr r4, [r12, #872]
	orr r5, r5, r4
	ldr r4, [r12, #876]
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
	mov r4, #4
	and r4, r4, r10
	strb r4, [lr, #0]
	ldr r4, [r12, #1744]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #45]
	ldr r4, [r12, #1748]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #41]
	ldr r4, [r12, #1752]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #37]
	ldr r4, [r12, #1756]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #33]
	ldr r4, [r12, #1760]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #29]
	ldr r4, [r12, #1764]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #25]
	ldr r4, [r12, #1768]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #21]
	ldr r4, [r12, #1772]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #17]
	ldr r4, [r12, #1776]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #13]
	ldr r4, [r12, #1780]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #9]
	ldr r4, [r12, #1784]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #5]
	ldr r4, [r12, #1788]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #1]
	ldr r4, [r12, #2128]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #93]
	ldr r4, [r12, #2132]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #89]
	ldr r4, [r12, #2136]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #85]
	ldr r4, [r12, #2140]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #81]
	ldr r4, [r12, #2144]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #77]
	ldr r4, [r12, #2148]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #73]
	ldr r4, [r12, #2152]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #69]
	ldr r4, [r12, #2156]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #65]
	ldr r4, [r12, #2160]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #61]
	ldr r4, [r12, #2164]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #57]
	ldr r4, [r12, #2168]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #53]
	ldr r4, [r12, #2172]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #49]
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
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 5

vg_ec_brainpoolp384r1_public_key_umaal:
	mov r12, r2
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
	ldr r4, [r1, #44]
	rev r4, r4
	str r4, [r12, #1552]
	ldr r4, [r1, #40]
	rev r4, r4
	str r4, [r12, #1556]
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #1560]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #1564]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #1568]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #1572]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #1576]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #1580]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #1584]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #1588]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #1592]
	ldr r4, [r1, #0]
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
	ldr r4, [r1, #44]
	rev r4, r4
	str r4, [r12, #1648]
	ldr r4, [r1, #40]
	rev r4, r4
	str r4, [r12, #1652]
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #1656]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #1660]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #1664]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #1668]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #1672]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #1676]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #1680]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #1684]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #1688]
	ldr r4, [r1, #0]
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
	movw r1, #1888
	movw r2, #784
	movw r3, #1456
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2128
	movw r2, #1888
	movw r3, #256
	bl {vg_brainpoolp384r1_mul_mod_p_umaal}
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
	ldr r5, [r12, #832]
	ldr r4, [r12, #836]
	orr r5, r5, r4
	ldr r4, [r12, #840]
	orr r5, r5, r4
	ldr r4, [r12, #844]
	orr r5, r5, r4
	ldr r4, [r12, #848]
	orr r5, r5, r4
	ldr r4, [r12, #852]
	orr r5, r5, r4
	ldr r4, [r12, #856]
	orr r5, r5, r4
	ldr r4, [r12, #860]
	orr r5, r5, r4
	ldr r4, [r12, #864]
	orr r5, r5, r4
	ldr r4, [r12, #868]
	orr r5, r5, r4
	ldr r4, [r12, #872]
	orr r5, r5, r4
	ldr r4, [r12, #876]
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
	mov r4, #4
	and r4, r4, r10
	strb r4, [lr, #0]
	ldr r4, [r12, #1744]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #45]
	ldr r4, [r12, #1748]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #41]
	ldr r4, [r12, #1752]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #37]
	ldr r4, [r12, #1756]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #33]
	ldr r4, [r12, #1760]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #29]
	ldr r4, [r12, #1764]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #25]
	ldr r4, [r12, #1768]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #21]
	ldr r4, [r12, #1772]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #17]
	ldr r4, [r12, #1776]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #13]
	ldr r4, [r12, #1780]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #9]
	ldr r4, [r12, #1784]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #5]
	ldr r4, [r12, #1788]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #1]
	ldr r4, [r12, #2128]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #93]
	ldr r4, [r12, #2132]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #89]
	ldr r4, [r12, #2136]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #85]
	ldr r4, [r12, #2140]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #81]
	ldr r4, [r12, #2144]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #77]
	ldr r4, [r12, #2148]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #73]
	ldr r4, [r12, #2152]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #69]
	ldr r4, [r12, #2156]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #65]
	ldr r4, [r12, #2160]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #61]
	ldr r4, [r12, #2164]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #57]
	ldr r4, [r12, #2168]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #53]
	ldr r4, [r12, #2172]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #49]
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
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 5
