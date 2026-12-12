// The functions of `src/internal/vg_p521_mul_g_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul_g_umaal:
	mov r12, r0
	str r4, [r12, #2232]
	str r5, [r12, #2236]
	str r6, [r12, #2240]
	str r7, [r12, #2244]
	str r8, [r12, #2248]
	str r9, [r12, #2252]
	str r11, [r12, #2260]
	str lr, [r12, #2264]
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1504
	movw r2, #2296
	movw r3, #784
	bl {vg_p521_mul_mod_n_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1504
	movw r2, #1504
	movw r3, #352
	bl {vg_p521_mul_mod_n_umaal}
	mov lr, r10
	movw r4, #52731
	movt r4, #46947
	str r4, [r12, #1288]
	movw r4, #9328
	movt r4, #41544
	str r4, [r12, #1292]
	movw r4, #56360
	movt r4, #47921
	str r4, [r12, #1296]
	movw r4, #6947
	movt r4, #57893
	str r4, [r12, #1300]
	movw r4, #11543
	movt r4, #33915
	str r4, [r12, #1304]
	movw r4, #65371
	movt r4, #16409
	str r4, [r12, #1308]
	movw r4, #13514
	movt r4, #8296
	str r4, [r12, #1312]
	movw r4, #48190
	movt r4, #55100
	str r4, [r12, #1316]
	movw r4, #2
	movt r4, #0
	str r4, [r12, #1320]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1324]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1328]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1332]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1336]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1340]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1344]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1348]
	movw r4, #32512
	movt r4, #0
	str r4, [r12, #1352]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1356]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1360]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1364]
	mov r6, #0
	ldr r4, [r12, #1288]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1504]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2152]
	ldr r4, [r12, #1292]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1508]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2156]
	ldr r4, [r12, #1296]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1512]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2160]
	ldr r4, [r12, #1300]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1516]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2164]
	ldr r4, [r12, #1304]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1520]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2168]
	ldr r4, [r12, #1308]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1524]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2172]
	ldr r4, [r12, #1312]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1528]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2176]
	ldr r4, [r12, #1316]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1532]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2180]
	ldr r4, [r12, #1320]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1536]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2184]
	ldr r4, [r12, #1324]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1540]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2188]
	ldr r4, [r12, #1328]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1544]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2192]
	ldr r4, [r12, #1332]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1548]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2196]
	ldr r4, [r12, #1336]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1552]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2200]
	ldr r4, [r12, #1340]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1556]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2204]
	ldr r4, [r12, #1344]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1560]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2208]
	ldr r4, [r12, #1348]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1564]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2212]
	ldr r4, [r12, #1352]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1568]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2216]
	ldr r4, [r12, #1356]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1572]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #2220]
	ldr r4, [r12, #1360]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	str r4, [r12, #2224]
	ldr r4, [r12, #1364]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	str r4, [r12, #2228]
	mov r11, #80
20:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #2152]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #1728]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #1729]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #1730]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #1731]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #1732]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #1733]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #1734]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #1735]
	cmp r11, #0
	bne 20b
	movw r4, #25479
	movt r4, #44632
	str r4, [r12, #2152]
	movw r4, #25935
	movt r4, #32788
	str r4, [r12, #2156]
	movw r4, #43039
	movt r4, #59957
	str r4, [r12, #2160]
	movw r4, #41615
	movt r4, #30967
	str r4, [r12, #2164]
	movw r4, #38426
	movt r4, #50206
	str r4, [r12, #2168]
	movw r4, #47599
	movt r4, #33690
	str r4, [r12, #2172]
	movw r4, #55519
	movt r4, #24221
	str r4, [r12, #2176]
	movw r4, #10592
	movt r4, #48523
	str r4, [r12, #2180]
	movw r4, #16201
	movt r4, #43254
	str r4, [r12, #2184]
	movw r4, #3228
	movt r4, #61611
	str r4, [r12, #2188]
	movw r4, #30852
	movt r4, #51399
	str r4, [r12, #2192]
	movw r4, #23108
	movt r4, #63964
	str r4, [r12, #2196]
	movw r4, #55690
	movt r4, #11724
	str r4, [r12, #2200]
	movw r4, #27961
	movt r4, #30545
	str r4, [r12, #2204]
	movw r4, #17056
	movt r4, #53339
	str r4, [r12, #2208]
	movw r4, #19728
	movt r4, #4041
	str r4, [r12, #2212]
	movw r4, #77
	movt r4, #0
	str r4, [r12, #2216]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #2220]
	mov r11, #4194304
	add r11, r11, #44
21:
22:
	sub r11, r11, #1
	and r6, r11, #255
	mov r4, #12
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	add r4, r4, #4096
	mov r9, #0
	add r9, r9, r9
	ldrb r5, [r4, #1736]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #1734]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #1732]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #1730]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #1728]
	add r9, r9, r5
	ldrb r10, [r4, #1738]
	sub r10, r10, #1
	lsr r10, r10, #27
	eor r9, r9, r10
	add r9, r9, #1
	movw r8, #:lower16:({VG_P521_HCOMB}
	movt r8, #:upper16:({VG_P521_HCOMB}
2:
	add r8, pc
3:
	mov r4, #4608
	mul r4, r4, r6
	add r8, r8, r4
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1504]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1508]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1512]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1516]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1520]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1524]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1528]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1532]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1536]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1540]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1544]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1548]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1552]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1556]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1560]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1564]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1568]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1572]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1576]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1580]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1584]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1588]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1592]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1596]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1600]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1604]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1608]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1612]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1616]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1620]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1624]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1628]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1632]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1636]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1640]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1644]
	mov r7, #1
23:
	eor r10, r9, r7
	sub r10, r10, #1
	lsr r10, r10, #31
	mov r5, #0
	sub r10, r5, r10
	ldr r4, [r12, #1504]
	ldr r5, [r8, #0]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1504]
	ldr r4, [r12, #1508]
	ldr r5, [r8, #4]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1508]
	ldr r4, [r12, #1512]
	ldr r5, [r8, #8]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1512]
	ldr r4, [r12, #1516]
	ldr r5, [r8, #12]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1516]
	ldr r4, [r12, #1520]
	ldr r5, [r8, #16]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1520]
	ldr r4, [r12, #1524]
	ldr r5, [r8, #20]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1524]
	ldr r4, [r12, #1528]
	ldr r5, [r8, #24]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1528]
	ldr r4, [r12, #1532]
	ldr r5, [r8, #28]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1532]
	ldr r4, [r12, #1536]
	ldr r5, [r8, #32]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1536]
	ldr r4, [r12, #1540]
	ldr r5, [r8, #36]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1540]
	ldr r4, [r12, #1544]
	ldr r5, [r8, #40]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1544]
	ldr r4, [r12, #1548]
	ldr r5, [r8, #44]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1548]
	ldr r4, [r12, #1552]
	ldr r5, [r8, #48]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1552]
	ldr r4, [r12, #1556]
	ldr r5, [r8, #52]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1556]
	ldr r4, [r12, #1560]
	ldr r5, [r8, #56]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1560]
	ldr r4, [r12, #1564]
	ldr r5, [r8, #60]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1564]
	ldr r4, [r12, #1568]
	ldr r5, [r8, #64]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1568]
	ldr r4, [r12, #1572]
	ldr r5, [r8, #68]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1572]
	ldr r4, [r12, #1576]
	ldr r5, [r8, #72]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1576]
	ldr r4, [r12, #1580]
	ldr r5, [r8, #76]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1580]
	ldr r4, [r12, #1584]
	ldr r5, [r8, #80]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1584]
	ldr r4, [r12, #1588]
	ldr r5, [r8, #84]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1588]
	ldr r4, [r12, #1592]
	ldr r5, [r8, #88]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1592]
	ldr r4, [r12, #1596]
	ldr r5, [r8, #92]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1596]
	ldr r4, [r12, #1600]
	ldr r5, [r8, #96]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1600]
	ldr r4, [r12, #1604]
	ldr r5, [r8, #100]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1604]
	ldr r4, [r12, #1608]
	ldr r5, [r8, #104]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1608]
	ldr r4, [r12, #1612]
	ldr r5, [r8, #108]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1612]
	ldr r4, [r12, #1616]
	ldr r5, [r8, #112]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1616]
	ldr r4, [r12, #1620]
	ldr r5, [r8, #116]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1620]
	ldr r4, [r12, #1624]
	ldr r5, [r8, #120]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1624]
	ldr r4, [r12, #1628]
	ldr r5, [r8, #124]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1628]
	ldr r4, [r12, #1632]
	ldr r5, [r8, #128]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1632]
	ldr r4, [r12, #1636]
	ldr r5, [r8, #132]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1636]
	ldr r4, [r12, #1640]
	ldr r5, [r8, #136]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1640]
	ldr r4, [r12, #1644]
	ldr r5, [r8, #140]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1644]
	add r8, r8, #144
	add r7, r7, #1
	cmp r7, #33
	bne 23b
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1648]
	movw r4, #0
	movt r4, #128
	str r4, [r12, #1652]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1656]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1660]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1664]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1668]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1672]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1676]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1680]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1684]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1688]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1692]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1696]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1700]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1704]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1708]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1712]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1716]
	eor r10, r9, #0
	sub r10, r10, #1
	lsr r10, r10, #31
	mov r5, #0
	sub r10, r5, r10
	ldr r4, [r12, #1576]
	ldr r5, [r12, #1648]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1576]
	ldr r4, [r12, #1580]
	ldr r5, [r12, #1652]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1580]
	ldr r4, [r12, #1584]
	ldr r5, [r12, #1656]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1584]
	ldr r4, [r12, #1588]
	ldr r5, [r12, #1660]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1588]
	ldr r4, [r12, #1592]
	ldr r5, [r12, #1664]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1592]
	ldr r4, [r12, #1596]
	ldr r5, [r12, #1668]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1596]
	ldr r4, [r12, #1600]
	ldr r5, [r12, #1672]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1600]
	ldr r4, [r12, #1604]
	ldr r5, [r12, #1676]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1604]
	ldr r4, [r12, #1608]
	ldr r5, [r12, #1680]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1608]
	ldr r4, [r12, #1612]
	ldr r5, [r12, #1684]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1612]
	ldr r4, [r12, #1616]
	ldr r5, [r12, #1688]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1616]
	ldr r4, [r12, #1620]
	ldr r5, [r12, #1692]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1620]
	ldr r4, [r12, #1624]
	ldr r5, [r12, #1696]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1624]
	ldr r4, [r12, #1628]
	ldr r5, [r12, #1700]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1628]
	ldr r4, [r12, #1632]
	ldr r5, [r12, #1704]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1632]
	ldr r4, [r12, #1636]
	ldr r5, [r12, #1708]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1636]
	ldr r4, [r12, #1640]
	ldr r5, [r12, #1712]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1640]
	ldr r4, [r12, #1644]
	ldr r5, [r12, #1716]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1644]
	ldr r4, [r12, #1648]
	ldr r5, [r12, #280]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1648]
	ldr r4, [r12, #1652]
	ldr r5, [r12, #284]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1652]
	ldr r4, [r12, #1656]
	ldr r5, [r12, #288]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1656]
	ldr r4, [r12, #1660]
	ldr r5, [r12, #292]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1660]
	ldr r4, [r12, #1664]
	ldr r5, [r12, #296]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1664]
	ldr r4, [r12, #1668]
	ldr r5, [r12, #300]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1668]
	ldr r4, [r12, #1672]
	ldr r5, [r12, #304]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1672]
	ldr r4, [r12, #1676]
	ldr r5, [r12, #308]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1676]
	ldr r4, [r12, #1680]
	ldr r5, [r12, #312]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1680]
	ldr r4, [r12, #1684]
	ldr r5, [r12, #316]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1684]
	ldr r4, [r12, #1688]
	ldr r5, [r12, #320]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1688]
	ldr r4, [r12, #1692]
	ldr r5, [r12, #324]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1692]
	ldr r4, [r12, #1696]
	ldr r5, [r12, #328]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1696]
	ldr r4, [r12, #1700]
	ldr r5, [r12, #332]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1700]
	ldr r4, [r12, #1704]
	ldr r5, [r12, #336]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1704]
	ldr r4, [r12, #1708]
	ldr r5, [r12, #340]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1708]
	ldr r4, [r12, #1712]
	ldr r5, [r12, #344]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1712]
	ldr r4, [r12, #1716]
	ldr r5, [r12, #348]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1716]
	mov r10, lr
	mov r0, r12
	movw r1, #1288
	movw r2, #280
	movw r3, #1576
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r4, #12
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	add r4, r4, #4096
	ldrb r4, [r4, #1738]
	sub r10, r4, #1
	ldr r4, [r12, #1576]
	ldr r5, [r12, #1288]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1576]
	ldr r4, [r12, #1580]
	ldr r5, [r12, #1292]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1580]
	ldr r4, [r12, #1584]
	ldr r5, [r12, #1296]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1584]
	ldr r4, [r12, #1588]
	ldr r5, [r12, #1300]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1588]
	ldr r4, [r12, #1592]
	ldr r5, [r12, #1304]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1592]
	ldr r4, [r12, #1596]
	ldr r5, [r12, #1308]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1596]
	ldr r4, [r12, #1600]
	ldr r5, [r12, #1312]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1600]
	ldr r4, [r12, #1604]
	ldr r5, [r12, #1316]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1604]
	ldr r4, [r12, #1608]
	ldr r5, [r12, #1320]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1608]
	ldr r4, [r12, #1612]
	ldr r5, [r12, #1324]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1612]
	ldr r4, [r12, #1616]
	ldr r5, [r12, #1328]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1616]
	ldr r4, [r12, #1620]
	ldr r5, [r12, #1332]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1620]
	ldr r4, [r12, #1624]
	ldr r5, [r12, #1336]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1624]
	ldr r4, [r12, #1628]
	ldr r5, [r12, #1340]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1628]
	ldr r4, [r12, #1632]
	ldr r5, [r12, #1344]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1632]
	ldr r4, [r12, #1636]
	ldr r5, [r12, #1348]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1636]
	ldr r4, [r12, #1640]
	ldr r5, [r12, #1352]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1640]
	ldr r4, [r12, #1644]
	ldr r5, [r12, #1356]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1644]
	mov r4, #4194304
	add r4, r4, #43
	cmp r11, r4
	beq 24f
	mov r10, lr
	mov r0, r12
	movw r1, #1720
	movw r2, #1504
	movw r3, #3448
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1792
	movw r2, #1576
	movw r3, #1216
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1720
	movw r2, #1720
	movw r3, #3304
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1792
	movw r2, #1792
	movw r3, #3376
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1864
	movw r2, #1720
	movw r3, #1720
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1936
	movw r2, #1720
	movw r3, #1864
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2008
	movw r2, #3304
	movw r3, #1864
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3448
	movw r2, #3448
	movw r3, #1864
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1216
	movw r2, #1216
	movw r3, #1936
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3304
	movw r2, #1792
	movw r3, #1792
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3304
	movw r2, #3304
	movw r3, #1936
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3304
	movw r2, #3304
	movw r3, #2008
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3304
	movw r2, #3304
	movw r3, #2008
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2008
	movw r2, #2008
	movw r3, #3304
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2008
	movw r2, #1792
	movw r3, #2008
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1936
	movw r2, #3376
	movw r3, #1936
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3376
	movw r2, #2008
	movw r3, #1936
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	b 25f
24:
	ldr r4, [r12, #1504]
	str r4, [r12, #3304]
	ldr r4, [r12, #1508]
	str r4, [r12, #3308]
	ldr r4, [r12, #1512]
	str r4, [r12, #3312]
	ldr r4, [r12, #1516]
	str r4, [r12, #3316]
	ldr r4, [r12, #1520]
	str r4, [r12, #3320]
	ldr r4, [r12, #1524]
	str r4, [r12, #3324]
	ldr r4, [r12, #1528]
	str r4, [r12, #3328]
	ldr r4, [r12, #1532]
	str r4, [r12, #3332]
	ldr r4, [r12, #1536]
	str r4, [r12, #3336]
	ldr r4, [r12, #1540]
	str r4, [r12, #3340]
	ldr r4, [r12, #1544]
	str r4, [r12, #3344]
	ldr r4, [r12, #1548]
	str r4, [r12, #3348]
	ldr r4, [r12, #1552]
	str r4, [r12, #3352]
	ldr r4, [r12, #1556]
	str r4, [r12, #3356]
	ldr r4, [r12, #1560]
	str r4, [r12, #3360]
	ldr r4, [r12, #1564]
	str r4, [r12, #3364]
	ldr r4, [r12, #1568]
	str r4, [r12, #3368]
	ldr r4, [r12, #1572]
	str r4, [r12, #3372]
	ldr r4, [r12, #1576]
	str r4, [r12, #3376]
	ldr r4, [r12, #1580]
	str r4, [r12, #3380]
	ldr r4, [r12, #1584]
	str r4, [r12, #3384]
	ldr r4, [r12, #1588]
	str r4, [r12, #3388]
	ldr r4, [r12, #1592]
	str r4, [r12, #3392]
	ldr r4, [r12, #1596]
	str r4, [r12, #3396]
	ldr r4, [r12, #1600]
	str r4, [r12, #3400]
	ldr r4, [r12, #1604]
	str r4, [r12, #3404]
	ldr r4, [r12, #1608]
	str r4, [r12, #3408]
	ldr r4, [r12, #1612]
	str r4, [r12, #3412]
	ldr r4, [r12, #1616]
	str r4, [r12, #3416]
	ldr r4, [r12, #1620]
	str r4, [r12, #3420]
	ldr r4, [r12, #1624]
	str r4, [r12, #3424]
	ldr r4, [r12, #1628]
	str r4, [r12, #3428]
	ldr r4, [r12, #1632]
	str r4, [r12, #3432]
	ldr r4, [r12, #1636]
	str r4, [r12, #3436]
	ldr r4, [r12, #1640]
	str r4, [r12, #3440]
	ldr r4, [r12, #1644]
	str r4, [r12, #3444]
	ldr r4, [r12, #1648]
	str r4, [r12, #3448]
	ldr r4, [r12, #1652]
	str r4, [r12, #3452]
	ldr r4, [r12, #1656]
	str r4, [r12, #3456]
	ldr r4, [r12, #1660]
	str r4, [r12, #3460]
	ldr r4, [r12, #1664]
	str r4, [r12, #3464]
	ldr r4, [r12, #1668]
	str r4, [r12, #3468]
	ldr r4, [r12, #1672]
	str r4, [r12, #3472]
	ldr r4, [r12, #1676]
	str r4, [r12, #3476]
	ldr r4, [r12, #1680]
	str r4, [r12, #3480]
	ldr r4, [r12, #1684]
	str r4, [r12, #3484]
	ldr r4, [r12, #1688]
	str r4, [r12, #3488]
	ldr r4, [r12, #1692]
	str r4, [r12, #3492]
	ldr r4, [r12, #1696]
	str r4, [r12, #3496]
	ldr r4, [r12, #1700]
	str r4, [r12, #3500]
	ldr r4, [r12, #1704]
	str r4, [r12, #3504]
	ldr r4, [r12, #1708]
	str r4, [r12, #3508]
	ldr r4, [r12, #1712]
	str r4, [r12, #3512]
	ldr r4, [r12, #1716]
	str r4, [r12, #3516]
	ldr r4, [r12, #1648]
	str r4, [r12, #1216]
	ldr r4, [r12, #1652]
	str r4, [r12, #1220]
	ldr r4, [r12, #1656]
	str r4, [r12, #1224]
	ldr r4, [r12, #1660]
	str r4, [r12, #1228]
	ldr r4, [r12, #1664]
	str r4, [r12, #1232]
	ldr r4, [r12, #1668]
	str r4, [r12, #1236]
	ldr r4, [r12, #1672]
	str r4, [r12, #1240]
	ldr r4, [r12, #1676]
	str r4, [r12, #1244]
	ldr r4, [r12, #1680]
	str r4, [r12, #1248]
	ldr r4, [r12, #1684]
	str r4, [r12, #1252]
	ldr r4, [r12, #1688]
	str r4, [r12, #1256]
	ldr r4, [r12, #1692]
	str r4, [r12, #1260]
	ldr r4, [r12, #1696]
	str r4, [r12, #1264]
	ldr r4, [r12, #1700]
	str r4, [r12, #1268]
	ldr r4, [r12, #1704]
	str r4, [r12, #1272]
	ldr r4, [r12, #1708]
	str r4, [r12, #1276]
	ldr r4, [r12, #1712]
	str r4, [r12, #1280]
	ldr r4, [r12, #1716]
	str r4, [r12, #1284]
25:
	and r4, r11, #255
	cmp r4, #0
	bne 22b
	cmp r11, #0
	beq 26f
	mov r10, lr
	mov r0, r12
	movw r1, #1720
	movw r2, #3376
	movw r3, #3376
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1792
	movw r2, #1720
	movw r3, #1720
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1864
	movw r2, #1720
	movw r3, #1792
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1936
	movw r2, #3304
	movw r3, #1792
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2008
	movw r2, #3304
	movw r3, #3448
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3304
	movw r2, #3304
	movw r3, #3448
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2008
	movw r2, #2008
	movw r3, #3304
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3304
	movw r2, #2008
	movw r3, #2008
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2008
	movw r2, #3304
	movw r3, #2008
	bl {vg_p521_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3448
	movw r2, #1792
	movw r3, #3448
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1216
	movw r2, #1864
	movw r3, #1216
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3304
	movw r2, #2008
	movw r3, #2008
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3304
	movw r2, #3304
	movw r3, #1936
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3304
	movw r2, #3304
	movw r3, #1936
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1936
	movw r2, #1936
	movw r3, #3304
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1936
	movw r2, #2008
	movw r3, #1936
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1864
	movw r2, #1864
	movw r3, #3376
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3376
	movw r2, #1936
	movw r3, #1864
	bl {vg_p521_sub_mod_p_umaal}
	mov lr, r10
	sub r11, r11, #4194304
	add r11, r11, #44
	cmp r11, #0
26:
	bne 21b
	mov r10, lr
	mov r0, r12
	movw r1, #3304
	movw r2, #3304
	movw r3, #1216
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3376
	movw r2, #3376
	movw r3, #3448
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3448
	movw r2, #3448
	movw r3, #1216
	bl {vg_p521_mul_mod_p_umaal}
	mov lr, r10
	ldr r4, [r12, #3304]
	str r4, [r12, #1072]
	ldr r4, [r12, #3308]
	str r4, [r12, #1076]
	ldr r4, [r12, #3312]
	str r4, [r12, #1080]
	ldr r4, [r12, #3316]
	str r4, [r12, #1084]
	ldr r4, [r12, #3320]
	str r4, [r12, #1088]
	ldr r4, [r12, #3324]
	str r4, [r12, #1092]
	ldr r4, [r12, #3328]
	str r4, [r12, #1096]
	ldr r4, [r12, #3332]
	str r4, [r12, #1100]
	ldr r4, [r12, #3336]
	str r4, [r12, #1104]
	ldr r4, [r12, #3340]
	str r4, [r12, #1108]
	ldr r4, [r12, #3344]
	str r4, [r12, #1112]
	ldr r4, [r12, #3348]
	str r4, [r12, #1116]
	ldr r4, [r12, #3352]
	str r4, [r12, #1120]
	ldr r4, [r12, #3356]
	str r4, [r12, #1124]
	ldr r4, [r12, #3360]
	str r4, [r12, #1128]
	ldr r4, [r12, #3364]
	str r4, [r12, #1132]
	ldr r4, [r12, #3368]
	str r4, [r12, #1136]
	ldr r4, [r12, #3372]
	str r4, [r12, #1140]
	ldr r4, [r12, #3376]
	str r4, [r12, #1144]
	ldr r4, [r12, #3380]
	str r4, [r12, #1148]
	ldr r4, [r12, #3384]
	str r4, [r12, #1152]
	ldr r4, [r12, #3388]
	str r4, [r12, #1156]
	ldr r4, [r12, #3392]
	str r4, [r12, #1160]
	ldr r4, [r12, #3396]
	str r4, [r12, #1164]
	ldr r4, [r12, #3400]
	str r4, [r12, #1168]
	ldr r4, [r12, #3404]
	str r4, [r12, #1172]
	ldr r4, [r12, #3408]
	str r4, [r12, #1176]
	ldr r4, [r12, #3412]
	str r4, [r12, #1180]
	ldr r4, [r12, #3416]
	str r4, [r12, #1184]
	ldr r4, [r12, #3420]
	str r4, [r12, #1188]
	ldr r4, [r12, #3424]
	str r4, [r12, #1192]
	ldr r4, [r12, #3428]
	str r4, [r12, #1196]
	ldr r4, [r12, #3432]
	str r4, [r12, #1200]
	ldr r4, [r12, #3436]
	str r4, [r12, #1204]
	ldr r4, [r12, #3440]
	str r4, [r12, #1208]
	ldr r4, [r12, #3444]
	str r4, [r12, #1212]
	ldr r4, [r12, #3448]
	str r4, [r12, #1216]
	ldr r4, [r12, #3452]
	str r4, [r12, #1220]
	ldr r4, [r12, #3456]
	str r4, [r12, #1224]
	ldr r4, [r12, #3460]
	str r4, [r12, #1228]
	ldr r4, [r12, #3464]
	str r4, [r12, #1232]
	ldr r4, [r12, #3468]
	str r4, [r12, #1236]
	ldr r4, [r12, #3472]
	str r4, [r12, #1240]
	ldr r4, [r12, #3476]
	str r4, [r12, #1244]
	ldr r4, [r12, #3480]
	str r4, [r12, #1248]
	ldr r4, [r12, #3484]
	str r4, [r12, #1252]
	ldr r4, [r12, #3488]
	str r4, [r12, #1256]
	ldr r4, [r12, #3492]
	str r4, [r12, #1260]
	ldr r4, [r12, #3496]
	str r4, [r12, #1264]
	ldr r4, [r12, #3500]
	str r4, [r12, #1268]
	ldr r4, [r12, #3504]
	str r4, [r12, #1272]
	ldr r4, [r12, #3508]
	str r4, [r12, #1276]
	ldr r4, [r12, #3512]
	str r4, [r12, #1280]
	ldr r4, [r12, #3516]
	str r4, [r12, #1284]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1648]
	movw r4, #0
	movt r4, #128
	str r4, [r12, #1652]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1656]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1660]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1664]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1668]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1672]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1676]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1680]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1684]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1688]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1692]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1696]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1700]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1704]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1708]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1712]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1716]
	ldr r5, [r12, #1216]
	ldr r4, [r12, #1220]
	orr r5, r5, r4
	ldr r4, [r12, #1224]
	orr r5, r5, r4
	ldr r4, [r12, #1228]
	orr r5, r5, r4
	ldr r4, [r12, #1232]
	orr r5, r5, r4
	ldr r4, [r12, #1236]
	orr r5, r5, r4
	ldr r4, [r12, #1240]
	orr r5, r5, r4
	ldr r4, [r12, #1244]
	orr r5, r5, r4
	ldr r4, [r12, #1248]
	orr r5, r5, r4
	ldr r4, [r12, #1252]
	orr r5, r5, r4
	ldr r4, [r12, #1256]
	orr r5, r5, r4
	ldr r4, [r12, #1260]
	orr r5, r5, r4
	ldr r4, [r12, #1264]
	orr r5, r5, r4
	ldr r4, [r12, #1268]
	orr r5, r5, r4
	ldr r4, [r12, #1272]
	orr r5, r5, r4
	ldr r4, [r12, #1276]
	orr r5, r5, r4
	ldr r4, [r12, #1280]
	orr r5, r5, r4
	ldr r4, [r12, #1284]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r4, #0
	sub r10, r4, r5
	sub r10, r10, #1
	ldr r4, [r12, #1144]
	ldr r5, [r12, #1648]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1144]
	ldr r4, [r12, #1148]
	ldr r5, [r12, #1652]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1148]
	ldr r4, [r12, #1152]
	ldr r5, [r12, #1656]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1152]
	ldr r4, [r12, #1156]
	ldr r5, [r12, #1660]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1156]
	ldr r4, [r12, #1160]
	ldr r5, [r12, #1664]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1160]
	ldr r4, [r12, #1164]
	ldr r5, [r12, #1668]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1164]
	ldr r4, [r12, #1168]
	ldr r5, [r12, #1672]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1168]
	ldr r4, [r12, #1172]
	ldr r5, [r12, #1676]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1172]
	ldr r4, [r12, #1176]
	ldr r5, [r12, #1680]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1176]
	ldr r4, [r12, #1180]
	ldr r5, [r12, #1684]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1180]
	ldr r4, [r12, #1184]
	ldr r5, [r12, #1688]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1184]
	ldr r4, [r12, #1188]
	ldr r5, [r12, #1692]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1188]
	ldr r4, [r12, #1192]
	ldr r5, [r12, #1696]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1192]
	ldr r4, [r12, #1196]
	ldr r5, [r12, #1700]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1196]
	ldr r4, [r12, #1200]
	ldr r5, [r12, #1704]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1200]
	ldr r4, [r12, #1204]
	ldr r5, [r12, #1708]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1204]
	ldr r4, [r12, #1208]
	ldr r5, [r12, #1712]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1208]
	ldr r4, [r12, #1212]
	ldr r5, [r12, #1716]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1212]
	mov r10, lr
	ldr r4, [r12, #2232]
	ldr r5, [r12, #2236]
	ldr r6, [r12, #2240]
	ldr r7, [r12, #2244]
	ldr r8, [r12, #2248]
	ldr r9, [r12, #2252]
	ldr r11, [r12, #2260]
	ldr lr, [r12, #2264]
	bx lr
	.p2align 5
