// The functions of `src/internal/vg_brainpoolp512r1_mul_g_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_mul_g_umaal:
	mov r12, r0
	str r4, [r12, #1992]
	str r5, [r12, #1996]
	str r6, [r12, #2000]
	str r7, [r12, #2004]
	str r8, [r12, #2008]
	str r9, [r12, #2012]
	str r11, [r12, #2020]
	str lr, [r12, #2024]
	mov lr, r10
	movw r4, #65431
	movt r4, #25430
	str r4, [r12, #1152]
	movw r4, #27005
	movt r4, #19064
	str r4, [r12, #1156]
	movw r4, #9506
	movt r4, #63394
	str r4, [r12, #1160]
	movw r4, #11390
	movt r4, #57934
	str r4, [r12, #1164]
	movw r4, #61368
	movt r4, #32851
	str r4, [r12, #1168]
	movw r4, #40678
	movt r4, #48761
	str r4, [r12, #1172]
	movw r4, #55782
	movt r4, #45910
	str r4, [r12, #1176]
	movw r4, #41918
	movt r4, #43713
	str r4, [r12, #1180]
	movw r4, #63375
	movt r4, #36812
	str r4, [r12, #1184]
	movw r4, #25397
	movt r4, #10652
	str r4, [r12, #1188]
	movw r4, #11761
	movt r4, #19510
	str r4, [r12, #1192]
	movw r4, #29260
	movt r4, #13519
	str r4, [r12, #1196]
	movw r4, #1016
	movt r4, #52278
	str r4, [r12, #1200]
	movw r4, #6481
	movt r4, #49195
	str r4, [r12, #1204]
	movw r4, #15220
	movt r4, #9238
	str r4, [r12, #1208]
	movw r4, #25159
	movt r4, #21794
	str r4, [r12, #1212]
	mov r6, #0
	ldr r4, [r12, #2048]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1152]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1344]
	ldr r4, [r12, #2052]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1156]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1348]
	ldr r4, [r12, #2056]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1160]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1352]
	ldr r4, [r12, #2060]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1164]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1356]
	ldr r4, [r12, #2064]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1168]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1360]
	ldr r4, [r12, #2068]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1172]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1364]
	ldr r4, [r12, #2072]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1176]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1368]
	ldr r4, [r12, #2076]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1180]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1372]
	ldr r4, [r12, #2080]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1184]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1376]
	ldr r4, [r12, #2084]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1188]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1380]
	ldr r4, [r12, #2088]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1192]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1384]
	ldr r4, [r12, #2092]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1196]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1388]
	ldr r4, [r12, #2096]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1200]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1392]
	ldr r4, [r12, #2100]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1204]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1396]
	ldr r4, [r12, #2104]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1208]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1400]
	ldr r4, [r12, #2108]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1212]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1404]
	mov r10, #0
	sub r10, r10, r6
	ldr r4, [r12, #2048]
	ldr r5, [r12, #1344]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1344]
	ldr r4, [r12, #2052]
	ldr r5, [r12, #1348]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1348]
	ldr r4, [r12, #2056]
	ldr r5, [r12, #1352]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1352]
	ldr r4, [r12, #2060]
	ldr r5, [r12, #1356]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1356]
	ldr r4, [r12, #2064]
	ldr r5, [r12, #1360]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1360]
	ldr r4, [r12, #2068]
	ldr r5, [r12, #1364]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1364]
	ldr r4, [r12, #2072]
	ldr r5, [r12, #1368]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1368]
	ldr r4, [r12, #2076]
	ldr r5, [r12, #1372]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1372]
	ldr r4, [r12, #2080]
	ldr r5, [r12, #1376]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1376]
	ldr r4, [r12, #2084]
	ldr r5, [r12, #1380]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1380]
	ldr r4, [r12, #2088]
	ldr r5, [r12, #1384]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1384]
	ldr r4, [r12, #2092]
	ldr r5, [r12, #1388]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1388]
	ldr r4, [r12, #2096]
	ldr r5, [r12, #1392]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1392]
	ldr r4, [r12, #2100]
	ldr r5, [r12, #1396]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1396]
	ldr r4, [r12, #2104]
	ldr r5, [r12, #1400]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1400]
	ldr r4, [r12, #2108]
	ldr r5, [r12, #1404]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1404]
	movw r4, #32715
	movt r4, #45483
	str r4, [r12, #1152]
	movw r4, #13502
	movt r4, #9532
	str r4, [r12, #1156]
	movw r4, #4753
	movt r4, #31697
	str r4, [r12, #1160]
	movw r4, #5695
	movt r4, #28967
	str r4, [r12, #1164]
	movw r4, #63452
	movt r4, #16425
	str r4, [r12, #1168]
	movw r4, #53107
	movt r4, #24380
	str r4, [r12, #1172]
	movw r4, #27891
	movt r4, #22955
	str r4, [r12, #1176]
	movw r4, #53727
	movt r4, #54624
	str r4, [r12, #1180]
	movw r4, #31687
	movt r4, #51174
	str r4, [r12, #1184]
	movw r4, #12698
	movt r4, #38094
	str r4, [r12, #1188]
	movw r4, #5880
	movt r4, #9755
	str r4, [r12, #1192]
	movw r4, #47398
	movt r4, #6759
	str r4, [r12, #1196]
	movw r4, #508
	movt r4, #58907
	str r4, [r12, #1200]
	movw r4, #36008
	movt r4, #24597
	str r4, [r12, #1204]
	movw r4, #7610
	movt r4, #37387
	str r4, [r12, #1208]
	movw r4, #12579
	movt r4, #10897
	str r4, [r12, #1212]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1216]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1220]
	mov r6, #0
	ldr r4, [r12, #1152]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1344]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1920]
	ldr r4, [r12, #1156]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1348]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1924]
	ldr r4, [r12, #1160]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1352]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1928]
	ldr r4, [r12, #1164]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1356]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1932]
	ldr r4, [r12, #1168]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1360]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1936]
	ldr r4, [r12, #1172]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1364]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1940]
	ldr r4, [r12, #1176]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1368]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1944]
	ldr r4, [r12, #1180]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1372]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1948]
	ldr r4, [r12, #1184]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1376]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1952]
	ldr r4, [r12, #1188]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1380]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1956]
	ldr r4, [r12, #1192]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1384]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1960]
	ldr r4, [r12, #1196]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1388]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1964]
	ldr r4, [r12, #1200]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1392]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1968]
	ldr r4, [r12, #1204]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1396]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1972]
	ldr r4, [r12, #1208]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1400]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1976]
	ldr r4, [r12, #1212]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	ldr r5, [r12, #1404]
	adds r4, r4, r5
	adc r6, r6, #0
	str r4, [r12, #1980]
	ldr r4, [r12, #1216]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	str r4, [r12, #1984]
	ldr r4, [r12, #1220]
	adds r4, r4, r6
	mov r6, #0
	adc r6, r6, #0
	str r4, [r12, #1988]
	mov r11, #72
20:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #1920]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #1536]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #1537]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #1538]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #1539]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #1540]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #1541]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #1542]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #1543]
	cmp r11, #0
	bne 20b
	mov r11, #4194304
	add r11, r11, #42
21:
	mov r4, #8
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	add r4, r4, #4096
	mov r9, #0
	add r9, r9, r9
	ldrb r5, [r4, #1708]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #1706]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #1704]
	add r9, r9, r5
	ldrb r10, [r4, #1710]
	sub r10, r10, #1
	lsr r10, r10, #29
	eor r9, r9, r10
	add r9, r9, #1
	movw r8, #:lower16:({VG_BRAINPOOLP512R1_HCOMB}
	movt r8, #:upper16:({VG_BRAINPOOLP512R1_HCOMB}
2:
	add r8, pc
3:
	movw r4, #40960
	movt r4, #2
	add r8, r8, r4
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1344]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1348]
	movw r4, #0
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
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1368]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1372]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1376]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1380]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1384]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1388]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1392]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1396]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1400]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1404]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1408]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1412]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1416]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1420]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1424]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1428]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1432]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1436]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1440]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1444]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1448]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1452]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1456]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1460]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1464]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1468]
	mov r7, #1
22:
	eor r10, r9, r7
	sub r10, r10, #1
	lsr r10, r10, #31
	mov r5, #0
	sub r10, r5, r10
	ldr r4, [r12, #1344]
	ldr r5, [r8, #0]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1344]
	ldr r4, [r12, #1348]
	ldr r5, [r8, #4]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1348]
	ldr r4, [r12, #1352]
	ldr r5, [r8, #8]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1352]
	ldr r4, [r12, #1356]
	ldr r5, [r8, #12]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1356]
	ldr r4, [r12, #1360]
	ldr r5, [r8, #16]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1360]
	ldr r4, [r12, #1364]
	ldr r5, [r8, #20]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1364]
	ldr r4, [r12, #1368]
	ldr r5, [r8, #24]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1368]
	ldr r4, [r12, #1372]
	ldr r5, [r8, #28]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1372]
	ldr r4, [r12, #1376]
	ldr r5, [r8, #32]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1376]
	ldr r4, [r12, #1380]
	ldr r5, [r8, #36]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1380]
	ldr r4, [r12, #1384]
	ldr r5, [r8, #40]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1384]
	ldr r4, [r12, #1388]
	ldr r5, [r8, #44]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1388]
	ldr r4, [r12, #1392]
	ldr r5, [r8, #48]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1392]
	ldr r4, [r12, #1396]
	ldr r5, [r8, #52]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1396]
	ldr r4, [r12, #1400]
	ldr r5, [r8, #56]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1400]
	ldr r4, [r12, #1404]
	ldr r5, [r8, #60]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1404]
	ldr r4, [r12, #1408]
	ldr r5, [r8, #64]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1408]
	ldr r4, [r12, #1412]
	ldr r5, [r8, #68]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1412]
	ldr r4, [r12, #1416]
	ldr r5, [r8, #72]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1416]
	ldr r4, [r12, #1420]
	ldr r5, [r8, #76]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1420]
	ldr r4, [r12, #1424]
	ldr r5, [r8, #80]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1424]
	ldr r4, [r12, #1428]
	ldr r5, [r8, #84]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1428]
	ldr r4, [r12, #1432]
	ldr r5, [r8, #88]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1432]
	ldr r4, [r12, #1436]
	ldr r5, [r8, #92]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1436]
	ldr r4, [r12, #1440]
	ldr r5, [r8, #96]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1440]
	ldr r4, [r12, #1444]
	ldr r5, [r8, #100]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1444]
	ldr r4, [r12, #1448]
	ldr r5, [r8, #104]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1448]
	ldr r4, [r12, #1452]
	ldr r5, [r8, #108]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1452]
	ldr r4, [r12, #1456]
	ldr r5, [r8, #112]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1456]
	ldr r4, [r12, #1460]
	ldr r5, [r8, #116]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1460]
	ldr r4, [r12, #1464]
	ldr r5, [r8, #120]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1464]
	ldr r4, [r12, #1468]
	ldr r5, [r8, #124]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1468]
	add r8, r8, #128
	add r7, r7, #1
	cmp r7, #9
	bne 22b
	movw r4, #46861
	movt r4, #42949
	str r4, [r12, #1472]
	movw r4, #40873
	movt r4, #55125
	str r4, [r12, #1476]
	movw r4, #14714
	movt r4, #53885
	str r4, [r12, #1480]
	movw r4, #208
	movt r4, #55166
	str r4, [r12, #1484]
	movw r4, #32537
	movt r4, #6492
	str r4, [r12, #1488]
	movw r4, #24277
	movt r4, #20786
	str r4, [r12, #1492]
	movw r4, #38845
	movt r4, #25657
	str r4, [r12, #1496]
	movw r4, #25855
	movt r4, #33458
	str r4, [r12, #1500]
	movw r4, #63374
	movt r4, #36812
	str r4, [r12, #1504]
	movw r4, #25397
	movt r4, #10652
	str r4, [r12, #1508]
	movw r4, #11761
	movt r4, #19510
	str r4, [r12, #1512]
	movw r4, #29260
	movt r4, #13519
	str r4, [r12, #1516]
	movw r4, #1016
	movt r4, #52278
	str r4, [r12, #1520]
	movw r4, #6481
	movt r4, #49195
	str r4, [r12, #1524]
	movw r4, #15220
	movt r4, #9238
	str r4, [r12, #1528]
	movw r4, #25159
	movt r4, #21794
	str r4, [r12, #1532]
	eor r10, r9, #0
	sub r10, r10, #1
	lsr r10, r10, #31
	mov r5, #0
	sub r10, r5, r10
	ldr r4, [r12, #1408]
	ldr r5, [r12, #1472]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1408]
	ldr r4, [r12, #1412]
	ldr r5, [r12, #1476]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1412]
	ldr r4, [r12, #1416]
	ldr r5, [r12, #1480]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1416]
	ldr r4, [r12, #1420]
	ldr r5, [r12, #1484]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1420]
	ldr r4, [r12, #1424]
	ldr r5, [r12, #1488]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1424]
	ldr r4, [r12, #1428]
	ldr r5, [r12, #1492]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1428]
	ldr r4, [r12, #1432]
	ldr r5, [r12, #1496]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1432]
	ldr r4, [r12, #1436]
	ldr r5, [r12, #1500]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1436]
	ldr r4, [r12, #1440]
	ldr r5, [r12, #1504]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1440]
	ldr r4, [r12, #1444]
	ldr r5, [r12, #1508]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1444]
	ldr r4, [r12, #1448]
	ldr r5, [r12, #1512]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1448]
	ldr r4, [r12, #1452]
	ldr r5, [r12, #1516]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1452]
	ldr r4, [r12, #1456]
	ldr r5, [r12, #1520]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1456]
	ldr r4, [r12, #1460]
	ldr r5, [r12, #1524]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1460]
	ldr r4, [r12, #1464]
	ldr r5, [r12, #1528]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1464]
	ldr r4, [r12, #1468]
	ldr r5, [r12, #1532]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1468]
	ldr r4, [r12, #1472]
	ldr r5, [r12, #256]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1472]
	ldr r4, [r12, #1476]
	ldr r5, [r12, #260]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1476]
	ldr r4, [r12, #1480]
	ldr r5, [r12, #264]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1480]
	ldr r4, [r12, #1484]
	ldr r5, [r12, #268]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1484]
	ldr r4, [r12, #1488]
	ldr r5, [r12, #272]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1488]
	ldr r4, [r12, #1492]
	ldr r5, [r12, #276]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1492]
	ldr r4, [r12, #1496]
	ldr r5, [r12, #280]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1496]
	ldr r4, [r12, #1500]
	ldr r5, [r12, #284]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1500]
	ldr r4, [r12, #1504]
	ldr r5, [r12, #288]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1504]
	ldr r4, [r12, #1508]
	ldr r5, [r12, #292]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1508]
	ldr r4, [r12, #1512]
	ldr r5, [r12, #296]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1512]
	ldr r4, [r12, #1516]
	ldr r5, [r12, #300]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1516]
	ldr r4, [r12, #1520]
	ldr r5, [r12, #304]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1520]
	ldr r4, [r12, #1524]
	ldr r5, [r12, #308]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1524]
	ldr r4, [r12, #1528]
	ldr r5, [r12, #312]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1528]
	ldr r4, [r12, #1532]
	ldr r5, [r12, #316]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1532]
	mov r10, lr
	mov r0, r12
	movw r1, #1152
	movw r2, #256
	movw r3, #1408
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	mov r4, #8
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	add r4, r4, #4096
	ldrb r4, [r4, #1710]
	sub r10, r4, #1
	ldr r4, [r12, #1408]
	ldr r5, [r12, #1152]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1408]
	ldr r4, [r12, #1412]
	ldr r5, [r12, #1156]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1412]
	ldr r4, [r12, #1416]
	ldr r5, [r12, #1160]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1416]
	ldr r4, [r12, #1420]
	ldr r5, [r12, #1164]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1420]
	ldr r4, [r12, #1424]
	ldr r5, [r12, #1168]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1424]
	ldr r4, [r12, #1428]
	ldr r5, [r12, #1172]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1428]
	ldr r4, [r12, #1432]
	ldr r5, [r12, #1176]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1432]
	ldr r4, [r12, #1436]
	ldr r5, [r12, #1180]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1436]
	ldr r4, [r12, #1440]
	ldr r5, [r12, #1184]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1440]
	ldr r4, [r12, #1444]
	ldr r5, [r12, #1188]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1444]
	ldr r4, [r12, #1448]
	ldr r5, [r12, #1192]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1448]
	ldr r4, [r12, #1452]
	ldr r5, [r12, #1196]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1452]
	ldr r4, [r12, #1456]
	ldr r5, [r12, #1200]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1456]
	ldr r4, [r12, #1460]
	ldr r5, [r12, #1204]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1460]
	ldr r4, [r12, #1464]
	ldr r5, [r12, #1208]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1464]
	ldr r4, [r12, #1468]
	ldr r5, [r12, #1212]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1468]
	mov r4, #4194304
	add r4, r4, #42
	cmp r11, r4
	beq 23f
	mov r10, lr
	mov r0, r12
	movw r1, #1536
	movw r2, #3072
	movw r3, #3072
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1728
	movw r2, #1344
	movw r3, #1536
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1856
	movw r2, #1408
	movw r3, #3072
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1856
	movw r2, #1856
	movw r3, #1536
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1728
	movw r2, #1728
	movw r3, #2944
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1856
	movw r2, #1856
	movw r3, #3008
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1536
	movw r2, #1728
	movw r3, #1728
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1600
	movw r2, #1536
	movw r3, #1728
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1664
	movw r2, #2944
	movw r3, #1536
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1792
	movw r2, #3008
	movw r3, #1600
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3072
	movw r2, #3072
	movw r3, #1728
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2944
	movw r2, #1856
	movw r3, #1856
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2944
	movw r2, #2944
	movw r3, #1600
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2944
	movw r2, #2944
	movw r3, #1664
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2944
	movw r2, #2944
	movw r3, #1664
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3008
	movw r2, #1664
	movw r3, #2944
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3008
	movw r2, #1856
	movw r3, #3008
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3008
	movw r2, #3008
	movw r3, #1792
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	b 24f
23:
	ldr r4, [r12, #1344]
	str r4, [r12, #2944]
	ldr r4, [r12, #1348]
	str r4, [r12, #2948]
	ldr r4, [r12, #1352]
	str r4, [r12, #2952]
	ldr r4, [r12, #1356]
	str r4, [r12, #2956]
	ldr r4, [r12, #1360]
	str r4, [r12, #2960]
	ldr r4, [r12, #1364]
	str r4, [r12, #2964]
	ldr r4, [r12, #1368]
	str r4, [r12, #2968]
	ldr r4, [r12, #1372]
	str r4, [r12, #2972]
	ldr r4, [r12, #1376]
	str r4, [r12, #2976]
	ldr r4, [r12, #1380]
	str r4, [r12, #2980]
	ldr r4, [r12, #1384]
	str r4, [r12, #2984]
	ldr r4, [r12, #1388]
	str r4, [r12, #2988]
	ldr r4, [r12, #1392]
	str r4, [r12, #2992]
	ldr r4, [r12, #1396]
	str r4, [r12, #2996]
	ldr r4, [r12, #1400]
	str r4, [r12, #3000]
	ldr r4, [r12, #1404]
	str r4, [r12, #3004]
	ldr r4, [r12, #1408]
	str r4, [r12, #3008]
	ldr r4, [r12, #1412]
	str r4, [r12, #3012]
	ldr r4, [r12, #1416]
	str r4, [r12, #3016]
	ldr r4, [r12, #1420]
	str r4, [r12, #3020]
	ldr r4, [r12, #1424]
	str r4, [r12, #3024]
	ldr r4, [r12, #1428]
	str r4, [r12, #3028]
	ldr r4, [r12, #1432]
	str r4, [r12, #3032]
	ldr r4, [r12, #1436]
	str r4, [r12, #3036]
	ldr r4, [r12, #1440]
	str r4, [r12, #3040]
	ldr r4, [r12, #1444]
	str r4, [r12, #3044]
	ldr r4, [r12, #1448]
	str r4, [r12, #3048]
	ldr r4, [r12, #1452]
	str r4, [r12, #3052]
	ldr r4, [r12, #1456]
	str r4, [r12, #3056]
	ldr r4, [r12, #1460]
	str r4, [r12, #3060]
	ldr r4, [r12, #1464]
	str r4, [r12, #3064]
	ldr r4, [r12, #1468]
	str r4, [r12, #3068]
	ldr r4, [r12, #1472]
	str r4, [r12, #3072]
	ldr r4, [r12, #1476]
	str r4, [r12, #3076]
	ldr r4, [r12, #1480]
	str r4, [r12, #3080]
	ldr r4, [r12, #1484]
	str r4, [r12, #3084]
	ldr r4, [r12, #1488]
	str r4, [r12, #3088]
	ldr r4, [r12, #1492]
	str r4, [r12, #3092]
	ldr r4, [r12, #1496]
	str r4, [r12, #3096]
	ldr r4, [r12, #1500]
	str r4, [r12, #3100]
	ldr r4, [r12, #1504]
	str r4, [r12, #3104]
	ldr r4, [r12, #1508]
	str r4, [r12, #3108]
	ldr r4, [r12, #1512]
	str r4, [r12, #3112]
	ldr r4, [r12, #1516]
	str r4, [r12, #3116]
	ldr r4, [r12, #1520]
	str r4, [r12, #3120]
	ldr r4, [r12, #1524]
	str r4, [r12, #3124]
	ldr r4, [r12, #1528]
	str r4, [r12, #3128]
	ldr r4, [r12, #1532]
	str r4, [r12, #3132]
24:
25:
	sub r11, r11, #1
	mov r4, #12
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	add r4, r4, #4096
	mov r9, #0
	add r9, r9, r9
	ldrb r5, [r4, #1544]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #1542]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #1540]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #1538]
	add r9, r9, r5
	add r9, r9, r9
	ldrb r5, [r4, #1536]
	add r9, r9, r5
	ldrb r10, [r4, #1546]
	sub r10, r10, #1
	lsr r10, r10, #27
	eor r9, r9, r10
	add r9, r9, #1
	movw r8, #:lower16:({VG_BRAINPOOLP512R1_HCOMB}
	movt r8, #:upper16:({VG_BRAINPOOLP512R1_HCOMB}
2:
	add r8, pc
3:
	mov r4, #4096
	mul r4, r4, r11
	add r8, r8, r4
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1344]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1348]
	movw r4, #0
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
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1368]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1372]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1376]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1380]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1384]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1388]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1392]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1396]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1400]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1404]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1408]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1412]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1416]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1420]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1424]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1428]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1432]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1436]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1440]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1444]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1448]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1452]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1456]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1460]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1464]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1468]
	mov r7, #1
26:
	eor r10, r9, r7
	sub r10, r10, #1
	lsr r10, r10, #31
	mov r5, #0
	sub r10, r5, r10
	ldr r4, [r12, #1344]
	ldr r5, [r8, #0]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1344]
	ldr r4, [r12, #1348]
	ldr r5, [r8, #4]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1348]
	ldr r4, [r12, #1352]
	ldr r5, [r8, #8]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1352]
	ldr r4, [r12, #1356]
	ldr r5, [r8, #12]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1356]
	ldr r4, [r12, #1360]
	ldr r5, [r8, #16]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1360]
	ldr r4, [r12, #1364]
	ldr r5, [r8, #20]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1364]
	ldr r4, [r12, #1368]
	ldr r5, [r8, #24]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1368]
	ldr r4, [r12, #1372]
	ldr r5, [r8, #28]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1372]
	ldr r4, [r12, #1376]
	ldr r5, [r8, #32]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1376]
	ldr r4, [r12, #1380]
	ldr r5, [r8, #36]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1380]
	ldr r4, [r12, #1384]
	ldr r5, [r8, #40]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1384]
	ldr r4, [r12, #1388]
	ldr r5, [r8, #44]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1388]
	ldr r4, [r12, #1392]
	ldr r5, [r8, #48]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1392]
	ldr r4, [r12, #1396]
	ldr r5, [r8, #52]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1396]
	ldr r4, [r12, #1400]
	ldr r5, [r8, #56]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1400]
	ldr r4, [r12, #1404]
	ldr r5, [r8, #60]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1404]
	ldr r4, [r12, #1408]
	ldr r5, [r8, #64]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1408]
	ldr r4, [r12, #1412]
	ldr r5, [r8, #68]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1412]
	ldr r4, [r12, #1416]
	ldr r5, [r8, #72]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1416]
	ldr r4, [r12, #1420]
	ldr r5, [r8, #76]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1420]
	ldr r4, [r12, #1424]
	ldr r5, [r8, #80]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1424]
	ldr r4, [r12, #1428]
	ldr r5, [r8, #84]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1428]
	ldr r4, [r12, #1432]
	ldr r5, [r8, #88]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1432]
	ldr r4, [r12, #1436]
	ldr r5, [r8, #92]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1436]
	ldr r4, [r12, #1440]
	ldr r5, [r8, #96]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1440]
	ldr r4, [r12, #1444]
	ldr r5, [r8, #100]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1444]
	ldr r4, [r12, #1448]
	ldr r5, [r8, #104]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1448]
	ldr r4, [r12, #1452]
	ldr r5, [r8, #108]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1452]
	ldr r4, [r12, #1456]
	ldr r5, [r8, #112]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1456]
	ldr r4, [r12, #1460]
	ldr r5, [r8, #116]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1460]
	ldr r4, [r12, #1464]
	ldr r5, [r8, #120]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1464]
	ldr r4, [r12, #1468]
	ldr r5, [r8, #124]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1468]
	add r8, r8, #128
	add r7, r7, #1
	cmp r7, #33
	bne 26b
	movw r4, #46861
	movt r4, #42949
	str r4, [r12, #1472]
	movw r4, #40873
	movt r4, #55125
	str r4, [r12, #1476]
	movw r4, #14714
	movt r4, #53885
	str r4, [r12, #1480]
	movw r4, #208
	movt r4, #55166
	str r4, [r12, #1484]
	movw r4, #32537
	movt r4, #6492
	str r4, [r12, #1488]
	movw r4, #24277
	movt r4, #20786
	str r4, [r12, #1492]
	movw r4, #38845
	movt r4, #25657
	str r4, [r12, #1496]
	movw r4, #25855
	movt r4, #33458
	str r4, [r12, #1500]
	movw r4, #63374
	movt r4, #36812
	str r4, [r12, #1504]
	movw r4, #25397
	movt r4, #10652
	str r4, [r12, #1508]
	movw r4, #11761
	movt r4, #19510
	str r4, [r12, #1512]
	movw r4, #29260
	movt r4, #13519
	str r4, [r12, #1516]
	movw r4, #1016
	movt r4, #52278
	str r4, [r12, #1520]
	movw r4, #6481
	movt r4, #49195
	str r4, [r12, #1524]
	movw r4, #15220
	movt r4, #9238
	str r4, [r12, #1528]
	movw r4, #25159
	movt r4, #21794
	str r4, [r12, #1532]
	eor r10, r9, #0
	sub r10, r10, #1
	lsr r10, r10, #31
	mov r5, #0
	sub r10, r5, r10
	ldr r4, [r12, #1408]
	ldr r5, [r12, #1472]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1408]
	ldr r4, [r12, #1412]
	ldr r5, [r12, #1476]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1412]
	ldr r4, [r12, #1416]
	ldr r5, [r12, #1480]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1416]
	ldr r4, [r12, #1420]
	ldr r5, [r12, #1484]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1420]
	ldr r4, [r12, #1424]
	ldr r5, [r12, #1488]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1424]
	ldr r4, [r12, #1428]
	ldr r5, [r12, #1492]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1428]
	ldr r4, [r12, #1432]
	ldr r5, [r12, #1496]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1432]
	ldr r4, [r12, #1436]
	ldr r5, [r12, #1500]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1436]
	ldr r4, [r12, #1440]
	ldr r5, [r12, #1504]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1440]
	ldr r4, [r12, #1444]
	ldr r5, [r12, #1508]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1444]
	ldr r4, [r12, #1448]
	ldr r5, [r12, #1512]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1448]
	ldr r4, [r12, #1452]
	ldr r5, [r12, #1516]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1452]
	ldr r4, [r12, #1456]
	ldr r5, [r12, #1520]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1456]
	ldr r4, [r12, #1460]
	ldr r5, [r12, #1524]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1460]
	ldr r4, [r12, #1464]
	ldr r5, [r12, #1528]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1464]
	ldr r4, [r12, #1468]
	ldr r5, [r12, #1532]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1468]
	ldr r4, [r12, #1472]
	ldr r5, [r12, #256]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1472]
	ldr r4, [r12, #1476]
	ldr r5, [r12, #260]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1476]
	ldr r4, [r12, #1480]
	ldr r5, [r12, #264]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1480]
	ldr r4, [r12, #1484]
	ldr r5, [r12, #268]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1484]
	ldr r4, [r12, #1488]
	ldr r5, [r12, #272]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1488]
	ldr r4, [r12, #1492]
	ldr r5, [r12, #276]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1492]
	ldr r4, [r12, #1496]
	ldr r5, [r12, #280]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1496]
	ldr r4, [r12, #1500]
	ldr r5, [r12, #284]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1500]
	ldr r4, [r12, #1504]
	ldr r5, [r12, #288]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1504]
	ldr r4, [r12, #1508]
	ldr r5, [r12, #292]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1508]
	ldr r4, [r12, #1512]
	ldr r5, [r12, #296]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1512]
	ldr r4, [r12, #1516]
	ldr r5, [r12, #300]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1516]
	ldr r4, [r12, #1520]
	ldr r5, [r12, #304]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1520]
	ldr r4, [r12, #1524]
	ldr r5, [r12, #308]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1524]
	ldr r4, [r12, #1528]
	ldr r5, [r12, #312]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1528]
	ldr r4, [r12, #1532]
	ldr r5, [r12, #316]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1532]
	mov r10, lr
	mov r0, r12
	movw r1, #1152
	movw r2, #256
	movw r3, #1408
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	mov r4, #12
	and r10, r11, #255
	mul r4, r4, r10
	add r4, r12, r4
	add r4, r4, r11, lsr #22
	add r4, r4, #4096
	ldrb r4, [r4, #1546]
	sub r10, r4, #1
	ldr r4, [r12, #1408]
	ldr r5, [r12, #1152]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1408]
	ldr r4, [r12, #1412]
	ldr r5, [r12, #1156]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1412]
	ldr r4, [r12, #1416]
	ldr r5, [r12, #1160]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1416]
	ldr r4, [r12, #1420]
	ldr r5, [r12, #1164]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1420]
	ldr r4, [r12, #1424]
	ldr r5, [r12, #1168]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1424]
	ldr r4, [r12, #1428]
	ldr r5, [r12, #1172]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1428]
	ldr r4, [r12, #1432]
	ldr r5, [r12, #1176]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1432]
	ldr r4, [r12, #1436]
	ldr r5, [r12, #1180]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1436]
	ldr r4, [r12, #1440]
	ldr r5, [r12, #1184]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1440]
	ldr r4, [r12, #1444]
	ldr r5, [r12, #1188]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1444]
	ldr r4, [r12, #1448]
	ldr r5, [r12, #1192]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1448]
	ldr r4, [r12, #1452]
	ldr r5, [r12, #1196]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1452]
	ldr r4, [r12, #1456]
	ldr r5, [r12, #1200]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1456]
	ldr r4, [r12, #1460]
	ldr r5, [r12, #1204]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1460]
	ldr r4, [r12, #1464]
	ldr r5, [r12, #1208]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1464]
	ldr r4, [r12, #1468]
	ldr r5, [r12, #1212]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1468]
	mov r10, lr
	mov r0, r12
	movw r1, #1536
	movw r2, #3072
	movw r3, #3072
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1728
	movw r2, #1344
	movw r3, #1536
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1856
	movw r2, #1408
	movw r3, #3072
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1856
	movw r2, #1856
	movw r3, #1536
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1728
	movw r2, #1728
	movw r3, #2944
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1856
	movw r2, #1856
	movw r3, #3008
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1536
	movw r2, #1728
	movw r3, #1728
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1600
	movw r2, #1536
	movw r3, #1728
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1664
	movw r2, #2944
	movw r3, #1536
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1792
	movw r2, #3008
	movw r3, #1600
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3072
	movw r2, #3072
	movw r3, #1728
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2944
	movw r2, #1856
	movw r3, #1856
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2944
	movw r2, #2944
	movw r3, #1600
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2944
	movw r2, #2944
	movw r3, #1664
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2944
	movw r2, #2944
	movw r3, #1664
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3008
	movw r2, #1664
	movw r3, #2944
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3008
	movw r2, #1856
	movw r3, #3008
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3008
	movw r2, #3008
	movw r3, #1792
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	and r4, r11, #255
	cmp r4, #0
	bne 25b
	cmp r11, #0
	beq 27f
	mov r10, lr
	mov r0, r12
	movw r1, #1536
	movw r2, #2944
	movw r3, #2944
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1600
	movw r2, #3008
	movw r3, #3008
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1664
	movw r2, #3072
	movw r3, #3072
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1664
	movw r2, #1664
	movw r3, #1664
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1664
	movw r2, #448
	movw r3, #1664
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1728
	movw r2, #1536
	movw r3, #1536
	bl {vg_brainpoolp512r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1536
	movw r2, #1728
	movw r3, #1536
	bl {vg_brainpoolp512r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1536
	movw r2, #1536
	movw r3, #1664
	bl {vg_brainpoolp512r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1728
	movw r2, #2944
	movw r3, #1600
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1728
	movw r2, #1728
	movw r3, #1728
	bl {vg_brainpoolp512r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1728
	movw r2, #1728
	movw r3, #1728
	bl {vg_brainpoolp512r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3072
	movw r2, #3008
	movw r3, #3072
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3072
	movw r2, #3072
	movw r3, #3072
	bl {vg_brainpoolp512r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1792
	movw r2, #1600
	movw r3, #1600
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1792
	movw r2, #1792
	movw r3, #1792
	bl {vg_brainpoolp512r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1792
	movw r2, #1792
	movw r3, #1792
	bl {vg_brainpoolp512r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1792
	movw r2, #1792
	movw r3, #1792
	bl {vg_brainpoolp512r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2944
	movw r2, #1536
	movw r3, #1536
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2944
	movw r2, #2944
	movw r3, #1728
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2944
	movw r2, #2944
	movw r3, #1728
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1856
	movw r2, #1728
	movw r3, #2944
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3008
	movw r2, #1536
	movw r3, #1856
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3008
	movw r2, #3008
	movw r3, #1792
	bl {vg_brainpoolp512r1_sub_mod_p_umaal}
	mov lr, r10
	sub r11, r11, #4194304
	add r11, r11, #42
	cmp r11, #0
27:
	bne 21b
	mov r10, lr
	mov r0, r12
	movw r1, #1536
	movw r2, #3072
	movw r3, #3072
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #2944
	movw r2, #2944
	movw r3, #3072
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #3072
	movw r2, #1536
	movw r3, #3072
	bl {vg_brainpoolp512r1_mul_mod_p_umaal}
	mov lr, r10
	ldr r4, [r12, #2944]
	str r4, [r12, #960]
	ldr r4, [r12, #2948]
	str r4, [r12, #964]
	ldr r4, [r12, #2952]
	str r4, [r12, #968]
	ldr r4, [r12, #2956]
	str r4, [r12, #972]
	ldr r4, [r12, #2960]
	str r4, [r12, #976]
	ldr r4, [r12, #2964]
	str r4, [r12, #980]
	ldr r4, [r12, #2968]
	str r4, [r12, #984]
	ldr r4, [r12, #2972]
	str r4, [r12, #988]
	ldr r4, [r12, #2976]
	str r4, [r12, #992]
	ldr r4, [r12, #2980]
	str r4, [r12, #996]
	ldr r4, [r12, #2984]
	str r4, [r12, #1000]
	ldr r4, [r12, #2988]
	str r4, [r12, #1004]
	ldr r4, [r12, #2992]
	str r4, [r12, #1008]
	ldr r4, [r12, #2996]
	str r4, [r12, #1012]
	ldr r4, [r12, #3000]
	str r4, [r12, #1016]
	ldr r4, [r12, #3004]
	str r4, [r12, #1020]
	ldr r4, [r12, #3008]
	str r4, [r12, #1024]
	ldr r4, [r12, #3012]
	str r4, [r12, #1028]
	ldr r4, [r12, #3016]
	str r4, [r12, #1032]
	ldr r4, [r12, #3020]
	str r4, [r12, #1036]
	ldr r4, [r12, #3024]
	str r4, [r12, #1040]
	ldr r4, [r12, #3028]
	str r4, [r12, #1044]
	ldr r4, [r12, #3032]
	str r4, [r12, #1048]
	ldr r4, [r12, #3036]
	str r4, [r12, #1052]
	ldr r4, [r12, #3040]
	str r4, [r12, #1056]
	ldr r4, [r12, #3044]
	str r4, [r12, #1060]
	ldr r4, [r12, #3048]
	str r4, [r12, #1064]
	ldr r4, [r12, #3052]
	str r4, [r12, #1068]
	ldr r4, [r12, #3056]
	str r4, [r12, #1072]
	ldr r4, [r12, #3060]
	str r4, [r12, #1076]
	ldr r4, [r12, #3064]
	str r4, [r12, #1080]
	ldr r4, [r12, #3068]
	str r4, [r12, #1084]
	ldr r4, [r12, #3072]
	str r4, [r12, #1088]
	ldr r4, [r12, #3076]
	str r4, [r12, #1092]
	ldr r4, [r12, #3080]
	str r4, [r12, #1096]
	ldr r4, [r12, #3084]
	str r4, [r12, #1100]
	ldr r4, [r12, #3088]
	str r4, [r12, #1104]
	ldr r4, [r12, #3092]
	str r4, [r12, #1108]
	ldr r4, [r12, #3096]
	str r4, [r12, #1112]
	ldr r4, [r12, #3100]
	str r4, [r12, #1116]
	ldr r4, [r12, #3104]
	str r4, [r12, #1120]
	ldr r4, [r12, #3108]
	str r4, [r12, #1124]
	ldr r4, [r12, #3112]
	str r4, [r12, #1128]
	ldr r4, [r12, #3116]
	str r4, [r12, #1132]
	ldr r4, [r12, #3120]
	str r4, [r12, #1136]
	ldr r4, [r12, #3124]
	str r4, [r12, #1140]
	ldr r4, [r12, #3128]
	str r4, [r12, #1144]
	ldr r4, [r12, #3132]
	str r4, [r12, #1148]
	movw r4, #46861
	movt r4, #42949
	str r4, [r12, #1472]
	movw r4, #40873
	movt r4, #55125
	str r4, [r12, #1476]
	movw r4, #14714
	movt r4, #53885
	str r4, [r12, #1480]
	movw r4, #208
	movt r4, #55166
	str r4, [r12, #1484]
	movw r4, #32537
	movt r4, #6492
	str r4, [r12, #1488]
	movw r4, #24277
	movt r4, #20786
	str r4, [r12, #1492]
	movw r4, #38845
	movt r4, #25657
	str r4, [r12, #1496]
	movw r4, #25855
	movt r4, #33458
	str r4, [r12, #1500]
	movw r4, #63374
	movt r4, #36812
	str r4, [r12, #1504]
	movw r4, #25397
	movt r4, #10652
	str r4, [r12, #1508]
	movw r4, #11761
	movt r4, #19510
	str r4, [r12, #1512]
	movw r4, #29260
	movt r4, #13519
	str r4, [r12, #1516]
	movw r4, #1016
	movt r4, #52278
	str r4, [r12, #1520]
	movw r4, #6481
	movt r4, #49195
	str r4, [r12, #1524]
	movw r4, #15220
	movt r4, #9238
	str r4, [r12, #1528]
	movw r4, #25159
	movt r4, #21794
	str r4, [r12, #1532]
	ldr r5, [r12, #1088]
	ldr r4, [r12, #1092]
	orr r5, r5, r4
	ldr r4, [r12, #1096]
	orr r5, r5, r4
	ldr r4, [r12, #1100]
	orr r5, r5, r4
	ldr r4, [r12, #1104]
	orr r5, r5, r4
	ldr r4, [r12, #1108]
	orr r5, r5, r4
	ldr r4, [r12, #1112]
	orr r5, r5, r4
	ldr r4, [r12, #1116]
	orr r5, r5, r4
	ldr r4, [r12, #1120]
	orr r5, r5, r4
	ldr r4, [r12, #1124]
	orr r5, r5, r4
	ldr r4, [r12, #1128]
	orr r5, r5, r4
	ldr r4, [r12, #1132]
	orr r5, r5, r4
	ldr r4, [r12, #1136]
	orr r5, r5, r4
	ldr r4, [r12, #1140]
	orr r5, r5, r4
	ldr r4, [r12, #1144]
	orr r5, r5, r4
	ldr r4, [r12, #1148]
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
	ldr r4, [r12, #1024]
	ldr r5, [r12, #1472]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1024]
	ldr r4, [r12, #1028]
	ldr r5, [r12, #1476]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1028]
	ldr r4, [r12, #1032]
	ldr r5, [r12, #1480]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1032]
	ldr r4, [r12, #1036]
	ldr r5, [r12, #1484]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1036]
	ldr r4, [r12, #1040]
	ldr r5, [r12, #1488]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1040]
	ldr r4, [r12, #1044]
	ldr r5, [r12, #1492]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1044]
	ldr r4, [r12, #1048]
	ldr r5, [r12, #1496]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1048]
	ldr r4, [r12, #1052]
	ldr r5, [r12, #1500]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1052]
	ldr r4, [r12, #1056]
	ldr r5, [r12, #1504]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1056]
	ldr r4, [r12, #1060]
	ldr r5, [r12, #1508]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1060]
	ldr r4, [r12, #1064]
	ldr r5, [r12, #1512]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1064]
	ldr r4, [r12, #1068]
	ldr r5, [r12, #1516]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1068]
	ldr r4, [r12, #1072]
	ldr r5, [r12, #1520]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1072]
	ldr r4, [r12, #1076]
	ldr r5, [r12, #1524]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1076]
	ldr r4, [r12, #1080]
	ldr r5, [r12, #1528]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1080]
	ldr r4, [r12, #1084]
	ldr r5, [r12, #1532]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1084]
	mov r10, lr
	ldr r4, [r12, #1992]
	ldr r5, [r12, #1996]
	ldr r6, [r12, #2000]
	ldr r7, [r12, #2004]
	ldr r8, [r12, #2008]
	ldr r9, [r12, #2012]
	ldr r11, [r12, #2020]
	ldr lr, [r12, #2024]
	bx lr
