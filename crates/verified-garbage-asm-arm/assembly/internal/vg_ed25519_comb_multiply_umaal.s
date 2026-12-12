// The functions of `src/internal/vg_ed25519_comb_multiply_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_comb_multiply_umaal:
	movw r12, #8176
	add r12, r0, r12
	str lr, [r12, #0]
	ldr r12, [r0, #60]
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
	movw r11, #0
20:
	add r12, r0, r11
	ldrb r3, [r12, #2048]
	lsl r2, r11, #3
	add r2, r0, r2
	and r4, r3, #1
	strb r4, [r2, #2560]
	lsr r4, r3, #1
	and r4, r4, #1
	strb r4, [r2, #2561]
	lsr r4, r3, #2
	and r4, r4, #1
	strb r4, [r2, #2562]
	lsr r4, r3, #3
	and r4, r4, #1
	strb r4, [r2, #2563]
	lsr r4, r3, #4
	and r4, r4, #1
	strb r4, [r2, #2564]
	lsr r4, r3, #5
	and r4, r4, #1
	strb r4, [r2, #2565]
	lsr r4, r3, #6
	and r4, r4, #1
	strb r4, [r2, #2566]
	lsr r4, r3, #7
	and r4, r4, #1
	strb r4, [r2, #2567]
	add r11, r11, #1
	cmp r11, #32
	bne 20b
	movw r3, #0
	str r3, [r0, #1408]
	movw r3, #0
	str r3, [r0, #1412]
	movw r3, #0
	str r3, [r0, #1416]
	movw r3, #0
	str r3, [r0, #1420]
	movw r3, #0
	str r3, [r0, #1424]
	movw r3, #0
	str r3, [r0, #1428]
	movw r3, #0
	str r3, [r0, #1432]
	movw r3, #0
	str r3, [r0, #1436]
	movw r3, #0
	str r3, [r0, #1440]
	movw r3, #0
	str r3, [r0, #1444]
	movw r3, #0
	str r3, [r0, #1448]
	movw r3, #0
	str r3, [r0, #1452]
	movw r3, #0
	str r3, [r0, #1456]
	movw r3, #0
	str r3, [r0, #1460]
	movw r3, #0
	str r3, [r0, #1464]
	movw r3, #0
	str r3, [r0, #1468]
	movw r3, #10790
	str r3, [r0, #64]
	movw r3, #3906
	str r3, [r0, #68]
	movw r3, #64995
	str r3, [r0, #72]
	movw r3, #27792
	str r3, [r0, #76]
	movw r3, #58777
	str r3, [r0, #80]
	movw r3, #64735
	str r3, [r0, #84]
	movw r3, #9206
	str r3, [r0, #88]
	movw r3, #38544
	str r3, [r0, #92]
	movw r3, #42603
	str r3, [r0, #96]
	movw r3, #27822
	str r3, [r0, #100]
	movw r3, #53266
	str r3, [r0, #104]
	movw r3, #41502
	str r3, [r0, #108]
	movw r3, #63758
	str r3, [r0, #112]
	movw r3, #48933
	str r3, [r0, #116]
	movw r3, #34234
	str r3, [r0, #120]
	movw r3, #25346
	str r3, [r0, #124]
	movw r3, #50432
	str r3, [r0, #128]
	movw r3, #25377
	str r3, [r0, #132]
	movw r3, #41034
	str r3, [r0, #136]
	movw r3, #51259
	str r3, [r0, #140]
	movw r3, #8128
	str r3, [r0, #144]
	movw r3, #63687
	str r3, [r0, #148]
	movw r3, #27471
	str r3, [r0, #152]
	movw r3, #40243
	str r3, [r0, #156]
	movw r3, #58610
	str r3, [r0, #160]
	movw r3, #56981
	str r3, [r0, #164]
	movw r3, #12529
	str r3, [r0, #168]
	movw r3, #54877
	str r3, [r0, #172]
	movw r3, #57671
	str r3, [r0, #176]
	movw r3, #36260
	str r3, [r0, #180]
	movw r3, #54404
	str r3, [r0, #184]
	movw r3, #26558
	str r3, [r0, #188]
	movw r3, #1
	str r3, [r0, #192]
	movw r3, #0
	str r3, [r0, #196]
	movw r3, #0
	str r3, [r0, #200]
	movw r3, #0
	str r3, [r0, #204]
	movw r3, #0
	str r3, [r0, #208]
	movw r3, #0
	str r3, [r0, #212]
	movw r3, #0
	str r3, [r0, #216]
	movw r3, #0
	str r3, [r0, #220]
	movw r3, #0
	str r3, [r0, #224]
	movw r3, #0
	str r3, [r0, #228]
	movw r3, #0
	str r3, [r0, #232]
	movw r3, #0
	str r3, [r0, #236]
	movw r3, #0
	str r3, [r0, #240]
	movw r3, #0
	str r3, [r0, #244]
	movw r3, #0
	str r3, [r0, #248]
	movw r3, #0
	str r3, [r0, #252]
	movw r3, #15297
	str r3, [r0, #256]
	movw r3, #4070
	str r3, [r0, #260]
	movw r3, #15639
	str r3, [r0, #264]
	movw r3, #27017
	str r3, [r0, #268]
	movw r3, #39793
	str r3, [r0, #272]
	movw r3, #3986
	str r3, [r0, #276]
	movw r3, #44046
	str r3, [r0, #280]
	movw r3, #1434
	str r3, [r0, #284]
	movw r3, #57996
	str r3, [r0, #288]
	movw r3, #1876
	str r3, [r0, #292]
	movw r3, #39643
	str r3, [r0, #296]
	movw r3, #14015
	str r3, [r0, #300]
	movw r3, #26073
	str r3, [r0, #304]
	movw r3, #12337
	str r3, [r0, #308]
	movw r3, #46295
	str r3, [r0, #312]
	movw r3, #17286
	str r3, [r0, #316]
	movw r3, #4722
	str r3, [r0, #1152]
	movw r3, #52810
	str r3, [r0, #1156]
	movw r3, #26269
	str r3, [r0, #1160]
	movw r3, #26512
	str r3, [r0, #1164]
	movw r3, #54097
	str r3, [r0, #1168]
	movw r3, #3691
	str r3, [r0, #1172]
	movw r3, #38636
	str r3, [r0, #1176]
	movw r3, #63397
	str r3, [r0, #1180]
	movw r3, #5995
	str r3, [r0, #1184]
	movw r3, #973
	str r3, [r0, #1188]
	movw r3, #15919
	str r3, [r0, #1192]
	movw r3, #40453
	str r3, [r0, #1196]
	movw r3, #60574
	str r3, [r0, #1200]
	movw r3, #27548
	str r3, [r0, #1204]
	movw r3, #60882
	str r3, [r0, #1208]
	movw r3, #11706
	str r3, [r0, #1212]
	movw r3, #62161
	str r3, [r0, #1216]
	movw r3, #26908
	str r3, [r0, #1220]
	movw r3, #62764
	str r3, [r0, #1224]
	movw r3, #60033
	str r3, [r0, #1228]
	movw r3, #1956
	str r3, [r0, #1232]
	movw r3, #34558
	str r3, [r0, #1236]
	movw r3, #16252
	str r3, [r0, #1240]
	movw r3, #1547
	str r3, [r0, #1244]
	movw r3, #3188
	str r3, [r0, #1248]
	movw r3, #33927
	str r3, [r0, #1252]
	movw r3, #31420
	str r3, [r0, #1256]
	movw r3, #42601
	str r3, [r0, #1260]
	movw r3, #3145
	str r3, [r0, #1264]
	movw r3, #36947
	str r3, [r0, #1268]
	movw r3, #13022
	str r3, [r0, #1272]
	movw r3, #14914
	str r3, [r0, #1276]
	movw r3, #1
	str r3, [r0, #1280]
	movw r3, #0
	str r3, [r0, #1284]
	movw r3, #0
	str r3, [r0, #1288]
	movw r3, #0
	str r3, [r0, #1292]
	movw r3, #0
	str r3, [r0, #1296]
	movw r3, #0
	str r3, [r0, #1300]
	movw r3, #0
	str r3, [r0, #1304]
	movw r3, #0
	str r3, [r0, #1308]
	movw r3, #0
	str r3, [r0, #1312]
	movw r3, #0
	str r3, [r0, #1316]
	movw r3, #0
	str r3, [r0, #1320]
	movw r3, #0
	str r3, [r0, #1324]
	movw r3, #0
	str r3, [r0, #1328]
	movw r3, #0
	str r3, [r0, #1332]
	movw r3, #0
	str r3, [r0, #1336]
	movw r3, #0
	str r3, [r0, #1340]
	movw r3, #46578
	str r3, [r0, #1344]
	movw r3, #57743
	str r3, [r0, #1348]
	movw r3, #10386
	str r3, [r0, #1352]
	movw r3, #46453
	str r3, [r0, #1356]
	movw r3, #47556
	str r3, [r0, #1360]
	movw r3, #17204
	str r3, [r0, #1364]
	movw r3, #50293
	str r3, [r0, #1368]
	movw r3, #31994
	str r3, [r0, #1372]
	movw r3, #50261
	str r3, [r0, #1376]
	movw r3, #16575
	str r3, [r0, #1380]
	movw r3, #59961
	str r3, [r0, #1384]
	movw r3, #12614
	str r3, [r0, #1388]
	movw r3, #5139
	str r3, [r0, #1392]
	movw r3, #31034
	str r3, [r0, #1396]
	movw r3, #45818
	str r3, [r0, #1400]
	movw r3, #21492
	str r3, [r0, #1404]
	ldrb r9, [r0, #2815]
	mov r10, #0
	sub r9, r10, r9
	ldr r2, [r0, #64]
	ldr r3, [r0, #1152]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #64]
	str r3, [r0, #1152]
	ldr r2, [r0, #68]
	ldr r3, [r0, #1156]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #68]
	str r3, [r0, #1156]
	ldr r2, [r0, #72]
	ldr r3, [r0, #1160]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #72]
	str r3, [r0, #1160]
	ldr r2, [r0, #76]
	ldr r3, [r0, #1164]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #76]
	str r3, [r0, #1164]
	ldr r2, [r0, #80]
	ldr r3, [r0, #1168]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #80]
	str r3, [r0, #1168]
	ldr r2, [r0, #84]
	ldr r3, [r0, #1172]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #84]
	str r3, [r0, #1172]
	ldr r2, [r0, #88]
	ldr r3, [r0, #1176]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #88]
	str r3, [r0, #1176]
	ldr r2, [r0, #92]
	ldr r3, [r0, #1180]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #92]
	str r3, [r0, #1180]
	ldr r2, [r0, #96]
	ldr r3, [r0, #1184]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #96]
	str r3, [r0, #1184]
	ldr r2, [r0, #100]
	ldr r3, [r0, #1188]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #100]
	str r3, [r0, #1188]
	ldr r2, [r0, #104]
	ldr r3, [r0, #1192]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #104]
	str r3, [r0, #1192]
	ldr r2, [r0, #108]
	ldr r3, [r0, #1196]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #108]
	str r3, [r0, #1196]
	ldr r2, [r0, #112]
	ldr r3, [r0, #1200]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #112]
	str r3, [r0, #1200]
	ldr r2, [r0, #116]
	ldr r3, [r0, #1204]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #116]
	str r3, [r0, #1204]
	ldr r2, [r0, #120]
	ldr r3, [r0, #1208]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #120]
	str r3, [r0, #1208]
	ldr r2, [r0, #124]
	ldr r3, [r0, #1212]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #124]
	str r3, [r0, #1212]
	ldr r2, [r0, #128]
	ldr r3, [r0, #1216]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #128]
	str r3, [r0, #1216]
	ldr r2, [r0, #132]
	ldr r3, [r0, #1220]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #132]
	str r3, [r0, #1220]
	ldr r2, [r0, #136]
	ldr r3, [r0, #1224]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #136]
	str r3, [r0, #1224]
	ldr r2, [r0, #140]
	ldr r3, [r0, #1228]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #140]
	str r3, [r0, #1228]
	ldr r2, [r0, #144]
	ldr r3, [r0, #1232]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #144]
	str r3, [r0, #1232]
	ldr r2, [r0, #148]
	ldr r3, [r0, #1236]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #148]
	str r3, [r0, #1236]
	ldr r2, [r0, #152]
	ldr r3, [r0, #1240]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #152]
	str r3, [r0, #1240]
	ldr r2, [r0, #156]
	ldr r3, [r0, #1244]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #156]
	str r3, [r0, #1244]
	ldr r2, [r0, #160]
	ldr r3, [r0, #1248]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #160]
	str r3, [r0, #1248]
	ldr r2, [r0, #164]
	ldr r3, [r0, #1252]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #164]
	str r3, [r0, #1252]
	ldr r2, [r0, #168]
	ldr r3, [r0, #1256]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #168]
	str r3, [r0, #1256]
	ldr r2, [r0, #172]
	ldr r3, [r0, #1260]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #172]
	str r3, [r0, #1260]
	ldr r2, [r0, #176]
	ldr r3, [r0, #1264]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #176]
	str r3, [r0, #1264]
	ldr r2, [r0, #180]
	ldr r3, [r0, #1268]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #180]
	str r3, [r0, #1268]
	ldr r2, [r0, #184]
	ldr r3, [r0, #1272]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #184]
	str r3, [r0, #1272]
	ldr r2, [r0, #188]
	ldr r3, [r0, #1276]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #188]
	str r3, [r0, #1276]
	ldr r2, [r0, #192]
	ldr r3, [r0, #1280]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #192]
	str r3, [r0, #1280]
	ldr r2, [r0, #196]
	ldr r3, [r0, #1284]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #196]
	str r3, [r0, #1284]
	ldr r2, [r0, #200]
	ldr r3, [r0, #1288]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #200]
	str r3, [r0, #1288]
	ldr r2, [r0, #204]
	ldr r3, [r0, #1292]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #204]
	str r3, [r0, #1292]
	ldr r2, [r0, #208]
	ldr r3, [r0, #1296]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #208]
	str r3, [r0, #1296]
	ldr r2, [r0, #212]
	ldr r3, [r0, #1300]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #212]
	str r3, [r0, #1300]
	ldr r2, [r0, #216]
	ldr r3, [r0, #1304]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #216]
	str r3, [r0, #1304]
	ldr r2, [r0, #220]
	ldr r3, [r0, #1308]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #220]
	str r3, [r0, #1308]
	ldr r2, [r0, #224]
	ldr r3, [r0, #1312]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #224]
	str r3, [r0, #1312]
	ldr r2, [r0, #228]
	ldr r3, [r0, #1316]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #228]
	str r3, [r0, #1316]
	ldr r2, [r0, #232]
	ldr r3, [r0, #1320]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #232]
	str r3, [r0, #1320]
	ldr r2, [r0, #236]
	ldr r3, [r0, #1324]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #236]
	str r3, [r0, #1324]
	ldr r2, [r0, #240]
	ldr r3, [r0, #1328]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #240]
	str r3, [r0, #1328]
	ldr r2, [r0, #244]
	ldr r3, [r0, #1332]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #244]
	str r3, [r0, #1332]
	ldr r2, [r0, #248]
	ldr r3, [r0, #1336]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #248]
	str r3, [r0, #1336]
	ldr r2, [r0, #252]
	ldr r3, [r0, #1340]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #252]
	str r3, [r0, #1340]
	ldr r2, [r0, #256]
	ldr r3, [r0, #1344]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #256]
	str r3, [r0, #1344]
	ldr r2, [r0, #260]
	ldr r3, [r0, #1348]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #260]
	str r3, [r0, #1348]
	ldr r2, [r0, #264]
	ldr r3, [r0, #1352]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #264]
	str r3, [r0, #1352]
	ldr r2, [r0, #268]
	ldr r3, [r0, #1356]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #268]
	str r3, [r0, #1356]
	ldr r2, [r0, #272]
	ldr r3, [r0, #1360]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #272]
	str r3, [r0, #1360]
	ldr r2, [r0, #276]
	ldr r3, [r0, #1364]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #276]
	str r3, [r0, #1364]
	ldr r2, [r0, #280]
	ldr r3, [r0, #1368]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #280]
	str r3, [r0, #1368]
	ldr r2, [r0, #284]
	ldr r3, [r0, #1372]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #284]
	str r3, [r0, #1372]
	ldr r2, [r0, #288]
	ldr r3, [r0, #1376]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #288]
	str r3, [r0, #1376]
	ldr r2, [r0, #292]
	ldr r3, [r0, #1380]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #292]
	str r3, [r0, #1380]
	ldr r2, [r0, #296]
	ldr r3, [r0, #1384]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #296]
	str r3, [r0, #1384]
	ldr r2, [r0, #300]
	ldr r3, [r0, #1388]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #300]
	str r3, [r0, #1388]
	ldr r2, [r0, #304]
	ldr r3, [r0, #1392]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #304]
	str r3, [r0, #1392]
	ldr r2, [r0, #308]
	ldr r3, [r0, #1396]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #308]
	str r3, [r0, #1396]
	ldr r2, [r0, #312]
	ldr r3, [r0, #1400]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #312]
	str r3, [r0, #1400]
	ldr r2, [r0, #316]
	ldr r3, [r0, #1404]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #316]
	str r3, [r0, #1404]
	movw r11, #5
21:
22:
	add r12, r0, r11
	ldrb r10, [r12, #2564]
	ldrb r2, [r12, #2563]
	add r10, r10, r10
	add r10, r10, r2
	ldrb r2, [r12, #2562]
	add r10, r10, r10
	add r10, r10, r2
	ldrb r2, [r12, #2561]
	add r10, r10, r10
	add r10, r10, r2
	ldrb r2, [r12, #2560]
	add r10, r10, r10
	add r10, r10, r2
	sub r10, r10, #16
	lsr r5, r10, #31
	mov r9, #0
	sub r5, r9, r5
	str r5, [r0, #56]
	eor r10, r10, r5
	sub r10, r10, r5
	movw r12, #:lower16:({VG_ED25519_COMB}
	movt r12, #:upper16:({VG_ED25519_COMB}
2:
	add r12, pc
3:
	movw r9, #205
	mul r9, r9, r11
	lsr r9, r9, #11
	movw r1, #1536
	mul r9, r9, r1
	add r12, r12, r9
	sub r1, r10, #1
	lsr r1, r1, #31
	mov r2, #0
	mov r3, #0
	mov r4, #0
	mov r5, #0
	mov r6, #0
	mov r7, #0
	mov r8, #0
	eor lr, r10, #1
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #0]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #4]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #8]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #12]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #16]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #20]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #24]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #28]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #2
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #96]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #100]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #104]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #108]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #112]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #116]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #120]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #124]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #3
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #192]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #196]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #200]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #204]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #208]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #212]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #216]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #220]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #4
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #288]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #292]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #296]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #300]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #304]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #308]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #312]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #316]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #5
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #384]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #388]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #392]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #396]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #400]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #404]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #408]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #412]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #6
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #480]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #484]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #488]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #492]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #496]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #500]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #504]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #508]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #7
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #576]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #580]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #584]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #588]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #592]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #596]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #600]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #604]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #8
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #672]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #676]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #680]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #684]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #688]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #692]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #696]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #700]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #9
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #768]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #772]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #776]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #780]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #784]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #788]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #792]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #796]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #10
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #864]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #868]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #872]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #876]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #880]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #884]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #888]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #892]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #11
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #960]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #964]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #968]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #972]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #976]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #980]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #984]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #988]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #12
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #1056]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #1060]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #1064]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #1068]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #1072]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #1076]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #1080]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #1084]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #13
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #1152]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #1156]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #1160]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #1164]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #1168]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #1172]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #1176]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #1180]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #14
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #1248]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #1252]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #1256]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #1260]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #1264]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #1268]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #1272]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #1276]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #15
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #1344]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #1348]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #1352]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #1356]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #1360]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #1364]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #1368]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #1372]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #16
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #1440]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #1444]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #1448]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #1452]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #1456]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #1460]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #1464]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #1468]
	bic r9, r9, lr
	orr r8, r8, r9
	lsl r9, r1, #16
	lsr r9, r9, #16
	str r9, [r0, #320]
	lsr r1, r1, #16
	str r1, [r0, #324]
	lsl r9, r2, #16
	lsr r9, r9, #16
	str r9, [r0, #328]
	lsr r2, r2, #16
	str r2, [r0, #332]
	lsl r9, r3, #16
	lsr r9, r9, #16
	str r9, [r0, #336]
	lsr r3, r3, #16
	str r3, [r0, #340]
	lsl r9, r4, #16
	lsr r9, r9, #16
	str r9, [r0, #344]
	lsr r4, r4, #16
	str r4, [r0, #348]
	lsl r9, r5, #16
	lsr r9, r9, #16
	str r9, [r0, #352]
	lsr r5, r5, #16
	str r5, [r0, #356]
	lsl r9, r6, #16
	lsr r9, r9, #16
	str r9, [r0, #360]
	lsr r6, r6, #16
	str r6, [r0, #364]
	lsl r9, r7, #16
	lsr r9, r9, #16
	str r9, [r0, #368]
	lsr r7, r7, #16
	str r7, [r0, #372]
	lsl r9, r8, #16
	lsr r9, r9, #16
	str r9, [r0, #376]
	lsr r8, r8, #16
	str r8, [r0, #380]
	sub r1, r10, #1
	lsr r1, r1, #31
	mov r2, #0
	mov r3, #0
	mov r4, #0
	mov r5, #0
	mov r6, #0
	mov r7, #0
	mov r8, #0
	eor lr, r10, #1
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #32]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #36]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #40]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #44]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #48]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #52]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #56]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #60]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #2
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #128]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #132]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #136]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #140]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #144]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #148]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #152]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #156]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #3
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #224]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #228]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #232]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #236]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #240]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #244]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #248]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #252]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #4
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #320]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #324]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #328]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #332]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #336]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #340]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #344]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #348]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #5
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #416]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #420]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #424]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #428]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #432]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #436]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #440]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #444]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #6
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #512]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #516]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #520]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #524]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #528]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #532]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #536]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #540]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #7
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #608]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #612]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #616]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #620]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #624]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #628]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #632]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #636]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #8
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #704]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #708]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #712]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #716]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #720]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #724]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #728]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #732]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #9
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #800]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #804]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #808]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #812]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #816]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #820]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #824]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #828]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #10
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #896]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #900]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #904]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #908]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #912]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #916]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #920]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #924]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #11
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #992]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #996]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #1000]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #1004]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #1008]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #1012]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #1016]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #1020]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #12
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #1088]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #1092]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #1096]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #1100]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #1104]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #1108]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #1112]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #1116]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #13
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #1184]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #1188]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #1192]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #1196]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #1200]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #1204]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #1208]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #1212]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #14
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #1280]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #1284]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #1288]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #1292]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #1296]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #1300]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #1304]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #1308]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #15
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #1376]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #1380]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #1384]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #1388]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #1392]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #1396]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #1400]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #1404]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #16
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #1472]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #1476]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #1480]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #1484]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #1488]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #1492]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #1496]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #1500]
	bic r9, r9, lr
	orr r8, r8, r9
	lsl r9, r1, #16
	lsr r9, r9, #16
	str r9, [r0, #384]
	lsr r1, r1, #16
	str r1, [r0, #388]
	lsl r9, r2, #16
	lsr r9, r9, #16
	str r9, [r0, #392]
	lsr r2, r2, #16
	str r2, [r0, #396]
	lsl r9, r3, #16
	lsr r9, r9, #16
	str r9, [r0, #400]
	lsr r3, r3, #16
	str r3, [r0, #404]
	lsl r9, r4, #16
	lsr r9, r9, #16
	str r9, [r0, #408]
	lsr r4, r4, #16
	str r4, [r0, #412]
	lsl r9, r5, #16
	lsr r9, r9, #16
	str r9, [r0, #416]
	lsr r5, r5, #16
	str r5, [r0, #420]
	lsl r9, r6, #16
	lsr r9, r9, #16
	str r9, [r0, #424]
	lsr r6, r6, #16
	str r6, [r0, #428]
	lsl r9, r7, #16
	lsr r9, r9, #16
	str r9, [r0, #432]
	lsr r7, r7, #16
	str r7, [r0, #436]
	lsl r9, r8, #16
	lsr r9, r9, #16
	str r9, [r0, #440]
	lsr r8, r8, #16
	str r8, [r0, #444]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r4, #0
	mov r5, #0
	mov r6, #0
	mov r7, #0
	mov r8, #0
	eor lr, r10, #1
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #64]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #68]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #72]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #76]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #80]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #84]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #88]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #92]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #2
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #160]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #164]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #168]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #172]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #176]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #180]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #184]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #188]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #3
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #256]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #260]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #264]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #268]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #272]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #276]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #280]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #284]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #4
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #352]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #356]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #360]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #364]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #368]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #372]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #376]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #380]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #5
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #448]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #452]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #456]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #460]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #464]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #468]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #472]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #476]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #6
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #544]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #548]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #552]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #556]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #560]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #564]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #568]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #572]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #7
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #640]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #644]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #648]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #652]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #656]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #660]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #664]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #668]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #8
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #736]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #740]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #744]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #748]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #752]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #756]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #760]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #764]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #9
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #832]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #836]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #840]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #844]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #848]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #852]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #856]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #860]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #10
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #928]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #932]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #936]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #940]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #944]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #948]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #952]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #956]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #11
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #1024]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #1028]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #1032]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #1036]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #1040]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #1044]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #1048]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #1052]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #12
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #1120]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #1124]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #1128]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #1132]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #1136]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #1140]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #1144]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #1148]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #13
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #1216]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #1220]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #1224]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #1228]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #1232]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #1236]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #1240]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #1244]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #14
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #1312]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #1316]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #1320]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #1324]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #1328]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #1332]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #1336]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #1340]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #15
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #1408]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #1412]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #1416]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #1420]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #1424]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #1428]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #1432]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #1436]
	bic r9, r9, lr
	orr r8, r8, r9
	eor lr, r10, #16
	sub lr, lr, #1
	lsr lr, lr, #31
	sub lr, lr, #1
	ldr r9, [r12, #1504]
	bic r9, r9, lr
	orr r1, r1, r9
	ldr r9, [r12, #1508]
	bic r9, r9, lr
	orr r2, r2, r9
	ldr r9, [r12, #1512]
	bic r9, r9, lr
	orr r3, r3, r9
	ldr r9, [r12, #1516]
	bic r9, r9, lr
	orr r4, r4, r9
	ldr r9, [r12, #1520]
	bic r9, r9, lr
	orr r5, r5, r9
	ldr r9, [r12, #1524]
	bic r9, r9, lr
	orr r6, r6, r9
	ldr r9, [r12, #1528]
	bic r9, r9, lr
	orr r7, r7, r9
	ldr r9, [r12, #1532]
	bic r9, r9, lr
	orr r8, r8, r9
	lsl r9, r1, #16
	lsr r9, r9, #16
	str r9, [r0, #448]
	lsr r1, r1, #16
	str r1, [r0, #452]
	lsl r9, r2, #16
	lsr r9, r9, #16
	str r9, [r0, #456]
	lsr r2, r2, #16
	str r2, [r0, #460]
	lsl r9, r3, #16
	lsr r9, r9, #16
	str r9, [r0, #464]
	lsr r3, r3, #16
	str r3, [r0, #468]
	lsl r9, r4, #16
	lsr r9, r9, #16
	str r9, [r0, #472]
	lsr r4, r4, #16
	str r4, [r0, #476]
	lsl r9, r5, #16
	lsr r9, r9, #16
	str r9, [r0, #480]
	lsr r5, r5, #16
	str r5, [r0, #484]
	lsl r9, r6, #16
	lsr r9, r9, #16
	str r9, [r0, #488]
	lsr r6, r6, #16
	str r6, [r0, #492]
	lsl r9, r7, #16
	lsr r9, r9, #16
	str r9, [r0, #496]
	lsr r7, r7, #16
	str r7, [r0, #500]
	lsl r9, r8, #16
	lsr r9, r9, #16
	str r9, [r0, #504]
	lsr r8, r8, #16
	str r8, [r0, #508]
	movw r6, #65535
	mov r8, #38
	mov r5, #0
	ldr r3, [r0, #1408]
	add r3, r3, #262144
	sub r3, r3, #76
	ldr r2, [r0, #448]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #512]
	lsr r5, r3, #16
	ldr r3, [r0, #1412]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #452]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #516]
	lsr r5, r3, #16
	ldr r3, [r0, #1416]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #456]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #520]
	lsr r5, r3, #16
	ldr r3, [r0, #1420]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #460]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #524]
	lsr r5, r3, #16
	ldr r3, [r0, #1424]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #464]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #528]
	lsr r5, r3, #16
	ldr r3, [r0, #1428]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #468]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #532]
	lsr r5, r3, #16
	ldr r3, [r0, #1432]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #472]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #536]
	lsr r5, r3, #16
	ldr r3, [r0, #1436]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #476]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #540]
	lsr r5, r3, #16
	ldr r3, [r0, #1440]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #480]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #544]
	lsr r5, r3, #16
	ldr r3, [r0, #1444]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #484]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #548]
	lsr r5, r3, #16
	ldr r3, [r0, #1448]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #488]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #552]
	lsr r5, r3, #16
	ldr r3, [r0, #1452]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #492]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #556]
	lsr r5, r3, #16
	ldr r3, [r0, #1456]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #496]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #560]
	lsr r5, r3, #16
	ldr r3, [r0, #1460]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #500]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #564]
	lsr r5, r3, #16
	ldr r3, [r0, #1464]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #504]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #568]
	lsr r5, r3, #16
	ldr r3, [r0, #1468]
	add r3, r3, #131072
	sub r3, r3, #4
	ldr r2, [r0, #508]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #572]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #512]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #512]
	lsr r5, r3, #16
	ldr r3, [r0, #516]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #516]
	lsr r5, r3, #16
	ldr r3, [r0, #520]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #520]
	lsr r5, r3, #16
	ldr r3, [r0, #524]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #524]
	lsr r5, r3, #16
	ldr r3, [r0, #528]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #528]
	lsr r5, r3, #16
	ldr r3, [r0, #532]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #532]
	lsr r5, r3, #16
	ldr r3, [r0, #536]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #536]
	lsr r5, r3, #16
	ldr r3, [r0, #540]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #540]
	lsr r5, r3, #16
	ldr r3, [r0, #544]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #544]
	lsr r5, r3, #16
	ldr r3, [r0, #548]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #548]
	lsr r5, r3, #16
	ldr r3, [r0, #552]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #552]
	lsr r5, r3, #16
	ldr r3, [r0, #556]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #556]
	lsr r5, r3, #16
	ldr r3, [r0, #560]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #560]
	lsr r5, r3, #16
	ldr r3, [r0, #564]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #564]
	lsr r5, r3, #16
	ldr r3, [r0, #568]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #568]
	lsr r5, r3, #16
	ldr r3, [r0, #572]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #572]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #512]
	add r3, r3, r5
	str r3, [r0, #512]
	ldr r9, [r0, #56]
	ldr r2, [r0, #320]
	ldr r3, [r0, #384]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #320]
	str r3, [r0, #384]
	ldr r2, [r0, #324]
	ldr r3, [r0, #388]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #324]
	str r3, [r0, #388]
	ldr r2, [r0, #328]
	ldr r3, [r0, #392]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #328]
	str r3, [r0, #392]
	ldr r2, [r0, #332]
	ldr r3, [r0, #396]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #332]
	str r3, [r0, #396]
	ldr r2, [r0, #336]
	ldr r3, [r0, #400]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #336]
	str r3, [r0, #400]
	ldr r2, [r0, #340]
	ldr r3, [r0, #404]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #340]
	str r3, [r0, #404]
	ldr r2, [r0, #344]
	ldr r3, [r0, #408]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #344]
	str r3, [r0, #408]
	ldr r2, [r0, #348]
	ldr r3, [r0, #412]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #348]
	str r3, [r0, #412]
	ldr r2, [r0, #352]
	ldr r3, [r0, #416]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #352]
	str r3, [r0, #416]
	ldr r2, [r0, #356]
	ldr r3, [r0, #420]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #356]
	str r3, [r0, #420]
	ldr r2, [r0, #360]
	ldr r3, [r0, #424]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #360]
	str r3, [r0, #424]
	ldr r2, [r0, #364]
	ldr r3, [r0, #428]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #364]
	str r3, [r0, #428]
	ldr r2, [r0, #368]
	ldr r3, [r0, #432]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #368]
	str r3, [r0, #432]
	ldr r2, [r0, #372]
	ldr r3, [r0, #436]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #372]
	str r3, [r0, #436]
	ldr r2, [r0, #376]
	ldr r3, [r0, #440]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #376]
	str r3, [r0, #440]
	ldr r2, [r0, #380]
	ldr r3, [r0, #444]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #380]
	str r3, [r0, #444]
	ldr r2, [r0, #448]
	ldr r3, [r0, #512]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #448]
	str r3, [r0, #512]
	ldr r2, [r0, #452]
	ldr r3, [r0, #516]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #452]
	str r3, [r0, #516]
	ldr r2, [r0, #456]
	ldr r3, [r0, #520]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #456]
	str r3, [r0, #520]
	ldr r2, [r0, #460]
	ldr r3, [r0, #524]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #460]
	str r3, [r0, #524]
	ldr r2, [r0, #464]
	ldr r3, [r0, #528]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #464]
	str r3, [r0, #528]
	ldr r2, [r0, #468]
	ldr r3, [r0, #532]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #468]
	str r3, [r0, #532]
	ldr r2, [r0, #472]
	ldr r3, [r0, #536]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #472]
	str r3, [r0, #536]
	ldr r2, [r0, #476]
	ldr r3, [r0, #540]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #476]
	str r3, [r0, #540]
	ldr r2, [r0, #480]
	ldr r3, [r0, #544]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #480]
	str r3, [r0, #544]
	ldr r2, [r0, #484]
	ldr r3, [r0, #548]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #484]
	str r3, [r0, #548]
	ldr r2, [r0, #488]
	ldr r3, [r0, #552]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #488]
	str r3, [r0, #552]
	ldr r2, [r0, #492]
	ldr r3, [r0, #556]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #492]
	str r3, [r0, #556]
	ldr r2, [r0, #496]
	ldr r3, [r0, #560]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #496]
	str r3, [r0, #560]
	ldr r2, [r0, #500]
	ldr r3, [r0, #564]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #500]
	str r3, [r0, #564]
	ldr r2, [r0, #504]
	ldr r3, [r0, #568]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #504]
	str r3, [r0, #568]
	ldr r2, [r0, #508]
	ldr r3, [r0, #572]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #508]
	str r3, [r0, #572]
	movw r6, #65535
	mov r8, #38
	mov r5, #0
	ldr r3, [r0, #128]
	add r3, r3, #262144
	sub r3, r3, #76
	ldr r2, [r0, #64]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #576]
	lsr r5, r3, #16
	ldr r3, [r0, #132]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #68]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #580]
	lsr r5, r3, #16
	ldr r3, [r0, #136]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #72]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #584]
	lsr r5, r3, #16
	ldr r3, [r0, #140]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #76]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #588]
	lsr r5, r3, #16
	ldr r3, [r0, #144]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #80]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #592]
	lsr r5, r3, #16
	ldr r3, [r0, #148]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #84]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #596]
	lsr r5, r3, #16
	ldr r3, [r0, #152]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #88]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #600]
	lsr r5, r3, #16
	ldr r3, [r0, #156]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #92]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #604]
	lsr r5, r3, #16
	ldr r3, [r0, #160]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #96]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #608]
	lsr r5, r3, #16
	ldr r3, [r0, #164]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #100]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #612]
	lsr r5, r3, #16
	ldr r3, [r0, #168]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #104]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #616]
	lsr r5, r3, #16
	ldr r3, [r0, #172]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #108]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #620]
	lsr r5, r3, #16
	ldr r3, [r0, #176]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #112]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #624]
	lsr r5, r3, #16
	ldr r3, [r0, #180]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #116]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #628]
	lsr r5, r3, #16
	ldr r3, [r0, #184]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #120]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #632]
	lsr r5, r3, #16
	ldr r3, [r0, #188]
	add r3, r3, #131072
	sub r3, r3, #4
	ldr r2, [r0, #124]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #636]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #576]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #576]
	lsr r5, r3, #16
	ldr r3, [r0, #580]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #580]
	lsr r5, r3, #16
	ldr r3, [r0, #584]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #584]
	lsr r5, r3, #16
	ldr r3, [r0, #588]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #588]
	lsr r5, r3, #16
	ldr r3, [r0, #592]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #592]
	lsr r5, r3, #16
	ldr r3, [r0, #596]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #596]
	lsr r5, r3, #16
	ldr r3, [r0, #600]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #600]
	lsr r5, r3, #16
	ldr r3, [r0, #604]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #604]
	lsr r5, r3, #16
	ldr r3, [r0, #608]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #608]
	lsr r5, r3, #16
	ldr r3, [r0, #612]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #612]
	lsr r5, r3, #16
	ldr r3, [r0, #616]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #616]
	lsr r5, r3, #16
	ldr r3, [r0, #620]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #620]
	lsr r5, r3, #16
	ldr r3, [r0, #624]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #624]
	lsr r5, r3, #16
	ldr r3, [r0, #628]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #628]
	lsr r5, r3, #16
	ldr r3, [r0, #632]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #632]
	lsr r5, r3, #16
	ldr r3, [r0, #636]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #636]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #576]
	add r3, r3, r5
	str r3, [r0, #576]
	movw r1, #576
	movw r2, #576
	movw r3, #320
	add r8, r0, r1
	add r5, r0, r2
	add r9, r0, r3
	ldr r2, [r9, #0]
	ldr r3, [r9, #4]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1472]
	ldr r2, [r9, #8]
	ldr r3, [r9, #12]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1476]
	ldr r2, [r9, #16]
	ldr r3, [r9, #20]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1480]
	ldr r2, [r9, #24]
	ldr r3, [r9, #28]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1484]
	ldr r2, [r9, #32]
	ldr r3, [r9, #36]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1488]
	ldr r2, [r9, #40]
	ldr r3, [r9, #44]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1492]
	ldr r2, [r9, #48]
	ldr r3, [r9, #52]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1496]
	ldr r2, [r9, #56]
	ldr r3, [r9, #60]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1500]
	mov r3, #0
	str r3, [r0, #1536]
	str r3, [r0, #1540]
	str r3, [r0, #1544]
	str r3, [r0, #1548]
	str r3, [r0, #1552]
	str r3, [r0, #1556]
	str r3, [r0, #1560]
	str r3, [r0, #1564]
	mov r7, r0
	mov r9, #8
23:
	ldr r1, [r5, #0]
	ldr r2, [r5, #4]
	add r1, r1, r2, lsl #16
	mov r4, #0
	ldr r2, [r0, #1472]
	ldr r3, [r7, #1536]
	umaal r3, r4, r1, r2
	str r3, [r7, #1536]
	ldr r2, [r0, #1476]
	ldr r3, [r7, #1540]
	umaal r3, r4, r1, r2
	str r3, [r7, #1540]
	ldr r2, [r0, #1480]
	ldr r3, [r7, #1544]
	umaal r3, r4, r1, r2
	str r3, [r7, #1544]
	ldr r2, [r0, #1484]
	ldr r3, [r7, #1548]
	umaal r3, r4, r1, r2
	str r3, [r7, #1548]
	ldr r2, [r0, #1488]
	ldr r3, [r7, #1552]
	umaal r3, r4, r1, r2
	str r3, [r7, #1552]
	ldr r2, [r0, #1492]
	ldr r3, [r7, #1556]
	umaal r3, r4, r1, r2
	str r3, [r7, #1556]
	ldr r2, [r0, #1496]
	ldr r3, [r7, #1560]
	umaal r3, r4, r1, r2
	str r3, [r7, #1560]
	ldr r2, [r0, #1500]
	ldr r3, [r7, #1564]
	umaal r3, r4, r1, r2
	str r3, [r7, #1564]
	str r4, [r7, #1568]
	add r7, r7, #4
	add r5, r5, #8
	subs r9, r9, #1
	bne 23b
	mov r9, r8
	mov r8, #38
	movw r6, #65535
	mov r4, #0
	ldr r3, [r0, #1536]
	ldr r2, [r0, #1568]
	umaal r3, r4, r8, r2
	str r3, [r0, #1536]
	ldr r3, [r0, #1540]
	ldr r2, [r0, #1572]
	umaal r3, r4, r8, r2
	str r3, [r0, #1540]
	ldr r3, [r0, #1544]
	ldr r2, [r0, #1576]
	umaal r3, r4, r8, r2
	str r3, [r0, #1544]
	ldr r3, [r0, #1548]
	ldr r2, [r0, #1580]
	umaal r3, r4, r8, r2
	str r3, [r0, #1548]
	ldr r3, [r0, #1552]
	ldr r2, [r0, #1584]
	umaal r3, r4, r8, r2
	str r3, [r0, #1552]
	ldr r3, [r0, #1556]
	ldr r2, [r0, #1588]
	umaal r3, r4, r8, r2
	str r3, [r0, #1556]
	ldr r3, [r0, #1560]
	ldr r2, [r0, #1592]
	umaal r3, r4, r8, r2
	str r3, [r0, #1560]
	ldr r3, [r0, #1564]
	ldr r2, [r0, #1596]
	umaal r3, r4, r8, r2
	str r3, [r0, #1564]
	mul r4, r4, r8
	mov r2, #0
	ldr r3, [r0, #1536]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #0]
	lsr r3, r3, #16
	str r3, [r9, #4]
	ldr r3, [r0, #1540]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #8]
	lsr r3, r3, #16
	str r3, [r9, #12]
	ldr r3, [r0, #1544]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #16]
	lsr r3, r3, #16
	str r3, [r9, #20]
	ldr r3, [r0, #1548]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #24]
	lsr r3, r3, #16
	str r3, [r9, #28]
	ldr r3, [r0, #1552]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #32]
	lsr r3, r3, #16
	str r3, [r9, #36]
	ldr r3, [r0, #1556]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #40]
	lsr r3, r3, #16
	str r3, [r9, #44]
	ldr r3, [r0, #1560]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #48]
	lsr r3, r3, #16
	str r3, [r9, #52]
	ldr r3, [r0, #1564]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #56]
	lsr r3, r3, #16
	str r3, [r9, #60]
	mul r4, r4, r8
	ldr r3, [r9, #0]
	add r3, r3, r4
	str r3, [r9, #0]
	movw r6, #65535
	mov r8, #38
	mov r5, #0
	ldr r3, [r0, #128]
	ldr r2, [r0, #64]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #640]
	lsr r5, r3, #16
	ldr r3, [r0, #132]
	ldr r2, [r0, #68]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #644]
	lsr r5, r3, #16
	ldr r3, [r0, #136]
	ldr r2, [r0, #72]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #648]
	lsr r5, r3, #16
	ldr r3, [r0, #140]
	ldr r2, [r0, #76]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #652]
	lsr r5, r3, #16
	ldr r3, [r0, #144]
	ldr r2, [r0, #80]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #656]
	lsr r5, r3, #16
	ldr r3, [r0, #148]
	ldr r2, [r0, #84]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #660]
	lsr r5, r3, #16
	ldr r3, [r0, #152]
	ldr r2, [r0, #88]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #664]
	lsr r5, r3, #16
	ldr r3, [r0, #156]
	ldr r2, [r0, #92]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #668]
	lsr r5, r3, #16
	ldr r3, [r0, #160]
	ldr r2, [r0, #96]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #672]
	lsr r5, r3, #16
	ldr r3, [r0, #164]
	ldr r2, [r0, #100]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #676]
	lsr r5, r3, #16
	ldr r3, [r0, #168]
	ldr r2, [r0, #104]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #680]
	lsr r5, r3, #16
	ldr r3, [r0, #172]
	ldr r2, [r0, #108]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #684]
	lsr r5, r3, #16
	ldr r3, [r0, #176]
	ldr r2, [r0, #112]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #688]
	lsr r5, r3, #16
	ldr r3, [r0, #180]
	ldr r2, [r0, #116]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #692]
	lsr r5, r3, #16
	ldr r3, [r0, #184]
	ldr r2, [r0, #120]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #696]
	lsr r5, r3, #16
	ldr r3, [r0, #188]
	ldr r2, [r0, #124]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #700]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #640]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #640]
	lsr r5, r3, #16
	ldr r3, [r0, #644]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #644]
	lsr r5, r3, #16
	ldr r3, [r0, #648]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #648]
	lsr r5, r3, #16
	ldr r3, [r0, #652]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #652]
	lsr r5, r3, #16
	ldr r3, [r0, #656]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #656]
	lsr r5, r3, #16
	ldr r3, [r0, #660]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #660]
	lsr r5, r3, #16
	ldr r3, [r0, #664]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #664]
	lsr r5, r3, #16
	ldr r3, [r0, #668]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #668]
	lsr r5, r3, #16
	ldr r3, [r0, #672]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #672]
	lsr r5, r3, #16
	ldr r3, [r0, #676]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #676]
	lsr r5, r3, #16
	ldr r3, [r0, #680]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #680]
	lsr r5, r3, #16
	ldr r3, [r0, #684]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #684]
	lsr r5, r3, #16
	ldr r3, [r0, #688]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #688]
	lsr r5, r3, #16
	ldr r3, [r0, #692]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #692]
	lsr r5, r3, #16
	ldr r3, [r0, #696]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #696]
	lsr r5, r3, #16
	ldr r3, [r0, #700]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #700]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #640]
	add r3, r3, r5
	str r3, [r0, #640]
	movw r1, #640
	movw r2, #640
	movw r3, #384
	add r8, r0, r1
	add r5, r0, r2
	add r9, r0, r3
	ldr r2, [r9, #0]
	ldr r3, [r9, #4]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1472]
	ldr r2, [r9, #8]
	ldr r3, [r9, #12]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1476]
	ldr r2, [r9, #16]
	ldr r3, [r9, #20]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1480]
	ldr r2, [r9, #24]
	ldr r3, [r9, #28]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1484]
	ldr r2, [r9, #32]
	ldr r3, [r9, #36]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1488]
	ldr r2, [r9, #40]
	ldr r3, [r9, #44]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1492]
	ldr r2, [r9, #48]
	ldr r3, [r9, #52]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1496]
	ldr r2, [r9, #56]
	ldr r3, [r9, #60]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1500]
	mov r3, #0
	str r3, [r0, #1536]
	str r3, [r0, #1540]
	str r3, [r0, #1544]
	str r3, [r0, #1548]
	str r3, [r0, #1552]
	str r3, [r0, #1556]
	str r3, [r0, #1560]
	str r3, [r0, #1564]
	mov r7, r0
	mov r9, #8
24:
	ldr r1, [r5, #0]
	ldr r2, [r5, #4]
	add r1, r1, r2, lsl #16
	mov r4, #0
	ldr r2, [r0, #1472]
	ldr r3, [r7, #1536]
	umaal r3, r4, r1, r2
	str r3, [r7, #1536]
	ldr r2, [r0, #1476]
	ldr r3, [r7, #1540]
	umaal r3, r4, r1, r2
	str r3, [r7, #1540]
	ldr r2, [r0, #1480]
	ldr r3, [r7, #1544]
	umaal r3, r4, r1, r2
	str r3, [r7, #1544]
	ldr r2, [r0, #1484]
	ldr r3, [r7, #1548]
	umaal r3, r4, r1, r2
	str r3, [r7, #1548]
	ldr r2, [r0, #1488]
	ldr r3, [r7, #1552]
	umaal r3, r4, r1, r2
	str r3, [r7, #1552]
	ldr r2, [r0, #1492]
	ldr r3, [r7, #1556]
	umaal r3, r4, r1, r2
	str r3, [r7, #1556]
	ldr r2, [r0, #1496]
	ldr r3, [r7, #1560]
	umaal r3, r4, r1, r2
	str r3, [r7, #1560]
	ldr r2, [r0, #1500]
	ldr r3, [r7, #1564]
	umaal r3, r4, r1, r2
	str r3, [r7, #1564]
	str r4, [r7, #1568]
	add r7, r7, #4
	add r5, r5, #8
	subs r9, r9, #1
	bne 24b
	mov r9, r8
	mov r8, #38
	movw r6, #65535
	mov r4, #0
	ldr r3, [r0, #1536]
	ldr r2, [r0, #1568]
	umaal r3, r4, r8, r2
	str r3, [r0, #1536]
	ldr r3, [r0, #1540]
	ldr r2, [r0, #1572]
	umaal r3, r4, r8, r2
	str r3, [r0, #1540]
	ldr r3, [r0, #1544]
	ldr r2, [r0, #1576]
	umaal r3, r4, r8, r2
	str r3, [r0, #1544]
	ldr r3, [r0, #1548]
	ldr r2, [r0, #1580]
	umaal r3, r4, r8, r2
	str r3, [r0, #1548]
	ldr r3, [r0, #1552]
	ldr r2, [r0, #1584]
	umaal r3, r4, r8, r2
	str r3, [r0, #1552]
	ldr r3, [r0, #1556]
	ldr r2, [r0, #1588]
	umaal r3, r4, r8, r2
	str r3, [r0, #1556]
	ldr r3, [r0, #1560]
	ldr r2, [r0, #1592]
	umaal r3, r4, r8, r2
	str r3, [r0, #1560]
	ldr r3, [r0, #1564]
	ldr r2, [r0, #1596]
	umaal r3, r4, r8, r2
	str r3, [r0, #1564]
	mul r4, r4, r8
	mov r2, #0
	ldr r3, [r0, #1536]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #0]
	lsr r3, r3, #16
	str r3, [r9, #4]
	ldr r3, [r0, #1540]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #8]
	lsr r3, r3, #16
	str r3, [r9, #12]
	ldr r3, [r0, #1544]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #16]
	lsr r3, r3, #16
	str r3, [r9, #20]
	ldr r3, [r0, #1548]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #24]
	lsr r3, r3, #16
	str r3, [r9, #28]
	ldr r3, [r0, #1552]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #32]
	lsr r3, r3, #16
	str r3, [r9, #36]
	ldr r3, [r0, #1556]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #40]
	lsr r3, r3, #16
	str r3, [r9, #44]
	ldr r3, [r0, #1560]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #48]
	lsr r3, r3, #16
	str r3, [r9, #52]
	ldr r3, [r0, #1564]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #56]
	lsr r3, r3, #16
	str r3, [r9, #60]
	mul r4, r4, r8
	ldr r3, [r9, #0]
	add r3, r3, r4
	str r3, [r9, #0]
	movw r1, #704
	movw r2, #256
	movw r3, #448
	add r8, r0, r1
	add r5, r0, r2
	add r9, r0, r3
	ldr r2, [r9, #0]
	ldr r3, [r9, #4]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1472]
	ldr r2, [r9, #8]
	ldr r3, [r9, #12]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1476]
	ldr r2, [r9, #16]
	ldr r3, [r9, #20]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1480]
	ldr r2, [r9, #24]
	ldr r3, [r9, #28]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1484]
	ldr r2, [r9, #32]
	ldr r3, [r9, #36]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1488]
	ldr r2, [r9, #40]
	ldr r3, [r9, #44]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1492]
	ldr r2, [r9, #48]
	ldr r3, [r9, #52]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1496]
	ldr r2, [r9, #56]
	ldr r3, [r9, #60]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1500]
	mov r3, #0
	str r3, [r0, #1536]
	str r3, [r0, #1540]
	str r3, [r0, #1544]
	str r3, [r0, #1548]
	str r3, [r0, #1552]
	str r3, [r0, #1556]
	str r3, [r0, #1560]
	str r3, [r0, #1564]
	mov r7, r0
	mov r9, #8
25:
	ldr r1, [r5, #0]
	ldr r2, [r5, #4]
	add r1, r1, r2, lsl #16
	mov r4, #0
	ldr r2, [r0, #1472]
	ldr r3, [r7, #1536]
	umaal r3, r4, r1, r2
	str r3, [r7, #1536]
	ldr r2, [r0, #1476]
	ldr r3, [r7, #1540]
	umaal r3, r4, r1, r2
	str r3, [r7, #1540]
	ldr r2, [r0, #1480]
	ldr r3, [r7, #1544]
	umaal r3, r4, r1, r2
	str r3, [r7, #1544]
	ldr r2, [r0, #1484]
	ldr r3, [r7, #1548]
	umaal r3, r4, r1, r2
	str r3, [r7, #1548]
	ldr r2, [r0, #1488]
	ldr r3, [r7, #1552]
	umaal r3, r4, r1, r2
	str r3, [r7, #1552]
	ldr r2, [r0, #1492]
	ldr r3, [r7, #1556]
	umaal r3, r4, r1, r2
	str r3, [r7, #1556]
	ldr r2, [r0, #1496]
	ldr r3, [r7, #1560]
	umaal r3, r4, r1, r2
	str r3, [r7, #1560]
	ldr r2, [r0, #1500]
	ldr r3, [r7, #1564]
	umaal r3, r4, r1, r2
	str r3, [r7, #1564]
	str r4, [r7, #1568]
	add r7, r7, #4
	add r5, r5, #8
	subs r9, r9, #1
	bne 25b
	mov r9, r8
	mov r8, #38
	movw r6, #65535
	mov r4, #0
	ldr r3, [r0, #1536]
	ldr r2, [r0, #1568]
	umaal r3, r4, r8, r2
	str r3, [r0, #1536]
	ldr r3, [r0, #1540]
	ldr r2, [r0, #1572]
	umaal r3, r4, r8, r2
	str r3, [r0, #1540]
	ldr r3, [r0, #1544]
	ldr r2, [r0, #1576]
	umaal r3, r4, r8, r2
	str r3, [r0, #1544]
	ldr r3, [r0, #1548]
	ldr r2, [r0, #1580]
	umaal r3, r4, r8, r2
	str r3, [r0, #1548]
	ldr r3, [r0, #1552]
	ldr r2, [r0, #1584]
	umaal r3, r4, r8, r2
	str r3, [r0, #1552]
	ldr r3, [r0, #1556]
	ldr r2, [r0, #1588]
	umaal r3, r4, r8, r2
	str r3, [r0, #1556]
	ldr r3, [r0, #1560]
	ldr r2, [r0, #1592]
	umaal r3, r4, r8, r2
	str r3, [r0, #1560]
	ldr r3, [r0, #1564]
	ldr r2, [r0, #1596]
	umaal r3, r4, r8, r2
	str r3, [r0, #1564]
	mul r4, r4, r8
	mov r2, #0
	ldr r3, [r0, #1536]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #0]
	lsr r3, r3, #16
	str r3, [r9, #4]
	ldr r3, [r0, #1540]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #8]
	lsr r3, r3, #16
	str r3, [r9, #12]
	ldr r3, [r0, #1544]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #16]
	lsr r3, r3, #16
	str r3, [r9, #20]
	ldr r3, [r0, #1548]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #24]
	lsr r3, r3, #16
	str r3, [r9, #28]
	ldr r3, [r0, #1552]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #32]
	lsr r3, r3, #16
	str r3, [r9, #36]
	ldr r3, [r0, #1556]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #40]
	lsr r3, r3, #16
	str r3, [r9, #44]
	ldr r3, [r0, #1560]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #48]
	lsr r3, r3, #16
	str r3, [r9, #52]
	ldr r3, [r0, #1564]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #56]
	lsr r3, r3, #16
	str r3, [r9, #60]
	mul r4, r4, r8
	ldr r3, [r9, #0]
	add r3, r3, r4
	str r3, [r9, #0]
	movw r6, #65535
	mov r8, #38
	mov r5, #0
	ldr r3, [r0, #192]
	ldr r2, [r0, #192]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #768]
	lsr r5, r3, #16
	ldr r3, [r0, #196]
	ldr r2, [r0, #196]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #772]
	lsr r5, r3, #16
	ldr r3, [r0, #200]
	ldr r2, [r0, #200]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #776]
	lsr r5, r3, #16
	ldr r3, [r0, #204]
	ldr r2, [r0, #204]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #780]
	lsr r5, r3, #16
	ldr r3, [r0, #208]
	ldr r2, [r0, #208]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #784]
	lsr r5, r3, #16
	ldr r3, [r0, #212]
	ldr r2, [r0, #212]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #788]
	lsr r5, r3, #16
	ldr r3, [r0, #216]
	ldr r2, [r0, #216]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #792]
	lsr r5, r3, #16
	ldr r3, [r0, #220]
	ldr r2, [r0, #220]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #796]
	lsr r5, r3, #16
	ldr r3, [r0, #224]
	ldr r2, [r0, #224]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #800]
	lsr r5, r3, #16
	ldr r3, [r0, #228]
	ldr r2, [r0, #228]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #804]
	lsr r5, r3, #16
	ldr r3, [r0, #232]
	ldr r2, [r0, #232]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #808]
	lsr r5, r3, #16
	ldr r3, [r0, #236]
	ldr r2, [r0, #236]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #812]
	lsr r5, r3, #16
	ldr r3, [r0, #240]
	ldr r2, [r0, #240]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #816]
	lsr r5, r3, #16
	ldr r3, [r0, #244]
	ldr r2, [r0, #244]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #820]
	lsr r5, r3, #16
	ldr r3, [r0, #248]
	ldr r2, [r0, #248]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #824]
	lsr r5, r3, #16
	ldr r3, [r0, #252]
	ldr r2, [r0, #252]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #828]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #768]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #768]
	lsr r5, r3, #16
	ldr r3, [r0, #772]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #772]
	lsr r5, r3, #16
	ldr r3, [r0, #776]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #776]
	lsr r5, r3, #16
	ldr r3, [r0, #780]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #780]
	lsr r5, r3, #16
	ldr r3, [r0, #784]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #784]
	lsr r5, r3, #16
	ldr r3, [r0, #788]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #788]
	lsr r5, r3, #16
	ldr r3, [r0, #792]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #792]
	lsr r5, r3, #16
	ldr r3, [r0, #796]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #796]
	lsr r5, r3, #16
	ldr r3, [r0, #800]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #800]
	lsr r5, r3, #16
	ldr r3, [r0, #804]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #804]
	lsr r5, r3, #16
	ldr r3, [r0, #808]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #808]
	lsr r5, r3, #16
	ldr r3, [r0, #812]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #812]
	lsr r5, r3, #16
	ldr r3, [r0, #816]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #816]
	lsr r5, r3, #16
	ldr r3, [r0, #820]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #820]
	lsr r5, r3, #16
	ldr r3, [r0, #824]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #824]
	lsr r5, r3, #16
	ldr r3, [r0, #828]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #828]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #768]
	add r3, r3, r5
	str r3, [r0, #768]
	movw r6, #65535
	mov r8, #38
	mov r5, #0
	ldr r3, [r0, #640]
	add r3, r3, #262144
	sub r3, r3, #76
	ldr r2, [r0, #576]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #832]
	lsr r5, r3, #16
	ldr r3, [r0, #644]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #580]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #836]
	lsr r5, r3, #16
	ldr r3, [r0, #648]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #584]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #840]
	lsr r5, r3, #16
	ldr r3, [r0, #652]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #588]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #844]
	lsr r5, r3, #16
	ldr r3, [r0, #656]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #592]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #848]
	lsr r5, r3, #16
	ldr r3, [r0, #660]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #596]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #852]
	lsr r5, r3, #16
	ldr r3, [r0, #664]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #600]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #856]
	lsr r5, r3, #16
	ldr r3, [r0, #668]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #604]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #860]
	lsr r5, r3, #16
	ldr r3, [r0, #672]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #608]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #864]
	lsr r5, r3, #16
	ldr r3, [r0, #676]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #612]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #868]
	lsr r5, r3, #16
	ldr r3, [r0, #680]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #616]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #872]
	lsr r5, r3, #16
	ldr r3, [r0, #684]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #620]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #876]
	lsr r5, r3, #16
	ldr r3, [r0, #688]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #624]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #880]
	lsr r5, r3, #16
	ldr r3, [r0, #692]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #628]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #884]
	lsr r5, r3, #16
	ldr r3, [r0, #696]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #632]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #888]
	lsr r5, r3, #16
	ldr r3, [r0, #700]
	add r3, r3, #131072
	sub r3, r3, #4
	ldr r2, [r0, #636]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #892]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #832]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #832]
	lsr r5, r3, #16
	ldr r3, [r0, #836]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #836]
	lsr r5, r3, #16
	ldr r3, [r0, #840]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #840]
	lsr r5, r3, #16
	ldr r3, [r0, #844]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #844]
	lsr r5, r3, #16
	ldr r3, [r0, #848]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #848]
	lsr r5, r3, #16
	ldr r3, [r0, #852]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #852]
	lsr r5, r3, #16
	ldr r3, [r0, #856]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #856]
	lsr r5, r3, #16
	ldr r3, [r0, #860]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #860]
	lsr r5, r3, #16
	ldr r3, [r0, #864]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #864]
	lsr r5, r3, #16
	ldr r3, [r0, #868]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #868]
	lsr r5, r3, #16
	ldr r3, [r0, #872]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #872]
	lsr r5, r3, #16
	ldr r3, [r0, #876]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #876]
	lsr r5, r3, #16
	ldr r3, [r0, #880]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #880]
	lsr r5, r3, #16
	ldr r3, [r0, #884]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #884]
	lsr r5, r3, #16
	ldr r3, [r0, #888]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #888]
	lsr r5, r3, #16
	ldr r3, [r0, #892]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #892]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #832]
	add r3, r3, r5
	str r3, [r0, #832]
	movw r6, #65535
	mov r8, #38
	mov r5, #0
	ldr r3, [r0, #640]
	ldr r2, [r0, #576]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #896]
	lsr r5, r3, #16
	ldr r3, [r0, #644]
	ldr r2, [r0, #580]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #900]
	lsr r5, r3, #16
	ldr r3, [r0, #648]
	ldr r2, [r0, #584]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #904]
	lsr r5, r3, #16
	ldr r3, [r0, #652]
	ldr r2, [r0, #588]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #908]
	lsr r5, r3, #16
	ldr r3, [r0, #656]
	ldr r2, [r0, #592]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #912]
	lsr r5, r3, #16
	ldr r3, [r0, #660]
	ldr r2, [r0, #596]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #916]
	lsr r5, r3, #16
	ldr r3, [r0, #664]
	ldr r2, [r0, #600]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #920]
	lsr r5, r3, #16
	ldr r3, [r0, #668]
	ldr r2, [r0, #604]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #924]
	lsr r5, r3, #16
	ldr r3, [r0, #672]
	ldr r2, [r0, #608]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #928]
	lsr r5, r3, #16
	ldr r3, [r0, #676]
	ldr r2, [r0, #612]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #932]
	lsr r5, r3, #16
	ldr r3, [r0, #680]
	ldr r2, [r0, #616]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #936]
	lsr r5, r3, #16
	ldr r3, [r0, #684]
	ldr r2, [r0, #620]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #940]
	lsr r5, r3, #16
	ldr r3, [r0, #688]
	ldr r2, [r0, #624]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #944]
	lsr r5, r3, #16
	ldr r3, [r0, #692]
	ldr r2, [r0, #628]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #948]
	lsr r5, r3, #16
	ldr r3, [r0, #696]
	ldr r2, [r0, #632]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #952]
	lsr r5, r3, #16
	ldr r3, [r0, #700]
	ldr r2, [r0, #636]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #956]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #896]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #896]
	lsr r5, r3, #16
	ldr r3, [r0, #900]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #900]
	lsr r5, r3, #16
	ldr r3, [r0, #904]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #904]
	lsr r5, r3, #16
	ldr r3, [r0, #908]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #908]
	lsr r5, r3, #16
	ldr r3, [r0, #912]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #912]
	lsr r5, r3, #16
	ldr r3, [r0, #916]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #916]
	lsr r5, r3, #16
	ldr r3, [r0, #920]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #920]
	lsr r5, r3, #16
	ldr r3, [r0, #924]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #924]
	lsr r5, r3, #16
	ldr r3, [r0, #928]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #928]
	lsr r5, r3, #16
	ldr r3, [r0, #932]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #932]
	lsr r5, r3, #16
	ldr r3, [r0, #936]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #936]
	lsr r5, r3, #16
	ldr r3, [r0, #940]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #940]
	lsr r5, r3, #16
	ldr r3, [r0, #944]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #944]
	lsr r5, r3, #16
	ldr r3, [r0, #948]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #948]
	lsr r5, r3, #16
	ldr r3, [r0, #952]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #952]
	lsr r5, r3, #16
	ldr r3, [r0, #956]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #956]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #896]
	add r3, r3, r5
	str r3, [r0, #896]
	movw r6, #65535
	mov r8, #38
	mov r5, #0
	ldr r3, [r0, #768]
	add r3, r3, #262144
	sub r3, r3, #76
	ldr r2, [r0, #704]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #960]
	lsr r5, r3, #16
	ldr r3, [r0, #772]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #708]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #964]
	lsr r5, r3, #16
	ldr r3, [r0, #776]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #712]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #968]
	lsr r5, r3, #16
	ldr r3, [r0, #780]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #716]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #972]
	lsr r5, r3, #16
	ldr r3, [r0, #784]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #720]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #976]
	lsr r5, r3, #16
	ldr r3, [r0, #788]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #724]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #980]
	lsr r5, r3, #16
	ldr r3, [r0, #792]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #728]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #984]
	lsr r5, r3, #16
	ldr r3, [r0, #796]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #732]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #988]
	lsr r5, r3, #16
	ldr r3, [r0, #800]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #736]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #992]
	lsr r5, r3, #16
	ldr r3, [r0, #804]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #740]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #996]
	lsr r5, r3, #16
	ldr r3, [r0, #808]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #744]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1000]
	lsr r5, r3, #16
	ldr r3, [r0, #812]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #748]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1004]
	lsr r5, r3, #16
	ldr r3, [r0, #816]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #752]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1008]
	lsr r5, r3, #16
	ldr r3, [r0, #820]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #756]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1012]
	lsr r5, r3, #16
	ldr r3, [r0, #824]
	add r3, r3, #262144
	sub r3, r3, #4
	ldr r2, [r0, #760]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1016]
	lsr r5, r3, #16
	ldr r3, [r0, #828]
	add r3, r3, #131072
	sub r3, r3, #4
	ldr r2, [r0, #764]
	sub r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1020]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #960]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #960]
	lsr r5, r3, #16
	ldr r3, [r0, #964]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #964]
	lsr r5, r3, #16
	ldr r3, [r0, #968]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #968]
	lsr r5, r3, #16
	ldr r3, [r0, #972]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #972]
	lsr r5, r3, #16
	ldr r3, [r0, #976]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #976]
	lsr r5, r3, #16
	ldr r3, [r0, #980]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #980]
	lsr r5, r3, #16
	ldr r3, [r0, #984]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #984]
	lsr r5, r3, #16
	ldr r3, [r0, #988]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #988]
	lsr r5, r3, #16
	ldr r3, [r0, #992]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #992]
	lsr r5, r3, #16
	ldr r3, [r0, #996]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #996]
	lsr r5, r3, #16
	ldr r3, [r0, #1000]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1000]
	lsr r5, r3, #16
	ldr r3, [r0, #1004]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1004]
	lsr r5, r3, #16
	ldr r3, [r0, #1008]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1008]
	lsr r5, r3, #16
	ldr r3, [r0, #1012]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1012]
	lsr r5, r3, #16
	ldr r3, [r0, #1016]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1016]
	lsr r5, r3, #16
	ldr r3, [r0, #1020]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1020]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #960]
	add r3, r3, r5
	str r3, [r0, #960]
	movw r6, #65535
	mov r8, #38
	mov r5, #0
	ldr r3, [r0, #768]
	ldr r2, [r0, #704]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1024]
	lsr r5, r3, #16
	ldr r3, [r0, #772]
	ldr r2, [r0, #708]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1028]
	lsr r5, r3, #16
	ldr r3, [r0, #776]
	ldr r2, [r0, #712]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1032]
	lsr r5, r3, #16
	ldr r3, [r0, #780]
	ldr r2, [r0, #716]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1036]
	lsr r5, r3, #16
	ldr r3, [r0, #784]
	ldr r2, [r0, #720]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1040]
	lsr r5, r3, #16
	ldr r3, [r0, #788]
	ldr r2, [r0, #724]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1044]
	lsr r5, r3, #16
	ldr r3, [r0, #792]
	ldr r2, [r0, #728]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1048]
	lsr r5, r3, #16
	ldr r3, [r0, #796]
	ldr r2, [r0, #732]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1052]
	lsr r5, r3, #16
	ldr r3, [r0, #800]
	ldr r2, [r0, #736]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1056]
	lsr r5, r3, #16
	ldr r3, [r0, #804]
	ldr r2, [r0, #740]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1060]
	lsr r5, r3, #16
	ldr r3, [r0, #808]
	ldr r2, [r0, #744]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1064]
	lsr r5, r3, #16
	ldr r3, [r0, #812]
	ldr r2, [r0, #748]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1068]
	lsr r5, r3, #16
	ldr r3, [r0, #816]
	ldr r2, [r0, #752]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1072]
	lsr r5, r3, #16
	ldr r3, [r0, #820]
	ldr r2, [r0, #756]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1076]
	lsr r5, r3, #16
	ldr r3, [r0, #824]
	ldr r2, [r0, #760]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1080]
	lsr r5, r3, #16
	ldr r3, [r0, #828]
	ldr r2, [r0, #764]
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1084]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #1024]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1024]
	lsr r5, r3, #16
	ldr r3, [r0, #1028]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1028]
	lsr r5, r3, #16
	ldr r3, [r0, #1032]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1032]
	lsr r5, r3, #16
	ldr r3, [r0, #1036]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1036]
	lsr r5, r3, #16
	ldr r3, [r0, #1040]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1040]
	lsr r5, r3, #16
	ldr r3, [r0, #1044]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1044]
	lsr r5, r3, #16
	ldr r3, [r0, #1048]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1048]
	lsr r5, r3, #16
	ldr r3, [r0, #1052]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1052]
	lsr r5, r3, #16
	ldr r3, [r0, #1056]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1056]
	lsr r5, r3, #16
	ldr r3, [r0, #1060]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1060]
	lsr r5, r3, #16
	ldr r3, [r0, #1064]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1064]
	lsr r5, r3, #16
	ldr r3, [r0, #1068]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1068]
	lsr r5, r3, #16
	ldr r3, [r0, #1072]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1072]
	lsr r5, r3, #16
	ldr r3, [r0, #1076]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1076]
	lsr r5, r3, #16
	ldr r3, [r0, #1080]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1080]
	lsr r5, r3, #16
	ldr r3, [r0, #1084]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1084]
	lsr r5, r3, #16
	mul r5, r5, r8
	ldr r3, [r0, #1024]
	add r3, r3, r5
	str r3, [r0, #1024]
	movw r1, #64
	movw r2, #832
	movw r3, #960
	add r8, r0, r1
	add r5, r0, r2
	add r9, r0, r3
	ldr r2, [r9, #0]
	ldr r3, [r9, #4]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1472]
	ldr r2, [r9, #8]
	ldr r3, [r9, #12]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1476]
	ldr r2, [r9, #16]
	ldr r3, [r9, #20]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1480]
	ldr r2, [r9, #24]
	ldr r3, [r9, #28]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1484]
	ldr r2, [r9, #32]
	ldr r3, [r9, #36]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1488]
	ldr r2, [r9, #40]
	ldr r3, [r9, #44]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1492]
	ldr r2, [r9, #48]
	ldr r3, [r9, #52]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1496]
	ldr r2, [r9, #56]
	ldr r3, [r9, #60]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1500]
	mov r3, #0
	str r3, [r0, #1536]
	str r3, [r0, #1540]
	str r3, [r0, #1544]
	str r3, [r0, #1548]
	str r3, [r0, #1552]
	str r3, [r0, #1556]
	str r3, [r0, #1560]
	str r3, [r0, #1564]
	mov r7, r0
	mov r9, #8
26:
	ldr r1, [r5, #0]
	ldr r2, [r5, #4]
	add r1, r1, r2, lsl #16
	mov r4, #0
	ldr r2, [r0, #1472]
	ldr r3, [r7, #1536]
	umaal r3, r4, r1, r2
	str r3, [r7, #1536]
	ldr r2, [r0, #1476]
	ldr r3, [r7, #1540]
	umaal r3, r4, r1, r2
	str r3, [r7, #1540]
	ldr r2, [r0, #1480]
	ldr r3, [r7, #1544]
	umaal r3, r4, r1, r2
	str r3, [r7, #1544]
	ldr r2, [r0, #1484]
	ldr r3, [r7, #1548]
	umaal r3, r4, r1, r2
	str r3, [r7, #1548]
	ldr r2, [r0, #1488]
	ldr r3, [r7, #1552]
	umaal r3, r4, r1, r2
	str r3, [r7, #1552]
	ldr r2, [r0, #1492]
	ldr r3, [r7, #1556]
	umaal r3, r4, r1, r2
	str r3, [r7, #1556]
	ldr r2, [r0, #1496]
	ldr r3, [r7, #1560]
	umaal r3, r4, r1, r2
	str r3, [r7, #1560]
	ldr r2, [r0, #1500]
	ldr r3, [r7, #1564]
	umaal r3, r4, r1, r2
	str r3, [r7, #1564]
	str r4, [r7, #1568]
	add r7, r7, #4
	add r5, r5, #8
	subs r9, r9, #1
	bne 26b
	mov r9, r8
	mov r8, #38
	movw r6, #65535
	mov r4, #0
	ldr r3, [r0, #1536]
	ldr r2, [r0, #1568]
	umaal r3, r4, r8, r2
	str r3, [r0, #1536]
	ldr r3, [r0, #1540]
	ldr r2, [r0, #1572]
	umaal r3, r4, r8, r2
	str r3, [r0, #1540]
	ldr r3, [r0, #1544]
	ldr r2, [r0, #1576]
	umaal r3, r4, r8, r2
	str r3, [r0, #1544]
	ldr r3, [r0, #1548]
	ldr r2, [r0, #1580]
	umaal r3, r4, r8, r2
	str r3, [r0, #1548]
	ldr r3, [r0, #1552]
	ldr r2, [r0, #1584]
	umaal r3, r4, r8, r2
	str r3, [r0, #1552]
	ldr r3, [r0, #1556]
	ldr r2, [r0, #1588]
	umaal r3, r4, r8, r2
	str r3, [r0, #1556]
	ldr r3, [r0, #1560]
	ldr r2, [r0, #1592]
	umaal r3, r4, r8, r2
	str r3, [r0, #1560]
	ldr r3, [r0, #1564]
	ldr r2, [r0, #1596]
	umaal r3, r4, r8, r2
	str r3, [r0, #1564]
	mul r4, r4, r8
	mov r2, #0
	ldr r3, [r0, #1536]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #0]
	lsr r3, r3, #16
	str r3, [r9, #4]
	ldr r3, [r0, #1540]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #8]
	lsr r3, r3, #16
	str r3, [r9, #12]
	ldr r3, [r0, #1544]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #16]
	lsr r3, r3, #16
	str r3, [r9, #20]
	ldr r3, [r0, #1548]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #24]
	lsr r3, r3, #16
	str r3, [r9, #28]
	ldr r3, [r0, #1552]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #32]
	lsr r3, r3, #16
	str r3, [r9, #36]
	ldr r3, [r0, #1556]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #40]
	lsr r3, r3, #16
	str r3, [r9, #44]
	ldr r3, [r0, #1560]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #48]
	lsr r3, r3, #16
	str r3, [r9, #52]
	ldr r3, [r0, #1564]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #56]
	lsr r3, r3, #16
	str r3, [r9, #60]
	mul r4, r4, r8
	ldr r3, [r9, #0]
	add r3, r3, r4
	str r3, [r9, #0]
	movw r1, #128
	movw r2, #1024
	movw r3, #896
	add r8, r0, r1
	add r5, r0, r2
	add r9, r0, r3
	ldr r2, [r9, #0]
	ldr r3, [r9, #4]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1472]
	ldr r2, [r9, #8]
	ldr r3, [r9, #12]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1476]
	ldr r2, [r9, #16]
	ldr r3, [r9, #20]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1480]
	ldr r2, [r9, #24]
	ldr r3, [r9, #28]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1484]
	ldr r2, [r9, #32]
	ldr r3, [r9, #36]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1488]
	ldr r2, [r9, #40]
	ldr r3, [r9, #44]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1492]
	ldr r2, [r9, #48]
	ldr r3, [r9, #52]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1496]
	ldr r2, [r9, #56]
	ldr r3, [r9, #60]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1500]
	mov r3, #0
	str r3, [r0, #1536]
	str r3, [r0, #1540]
	str r3, [r0, #1544]
	str r3, [r0, #1548]
	str r3, [r0, #1552]
	str r3, [r0, #1556]
	str r3, [r0, #1560]
	str r3, [r0, #1564]
	mov r7, r0
	mov r9, #8
27:
	ldr r1, [r5, #0]
	ldr r2, [r5, #4]
	add r1, r1, r2, lsl #16
	mov r4, #0
	ldr r2, [r0, #1472]
	ldr r3, [r7, #1536]
	umaal r3, r4, r1, r2
	str r3, [r7, #1536]
	ldr r2, [r0, #1476]
	ldr r3, [r7, #1540]
	umaal r3, r4, r1, r2
	str r3, [r7, #1540]
	ldr r2, [r0, #1480]
	ldr r3, [r7, #1544]
	umaal r3, r4, r1, r2
	str r3, [r7, #1544]
	ldr r2, [r0, #1484]
	ldr r3, [r7, #1548]
	umaal r3, r4, r1, r2
	str r3, [r7, #1548]
	ldr r2, [r0, #1488]
	ldr r3, [r7, #1552]
	umaal r3, r4, r1, r2
	str r3, [r7, #1552]
	ldr r2, [r0, #1492]
	ldr r3, [r7, #1556]
	umaal r3, r4, r1, r2
	str r3, [r7, #1556]
	ldr r2, [r0, #1496]
	ldr r3, [r7, #1560]
	umaal r3, r4, r1, r2
	str r3, [r7, #1560]
	ldr r2, [r0, #1500]
	ldr r3, [r7, #1564]
	umaal r3, r4, r1, r2
	str r3, [r7, #1564]
	str r4, [r7, #1568]
	add r7, r7, #4
	add r5, r5, #8
	subs r9, r9, #1
	bne 27b
	mov r9, r8
	mov r8, #38
	movw r6, #65535
	mov r4, #0
	ldr r3, [r0, #1536]
	ldr r2, [r0, #1568]
	umaal r3, r4, r8, r2
	str r3, [r0, #1536]
	ldr r3, [r0, #1540]
	ldr r2, [r0, #1572]
	umaal r3, r4, r8, r2
	str r3, [r0, #1540]
	ldr r3, [r0, #1544]
	ldr r2, [r0, #1576]
	umaal r3, r4, r8, r2
	str r3, [r0, #1544]
	ldr r3, [r0, #1548]
	ldr r2, [r0, #1580]
	umaal r3, r4, r8, r2
	str r3, [r0, #1548]
	ldr r3, [r0, #1552]
	ldr r2, [r0, #1584]
	umaal r3, r4, r8, r2
	str r3, [r0, #1552]
	ldr r3, [r0, #1556]
	ldr r2, [r0, #1588]
	umaal r3, r4, r8, r2
	str r3, [r0, #1556]
	ldr r3, [r0, #1560]
	ldr r2, [r0, #1592]
	umaal r3, r4, r8, r2
	str r3, [r0, #1560]
	ldr r3, [r0, #1564]
	ldr r2, [r0, #1596]
	umaal r3, r4, r8, r2
	str r3, [r0, #1564]
	mul r4, r4, r8
	mov r2, #0
	ldr r3, [r0, #1536]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #0]
	lsr r3, r3, #16
	str r3, [r9, #4]
	ldr r3, [r0, #1540]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #8]
	lsr r3, r3, #16
	str r3, [r9, #12]
	ldr r3, [r0, #1544]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #16]
	lsr r3, r3, #16
	str r3, [r9, #20]
	ldr r3, [r0, #1548]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #24]
	lsr r3, r3, #16
	str r3, [r9, #28]
	ldr r3, [r0, #1552]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #32]
	lsr r3, r3, #16
	str r3, [r9, #36]
	ldr r3, [r0, #1556]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #40]
	lsr r3, r3, #16
	str r3, [r9, #44]
	ldr r3, [r0, #1560]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #48]
	lsr r3, r3, #16
	str r3, [r9, #52]
	ldr r3, [r0, #1564]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #56]
	lsr r3, r3, #16
	str r3, [r9, #60]
	mul r4, r4, r8
	ldr r3, [r9, #0]
	add r3, r3, r4
	str r3, [r9, #0]
	movw r1, #192
	movw r2, #960
	movw r3, #1024
	add r8, r0, r1
	add r5, r0, r2
	add r9, r0, r3
	ldr r2, [r9, #0]
	ldr r3, [r9, #4]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1472]
	ldr r2, [r9, #8]
	ldr r3, [r9, #12]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1476]
	ldr r2, [r9, #16]
	ldr r3, [r9, #20]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1480]
	ldr r2, [r9, #24]
	ldr r3, [r9, #28]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1484]
	ldr r2, [r9, #32]
	ldr r3, [r9, #36]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1488]
	ldr r2, [r9, #40]
	ldr r3, [r9, #44]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1492]
	ldr r2, [r9, #48]
	ldr r3, [r9, #52]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1496]
	ldr r2, [r9, #56]
	ldr r3, [r9, #60]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1500]
	mov r3, #0
	str r3, [r0, #1536]
	str r3, [r0, #1540]
	str r3, [r0, #1544]
	str r3, [r0, #1548]
	str r3, [r0, #1552]
	str r3, [r0, #1556]
	str r3, [r0, #1560]
	str r3, [r0, #1564]
	mov r7, r0
	mov r9, #8
28:
	ldr r1, [r5, #0]
	ldr r2, [r5, #4]
	add r1, r1, r2, lsl #16
	mov r4, #0
	ldr r2, [r0, #1472]
	ldr r3, [r7, #1536]
	umaal r3, r4, r1, r2
	str r3, [r7, #1536]
	ldr r2, [r0, #1476]
	ldr r3, [r7, #1540]
	umaal r3, r4, r1, r2
	str r3, [r7, #1540]
	ldr r2, [r0, #1480]
	ldr r3, [r7, #1544]
	umaal r3, r4, r1, r2
	str r3, [r7, #1544]
	ldr r2, [r0, #1484]
	ldr r3, [r7, #1548]
	umaal r3, r4, r1, r2
	str r3, [r7, #1548]
	ldr r2, [r0, #1488]
	ldr r3, [r7, #1552]
	umaal r3, r4, r1, r2
	str r3, [r7, #1552]
	ldr r2, [r0, #1492]
	ldr r3, [r7, #1556]
	umaal r3, r4, r1, r2
	str r3, [r7, #1556]
	ldr r2, [r0, #1496]
	ldr r3, [r7, #1560]
	umaal r3, r4, r1, r2
	str r3, [r7, #1560]
	ldr r2, [r0, #1500]
	ldr r3, [r7, #1564]
	umaal r3, r4, r1, r2
	str r3, [r7, #1564]
	str r4, [r7, #1568]
	add r7, r7, #4
	add r5, r5, #8
	subs r9, r9, #1
	bne 28b
	mov r9, r8
	mov r8, #38
	movw r6, #65535
	mov r4, #0
	ldr r3, [r0, #1536]
	ldr r2, [r0, #1568]
	umaal r3, r4, r8, r2
	str r3, [r0, #1536]
	ldr r3, [r0, #1540]
	ldr r2, [r0, #1572]
	umaal r3, r4, r8, r2
	str r3, [r0, #1540]
	ldr r3, [r0, #1544]
	ldr r2, [r0, #1576]
	umaal r3, r4, r8, r2
	str r3, [r0, #1544]
	ldr r3, [r0, #1548]
	ldr r2, [r0, #1580]
	umaal r3, r4, r8, r2
	str r3, [r0, #1548]
	ldr r3, [r0, #1552]
	ldr r2, [r0, #1584]
	umaal r3, r4, r8, r2
	str r3, [r0, #1552]
	ldr r3, [r0, #1556]
	ldr r2, [r0, #1588]
	umaal r3, r4, r8, r2
	str r3, [r0, #1556]
	ldr r3, [r0, #1560]
	ldr r2, [r0, #1592]
	umaal r3, r4, r8, r2
	str r3, [r0, #1560]
	ldr r3, [r0, #1564]
	ldr r2, [r0, #1596]
	umaal r3, r4, r8, r2
	str r3, [r0, #1564]
	mul r4, r4, r8
	mov r2, #0
	ldr r3, [r0, #1536]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #0]
	lsr r3, r3, #16
	str r3, [r9, #4]
	ldr r3, [r0, #1540]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #8]
	lsr r3, r3, #16
	str r3, [r9, #12]
	ldr r3, [r0, #1544]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #16]
	lsr r3, r3, #16
	str r3, [r9, #20]
	ldr r3, [r0, #1548]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #24]
	lsr r3, r3, #16
	str r3, [r9, #28]
	ldr r3, [r0, #1552]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #32]
	lsr r3, r3, #16
	str r3, [r9, #36]
	ldr r3, [r0, #1556]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #40]
	lsr r3, r3, #16
	str r3, [r9, #44]
	ldr r3, [r0, #1560]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #48]
	lsr r3, r3, #16
	str r3, [r9, #52]
	ldr r3, [r0, #1564]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #56]
	lsr r3, r3, #16
	str r3, [r9, #60]
	mul r4, r4, r8
	ldr r3, [r9, #0]
	add r3, r3, r4
	str r3, [r9, #0]
	movw r1, #256
	movw r2, #832
	movw r3, #896
	add r8, r0, r1
	add r5, r0, r2
	add r9, r0, r3
	ldr r2, [r9, #0]
	ldr r3, [r9, #4]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1472]
	ldr r2, [r9, #8]
	ldr r3, [r9, #12]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1476]
	ldr r2, [r9, #16]
	ldr r3, [r9, #20]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1480]
	ldr r2, [r9, #24]
	ldr r3, [r9, #28]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1484]
	ldr r2, [r9, #32]
	ldr r3, [r9, #36]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1488]
	ldr r2, [r9, #40]
	ldr r3, [r9, #44]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1492]
	ldr r2, [r9, #48]
	ldr r3, [r9, #52]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1496]
	ldr r2, [r9, #56]
	ldr r3, [r9, #60]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1500]
	mov r3, #0
	str r3, [r0, #1536]
	str r3, [r0, #1540]
	str r3, [r0, #1544]
	str r3, [r0, #1548]
	str r3, [r0, #1552]
	str r3, [r0, #1556]
	str r3, [r0, #1560]
	str r3, [r0, #1564]
	mov r7, r0
	mov r9, #8
29:
	ldr r1, [r5, #0]
	ldr r2, [r5, #4]
	add r1, r1, r2, lsl #16
	mov r4, #0
	ldr r2, [r0, #1472]
	ldr r3, [r7, #1536]
	umaal r3, r4, r1, r2
	str r3, [r7, #1536]
	ldr r2, [r0, #1476]
	ldr r3, [r7, #1540]
	umaal r3, r4, r1, r2
	str r3, [r7, #1540]
	ldr r2, [r0, #1480]
	ldr r3, [r7, #1544]
	umaal r3, r4, r1, r2
	str r3, [r7, #1544]
	ldr r2, [r0, #1484]
	ldr r3, [r7, #1548]
	umaal r3, r4, r1, r2
	str r3, [r7, #1548]
	ldr r2, [r0, #1488]
	ldr r3, [r7, #1552]
	umaal r3, r4, r1, r2
	str r3, [r7, #1552]
	ldr r2, [r0, #1492]
	ldr r3, [r7, #1556]
	umaal r3, r4, r1, r2
	str r3, [r7, #1556]
	ldr r2, [r0, #1496]
	ldr r3, [r7, #1560]
	umaal r3, r4, r1, r2
	str r3, [r7, #1560]
	ldr r2, [r0, #1500]
	ldr r3, [r7, #1564]
	umaal r3, r4, r1, r2
	str r3, [r7, #1564]
	str r4, [r7, #1568]
	add r7, r7, #4
	add r5, r5, #8
	subs r9, r9, #1
	bne 29b
	mov r9, r8
	mov r8, #38
	movw r6, #65535
	mov r4, #0
	ldr r3, [r0, #1536]
	ldr r2, [r0, #1568]
	umaal r3, r4, r8, r2
	str r3, [r0, #1536]
	ldr r3, [r0, #1540]
	ldr r2, [r0, #1572]
	umaal r3, r4, r8, r2
	str r3, [r0, #1540]
	ldr r3, [r0, #1544]
	ldr r2, [r0, #1576]
	umaal r3, r4, r8, r2
	str r3, [r0, #1544]
	ldr r3, [r0, #1548]
	ldr r2, [r0, #1580]
	umaal r3, r4, r8, r2
	str r3, [r0, #1548]
	ldr r3, [r0, #1552]
	ldr r2, [r0, #1584]
	umaal r3, r4, r8, r2
	str r3, [r0, #1552]
	ldr r3, [r0, #1556]
	ldr r2, [r0, #1588]
	umaal r3, r4, r8, r2
	str r3, [r0, #1556]
	ldr r3, [r0, #1560]
	ldr r2, [r0, #1592]
	umaal r3, r4, r8, r2
	str r3, [r0, #1560]
	ldr r3, [r0, #1564]
	ldr r2, [r0, #1596]
	umaal r3, r4, r8, r2
	str r3, [r0, #1564]
	mul r4, r4, r8
	mov r2, #0
	ldr r3, [r0, #1536]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #0]
	lsr r3, r3, #16
	str r3, [r9, #4]
	ldr r3, [r0, #1540]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #8]
	lsr r3, r3, #16
	str r3, [r9, #12]
	ldr r3, [r0, #1544]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #16]
	lsr r3, r3, #16
	str r3, [r9, #20]
	ldr r3, [r0, #1548]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #24]
	lsr r3, r3, #16
	str r3, [r9, #28]
	ldr r3, [r0, #1552]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #32]
	lsr r3, r3, #16
	str r3, [r9, #36]
	ldr r3, [r0, #1556]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #40]
	lsr r3, r3, #16
	str r3, [r9, #44]
	ldr r3, [r0, #1560]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #48]
	lsr r3, r3, #16
	str r3, [r9, #52]
	ldr r3, [r0, #1564]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #56]
	lsr r3, r3, #16
	str r3, [r9, #60]
	mul r4, r4, r8
	ldr r3, [r9, #0]
	add r3, r3, r4
	str r3, [r9, #0]
	add r11, r11, #10
	movw r10, #205
	mul r10, r10, r11
	lsr r10, r10, #11
	and r9, r11, #1
	add r10, r10, r9
	cmp r10, #26
	bne 22b
	and r10, r11, #1
	cmp r10, #0
	bne 210f
	cmp r11, #260
	b 211f
210:
	movw r10, #5
212:
	bl {vg_ed25519_r16_point_double_umaal}
	sub r10, r10, #1
	cmp r10, #0
	bne 212b
	movw r1, #256
	movw r2, #768
	movw r3, #960
	add r8, r0, r1
	add r5, r0, r2
	add r9, r0, r3
	ldr r2, [r9, #0]
	ldr r3, [r9, #4]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1472]
	ldr r2, [r9, #8]
	ldr r3, [r9, #12]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1476]
	ldr r2, [r9, #16]
	ldr r3, [r9, #20]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1480]
	ldr r2, [r9, #24]
	ldr r3, [r9, #28]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1484]
	ldr r2, [r9, #32]
	ldr r3, [r9, #36]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1488]
	ldr r2, [r9, #40]
	ldr r3, [r9, #44]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1492]
	ldr r2, [r9, #48]
	ldr r3, [r9, #52]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1496]
	ldr r2, [r9, #56]
	ldr r3, [r9, #60]
	add r2, r2, r3, lsl #16
	str r2, [r0, #1500]
	mov r3, #0
	str r3, [r0, #1536]
	str r3, [r0, #1540]
	str r3, [r0, #1544]
	str r3, [r0, #1548]
	str r3, [r0, #1552]
	str r3, [r0, #1556]
	str r3, [r0, #1560]
	str r3, [r0, #1564]
	mov r7, r0
	mov r9, #8
213:
	ldr r1, [r5, #0]
	ldr r2, [r5, #4]
	add r1, r1, r2, lsl #16
	mov r4, #0
	ldr r2, [r0, #1472]
	ldr r3, [r7, #1536]
	umaal r3, r4, r1, r2
	str r3, [r7, #1536]
	ldr r2, [r0, #1476]
	ldr r3, [r7, #1540]
	umaal r3, r4, r1, r2
	str r3, [r7, #1540]
	ldr r2, [r0, #1480]
	ldr r3, [r7, #1544]
	umaal r3, r4, r1, r2
	str r3, [r7, #1544]
	ldr r2, [r0, #1484]
	ldr r3, [r7, #1548]
	umaal r3, r4, r1, r2
	str r3, [r7, #1548]
	ldr r2, [r0, #1488]
	ldr r3, [r7, #1552]
	umaal r3, r4, r1, r2
	str r3, [r7, #1552]
	ldr r2, [r0, #1492]
	ldr r3, [r7, #1556]
	umaal r3, r4, r1, r2
	str r3, [r7, #1556]
	ldr r2, [r0, #1496]
	ldr r3, [r7, #1560]
	umaal r3, r4, r1, r2
	str r3, [r7, #1560]
	ldr r2, [r0, #1500]
	ldr r3, [r7, #1564]
	umaal r3, r4, r1, r2
	str r3, [r7, #1564]
	str r4, [r7, #1568]
	add r7, r7, #4
	add r5, r5, #8
	subs r9, r9, #1
	bne 213b
	mov r9, r8
	mov r8, #38
	movw r6, #65535
	mov r4, #0
	ldr r3, [r0, #1536]
	ldr r2, [r0, #1568]
	umaal r3, r4, r8, r2
	str r3, [r0, #1536]
	ldr r3, [r0, #1540]
	ldr r2, [r0, #1572]
	umaal r3, r4, r8, r2
	str r3, [r0, #1540]
	ldr r3, [r0, #1544]
	ldr r2, [r0, #1576]
	umaal r3, r4, r8, r2
	str r3, [r0, #1544]
	ldr r3, [r0, #1548]
	ldr r2, [r0, #1580]
	umaal r3, r4, r8, r2
	str r3, [r0, #1548]
	ldr r3, [r0, #1552]
	ldr r2, [r0, #1584]
	umaal r3, r4, r8, r2
	str r3, [r0, #1552]
	ldr r3, [r0, #1556]
	ldr r2, [r0, #1588]
	umaal r3, r4, r8, r2
	str r3, [r0, #1556]
	ldr r3, [r0, #1560]
	ldr r2, [r0, #1592]
	umaal r3, r4, r8, r2
	str r3, [r0, #1560]
	ldr r3, [r0, #1564]
	ldr r2, [r0, #1596]
	umaal r3, r4, r8, r2
	str r3, [r0, #1564]
	mul r4, r4, r8
	mov r2, #0
	ldr r3, [r0, #1536]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #0]
	lsr r3, r3, #16
	str r3, [r9, #4]
	ldr r3, [r0, #1540]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #8]
	lsr r3, r3, #16
	str r3, [r9, #12]
	ldr r3, [r0, #1544]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #16]
	lsr r3, r3, #16
	str r3, [r9, #20]
	ldr r3, [r0, #1548]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #24]
	lsr r3, r3, #16
	str r3, [r9, #28]
	ldr r3, [r0, #1552]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #32]
	lsr r3, r3, #16
	str r3, [r9, #36]
	ldr r3, [r0, #1556]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #40]
	lsr r3, r3, #16
	str r3, [r9, #44]
	ldr r3, [r0, #1560]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #48]
	lsr r3, r3, #16
	str r3, [r9, #52]
	ldr r3, [r0, #1564]
	umaal r3, r4, r2, r2
	and r1, r3, r6
	str r1, [r9, #56]
	lsr r3, r3, #16
	str r3, [r9, #60]
	mul r4, r4, r8
	ldr r3, [r9, #0]
	add r3, r3, r4
	str r3, [r9, #0]
	movw r11, #0
	cmp r11, #1
211:
	bne 21b
	movw r12, #8176
	add r12, r0, r12
	ldr lr, [r12, #0]
	bx lr
