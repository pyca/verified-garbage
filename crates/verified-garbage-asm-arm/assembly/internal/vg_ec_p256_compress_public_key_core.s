// The functions of `src/internal/vg_ec_p256_compress_public_key_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_p256_compress_public_key_core:
	mov r12, r2
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str lr, [r12, #32]
	str r0, [r12, #36]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #1056]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #1060]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #1064]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #1068]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #1072]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #1076]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #1080]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #1084]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #1088]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #1092]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #1096]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #1100]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #1104]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #1108]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #1112]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #1116]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #1120]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #1124]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #1128]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #1132]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #1136]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #1140]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #1144]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #1148]
	movw lr, #:lower16:({VG_P256_FRAME_CONSTS}
	movt lr, #:upper16:({VG_P256_FRAME_CONSTS}
2:
	add lr, pc
3:
	mov r9, r12
	mov r10, #17
20:
	sub r10, r10, #1
	ldr r4, [lr, #0]
	ldr r5, [lr, #4]
	str r4, [r9, #64]
	str r5, [r9, #68]
	ldr r4, [lr, #8]
	ldr r5, [lr, #12]
	str r4, [r9, #72]
	str r5, [r9, #76]
	ldr r4, [lr, #16]
	ldr r5, [lr, #20]
	str r4, [r9, #80]
	str r5, [r9, #84]
	ldr r4, [lr, #24]
	ldr r5, [lr, #28]
	str r4, [r9, #88]
	str r5, [r9, #92]
	add lr, lr, #32
	add r9, r9, #32
	cmp r10, #0
	bne 20b
	mov r4, #0
	sub r4, r4, #1
	str r4, [r12, #1472]
	movw r4, #3
	movt r4, #0
	str r4, [r12, #1312]
	movw r4, #0
	movt r4, #0
	str r4, [r12, #1316]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #1320]
	movw r4, #65531
	movt r4, #65535
	str r4, [r12, #1324]
	movw r4, #65534
	movt r4, #65535
	str r4, [r12, #1328]
	movw r4, #65535
	movt r4, #65535
	str r4, [r12, #1332]
	movw r4, #65533
	movt r4, #65535
	str r4, [r12, #1336]
	movw r4, #4
	movt r4, #0
	str r4, [r12, #1340]
	movw r4, #48607
	movt r4, #10692
	str r4, [r12, #1344]
	movw r4, #57186
	movt r4, #55452
	str r4, [r12, #1348]
	movw r4, #12432
	movt r4, #30852
	str r4, [r12, #1352]
	movw r4, #1485
	movt r4, #44272
	str r4, [r12, #1356]
	movw r4, #11990
	movt r4, #63265
	str r4, [r12, #1360]
	movw r4, #8363
	movt r4, #58786
	str r4, [r12, #1364]
	movw r4, #18484
	movt r4, #1159
	str r4, [r12, #1368]
	movw r4, #1565
	movt r4, #56368
	str r4, [r12, #1372]
	add r6, r1, #1
	ldr r4, [r6, #28]
	rev r4, r4
	str r4, [r12, #1120]
	ldr r4, [r6, #24]
	rev r4, r4
	str r4, [r12, #1124]
	ldr r4, [r6, #20]
	rev r4, r4
	str r4, [r12, #1128]
	ldr r4, [r6, #16]
	rev r4, r4
	str r4, [r12, #1132]
	ldr r4, [r6, #12]
	rev r4, r4
	str r4, [r12, #1136]
	ldr r4, [r6, #8]
	rev r4, r4
	str r4, [r12, #1140]
	ldr r4, [r6, #4]
	rev r4, r4
	str r4, [r12, #1144]
	ldr r4, [r6, #0]
	rev r4, r4
	str r4, [r12, #1148]
	add r6, r6, #32
	ldr r4, [r6, #28]
	rev r4, r4
	str r4, [r12, #1216]
	ldr r4, [r6, #24]
	rev r4, r4
	str r4, [r12, #1220]
	ldr r4, [r6, #20]
	rev r4, r4
	str r4, [r12, #1224]
	ldr r4, [r6, #16]
	rev r4, r4
	str r4, [r12, #1228]
	ldr r4, [r6, #12]
	rev r4, r4
	str r4, [r12, #1232]
	ldr r4, [r6, #8]
	rev r4, r4
	str r4, [r12, #1236]
	ldr r4, [r6, #4]
	rev r4, r4
	str r4, [r12, #1240]
	ldr r4, [r6, #0]
	rev r4, r4
	str r4, [r12, #1244]
	ldrb r4, [r1, #0]
	eor r4, r4, #4
	sub r4, r4, #1
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #1472]
	and r4, r4, r5
	str r4, [r12, #1472]
	add r9, r12, #0
	mov r0, r12
	bl {vg_ec256_check_lt_p}
	add r9, r12, #96
	mov r0, r12
	bl {vg_ec256_check_lt_p}
	mov r0, r12
	movw r1, #1152
	movw r2, #1120
	movw r3, #1312
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #1184
	movw r2, #1216
	movw r3, #1312
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #1248
	movw r2, #1184
	movw r3, #1184
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #1376
	movw r2, #1152
	movw r3, #1152
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #1408
	movw r2, #1376
	movw r3, #1152
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #1376
	movw r2, #256
	movw r3, #1152
	ldr r12, [sp, #8]
	blx r12
	mov r0, r12
	movw r1, #1280
	movw r2, #1408
	movw r3, #1376
	ldr r12, [sp, #12]
	blx r12
	mov r0, r12
	movw r1, #1408
	movw r2, #1280
	movw r3, #1344
	ldr r12, [sp, #12]
	blx r12
	mov r0, r12
	movw r1, #1376
	movw r2, #1248
	movw r3, #1408
	ldr r12, [sp, #16]
	blx r12
	ldr r5, [r12, #1376]
	ldr r4, [r12, #1380]
	orr r5, r5, r4
	ldr r4, [r12, #1384]
	orr r5, r5, r4
	ldr r4, [r12, #1388]
	orr r5, r5, r4
	ldr r4, [r12, #1392]
	orr r5, r5, r4
	ldr r4, [r12, #1396]
	orr r5, r5, r4
	ldr r4, [r12, #1400]
	orr r5, r5, r4
	ldr r4, [r12, #1404]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r4, #0
	sub r5, r4, r5
	sub r5, r5, #1
	ldr r4, [r12, #1472]
	and r4, r4, r5
	str r4, [r12, #1472]
	ldr r10, [r12, #1472]
	ldr r4, [r12, #320]
	ldr r5, [r12, #1152]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1280]
	ldr r4, [r12, #324]
	ldr r5, [r12, #1156]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1284]
	ldr r4, [r12, #328]
	ldr r5, [r12, #1160]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1288]
	ldr r4, [r12, #332]
	ldr r5, [r12, #1164]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1292]
	ldr r4, [r12, #336]
	ldr r5, [r12, #1168]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1296]
	ldr r4, [r12, #340]
	ldr r5, [r12, #1172]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1300]
	ldr r4, [r12, #344]
	ldr r5, [r12, #1176]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1304]
	ldr r4, [r12, #348]
	ldr r5, [r12, #1180]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1308]
	ldr r4, [r12, #352]
	ldr r5, [r12, #1184]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1440]
	ldr r4, [r12, #356]
	ldr r5, [r12, #1188]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1444]
	ldr r4, [r12, #360]
	ldr r5, [r12, #1192]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1448]
	ldr r4, [r12, #364]
	ldr r5, [r12, #1196]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1452]
	ldr r4, [r12, #368]
	ldr r5, [r12, #1200]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1456]
	ldr r4, [r12, #372]
	ldr r5, [r12, #1204]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1460]
	ldr r4, [r12, #376]
	ldr r5, [r12, #1208]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1464]
	ldr r4, [r12, #380]
	ldr r5, [r12, #1212]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1468]
	ldr lr, [r12, #36]
	ldr r10, [r12, #1472]
	ldr r4, [r12, #1216]
	and r4, r4, #1
	orr r4, r4, #2
	and r4, r4, r10
	strb r4, [lr, #0]
	ldr r4, [r12, #1120]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #29]
	ldr r4, [r12, #1124]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #25]
	ldr r4, [r12, #1128]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #21]
	ldr r4, [r12, #1132]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #17]
	ldr r4, [r12, #1136]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #13]
	ldr r4, [r12, #1140]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #9]
	ldr r4, [r12, #1144]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #5]
	ldr r4, [r12, #1148]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #1]
	and r0, r10, #1
	ldr r4, [r12, #0]
	ldr r5, [r12, #4]
	ldr r6, [r12, #8]
	ldr r7, [r12, #12]
	ldr r8, [r12, #16]
	ldr r9, [r12, #20]
	ldr r10, [r12, #24]
	ldr lr, [r12, #32]
	bx lr
	.p2align 6
