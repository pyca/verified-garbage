// The functions of `src/ec_brainpoolp320r1.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp320r1_public_key:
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
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #1304]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #1308]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #1312]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #1316]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #1320]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #1324]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #1328]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #1332]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #1336]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #1340]
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #1344]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #1348]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #1352]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #1356]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #1360]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #1364]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #1368]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #1372]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #1376]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #1380]
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #1384]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #1388]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #1392]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #1396]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #1400]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #1404]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #1408]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #1412]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #1416]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #1420]
	movw r10, #:lower16:({VG_BRAINPOOLP320R1_FRAME_CONSTS}
	movt r10, #:upper16:({VG_BRAINPOOLP320R1_FRAME_CONSTS}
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
	add r10, r10, #40
	add r9, r9, #40
	cmp r11, #0
	bne 20b
	mov r4, #0
	sub r4, r4, #1
	str r4, [r12, #1824]
	mov r11, #40
21:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #1304]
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
	mov r11, #40
22:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #544]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #320]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #321]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #322]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #323]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #324]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #325]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #326]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #327]
	cmp r11, #0
	bne 22b
	mov r11, #40
23:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #584]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #640]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #641]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #642]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #643]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #644]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #645]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #646]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #647]
	cmp r11, #0
	bne 23b
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp320r1_mul_g}
	mov lr, r10
	ldr r4, [r12, #264]
	str r4, [r12, #1224]
	ldr r4, [r12, #268]
	str r4, [r12, #1228]
	ldr r4, [r12, #272]
	str r4, [r12, #1232]
	ldr r4, [r12, #276]
	str r4, [r12, #1236]
	ldr r4, [r12, #280]
	str r4, [r12, #1240]
	ldr r4, [r12, #284]
	str r4, [r12, #1244]
	ldr r4, [r12, #288]
	str r4, [r12, #1248]
	ldr r4, [r12, #292]
	str r4, [r12, #1252]
	ldr r4, [r12, #296]
	str r4, [r12, #1256]
	ldr r4, [r12, #300]
	str r4, [r12, #1260]
	mov r11, #320
24:
	sub r11, r11, #1
	mov r10, lr
	mov r0, r12
	movw r1, #1224
	movw r2, #1224
	movw r3, #1224
	bl {vg_brainpoolp320r1_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1264
	movw r2, #1224
	movw r3, #704
	bl {vg_brainpoolp320r1_mul_mod_p}
	mov lr, r10
	add r4, r12, r11
	add r4, r4, #4096
	ldrb r4, [r4, #320]
	mov r5, #0
	sub r10, r5, r4
	ldr r4, [r12, #1224]
	ldr r5, [r12, #1264]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1224]
	ldr r4, [r12, #1228]
	ldr r5, [r12, #1268]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1228]
	ldr r4, [r12, #1232]
	ldr r5, [r12, #1272]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1232]
	ldr r4, [r12, #1236]
	ldr r5, [r12, #1276]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1236]
	ldr r4, [r12, #1240]
	ldr r5, [r12, #1280]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1240]
	ldr r4, [r12, #1244]
	ldr r5, [r12, #1284]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1244]
	ldr r4, [r12, #1248]
	ldr r5, [r12, #1288]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1248]
	ldr r4, [r12, #1252]
	ldr r5, [r12, #1292]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1252]
	ldr r4, [r12, #1256]
	ldr r5, [r12, #1296]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1256]
	ldr r4, [r12, #1260]
	ldr r5, [r12, #1300]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1260]
	cmp r11, #0
	bne 24b
	mov r10, lr
	mov r0, r12
	movw r1, #1424
	movw r2, #624
	movw r3, #1224
	bl {vg_brainpoolp320r1_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1464
	movw r2, #1424
	movw r3, #224
	bl {vg_brainpoolp320r1_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1584
	movw r2, #664
	movw r3, #1224
	bl {vg_brainpoolp320r1_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1784
	movw r2, #1584
	movw r3, #224
	bl {vg_brainpoolp320r1_mul_mod_p}
	mov lr, r10
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #1344]
	ldr r8, [r12, #104]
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
	ldr r7, [r12, #1348]
	ldr r8, [r12, #108]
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
	ldr r7, [r12, #1352]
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
	ldr r7, [r12, #1356]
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
	ldr r7, [r12, #1360]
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
	ldr r7, [r12, #1364]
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
	ldr r7, [r12, #1368]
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
	ldr r7, [r12, #1372]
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
	ldr r7, [r12, #1376]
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
	ldr r7, [r12, #1380]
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
	sub r5, r3, #1
	mov r9, r5
	ldr r5, [r12, #1344]
	ldr r4, [r12, #1348]
	orr r5, r5, r4
	ldr r4, [r12, #1352]
	orr r5, r5, r4
	ldr r4, [r12, #1356]
	orr r5, r5, r4
	ldr r4, [r12, #1360]
	orr r5, r5, r4
	ldr r4, [r12, #1364]
	orr r5, r5, r4
	ldr r4, [r12, #1368]
	orr r5, r5, r4
	ldr r4, [r12, #1372]
	orr r5, r5, r4
	ldr r4, [r12, #1376]
	orr r5, r5, r4
	ldr r4, [r12, #1380]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r5, r5, r9
	ldr r4, [r12, #1824]
	and r4, r4, r5
	str r4, [r12, #1824]
	ldr r5, [r12, #704]
	ldr r4, [r12, #708]
	orr r5, r5, r4
	ldr r4, [r12, #712]
	orr r5, r5, r4
	ldr r4, [r12, #716]
	orr r5, r5, r4
	ldr r4, [r12, #720]
	orr r5, r5, r4
	ldr r4, [r12, #724]
	orr r5, r5, r4
	ldr r4, [r12, #728]
	orr r5, r5, r4
	ldr r4, [r12, #732]
	orr r5, r5, r4
	ldr r4, [r12, #736]
	orr r5, r5, r4
	ldr r4, [r12, #740]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #1824]
	and r4, r4, r5
	str r4, [r12, #1824]
	ldr r10, [r12, #1824]
	mov r4, #4
	and r4, r4, r10
	strb r4, [lr, #0]
	ldr r4, [r12, #1464]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #37]
	ldr r4, [r12, #1468]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #33]
	ldr r4, [r12, #1472]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #29]
	ldr r4, [r12, #1476]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #25]
	ldr r4, [r12, #1480]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #21]
	ldr r4, [r12, #1484]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #17]
	ldr r4, [r12, #1488]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #13]
	ldr r4, [r12, #1492]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #9]
	ldr r4, [r12, #1496]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #5]
	ldr r4, [r12, #1500]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #1]
	ldr r4, [r12, #1784]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #77]
	ldr r4, [r12, #1788]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #73]
	ldr r4, [r12, #1792]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #69]
	ldr r4, [r12, #1796]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #65]
	ldr r4, [r12, #1800]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #61]
	ldr r4, [r12, #1804]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #57]
	ldr r4, [r12, #1808]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #53]
	ldr r4, [r12, #1812]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #49]
	ldr r4, [r12, #1816]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #45]
	ldr r4, [r12, #1820]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #41]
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

vg_ec_brainpoolp320r1_public_key_umaal:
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
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #1304]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #1308]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #1312]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #1316]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #1320]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #1324]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #1328]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #1332]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #1336]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #1340]
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #1344]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #1348]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #1352]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #1356]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #1360]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #1364]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #1368]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #1372]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #1376]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #1380]
	ldr r4, [r1, #36]
	rev r4, r4
	str r4, [r12, #1384]
	ldr r4, [r1, #32]
	rev r4, r4
	str r4, [r12, #1388]
	ldr r4, [r1, #28]
	rev r4, r4
	str r4, [r12, #1392]
	ldr r4, [r1, #24]
	rev r4, r4
	str r4, [r12, #1396]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #1400]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #1404]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #1408]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #1412]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #1416]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #1420]
	movw r10, #:lower16:({VG_BRAINPOOLP320R1_FRAME_CONSTS}
	movt r10, #:upper16:({VG_BRAINPOOLP320R1_FRAME_CONSTS}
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
	add r10, r10, #40
	add r9, r9, #40
	cmp r11, #0
	bne 20b
	mov r4, #0
	sub r4, r4, #1
	str r4, [r12, #1824]
	mov r11, #40
21:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #1304]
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
	mov r11, #40
22:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #544]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #320]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #321]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #322]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #323]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #324]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #325]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #326]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #327]
	cmp r11, #0
	bne 22b
	mov r11, #40
23:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #584]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #640]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #641]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #642]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #643]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #644]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #645]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #646]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #647]
	cmp r11, #0
	bne 23b
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp320r1_mul_g_umaal}
	mov lr, r10
	ldr r4, [r12, #264]
	str r4, [r12, #1224]
	ldr r4, [r12, #268]
	str r4, [r12, #1228]
	ldr r4, [r12, #272]
	str r4, [r12, #1232]
	ldr r4, [r12, #276]
	str r4, [r12, #1236]
	ldr r4, [r12, #280]
	str r4, [r12, #1240]
	ldr r4, [r12, #284]
	str r4, [r12, #1244]
	ldr r4, [r12, #288]
	str r4, [r12, #1248]
	ldr r4, [r12, #292]
	str r4, [r12, #1252]
	ldr r4, [r12, #296]
	str r4, [r12, #1256]
	ldr r4, [r12, #300]
	str r4, [r12, #1260]
	mov r11, #320
24:
	sub r11, r11, #1
	mov r10, lr
	mov r0, r12
	movw r1, #1224
	movw r2, #1224
	movw r3, #1224
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1264
	movw r2, #1224
	movw r3, #704
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	add r4, r12, r11
	add r4, r4, #4096
	ldrb r4, [r4, #320]
	mov r5, #0
	sub r10, r5, r4
	ldr r4, [r12, #1224]
	ldr r5, [r12, #1264]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1224]
	ldr r4, [r12, #1228]
	ldr r5, [r12, #1268]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1228]
	ldr r4, [r12, #1232]
	ldr r5, [r12, #1272]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1232]
	ldr r4, [r12, #1236]
	ldr r5, [r12, #1276]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1236]
	ldr r4, [r12, #1240]
	ldr r5, [r12, #1280]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1240]
	ldr r4, [r12, #1244]
	ldr r5, [r12, #1284]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1244]
	ldr r4, [r12, #1248]
	ldr r5, [r12, #1288]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1248]
	ldr r4, [r12, #1252]
	ldr r5, [r12, #1292]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1252]
	ldr r4, [r12, #1256]
	ldr r5, [r12, #1296]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1256]
	ldr r4, [r12, #1260]
	ldr r5, [r12, #1300]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1260]
	cmp r11, #0
	bne 24b
	mov r10, lr
	mov r0, r12
	movw r1, #1424
	movw r2, #624
	movw r3, #1224
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1464
	movw r2, #1424
	movw r3, #224
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1584
	movw r2, #664
	movw r3, #1224
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1784
	movw r2, #1584
	movw r3, #224
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #1344]
	ldr r8, [r12, #104]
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
	ldr r7, [r12, #1348]
	ldr r8, [r12, #108]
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
	ldr r7, [r12, #1352]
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
	ldr r7, [r12, #1356]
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
	ldr r7, [r12, #1360]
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
	ldr r7, [r12, #1364]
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
	ldr r7, [r12, #1368]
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
	ldr r7, [r12, #1372]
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
	ldr r7, [r12, #1376]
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
	ldr r7, [r12, #1380]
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
	sub r5, r3, #1
	mov r9, r5
	ldr r5, [r12, #1344]
	ldr r4, [r12, #1348]
	orr r5, r5, r4
	ldr r4, [r12, #1352]
	orr r5, r5, r4
	ldr r4, [r12, #1356]
	orr r5, r5, r4
	ldr r4, [r12, #1360]
	orr r5, r5, r4
	ldr r4, [r12, #1364]
	orr r5, r5, r4
	ldr r4, [r12, #1368]
	orr r5, r5, r4
	ldr r4, [r12, #1372]
	orr r5, r5, r4
	ldr r4, [r12, #1376]
	orr r5, r5, r4
	ldr r4, [r12, #1380]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r5, r5, r9
	ldr r4, [r12, #1824]
	and r4, r4, r5
	str r4, [r12, #1824]
	ldr r5, [r12, #704]
	ldr r4, [r12, #708]
	orr r5, r5, r4
	ldr r4, [r12, #712]
	orr r5, r5, r4
	ldr r4, [r12, #716]
	orr r5, r5, r4
	ldr r4, [r12, #720]
	orr r5, r5, r4
	ldr r4, [r12, #724]
	orr r5, r5, r4
	ldr r4, [r12, #728]
	orr r5, r5, r4
	ldr r4, [r12, #732]
	orr r5, r5, r4
	ldr r4, [r12, #736]
	orr r5, r5, r4
	ldr r4, [r12, #740]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #1824]
	and r4, r4, r5
	str r4, [r12, #1824]
	ldr r10, [r12, #1824]
	mov r4, #4
	and r4, r4, r10
	strb r4, [lr, #0]
	ldr r4, [r12, #1464]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #37]
	ldr r4, [r12, #1468]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #33]
	ldr r4, [r12, #1472]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #29]
	ldr r4, [r12, #1476]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #25]
	ldr r4, [r12, #1480]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #21]
	ldr r4, [r12, #1484]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #17]
	ldr r4, [r12, #1488]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #13]
	ldr r4, [r12, #1492]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #9]
	ldr r4, [r12, #1496]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #5]
	ldr r4, [r12, #1500]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #1]
	ldr r4, [r12, #1784]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #77]
	ldr r4, [r12, #1788]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #73]
	ldr r4, [r12, #1792]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #69]
	ldr r4, [r12, #1796]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #65]
	ldr r4, [r12, #1800]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #61]
	ldr r4, [r12, #1804]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #57]
	ldr r4, [r12, #1808]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #53]
	ldr r4, [r12, #1812]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #49]
	ldr r4, [r12, #1816]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #45]
	ldr r4, [r12, #1820]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #41]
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
