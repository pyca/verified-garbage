// The functions of `src/ec_brainpoolp256r1.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp256r1_public_key:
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
	movw r10, #:lower16:({VG_BRAINPOOLP256R1_FRAME_CONSTS}
	movt r10, #:upper16:({VG_BRAINPOOLP256R1_FRAME_CONSTS}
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
	add r10, r10, #32
	add r9, r9, #32
	cmp r11, #0
	bne 20b
	mov r4, #0
	sub r4, r4, #1
	str r4, [r12, #1472]
	mov r11, #32
21:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #1056]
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
	mov r11, #32
22:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #448]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #256]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #257]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #258]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #259]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #260]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #261]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #262]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #263]
	cmp r11, #0
	bne 22b
	mov r11, #32
23:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #480]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #512]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #513]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #514]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #515]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #516]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #517]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #518]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #519]
	cmp r11, #0
	bne 23b
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp256r1_mul_g}
	mov lr, r10
	ldr r4, [r12, #224]
	str r4, [r12, #992]
	ldr r4, [r12, #228]
	str r4, [r12, #996]
	ldr r4, [r12, #232]
	str r4, [r12, #1000]
	ldr r4, [r12, #236]
	str r4, [r12, #1004]
	ldr r4, [r12, #240]
	str r4, [r12, #1008]
	ldr r4, [r12, #244]
	str r4, [r12, #1012]
	ldr r4, [r12, #248]
	str r4, [r12, #1016]
	ldr r4, [r12, #252]
	str r4, [r12, #1020]
	mov r11, #256
24:
	sub r11, r11, #1
	mov r10, lr
	mov r0, r12
	movw r1, #992
	movw r2, #992
	movw r3, #992
	bl {vg_brainpoolp256r1_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #992
	movw r3, #576
	bl {vg_brainpoolp256r1_mul_mod_p}
	mov lr, r10
	add r4, r12, r11
	add r4, r4, #4096
	ldrb r4, [r4, #256]
	mov r5, #0
	sub r10, r5, r4
	ldr r4, [r12, #992]
	ldr r5, [r12, #1024]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #992]
	ldr r4, [r12, #996]
	ldr r5, [r12, #1028]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #996]
	ldr r4, [r12, #1000]
	ldr r5, [r12, #1032]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1000]
	ldr r4, [r12, #1004]
	ldr r5, [r12, #1036]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1004]
	ldr r4, [r12, #1008]
	ldr r5, [r12, #1040]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1008]
	ldr r4, [r12, #1012]
	ldr r5, [r12, #1044]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1012]
	ldr r4, [r12, #1016]
	ldr r5, [r12, #1048]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1016]
	ldr r4, [r12, #1020]
	ldr r5, [r12, #1052]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1020]
	cmp r11, #0
	bne 24b
	mov r10, lr
	mov r0, r12
	movw r1, #1152
	movw r2, #512
	movw r3, #992
	bl {vg_brainpoolp256r1_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1184
	movw r2, #1152
	movw r3, #192
	bl {vg_brainpoolp256r1_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1280
	movw r2, #544
	movw r3, #992
	bl {vg_brainpoolp256r1_mul_mod_p}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1440
	movw r2, #1280
	movw r3, #192
	bl {vg_brainpoolp256r1_mul_mod_p}
	mov lr, r10
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #1088]
	ldr r8, [r12, #96]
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
	ldr r7, [r12, #1092]
	ldr r8, [r12, #100]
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
	ldr r7, [r12, #1096]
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
	ldr r7, [r12, #1100]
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
	ldr r7, [r12, #1104]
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
	ldr r7, [r12, #1108]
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
	ldr r7, [r12, #1112]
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
	ldr r7, [r12, #1116]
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
	sub r5, r3, #1
	mov r9, r5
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
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r5, r5, r9
	ldr r4, [r12, #1472]
	and r4, r4, r5
	str r4, [r12, #1472]
	ldr r5, [r12, #576]
	ldr r4, [r12, #580]
	orr r5, r5, r4
	ldr r4, [r12, #584]
	orr r5, r5, r4
	ldr r4, [r12, #588]
	orr r5, r5, r4
	ldr r4, [r12, #592]
	orr r5, r5, r4
	ldr r4, [r12, #596]
	orr r5, r5, r4
	ldr r4, [r12, #600]
	orr r5, r5, r4
	ldr r4, [r12, #604]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #1472]
	and r4, r4, r5
	str r4, [r12, #1472]
	ldr r10, [r12, #1472]
	mov r4, #4
	and r4, r4, r10
	strb r4, [lr, #0]
	ldr r4, [r12, #1184]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #29]
	ldr r4, [r12, #1188]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #25]
	ldr r4, [r12, #1192]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #21]
	ldr r4, [r12, #1196]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #17]
	ldr r4, [r12, #1200]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #13]
	ldr r4, [r12, #1204]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #9]
	ldr r4, [r12, #1208]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #5]
	ldr r4, [r12, #1212]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #1]
	ldr r4, [r12, #1440]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #61]
	ldr r4, [r12, #1444]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #57]
	ldr r4, [r12, #1448]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #53]
	ldr r4, [r12, #1452]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #49]
	ldr r4, [r12, #1456]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #45]
	ldr r4, [r12, #1460]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #41]
	ldr r4, [r12, #1464]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #37]
	ldr r4, [r12, #1468]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #33]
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

vg_ec_brainpoolp256r1_public_key_umaal:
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
	movw r10, #:lower16:({VG_BRAINPOOLP256R1_FRAME_CONSTS}
	movt r10, #:upper16:({VG_BRAINPOOLP256R1_FRAME_CONSTS}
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
	add r10, r10, #32
	add r9, r9, #32
	cmp r11, #0
	bne 20b
	mov r4, #0
	sub r4, r4, #1
	str r4, [r12, #1472]
	mov r11, #32
21:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #1056]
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
	mov r11, #32
22:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #448]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #256]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #257]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #258]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #259]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #260]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #261]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #262]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #263]
	cmp r11, #0
	bne 22b
	mov r11, #32
23:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #480]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #512]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #513]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #514]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #515]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #516]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #517]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #518]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #519]
	cmp r11, #0
	bne 23b
	mov r10, lr
	mov r0, r12
	bl {vg_brainpoolp256r1_mul_g_umaal}
	mov lr, r10
	ldr r4, [r12, #224]
	str r4, [r12, #992]
	ldr r4, [r12, #228]
	str r4, [r12, #996]
	ldr r4, [r12, #232]
	str r4, [r12, #1000]
	ldr r4, [r12, #236]
	str r4, [r12, #1004]
	ldr r4, [r12, #240]
	str r4, [r12, #1008]
	ldr r4, [r12, #244]
	str r4, [r12, #1012]
	ldr r4, [r12, #248]
	str r4, [r12, #1016]
	ldr r4, [r12, #252]
	str r4, [r12, #1020]
	mov r11, #256
24:
	sub r11, r11, #1
	mov r10, lr
	mov r0, r12
	movw r1, #992
	movw r2, #992
	movw r3, #992
	bl {vg_brainpoolp256r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #992
	movw r3, #576
	bl {vg_brainpoolp256r1_mul_mod_p_umaal}
	mov lr, r10
	add r4, r12, r11
	add r4, r4, #4096
	ldrb r4, [r4, #256]
	mov r5, #0
	sub r10, r5, r4
	ldr r4, [r12, #992]
	ldr r5, [r12, #1024]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #992]
	ldr r4, [r12, #996]
	ldr r5, [r12, #1028]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #996]
	ldr r4, [r12, #1000]
	ldr r5, [r12, #1032]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1000]
	ldr r4, [r12, #1004]
	ldr r5, [r12, #1036]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1004]
	ldr r4, [r12, #1008]
	ldr r5, [r12, #1040]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1008]
	ldr r4, [r12, #1012]
	ldr r5, [r12, #1044]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1012]
	ldr r4, [r12, #1016]
	ldr r5, [r12, #1048]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1016]
	ldr r4, [r12, #1020]
	ldr r5, [r12, #1052]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1020]
	cmp r11, #0
	bne 24b
	mov r10, lr
	mov r0, r12
	movw r1, #1152
	movw r2, #512
	movw r3, #992
	bl {vg_brainpoolp256r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1184
	movw r2, #1152
	movw r3, #192
	bl {vg_brainpoolp256r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1280
	movw r2, #544
	movw r3, #992
	bl {vg_brainpoolp256r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1440
	movw r2, #1280
	movw r3, #192
	bl {vg_brainpoolp256r1_mul_mod_p_umaal}
	mov lr, r10
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #1088]
	ldr r8, [r12, #96]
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
	ldr r7, [r12, #1092]
	ldr r8, [r12, #100]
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
	ldr r7, [r12, #1096]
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
	ldr r7, [r12, #1100]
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
	ldr r7, [r12, #1104]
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
	ldr r7, [r12, #1108]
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
	ldr r7, [r12, #1112]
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
	ldr r7, [r12, #1116]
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
	sub r5, r3, #1
	mov r9, r5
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
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r5, r5, r9
	ldr r4, [r12, #1472]
	and r4, r4, r5
	str r4, [r12, #1472]
	ldr r5, [r12, #576]
	ldr r4, [r12, #580]
	orr r5, r5, r4
	ldr r4, [r12, #584]
	orr r5, r5, r4
	ldr r4, [r12, #588]
	orr r5, r5, r4
	ldr r4, [r12, #592]
	orr r5, r5, r4
	ldr r4, [r12, #596]
	orr r5, r5, r4
	ldr r4, [r12, #600]
	orr r5, r5, r4
	ldr r4, [r12, #604]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #1472]
	and r4, r4, r5
	str r4, [r12, #1472]
	ldr r10, [r12, #1472]
	mov r4, #4
	and r4, r4, r10
	strb r4, [lr, #0]
	ldr r4, [r12, #1184]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #29]
	ldr r4, [r12, #1188]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #25]
	ldr r4, [r12, #1192]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #21]
	ldr r4, [r12, #1196]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #17]
	ldr r4, [r12, #1200]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #13]
	ldr r4, [r12, #1204]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #9]
	ldr r4, [r12, #1208]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #5]
	ldr r4, [r12, #1212]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #1]
	ldr r4, [r12, #1440]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #61]
	ldr r4, [r12, #1444]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #57]
	ldr r4, [r12, #1448]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #53]
	ldr r4, [r12, #1452]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #49]
	ldr r4, [r12, #1456]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #45]
	ldr r4, [r12, #1460]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #41]
	ldr r4, [r12, #1464]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #37]
	ldr r4, [r12, #1468]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #33]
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
