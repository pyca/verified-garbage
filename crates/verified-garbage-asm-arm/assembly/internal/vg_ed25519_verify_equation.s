// The functions of `src/internal/vg_ed25519_verify_equation.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_verify_equation:
	.p2align 5
	str r4, [r3, #0]
	str r5, [r3, #4]
	str r6, [r3, #8]
	str r7, [r3, #12]
	str r8, [r3, #16]
	str r9, [r3, #20]
	str r10, [r3, #24]
	str lr, [r3, #28]
	movw r12, #8160
	add r12, r3, r12
	str r0, [r12, #0]
	str r1, [r12, #4]
	str r2, [r12, #8]
	mov r0, r3
	movw r12, #8164
	add r12, r0, r12
	ldr r12, [r12, #0]
	add r12, r12, #32
	ldrb r3, [r12, #0]
	ldrb r2, [r12, #1]
	add r3, r3, r2, lsl #8
	str r3, [r0, #256]
	ldrb r3, [r12, #2]
	ldrb r2, [r12, #3]
	add r3, r3, r2, lsl #8
	str r3, [r0, #260]
	ldrb r3, [r12, #4]
	ldrb r2, [r12, #5]
	add r3, r3, r2, lsl #8
	str r3, [r0, #264]
	ldrb r3, [r12, #6]
	ldrb r2, [r12, #7]
	add r3, r3, r2, lsl #8
	str r3, [r0, #268]
	ldrb r3, [r12, #8]
	ldrb r2, [r12, #9]
	add r3, r3, r2, lsl #8
	str r3, [r0, #272]
	ldrb r3, [r12, #10]
	ldrb r2, [r12, #11]
	add r3, r3, r2, lsl #8
	str r3, [r0, #276]
	ldrb r3, [r12, #12]
	ldrb r2, [r12, #13]
	add r3, r3, r2, lsl #8
	str r3, [r0, #280]
	ldrb r3, [r12, #14]
	ldrb r2, [r12, #15]
	add r3, r3, r2, lsl #8
	str r3, [r0, #284]
	ldrb r3, [r12, #16]
	ldrb r2, [r12, #17]
	add r3, r3, r2, lsl #8
	str r3, [r0, #288]
	ldrb r3, [r12, #18]
	ldrb r2, [r12, #19]
	add r3, r3, r2, lsl #8
	str r3, [r0, #292]
	ldrb r3, [r12, #20]
	ldrb r2, [r12, #21]
	add r3, r3, r2, lsl #8
	str r3, [r0, #296]
	ldrb r3, [r12, #22]
	ldrb r2, [r12, #23]
	add r3, r3, r2, lsl #8
	str r3, [r0, #300]
	ldrb r3, [r12, #24]
	ldrb r2, [r12, #25]
	add r3, r3, r2, lsl #8
	str r3, [r0, #304]
	ldrb r3, [r12, #26]
	ldrb r2, [r12, #27]
	add r3, r3, r2, lsl #8
	str r3, [r0, #308]
	ldrb r3, [r12, #28]
	ldrb r2, [r12, #29]
	add r3, r3, r2, lsl #8
	str r3, [r0, #312]
	ldrb r3, [r12, #30]
	ldrb r2, [r12, #31]
	add r3, r3, r2, lsl #8
	str r3, [r0, #316]
	movw r6, #65535
	mov r5, #1
	ldr r3, [r0, #256]
	movw r2, #11282
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #320]
	lsr r5, r3, #16
	ldr r3, [r0, #260]
	movw r2, #41738
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #324]
	lsr r5, r3, #16
	ldr r3, [r0, #264]
	movw r2, #40165
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #328]
	lsr r5, r3, #16
	ldr r3, [r0, #268]
	movw r2, #42989
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #332]
	lsr r5, r3, #16
	ldr r3, [r0, #272]
	movw r2, #25385
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #336]
	lsr r5, r3, #16
	ldr r3, [r0, #276]
	movw r2, #23816
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #340]
	lsr r5, r3, #16
	ldr r3, [r0, #280]
	movw r2, #1569
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #344]
	lsr r5, r3, #16
	ldr r3, [r0, #284]
	movw r2, #60193
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #348]
	lsr r5, r3, #16
	ldr r3, [r0, #288]
	movw r2, #65535
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #352]
	lsr r5, r3, #16
	ldr r3, [r0, #292]
	movw r2, #65535
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #356]
	lsr r5, r3, #16
	ldr r3, [r0, #296]
	movw r2, #65535
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #360]
	lsr r5, r3, #16
	ldr r3, [r0, #300]
	movw r2, #65535
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #364]
	lsr r5, r3, #16
	ldr r3, [r0, #304]
	movw r2, #65535
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #368]
	lsr r5, r3, #16
	ldr r3, [r0, #308]
	movw r2, #65535
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #372]
	lsr r5, r3, #16
	ldr r3, [r0, #312]
	movw r2, #65535
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #376]
	lsr r5, r3, #16
	ldr r3, [r0, #316]
	movw r2, #61439
	add r3, r3, r2
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #380]
	lsr r5, r3, #16
	cmp r5, #0
	beq 20f
	mov r9, #0
	b 21f
20:
	mov r3, #0
	add r2, r0, #64
	mov r1, #88
22:
	str r3, [r2, #0]
	str r3, [r2, #4]
	str r3, [r2, #8]
	str r3, [r2, #12]
	add r2, r2, #16
	subs r1, r1, #1
	bne 22b
	movw r12, #8160
	add r12, r0, r12
	ldr r12, [r12, #0]
	str r12, [r0, #32]
	movw r3, #7776
	str r3, [r0, #36]
	mov r3, #1
	str r3, [r0, #40]
23:
	ldr r12, [r0, #32]
	ldrb r3, [r12, #0]
	ldrb r2, [r12, #1]
	add r3, r3, r2, lsl #8
	str r3, [r0, #128]
	ldrb r3, [r12, #2]
	ldrb r2, [r12, #3]
	add r3, r3, r2, lsl #8
	str r3, [r0, #132]
	ldrb r3, [r12, #4]
	ldrb r2, [r12, #5]
	add r3, r3, r2, lsl #8
	str r3, [r0, #136]
	ldrb r3, [r12, #6]
	ldrb r2, [r12, #7]
	add r3, r3, r2, lsl #8
	str r3, [r0, #140]
	ldrb r3, [r12, #8]
	ldrb r2, [r12, #9]
	add r3, r3, r2, lsl #8
	str r3, [r0, #144]
	ldrb r3, [r12, #10]
	ldrb r2, [r12, #11]
	add r3, r3, r2, lsl #8
	str r3, [r0, #148]
	ldrb r3, [r12, #12]
	ldrb r2, [r12, #13]
	add r3, r3, r2, lsl #8
	str r3, [r0, #152]
	ldrb r3, [r12, #14]
	ldrb r2, [r12, #15]
	add r3, r3, r2, lsl #8
	str r3, [r0, #156]
	ldrb r3, [r12, #16]
	ldrb r2, [r12, #17]
	add r3, r3, r2, lsl #8
	str r3, [r0, #160]
	ldrb r3, [r12, #18]
	ldrb r2, [r12, #19]
	add r3, r3, r2, lsl #8
	str r3, [r0, #164]
	ldrb r3, [r12, #20]
	ldrb r2, [r12, #21]
	add r3, r3, r2, lsl #8
	str r3, [r0, #168]
	ldrb r3, [r12, #22]
	ldrb r2, [r12, #23]
	add r3, r3, r2, lsl #8
	str r3, [r0, #172]
	ldrb r3, [r12, #24]
	ldrb r2, [r12, #25]
	add r3, r3, r2, lsl #8
	str r3, [r0, #176]
	ldrb r3, [r12, #26]
	ldrb r2, [r12, #27]
	add r3, r3, r2, lsl #8
	str r3, [r0, #180]
	ldrb r3, [r12, #28]
	ldrb r2, [r12, #29]
	add r3, r3, r2, lsl #8
	str r3, [r0, #184]
	ldrb r3, [r12, #30]
	ldrb r2, [r12, #31]
	add r3, r3, r2, lsl #8
	str r3, [r0, #188]
	ldr r3, [r0, #188]
	lsr r2, r3, #15
	str r2, [r0, #60]
	movw r4, #32767
	and r3, r3, r4
	str r3, [r0, #188]
	ldr r3, [r0, #128]
	str r3, [r0, #1472]
	ldr r3, [r0, #132]
	str r3, [r0, #1476]
	ldr r3, [r0, #136]
	str r3, [r0, #1480]
	ldr r3, [r0, #140]
	str r3, [r0, #1484]
	ldr r3, [r0, #144]
	str r3, [r0, #1488]
	ldr r3, [r0, #148]
	str r3, [r0, #1492]
	ldr r3, [r0, #152]
	str r3, [r0, #1496]
	ldr r3, [r0, #156]
	str r3, [r0, #1500]
	ldr r3, [r0, #160]
	str r3, [r0, #1504]
	ldr r3, [r0, #164]
	str r3, [r0, #1508]
	ldr r3, [r0, #168]
	str r3, [r0, #1512]
	ldr r3, [r0, #172]
	str r3, [r0, #1516]
	ldr r3, [r0, #176]
	str r3, [r0, #1520]
	ldr r3, [r0, #180]
	str r3, [r0, #1524]
	ldr r3, [r0, #184]
	str r3, [r0, #1528]
	ldr r3, [r0, #188]
	str r3, [r0, #1532]
	bl {vg_gf25519_r16_freeze}
	mov r9, #0
	ldr r3, [r0, #128]
	ldr r2, [r0, #1472]
	eor r3, r3, r2
	orr r9, r9, r3
	ldr r3, [r0, #132]
	ldr r2, [r0, #1476]
	eor r3, r3, r2
	orr r9, r9, r3
	ldr r3, [r0, #136]
	ldr r2, [r0, #1480]
	eor r3, r3, r2
	orr r9, r9, r3
	ldr r3, [r0, #140]
	ldr r2, [r0, #1484]
	eor r3, r3, r2
	orr r9, r9, r3
	ldr r3, [r0, #144]
	ldr r2, [r0, #1488]
	eor r3, r3, r2
	orr r9, r9, r3
	ldr r3, [r0, #148]
	ldr r2, [r0, #1492]
	eor r3, r3, r2
	orr r9, r9, r3
	ldr r3, [r0, #152]
	ldr r2, [r0, #1496]
	eor r3, r3, r2
	orr r9, r9, r3
	ldr r3, [r0, #156]
	ldr r2, [r0, #1500]
	eor r3, r3, r2
	orr r9, r9, r3
	ldr r3, [r0, #160]
	ldr r2, [r0, #1504]
	eor r3, r3, r2
	orr r9, r9, r3
	ldr r3, [r0, #164]
	ldr r2, [r0, #1508]
	eor r3, r3, r2
	orr r9, r9, r3
	ldr r3, [r0, #168]
	ldr r2, [r0, #1512]
	eor r3, r3, r2
	orr r9, r9, r3
	ldr r3, [r0, #172]
	ldr r2, [r0, #1516]
	eor r3, r3, r2
	orr r9, r9, r3
	ldr r3, [r0, #176]
	ldr r2, [r0, #1520]
	eor r3, r3, r2
	orr r9, r9, r3
	ldr r3, [r0, #180]
	ldr r2, [r0, #1524]
	eor r3, r3, r2
	orr r9, r9, r3
	ldr r3, [r0, #184]
	ldr r2, [r0, #1528]
	eor r3, r3, r2
	orr r9, r9, r3
	ldr r3, [r0, #188]
	ldr r2, [r0, #1532]
	eor r3, r3, r2
	orr r9, r9, r3
	cmp r9, #0
	beq 24f
	mov r9, #0
	b 25f
24:
	movw r3, #30883
	str r3, [r0, #1088]
	movw r3, #4953
	str r3, [r0, #1092]
	movw r3, #19914
	str r3, [r0, #1096]
	movw r3, #30187
	str r3, [r0, #1100]
	movw r3, #55467
	str r3, [r0, #1104]
	movw r3, #16705
	str r3, [r0, #1108]
	movw r3, #2637
	str r3, [r0, #1112]
	movw r3, #112
	str r3, [r0, #1116]
	movw r3, #59544
	str r3, [r0, #1120]
	movw r3, #30585
	str r3, [r0, #1124]
	movw r3, #16505
	str r3, [r0, #1128]
	movw r3, #36039
	str r3, [r0, #1132]
	movw r3, #65139
	str r3, [r0, #1136]
	movw r3, #11119
	str r3, [r0, #1140]
	movw r3, #27886
	str r3, [r0, #1144]
	movw r3, #20995
	str r3, [r0, #1148]
	movw r3, #1
	str r3, [r0, #320]
	movw r3, #0
	str r3, [r0, #324]
	movw r3, #0
	str r3, [r0, #328]
	movw r3, #0
	str r3, [r0, #332]
	movw r3, #0
	str r3, [r0, #336]
	movw r3, #0
	str r3, [r0, #340]
	movw r3, #0
	str r3, [r0, #344]
	movw r3, #0
	str r3, [r0, #348]
	movw r3, #0
	str r3, [r0, #352]
	movw r3, #0
	str r3, [r0, #356]
	movw r3, #0
	str r3, [r0, #360]
	movw r3, #0
	str r3, [r0, #364]
	movw r3, #0
	str r3, [r0, #368]
	movw r3, #0
	str r3, [r0, #372]
	movw r3, #0
	str r3, [r0, #376]
	movw r3, #0
	str r3, [r0, #380]
	movw r1, #384
	movw r2, #128
	movw r3, #128
	bl {vg_gf25519_r16_mul}
	movw r1, #448
	movw r2, #384
	movw r3, #320
	bl {vg_gf25519_r16_sub}
	movw r1, #512
	movw r2, #1088
	movw r3, #128
	bl {vg_gf25519_r16_mul}
	movw r1, #512
	movw r2, #512
	movw r3, #128
	bl {vg_gf25519_r16_mul}
	movw r1, #512
	movw r2, #512
	movw r3, #320
	bl {vg_gf25519_r16_add}
	movw r1, #576
	movw r2, #512
	movw r3, #512
	bl {vg_gf25519_r16_mul}
	movw r1, #640
	movw r2, #576
	movw r3, #512
	bl {vg_gf25519_r16_mul}
	movw r1, #704
	movw r2, #640
	movw r3, #640
	bl {vg_gf25519_r16_mul}
	movw r1, #704
	movw r2, #704
	movw r3, #512
	bl {vg_gf25519_r16_mul}
	movw r1, #192
	movw r2, #448
	movw r3, #704
	bl {vg_gf25519_r16_mul}
	movw r1, #960
	movw r2, #192
	movw r3, #192
	bl {vg_gf25519_r16_mul}
	movw r1, #1024
	movw r2, #960
	movw r3, #960
	bl {vg_gf25519_r16_mul}
	movw r1, #1024
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1024
	movw r2, #192
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #960
	movw r2, #960
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #960
	movw r3, #960
	bl {vg_gf25519_r16_mul}
	movw r1, #1024
	movw r2, #1024
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r10, #4
26:
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	subs r10, r10, #1
	bne 26b
	movw r1, #1024
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r10, #9
27:
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	subs r10, r10, #1
	bne 27b
	movw r1, #1088
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1152
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r10, #19
28:
	movw r1, #1152
	movw r2, #1152
	movw r3, #1152
	bl {vg_gf25519_r16_mul}
	subs r10, r10, #1
	bne 28b
	movw r1, #1088
	movw r2, #1152
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r10, #9
29:
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	subs r10, r10, #1
	bne 29b
	movw r1, #1024
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r10, #49
210:
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	subs r10, r10, #1
	bne 210b
	movw r1, #1088
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #1152
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r10, #99
211:
	movw r1, #1152
	movw r2, #1152
	movw r3, #1152
	bl {vg_gf25519_r16_mul}
	subs r10, r10, #1
	bne 211b
	movw r1, #1088
	movw r2, #1152
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r10, #49
212:
	movw r1, #1088
	movw r2, #1088
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	subs r10, r10, #1
	bne 212b
	movw r1, #1024
	movw r2, #1088
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r10, #2
213:
	movw r1, #1024
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	subs r10, r10, #1
	bne 213b
	movw r1, #1024
	movw r2, #1024
	movw r3, #192
	bl {vg_gf25519_r16_mul}
	movw r3, #0
	str r3, [r0, #384]
	movw r3, #0
	str r3, [r0, #388]
	movw r3, #0
	str r3, [r0, #392]
	movw r3, #0
	str r3, [r0, #396]
	movw r3, #0
	str r3, [r0, #400]
	movw r3, #0
	str r3, [r0, #404]
	movw r3, #0
	str r3, [r0, #408]
	movw r3, #0
	str r3, [r0, #412]
	movw r3, #0
	str r3, [r0, #416]
	movw r3, #0
	str r3, [r0, #420]
	movw r3, #0
	str r3, [r0, #424]
	movw r3, #0
	str r3, [r0, #428]
	movw r3, #0
	str r3, [r0, #432]
	movw r3, #0
	str r3, [r0, #436]
	movw r3, #0
	str r3, [r0, #440]
	movw r3, #0
	str r3, [r0, #444]
	movw r1, #832
	movw r2, #384
	movw r3, #448
	bl {vg_gf25519_r16_sub}
	movw r1, #64
	movw r2, #448
	movw r3, #640
	bl {vg_gf25519_r16_mul}
	movw r1, #64
	movw r2, #64
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #768
	movw r2, #512
	movw r3, #64
	bl {vg_gf25519_r16_mul}
	movw r1, #768
	movw r2, #768
	movw r3, #64
	bl {vg_gf25519_r16_mul}
	movw r1, #1408
	movw r2, #768
	movw r3, #448
	bl {vg_gf25519_r16_sub}
	ldr r3, [r0, #1408]
	str r3, [r0, #1472]
	ldr r3, [r0, #1412]
	str r3, [r0, #1476]
	ldr r3, [r0, #1416]
	str r3, [r0, #1480]
	ldr r3, [r0, #1420]
	str r3, [r0, #1484]
	ldr r3, [r0, #1424]
	str r3, [r0, #1488]
	ldr r3, [r0, #1428]
	str r3, [r0, #1492]
	ldr r3, [r0, #1432]
	str r3, [r0, #1496]
	ldr r3, [r0, #1436]
	str r3, [r0, #1500]
	ldr r3, [r0, #1440]
	str r3, [r0, #1504]
	ldr r3, [r0, #1444]
	str r3, [r0, #1508]
	ldr r3, [r0, #1448]
	str r3, [r0, #1512]
	ldr r3, [r0, #1452]
	str r3, [r0, #1516]
	ldr r3, [r0, #1456]
	str r3, [r0, #1520]
	ldr r3, [r0, #1460]
	str r3, [r0, #1524]
	ldr r3, [r0, #1464]
	str r3, [r0, #1528]
	ldr r3, [r0, #1468]
	str r3, [r0, #1532]
	bl {vg_gf25519_r16_freeze}
	mov r9, #0
	ldr r3, [r0, #1472]
	add r9, r9, r3
	ldr r3, [r0, #1476]
	add r9, r9, r3
	ldr r3, [r0, #1480]
	add r9, r9, r3
	ldr r3, [r0, #1484]
	add r9, r9, r3
	ldr r3, [r0, #1488]
	add r9, r9, r3
	ldr r3, [r0, #1492]
	add r9, r9, r3
	ldr r3, [r0, #1496]
	add r9, r9, r3
	ldr r3, [r0, #1500]
	add r9, r9, r3
	ldr r3, [r0, #1504]
	add r9, r9, r3
	ldr r3, [r0, #1508]
	add r9, r9, r3
	ldr r3, [r0, #1512]
	add r9, r9, r3
	ldr r3, [r0, #1516]
	add r9, r9, r3
	ldr r3, [r0, #1520]
	add r9, r9, r3
	ldr r3, [r0, #1524]
	add r9, r9, r3
	ldr r3, [r0, #1528]
	add r9, r9, r3
	ldr r3, [r0, #1532]
	add r9, r9, r3
	cmp r9, #0
	beq 214f
	movw r1, #1408
	movw r2, #768
	movw r3, #832
	bl {vg_gf25519_r16_sub}
	ldr r3, [r0, #1408]
	str r3, [r0, #1472]
	ldr r3, [r0, #1412]
	str r3, [r0, #1476]
	ldr r3, [r0, #1416]
	str r3, [r0, #1480]
	ldr r3, [r0, #1420]
	str r3, [r0, #1484]
	ldr r3, [r0, #1424]
	str r3, [r0, #1488]
	ldr r3, [r0, #1428]
	str r3, [r0, #1492]
	ldr r3, [r0, #1432]
	str r3, [r0, #1496]
	ldr r3, [r0, #1436]
	str r3, [r0, #1500]
	ldr r3, [r0, #1440]
	str r3, [r0, #1504]
	ldr r3, [r0, #1444]
	str r3, [r0, #1508]
	ldr r3, [r0, #1448]
	str r3, [r0, #1512]
	ldr r3, [r0, #1452]
	str r3, [r0, #1516]
	ldr r3, [r0, #1456]
	str r3, [r0, #1520]
	ldr r3, [r0, #1460]
	str r3, [r0, #1524]
	ldr r3, [r0, #1464]
	str r3, [r0, #1528]
	ldr r3, [r0, #1468]
	str r3, [r0, #1532]
	bl {vg_gf25519_r16_freeze}
	mov r9, #0
	ldr r3, [r0, #1472]
	add r9, r9, r3
	ldr r3, [r0, #1476]
	add r9, r9, r3
	ldr r3, [r0, #1480]
	add r9, r9, r3
	ldr r3, [r0, #1484]
	add r9, r9, r3
	ldr r3, [r0, #1488]
	add r9, r9, r3
	ldr r3, [r0, #1492]
	add r9, r9, r3
	ldr r3, [r0, #1496]
	add r9, r9, r3
	ldr r3, [r0, #1500]
	add r9, r9, r3
	ldr r3, [r0, #1504]
	add r9, r9, r3
	ldr r3, [r0, #1508]
	add r9, r9, r3
	ldr r3, [r0, #1512]
	add r9, r9, r3
	ldr r3, [r0, #1516]
	add r9, r9, r3
	ldr r3, [r0, #1520]
	add r9, r9, r3
	ldr r3, [r0, #1524]
	add r9, r9, r3
	ldr r3, [r0, #1528]
	add r9, r9, r3
	ldr r3, [r0, #1532]
	add r9, r9, r3
	cmp r9, #0
	beq 215f
	b 216f
215:
	movw r3, #41136
	str r3, [r0, #1216]
	movw r3, #18958
	str r3, [r0, #1220]
	movw r3, #6951
	str r3, [r0, #1224]
	movw r3, #50414
	str r3, [r0, #1228]
	movw r3, #58488
	str r3, [r0, #1232]
	movw r3, #44335
	str r3, [r0, #1236]
	movw r3, #6150
	str r3, [r0, #1240]
	movw r3, #12099
	str r3, [r0, #1244]
	movw r3, #55207
	str r3, [r0, #1248]
	movw r3, #15867
	str r3, [r0, #1252]
	movw r3, #153
	str r3, [r0, #1256]
	movw r3, #11085
	str r3, [r0, #1260]
	movw r3, #57099
	str r3, [r0, #1264]
	movw r3, #20417
	str r3, [r0, #1268]
	movw r3, #9344
	str r3, [r0, #1272]
	movw r3, #11139
	str r3, [r0, #1276]
	movw r1, #64
	movw r2, #64
	movw r3, #1216
	bl {vg_gf25519_r16_mul}
	cmp r3, r3
216:
214:
	beq 217f
	mov r9, #0
	b 218f
217:
	ldr r3, [r0, #64]
	str r3, [r0, #1472]
	ldr r3, [r0, #68]
	str r3, [r0, #1476]
	ldr r3, [r0, #72]
	str r3, [r0, #1480]
	ldr r3, [r0, #76]
	str r3, [r0, #1484]
	ldr r3, [r0, #80]
	str r3, [r0, #1488]
	ldr r3, [r0, #84]
	str r3, [r0, #1492]
	ldr r3, [r0, #88]
	str r3, [r0, #1496]
	ldr r3, [r0, #92]
	str r3, [r0, #1500]
	ldr r3, [r0, #96]
	str r3, [r0, #1504]
	ldr r3, [r0, #100]
	str r3, [r0, #1508]
	ldr r3, [r0, #104]
	str r3, [r0, #1512]
	ldr r3, [r0, #108]
	str r3, [r0, #1516]
	ldr r3, [r0, #112]
	str r3, [r0, #1520]
	ldr r3, [r0, #116]
	str r3, [r0, #1524]
	ldr r3, [r0, #120]
	str r3, [r0, #1528]
	ldr r3, [r0, #124]
	str r3, [r0, #1532]
	bl {vg_gf25519_r16_freeze}
	mov r9, #0
	ldr r3, [r0, #1472]
	add r9, r9, r3
	ldr r3, [r0, #1476]
	add r9, r9, r3
	ldr r3, [r0, #1480]
	add r9, r9, r3
	ldr r3, [r0, #1484]
	add r9, r9, r3
	ldr r3, [r0, #1488]
	add r9, r9, r3
	ldr r3, [r0, #1492]
	add r9, r9, r3
	ldr r3, [r0, #1496]
	add r9, r9, r3
	ldr r3, [r0, #1500]
	add r9, r9, r3
	ldr r3, [r0, #1504]
	add r9, r9, r3
	ldr r3, [r0, #1508]
	add r9, r9, r3
	ldr r3, [r0, #1512]
	add r9, r9, r3
	ldr r3, [r0, #1516]
	add r9, r9, r3
	ldr r3, [r0, #1520]
	add r9, r9, r3
	ldr r3, [r0, #1524]
	add r9, r9, r3
	ldr r3, [r0, #1528]
	add r9, r9, r3
	ldr r3, [r0, #1532]
	add r9, r9, r3
	cmp r9, #0
	beq 219f
	cmp r3, r3
	b 220f
219:
	ldr r3, [r0, #60]
	cmp r3, #0
220:
	bne 221f
	ldr r3, [r0, #64]
	str r3, [r0, #1472]
	ldr r3, [r0, #68]
	str r3, [r0, #1476]
	ldr r3, [r0, #72]
	str r3, [r0, #1480]
	ldr r3, [r0, #76]
	str r3, [r0, #1484]
	ldr r3, [r0, #80]
	str r3, [r0, #1488]
	ldr r3, [r0, #84]
	str r3, [r0, #1492]
	ldr r3, [r0, #88]
	str r3, [r0, #1496]
	ldr r3, [r0, #92]
	str r3, [r0, #1500]
	ldr r3, [r0, #96]
	str r3, [r0, #1504]
	ldr r3, [r0, #100]
	str r3, [r0, #1508]
	ldr r3, [r0, #104]
	str r3, [r0, #1512]
	ldr r3, [r0, #108]
	str r3, [r0, #1516]
	ldr r3, [r0, #112]
	str r3, [r0, #1520]
	ldr r3, [r0, #116]
	str r3, [r0, #1524]
	ldr r3, [r0, #120]
	str r3, [r0, #1528]
	ldr r3, [r0, #124]
	str r3, [r0, #1532]
	bl {vg_gf25519_r16_freeze}
	ldr r3, [r0, #1472]
	and r9, r3, #1
	ldr r2, [r0, #60]
	eor r9, r9, r2
	cmp r9, #0
	beq 223f
	movw r3, #0
	str r3, [r0, #384]
	movw r3, #0
	str r3, [r0, #388]
	movw r3, #0
	str r3, [r0, #392]
	movw r3, #0
	str r3, [r0, #396]
	movw r3, #0
	str r3, [r0, #400]
	movw r3, #0
	str r3, [r0, #404]
	movw r3, #0
	str r3, [r0, #408]
	movw r3, #0
	str r3, [r0, #412]
	movw r3, #0
	str r3, [r0, #416]
	movw r3, #0
	str r3, [r0, #420]
	movw r3, #0
	str r3, [r0, #424]
	movw r3, #0
	str r3, [r0, #428]
	movw r3, #0
	str r3, [r0, #432]
	movw r3, #0
	str r3, [r0, #436]
	movw r3, #0
	str r3, [r0, #440]
	movw r3, #0
	str r3, [r0, #444]
	movw r1, #64
	movw r2, #384
	movw r3, #64
	bl {vg_gf25519_r16_sub}
223:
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
	movw r1, #256
	movw r2, #64
	movw r3, #128
	bl {vg_gf25519_r16_mul}
	mov r9, #1
	b 222f
221:
	mov r9, #0
222:
218:
25:
	ldr r3, [r0, #40]
	and r3, r3, r9
	str r3, [r0, #40]
	ldr r12, [r0, #36]
	add r12, r0, r12
	mov r1, r12
	bl {vg_ed25519_r16_point_to_table}
	movw r12, #8164
	add r12, r0, r12
	ldr r12, [r12, #0]
	str r12, [r0, #32]
	ldr r3, [r0, #36]
	add r3, r3, #128
	str r3, [r0, #36]
	movw r2, #8032
	cmp r3, r2
	bne 23b
	ldr r9, [r0, #40]
	cmp r9, #0
	bne 224f
	mov r9, #0
	b 225f
224:
	movw r12, #8164
	add r12, r0, r12
	ldr r12, [r12, #0]
	add r12, r12, #32
	str r12, [r0, #60]
	bl {vg_ed25519_comb_multiply}
	movw r12, #8032
	add r12, r0, r12
	mov r1, r12
	bl {vg_ed25519_r16_point_to_table}
	movw r12, #7776
	add r12, r0, r12
	mov r1, r12
	bl {vg_ed25519_r16_point_from_table}
	movw r12, #8168
	add r12, r0, r12
	ldr r12, [r12, #0]
	str r12, [r0, #52]
	movw r3, #30883
	str r3, [r0, #1088]
	movw r3, #4953
	str r3, [r0, #1092]
	movw r3, #19914
	str r3, [r0, #1096]
	movw r3, #30187
	str r3, [r0, #1100]
	movw r3, #55467
	str r3, [r0, #1104]
	movw r3, #16705
	str r3, [r0, #1108]
	movw r3, #2637
	str r3, [r0, #1112]
	movw r3, #112
	str r3, [r0, #1116]
	movw r3, #59544
	str r3, [r0, #1120]
	movw r3, #30585
	str r3, [r0, #1124]
	movw r3, #16505
	str r3, [r0, #1128]
	movw r3, #36039
	str r3, [r0, #1132]
	movw r3, #65139
	str r3, [r0, #1136]
	movw r3, #11119
	str r3, [r0, #1140]
	movw r3, #27886
	str r3, [r0, #1144]
	movw r3, #20995
	str r3, [r0, #1148]
	movw r12, #4096
	add r12, r0, r12
	mov r1, r12
	bl {vg_ed25519_r16_point_to_table}
	bl {vg_ed25519_r16_point_double}
	bl {vg_ed25519_r16_double_t}
	bl {vg_ed25519_r16_copy_q}
	movw r12, #4096
	add r12, r0, r12
	mov r1, r12
	bl {vg_ed25519_r16_point_from_table}
	mov r10, #1
226:
	bl {vg_ed25519_r16_point_add}
	movw r12, #4096
	add r12, r12, r10, lsl #7
	add r12, r0, r12
	mov r1, r12
	bl {vg_ed25519_r16_point_to_table}
	add r10, r10, #1
	cmp r10, #8
	bne 226b
	mov r9, #0
	mov r8, #0
	mov r7, #0
	mov r6, r0
227:
	ldr r3, [r0, #52]
	lsr r2, r9, #3
	add r3, r3, r2
	ldrb r10, [r3, #0]
	add r3, r0, r9
	and r1, r10, #1
	cmp r8, #0
	beq 228f
	mov r2, #0
	strb r2, [r3, #2304]
	sub r2, r2, r1
	and r2, r2, r8
	add r7, r7, r2
	strb r7, [r6, #2304]
	lsl r8, r8, #1
	and r8, r8, #15
	b 229f
228:
	mov r7, r1
	lsl r8, r1, #1
	mov r6, r3
	strb r7, [r6, #2304]
229:
	lsr r10, r10, #1
	add r9, r9, #1
	add r3, r0, r9
	and r1, r10, #1
	cmp r8, #0
	beq 230f
	mov r2, #0
	strb r2, [r3, #2304]
	sub r2, r2, r1
	and r2, r2, r8
	add r7, r7, r2
	strb r7, [r6, #2304]
	lsl r8, r8, #1
	and r8, r8, #15
	b 231f
230:
	mov r7, r1
	lsl r8, r1, #1
	mov r6, r3
	strb r7, [r6, #2304]
231:
	lsr r10, r10, #1
	add r9, r9, #1
	add r3, r0, r9
	and r1, r10, #1
	cmp r8, #0
	beq 232f
	mov r2, #0
	strb r2, [r3, #2304]
	sub r2, r2, r1
	and r2, r2, r8
	add r7, r7, r2
	strb r7, [r6, #2304]
	lsl r8, r8, #1
	and r8, r8, #15
	b 233f
232:
	mov r7, r1
	lsl r8, r1, #1
	mov r6, r3
	strb r7, [r6, #2304]
233:
	lsr r10, r10, #1
	add r9, r9, #1
	add r3, r0, r9
	and r1, r10, #1
	cmp r8, #0
	beq 234f
	mov r2, #0
	strb r2, [r3, #2304]
	sub r2, r2, r1
	and r2, r2, r8
	add r7, r7, r2
	strb r7, [r6, #2304]
	lsl r8, r8, #1
	and r8, r8, #15
	b 235f
234:
	mov r7, r1
	lsl r8, r1, #1
	mov r6, r3
	strb r7, [r6, #2304]
235:
	lsr r10, r10, #1
	add r9, r9, #1
	add r3, r0, r9
	and r1, r10, #1
	cmp r8, #0
	beq 236f
	mov r2, #0
	strb r2, [r3, #2304]
	sub r2, r2, r1
	and r2, r2, r8
	add r7, r7, r2
	strb r7, [r6, #2304]
	lsl r8, r8, #1
	and r8, r8, #15
	b 237f
236:
	mov r7, r1
	lsl r8, r1, #1
	mov r6, r3
	strb r7, [r6, #2304]
237:
	lsr r10, r10, #1
	add r9, r9, #1
	add r3, r0, r9
	and r1, r10, #1
	cmp r8, #0
	beq 238f
	mov r2, #0
	strb r2, [r3, #2304]
	sub r2, r2, r1
	and r2, r2, r8
	add r7, r7, r2
	strb r7, [r6, #2304]
	lsl r8, r8, #1
	and r8, r8, #15
	b 239f
238:
	mov r7, r1
	lsl r8, r1, #1
	mov r6, r3
	strb r7, [r6, #2304]
239:
	lsr r10, r10, #1
	add r9, r9, #1
	add r3, r0, r9
	and r1, r10, #1
	cmp r8, #0
	beq 240f
	mov r2, #0
	strb r2, [r3, #2304]
	sub r2, r2, r1
	and r2, r2, r8
	add r7, r7, r2
	strb r7, [r6, #2304]
	lsl r8, r8, #1
	and r8, r8, #15
	b 241f
240:
	mov r7, r1
	lsl r8, r1, #1
	mov r6, r3
	strb r7, [r6, #2304]
241:
	lsr r10, r10, #1
	add r9, r9, #1
	add r3, r0, r9
	and r1, r10, #1
	cmp r8, #0
	beq 242f
	mov r2, #0
	strb r2, [r3, #2304]
	sub r2, r2, r1
	and r2, r2, r8
	add r7, r7, r2
	strb r7, [r6, #2304]
	lsl r8, r8, #1
	and r8, r8, #15
	b 243f
242:
	mov r7, r1
	lsl r8, r1, #1
	mov r6, r3
	strb r7, [r6, #2304]
243:
	lsr r10, r10, #1
	add r9, r9, #1
	cmp r9, #256
	bne 227b
	mov r10, #256
244:
	sub r10, r10, #1
	add r3, r0, r10
	ldrb r3, [r3, #2304]
	cmp r3, #0
	beq 245f
	cmp r3, r3
	b 246f
245:
	cmp r10, #0
246:
	bne 244b
	cmp r3, #0
	bne 247f
	movw r3, #0
	str r3, [r0, #64]
	movw r3, #0
	str r3, [r0, #68]
	movw r3, #0
	str r3, [r0, #72]
	movw r3, #0
	str r3, [r0, #76]
	movw r3, #0
	str r3, [r0, #80]
	movw r3, #0
	str r3, [r0, #84]
	movw r3, #0
	str r3, [r0, #88]
	movw r3, #0
	str r3, [r0, #92]
	movw r3, #0
	str r3, [r0, #96]
	movw r3, #0
	str r3, [r0, #100]
	movw r3, #0
	str r3, [r0, #104]
	movw r3, #0
	str r3, [r0, #108]
	movw r3, #0
	str r3, [r0, #112]
	movw r3, #0
	str r3, [r0, #116]
	movw r3, #0
	str r3, [r0, #120]
	movw r3, #0
	str r3, [r0, #124]
	movw r3, #1
	str r3, [r0, #128]
	movw r3, #0
	str r3, [r0, #132]
	movw r3, #0
	str r3, [r0, #136]
	movw r3, #0
	str r3, [r0, #140]
	movw r3, #0
	str r3, [r0, #144]
	movw r3, #0
	str r3, [r0, #148]
	movw r3, #0
	str r3, [r0, #152]
	movw r3, #0
	str r3, [r0, #156]
	movw r3, #0
	str r3, [r0, #160]
	movw r3, #0
	str r3, [r0, #164]
	movw r3, #0
	str r3, [r0, #168]
	movw r3, #0
	str r3, [r0, #172]
	movw r3, #0
	str r3, [r0, #176]
	movw r3, #0
	str r3, [r0, #180]
	movw r3, #0
	str r3, [r0, #184]
	movw r3, #0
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
	movw r3, #0
	str r3, [r0, #256]
	movw r3, #0
	str r3, [r0, #260]
	movw r3, #0
	str r3, [r0, #264]
	movw r3, #0
	str r3, [r0, #268]
	movw r3, #0
	str r3, [r0, #272]
	movw r3, #0
	str r3, [r0, #276]
	movw r3, #0
	str r3, [r0, #280]
	movw r3, #0
	str r3, [r0, #284]
	movw r3, #0
	str r3, [r0, #288]
	movw r3, #0
	str r3, [r0, #292]
	movw r3, #0
	str r3, [r0, #296]
	movw r3, #0
	str r3, [r0, #300]
	movw r3, #0
	str r3, [r0, #304]
	movw r3, #0
	str r3, [r0, #308]
	movw r3, #0
	str r3, [r0, #312]
	movw r3, #0
	str r3, [r0, #316]
	b 248f
247:
	add r3, r0, r10
	ldrb r3, [r3, #2304]
	movw r12, #4032
	add r12, r12, r3, lsl #6
	add r12, r0, r12
	mov r1, r12
	bl {vg_ed25519_r16_point_from_table}
248:
	cmp r10, #0
	bne 249f
	b 250f
249:
251:
	sub r10, r10, #1
	bl {vg_ed25519_r16_point_double}
	add r3, r0, r10
	ldrb r3, [r3, #2304]
	cmp r3, #0
	bne 252f
	cmp r10, #0
	beq 254f
	b 255f
254:
	bl {vg_ed25519_r16_double_t}
255:
	b 253f
252:
	bl {vg_ed25519_r16_double_t}
	bl {vg_ed25519_r16_copy_q}
	add r3, r0, r10
	ldrb r3, [r3, #2304]
	movw r12, #4032
	add r12, r12, r3, lsl #6
	add r12, r0, r12
	mov r1, r12
	bl {vg_ed25519_r16_point_from_table}
	bl {vg_ed25519_r16_point_add}
253:
	cmp r10, #0
	bne 251b
250:
	bl {vg_ed25519_r16_copy_q}
	movw r12, #7904
	add r12, r0, r12
	mov r1, r12
	bl {vg_ed25519_r16_point_from_table}
	bl {vg_ed25519_r16_point_add}
	bl {vg_ed25519_r16_copy_q}
	movw r12, #8032
	add r12, r0, r12
	mov r1, r12
	bl {vg_ed25519_r16_point_from_table}
	movw r1, #576
	movw r2, #64
	movw r3, #448
	bl {vg_gf25519_r16_mul}
	movw r1, #640
	movw r2, #320
	movw r3, #192
	bl {vg_gf25519_r16_mul}
	movw r1, #704
	movw r2, #128
	movw r3, #448
	bl {vg_gf25519_r16_mul}
	movw r1, #768
	movw r2, #384
	movw r3, #192
	bl {vg_gf25519_r16_mul}
	movw r1, #1408
	movw r2, #576
	movw r3, #640
	bl {vg_gf25519_r16_sub}
	ldr r3, [r0, #1408]
	str r3, [r0, #1472]
	ldr r3, [r0, #1412]
	str r3, [r0, #1476]
	ldr r3, [r0, #1416]
	str r3, [r0, #1480]
	ldr r3, [r0, #1420]
	str r3, [r0, #1484]
	ldr r3, [r0, #1424]
	str r3, [r0, #1488]
	ldr r3, [r0, #1428]
	str r3, [r0, #1492]
	ldr r3, [r0, #1432]
	str r3, [r0, #1496]
	ldr r3, [r0, #1436]
	str r3, [r0, #1500]
	ldr r3, [r0, #1440]
	str r3, [r0, #1504]
	ldr r3, [r0, #1444]
	str r3, [r0, #1508]
	ldr r3, [r0, #1448]
	str r3, [r0, #1512]
	ldr r3, [r0, #1452]
	str r3, [r0, #1516]
	ldr r3, [r0, #1456]
	str r3, [r0, #1520]
	ldr r3, [r0, #1460]
	str r3, [r0, #1524]
	ldr r3, [r0, #1464]
	str r3, [r0, #1528]
	ldr r3, [r0, #1468]
	str r3, [r0, #1532]
	bl {vg_gf25519_r16_freeze}
	mov r9, #0
	ldr r3, [r0, #1472]
	add r9, r9, r3
	ldr r3, [r0, #1476]
	add r9, r9, r3
	ldr r3, [r0, #1480]
	add r9, r9, r3
	ldr r3, [r0, #1484]
	add r9, r9, r3
	ldr r3, [r0, #1488]
	add r9, r9, r3
	ldr r3, [r0, #1492]
	add r9, r9, r3
	ldr r3, [r0, #1496]
	add r9, r9, r3
	ldr r3, [r0, #1500]
	add r9, r9, r3
	ldr r3, [r0, #1504]
	add r9, r9, r3
	ldr r3, [r0, #1508]
	add r9, r9, r3
	ldr r3, [r0, #1512]
	add r9, r9, r3
	ldr r3, [r0, #1516]
	add r9, r9, r3
	ldr r3, [r0, #1520]
	add r9, r9, r3
	ldr r3, [r0, #1524]
	add r9, r9, r3
	ldr r3, [r0, #1528]
	add r9, r9, r3
	ldr r3, [r0, #1532]
	add r9, r9, r3
	cmp r9, #0
	beq 256f
	mov r9, #0
	b 257f
256:
	movw r1, #1408
	movw r2, #704
	movw r3, #768
	bl {vg_gf25519_r16_sub}
	ldr r3, [r0, #1408]
	str r3, [r0, #1472]
	ldr r3, [r0, #1412]
	str r3, [r0, #1476]
	ldr r3, [r0, #1416]
	str r3, [r0, #1480]
	ldr r3, [r0, #1420]
	str r3, [r0, #1484]
	ldr r3, [r0, #1424]
	str r3, [r0, #1488]
	ldr r3, [r0, #1428]
	str r3, [r0, #1492]
	ldr r3, [r0, #1432]
	str r3, [r0, #1496]
	ldr r3, [r0, #1436]
	str r3, [r0, #1500]
	ldr r3, [r0, #1440]
	str r3, [r0, #1504]
	ldr r3, [r0, #1444]
	str r3, [r0, #1508]
	ldr r3, [r0, #1448]
	str r3, [r0, #1512]
	ldr r3, [r0, #1452]
	str r3, [r0, #1516]
	ldr r3, [r0, #1456]
	str r3, [r0, #1520]
	ldr r3, [r0, #1460]
	str r3, [r0, #1524]
	ldr r3, [r0, #1464]
	str r3, [r0, #1528]
	ldr r3, [r0, #1468]
	str r3, [r0, #1532]
	bl {vg_gf25519_r16_freeze}
	mov r9, #0
	ldr r3, [r0, #1472]
	add r9, r9, r3
	ldr r3, [r0, #1476]
	add r9, r9, r3
	ldr r3, [r0, #1480]
	add r9, r9, r3
	ldr r3, [r0, #1484]
	add r9, r9, r3
	ldr r3, [r0, #1488]
	add r9, r9, r3
	ldr r3, [r0, #1492]
	add r9, r9, r3
	ldr r3, [r0, #1496]
	add r9, r9, r3
	ldr r3, [r0, #1500]
	add r9, r9, r3
	ldr r3, [r0, #1504]
	add r9, r9, r3
	ldr r3, [r0, #1508]
	add r9, r9, r3
	ldr r3, [r0, #1512]
	add r9, r9, r3
	ldr r3, [r0, #1516]
	add r9, r9, r3
	ldr r3, [r0, #1520]
	add r9, r9, r3
	ldr r3, [r0, #1524]
	add r9, r9, r3
	ldr r3, [r0, #1528]
	add r9, r9, r3
	ldr r3, [r0, #1532]
	add r9, r9, r3
	cmp r9, #0
	beq 258f
	mov r9, #0
	b 259f
258:
	mov r9, #1
259:
257:
225:
21:
	mov r1, r9
	ldr r4, [r0, #0]
	ldr r5, [r0, #4]
	ldr r6, [r0, #8]
	ldr r7, [r0, #12]
	ldr r8, [r0, #16]
	ldr r9, [r0, #20]
	ldr r10, [r0, #24]
	ldr lr, [r0, #28]
	mov r0, r1
	bx lr
	.p2align 6
