// The functions of `src/internal/vg_x25519.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_x25519:
	str r4, [r3, #0]
	str r5, [r3, #4]
	str r6, [r3, #8]
	str r7, [r3, #12]
	str r8, [r3, #16]
	str r9, [r3, #20]
	str r10, [r3, #24]
	str lr, [r3, #28]
	mov r12, r0
	mov r0, r3
	ldrb r4, [r2, #0]
	ldrb r5, [r2, #1]
	add r4, r4, r5, lsl #8
	str r4, [r0, #64]
	str r4, [r0, #256]
	ldrb r4, [r2, #2]
	ldrb r5, [r2, #3]
	add r4, r4, r5, lsl #8
	str r4, [r0, #68]
	str r4, [r0, #260]
	ldrb r4, [r2, #4]
	ldrb r5, [r2, #5]
	add r4, r4, r5, lsl #8
	str r4, [r0, #72]
	str r4, [r0, #264]
	ldrb r4, [r2, #6]
	ldrb r5, [r2, #7]
	add r4, r4, r5, lsl #8
	str r4, [r0, #76]
	str r4, [r0, #268]
	ldrb r4, [r2, #8]
	ldrb r5, [r2, #9]
	add r4, r4, r5, lsl #8
	str r4, [r0, #80]
	str r4, [r0, #272]
	ldrb r4, [r2, #10]
	ldrb r5, [r2, #11]
	add r4, r4, r5, lsl #8
	str r4, [r0, #84]
	str r4, [r0, #276]
	ldrb r4, [r2, #12]
	ldrb r5, [r2, #13]
	add r4, r4, r5, lsl #8
	str r4, [r0, #88]
	str r4, [r0, #280]
	ldrb r4, [r2, #14]
	ldrb r5, [r2, #15]
	add r4, r4, r5, lsl #8
	str r4, [r0, #92]
	str r4, [r0, #284]
	ldrb r4, [r2, #16]
	ldrb r5, [r2, #17]
	add r4, r4, r5, lsl #8
	str r4, [r0, #96]
	str r4, [r0, #288]
	ldrb r4, [r2, #18]
	ldrb r5, [r2, #19]
	add r4, r4, r5, lsl #8
	str r4, [r0, #100]
	str r4, [r0, #292]
	ldrb r4, [r2, #20]
	ldrb r5, [r2, #21]
	add r4, r4, r5, lsl #8
	str r4, [r0, #104]
	str r4, [r0, #296]
	ldrb r4, [r2, #22]
	ldrb r5, [r2, #23]
	add r4, r4, r5, lsl #8
	str r4, [r0, #108]
	str r4, [r0, #300]
	ldrb r4, [r2, #24]
	ldrb r5, [r2, #25]
	add r4, r4, r5, lsl #8
	str r4, [r0, #112]
	str r4, [r0, #304]
	ldrb r4, [r2, #26]
	ldrb r5, [r2, #27]
	add r4, r4, r5, lsl #8
	str r4, [r0, #116]
	str r4, [r0, #308]
	ldrb r4, [r2, #28]
	ldrb r5, [r2, #29]
	add r4, r4, r5, lsl #8
	str r4, [r0, #120]
	str r4, [r0, #312]
	ldrb r4, [r2, #30]
	ldrb r5, [r2, #31]
	and r5, r5, #127
	add r4, r4, r5, lsl #8
	str r4, [r0, #124]
	str r4, [r0, #316]
	mov r4, #1
	mov r5, #0
	movw r6, #56129
	str r4, [r0, #128]
	str r5, [r0, #192]
	str r4, [r0, #320]
	str r6, [r0, #960]
	str r4, [r0, #964]
	str r5, [r0, #132]
	str r5, [r0, #136]
	str r5, [r0, #140]
	str r5, [r0, #144]
	str r5, [r0, #148]
	str r5, [r0, #152]
	str r5, [r0, #156]
	str r5, [r0, #160]
	str r5, [r0, #164]
	str r5, [r0, #168]
	str r5, [r0, #172]
	str r5, [r0, #176]
	str r5, [r0, #180]
	str r5, [r0, #184]
	str r5, [r0, #188]
	str r5, [r0, #196]
	str r5, [r0, #200]
	str r5, [r0, #204]
	str r5, [r0, #208]
	str r5, [r0, #212]
	str r5, [r0, #216]
	str r5, [r0, #220]
	str r5, [r0, #224]
	str r5, [r0, #228]
	str r5, [r0, #232]
	str r5, [r0, #236]
	str r5, [r0, #240]
	str r5, [r0, #244]
	str r5, [r0, #248]
	str r5, [r0, #252]
	str r5, [r0, #324]
	str r5, [r0, #328]
	str r5, [r0, #332]
	str r5, [r0, #336]
	str r5, [r0, #340]
	str r5, [r0, #344]
	str r5, [r0, #348]
	str r5, [r0, #352]
	str r5, [r0, #356]
	str r5, [r0, #360]
	str r5, [r0, #364]
	str r5, [r0, #368]
	str r5, [r0, #372]
	str r5, [r0, #376]
	str r5, [r0, #380]
	str r5, [r0, #968]
	str r5, [r0, #972]
	str r5, [r0, #976]
	str r5, [r0, #980]
	str r5, [r0, #984]
	str r5, [r0, #988]
	str r5, [r0, #992]
	str r5, [r0, #996]
	str r5, [r0, #1000]
	str r5, [r0, #1004]
	str r5, [r0, #1008]
	str r5, [r0, #1012]
	str r5, [r0, #1016]
	str r5, [r0, #1020]
	str r12, [r0, #36]
	mov r6, r0
	mov r7, #32
20:
	ldrb r4, [r1, #0]
	and r5, r4, #1
	strb r5, [r6, #1664]
	lsr r5, r4, #1
	and r5, r5, #1
	strb r5, [r6, #1665]
	lsr r5, r4, #2
	and r5, r5, #1
	strb r5, [r6, #1666]
	lsr r5, r4, #3
	and r5, r5, #1
	strb r5, [r6, #1667]
	lsr r5, r4, #4
	and r5, r5, #1
	strb r5, [r6, #1668]
	lsr r5, r4, #5
	and r5, r5, #1
	strb r5, [r6, #1669]
	lsr r5, r4, #6
	and r5, r5, #1
	strb r5, [r6, #1670]
	lsr r5, r4, #7
	and r5, r5, #1
	strb r5, [r6, #1671]
	add r1, r1, #1
	add r6, r6, #8
	subs r7, r7, #1
	bne 20b
	mov r5, #0
	strb r5, [r0, #1664]
	strb r5, [r0, #1665]
	strb r5, [r0, #1666]
	mov r5, #1
	strb r5, [r0, #1918]
	mov r1, #0
	str r1, [r0, #40]
	mov r10, #255
21:
	sub r10, r10, #1
	add r1, r0, r10
	ldrb r1, [r1, #1664]
	ldr r2, [r0, #40]
	str r1, [r0, #40]
	eor r2, r2, r1
	mov r9, #0
	sub r9, r9, r2
	ldr r2, [r0, #128]
	ldr r3, [r0, #256]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #128]
	str r3, [r0, #256]
	ldr r2, [r0, #132]
	ldr r3, [r0, #260]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #132]
	str r3, [r0, #260]
	ldr r2, [r0, #136]
	ldr r3, [r0, #264]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #136]
	str r3, [r0, #264]
	ldr r2, [r0, #140]
	ldr r3, [r0, #268]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #140]
	str r3, [r0, #268]
	ldr r2, [r0, #144]
	ldr r3, [r0, #272]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #144]
	str r3, [r0, #272]
	ldr r2, [r0, #148]
	ldr r3, [r0, #276]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #148]
	str r3, [r0, #276]
	ldr r2, [r0, #152]
	ldr r3, [r0, #280]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #152]
	str r3, [r0, #280]
	ldr r2, [r0, #156]
	ldr r3, [r0, #284]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #156]
	str r3, [r0, #284]
	ldr r2, [r0, #160]
	ldr r3, [r0, #288]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #160]
	str r3, [r0, #288]
	ldr r2, [r0, #164]
	ldr r3, [r0, #292]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #164]
	str r3, [r0, #292]
	ldr r2, [r0, #168]
	ldr r3, [r0, #296]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #168]
	str r3, [r0, #296]
	ldr r2, [r0, #172]
	ldr r3, [r0, #300]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #172]
	str r3, [r0, #300]
	ldr r2, [r0, #176]
	ldr r3, [r0, #304]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #176]
	str r3, [r0, #304]
	ldr r2, [r0, #180]
	ldr r3, [r0, #308]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #180]
	str r3, [r0, #308]
	ldr r2, [r0, #184]
	ldr r3, [r0, #312]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #184]
	str r3, [r0, #312]
	ldr r2, [r0, #188]
	ldr r3, [r0, #316]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #188]
	str r3, [r0, #316]
	ldr r2, [r0, #192]
	ldr r3, [r0, #320]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #192]
	str r3, [r0, #320]
	ldr r2, [r0, #196]
	ldr r3, [r0, #324]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #196]
	str r3, [r0, #324]
	ldr r2, [r0, #200]
	ldr r3, [r0, #328]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #200]
	str r3, [r0, #328]
	ldr r2, [r0, #204]
	ldr r3, [r0, #332]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #204]
	str r3, [r0, #332]
	ldr r2, [r0, #208]
	ldr r3, [r0, #336]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #208]
	str r3, [r0, #336]
	ldr r2, [r0, #212]
	ldr r3, [r0, #340]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #212]
	str r3, [r0, #340]
	ldr r2, [r0, #216]
	ldr r3, [r0, #344]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #216]
	str r3, [r0, #344]
	ldr r2, [r0, #220]
	ldr r3, [r0, #348]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #220]
	str r3, [r0, #348]
	ldr r2, [r0, #224]
	ldr r3, [r0, #352]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #224]
	str r3, [r0, #352]
	ldr r2, [r0, #228]
	ldr r3, [r0, #356]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #228]
	str r3, [r0, #356]
	ldr r2, [r0, #232]
	ldr r3, [r0, #360]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #232]
	str r3, [r0, #360]
	ldr r2, [r0, #236]
	ldr r3, [r0, #364]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #236]
	str r3, [r0, #364]
	ldr r2, [r0, #240]
	ldr r3, [r0, #368]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #240]
	str r3, [r0, #368]
	ldr r2, [r0, #244]
	ldr r3, [r0, #372]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #244]
	str r3, [r0, #372]
	ldr r2, [r0, #248]
	ldr r3, [r0, #376]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #248]
	str r3, [r0, #376]
	ldr r2, [r0, #252]
	ldr r3, [r0, #380]
	eor r4, r2, r3
	and r4, r4, r9
	eor r2, r2, r4
	eor r3, r3, r4
	str r2, [r0, #252]
	str r3, [r0, #380]
	movw r1, #384
	movw r2, #128
	movw r3, #192
	bl {vg_gf25519_r16_add}
	movw r1, #640
	movw r2, #384
	movw r3, #384
	bl {vg_gf25519_r16_mul}
	movw r1, #448
	movw r2, #128
	movw r3, #192
	bl {vg_gf25519_r16_sub}
	movw r1, #704
	movw r2, #448
	movw r3, #448
	bl {vg_gf25519_r16_mul}
	movw r1, #768
	movw r2, #640
	movw r3, #704
	bl {vg_gf25519_r16_sub}
	movw r1, #512
	movw r2, #256
	movw r3, #320
	bl {vg_gf25519_r16_add}
	movw r1, #576
	movw r2, #256
	movw r3, #320
	bl {vg_gf25519_r16_sub}
	movw r1, #832
	movw r2, #576
	movw r3, #384
	bl {vg_gf25519_r16_mul}
	movw r1, #896
	movw r2, #512
	movw r3, #448
	bl {vg_gf25519_r16_mul}
	movw r1, #256
	movw r2, #832
	movw r3, #896
	bl {vg_gf25519_r16_add}
	movw r1, #256
	movw r2, #256
	movw r3, #256
	bl {vg_gf25519_r16_mul}
	movw r1, #320
	movw r2, #832
	movw r3, #896
	bl {vg_gf25519_r16_sub}
	movw r1, #320
	movw r2, #320
	movw r3, #320
	bl {vg_gf25519_r16_mul}
	movw r1, #320
	movw r2, #64
	movw r3, #320
	bl {vg_gf25519_r16_mul}
	movw r1, #128
	movw r2, #640
	movw r3, #704
	bl {vg_gf25519_r16_mul}
	movw r1, #192
	movw r2, #960
	movw r3, #768
	bl {vg_gf25519_r16_mul}
	movw r1, #192
	movw r2, #640
	movw r3, #192
	bl {vg_gf25519_r16_add}
	movw r1, #192
	movw r2, #768
	movw r3, #192
	bl {vg_gf25519_r16_mul}
	cmp r10, #0
	bne 21b
	mov r1, #1
	mov r2, #0
	str r1, [r0, #1024]
	str r2, [r0, #1028]
	str r2, [r0, #1032]
	str r2, [r0, #1036]
	str r2, [r0, #1040]
	str r2, [r0, #1044]
	str r2, [r0, #1048]
	str r2, [r0, #1052]
	str r2, [r0, #1056]
	str r2, [r0, #1060]
	str r2, [r0, #1064]
	str r2, [r0, #1068]
	str r2, [r0, #1072]
	str r2, [r0, #1076]
	str r2, [r0, #1080]
	str r2, [r0, #1084]
	mov r10, #255
22:
	sub r10, r10, #1
	movw r1, #1024
	movw r2, #1024
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	cmp r10, #4
	beq 23f
	cmp r10, #2
	beq 24f
	movw r1, #1024
	movw r2, #1024
	movw r3, #192
	bl {vg_gf25519_r16_mul}
24:
23:
	cmp r10, #0
	bne 22b
	movw r1, #128
	movw r2, #128
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	ldr r12, [r0, #36]
	movw r6, #65535
	ldr r3, [r0, #188]
	lsr r5, r3, #15
	lsl r3, r3, #17
	lsr r3, r3, #17
	str r3, [r0, #188]
	mov r2, #19
	mul r5, r5, r2
	ldr r3, [r0, #128]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #128]
	lsr r5, r3, #16
	ldr r3, [r0, #132]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #132]
	lsr r5, r3, #16
	ldr r3, [r0, #136]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #136]
	lsr r5, r3, #16
	ldr r3, [r0, #140]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #140]
	lsr r5, r3, #16
	ldr r3, [r0, #144]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #144]
	lsr r5, r3, #16
	ldr r3, [r0, #148]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #148]
	lsr r5, r3, #16
	ldr r3, [r0, #152]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #152]
	lsr r5, r3, #16
	ldr r3, [r0, #156]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #156]
	lsr r5, r3, #16
	ldr r3, [r0, #160]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #160]
	lsr r5, r3, #16
	ldr r3, [r0, #164]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #164]
	lsr r5, r3, #16
	ldr r3, [r0, #168]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #168]
	lsr r5, r3, #16
	ldr r3, [r0, #172]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #172]
	lsr r5, r3, #16
	ldr r3, [r0, #176]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #176]
	lsr r5, r3, #16
	ldr r3, [r0, #180]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #180]
	lsr r5, r3, #16
	ldr r3, [r0, #184]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #184]
	lsr r5, r3, #16
	ldr r3, [r0, #188]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #188]
	lsr r5, r3, #16
	mov r5, #19
	ldr r3, [r0, #128]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1088]
	lsr r5, r3, #16
	ldr r3, [r0, #132]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1092]
	lsr r5, r3, #16
	ldr r3, [r0, #136]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1096]
	lsr r5, r3, #16
	ldr r3, [r0, #140]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1100]
	lsr r5, r3, #16
	ldr r3, [r0, #144]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1104]
	lsr r5, r3, #16
	ldr r3, [r0, #148]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1108]
	lsr r5, r3, #16
	ldr r3, [r0, #152]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1112]
	lsr r5, r3, #16
	ldr r3, [r0, #156]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1116]
	lsr r5, r3, #16
	ldr r3, [r0, #160]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1120]
	lsr r5, r3, #16
	ldr r3, [r0, #164]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1124]
	lsr r5, r3, #16
	ldr r3, [r0, #168]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1128]
	lsr r5, r3, #16
	ldr r3, [r0, #172]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1132]
	lsr r5, r3, #16
	ldr r3, [r0, #176]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1136]
	lsr r5, r3, #16
	ldr r3, [r0, #180]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1140]
	lsr r5, r3, #16
	ldr r3, [r0, #184]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1144]
	lsr r5, r3, #16
	ldr r3, [r0, #188]
	add r3, r3, r5
	and r4, r3, r6
	str r4, [r0, #1148]
	lsr r5, r3, #16
	ldr r3, [r0, #1148]
	lsr r9, r3, #15
	mov r1, #0
	sub r9, r1, r9
	lsl r3, r3, #17
	lsr r3, r3, #17
	str r3, [r0, #1148]
	ldr r2, [r0, #128]
	ldr r3, [r0, #1088]
	eor r3, r3, r2
	and r3, r3, r9
	eor r2, r2, r3
	strb r2, [r12, #0]
	lsr r2, r2, #8
	strb r2, [r12, #1]
	ldr r2, [r0, #132]
	ldr r3, [r0, #1092]
	eor r3, r3, r2
	and r3, r3, r9
	eor r2, r2, r3
	strb r2, [r12, #2]
	lsr r2, r2, #8
	strb r2, [r12, #3]
	ldr r2, [r0, #136]
	ldr r3, [r0, #1096]
	eor r3, r3, r2
	and r3, r3, r9
	eor r2, r2, r3
	strb r2, [r12, #4]
	lsr r2, r2, #8
	strb r2, [r12, #5]
	ldr r2, [r0, #140]
	ldr r3, [r0, #1100]
	eor r3, r3, r2
	and r3, r3, r9
	eor r2, r2, r3
	strb r2, [r12, #6]
	lsr r2, r2, #8
	strb r2, [r12, #7]
	ldr r2, [r0, #144]
	ldr r3, [r0, #1104]
	eor r3, r3, r2
	and r3, r3, r9
	eor r2, r2, r3
	strb r2, [r12, #8]
	lsr r2, r2, #8
	strb r2, [r12, #9]
	ldr r2, [r0, #148]
	ldr r3, [r0, #1108]
	eor r3, r3, r2
	and r3, r3, r9
	eor r2, r2, r3
	strb r2, [r12, #10]
	lsr r2, r2, #8
	strb r2, [r12, #11]
	ldr r2, [r0, #152]
	ldr r3, [r0, #1112]
	eor r3, r3, r2
	and r3, r3, r9
	eor r2, r2, r3
	strb r2, [r12, #12]
	lsr r2, r2, #8
	strb r2, [r12, #13]
	ldr r2, [r0, #156]
	ldr r3, [r0, #1116]
	eor r3, r3, r2
	and r3, r3, r9
	eor r2, r2, r3
	strb r2, [r12, #14]
	lsr r2, r2, #8
	strb r2, [r12, #15]
	ldr r2, [r0, #160]
	ldr r3, [r0, #1120]
	eor r3, r3, r2
	and r3, r3, r9
	eor r2, r2, r3
	strb r2, [r12, #16]
	lsr r2, r2, #8
	strb r2, [r12, #17]
	ldr r2, [r0, #164]
	ldr r3, [r0, #1124]
	eor r3, r3, r2
	and r3, r3, r9
	eor r2, r2, r3
	strb r2, [r12, #18]
	lsr r2, r2, #8
	strb r2, [r12, #19]
	ldr r2, [r0, #168]
	ldr r3, [r0, #1128]
	eor r3, r3, r2
	and r3, r3, r9
	eor r2, r2, r3
	strb r2, [r12, #20]
	lsr r2, r2, #8
	strb r2, [r12, #21]
	ldr r2, [r0, #172]
	ldr r3, [r0, #1132]
	eor r3, r3, r2
	and r3, r3, r9
	eor r2, r2, r3
	strb r2, [r12, #22]
	lsr r2, r2, #8
	strb r2, [r12, #23]
	ldr r2, [r0, #176]
	ldr r3, [r0, #1136]
	eor r3, r3, r2
	and r3, r3, r9
	eor r2, r2, r3
	strb r2, [r12, #24]
	lsr r2, r2, #8
	strb r2, [r12, #25]
	ldr r2, [r0, #180]
	ldr r3, [r0, #1140]
	eor r3, r3, r2
	and r3, r3, r9
	eor r2, r2, r3
	strb r2, [r12, #26]
	lsr r2, r2, #8
	strb r2, [r12, #27]
	ldr r2, [r0, #184]
	ldr r3, [r0, #1144]
	eor r3, r3, r2
	and r3, r3, r9
	eor r2, r2, r3
	strb r2, [r12, #28]
	lsr r2, r2, #8
	strb r2, [r12, #29]
	ldr r2, [r0, #188]
	ldr r3, [r0, #1148]
	eor r3, r3, r2
	and r3, r3, r9
	eor r2, r2, r3
	strb r2, [r12, #30]
	lsr r2, r2, #8
	strb r2, [r12, #31]
	ldr r4, [r0, #0]
	ldr r5, [r0, #4]
	ldr r6, [r0, #8]
	ldr r7, [r0, #12]
	ldr r8, [r0, #16]
	ldr r9, [r0, #20]
	ldr r10, [r0, #24]
	ldr lr, [r0, #28]
	bx lr
	.p2align 6
