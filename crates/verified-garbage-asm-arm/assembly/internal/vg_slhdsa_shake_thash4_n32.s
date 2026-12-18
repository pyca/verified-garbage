// The functions of `src/internal/vg_slhdsa_shake_thash4_n32.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_thash4_n32:
	str r5, [r4, #712]
	str r6, [r4, #716]
	str r7, [r4, #720]
	str r8, [r4, #724]
	str r9, [r4, #728]
	str r10, [r4, #732]
	str r11, [r4, #736]
	str lr, [r4, #740]
	mov r5, r0
	mov r6, r1
	mov r7, r2
	mov r8, r3
	add r1, r4, #200
	movw r12, #1
	str r12, [r1, #200]
	movw r12, #0
	str r12, [r1, #204]
	movw r12, #0
	str r12, [r1, #208]
	movw r12, #137
	str r12, [r1, #212]
	movw r12, #0
	str r12, [r1, #216]
	movw r12, #139
	movt r12, #32768
	str r12, [r1, #220]
	movw r12, #0
	str r12, [r1, #224]
	movw r12, #32896
	movt r12, #32768
	str r12, [r1, #228]
	movw r12, #1
	str r12, [r1, #232]
	movw r12, #139
	str r12, [r1, #236]
	movw r12, #1
	str r12, [r1, #240]
	movw r12, #32768
	str r12, [r1, #244]
	movw r12, #1
	str r12, [r1, #248]
	movw r12, #32904
	movt r12, #32768
	str r12, [r1, #252]
	movw r12, #1
	str r12, [r1, #256]
	movw r12, #130
	movt r12, #32768
	str r12, [r1, #260]
	movw r12, #0
	str r12, [r1, #264]
	movw r12, #11
	str r12, [r1, #268]
	movw r12, #0
	str r12, [r1, #272]
	movw r12, #10
	str r12, [r1, #276]
	movw r12, #1
	str r12, [r1, #280]
	movw r12, #32898
	str r12, [r1, #284]
	movw r12, #0
	str r12, [r1, #288]
	movw r12, #32771
	str r12, [r1, #292]
	movw r12, #1
	str r12, [r1, #296]
	movw r12, #32907
	str r12, [r1, #300]
	movw r12, #1
	str r12, [r1, #304]
	movw r12, #11
	movt r12, #32768
	str r12, [r1, #308]
	movw r12, #1
	str r12, [r1, #312]
	movw r12, #138
	movt r12, #32768
	str r12, [r1, #316]
	movw r12, #1
	str r12, [r1, #320]
	movw r12, #129
	movt r12, #32768
	str r12, [r1, #324]
	movw r12, #0
	str r12, [r1, #328]
	movw r12, #129
	movt r12, #32768
	str r12, [r1, #332]
	movw r12, #0
	str r12, [r1, #336]
	movw r12, #8
	movt r12, #32768
	str r12, [r1, #340]
	movw r12, #0
	str r12, [r1, #344]
	movw r12, #131
	str r12, [r1, #348]
	movw r12, #0
	str r12, [r1, #352]
	movw r12, #32771
	movt r12, #32768
	str r12, [r1, #356]
	movw r12, #1
	str r12, [r1, #360]
	movw r12, #32904
	movt r12, #32768
	str r12, [r1, #364]
	movw r12, #0
	str r12, [r1, #368]
	movw r12, #136
	movt r12, #32768
	str r12, [r1, #372]
	movw r12, #1
	str r12, [r1, #376]
	movw r12, #32768
	str r12, [r1, #380]
	movw r12, #0
	str r12, [r1, #384]
	movw r12, #32898
	movt r12, #32768
	str r12, [r1, #388]
20:
	mov r12, #0
	str r12, [r4, #0]
	str r12, [r4, #4]
	str r12, [r4, #8]
	str r12, [r4, #12]
	str r12, [r4, #16]
	str r12, [r4, #20]
	str r12, [r4, #24]
	str r12, [r4, #28]
	str r12, [r4, #32]
	str r12, [r4, #36]
	str r12, [r4, #40]
	str r12, [r4, #44]
	str r12, [r4, #48]
	str r12, [r4, #52]
	str r12, [r4, #56]
	str r12, [r4, #60]
	str r12, [r4, #64]
	str r12, [r4, #68]
	str r12, [r4, #72]
	str r12, [r4, #76]
	str r12, [r4, #80]
	str r12, [r4, #84]
	str r12, [r4, #88]
	str r12, [r4, #92]
	str r12, [r4, #96]
	str r12, [r4, #100]
	str r12, [r4, #104]
	str r12, [r4, #108]
	str r12, [r4, #112]
	str r12, [r4, #116]
	str r12, [r4, #120]
	str r12, [r4, #124]
	str r12, [r4, #128]
	str r12, [r4, #132]
	str r12, [r4, #136]
	str r12, [r4, #140]
	str r12, [r4, #144]
	str r12, [r4, #148]
	str r12, [r4, #152]
	str r12, [r4, #156]
	str r12, [r4, #160]
	str r12, [r4, #164]
	str r12, [r4, #168]
	str r12, [r4, #172]
	str r12, [r4, #176]
	str r12, [r4, #180]
	str r12, [r4, #184]
	str r12, [r4, #188]
	str r12, [r4, #192]
	str r12, [r4, #196]
	mov r9, r5
	mov r10, r7
	mov r11, r4
21:
	ldr r0, [r9, #0]
	ldr r1, [r11, #0]
	eor r1, r1, r0
	str r1, [r11, #0]
	ldr r0, [r9, #4]
	ldr r1, [r11, #4]
	eor r1, r1, r0
	str r1, [r11, #4]
	add r9, r9, #8
	add r11, r11, #8
	sub r10, r10, #8
	sub r0, r11, r4
	cmp r0, #136
	beq 22f
	b 23f
22:
	mov r0, r4
	add r1, r4, #200
	bl {vg_keccak_f1600}
	mov r11, r4
23:
	cmp r10, #0
	bne 21b
	ldrb r0, [r11, #0]
	eor r0, r0, #31
	strb r0, [r11, #0]
	ldrb r0, [r4, #135]
	eor r0, r0, #128
	strb r0, [r4, #135]
	mvn r3, #0
	subs r2, r7, #136
	adc r3, r3, #0
	cmp r3, #0
	beq 24f
	mov r0, r4
	add r1, r4, #200
	bl {vg_keccak_f1600_rate_out4}
	b 25f
24:
	mov r0, r4
	add r1, r4, #200
	bl {vg_keccak_f1600}
25:
	ldr r12, [r4, #0]
	str r12, [r5, #64]
	ldr r12, [r4, #4]
	str r12, [r5, #68]
	ldr r12, [r4, #8]
	str r12, [r5, #72]
	ldr r12, [r4, #12]
	str r12, [r5, #76]
	ldr r12, [r4, #16]
	str r12, [r5, #80]
	ldr r12, [r4, #20]
	str r12, [r5, #84]
	ldr r12, [r4, #24]
	str r12, [r5, #88]
	ldr r12, [r4, #28]
	str r12, [r5, #92]
	add r5, r5, r6
	subs r8, r8, #1
	bne 20b
	ldr r5, [r4, #712]
	ldr r6, [r4, #716]
	ldr r7, [r4, #720]
	ldr r8, [r4, #724]
	ldr r9, [r4, #728]
	ldr r10, [r4, #732]
	ldr r11, [r4, #736]
	ldr lr, [r4, #740]
	bx lr
	.p2align 6
