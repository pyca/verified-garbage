// The functions of `src/internal/vg_slhdsa_shake_thash4_n16.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_thash4_n16:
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
	sub r2, r7, #64
	mvn r3, #0
	subs r2, r2, #72
	adc r3, r3, #0
	cmp r3, #0
	bne 21f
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
23:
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
	beq 24f
	b 25f
24:
	mov r0, r4
	add r1, r4, #200
	bl {vg_keccak_f1600}
	mov r11, r4
25:
	cmp r10, #0
	bne 23b
	ldrb r0, [r11, #0]
	eor r0, r0, #31
	strb r0, [r11, #0]
	ldrb r0, [r4, #135]
	eor r0, r0, #128
	strb r0, [r4, #135]
	mov r0, r4
	add r1, r4, #200
	bl {vg_keccak_f1600}
	ldr r12, [r4, #0]
	str r12, [r5, #48]
	ldr r12, [r4, #4]
	str r12, [r5, #52]
	ldr r12, [r4, #8]
	str r12, [r5, #56]
	ldr r12, [r4, #12]
	str r12, [r5, #60]
	add r5, r5, r6
	subs r8, r8, #1
	b 22f
21:
	movw r0, #65535
	movw r1, #255
	movt r1, #255
	movw r9, #3855
	movt r9, #3855
	movw r10, #13107
	movt r10, #13107
	movw r11, #21845
	movt r11, #21845
	mov r12, #0
	str r12, [r4, #264]
	str r12, [r4, #268]
	str r12, [r4, #272]
	str r12, [r4, #276]
	str r12, [r4, #280]
	str r12, [r4, #284]
	str r12, [r4, #288]
	str r12, [r4, #292]
	str r12, [r4, #296]
	str r12, [r4, #300]
	str r12, [r4, #304]
	str r12, [r4, #308]
	str r12, [r4, #312]
	str r12, [r4, #316]
	str r12, [r4, #320]
	str r12, [r4, #324]
	str r12, [r4, #328]
	str r12, [r4, #332]
	str r12, [r4, #336]
	str r12, [r4, #340]
	str r12, [r4, #344]
	str r12, [r4, #348]
	str r12, [r4, #352]
	str r12, [r4, #356]
	str r12, [r4, #360]
	str r12, [r4, #364]
	str r12, [r4, #368]
	str r12, [r4, #372]
	str r12, [r4, #376]
	str r12, [r4, #380]
	str r12, [r4, #384]
	str r12, [r4, #388]
	str r12, [r4, #392]
	str r12, [r4, #396]
	add lr, r4, #200
26:
	ldr r2, [r5, #0]
	ldr r3, [r5, #4]
	eor r12, r3, r2, lsr #16
	and r12, r12, r0
	eor r3, r3, r12
	eor r2, r2, r12, ror #16
	eor r12, r3, r2, lsr #8
	and r12, r12, r1
	eor r3, r3, r12
	eor r2, r2, r12, ror #24
	eor r12, r3, r2, lsr #4
	and r12, r12, r9
	eor r3, r3, r12
	eor r2, r2, r12, ror #28
	eor r12, r3, r2, lsr #2
	and r12, r12, r10
	eor r3, r3, r12
	eor r2, r2, r12, ror #30
	eor r12, r3, r2, lsr #1
	and r12, r12, r11
	eor r3, r3, r12
	eor r2, r2, r12, ror #31
	str r2, [lr, #0]
	str r3, [lr, #4]
	add r5, r5, #8
	add lr, lr, #8
	subs r7, r7, #8
	bne 26b
	sub r7, lr, r4
	sub r7, r7, #200
	sub r5, r5, r7
	mov r12, #7
	str r12, [lr, #0]
	mov r12, #3
	str r12, [lr, #4]
	ldr r12, [r4, #208]
	ror r12, r12, #22
	str r12, [r4, #208]
	ldr r12, [r4, #212]
	ror r12, r12, #22
	str r12, [r4, #212]
	ldr r12, [r4, #216]
	ror r12, r12, #12
	str r12, [r4, #216]
	ldr r12, [r4, #220]
	ror r12, r12, #11
	str r12, [r4, #220]
	ldr r12, [r4, #224]
	ror r12, r12, #16
	str r12, [r4, #224]
	ldr r12, [r4, #228]
	ror r12, r12, #15
	str r12, [r4, #228]
	ldr r12, [r4, #232]
	ror r12, r12, #30
	str r12, [r4, #232]
	ldr r12, [r4, #236]
	ror r12, r12, #29
	str r12, [r4, #236]
	ldr r12, [r4, #240]
	ror r12, r12, #19
	str r12, [r4, #240]
	ldr r12, [r4, #244]
	ror r12, r12, #19
	str r12, [r4, #244]
	ldr r12, [r4, #248]
	ror r12, r12, #1
	str r12, [r4, #248]
	ldr r12, [r4, #256]
	ror r12, r12, #3
	str r12, [r4, #256]
	ldr r12, [r4, #260]
	ror r12, r12, #2
	str r12, [r4, #260]
	ldr r12, [r4, #264]
	ror r12, r12, #23
	str r12, [r4, #264]
	ldr r12, [r4, #268]
	ror r12, r12, #22
	str r12, [r4, #268]
	cmp r7, #64
	bne 27f
	b 28f
27:
	ldr r12, [r4, #272]
	ror r12, r12, #21
	str r12, [r4, #272]
	ldr r12, [r4, #276]
	ror r12, r12, #20
	str r12, [r4, #276]
	cmp r7, #72
	bne 29f
	b 210f
29:
	ldr r12, [r4, #280]
	ror r12, r12, #1
	str r12, [r4, #280]
	cmp r7, #80
	bne 211f
	b 212f
211:
	ldr r12, [r4, #288]
	ror r12, r12, #25
	str r12, [r4, #288]
	ldr r12, [r4, #292]
	ror r12, r12, #25
	str r12, [r4, #292]
	cmp r7, #88
	bne 213f
	b 214f
213:
	ldr r12, [r4, #296]
	ror r12, r12, #18
	str r12, [r4, #296]
	ldr r12, [r4, #300]
	ror r12, r12, #17
	str r12, [r4, #300]
	cmp r7, #96
	bne 215f
	b 216f
215:
	ldr r12, [r4, #304]
	ror r12, r12, #27
	str r12, [r4, #304]
	ldr r12, [r4, #308]
	ror r12, r12, #26
	str r12, [r4, #308]
	cmp r7, #104
	bne 217f
	b 218f
217:
	ldr r12, [r4, #312]
	ror r12, r12, #10
	str r12, [r4, #312]
	ldr r12, [r4, #316]
	ror r12, r12, #10
	str r12, [r4, #316]
	cmp r7, #112
	bne 219f
	b 220f
219:
	ldr r12, [r4, #320]
	ror r12, r12, #4
	str r12, [r4, #320]
	ldr r12, [r4, #324]
	ror r12, r12, #4
	str r12, [r4, #324]
	cmp r7, #120
	bne 221f
	b 222f
221:
	ldr r12, [r4, #328]
	ror r12, r12, #19
	str r12, [r4, #328]
	ldr r12, [r4, #332]
	ror r12, r12, #19
	str r12, [r4, #332]
222:
220:
218:
216:
214:
212:
210:
28:
	ldr r12, [r4, #332]
	eor r12, r12, #4096
	str r12, [r4, #332]
	mov r0, r4
	add r1, r4, #200
	bl {vg_keccak_f1600_rounds_out2}
	ldr r12, [r4, #0]
	str r12, [r5, #48]
	ldr r12, [r4, #4]
	str r12, [r5, #52]
	ldr r12, [r4, #8]
	str r12, [r5, #56]
	ldr r12, [r4, #12]
	str r12, [r5, #60]
	add r5, r5, r6
	subs r8, r8, #1
22:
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
