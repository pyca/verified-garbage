// The functions of `src/sm4_cbc.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_cbc_encrypt_chained:
	sub sp, sp, #1520
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #4]
	add lr, sp, #8
	str lr, [r12, #0]
	ldr lr, [sp, #4]
	ldr r12, [sp, #0]
	str r4, [r12, #1456]
	str r5, [r12, #1460]
	str r6, [r12, #1464]
	str r7, [r12, #1468]
	str r8, [r12, #1472]
	str r9, [r12, #1476]
	str r10, [r12, #1480]
	str r11, [r12, #1484]
	str lr, [r12, #1488]
	mov r8, r12
	mov r4, r0
	mov r5, r1
	mov r6, r2
	mov r7, r3
	mov r0, r4
	mov r1, #0
	mov r2, r8
	mov r3, #182
	bl {vg_sm4_prepare_keys}
	ldr r9, [r5, #0]
	str r9, [r8, #1492]
	ldr r9, [r5, #4]
	str r9, [r8, #1496]
	ldr r9, [r5, #8]
	str r9, [r8, #1500]
	ldr r9, [r5, #12]
	str r9, [r8, #1504]
	cmp r7, #0
	beq 20f
21:
	mov r11, #1
	ldr r9, [r8, #1492]
	str r9, [r8, #256]
	ldr r9, [r8, #1496]
	str r9, [r8, #260]
	ldr r9, [r8, #1500]
	str r9, [r8, #264]
	ldr r9, [r8, #1504]
	str r9, [r8, #268]
	ldr r9, [r8, #256]
	ldr r10, [r6, #0]
	eor r9, r9, r10
	str r9, [r8, #256]
	ldr r9, [r8, #260]
	ldr r10, [r6, #4]
	eor r9, r9, r10
	str r9, [r8, #260]
	ldr r9, [r8, #264]
	ldr r10, [r6, #8]
	eor r9, r9, r10
	str r9, [r8, #264]
	ldr r9, [r8, #268]
	ldr r10, [r6, #12]
	eor r9, r9, r10
	str r9, [r8, #268]
	mov r0, r8
	mov r1, #182
	str r4, [r0, #1408]
	str r5, [r0, #1412]
	str r6, [r0, #1416]
	str r7, [r0, #1420]
	str r8, [r0, #1424]
	str r9, [r0, #1428]
	str r10, [r0, #1432]
	str r11, [r0, #1436]
	str lr, [r0, #1440]
	mov r8, r0
	bl {vg_sm4_crypt8}
	mov r12, r8
	ldr r4, [r12, #1408]
	ldr r5, [r12, #1412]
	ldr r6, [r12, #1416]
	ldr r7, [r12, #1420]
	ldr r8, [r12, #1424]
	ldr r9, [r12, #1428]
	ldr r10, [r12, #1432]
	ldr r11, [r12, #1436]
	ldr lr, [r12, #1440]
	ldr r9, [r8, #256]
	str r9, [r6, #0]
	ldr r9, [r8, #260]
	str r9, [r6, #4]
	ldr r9, [r8, #264]
	str r9, [r6, #8]
	ldr r9, [r8, #268]
	str r9, [r6, #12]
	ldr r9, [r8, #256]
	str r9, [r8, #1492]
	ldr r9, [r8, #260]
	str r9, [r8, #1496]
	ldr r9, [r8, #264]
	str r9, [r8, #1500]
	ldr r9, [r8, #268]
	str r9, [r8, #1504]
	add r6, r6, #16
	subs r7, r7, r11
	bne 21b
20:
	ldr r9, [r8, #1492]
	str r9, [r5, #0]
	ldr r9, [r8, #1496]
	str r9, [r5, #4]
	ldr r9, [r8, #1500]
	str r9, [r5, #8]
	ldr r9, [r8, #1504]
	str r9, [r5, #12]
	mov r12, r8
	ldr r4, [r12, #1456]
	ldr r5, [r12, #1460]
	ldr r6, [r12, #1464]
	ldr r7, [r12, #1468]
	ldr r8, [r12, #1472]
	ldr r9, [r12, #1476]
	ldr r10, [r12, #1480]
	ldr r11, [r12, #1484]
	ldr lr, [r12, #1488]
	add sp, sp, #1520
	sub sp, sp, #1520
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #47
22:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 22b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #1520
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_sm4_cbc_decrypt_chained:
	sub sp, sp, #1520
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #4]
	add lr, sp, #8
	str lr, [r12, #0]
	ldr lr, [sp, #4]
	ldr r12, [sp, #0]
	str r4, [r12, #1456]
	str r5, [r12, #1460]
	str r6, [r12, #1464]
	str r7, [r12, #1468]
	str r8, [r12, #1472]
	str r9, [r12, #1476]
	str r10, [r12, #1480]
	str r11, [r12, #1484]
	str lr, [r12, #1488]
	mov r8, r12
	mov r4, r0
	mov r5, r1
	mov r6, r2
	mov r7, r3
	mov r0, r4
	mov r1, #1
	mov r2, r8
	mov r3, #182
	bl {vg_sm4_prepare_keys}
	ldr r9, [r5, #0]
	str r9, [r8, #1492]
	ldr r9, [r5, #4]
	str r9, [r8, #1496]
	ldr r9, [r5, #8]
	str r9, [r8, #1500]
	ldr r9, [r5, #12]
	str r9, [r8, #1504]
	cmp r7, #0
	beq 20f
21:
	lsr r10, r7, #3
	cmp r10, #0
	bne 22f
	mov r11, r7
	b 23f
22:
	mov r11, #8
23:
	ldr r9, [r6, #0]
	str r9, [r8, #256]
	ldr r9, [r6, #4]
	str r9, [r8, #260]
	ldr r9, [r6, #8]
	str r9, [r8, #264]
	ldr r9, [r6, #12]
	str r9, [r8, #268]
	cmp r11, #1
	beq 24f
	ldr r9, [r6, #16]
	str r9, [r8, #272]
	ldr r9, [r6, #20]
	str r9, [r8, #276]
	ldr r9, [r6, #24]
	str r9, [r8, #280]
	ldr r9, [r6, #28]
	str r9, [r8, #284]
	cmp r11, #2
	beq 26f
	ldr r9, [r6, #32]
	str r9, [r8, #288]
	ldr r9, [r6, #36]
	str r9, [r8, #292]
	ldr r9, [r6, #40]
	str r9, [r8, #296]
	ldr r9, [r6, #44]
	str r9, [r8, #300]
	cmp r11, #3
	beq 28f
	ldr r9, [r6, #48]
	str r9, [r8, #304]
	ldr r9, [r6, #52]
	str r9, [r8, #308]
	ldr r9, [r6, #56]
	str r9, [r8, #312]
	ldr r9, [r6, #60]
	str r9, [r8, #316]
	cmp r11, #4
	beq 210f
	ldr r9, [r6, #64]
	str r9, [r8, #320]
	ldr r9, [r6, #68]
	str r9, [r8, #324]
	ldr r9, [r6, #72]
	str r9, [r8, #328]
	ldr r9, [r6, #76]
	str r9, [r8, #332]
	cmp r11, #5
	beq 212f
	ldr r9, [r6, #80]
	str r9, [r8, #336]
	ldr r9, [r6, #84]
	str r9, [r8, #340]
	ldr r9, [r6, #88]
	str r9, [r8, #344]
	ldr r9, [r6, #92]
	str r9, [r8, #348]
	cmp r11, #6
	beq 214f
	ldr r9, [r6, #96]
	str r9, [r8, #352]
	ldr r9, [r6, #100]
	str r9, [r8, #356]
	ldr r9, [r6, #104]
	str r9, [r8, #360]
	ldr r9, [r6, #108]
	str r9, [r8, #364]
	cmp r11, #7
	beq 216f
	ldr r9, [r6, #112]
	str r9, [r8, #368]
	ldr r9, [r6, #116]
	str r9, [r8, #372]
	ldr r9, [r6, #120]
	str r9, [r8, #376]
	ldr r9, [r6, #124]
	str r9, [r8, #380]
	cmp r11, #8
	beq 218f
	b 219f
218:
	ldr r9, [r6, #112]
	str r9, [r5, #0]
	ldr r9, [r6, #116]
	str r9, [r5, #4]
	ldr r9, [r6, #120]
	str r9, [r5, #8]
	ldr r9, [r6, #124]
	str r9, [r5, #12]
219:
	b 217f
216:
	ldr r9, [r6, #96]
	str r9, [r5, #0]
	ldr r9, [r6, #100]
	str r9, [r5, #4]
	ldr r9, [r6, #104]
	str r9, [r5, #8]
	ldr r9, [r6, #108]
	str r9, [r5, #12]
217:
	b 215f
214:
	ldr r9, [r6, #80]
	str r9, [r5, #0]
	ldr r9, [r6, #84]
	str r9, [r5, #4]
	ldr r9, [r6, #88]
	str r9, [r5, #8]
	ldr r9, [r6, #92]
	str r9, [r5, #12]
215:
	b 213f
212:
	ldr r9, [r6, #64]
	str r9, [r5, #0]
	ldr r9, [r6, #68]
	str r9, [r5, #4]
	ldr r9, [r6, #72]
	str r9, [r5, #8]
	ldr r9, [r6, #76]
	str r9, [r5, #12]
213:
	b 211f
210:
	ldr r9, [r6, #48]
	str r9, [r5, #0]
	ldr r9, [r6, #52]
	str r9, [r5, #4]
	ldr r9, [r6, #56]
	str r9, [r5, #8]
	ldr r9, [r6, #60]
	str r9, [r5, #12]
211:
	b 29f
28:
	ldr r9, [r6, #32]
	str r9, [r5, #0]
	ldr r9, [r6, #36]
	str r9, [r5, #4]
	ldr r9, [r6, #40]
	str r9, [r5, #8]
	ldr r9, [r6, #44]
	str r9, [r5, #12]
29:
	b 27f
26:
	ldr r9, [r6, #16]
	str r9, [r5, #0]
	ldr r9, [r6, #20]
	str r9, [r5, #4]
	ldr r9, [r6, #24]
	str r9, [r5, #8]
	ldr r9, [r6, #28]
	str r9, [r5, #12]
27:
	b 25f
24:
	ldr r9, [r6, #0]
	str r9, [r5, #0]
	ldr r9, [r6, #4]
	str r9, [r5, #4]
	ldr r9, [r6, #8]
	str r9, [r5, #8]
	ldr r9, [r6, #12]
	str r9, [r5, #12]
25:
	mov r0, r8
	mov r1, #182
	str r4, [r0, #1408]
	str r5, [r0, #1412]
	str r6, [r0, #1416]
	str r7, [r0, #1420]
	str r8, [r0, #1424]
	str r9, [r0, #1428]
	str r10, [r0, #1432]
	str r11, [r0, #1436]
	str lr, [r0, #1440]
	mov r8, r0
	bl {vg_sm4_crypt8}
	mov r12, r8
	ldr r4, [r12, #1408]
	ldr r5, [r12, #1412]
	ldr r6, [r12, #1416]
	ldr r7, [r12, #1420]
	ldr r8, [r12, #1424]
	ldr r9, [r12, #1428]
	ldr r10, [r12, #1432]
	ldr r11, [r12, #1436]
	ldr lr, [r12, #1440]
	cmp r11, #1
	beq 220f
	cmp r11, #2
	beq 222f
	cmp r11, #3
	beq 224f
	cmp r11, #4
	beq 226f
	cmp r11, #5
	beq 228f
	cmp r11, #6
	beq 230f
	cmp r11, #7
	beq 232f
	cmp r11, #8
	beq 234f
	b 235f
234:
	ldr r9, [r8, #368]
	str r9, [r6, #112]
	ldr r9, [r8, #372]
	str r9, [r6, #116]
	ldr r9, [r8, #376]
	str r9, [r6, #120]
	ldr r9, [r8, #380]
	str r9, [r6, #124]
	ldr r9, [r6, #112]
	ldr r10, [r6, #96]
	eor r9, r9, r10
	str r9, [r6, #112]
	ldr r9, [r6, #116]
	ldr r10, [r6, #100]
	eor r9, r9, r10
	str r9, [r6, #116]
	ldr r9, [r6, #120]
	ldr r10, [r6, #104]
	eor r9, r9, r10
	str r9, [r6, #120]
	ldr r9, [r6, #124]
	ldr r10, [r6, #108]
	eor r9, r9, r10
	str r9, [r6, #124]
	ldr r9, [r8, #352]
	str r9, [r6, #96]
	ldr r9, [r8, #356]
	str r9, [r6, #100]
	ldr r9, [r8, #360]
	str r9, [r6, #104]
	ldr r9, [r8, #364]
	str r9, [r6, #108]
	ldr r9, [r6, #96]
	ldr r10, [r6, #80]
	eor r9, r9, r10
	str r9, [r6, #96]
	ldr r9, [r6, #100]
	ldr r10, [r6, #84]
	eor r9, r9, r10
	str r9, [r6, #100]
	ldr r9, [r6, #104]
	ldr r10, [r6, #88]
	eor r9, r9, r10
	str r9, [r6, #104]
	ldr r9, [r6, #108]
	ldr r10, [r6, #92]
	eor r9, r9, r10
	str r9, [r6, #108]
	ldr r9, [r8, #336]
	str r9, [r6, #80]
	ldr r9, [r8, #340]
	str r9, [r6, #84]
	ldr r9, [r8, #344]
	str r9, [r6, #88]
	ldr r9, [r8, #348]
	str r9, [r6, #92]
	ldr r9, [r6, #80]
	ldr r10, [r6, #64]
	eor r9, r9, r10
	str r9, [r6, #80]
	ldr r9, [r6, #84]
	ldr r10, [r6, #68]
	eor r9, r9, r10
	str r9, [r6, #84]
	ldr r9, [r6, #88]
	ldr r10, [r6, #72]
	eor r9, r9, r10
	str r9, [r6, #88]
	ldr r9, [r6, #92]
	ldr r10, [r6, #76]
	eor r9, r9, r10
	str r9, [r6, #92]
	ldr r9, [r8, #320]
	str r9, [r6, #64]
	ldr r9, [r8, #324]
	str r9, [r6, #68]
	ldr r9, [r8, #328]
	str r9, [r6, #72]
	ldr r9, [r8, #332]
	str r9, [r6, #76]
	ldr r9, [r6, #64]
	ldr r10, [r6, #48]
	eor r9, r9, r10
	str r9, [r6, #64]
	ldr r9, [r6, #68]
	ldr r10, [r6, #52]
	eor r9, r9, r10
	str r9, [r6, #68]
	ldr r9, [r6, #72]
	ldr r10, [r6, #56]
	eor r9, r9, r10
	str r9, [r6, #72]
	ldr r9, [r6, #76]
	ldr r10, [r6, #60]
	eor r9, r9, r10
	str r9, [r6, #76]
	ldr r9, [r8, #304]
	str r9, [r6, #48]
	ldr r9, [r8, #308]
	str r9, [r6, #52]
	ldr r9, [r8, #312]
	str r9, [r6, #56]
	ldr r9, [r8, #316]
	str r9, [r6, #60]
	ldr r9, [r6, #48]
	ldr r10, [r6, #32]
	eor r9, r9, r10
	str r9, [r6, #48]
	ldr r9, [r6, #52]
	ldr r10, [r6, #36]
	eor r9, r9, r10
	str r9, [r6, #52]
	ldr r9, [r6, #56]
	ldr r10, [r6, #40]
	eor r9, r9, r10
	str r9, [r6, #56]
	ldr r9, [r6, #60]
	ldr r10, [r6, #44]
	eor r9, r9, r10
	str r9, [r6, #60]
	ldr r9, [r8, #288]
	str r9, [r6, #32]
	ldr r9, [r8, #292]
	str r9, [r6, #36]
	ldr r9, [r8, #296]
	str r9, [r6, #40]
	ldr r9, [r8, #300]
	str r9, [r6, #44]
	ldr r9, [r6, #32]
	ldr r10, [r6, #16]
	eor r9, r9, r10
	str r9, [r6, #32]
	ldr r9, [r6, #36]
	ldr r10, [r6, #20]
	eor r9, r9, r10
	str r9, [r6, #36]
	ldr r9, [r6, #40]
	ldr r10, [r6, #24]
	eor r9, r9, r10
	str r9, [r6, #40]
	ldr r9, [r6, #44]
	ldr r10, [r6, #28]
	eor r9, r9, r10
	str r9, [r6, #44]
	ldr r9, [r8, #272]
	str r9, [r6, #16]
	ldr r9, [r8, #276]
	str r9, [r6, #20]
	ldr r9, [r8, #280]
	str r9, [r6, #24]
	ldr r9, [r8, #284]
	str r9, [r6, #28]
	ldr r9, [r6, #16]
	ldr r10, [r6, #0]
	eor r9, r9, r10
	str r9, [r6, #16]
	ldr r9, [r6, #20]
	ldr r10, [r6, #4]
	eor r9, r9, r10
	str r9, [r6, #20]
	ldr r9, [r6, #24]
	ldr r10, [r6, #8]
	eor r9, r9, r10
	str r9, [r6, #24]
	ldr r9, [r6, #28]
	ldr r10, [r6, #12]
	eor r9, r9, r10
	str r9, [r6, #28]
	ldr r9, [r8, #256]
	str r9, [r6, #0]
	ldr r9, [r8, #260]
	str r9, [r6, #4]
	ldr r9, [r8, #264]
	str r9, [r6, #8]
	ldr r9, [r8, #268]
	str r9, [r6, #12]
	ldr r9, [r6, #0]
	ldr r10, [r8, #1492]
	eor r9, r9, r10
	str r9, [r6, #0]
	ldr r9, [r6, #4]
	ldr r10, [r8, #1496]
	eor r9, r9, r10
	str r9, [r6, #4]
	ldr r9, [r6, #8]
	ldr r10, [r8, #1500]
	eor r9, r9, r10
	str r9, [r6, #8]
	ldr r9, [r6, #12]
	ldr r10, [r8, #1504]
	eor r9, r9, r10
	str r9, [r6, #12]
235:
	b 233f
232:
	ldr r9, [r8, #352]
	str r9, [r6, #96]
	ldr r9, [r8, #356]
	str r9, [r6, #100]
	ldr r9, [r8, #360]
	str r9, [r6, #104]
	ldr r9, [r8, #364]
	str r9, [r6, #108]
	ldr r9, [r6, #96]
	ldr r10, [r6, #80]
	eor r9, r9, r10
	str r9, [r6, #96]
	ldr r9, [r6, #100]
	ldr r10, [r6, #84]
	eor r9, r9, r10
	str r9, [r6, #100]
	ldr r9, [r6, #104]
	ldr r10, [r6, #88]
	eor r9, r9, r10
	str r9, [r6, #104]
	ldr r9, [r6, #108]
	ldr r10, [r6, #92]
	eor r9, r9, r10
	str r9, [r6, #108]
	ldr r9, [r8, #336]
	str r9, [r6, #80]
	ldr r9, [r8, #340]
	str r9, [r6, #84]
	ldr r9, [r8, #344]
	str r9, [r6, #88]
	ldr r9, [r8, #348]
	str r9, [r6, #92]
	ldr r9, [r6, #80]
	ldr r10, [r6, #64]
	eor r9, r9, r10
	str r9, [r6, #80]
	ldr r9, [r6, #84]
	ldr r10, [r6, #68]
	eor r9, r9, r10
	str r9, [r6, #84]
	ldr r9, [r6, #88]
	ldr r10, [r6, #72]
	eor r9, r9, r10
	str r9, [r6, #88]
	ldr r9, [r6, #92]
	ldr r10, [r6, #76]
	eor r9, r9, r10
	str r9, [r6, #92]
	ldr r9, [r8, #320]
	str r9, [r6, #64]
	ldr r9, [r8, #324]
	str r9, [r6, #68]
	ldr r9, [r8, #328]
	str r9, [r6, #72]
	ldr r9, [r8, #332]
	str r9, [r6, #76]
	ldr r9, [r6, #64]
	ldr r10, [r6, #48]
	eor r9, r9, r10
	str r9, [r6, #64]
	ldr r9, [r6, #68]
	ldr r10, [r6, #52]
	eor r9, r9, r10
	str r9, [r6, #68]
	ldr r9, [r6, #72]
	ldr r10, [r6, #56]
	eor r9, r9, r10
	str r9, [r6, #72]
	ldr r9, [r6, #76]
	ldr r10, [r6, #60]
	eor r9, r9, r10
	str r9, [r6, #76]
	ldr r9, [r8, #304]
	str r9, [r6, #48]
	ldr r9, [r8, #308]
	str r9, [r6, #52]
	ldr r9, [r8, #312]
	str r9, [r6, #56]
	ldr r9, [r8, #316]
	str r9, [r6, #60]
	ldr r9, [r6, #48]
	ldr r10, [r6, #32]
	eor r9, r9, r10
	str r9, [r6, #48]
	ldr r9, [r6, #52]
	ldr r10, [r6, #36]
	eor r9, r9, r10
	str r9, [r6, #52]
	ldr r9, [r6, #56]
	ldr r10, [r6, #40]
	eor r9, r9, r10
	str r9, [r6, #56]
	ldr r9, [r6, #60]
	ldr r10, [r6, #44]
	eor r9, r9, r10
	str r9, [r6, #60]
	ldr r9, [r8, #288]
	str r9, [r6, #32]
	ldr r9, [r8, #292]
	str r9, [r6, #36]
	ldr r9, [r8, #296]
	str r9, [r6, #40]
	ldr r9, [r8, #300]
	str r9, [r6, #44]
	ldr r9, [r6, #32]
	ldr r10, [r6, #16]
	eor r9, r9, r10
	str r9, [r6, #32]
	ldr r9, [r6, #36]
	ldr r10, [r6, #20]
	eor r9, r9, r10
	str r9, [r6, #36]
	ldr r9, [r6, #40]
	ldr r10, [r6, #24]
	eor r9, r9, r10
	str r9, [r6, #40]
	ldr r9, [r6, #44]
	ldr r10, [r6, #28]
	eor r9, r9, r10
	str r9, [r6, #44]
	ldr r9, [r8, #272]
	str r9, [r6, #16]
	ldr r9, [r8, #276]
	str r9, [r6, #20]
	ldr r9, [r8, #280]
	str r9, [r6, #24]
	ldr r9, [r8, #284]
	str r9, [r6, #28]
	ldr r9, [r6, #16]
	ldr r10, [r6, #0]
	eor r9, r9, r10
	str r9, [r6, #16]
	ldr r9, [r6, #20]
	ldr r10, [r6, #4]
	eor r9, r9, r10
	str r9, [r6, #20]
	ldr r9, [r6, #24]
	ldr r10, [r6, #8]
	eor r9, r9, r10
	str r9, [r6, #24]
	ldr r9, [r6, #28]
	ldr r10, [r6, #12]
	eor r9, r9, r10
	str r9, [r6, #28]
	ldr r9, [r8, #256]
	str r9, [r6, #0]
	ldr r9, [r8, #260]
	str r9, [r6, #4]
	ldr r9, [r8, #264]
	str r9, [r6, #8]
	ldr r9, [r8, #268]
	str r9, [r6, #12]
	ldr r9, [r6, #0]
	ldr r10, [r8, #1492]
	eor r9, r9, r10
	str r9, [r6, #0]
	ldr r9, [r6, #4]
	ldr r10, [r8, #1496]
	eor r9, r9, r10
	str r9, [r6, #4]
	ldr r9, [r6, #8]
	ldr r10, [r8, #1500]
	eor r9, r9, r10
	str r9, [r6, #8]
	ldr r9, [r6, #12]
	ldr r10, [r8, #1504]
	eor r9, r9, r10
	str r9, [r6, #12]
233:
	b 231f
230:
	ldr r9, [r8, #336]
	str r9, [r6, #80]
	ldr r9, [r8, #340]
	str r9, [r6, #84]
	ldr r9, [r8, #344]
	str r9, [r6, #88]
	ldr r9, [r8, #348]
	str r9, [r6, #92]
	ldr r9, [r6, #80]
	ldr r10, [r6, #64]
	eor r9, r9, r10
	str r9, [r6, #80]
	ldr r9, [r6, #84]
	ldr r10, [r6, #68]
	eor r9, r9, r10
	str r9, [r6, #84]
	ldr r9, [r6, #88]
	ldr r10, [r6, #72]
	eor r9, r9, r10
	str r9, [r6, #88]
	ldr r9, [r6, #92]
	ldr r10, [r6, #76]
	eor r9, r9, r10
	str r9, [r6, #92]
	ldr r9, [r8, #320]
	str r9, [r6, #64]
	ldr r9, [r8, #324]
	str r9, [r6, #68]
	ldr r9, [r8, #328]
	str r9, [r6, #72]
	ldr r9, [r8, #332]
	str r9, [r6, #76]
	ldr r9, [r6, #64]
	ldr r10, [r6, #48]
	eor r9, r9, r10
	str r9, [r6, #64]
	ldr r9, [r6, #68]
	ldr r10, [r6, #52]
	eor r9, r9, r10
	str r9, [r6, #68]
	ldr r9, [r6, #72]
	ldr r10, [r6, #56]
	eor r9, r9, r10
	str r9, [r6, #72]
	ldr r9, [r6, #76]
	ldr r10, [r6, #60]
	eor r9, r9, r10
	str r9, [r6, #76]
	ldr r9, [r8, #304]
	str r9, [r6, #48]
	ldr r9, [r8, #308]
	str r9, [r6, #52]
	ldr r9, [r8, #312]
	str r9, [r6, #56]
	ldr r9, [r8, #316]
	str r9, [r6, #60]
	ldr r9, [r6, #48]
	ldr r10, [r6, #32]
	eor r9, r9, r10
	str r9, [r6, #48]
	ldr r9, [r6, #52]
	ldr r10, [r6, #36]
	eor r9, r9, r10
	str r9, [r6, #52]
	ldr r9, [r6, #56]
	ldr r10, [r6, #40]
	eor r9, r9, r10
	str r9, [r6, #56]
	ldr r9, [r6, #60]
	ldr r10, [r6, #44]
	eor r9, r9, r10
	str r9, [r6, #60]
	ldr r9, [r8, #288]
	str r9, [r6, #32]
	ldr r9, [r8, #292]
	str r9, [r6, #36]
	ldr r9, [r8, #296]
	str r9, [r6, #40]
	ldr r9, [r8, #300]
	str r9, [r6, #44]
	ldr r9, [r6, #32]
	ldr r10, [r6, #16]
	eor r9, r9, r10
	str r9, [r6, #32]
	ldr r9, [r6, #36]
	ldr r10, [r6, #20]
	eor r9, r9, r10
	str r9, [r6, #36]
	ldr r9, [r6, #40]
	ldr r10, [r6, #24]
	eor r9, r9, r10
	str r9, [r6, #40]
	ldr r9, [r6, #44]
	ldr r10, [r6, #28]
	eor r9, r9, r10
	str r9, [r6, #44]
	ldr r9, [r8, #272]
	str r9, [r6, #16]
	ldr r9, [r8, #276]
	str r9, [r6, #20]
	ldr r9, [r8, #280]
	str r9, [r6, #24]
	ldr r9, [r8, #284]
	str r9, [r6, #28]
	ldr r9, [r6, #16]
	ldr r10, [r6, #0]
	eor r9, r9, r10
	str r9, [r6, #16]
	ldr r9, [r6, #20]
	ldr r10, [r6, #4]
	eor r9, r9, r10
	str r9, [r6, #20]
	ldr r9, [r6, #24]
	ldr r10, [r6, #8]
	eor r9, r9, r10
	str r9, [r6, #24]
	ldr r9, [r6, #28]
	ldr r10, [r6, #12]
	eor r9, r9, r10
	str r9, [r6, #28]
	ldr r9, [r8, #256]
	str r9, [r6, #0]
	ldr r9, [r8, #260]
	str r9, [r6, #4]
	ldr r9, [r8, #264]
	str r9, [r6, #8]
	ldr r9, [r8, #268]
	str r9, [r6, #12]
	ldr r9, [r6, #0]
	ldr r10, [r8, #1492]
	eor r9, r9, r10
	str r9, [r6, #0]
	ldr r9, [r6, #4]
	ldr r10, [r8, #1496]
	eor r9, r9, r10
	str r9, [r6, #4]
	ldr r9, [r6, #8]
	ldr r10, [r8, #1500]
	eor r9, r9, r10
	str r9, [r6, #8]
	ldr r9, [r6, #12]
	ldr r10, [r8, #1504]
	eor r9, r9, r10
	str r9, [r6, #12]
231:
	b 229f
228:
	ldr r9, [r8, #320]
	str r9, [r6, #64]
	ldr r9, [r8, #324]
	str r9, [r6, #68]
	ldr r9, [r8, #328]
	str r9, [r6, #72]
	ldr r9, [r8, #332]
	str r9, [r6, #76]
	ldr r9, [r6, #64]
	ldr r10, [r6, #48]
	eor r9, r9, r10
	str r9, [r6, #64]
	ldr r9, [r6, #68]
	ldr r10, [r6, #52]
	eor r9, r9, r10
	str r9, [r6, #68]
	ldr r9, [r6, #72]
	ldr r10, [r6, #56]
	eor r9, r9, r10
	str r9, [r6, #72]
	ldr r9, [r6, #76]
	ldr r10, [r6, #60]
	eor r9, r9, r10
	str r9, [r6, #76]
	ldr r9, [r8, #304]
	str r9, [r6, #48]
	ldr r9, [r8, #308]
	str r9, [r6, #52]
	ldr r9, [r8, #312]
	str r9, [r6, #56]
	ldr r9, [r8, #316]
	str r9, [r6, #60]
	ldr r9, [r6, #48]
	ldr r10, [r6, #32]
	eor r9, r9, r10
	str r9, [r6, #48]
	ldr r9, [r6, #52]
	ldr r10, [r6, #36]
	eor r9, r9, r10
	str r9, [r6, #52]
	ldr r9, [r6, #56]
	ldr r10, [r6, #40]
	eor r9, r9, r10
	str r9, [r6, #56]
	ldr r9, [r6, #60]
	ldr r10, [r6, #44]
	eor r9, r9, r10
	str r9, [r6, #60]
	ldr r9, [r8, #288]
	str r9, [r6, #32]
	ldr r9, [r8, #292]
	str r9, [r6, #36]
	ldr r9, [r8, #296]
	str r9, [r6, #40]
	ldr r9, [r8, #300]
	str r9, [r6, #44]
	ldr r9, [r6, #32]
	ldr r10, [r6, #16]
	eor r9, r9, r10
	str r9, [r6, #32]
	ldr r9, [r6, #36]
	ldr r10, [r6, #20]
	eor r9, r9, r10
	str r9, [r6, #36]
	ldr r9, [r6, #40]
	ldr r10, [r6, #24]
	eor r9, r9, r10
	str r9, [r6, #40]
	ldr r9, [r6, #44]
	ldr r10, [r6, #28]
	eor r9, r9, r10
	str r9, [r6, #44]
	ldr r9, [r8, #272]
	str r9, [r6, #16]
	ldr r9, [r8, #276]
	str r9, [r6, #20]
	ldr r9, [r8, #280]
	str r9, [r6, #24]
	ldr r9, [r8, #284]
	str r9, [r6, #28]
	ldr r9, [r6, #16]
	ldr r10, [r6, #0]
	eor r9, r9, r10
	str r9, [r6, #16]
	ldr r9, [r6, #20]
	ldr r10, [r6, #4]
	eor r9, r9, r10
	str r9, [r6, #20]
	ldr r9, [r6, #24]
	ldr r10, [r6, #8]
	eor r9, r9, r10
	str r9, [r6, #24]
	ldr r9, [r6, #28]
	ldr r10, [r6, #12]
	eor r9, r9, r10
	str r9, [r6, #28]
	ldr r9, [r8, #256]
	str r9, [r6, #0]
	ldr r9, [r8, #260]
	str r9, [r6, #4]
	ldr r9, [r8, #264]
	str r9, [r6, #8]
	ldr r9, [r8, #268]
	str r9, [r6, #12]
	ldr r9, [r6, #0]
	ldr r10, [r8, #1492]
	eor r9, r9, r10
	str r9, [r6, #0]
	ldr r9, [r6, #4]
	ldr r10, [r8, #1496]
	eor r9, r9, r10
	str r9, [r6, #4]
	ldr r9, [r6, #8]
	ldr r10, [r8, #1500]
	eor r9, r9, r10
	str r9, [r6, #8]
	ldr r9, [r6, #12]
	ldr r10, [r8, #1504]
	eor r9, r9, r10
	str r9, [r6, #12]
229:
	b 227f
226:
	ldr r9, [r8, #304]
	str r9, [r6, #48]
	ldr r9, [r8, #308]
	str r9, [r6, #52]
	ldr r9, [r8, #312]
	str r9, [r6, #56]
	ldr r9, [r8, #316]
	str r9, [r6, #60]
	ldr r9, [r6, #48]
	ldr r10, [r6, #32]
	eor r9, r9, r10
	str r9, [r6, #48]
	ldr r9, [r6, #52]
	ldr r10, [r6, #36]
	eor r9, r9, r10
	str r9, [r6, #52]
	ldr r9, [r6, #56]
	ldr r10, [r6, #40]
	eor r9, r9, r10
	str r9, [r6, #56]
	ldr r9, [r6, #60]
	ldr r10, [r6, #44]
	eor r9, r9, r10
	str r9, [r6, #60]
	ldr r9, [r8, #288]
	str r9, [r6, #32]
	ldr r9, [r8, #292]
	str r9, [r6, #36]
	ldr r9, [r8, #296]
	str r9, [r6, #40]
	ldr r9, [r8, #300]
	str r9, [r6, #44]
	ldr r9, [r6, #32]
	ldr r10, [r6, #16]
	eor r9, r9, r10
	str r9, [r6, #32]
	ldr r9, [r6, #36]
	ldr r10, [r6, #20]
	eor r9, r9, r10
	str r9, [r6, #36]
	ldr r9, [r6, #40]
	ldr r10, [r6, #24]
	eor r9, r9, r10
	str r9, [r6, #40]
	ldr r9, [r6, #44]
	ldr r10, [r6, #28]
	eor r9, r9, r10
	str r9, [r6, #44]
	ldr r9, [r8, #272]
	str r9, [r6, #16]
	ldr r9, [r8, #276]
	str r9, [r6, #20]
	ldr r9, [r8, #280]
	str r9, [r6, #24]
	ldr r9, [r8, #284]
	str r9, [r6, #28]
	ldr r9, [r6, #16]
	ldr r10, [r6, #0]
	eor r9, r9, r10
	str r9, [r6, #16]
	ldr r9, [r6, #20]
	ldr r10, [r6, #4]
	eor r9, r9, r10
	str r9, [r6, #20]
	ldr r9, [r6, #24]
	ldr r10, [r6, #8]
	eor r9, r9, r10
	str r9, [r6, #24]
	ldr r9, [r6, #28]
	ldr r10, [r6, #12]
	eor r9, r9, r10
	str r9, [r6, #28]
	ldr r9, [r8, #256]
	str r9, [r6, #0]
	ldr r9, [r8, #260]
	str r9, [r6, #4]
	ldr r9, [r8, #264]
	str r9, [r6, #8]
	ldr r9, [r8, #268]
	str r9, [r6, #12]
	ldr r9, [r6, #0]
	ldr r10, [r8, #1492]
	eor r9, r9, r10
	str r9, [r6, #0]
	ldr r9, [r6, #4]
	ldr r10, [r8, #1496]
	eor r9, r9, r10
	str r9, [r6, #4]
	ldr r9, [r6, #8]
	ldr r10, [r8, #1500]
	eor r9, r9, r10
	str r9, [r6, #8]
	ldr r9, [r6, #12]
	ldr r10, [r8, #1504]
	eor r9, r9, r10
	str r9, [r6, #12]
227:
	b 225f
224:
	ldr r9, [r8, #288]
	str r9, [r6, #32]
	ldr r9, [r8, #292]
	str r9, [r6, #36]
	ldr r9, [r8, #296]
	str r9, [r6, #40]
	ldr r9, [r8, #300]
	str r9, [r6, #44]
	ldr r9, [r6, #32]
	ldr r10, [r6, #16]
	eor r9, r9, r10
	str r9, [r6, #32]
	ldr r9, [r6, #36]
	ldr r10, [r6, #20]
	eor r9, r9, r10
	str r9, [r6, #36]
	ldr r9, [r6, #40]
	ldr r10, [r6, #24]
	eor r9, r9, r10
	str r9, [r6, #40]
	ldr r9, [r6, #44]
	ldr r10, [r6, #28]
	eor r9, r9, r10
	str r9, [r6, #44]
	ldr r9, [r8, #272]
	str r9, [r6, #16]
	ldr r9, [r8, #276]
	str r9, [r6, #20]
	ldr r9, [r8, #280]
	str r9, [r6, #24]
	ldr r9, [r8, #284]
	str r9, [r6, #28]
	ldr r9, [r6, #16]
	ldr r10, [r6, #0]
	eor r9, r9, r10
	str r9, [r6, #16]
	ldr r9, [r6, #20]
	ldr r10, [r6, #4]
	eor r9, r9, r10
	str r9, [r6, #20]
	ldr r9, [r6, #24]
	ldr r10, [r6, #8]
	eor r9, r9, r10
	str r9, [r6, #24]
	ldr r9, [r6, #28]
	ldr r10, [r6, #12]
	eor r9, r9, r10
	str r9, [r6, #28]
	ldr r9, [r8, #256]
	str r9, [r6, #0]
	ldr r9, [r8, #260]
	str r9, [r6, #4]
	ldr r9, [r8, #264]
	str r9, [r6, #8]
	ldr r9, [r8, #268]
	str r9, [r6, #12]
	ldr r9, [r6, #0]
	ldr r10, [r8, #1492]
	eor r9, r9, r10
	str r9, [r6, #0]
	ldr r9, [r6, #4]
	ldr r10, [r8, #1496]
	eor r9, r9, r10
	str r9, [r6, #4]
	ldr r9, [r6, #8]
	ldr r10, [r8, #1500]
	eor r9, r9, r10
	str r9, [r6, #8]
	ldr r9, [r6, #12]
	ldr r10, [r8, #1504]
	eor r9, r9, r10
	str r9, [r6, #12]
225:
	b 223f
222:
	ldr r9, [r8, #272]
	str r9, [r6, #16]
	ldr r9, [r8, #276]
	str r9, [r6, #20]
	ldr r9, [r8, #280]
	str r9, [r6, #24]
	ldr r9, [r8, #284]
	str r9, [r6, #28]
	ldr r9, [r6, #16]
	ldr r10, [r6, #0]
	eor r9, r9, r10
	str r9, [r6, #16]
	ldr r9, [r6, #20]
	ldr r10, [r6, #4]
	eor r9, r9, r10
	str r9, [r6, #20]
	ldr r9, [r6, #24]
	ldr r10, [r6, #8]
	eor r9, r9, r10
	str r9, [r6, #24]
	ldr r9, [r6, #28]
	ldr r10, [r6, #12]
	eor r9, r9, r10
	str r9, [r6, #28]
	ldr r9, [r8, #256]
	str r9, [r6, #0]
	ldr r9, [r8, #260]
	str r9, [r6, #4]
	ldr r9, [r8, #264]
	str r9, [r6, #8]
	ldr r9, [r8, #268]
	str r9, [r6, #12]
	ldr r9, [r6, #0]
	ldr r10, [r8, #1492]
	eor r9, r9, r10
	str r9, [r6, #0]
	ldr r9, [r6, #4]
	ldr r10, [r8, #1496]
	eor r9, r9, r10
	str r9, [r6, #4]
	ldr r9, [r6, #8]
	ldr r10, [r8, #1500]
	eor r9, r9, r10
	str r9, [r6, #8]
	ldr r9, [r6, #12]
	ldr r10, [r8, #1504]
	eor r9, r9, r10
	str r9, [r6, #12]
223:
	b 221f
220:
	ldr r9, [r8, #256]
	str r9, [r6, #0]
	ldr r9, [r8, #260]
	str r9, [r6, #4]
	ldr r9, [r8, #264]
	str r9, [r6, #8]
	ldr r9, [r8, #268]
	str r9, [r6, #12]
	ldr r9, [r6, #0]
	ldr r10, [r8, #1492]
	eor r9, r9, r10
	str r9, [r6, #0]
	ldr r9, [r6, #4]
	ldr r10, [r8, #1496]
	eor r9, r9, r10
	str r9, [r6, #4]
	ldr r9, [r6, #8]
	ldr r10, [r8, #1500]
	eor r9, r9, r10
	str r9, [r6, #8]
	ldr r9, [r6, #12]
	ldr r10, [r8, #1504]
	eor r9, r9, r10
	str r9, [r6, #12]
221:
	ldr r9, [r5, #0]
	str r9, [r8, #1492]
	ldr r9, [r5, #4]
	str r9, [r8, #1496]
	ldr r9, [r5, #8]
	str r9, [r8, #1500]
	ldr r9, [r5, #12]
	str r9, [r8, #1504]
	lsl r0, r11, #4
	add r6, r6, r0
	subs r7, r7, r11
	bne 21b
20:
	ldr r9, [r8, #1492]
	str r9, [r5, #0]
	ldr r9, [r8, #1496]
	str r9, [r5, #4]
	ldr r9, [r8, #1500]
	str r9, [r5, #8]
	ldr r9, [r8, #1504]
	str r9, [r5, #12]
	mov r12, r8
	ldr r4, [r12, #1456]
	ldr r5, [r12, #1460]
	ldr r6, [r12, #1464]
	ldr r7, [r12, #1468]
	ldr r8, [r12, #1472]
	ldr r9, [r12, #1476]
	ldr r10, [r12, #1480]
	ldr r11, [r12, #1484]
	ldr lr, [r12, #1488]
	add sp, sp, #1520
	sub sp, sp, #1520
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #47
236:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 236b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #1520
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6
