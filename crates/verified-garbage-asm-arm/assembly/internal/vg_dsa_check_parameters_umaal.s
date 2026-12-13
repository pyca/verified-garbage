// The functions of `src/internal/vg_dsa_check_parameters_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_check_parameters_umaal:
	ldr r12, [sp, #0]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str r11, [r12, #156]
	str lr, [r12, #160]
	str r0, [r12, #64]
	str r2, [r12, #100]
	str r3, [r12, #104]
	str r2, [r12, #108]
	ldr r4, [r12, #64]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #68]
	ldr r5, [r12, #104]
	add r4, r4, r5
	str r4, [r12, #72]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #76]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #80]
	ldr r4, [r12, #100]
	movw r5, #128
	cmp r4, r5
	beq 20f
	mov r4, #0
	cmp r4, #1
	b 21f
20:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
21:
	beq 22f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 24f
	mov r4, #0
	cmp r4, #1
	b 25f
24:
	ldr r4, [r12, #104]
	movw r5, #28
	cmp r4, r5
25:
	beq 26f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 28f
	mov r4, #0
	cmp r4, #1
	b 29f
28:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
29:
	beq 210f
	ldr r4, [r12, #100]
	movw r5, #384
	cmp r4, r5
	beq 212f
	mov r4, #0
	cmp r4, #1
	b 213f
212:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
213:
	beq 214f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 216f
	mov r4, #0
	cmp r4, #1
	b 217f
216:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
217:
	beq 218f
	mov r0, #0
	b 219f
218:
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
220:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 220b
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
221:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 221b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #124]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #512
	add r9, r12, r9
222:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 222b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
223:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 223b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #128]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #512
	add r9, r12, r9
224:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 224b
	sub r2, r3, #1
	and r2, r2, r11
	str r2, [r12, #8]
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
225:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 225b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #252]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #512
	add r9, r12, r9
226:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 226b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	mov r2, r11
	str r2, [r12, #12]
	mov r2, #0
	str r2, [r12, #16]
	movw r10, #256
	add r10, r12, r10
	ldr r4, [r10, #0]
	str r4, [r12, #32]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
227:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 227b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #608
	add r10, r12, r10
	movw r9, #632
	add r9, r12, r9
	mov r7, #0
228:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 228b
	movw r10, #608
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #16]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #608
	add r1, r12, r1
	movw r9, #280
	add r9, r12, r9
229:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 229b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	movw r10, #608
	add r10, r12, r10
	movw r9, #632
	add r9, r12, r9
	mov r7, #0
230:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 230b
	movw r10, #608
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #20]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #608
	add r1, r12, r1
	movw r9, #280
	add r9, r12, r9
231:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 231b
	sub r2, r3, #1
	and r2, r2, r11
	str r2, [r12, #20]
	mov r2, #0
	str r2, [r12, #24]
	mov r2, #0
	str r2, [r12, #28]
	movw r10, #256
	add r10, r12, r10
	ldr r2, [r10, #0]
	ldr r4, [r12, #32]
	and r2, r2, r4
	and r2, r2, #1
	mov r4, #0
	sub r4, r4, r2
	str r4, [r12, #32]
	ldr r4, [r12, #8]
	ldr r5, [r12, #20]
	and r4, r4, r5
	ldr r5, [r12, #24]
	ldr r7, [r12, #28]
	orr r5, r5, r7
	ldr r7, [r12, #20]
	orr r5, r5, r7
	ldr r7, [r12, #12]
	and r5, r5, r7
	orr r4, r4, r5
	ldr r5, [r12, #16]
	ldr r7, [r12, #28]
	and r5, r5, r7
	orr r4, r4, r5
	ldr r5, [r12, #32]
	and r4, r4, r5
	str r4, [r12, #116]
	ldr r4, [r12, #20]
	and r4, r4, #20
	ldr r2, [r12, #24]
	and r2, r2, #28
	orr r2, r2, r4
	ldr r4, [r12, #28]
	and r4, r4, #32
	orr r2, r2, r4
	ldr r7, [r12, #108]
	movw r6, #65535
	mov r3, #1
	mov r5, r2
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	sub r3, r3, #1
	eor r7, r7, r2
	and r7, r7, r3
	eor r2, r2, r7
	str r2, [r12, #112]
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 232f
	mov r0, r12
	bl {vg_dsa_parameters_256_20_umaal}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 233f
232:
	mov r0, #0
233:
219:
	b 215f
214:
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
234:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 234b
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4952
	add r9, r12, r9
	mov r7, #0
235:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 235b
	movw r10, #4568
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #124]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #4568
	add r1, r12, r1
	movw r9, #640
	add r9, r12, r9
236:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 236b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4952
	add r9, r12, r9
	mov r7, #0
237:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 237b
	movw r10, #4568
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #128]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #4568
	add r1, r12, r1
	movw r9, #640
	add r9, r12, r9
238:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 238b
	sub r2, r3, #1
	and r2, r2, r11
	str r2, [r12, #8]
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4952
	add r9, r12, r9
	mov r7, #0
239:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 239b
	movw r10, #4568
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #252]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #4568
	add r1, r12, r1
	movw r9, #640
	add r9, r12, r9
240:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 240b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4952
	add r9, r12, r9
	mov r7, #0
241:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 241b
	movw r10, #4568
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #256]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #4568
	add r1, r12, r1
	movw r9, #640
	add r9, r12, r9
242:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 242b
	sub r2, r3, #1
	and r2, r2, r11
	str r2, [r12, #12]
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4952
	add r9, r12, r9
	mov r7, #0
243:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 243b
	movw r10, #4568
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #380]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #4568
	add r1, r12, r1
	movw r9, #640
	add r9, r12, r9
244:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 244b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	mov r2, r11
	str r2, [r12, #16]
	movw r10, #256
	add r10, r12, r10
	ldr r4, [r10, #0]
	str r4, [r12, #32]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
245:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 245b
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
246:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 246b
	movw r10, #696
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #16]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
247:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 247b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
248:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 248b
	movw r10, #696
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #20]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
249:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 249b
	sub r2, r3, #1
	and r2, r2, r11
	str r2, [r12, #20]
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
250:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 250b
	movw r10, #696
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #24]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
251:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 251b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
252:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 252b
	movw r10, #696
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #28]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
253:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 253b
	sub r2, r3, #1
	and r2, r2, r11
	str r2, [r12, #24]
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
254:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 254b
	movw r10, #696
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #28]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
255:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 255b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	mov r2, r11
	str r2, [r12, #28]
	movw r10, #256
	add r10, r12, r10
	ldr r2, [r10, #0]
	ldr r4, [r12, #32]
	and r2, r2, r4
	and r2, r2, #1
	mov r4, #0
	sub r4, r4, r2
	str r4, [r12, #32]
	ldr r4, [r12, #8]
	ldr r5, [r12, #20]
	and r4, r4, r5
	ldr r5, [r12, #24]
	ldr r7, [r12, #28]
	orr r5, r5, r7
	ldr r7, [r12, #20]
	orr r5, r5, r7
	ldr r7, [r12, #12]
	and r5, r5, r7
	orr r4, r4, r5
	ldr r5, [r12, #16]
	ldr r7, [r12, #28]
	and r5, r5, r7
	orr r4, r4, r5
	ldr r5, [r12, #32]
	and r4, r4, r5
	str r4, [r12, #116]
	ldr r4, [r12, #20]
	and r4, r4, #20
	ldr r2, [r12, #24]
	and r2, r2, #28
	orr r2, r2, r4
	ldr r4, [r12, #28]
	and r4, r4, #32
	orr r2, r2, r4
	ldr r7, [r12, #108]
	movw r6, #65535
	mov r3, #1
	mov r5, r2
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	sub r3, r3, #1
	eor r7, r7, r2
	and r7, r7, r3
	eor r2, r2, r7
	str r2, [r12, #112]
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 256f
	mov r0, r12
	bl {vg_dsa_parameters_384_32_umaal}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 257f
256:
	mov r0, #0
257:
215:
	b 211f
210:
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
258:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 258b
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
259:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 259b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #124]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #512
	add r9, r12, r9
260:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 260b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
261:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 261b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #128]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #512
	add r9, r12, r9
262:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 262b
	sub r2, r3, #1
	and r2, r2, r11
	str r2, [r12, #8]
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
263:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 263b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #252]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #512
	add r9, r12, r9
264:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 264b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	mov r2, r11
	str r2, [r12, #12]
	mov r2, #0
	str r2, [r12, #16]
	movw r10, #256
	add r10, r12, r10
	ldr r4, [r10, #0]
	str r4, [r12, #32]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
265:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 265b
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
266:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 266b
	movw r10, #696
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #16]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
267:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 267b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
268:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 268b
	movw r10, #696
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #20]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
269:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 269b
	sub r2, r3, #1
	and r2, r2, r11
	str r2, [r12, #20]
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
270:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 270b
	movw r10, #696
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #24]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
271:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 271b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
272:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 272b
	movw r10, #696
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #28]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
273:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 273b
	sub r2, r3, #1
	and r2, r2, r11
	str r2, [r12, #24]
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
274:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 274b
	movw r10, #696
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #28]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
275:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 275b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	mov r2, r11
	str r2, [r12, #28]
	movw r10, #256
	add r10, r12, r10
	ldr r2, [r10, #0]
	ldr r4, [r12, #32]
	and r2, r2, r4
	and r2, r2, #1
	mov r4, #0
	sub r4, r4, r2
	str r4, [r12, #32]
	ldr r4, [r12, #8]
	ldr r5, [r12, #20]
	and r4, r4, r5
	ldr r5, [r12, #24]
	ldr r7, [r12, #28]
	orr r5, r5, r7
	ldr r7, [r12, #20]
	orr r5, r5, r7
	ldr r7, [r12, #12]
	and r5, r5, r7
	orr r4, r4, r5
	ldr r5, [r12, #16]
	ldr r7, [r12, #28]
	and r5, r5, r7
	orr r4, r4, r5
	ldr r5, [r12, #32]
	and r4, r4, r5
	str r4, [r12, #116]
	ldr r4, [r12, #20]
	and r4, r4, #20
	ldr r2, [r12, #24]
	and r2, r2, #28
	orr r2, r2, r4
	ldr r4, [r12, #28]
	and r4, r4, #32
	orr r2, r2, r4
	ldr r7, [r12, #108]
	movw r6, #65535
	mov r3, #1
	mov r5, r2
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	sub r3, r3, #1
	eor r7, r7, r2
	and r7, r7, r3
	eor r2, r2, r7
	str r2, [r12, #112]
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 276f
	mov r0, r12
	bl {vg_dsa_parameters_256_32_umaal}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 277f
276:
	mov r0, #0
277:
211:
	b 27f
26:
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
278:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 278b
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
279:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 279b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #124]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #512
	add r9, r12, r9
280:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 280b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
281:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 281b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #128]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #512
	add r9, r12, r9
282:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 282b
	sub r2, r3, #1
	and r2, r2, r11
	str r2, [r12, #8]
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
283:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 283b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #252]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #512
	add r9, r12, r9
284:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 284b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	mov r2, r11
	str r2, [r12, #12]
	mov r2, #0
	str r2, [r12, #16]
	movw r10, #256
	add r10, r12, r10
	ldr r4, [r10, #0]
	str r4, [r12, #32]
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
285:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 285b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
286:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 286b
	movw r10, #696
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #16]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
287:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 287b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
288:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 288b
	movw r10, #696
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #20]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
289:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 289b
	sub r2, r3, #1
	and r2, r2, r11
	str r2, [r12, #20]
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
290:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 290b
	movw r10, #696
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #24]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
291:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 291b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
292:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 292b
	movw r10, #696
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #28]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
293:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 293b
	sub r2, r3, #1
	and r2, r2, r11
	str r2, [r12, #24]
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
	mov r7, #0
294:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 294b
	movw r10, #696
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #28]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #288
	add r9, r12, r9
295:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 295b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	mov r2, r11
	str r2, [r12, #28]
	movw r10, #256
	add r10, r12, r10
	ldr r2, [r10, #0]
	ldr r4, [r12, #32]
	and r2, r2, r4
	and r2, r2, #1
	mov r4, #0
	sub r4, r4, r2
	str r4, [r12, #32]
	ldr r4, [r12, #8]
	ldr r5, [r12, #20]
	and r4, r4, r5
	ldr r5, [r12, #24]
	ldr r7, [r12, #28]
	orr r5, r5, r7
	ldr r7, [r12, #20]
	orr r5, r5, r7
	ldr r7, [r12, #12]
	and r5, r5, r7
	orr r4, r4, r5
	ldr r5, [r12, #16]
	ldr r7, [r12, #28]
	and r5, r5, r7
	orr r4, r4, r5
	ldr r5, [r12, #32]
	and r4, r4, r5
	str r4, [r12, #116]
	ldr r4, [r12, #20]
	and r4, r4, #20
	ldr r2, [r12, #24]
	and r2, r2, #28
	orr r2, r2, r4
	ldr r4, [r12, #28]
	and r4, r4, #32
	orr r2, r2, r4
	ldr r7, [r12, #108]
	movw r6, #65535
	mov r3, #1
	mov r5, r2
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	sub r3, r3, #1
	eor r7, r7, r2
	and r7, r7, r3
	eor r2, r2, r7
	str r2, [r12, #112]
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 296f
	mov r0, r12
	bl {vg_dsa_parameters_256_28_umaal}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 297f
296:
	mov r0, #0
297:
27:
	b 23f
22:
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
298:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 298b
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1880
	add r9, r12, r9
	mov r7, #0
299:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 299b
	movw r10, #1752
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #124]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #1752
	add r1, r12, r1
	movw r9, #384
	add r9, r12, r9
2100:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2100b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	mov r2, r11
	str r2, [r12, #8]
	mov r2, #0
	str r2, [r12, #12]
	mov r2, #0
	str r2, [r12, #16]
	movw r10, #256
	add r10, r12, r10
	ldr r4, [r10, #0]
	str r4, [r12, #32]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2101:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2101b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #608
	add r10, r12, r10
	movw r9, #632
	add r9, r12, r9
	mov r7, #0
2102:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2102b
	movw r10, #608
	add r10, r12, r10
	movw r4, #0
	movt r4, #32768
	str r4, [r10, #16]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #608
	add r1, r12, r1
	movw r9, #280
	add r9, r12, r9
2103:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2103b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	mov r11, r2
	movw r10, #608
	add r10, r12, r10
	movw r9, #632
	add r9, r12, r9
	mov r7, #0
2104:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2104b
	movw r10, #608
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #20]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #608
	add r1, r12, r1
	movw r9, #280
	add r9, r12, r9
2105:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2105b
	sub r2, r3, #1
	and r2, r2, r11
	str r2, [r12, #20]
	mov r2, #0
	str r2, [r12, #24]
	mov r2, #0
	str r2, [r12, #28]
	movw r10, #256
	add r10, r12, r10
	ldr r2, [r10, #0]
	ldr r4, [r12, #32]
	and r2, r2, r4
	and r2, r2, #1
	mov r4, #0
	sub r4, r4, r2
	str r4, [r12, #32]
	ldr r4, [r12, #8]
	ldr r5, [r12, #20]
	and r4, r4, r5
	ldr r5, [r12, #24]
	ldr r7, [r12, #28]
	orr r5, r5, r7
	ldr r7, [r12, #20]
	orr r5, r5, r7
	ldr r7, [r12, #12]
	and r5, r5, r7
	orr r4, r4, r5
	ldr r5, [r12, #16]
	ldr r7, [r12, #28]
	and r5, r5, r7
	orr r4, r4, r5
	ldr r5, [r12, #32]
	and r4, r4, r5
	str r4, [r12, #116]
	ldr r4, [r12, #20]
	and r4, r4, #20
	ldr r2, [r12, #24]
	and r2, r2, #28
	orr r2, r2, r4
	ldr r4, [r12, #28]
	and r4, r4, #32
	orr r2, r2, r4
	ldr r7, [r12, #108]
	movw r6, #65535
	mov r3, #1
	mov r5, r2
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	sub r3, r3, #1
	eor r7, r7, r2
	and r7, r7, r3
	eor r2, r2, r7
	str r2, [r12, #112]
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2106f
	mov r0, r12
	bl {vg_dsa_parameters_128_20_umaal}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2107f
2106:
	mov r0, #0
2107:
23:
	ldr r4, [r12, #128]
	ldr r5, [r12, #132]
	ldr r6, [r12, #136]
	ldr r7, [r12, #140]
	ldr r8, [r12, #144]
	ldr r9, [r12, #148]
	ldr r10, [r12, #152]
	ldr r11, [r12, #156]
	ldr lr, [r12, #160]
	bx lr
	.p2align 6
