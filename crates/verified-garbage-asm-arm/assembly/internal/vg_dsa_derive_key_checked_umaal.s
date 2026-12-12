// The functions of `src/internal/vg_dsa_derive_key_checked_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_derive_key_checked_umaal:
	ldr r12, [sp, #12]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str r11, [r12, #156]
	str lr, [r12, #160]
	str r0, [r12, #96]
	str r2, [r12, #64]
	ldr r4, [sp, #0]
	str r4, [r12, #100]
	ldr r4, [sp, #4]
	str r4, [r12, #88]
	ldr r4, [sp, #8]
	str r4, [r12, #104]
	ldr r4, [sp, #0]
	str r4, [r12, #108]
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
	mov r0, r12
	bl {vg_dsa_shape_256_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 220f
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
222:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 222b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
223:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 223b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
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
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
225:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 225b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
226:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 226b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
227:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 227b
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
228:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 228b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
229:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 229b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_5_umaal}
	mov r12, r11
	movw r11, #15328
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
230:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 230b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
231:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 231b
	movw r11, #15328
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
232:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 232b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
233:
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
	bne 233b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
234:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 234b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
235:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 235b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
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
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #532
237:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 237b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #256
238:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 238b
	mov r1, r4
	movw r2, #20
239:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 239b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	ldr r11, [r12, #96]
	movw r4, #808
	add lr, r11, r4
	mov r4, #0
240:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 240b
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 241f
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
243:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 243b
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
244:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 244b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
245:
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
	bne 245b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
246:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 246b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
247:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 247b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
248:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 248b
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
249:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 249b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
250:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 250b
	mov r11, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_pow_48_8_umaal}
	mov r12, r11
	movw r11, #15328
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r11, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
251:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 251b
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
252:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 252b
	movw r11, #15328
	add r11, r12, r11
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
253:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 253b
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
254:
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
	bne 254b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
255:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 255b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #4176
	add r10, r12, r10
	movw r9, #4560
	add r9, r12, r9
	mov r7, #0
256:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 256b
	movw r10, #4176
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #4176
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
257:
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
	bne 257b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #800
258:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 258b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #384
259:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 259b
	mov r1, r4
	movw r2, #32
260:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 260b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 242f
241:
	ldr r11, [r12, #96]
	movw r4, #1216
	add lr, r11, r4
	mov r4, #0
261:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 261b
	mov r0, #0
242:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 262f
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
264:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 264b
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
265:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 265b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
266:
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
	bne 266b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
267:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 267b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
268:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 268b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
269:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 269b
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
270:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 270b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
271:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 271b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_8_umaal}
	mov r12, r11
	movw r11, #15328
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
272:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 272b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
273:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 273b
	movw r11, #15328
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
274:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 274b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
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
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
276:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 276b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
277:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 277b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
278:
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
	bne 278b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #544
279:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 279b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #256
280:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 280b
	mov r1, r4
	movw r2, #32
281:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 281b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 263f
262:
	ldr r11, [r12, #96]
	movw r4, #832
	add lr, r11, r4
	mov r4, #0
282:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 282b
	mov r0, #0
263:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 283f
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
	ldr r11, [r12, #88]
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
286:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 286b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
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
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
288:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 288b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
289:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 289b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
290:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 290b
	ldr r11, [r12, #88]
	movw r8, #24
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
291:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 291b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
292:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 292b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7_umaal}
	mov r12, r11
	movw r11, #15328
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
293:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 293b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
294:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 294b
	movw r11, #15328
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
295:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 295b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
296:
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
	bne 296b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
297:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 297b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
298:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 298b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
299:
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
	bne 299b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #540
2100:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2100b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #256
2101:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2101b
	mov r1, r4
	movw r2, #28
2102:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2102b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 284f
283:
	ldr r11, [r12, #96]
	movw r4, #824
	add lr, r11, r4
	mov r4, #0
2103:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 2103b
	mov r0, #0
284:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2104f
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2106:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2106b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2107:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2107b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
2108:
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
	bne 2108b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
2109:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2109b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2110:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2110b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2111:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2111b
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
2112:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2112b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2113:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2113b
	mov r11, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_pow_16_5_umaal}
	mov r12, r11
	movw r11, #15328
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r11, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2114:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2114b
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2115:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2115b
	movw r11, #15328
	add r11, r12, r11
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2116:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2116b
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2117:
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
	bne 2117b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2118:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2118b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #1616
	add r10, r12, r10
	movw r9, #1744
	add r9, r12, r9
	mov r7, #0
2119:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2119b
	movw r10, #1616
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2120:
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
	bne 2120b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #276
2121:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2121b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #128
2122:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2122b
	mov r1, r4
	movw r2, #20
2123:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2123b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2105f
2104:
	ldr r11, [r12, #96]
	movw r4, #424
	add lr, r11, r4
	mov r4, #0
2124:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 2124b
	mov r0, #0
2105:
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
