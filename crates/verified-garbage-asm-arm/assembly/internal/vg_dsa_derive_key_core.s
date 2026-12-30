// The functions of `src/internal/vg_dsa_derive_key_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_derive_key_core:
	ldr r12, [sp, #12]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str lr, [r12, #156]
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
	mov r0, r12
	bl {vg_dsa_parameters_256_20}
	mov r0, r12
	bl {vg_dsa_range_20_264_304}
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
222:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 222b
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
223:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 223b
	ldr r10, [r12, #88]
	movw r8, #16
	add r8, r10, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
224:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 224b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
225:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 225b
	mov r10, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_5}
	mov r12, r10
	movw r10, #15328
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r10, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
226:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 226b
	mov r0, r12
	bl {vg_dsa_range_256_256_l15328_1}
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #532
227:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 227b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #256
228:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 228b
	mov r1, r4
	movw r2, #20
229:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 229b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	ldr r10, [r12, #96]
	movw r4, #808
	add lr, r10, r4
	mov r4, #0
230:
	strb r4, [r10, #0]
	add r10, r10, #1
	cmp r10, lr
	bne 230b
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 231f
	mov r0, r12
	bl {vg_dsa_parameters_384_32}
	mov r0, r12
	bl {vg_dsa_range_32_264_304}
	ldr r10, [r12, #64]
	movw r8, #380
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
233:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 233b
	ldr r10, [r12, #72]
	movw r8, #380
	add r8, r10, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
234:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 234b
	ldr r10, [r12, #88]
	movw r8, #28
	add r8, r10, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
235:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 235b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
236:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 236b
	mov r10, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_pow_48_8}
	mov r12, r10
	movw r10, #15328
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r10, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
237:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 237b
	mov r0, r12
	bl {vg_dsa_range_384_256_l15328_1}
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #800
238:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 238b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #384
239:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 239b
	mov r1, r4
	movw r2, #32
240:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 240b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 232f
231:
	ldr r10, [r12, #96]
	movw r4, #1216
	add lr, r10, r4
	mov r4, #0
241:
	strb r4, [r10, #0]
	add r10, r10, #1
	cmp r10, lr
	bne 241b
	mov r0, #0
232:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 242f
	mov r0, r12
	bl {vg_dsa_parameters_256_32}
	mov r0, r12
	bl {vg_dsa_range_32_264_304}
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
244:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 244b
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
245:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 245b
	ldr r10, [r12, #88]
	movw r8, #28
	add r8, r10, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
246:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 246b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
247:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 247b
	mov r10, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_8}
	mov r12, r10
	movw r10, #15328
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r10, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
248:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 248b
	mov r0, r12
	bl {vg_dsa_range_256_256_l15328_1}
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #544
249:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 249b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #256
250:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 250b
	mov r1, r4
	movw r2, #32
251:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 251b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 243f
242:
	ldr r10, [r12, #96]
	movw r4, #832
	add lr, r10, r4
	mov r4, #0
252:
	strb r4, [r10, #0]
	add r10, r10, #1
	cmp r10, lr
	bne 252b
	mov r0, #0
243:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 253f
	mov r0, r12
	bl {vg_dsa_parameters_256_28}
	mov r0, r12
	bl {vg_dsa_range_28_264_304}
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
255:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 255b
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
256:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 256b
	ldr r10, [r12, #88]
	movw r8, #24
	add r8, r10, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
257:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 257b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
258:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 258b
	mov r10, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7}
	mov r12, r10
	movw r10, #15328
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r10, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
259:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 259b
	mov r0, r12
	bl {vg_dsa_range_256_256_l15328_1}
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #540
260:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 260b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #256
261:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 261b
	mov r1, r4
	movw r2, #28
262:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 262b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 254f
253:
	ldr r10, [r12, #96]
	movw r4, #824
	add lr, r10, r4
	mov r4, #0
263:
	strb r4, [r10, #0]
	add r10, r10, #1
	cmp r10, lr
	bne 263b
	mov r0, #0
254:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 264f
	mov r0, r12
	bl {vg_dsa_parameters_128_20}
	mov r0, r12
	bl {vg_dsa_range_20_264_304}
	ldr r10, [r12, #64]
	movw r8, #124
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
266:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 266b
	ldr r10, [r12, #72]
	movw r8, #124
	add r8, r10, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
267:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 267b
	ldr r10, [r12, #88]
	movw r8, #16
	add r8, r10, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
268:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 268b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
269:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 269b
	mov r10, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_pow_16_5}
	mov r12, r10
	movw r10, #15328
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r10, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
270:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 270b
	mov r0, r12
	bl {vg_dsa_range_128_256_l15328_1}
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #276
271:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 271b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #128
272:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 272b
	mov r1, r4
	movw r2, #20
273:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 273b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 265f
264:
	ldr r10, [r12, #96]
	movw r4, #424
	add lr, r10, r4
	mov r4, #0
274:
	strb r4, [r10, #0]
	add r10, r10, #1
	cmp r10, lr
	bne 274b
	mov r0, #0
265:
23:
	ldr r4, [r12, #128]
	ldr r5, [r12, #132]
	ldr r6, [r12, #136]
	ldr r7, [r12, #140]
	ldr r8, [r12, #144]
	ldr r9, [r12, #148]
	ldr r10, [r12, #152]
	ldr lr, [r12, #156]
	bx lr
	.p2align 6
