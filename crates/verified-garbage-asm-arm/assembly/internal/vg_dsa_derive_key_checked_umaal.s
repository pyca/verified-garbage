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
	mov r0, r12
	bl {vg_dsa_range_20_264_304}
	mov r0, r12
	bl {vg_dsa_load_32_256_256_256}
	mov r0, r12
	bl {vg_dsa_load_32_256_2368_272}
	mov r0, r12
	bl {vg_dsa_load_32_20_3160_304}
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_5_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_256_15328}
	mov r0, r12
	bl {vg_dsa_range_256_256_l15328_1}
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #532
222:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 222b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #256
223:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 223b
	mov r1, r4
	movw r2, #20
224:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 224b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	ldr r11, [r12, #96]
	movw r4, #808
	add lr, r11, r4
	mov r4, #0
225:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 225b
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 226f
	mov r0, r12
	bl {vg_dsa_range_32_264_304}
	mov r0, r12
	bl {vg_dsa_load_48_384_256_256}
	mov r0, r12
	bl {vg_dsa_load_48_384_3392_272}
	mov r0, r12
	bl {vg_dsa_load_48_32_4568_304}
	mov r11, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_pow_48_8_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_384_15328}
	mov r0, r12
	bl {vg_dsa_range_384_256_l15328_1}
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #800
228:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 228b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #384
229:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 229b
	mov r1, r4
	movw r2, #32
230:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 230b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 227f
226:
	ldr r11, [r12, #96]
	movw r4, #1216
	add lr, r11, r4
	mov r4, #0
231:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 231b
	mov r0, #0
227:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 232f
	mov r0, r12
	bl {vg_dsa_range_32_264_304}
	mov r0, r12
	bl {vg_dsa_load_32_256_256_256}
	mov r0, r12
	bl {vg_dsa_load_32_256_2368_272}
	mov r0, r12
	bl {vg_dsa_load_32_32_3160_304}
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_8_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_256_15328}
	mov r0, r12
	bl {vg_dsa_range_256_256_l15328_1}
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #544
234:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 234b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #256
235:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 235b
	mov r1, r4
	movw r2, #32
236:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 236b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 233f
232:
	ldr r11, [r12, #96]
	movw r4, #832
	add lr, r11, r4
	mov r4, #0
237:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 237b
	mov r0, #0
233:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 238f
	mov r0, r12
	bl {vg_dsa_range_28_264_304}
	mov r0, r12
	bl {vg_dsa_load_32_256_256_256}
	mov r0, r12
	bl {vg_dsa_load_32_256_2368_272}
	mov r0, r12
	bl {vg_dsa_load_32_28_3160_304}
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_256_15328}
	mov r0, r12
	bl {vg_dsa_range_256_256_l15328_1}
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #540
240:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 240b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #256
241:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 241b
	mov r1, r4
	movw r2, #28
242:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 242b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 239f
238:
	ldr r11, [r12, #96]
	movw r4, #824
	add lr, r11, r4
	mov r4, #0
243:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 243b
	mov r0, #0
239:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 244f
	mov r0, r12
	bl {vg_dsa_range_20_264_304}
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
246:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 246b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
247:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 247b
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
248:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 248b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
249:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 249b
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
250:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 250b
	mov r0, r12
	bl {vg_dsa_range_128_256_l15328_1}
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #276
251:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 251b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #128
252:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 252b
	mov r1, r4
	movw r2, #20
253:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 253b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 245f
244:
	ldr r11, [r12, #96]
	movw r4, #424
	add lr, r11, r4
	mov r4, #0
254:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 254b
	mov r0, #0
245:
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
