// The functions of `src/dsa.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_parameter_search_init:
	cmp r1, #128
	beq 20f
	cmp r1, #256
	beq 22f
	cmp r1, #384
	beq 24f
	mov r12, #0
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	str r12, [r0, #16]
	str r12, [r0, #20]
	str r12, [r0, #24]
	str r12, [r0, #28]
	mov r0, #0
	b 25f
24:
	mov r12, #0
	str r12, [r0, #4]
	str r12, [r0, #12]
	str r12, [r0, #20]
	str r12, [r0, #28]
	str r1, [r0, #8]
	lsl r12, r1, #15
	add r12, r12, r1
	str r12, [r0, #16]
	lsl r12, r1, #9
	str r12, [r0, #24]
	movw r12, #4096
	str r12, [r0, #0]
	mov r0, #1
25:
	b 23f
22:
	mov r12, #0
	str r12, [r0, #4]
	str r12, [r0, #12]
	str r12, [r0, #20]
	str r12, [r0, #28]
	str r1, [r0, #8]
	lsl r12, r1, #15
	add r12, r12, r1
	str r12, [r0, #16]
	lsl r12, r1, #9
	str r12, [r0, #24]
	movw r12, #4096
	str r12, [r0, #0]
	mov r0, #1
23:
	b 21f
20:
	mov r12, #0
	str r12, [r0, #4]
	str r12, [r0, #12]
	str r12, [r0, #20]
	str r12, [r0, #28]
	str r1, [r0, #8]
	lsl r12, r1, #15
	add r12, r12, r1
	str r12, [r0, #16]
	lsl r12, r1, #9
	str r12, [r0, #24]
	movw r12, #4096
	str r12, [r0, #0]
	mov r0, #1
21:
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_dsa_sign_random_prevalidated_umaal:
	sub sp, sp, #112
	add r12, sp, #0
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	mov r11, r12
	str r0, [r11, #96]
	str r1, [r11, #100]
	str r2, [r11, #104]
	str r3, [r11, #108]
	mov r0, #0
	str r0, [r11, #36]
	mov r0, #8
	str r0, [r11, #40]
	mov r0, #0
	str r0, [r11, #64]
	str r0, [r11, #68]
	str r0, [r11, #72]
	str r0, [r11, #76]
	str r0, [r11, #80]
	str r0, [r11, #84]
	str r0, [r11, #88]
	str r0, [r11, #92]
	ldr r1, [r11, #108]
	ldr r0, [r11, #116]
	add r1, r1, r0
	ldr r2, [r11, #120]
	mov r3, #0
	mov r4, #0
20:
	ldrb r0, [r1, #0]
	cmp r3, #0
	beq 21f
	b 22f
21:
	cmp r0, #0
	bne 23f
	b 24f
23:
	mov r3, r2
	mov r4, r0
24:
22:
	add r1, r1, #1
	subs r2, r2, #1
	bne 20b
	ldr r1, [r11, #108]
	ldr r0, [r11, #116]
	add r1, r1, r0
	ldr r0, [r11, #120]
	add r1, r1, r0
	sub r1, r1, r3
	str r1, [r11, #48]
	str r3, [r11, #52]
	mov r5, #255
	lsr r0, r4, #7
	cmp r0, #0
	beq 25f
	b 26f
25:
	mov r5, #127
26:
	lsr r0, r4, #6
	cmp r0, #0
	beq 27f
	b 28f
27:
	mov r5, #63
28:
	lsr r0, r4, #5
	cmp r0, #0
	beq 29f
	b 210f
29:
	mov r5, #31
210:
	lsr r0, r4, #4
	cmp r0, #0
	beq 211f
	b 212f
211:
	mov r5, #15
212:
	lsr r0, r4, #3
	cmp r0, #0
	beq 213f
	b 214f
213:
	mov r5, #7
214:
	lsr r0, r4, #2
	cmp r0, #0
	beq 215f
	b 216f
215:
	mov r5, #3
216:
	lsr r0, r4, #1
	cmp r0, #0
	beq 217f
	b 218f
217:
	mov r5, #1
218:
	str r5, [r11, #56]
	lsr r0, r3, #1
	lsr r7, r4, #1
	orr r0, r0, r7
	cmp r0, #0
	beq 219f
	mov r0, #1
	b 220f
219:
	mov r0, #0
220:
	cmp r0, #0
	beq 221f
223:
	mov r0, #128
	str r0, [r11, #44]
	mov r0, #4
	str r0, [r11, #60]
224:
	ldr r0, [r11, #136]
	ldr r7, [r11, #36]
	sub r0, r0, r7
	ldr r7, [r11, #52]
	subs r0, r0, r7
	mov r0, #0
	adc r0, r0, #0
	cmp r0, #0
	beq 225f
	ldr r1, [r11, #132]
	ldr r0, [r11, #36]
	add r1, r1, r0
	ldr r2, [r11, #52]
	add r4, r11, #64
	ldr r0, [r11, #120]
	add r4, r4, r0
	sub r4, r4, r2
	ldrb r0, [r1, #0]
	ldr r7, [r11, #56]
	and r0, r0, r7
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 227f
	b 228f
227:
229:
	ldrb r0, [r1, #0]
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 229b
228:
	ldr r0, [r11, #36]
	ldr r7, [r11, #52]
	add r0, r0, r7
	str r0, [r11, #36]
	add r4, r11, #64
	ldr r0, [r11, #120]
	add r4, r4, r0
	ldr r1, [r11, #48]
	ldr r2, [r11, #52]
	add r1, r1, r2
	mov r3, #0
	mov r6, #0
230:
	sub r4, r4, #1
	sub r1, r1, #1
	ldrb r0, [r4, #0]
	orr r6, r6, r0
	ldrb r5, [r1, #0]
	add r5, r5, r3
	sub r0, r0, r5
	lsr r0, r0, #31
	mov r3, r0
	subs r2, r2, #1
	bne 230b
	mov r0, #0
	sub r0, r0, r6
	orr r0, r0, r6
	lsr r0, r0, #31
	and r3, r3, r0
	cmp r3, #0
	bne 231f
	ldr r0, [r11, #44]
	subs r0, r0, #1
	str r0, [r11, #44]
	beq 233f
	b 234f
233:
	str r0, [r11, #60]
234:
	b 232f
231:
	mov r0, #1
	str r0, [r11, #60]
232:
	b 226f
225:
	mov r0, #2
	str r0, [r11, #60]
226:
	ldr r0, [r11, #60]
	cmp r0, #4
	beq 224b
	ldr r0, [r11, #60]
	cmp r0, #1
	beq 235f
	b 236f
235:
	ldr r0, [r11, #96]
	ldr r1, [r11, #100]
	ldr r2, [r11, #108]
	ldr r3, [r11, #112]
	ldr r4, [r11, #116]
	add r5, r11, #64
	ldr r6, [r11, #120]
	ldr r7, [r11, #124]
	ldr r8, [r11, #128]
	ldr r9, [r11, #140]
	ldr r10, [r11, #144]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_sign_prevalidated_umaal}
	ldr r4, [sp], #32
	str r0, [r11, #60]
	cmp r0, #0
	beq 237f
	b 238f
237:
	ldr r0, [r11, #40]
	subs r0, r0, #1
	str r0, [r11, #40]
	bne 239f
	b 240f
239:
	mov r0, #4
	str r0, [r11, #60]
240:
238:
236:
	ldr r0, [r11, #60]
	cmp r0, #4
	beq 223b
	b 222f
221:
	str r0, [r11, #60]
222:
	ldr r0, [r11, #60]
	cmp r0, #1
	bne 241f
	b 242f
241:
	ldr r1, [r11, #96]
	ldr r2, [r11, #100]
	mov r0, #0
243:
	strb r0, [r1, #0]
	add r1, r1, #1
	subs r2, r2, #1
	bne 243b
242:
	mov r0, #0
	str r0, [r11, #64]
	str r0, [r11, #68]
	str r0, [r11, #72]
	str r0, [r11, #76]
	str r0, [r11, #80]
	str r0, [r11, #84]
	str r0, [r11, #88]
	str r0, [r11, #92]
	ldr r4, [r11, #104]
	ldr r0, [r11, #36]
	str r0, [r4, #0]
	mov r0, #0
	str r0, [r4, #4]
	ldr r0, [r11, #60]
	ldr r4, [r11, #0]
	ldr r5, [r11, #4]
	ldr r6, [r11, #8]
	ldr r7, [r11, #12]
	ldr r8, [r11, #16]
	ldr r9, [r11, #20]
	ldr r10, [r11, #24]
	ldr lr, [r11, #32]
	ldr r11, [r11, #28]
	add sp, sp, #112
	sub sp, sp, #144
	add r12, sp, #0
	mov r2, #0
	mov r3, #4
244:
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
	bne 244b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #144
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_dsa_validate_private_key_umaal:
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
	ldr r4, [r12, #80]
	str r4, [r12, #88]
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
	bl {vg_dsa_parameters_256_20_umaal}
	mov r0, r12
	bl {vg_dsa_range_256_256_280_1}
	mov r0, r12
	bl {vg_dsa_minus_20_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_20_264_288}
	mov r0, r12
	bl {vg_dsa_range_20_264_304}
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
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
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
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
	ldr r11, [r12, #80]
	movw r8, #16
	add r8, r11, r8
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
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_5_umaal}
	mov r12, r11
	movw r11, #14944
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
	bl {vg_dsa_equal_256_l14944_280}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 227f
	mov r0, r12
	bl {vg_dsa_parameters_384_32_umaal}
	mov r0, r12
	bl {vg_dsa_range_384_256_280_1}
	mov r0, r12
	bl {vg_dsa_minus_32_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_32_264_288}
	mov r0, r12
	bl {vg_dsa_range_32_264_304}
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
229:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 229b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
230:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 230b
	ldr r11, [r12, #80]
	movw r8, #28
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
231:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 231b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
232:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 232b
	mov r11, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_pow_48_8_umaal}
	mov r12, r11
	movw r11, #14944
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
233:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 233b
	mov r0, r12
	bl {vg_dsa_equal_384_l14944_280}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 228f
227:
	mov r0, #0
228:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 234f
	mov r0, r12
	bl {vg_dsa_parameters_256_32_umaal}
	mov r0, r12
	bl {vg_dsa_range_256_256_280_1}
	mov r0, r12
	bl {vg_dsa_minus_32_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_32_264_288}
	mov r0, r12
	bl {vg_dsa_range_32_264_304}
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
236:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 236b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
237:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 237b
	ldr r11, [r12, #80]
	movw r8, #28
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
238:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 238b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
239:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 239b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_8_umaal}
	mov r12, r11
	movw r11, #14944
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
240:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 240b
	mov r0, r12
	bl {vg_dsa_equal_256_l14944_280}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 235f
234:
	mov r0, #0
235:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 241f
	mov r0, r12
	bl {vg_dsa_parameters_256_28_umaal}
	mov r0, r12
	bl {vg_dsa_range_256_256_280_1}
	mov r0, r12
	bl {vg_dsa_minus_28_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_28_264_288}
	mov r0, r12
	bl {vg_dsa_range_28_264_304}
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
243:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 243b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
244:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 244b
	ldr r11, [r12, #80]
	movw r8, #24
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
245:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 245b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
246:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 246b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7_umaal}
	mov r12, r11
	movw r11, #14944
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
247:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 247b
	mov r0, r12
	bl {vg_dsa_equal_256_l14944_280}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 242f
241:
	mov r0, #0
242:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 248f
	mov r0, r12
	bl {vg_dsa_parameters_128_20_umaal}
	mov r0, r12
	bl {vg_dsa_range_128_256_280_1}
	mov r0, r12
	bl {vg_dsa_minus_20_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_20_264_288}
	mov r0, r12
	bl {vg_dsa_range_20_264_304}
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
250:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 250b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
251:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 251b
	ldr r11, [r12, #80]
	movw r8, #16
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
252:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 252b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
253:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 253b
	mov r11, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_pow_16_5_umaal}
	mov r12, r11
	movw r11, #14944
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
254:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 254b
	mov r0, r12
	bl {vg_dsa_equal_128_l14944_280}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 249f
248:
	mov r0, #0
249:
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
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_dsa_derive_key_umaal:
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
	bl {vg_dsa_parameters_256_20_umaal}
	mov r0, r12
	bl {vg_dsa_range_20_264_304}
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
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
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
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
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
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
	ldr r11, [r12, #96]
	movw r4, #808
	add lr, r11, r4
	mov r4, #0
230:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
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
	bl {vg_dsa_parameters_384_32_umaal}
	mov r0, r12
	bl {vg_dsa_range_32_264_304}
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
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
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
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
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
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
	ldr r11, [r12, #96]
	movw r4, #1216
	add lr, r11, r4
	mov r4, #0
241:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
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
	bl {vg_dsa_parameters_256_32_umaal}
	mov r0, r12
	bl {vg_dsa_range_32_264_304}
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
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
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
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
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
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
	ldr r11, [r12, #96]
	movw r4, #832
	add lr, r11, r4
	mov r4, #0
252:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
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
	bl {vg_dsa_parameters_256_28_umaal}
	mov r0, r12
	bl {vg_dsa_range_28_264_304}
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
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
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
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
	ldr r11, [r12, #88]
	movw r8, #24
	add r8, r11, r8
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
	ldr r11, [r12, #96]
	movw r4, #824
	add lr, r11, r4
	mov r4, #0
263:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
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
	bl {vg_dsa_parameters_128_20_umaal}
	mov r0, r12
	bl {vg_dsa_range_20_264_304}
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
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
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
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
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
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
	ldr r11, [r12, #96]
	movw r4, #424
	add lr, r11, r4
	mov r4, #0
274:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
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
	ldr r11, [r12, #156]
	ldr lr, [r12, #160]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_dsa_generate_key_umaal:
	sub sp, sp, #112
	add r12, sp, #0
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	mov r11, r12
	str r0, [r11, #96]
	str r1, [r11, #100]
	str r2, [r11, #104]
	str r3, [r11, #108]
	mov r0, #0
	str r0, [r11, #36]
	str r0, [r11, #60]
	ldr r0, [r11, #108]
	ldr r1, [r11, #112]
	ldr r2, [r11, #116]
	ldr r3, [r11, #120]
	ldr r4, [r11, #132]
	ldr r5, [r11, #136]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters_umaal}
	ldr r4, [sp], #32
	cmp r0, #0
	beq 20f
	mov r0, #0
	str r0, [r11, #64]
	str r0, [r11, #68]
	str r0, [r11, #72]
	str r0, [r11, #76]
	str r0, [r11, #80]
	str r0, [r11, #84]
	str r0, [r11, #88]
	str r0, [r11, #92]
	ldr r1, [r11, #108]
	ldr r0, [r11, #116]
	add r1, r1, r0
	ldr r2, [r11, #120]
	mov r3, #0
	mov r4, #0
21:
	ldrb r0, [r1, #0]
	cmp r3, #0
	beq 22f
	b 23f
22:
	cmp r0, #0
	bne 24f
	b 25f
24:
	mov r3, r2
	mov r4, r0
25:
23:
	add r1, r1, #1
	subs r2, r2, #1
	bne 21b
	ldr r1, [r11, #108]
	ldr r0, [r11, #116]
	add r1, r1, r0
	ldr r0, [r11, #120]
	add r1, r1, r0
	sub r1, r1, r3
	str r1, [r11, #48]
	str r3, [r11, #52]
	mov r5, #255
	lsr r0, r4, #7
	cmp r0, #0
	beq 26f
	b 27f
26:
	mov r5, #127
27:
	lsr r0, r4, #6
	cmp r0, #0
	beq 28f
	b 29f
28:
	mov r5, #63
29:
	lsr r0, r4, #5
	cmp r0, #0
	beq 210f
	b 211f
210:
	mov r5, #31
211:
	lsr r0, r4, #4
	cmp r0, #0
	beq 212f
	b 213f
212:
	mov r5, #15
213:
	lsr r0, r4, #3
	cmp r0, #0
	beq 214f
	b 215f
214:
	mov r5, #7
215:
	lsr r0, r4, #2
	cmp r0, #0
	beq 216f
	b 217f
216:
	mov r5, #3
217:
	lsr r0, r4, #1
	cmp r0, #0
	beq 218f
	b 219f
218:
	mov r5, #1
219:
	str r5, [r11, #56]
	lsr r0, r3, #1
	lsr r7, r4, #1
	orr r0, r0, r7
	cmp r0, #0
	beq 220f
	mov r0, #1
	b 221f
220:
	mov r0, #0
221:
	mov r0, #128
	str r0, [r11, #44]
	mov r0, #4
	str r0, [r11, #60]
222:
	ldr r0, [r11, #128]
	ldr r7, [r11, #36]
	sub r0, r0, r7
	ldr r7, [r11, #52]
	subs r0, r0, r7
	mov r0, #0
	adc r0, r0, #0
	cmp r0, #0
	beq 223f
	ldr r1, [r11, #124]
	ldr r0, [r11, #36]
	add r1, r1, r0
	ldr r2, [r11, #52]
	add r4, r11, #64
	ldr r0, [r11, #120]
	add r4, r4, r0
	sub r4, r4, r2
	ldrb r0, [r1, #0]
	ldr r7, [r11, #56]
	and r0, r0, r7
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 225f
	b 226f
225:
227:
	ldrb r0, [r1, #0]
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 227b
226:
	ldr r0, [r11, #36]
	ldr r7, [r11, #52]
	add r0, r0, r7
	str r0, [r11, #36]
	add r4, r11, #64
	ldr r0, [r11, #120]
	add r4, r4, r0
	ldr r1, [r11, #48]
	ldr r2, [r11, #52]
	add r1, r1, r2
	mov r3, #0
	mov r6, #0
228:
	sub r4, r4, #1
	sub r1, r1, #1
	ldrb r0, [r4, #0]
	orr r6, r6, r0
	ldrb r5, [r1, #0]
	add r5, r5, r3
	sub r0, r0, r5
	lsr r0, r0, #31
	mov r3, r0
	subs r2, r2, #1
	bne 228b
	mov r0, #0
	sub r0, r0, r6
	orr r0, r0, r6
	lsr r0, r0, #31
	and r3, r3, r0
	cmp r3, #0
	bne 229f
	ldr r0, [r11, #44]
	subs r0, r0, #1
	str r0, [r11, #44]
	beq 231f
	b 232f
231:
	str r0, [r11, #60]
232:
	b 230f
229:
	mov r0, #1
	str r0, [r11, #60]
230:
	b 224f
223:
	mov r0, #2
	str r0, [r11, #60]
224:
	ldr r0, [r11, #60]
	cmp r0, #4
	beq 222b
	ldr r0, [r11, #60]
	cmp r0, #1
	beq 233f
	b 234f
233:
	ldr r0, [r11, #96]
	ldr r1, [r11, #100]
	ldr r2, [r11, #108]
	ldr r3, [r11, #112]
	ldr r4, [r11, #116]
	add r5, r11, #64
	ldr r6, [r11, #120]
	ldr r7, [r11, #132]
	ldr r8, [r11, #136]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_derive_key_checked_umaal}
	ldr r4, [sp], #32
	str r0, [r11, #60]
234:
20:
	ldr r0, [r11, #60]
	cmp r0, #1
	bne 235f
	b 236f
235:
	ldr r1, [r11, #96]
	ldr r2, [r11, #100]
	mov r0, #0
237:
	strb r0, [r1, #0]
	add r1, r1, #1
	subs r2, r2, #1
	bne 237b
236:
	mov r0, #0
	str r0, [r11, #64]
	str r0, [r11, #68]
	str r0, [r11, #72]
	str r0, [r11, #76]
	str r0, [r11, #80]
	str r0, [r11, #84]
	str r0, [r11, #88]
	str r0, [r11, #92]
	ldr r4, [r11, #104]
	ldr r0, [r11, #36]
	str r0, [r4, #0]
	mov r0, #0
	str r0, [r4, #4]
	ldr r0, [r11, #60]
	ldr r4, [r11, #0]
	ldr r5, [r11, #4]
	ldr r6, [r11, #8]
	ldr r7, [r11, #12]
	ldr r8, [r11, #16]
	ldr r9, [r11, #20]
	ldr r10, [r11, #24]
	ldr lr, [r11, #32]
	ldr r11, [r11, #28]
	add sp, sp, #112
	sub sp, sp, #144
	add r12, sp, #0
	mov r2, #0
	mov r3, #4
238:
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
	bne 238b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #144
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_dsa_validate_public_key_umaal:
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
	mov r0, r12
	bl {vg_dsa_shape_256_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 220f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #788
	bl {vg_dsa_public_validate_256_20_umaal}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 222f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #1184
	bl {vg_dsa_public_validate_384_32_umaal}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 223f
222:
	mov r0, #0
223:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 224f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #800
	bl {vg_dsa_public_validate_256_32_umaal}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 225f
224:
	mov r0, #0
225:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 226f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #796
	bl {vg_dsa_public_validate_256_28_umaal}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 227f
226:
	mov r0, #0
227:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 228f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #404
	bl {vg_dsa_public_validate_128_20_umaal}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 229f
228:
	mov r0, #0
229:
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
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_dsa_verify_prevalidated_umaal:
	ldr r12, [sp, #16]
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
	ldr r4, [sp, #0]
	str r4, [r12, #84]
	ldr r4, [sp, #8]
	str r4, [r12, #92]
	ldr r4, [sp, #12]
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
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_verify_scalars_20_umaal}
	mov r12, r11
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
222:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 222b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7932
	add r9, r12, r9
223:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 223b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
224:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 224b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
225:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 225b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
226:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 226b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
227:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 227b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
228:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 228b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32_umaal}
	mov r12, r4
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_table2_32_umaal}
	mov r12, r11
	movw lr, #48
229:
	movw r1, #7912
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #3160
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	subs lr, lr, #1
	bne 229b
	mov r11, r12
	mov r0, r12
	movw r1, #80
	bl {vg_dsa_pow2_32_8_umaal}
	mov r12, r11
	movw r11, #14944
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
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
231:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 231b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
232:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 232b
	mov r0, r12
	bl {vg_dsa_equal_20_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 233f
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_verify_scalars_32_umaal}
	mov r12, r11
	ldr r11, [r12, #76]
	movw r8, #380
	add r8, r11, r8
	movw r10, #11232
	add r10, r12, r10
	movw r9, #11616
	add r9, r12, r9
235:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 235b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #11624
	add r10, r12, r10
	movw r9, #11656
	add r9, r12, r9
236:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 236b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
237:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 237b
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
238:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 238b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
239:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 239b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
240:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 240b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
241:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 241b
	mov r4, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_context_48_umaal}
	mov r12, r4
	movw r11, #3784
	add r11, r12, r11
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
242:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 242b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #2608
	add r10, r12, r10
	movw r9, #2992
	add r9, r12, r9
243:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 243b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #4960
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
244:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 244b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
245:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 245b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
246:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 246b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #5352
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
247:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 247b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #11232
	add r10, r12, r10
	movw r9, #11616
	add r9, r12, r9
248:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 248b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
249:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 249b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #6528
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
250:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 250b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
251:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 251b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
252:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 252b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #5744
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
253:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 253b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
254:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 254b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
255:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 255b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #6136
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
256:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 256b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
257:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 257b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
258:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 258b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #6920
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
259:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 259b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
260:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 260b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
261:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 261b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #7312
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
262:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 262b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
263:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 263b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
264:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 264b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #7704
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
265:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 265b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
266:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 266b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
267:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 267b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #8096
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
268:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 268b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
269:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 269b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
270:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 270b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #8488
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
271:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 271b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
272:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 272b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
273:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 273b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #8880
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
274:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 274b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
275:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 275b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
276:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 276b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #9272
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
277:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 277b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
278:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 278b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
279:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 279b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #9664
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
280:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 280b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
281:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 281b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
282:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 282b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #10056
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
283:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 283b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
284:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 284b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
285:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 285b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #10448
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
286:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 286b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
287:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 287b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
288:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 288b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #10840
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
289:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 289b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #1816
	add r9, r12, r9
	mov r7, #0
290:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 290b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3000
	add r1, r12, r1
291:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #2608
	add r8, r12, r8
	movw r9, #2992
	add r9, r12, r9
292:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 292b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
293:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 293b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #3384
	add r9, r12, r9
	cmp r1, r9
	bne 291b
	mov r3, #1
	mov r2, #1
	movw r10, #1424
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
294:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 294b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1424
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1808
	add r9, r12, r9
295:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 295b
	movw lr, #128
	.p2align 6
296:
	movw r10, #1040
	add r10, r12, r10
	movw r9, #1816
	add r9, r12, r9
	mov r7, #0
297:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 297b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
298:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
299:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 299b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2100:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2100b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 298b
	mov r3, #1
	mov r2, #1
	movw r10, #1424
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2101:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2101b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1424
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1808
	add r9, r12, r9
2102:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2102b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #1816
	add r9, r12, r9
	mov r7, #0
2103:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2103b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2104:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2105:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2105b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2106:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2106b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2104b
	mov r3, #1
	mov r2, #1
	movw r10, #1424
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2107:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2107b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1424
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1808
	add r9, r12, r9
2108:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2108b
	movw r1, #11624
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #4568
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	eor r3, r2, #0
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #4960
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2109:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2109b
	eor r3, r2, #1
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #5352
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2110:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2110b
	eor r3, r2, #2
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #5744
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2111:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2111b
	eor r3, r2, #3
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #6136
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2112:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2112b
	eor r3, r2, #4
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #6528
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2113:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2113b
	eor r3, r2, #5
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #6920
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2114:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2114b
	eor r3, r2, #6
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #7312
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2115:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2115b
	eor r3, r2, #7
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #7704
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2116:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2116b
	eor r3, r2, #8
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #8096
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2117:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2117b
	eor r3, r2, #9
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #8488
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2118:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2118b
	eor r3, r2, #10
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #8880
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2119:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2119b
	eor r3, r2, #11
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #9272
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2120:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2120b
	eor r3, r2, #12
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #9664
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2121:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2121b
	eor r3, r2, #13
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #10056
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2122:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2122b
	eor r3, r2, #14
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #10448
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2123:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2123b
	eor r3, r2, #15
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #10840
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2124:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2124b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #1816
	add r9, r12, r9
	mov r7, #0
2125:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2125b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2126:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #4176
	add r8, r12, r8
	movw r9, #4560
	add r9, r12, r9
2127:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2127b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2128:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2128b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2126b
	mov r3, #1
	mov r2, #1
	movw r10, #1424
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2129:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2129b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1424
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1808
	add r9, r12, r9
2130:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2130b
	subs lr, lr, #1
	bne 296b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #1816
	add r9, r12, r9
	mov r7, #0
2131:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2131b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2132:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #2608
	add r8, r12, r8
	movw r9, #2992
	add r9, r12, r9
2133:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2133b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2134:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2134b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2132b
	mov r3, #1
	mov r2, #1
	movw r10, #1424
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2135:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2135b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1424
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1808
	add r9, r12, r9
2136:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2136b
	movw r11, #14944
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
2137:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2137b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2138:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2138b
	movw r11, #14944
	add r11, r12, r11
	movw lr, #384
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2139:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2139b
	mov r0, r12
	bl {vg_dsa_equal_32_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 234f
233:
	mov r0, #0
234:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2140f
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_verify_scalars_32_umaal}
	mov r12, r11
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
2142:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2142b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7944
	add r9, r12, r9
2143:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2143b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2144:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2144b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2145:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2145b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2146:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2146b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
2147:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2147b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2148:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2148b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32_umaal}
	mov r12, r4
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_table2_32_umaal}
	mov r12, r11
	mov r11, r12
	mov r0, r12
	movw r1, #128
	bl {vg_dsa_pow2_32_8_umaal}
	mov r12, r11
	movw r11, #14944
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
2149:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2149b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2150:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2150b
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2151:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2151b
	mov r0, r12
	bl {vg_dsa_equal_32_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2141f
2140:
	mov r0, #0
2141:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2152f
	mov r0, r12
	bl {vg_dsa_minus_28_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_28_264_296}
	mov r0, r12
	bl {vg_dsa_range_28_264_s}
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2154:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2154b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2155:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2155b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14912
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2156:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2156b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_7_umaal}
	mov r12, r11
	movw r11, #14784
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2157:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2157b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2158:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2158b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14880
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2159:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2159b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2160:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2160b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14880
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2161:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2161b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2162:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2162b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2163:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2163b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2164:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2164b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2165:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2165b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2166:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2166b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r11
	movw r11, #14848
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2167:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2167b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
2168:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2168b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7940
	add r9, r12, r9
2169:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2169b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2170:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2170b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2171:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2171b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2172:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2172b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
2173:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2173b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2174:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2174b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32_umaal}
	mov r12, r4
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_table2_32_umaal}
	mov r12, r11
	movw lr, #16
2175:
	movw r1, #7912
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #3160
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	subs lr, lr, #1
	bne 2175b
	mov r11, r12
	mov r0, r12
	movw r1, #112
	bl {vg_dsa_pow2_32_8_umaal}
	mov r12, r11
	movw r11, #14944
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
2176:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2176b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2177:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2177b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2178:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2178b
	mov r0, r12
	bl {vg_dsa_equal_28_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2153f
2152:
	mov r0, #0
2153:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2179f
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_verify_scalars_20_umaal}
	mov r12, r11
	ldr r11, [r12, #76]
	movw r8, #124
	add r8, r11, r8
	movw r10, #4064
	add r10, r12, r10
	movw r9, #4192
	add r9, r12, r9
2181:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2181b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #4200
	add r10, r12, r10
	movw r9, #4220
	add r9, r12, r9
2182:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2182b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2183:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2183b
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2184:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2184b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2185:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2185b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
2186:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2186b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2187:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2187b
	mov r4, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_context_16_umaal}
	mov r12, r4
	movw r11, #1480
	add r11, r12, r11
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2188:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2188b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #1072
	add r10, r12, r10
	movw r9, #1200
	add r9, r12, r9
2189:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2189b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #1888
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2190:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2190b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2191:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2191b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2192:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2192b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #2024
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2193:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2193b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #4064
	add r10, r12, r10
	movw r9, #4192
	add r9, r12, r9
2194:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2194b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2195:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2195b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #2432
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2196:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2196b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2197:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2197b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2198:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2198b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #2160
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2199:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2199b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2200:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2200b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2201:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2201b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #2296
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2202:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2202b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2203:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2203b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2204:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2204b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #2568
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2205:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2205b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2206:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2206b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2207:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2207b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #2704
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2208:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2208b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2209:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2209b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2210:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2210b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #2840
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2211:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2211b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2212:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2212b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2213:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2213b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #2976
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2214:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2214b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2215:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2215b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2216:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2216b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #3112
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2217:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2217b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2218:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2218b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2219:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2219b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #3248
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2220:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2220b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2221:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2221b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2222:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2222b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #3384
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2223:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2223b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2224:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2224b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2225:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2225b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #3520
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2226:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2226b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2227:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2227b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2228:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2228b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #3656
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2229:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2229b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2230:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2230b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2231:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2231b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #3792
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2232:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2232b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2233:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2233b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2234:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2234b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #3928
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2235:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2235b
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2236:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2236b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #528
	add r0, r12, r0
	movw r1, #1208
	add r1, r12, r1
2237:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1072
	add r8, r12, r8
	movw r9, #1200
	add r9, r12, r9
2238:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2238b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2239:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2239b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1336
	add r9, r12, r9
	cmp r1, r9
	bne 2237b
	mov r3, #1
	mov r2, #1
	movw r10, #656
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2240:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2240b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #656
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #784
	add r9, r12, r9
2241:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2241b
	movw lr, #80
	.p2align 6
2242:
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2243:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2243b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2244:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2245:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2245b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2246:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2246b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2244b
	mov r3, #1
	mov r2, #1
	movw r10, #656
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2247:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2247b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #656
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #784
	add r9, r12, r9
2248:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2248b
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2249:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2249b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2250:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2251:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2251b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2252:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2252b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2250b
	mov r3, #1
	mov r2, #1
	movw r10, #656
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2253:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2253b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #656
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #784
	add r9, r12, r9
2254:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2254b
	movw r1, #4200
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	lsl r6, r2, #2
	movw r1, #1752
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	orr r2, r2, r6
	eor r3, r2, #0
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #1888
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2255:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2255b
	eor r3, r2, #1
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2024
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2256:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2256b
	eor r3, r2, #2
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2160
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2257:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2257b
	eor r3, r2, #3
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2296
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2258:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2258b
	eor r3, r2, #4
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2432
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2259:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2259b
	eor r3, r2, #5
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2568
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2260:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2260b
	eor r3, r2, #6
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2704
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2261:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2261b
	eor r3, r2, #7
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2840
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2262:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2262b
	eor r3, r2, #8
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2976
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2263:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2263b
	eor r3, r2, #9
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3112
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2264:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2264b
	eor r3, r2, #10
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3248
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2265:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2265b
	eor r3, r2, #11
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3384
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2266:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2266b
	eor r3, r2, #12
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3520
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2267:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2267b
	eor r3, r2, #13
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3656
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2268:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2268b
	eor r3, r2, #14
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3792
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2269:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2269b
	eor r3, r2, #15
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3928
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2270:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2270b
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2271:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2271b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2272:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1616
	add r8, r12, r8
	movw r9, #1744
	add r9, r12, r9
2273:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2273b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2274:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2274b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2272b
	mov r3, #1
	mov r2, #1
	movw r10, #656
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2275:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2275b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #656
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #784
	add r9, r12, r9
2276:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2276b
	subs lr, lr, #1
	bne 2242b
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2277:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2277b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2278:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1072
	add r8, r12, r8
	movw r9, #1200
	add r9, r12, r9
2279:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2279b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2280:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2280b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2278b
	mov r3, #1
	mov r2, #1
	movw r10, #656
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2281:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2281b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #656
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #784
	add r9, r12, r9
2282:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2282b
	movw r11, #14944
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
2283:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2283b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2284:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2284b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #128
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2285:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2285b
	mov r0, r12
	bl {vg_dsa_equal_20_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2180f
2179:
	mov r0, #0
2180:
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
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_dsa_sign_random_prevalidated:
	sub sp, sp, #112
	add r12, sp, #0
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	mov r11, r12
	str r0, [r11, #96]
	str r1, [r11, #100]
	str r2, [r11, #104]
	str r3, [r11, #108]
	mov r0, #0
	str r0, [r11, #36]
	mov r0, #8
	str r0, [r11, #40]
	mov r0, #0
	str r0, [r11, #64]
	str r0, [r11, #68]
	str r0, [r11, #72]
	str r0, [r11, #76]
	str r0, [r11, #80]
	str r0, [r11, #84]
	str r0, [r11, #88]
	str r0, [r11, #92]
	ldr r1, [r11, #108]
	ldr r0, [r11, #116]
	add r1, r1, r0
	ldr r2, [r11, #120]
	mov r3, #0
	mov r4, #0
20:
	ldrb r0, [r1, #0]
	cmp r3, #0
	beq 21f
	b 22f
21:
	cmp r0, #0
	bne 23f
	b 24f
23:
	mov r3, r2
	mov r4, r0
24:
22:
	add r1, r1, #1
	subs r2, r2, #1
	bne 20b
	ldr r1, [r11, #108]
	ldr r0, [r11, #116]
	add r1, r1, r0
	ldr r0, [r11, #120]
	add r1, r1, r0
	sub r1, r1, r3
	str r1, [r11, #48]
	str r3, [r11, #52]
	mov r5, #255
	lsr r0, r4, #7
	cmp r0, #0
	beq 25f
	b 26f
25:
	mov r5, #127
26:
	lsr r0, r4, #6
	cmp r0, #0
	beq 27f
	b 28f
27:
	mov r5, #63
28:
	lsr r0, r4, #5
	cmp r0, #0
	beq 29f
	b 210f
29:
	mov r5, #31
210:
	lsr r0, r4, #4
	cmp r0, #0
	beq 211f
	b 212f
211:
	mov r5, #15
212:
	lsr r0, r4, #3
	cmp r0, #0
	beq 213f
	b 214f
213:
	mov r5, #7
214:
	lsr r0, r4, #2
	cmp r0, #0
	beq 215f
	b 216f
215:
	mov r5, #3
216:
	lsr r0, r4, #1
	cmp r0, #0
	beq 217f
	b 218f
217:
	mov r5, #1
218:
	str r5, [r11, #56]
	lsr r0, r3, #1
	lsr r7, r4, #1
	orr r0, r0, r7
	cmp r0, #0
	beq 219f
	mov r0, #1
	b 220f
219:
	mov r0, #0
220:
	cmp r0, #0
	beq 221f
223:
	mov r0, #128
	str r0, [r11, #44]
	mov r0, #4
	str r0, [r11, #60]
224:
	ldr r0, [r11, #136]
	ldr r7, [r11, #36]
	sub r0, r0, r7
	ldr r7, [r11, #52]
	subs r0, r0, r7
	mov r0, #0
	adc r0, r0, #0
	cmp r0, #0
	beq 225f
	ldr r1, [r11, #132]
	ldr r0, [r11, #36]
	add r1, r1, r0
	ldr r2, [r11, #52]
	add r4, r11, #64
	ldr r0, [r11, #120]
	add r4, r4, r0
	sub r4, r4, r2
	ldrb r0, [r1, #0]
	ldr r7, [r11, #56]
	and r0, r0, r7
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 227f
	b 228f
227:
229:
	ldrb r0, [r1, #0]
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 229b
228:
	ldr r0, [r11, #36]
	ldr r7, [r11, #52]
	add r0, r0, r7
	str r0, [r11, #36]
	add r4, r11, #64
	ldr r0, [r11, #120]
	add r4, r4, r0
	ldr r1, [r11, #48]
	ldr r2, [r11, #52]
	add r1, r1, r2
	mov r3, #0
	mov r6, #0
230:
	sub r4, r4, #1
	sub r1, r1, #1
	ldrb r0, [r4, #0]
	orr r6, r6, r0
	ldrb r5, [r1, #0]
	add r5, r5, r3
	sub r0, r0, r5
	lsr r0, r0, #31
	mov r3, r0
	subs r2, r2, #1
	bne 230b
	mov r0, #0
	sub r0, r0, r6
	orr r0, r0, r6
	lsr r0, r0, #31
	and r3, r3, r0
	cmp r3, #0
	bne 231f
	ldr r0, [r11, #44]
	subs r0, r0, #1
	str r0, [r11, #44]
	beq 233f
	b 234f
233:
	str r0, [r11, #60]
234:
	b 232f
231:
	mov r0, #1
	str r0, [r11, #60]
232:
	b 226f
225:
	mov r0, #2
	str r0, [r11, #60]
226:
	ldr r0, [r11, #60]
	cmp r0, #4
	beq 224b
	ldr r0, [r11, #60]
	cmp r0, #1
	beq 235f
	b 236f
235:
	ldr r0, [r11, #96]
	ldr r1, [r11, #100]
	ldr r2, [r11, #108]
	ldr r3, [r11, #112]
	ldr r4, [r11, #116]
	add r5, r11, #64
	ldr r6, [r11, #120]
	ldr r7, [r11, #124]
	ldr r8, [r11, #128]
	ldr r9, [r11, #140]
	ldr r10, [r11, #144]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_sign_prevalidated}
	ldr r4, [sp], #32
	str r0, [r11, #60]
	cmp r0, #0
	beq 237f
	b 238f
237:
	ldr r0, [r11, #40]
	subs r0, r0, #1
	str r0, [r11, #40]
	bne 239f
	b 240f
239:
	mov r0, #4
	str r0, [r11, #60]
240:
238:
236:
	ldr r0, [r11, #60]
	cmp r0, #4
	beq 223b
	b 222f
221:
	str r0, [r11, #60]
222:
	ldr r0, [r11, #60]
	cmp r0, #1
	bne 241f
	b 242f
241:
	ldr r1, [r11, #96]
	ldr r2, [r11, #100]
	mov r0, #0
243:
	strb r0, [r1, #0]
	add r1, r1, #1
	subs r2, r2, #1
	bne 243b
242:
	mov r0, #0
	str r0, [r11, #64]
	str r0, [r11, #68]
	str r0, [r11, #72]
	str r0, [r11, #76]
	str r0, [r11, #80]
	str r0, [r11, #84]
	str r0, [r11, #88]
	str r0, [r11, #92]
	ldr r4, [r11, #104]
	ldr r0, [r11, #36]
	str r0, [r4, #0]
	mov r0, #0
	str r0, [r4, #4]
	ldr r0, [r11, #60]
	ldr r4, [r11, #0]
	ldr r5, [r11, #4]
	ldr r6, [r11, #8]
	ldr r7, [r11, #12]
	ldr r8, [r11, #16]
	ldr r9, [r11, #20]
	ldr r10, [r11, #24]
	ldr lr, [r11, #32]
	ldr r11, [r11, #28]
	add sp, sp, #112
	sub sp, sp, #144
	add r12, sp, #0
	mov r2, #0
	mov r3, #4
244:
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
	bne 244b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #144
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_dsa_validate_private_key:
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
	ldr r4, [r12, #80]
	str r4, [r12, #88]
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
	bl {vg_dsa_range_256_256_280_1}
	mov r0, r12
	bl {vg_dsa_minus_20_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_20_264_288}
	mov r0, r12
	bl {vg_dsa_range_20_264_304}
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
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
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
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
	ldr r11, [r12, #80]
	movw r8, #16
	add r8, r11, r8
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
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_5}
	mov r12, r11
	movw r11, #14944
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
	bl {vg_dsa_equal_256_l14944_280}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 227f
	mov r0, r12
	bl {vg_dsa_parameters_384_32}
	mov r0, r12
	bl {vg_dsa_range_384_256_280_1}
	mov r0, r12
	bl {vg_dsa_minus_32_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_32_264_288}
	mov r0, r12
	bl {vg_dsa_range_32_264_304}
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
229:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 229b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
230:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 230b
	ldr r11, [r12, #80]
	movw r8, #28
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
231:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 231b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
232:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 232b
	mov r11, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_pow_48_8}
	mov r12, r11
	movw r11, #14944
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
233:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 233b
	mov r0, r12
	bl {vg_dsa_equal_384_l14944_280}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 228f
227:
	mov r0, #0
228:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 234f
	mov r0, r12
	bl {vg_dsa_parameters_256_32}
	mov r0, r12
	bl {vg_dsa_range_256_256_280_1}
	mov r0, r12
	bl {vg_dsa_minus_32_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_32_264_288}
	mov r0, r12
	bl {vg_dsa_range_32_264_304}
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
236:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 236b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
237:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 237b
	ldr r11, [r12, #80]
	movw r8, #28
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
238:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 238b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
239:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 239b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_8}
	mov r12, r11
	movw r11, #14944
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
240:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 240b
	mov r0, r12
	bl {vg_dsa_equal_256_l14944_280}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 235f
234:
	mov r0, #0
235:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 241f
	mov r0, r12
	bl {vg_dsa_parameters_256_28}
	mov r0, r12
	bl {vg_dsa_range_256_256_280_1}
	mov r0, r12
	bl {vg_dsa_minus_28_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_28_264_288}
	mov r0, r12
	bl {vg_dsa_range_28_264_304}
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
243:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 243b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
244:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 244b
	ldr r11, [r12, #80]
	movw r8, #24
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
245:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 245b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
246:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 246b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7}
	mov r12, r11
	movw r11, #14944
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
247:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 247b
	mov r0, r12
	bl {vg_dsa_equal_256_l14944_280}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 242f
241:
	mov r0, #0
242:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 248f
	mov r0, r12
	bl {vg_dsa_parameters_128_20}
	mov r0, r12
	bl {vg_dsa_range_128_256_280_1}
	mov r0, r12
	bl {vg_dsa_minus_20_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_20_264_288}
	mov r0, r12
	bl {vg_dsa_range_20_264_304}
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
250:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 250b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
251:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 251b
	ldr r11, [r12, #80]
	movw r8, #16
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
252:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 252b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
253:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 253b
	mov r11, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_pow_16_5}
	mov r12, r11
	movw r11, #14944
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
254:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 254b
	mov r0, r12
	bl {vg_dsa_equal_128_l14944_280}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 249f
248:
	mov r0, #0
249:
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
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_dsa_derive_key:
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
	bl {vg_dsa_parameters_256_20}
	mov r0, r12
	bl {vg_dsa_range_20_264_304}
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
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
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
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
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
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
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_5}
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
	ldr r11, [r12, #96]
	movw r4, #808
	add lr, r11, r4
	mov r4, #0
230:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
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
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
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
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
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
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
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
	mov r11, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_pow_48_8}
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
	ldr r11, [r12, #96]
	movw r4, #1216
	add lr, r11, r4
	mov r4, #0
241:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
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
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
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
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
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
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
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
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_8}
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
	ldr r11, [r12, #96]
	movw r4, #832
	add lr, r11, r4
	mov r4, #0
252:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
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
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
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
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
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
	ldr r11, [r12, #88]
	movw r8, #24
	add r8, r11, r8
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
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7}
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
	ldr r11, [r12, #96]
	movw r4, #824
	add lr, r11, r4
	mov r4, #0
263:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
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
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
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
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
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
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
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
	mov r11, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_pow_16_5}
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
	ldr r11, [r12, #96]
	movw r4, #424
	add lr, r11, r4
	mov r4, #0
274:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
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
	ldr r11, [r12, #156]
	ldr lr, [r12, #160]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_dsa_generate_key:
	sub sp, sp, #112
	add r12, sp, #0
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	mov r11, r12
	str r0, [r11, #96]
	str r1, [r11, #100]
	str r2, [r11, #104]
	str r3, [r11, #108]
	mov r0, #0
	str r0, [r11, #36]
	str r0, [r11, #60]
	ldr r0, [r11, #108]
	ldr r1, [r11, #112]
	ldr r2, [r11, #116]
	ldr r3, [r11, #120]
	ldr r4, [r11, #132]
	ldr r5, [r11, #136]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters}
	ldr r4, [sp], #32
	cmp r0, #0
	beq 20f
	mov r0, #0
	str r0, [r11, #64]
	str r0, [r11, #68]
	str r0, [r11, #72]
	str r0, [r11, #76]
	str r0, [r11, #80]
	str r0, [r11, #84]
	str r0, [r11, #88]
	str r0, [r11, #92]
	ldr r1, [r11, #108]
	ldr r0, [r11, #116]
	add r1, r1, r0
	ldr r2, [r11, #120]
	mov r3, #0
	mov r4, #0
21:
	ldrb r0, [r1, #0]
	cmp r3, #0
	beq 22f
	b 23f
22:
	cmp r0, #0
	bne 24f
	b 25f
24:
	mov r3, r2
	mov r4, r0
25:
23:
	add r1, r1, #1
	subs r2, r2, #1
	bne 21b
	ldr r1, [r11, #108]
	ldr r0, [r11, #116]
	add r1, r1, r0
	ldr r0, [r11, #120]
	add r1, r1, r0
	sub r1, r1, r3
	str r1, [r11, #48]
	str r3, [r11, #52]
	mov r5, #255
	lsr r0, r4, #7
	cmp r0, #0
	beq 26f
	b 27f
26:
	mov r5, #127
27:
	lsr r0, r4, #6
	cmp r0, #0
	beq 28f
	b 29f
28:
	mov r5, #63
29:
	lsr r0, r4, #5
	cmp r0, #0
	beq 210f
	b 211f
210:
	mov r5, #31
211:
	lsr r0, r4, #4
	cmp r0, #0
	beq 212f
	b 213f
212:
	mov r5, #15
213:
	lsr r0, r4, #3
	cmp r0, #0
	beq 214f
	b 215f
214:
	mov r5, #7
215:
	lsr r0, r4, #2
	cmp r0, #0
	beq 216f
	b 217f
216:
	mov r5, #3
217:
	lsr r0, r4, #1
	cmp r0, #0
	beq 218f
	b 219f
218:
	mov r5, #1
219:
	str r5, [r11, #56]
	lsr r0, r3, #1
	lsr r7, r4, #1
	orr r0, r0, r7
	cmp r0, #0
	beq 220f
	mov r0, #1
	b 221f
220:
	mov r0, #0
221:
	mov r0, #128
	str r0, [r11, #44]
	mov r0, #4
	str r0, [r11, #60]
222:
	ldr r0, [r11, #128]
	ldr r7, [r11, #36]
	sub r0, r0, r7
	ldr r7, [r11, #52]
	subs r0, r0, r7
	mov r0, #0
	adc r0, r0, #0
	cmp r0, #0
	beq 223f
	ldr r1, [r11, #124]
	ldr r0, [r11, #36]
	add r1, r1, r0
	ldr r2, [r11, #52]
	add r4, r11, #64
	ldr r0, [r11, #120]
	add r4, r4, r0
	sub r4, r4, r2
	ldrb r0, [r1, #0]
	ldr r7, [r11, #56]
	and r0, r0, r7
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 225f
	b 226f
225:
227:
	ldrb r0, [r1, #0]
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 227b
226:
	ldr r0, [r11, #36]
	ldr r7, [r11, #52]
	add r0, r0, r7
	str r0, [r11, #36]
	add r4, r11, #64
	ldr r0, [r11, #120]
	add r4, r4, r0
	ldr r1, [r11, #48]
	ldr r2, [r11, #52]
	add r1, r1, r2
	mov r3, #0
	mov r6, #0
228:
	sub r4, r4, #1
	sub r1, r1, #1
	ldrb r0, [r4, #0]
	orr r6, r6, r0
	ldrb r5, [r1, #0]
	add r5, r5, r3
	sub r0, r0, r5
	lsr r0, r0, #31
	mov r3, r0
	subs r2, r2, #1
	bne 228b
	mov r0, #0
	sub r0, r0, r6
	orr r0, r0, r6
	lsr r0, r0, #31
	and r3, r3, r0
	cmp r3, #0
	bne 229f
	ldr r0, [r11, #44]
	subs r0, r0, #1
	str r0, [r11, #44]
	beq 231f
	b 232f
231:
	str r0, [r11, #60]
232:
	b 230f
229:
	mov r0, #1
	str r0, [r11, #60]
230:
	b 224f
223:
	mov r0, #2
	str r0, [r11, #60]
224:
	ldr r0, [r11, #60]
	cmp r0, #4
	beq 222b
	ldr r0, [r11, #60]
	cmp r0, #1
	beq 233f
	b 234f
233:
	ldr r0, [r11, #96]
	ldr r1, [r11, #100]
	ldr r2, [r11, #108]
	ldr r3, [r11, #112]
	ldr r4, [r11, #116]
	add r5, r11, #64
	ldr r6, [r11, #120]
	ldr r7, [r11, #132]
	ldr r8, [r11, #136]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_derive_key_checked}
	ldr r4, [sp], #32
	str r0, [r11, #60]
234:
20:
	ldr r0, [r11, #60]
	cmp r0, #1
	bne 235f
	b 236f
235:
	ldr r1, [r11, #96]
	ldr r2, [r11, #100]
	mov r0, #0
237:
	strb r0, [r1, #0]
	add r1, r1, #1
	subs r2, r2, #1
	bne 237b
236:
	mov r0, #0
	str r0, [r11, #64]
	str r0, [r11, #68]
	str r0, [r11, #72]
	str r0, [r11, #76]
	str r0, [r11, #80]
	str r0, [r11, #84]
	str r0, [r11, #88]
	str r0, [r11, #92]
	ldr r4, [r11, #104]
	ldr r0, [r11, #36]
	str r0, [r4, #0]
	mov r0, #0
	str r0, [r4, #4]
	ldr r0, [r11, #60]
	ldr r4, [r11, #0]
	ldr r5, [r11, #4]
	ldr r6, [r11, #8]
	ldr r7, [r11, #12]
	ldr r8, [r11, #16]
	ldr r9, [r11, #20]
	ldr r10, [r11, #24]
	ldr lr, [r11, #32]
	ldr r11, [r11, #28]
	add sp, sp, #112
	sub sp, sp, #144
	add r12, sp, #0
	mov r2, #0
	mov r3, #4
238:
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
	bne 238b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #144
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_dsa_validate_public_key:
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
	mov r0, r12
	bl {vg_dsa_shape_256_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 220f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #788
	bl {vg_dsa_public_validate_256_20}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 222f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #1184
	bl {vg_dsa_public_validate_384_32}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 223f
222:
	mov r0, #0
223:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 224f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #800
	bl {vg_dsa_public_validate_256_32}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 225f
224:
	mov r0, #0
225:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 226f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #796
	bl {vg_dsa_public_validate_256_28}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 227f
226:
	mov r0, #0
227:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 228f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #404
	bl {vg_dsa_public_validate_128_20}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 229f
228:
	mov r0, #0
229:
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
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_dsa_verify_prevalidated:
	ldr r12, [sp, #16]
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
	ldr r4, [sp, #0]
	str r4, [r12, #84]
	ldr r4, [sp, #8]
	str r4, [r12, #92]
	ldr r4, [sp, #12]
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
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_verify_scalars_20}
	mov r12, r11
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
222:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 222b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7932
	add r9, r12, r9
223:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 223b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
224:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 224b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
225:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 225b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
226:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 226b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
227:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 227b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
228:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 228b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32}
	mov r12, r4
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_table2_32}
	mov r12, r11
	movw lr, #48
229:
	movw r1, #7912
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #3160
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	subs lr, lr, #1
	bne 229b
	mov r11, r12
	mov r0, r12
	movw r1, #80
	bl {vg_dsa_pow2_32_8}
	mov r12, r11
	movw r11, #14944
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
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
231:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 231b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
232:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 232b
	mov r0, r12
	bl {vg_dsa_equal_20_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 233f
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_verify_scalars_32}
	mov r12, r11
	ldr r11, [r12, #76]
	movw r8, #380
	add r8, r11, r8
	movw r10, #11232
	add r10, r12, r10
	movw r9, #11616
	add r9, r12, r9
235:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 235b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #11624
	add r10, r12, r10
	movw r9, #11656
	add r9, r12, r9
236:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 236b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
237:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 237b
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
238:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 238b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
239:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 239b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
240:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 240b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
241:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 241b
	mov r4, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_context_48}
	mov r12, r4
	movw r11, #3784
	add r11, r12, r11
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
242:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 242b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #2608
	add r10, r12, r10
	movw r9, #2992
	add r9, r12, r9
243:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 243b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #4960
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
244:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 244b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
245:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 245b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
246:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 246b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #5352
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
247:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 247b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #11232
	add r10, r12, r10
	movw r9, #11616
	add r9, r12, r9
248:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 248b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
249:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 249b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #6528
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
250:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 250b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
251:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 251b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
252:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 252b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #5744
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
253:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 253b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
254:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 254b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
255:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 255b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #6136
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
256:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 256b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
257:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 257b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
258:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 258b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #6920
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
259:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 259b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
260:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 260b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
261:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 261b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #7312
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
262:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 262b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
263:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 263b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
264:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 264b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #7704
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
265:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 265b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
266:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 266b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
267:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 267b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #8096
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
268:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 268b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
269:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 269b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
270:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 270b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #8488
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
271:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 271b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
272:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 272b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
273:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 273b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #8880
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
274:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 274b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
275:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 275b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
276:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 276b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #9272
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
277:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 277b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
278:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 278b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
279:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 279b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #9664
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
280:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 280b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
281:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 281b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
282:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 282b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #10056
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
283:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 283b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
284:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 284b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
285:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 285b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #10448
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
286:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 286b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
287:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 287b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
288:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 288b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #10840
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
289:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 289b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
290:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 290b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3000
	add r1, r12, r1
291:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #2608
	add r8, r12, r8
	movw r9, #2992
	add r9, r12, r9
292:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 292b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
293:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 293b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #2608
	add r8, r12, r8
	movw r9, #2992
	add r9, r12, r9
294:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 294b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
295:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 295b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #3384
	add r9, r12, r9
	cmp r1, r9
	bne 291b
	movw r6, #65535
	mov r3, #1
	movw r10, #1808
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
296:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 296b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1808
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1032
	add r9, r12, r9
297:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 297b
	movw lr, #128
	.p2align 6
298:
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
299:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 299b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2100:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2101:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2101b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2102:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2102b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2103:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2103b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2104:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2104b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2100b
	movw r6, #65535
	mov r3, #1
	movw r10, #1808
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2105:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2105b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1808
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1032
	add r9, r12, r9
2106:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2106b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
2107:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2107b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2108:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2109:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2109b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2110:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2110b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2111:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2111b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2112:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2112b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2108b
	movw r6, #65535
	mov r3, #1
	movw r10, #1808
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2113:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2113b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1808
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1032
	add r9, r12, r9
2114:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2114b
	movw r1, #11624
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #4568
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	eor r3, r2, #0
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #4960
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2115:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2115b
	eor r3, r2, #1
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #5352
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2116:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2116b
	eor r3, r2, #2
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #5744
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2117:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2117b
	eor r3, r2, #3
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #6136
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2118:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2118b
	eor r3, r2, #4
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #6528
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2119:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2119b
	eor r3, r2, #5
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #6920
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2120:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2120b
	eor r3, r2, #6
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #7312
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2121:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2121b
	eor r3, r2, #7
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #7704
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2122:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2122b
	eor r3, r2, #8
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #8096
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2123:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2123b
	eor r3, r2, #9
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #8488
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2124:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2124b
	eor r3, r2, #10
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #8880
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2125:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2125b
	eor r3, r2, #11
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #9272
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2126:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2126b
	eor r3, r2, #12
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #9664
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2127:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2127b
	eor r3, r2, #13
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #10056
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2128:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2128b
	eor r3, r2, #14
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #10448
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2129:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2129b
	eor r3, r2, #15
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #10840
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2130:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2130b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
2131:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2131b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2132:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #4176
	add r8, r12, r8
	movw r9, #4560
	add r9, r12, r9
2133:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2133b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2134:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2134b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #4176
	add r8, r12, r8
	movw r9, #4560
	add r9, r12, r9
2135:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2135b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2136:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2136b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2132b
	movw r6, #65535
	mov r3, #1
	movw r10, #1808
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2137:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2137b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1808
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1032
	add r9, r12, r9
2138:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2138b
	subs lr, lr, #1
	bne 298b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
2139:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2139b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2140:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #2608
	add r8, r12, r8
	movw r9, #2992
	add r9, r12, r9
2141:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2141b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2142:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2142b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #2608
	add r8, r12, r8
	movw r9, #2992
	add r9, r12, r9
2143:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2143b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2144:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2144b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2140b
	movw r6, #65535
	mov r3, #1
	movw r10, #1808
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2145:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2145b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1808
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1032
	add r9, r12, r9
2146:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2146b
	movw r11, #14944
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
2147:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2147b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2148:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2148b
	movw r11, #14944
	add r11, r12, r11
	movw lr, #384
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2149:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2149b
	mov r0, r12
	bl {vg_dsa_equal_32_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 234f
233:
	mov r0, #0
234:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2150f
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_verify_scalars_32}
	mov r12, r11
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
2152:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2152b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7944
	add r9, r12, r9
2153:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2153b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2154:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2154b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2155:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2155b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2156:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2156b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
2157:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2157b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2158:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2158b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32}
	mov r12, r4
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_table2_32}
	mov r12, r11
	mov r11, r12
	mov r0, r12
	movw r1, #128
	bl {vg_dsa_pow2_32_8}
	mov r12, r11
	movw r11, #14944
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
2159:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2159b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2160:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2160b
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2161:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2161b
	mov r0, r12
	bl {vg_dsa_equal_32_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2151f
2150:
	mov r0, #0
2151:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2162f
	mov r0, r12
	bl {vg_dsa_minus_28_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_28_264_296}
	mov r0, r12
	bl {vg_dsa_range_28_264_s}
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2164:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2164b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2165:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2165b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14912
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2166:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2166b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_7}
	mov r12, r11
	movw r11, #14784
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2167:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2167b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2168:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2168b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14880
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2169:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2169b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2170:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2170b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14880
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2171:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2171b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2172:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2172b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2173:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2173b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2174:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2174b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2175:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2175b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2176:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2176b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r11
	movw r11, #14848
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2177:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2177b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
2178:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2178b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7940
	add r9, r12, r9
2179:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2179b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2180:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2180b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2181:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2181b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2182:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2182b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
2183:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2183b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2184:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2184b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32}
	mov r12, r4
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_table2_32}
	mov r12, r11
	movw lr, #16
2185:
	movw r1, #7912
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #3160
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	subs lr, lr, #1
	bne 2185b
	mov r11, r12
	mov r0, r12
	movw r1, #112
	bl {vg_dsa_pow2_32_8}
	mov r12, r11
	movw r11, #14944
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
2186:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2186b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2187:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2187b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2188:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2188b
	mov r0, r12
	bl {vg_dsa_equal_28_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2163f
2162:
	mov r0, #0
2163:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2189f
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_verify_scalars_20}
	mov r12, r11
	ldr r11, [r12, #76]
	movw r8, #124
	add r8, r11, r8
	movw r10, #4064
	add r10, r12, r10
	movw r9, #4192
	add r9, r12, r9
2191:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2191b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #4200
	add r10, r12, r10
	movw r9, #4220
	add r9, r12, r9
2192:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2192b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2193:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2193b
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2194:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2194b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2195:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2195b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
2196:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2196b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2197:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2197b
	mov r4, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_context_16}
	mov r12, r4
	movw r11, #1480
	add r11, r12, r11
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2198:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2198b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #1072
	add r10, r12, r10
	movw r9, #1200
	add r9, r12, r9
2199:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2199b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #1888
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2200:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2200b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2201:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2201b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2202:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2202b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #2024
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2203:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2203b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #4064
	add r10, r12, r10
	movw r9, #4192
	add r9, r12, r9
2204:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2204b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2205:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2205b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #2432
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2206:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2206b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2207:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2207b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2208:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2208b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #2160
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2209:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2209b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2210:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2210b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2211:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2211b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #2296
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2212:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2212b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2213:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2213b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2214:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2214b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #2568
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2215:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2215b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2216:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2216b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2217:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2217b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #2704
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2218:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2218b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2219:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2219b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2220:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2220b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #2840
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2221:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2221b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2222:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2222b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2223:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2223b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #2976
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2224:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2224b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2225:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2225b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2226:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2226b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #3112
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2227:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2227b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2228:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2228b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2229:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2229b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #3248
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2230:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2230b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2231:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2231b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2232:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2232b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #3384
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2233:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2233b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2234:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2234b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2235:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2235b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #3520
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2236:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2236b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2237:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2237b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2238:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2238b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #3656
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2239:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2239b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2240:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2240b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2241:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2241b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #3792
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2242:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2242b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2243:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2243b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2244:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2244b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #3928
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2245:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2245b
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2246:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2246b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1208
	add r1, r12, r1
2247:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1072
	add r8, r12, r8
	movw r9, #1200
	add r9, r12, r9
2248:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2248b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2249:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2249b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #1072
	add r8, r12, r8
	movw r9, #1200
	add r9, r12, r9
2250:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2250b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2251:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2251b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1336
	add r9, r12, r9
	cmp r1, r9
	bne 2247b
	movw r6, #65535
	mov r3, #1
	movw r10, #784
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2252:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2252b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #784
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #520
	add r9, r12, r9
2253:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2253b
	movw lr, #80
	.p2align 6
2254:
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2255:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2255b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2256:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2257:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2257b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2258:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2258b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2259:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2259b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2260:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2260b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2256b
	movw r6, #65535
	mov r3, #1
	movw r10, #784
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2261:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2261b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #784
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #520
	add r9, r12, r9
2262:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2262b
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2263:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2263b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2264:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2265:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2265b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2266:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2266b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2267:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2267b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2268:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2268b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2264b
	movw r6, #65535
	mov r3, #1
	movw r10, #784
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2269:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2269b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #784
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #520
	add r9, r12, r9
2270:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2270b
	movw r1, #4200
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	lsl r6, r2, #2
	movw r1, #1752
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	orr r2, r2, r6
	eor r3, r2, #0
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #1888
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2271:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2271b
	eor r3, r2, #1
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2024
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2272:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2272b
	eor r3, r2, #2
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2160
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2273:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2273b
	eor r3, r2, #3
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2296
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2274:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2274b
	eor r3, r2, #4
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2432
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2275:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2275b
	eor r3, r2, #5
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2568
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2276:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2276b
	eor r3, r2, #6
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2704
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2277:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2277b
	eor r3, r2, #7
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2840
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2278:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2278b
	eor r3, r2, #8
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2976
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2279:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2279b
	eor r3, r2, #9
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3112
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2280:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2280b
	eor r3, r2, #10
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3248
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2281:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2281b
	eor r3, r2, #11
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3384
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2282:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2282b
	eor r3, r2, #12
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3520
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2283:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2283b
	eor r3, r2, #13
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3656
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2284:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2284b
	eor r3, r2, #14
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3792
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2285:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2285b
	eor r3, r2, #15
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3928
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2286:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2286b
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2287:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2287b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2288:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1616
	add r8, r12, r8
	movw r9, #1744
	add r9, r12, r9
2289:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2289b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2290:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2290b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #1616
	add r8, r12, r8
	movw r9, #1744
	add r9, r12, r9
2291:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2291b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2292:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2292b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2288b
	movw r6, #65535
	mov r3, #1
	movw r10, #784
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2293:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2293b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #784
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #520
	add r9, r12, r9
2294:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2294b
	subs lr, lr, #1
	bne 2254b
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2295:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2295b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2296:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1072
	add r8, r12, r8
	movw r9, #1200
	add r9, r12, r9
2297:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2297b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2298:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2298b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #1072
	add r8, r12, r8
	movw r9, #1200
	add r9, r12, r9
2299:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2299b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2300:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2300b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2296b
	movw r6, #65535
	mov r3, #1
	movw r10, #784
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2301:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2301b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #784
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #520
	add r9, r12, r9
2302:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2302b
	movw r11, #14944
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
2303:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2303b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2304:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2304b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #128
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2305:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2305b
	mov r0, r12
	bl {vg_dsa_equal_20_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2190f
2189:
	mov r0, #0
2190:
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
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_dsa_parameter_search_umaal:
	sub sp, sp, #128
	add r12, sp, #0
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	str r0, [r12, #40]
	str r2, [r12, #44]
	str r3, [r12, #96]
	ldr r1, [sp, #128]
	str r1, [r12, #100]
	ldr r1, [sp, #132]
	str r1, [r12, #84]
	ldr r1, [sp, #140]
	str r1, [r12, #68]
	mov r1, #0
	str r1, [r12, #116]
	str r1, [r12, #80]
	ldr r1, [sp, #140]
	ldr r2, [r1, #8]
	ldr r1, [r1, #0]
	add r12, sp, #0
	str r1, [r12, #52]
	cmp r2, #128
	beq 20f
	cmp r2, #256
	beq 22f
	ldr r8, [sp, #84]
	movw r12, #53888
	add r8, r8, r12
	mov r9, #96
	add r7, r9, #2
	lsl r7, r7, #2
	movw r12, #53888
	sub r0, r8, r12
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	str r3, [r0, #32]
	str r3, [r0, #36]
	str r3, [r0, #40]
	str r3, [r0, #44]
	str r3, [r0, #48]
	str r3, [r0, #52]
	str r3, [r0, #56]
	str r3, [r0, #60]
	mov r1, #128
	strb r1, [r0, #32]
	mov r1, #1
	strb r1, [r0, #62]
	mov r1, #0
	strb r1, [r0, #63]
24:
	ldr r0, [sp, #52]
	cmp r0, #0
	beq 25f
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #32
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 27f
	ldr r0, [sp, #96]
	ldr r1, [sp, #116]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #48]
	add r1, r1, #32
	add r12, sp, #0
	str r1, [r12, #56]
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
29:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 29b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53760
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	movw r12, #53760
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	ldrb r1, [r0, #31]
	orr r1, r1, #1
	strb r1, [r0, #31]
	movw r12, #53760
	sub r1, r8, r12
	movw r12, #49792
	sub r0, r8, r12
	movw lr, #32
210:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 210b
	movw r12, #49792
	sub r0, r8, r12
	movw r1, #6224
	movw r5, #256
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 211f
	b 212f
211:
	ldr r2, [sp, #96]
212:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime_umaal}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 213f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
213:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 214f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 216f
	b 217f
216:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #108]
218:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #72]
	movw r12, #53344
	sub r0, r8, r12
	add r12, sp, #0
	str r0, [r12, #76]
219:
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
220:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 220b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	ldr r2, [sp, #72]
	add r1, r1, r2
	mov r2, #32
221:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 221b
	ldr r6, [sp, #76]
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #72]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r0, [sp, #76]
	sub r0, r0, #32
	add r12, sp, #0
	str r0, [r12, #76]
	cmp r1, #12
	bne 219b
	movw r12, #53696
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	str r9, [r8, #16]
	add r0, r8, #160
	mov lr, #15
	mul lr, lr, r7
	lsr lr, lr, #2
	mov r3, #0
222:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 222b
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #1
	str r1, [r0, #0]
	movw r12, #53696
	sub r4, r8, r12
	movw r6, #384
	add r0, r8, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
223:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 223b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
224:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 224b
	movw r12, #53696
	sub r4, r8, r12
	movw r6, #384
	mov r0, #4
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
225:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 225b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
226:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 226b
	movw r12, #53760
	sub r4, r8, r12
	movw r6, #32
	mov r0, #2
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
227:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 227b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
228:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 228b
	add r1, r8, #160
	str r1, [r8, #0]
	add r1, r8, r7
	add r1, r1, #160
	str r1, [r8, #4]
	mov r1, #2
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #8]
	mov r1, #3
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #12]
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
	mov r3, #0
229:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 229b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
230:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r11, #0
231:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 231b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
232:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 232b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
	mov lr, r7
	mov r11, #0
233:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 233b
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
234:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 234b
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r11, r11, #1
	add r3, r3, r11
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 230b
	mov r9, #96
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #4
	mla r10, r10, r7, r8
	add r10, r10, #160
	add r12, r8, r7
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
235:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 235b
	add r0, r8, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #120]
	mov r0, #6
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #13
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #2
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #120]
	mov r4, #0
	sub r4, r4, r11
236:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 236b
	mov r0, #7
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #6
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
237:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 237b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #7
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
238:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 238b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	str r1, [r0, #0]
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
239:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 239b
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	eor r1, r1, #1
	str r1, [r0, #0]
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #383
	add r1, r1, r2
	movw r12, #53312
	sub r0, r8, r12
	movw lr, #384
240:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 240b
	movw r12, #53312
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	and r1, r1, #128
	cmp r1, #0
	beq 241f
	movw r12, #53312
	sub r1, r8, r12
	movw r12, #49792
	sub r0, r8, r12
	movw lr, #384
242:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 242b
	movw r12, #49792
	sub r0, r8, r12
	movw r1, #6224
	movw r5, #3072
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 243f
	b 244f
243:
	ldr r2, [sp, #96]
244:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime_umaal}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 245f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
245:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 246f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 248f
	b 249f
248:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #108]
249:
	b 247f
246:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #108]
247:
241:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 250f
	b 251f
250:
	ldr r1, [sp, #60]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #60]
	ldr r2, [sp, #64]
	add r2, r2, #12
	add r12, sp, #0
	str r2, [r12, #64]
	movw r2, #12288
	cmp r1, r2
	beq 252f
	b 253f
252:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #108]
253:
251:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 218b
	ldr r0, [sp, #108]
	cmp r0, #0
	beq 254f
	ldr r0, [sp, #108]
	cmp r0, #1
	beq 256f
	b 257f
256:
	ldr r1, [sp, #56]
	ldr r0, [sp, #96]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #120]
	ldr r0, [sp, #100]
	sub r0, r0, r1
	movw r1, #49152
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 258f
	add r12, sp, #0
	str r1, [r12, #124]
	b 259f
258:
	add r12, sp, #0
	str r0, [r12, #124]
259:
	ldr r1, [sp, #120]
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #124]
	add r12, sp, #0
	str r1, [r12, #76]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #112]
260:
	ldr r0, [sp, #76]
	movw r1, #384
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 261f
	ldr r4, [sp, #72]
	movw r6, #384
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
263:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 263b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
264:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 264b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
265:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 265b
	str r11, [r8, #124]
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
266:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 266b
	str r11, [r8, #128]
	ldr r1, [r8, #124]
	ldr r2, [r8, #128]
	and r1, r1, r2
	str r1, [r8, #124]
	ldr r1, [r8, #124]
	cmp r1, #0
	beq 267f
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #49536
	sub r0, r8, r12
	movw lr, #384
268:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 268b
	mov r1, #10
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #46400
	sub r0, r8, r12
	movw lr, #384
269:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 269b
	mov r1, #9
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #45224
	sub r0, r8, r12
	movw lr, #356
270:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 270b
	movw r12, #49792
	sub r0, r8, r12
	movw r1, #6224
	bl {vg_dsa_pow_48_89_umaal}
	movw r12, #46008
	sub r1, r8, r12
	mov r0, #12
	mla r0, r0, r7, r8
	add r0, r0, #160
	movw lr, #384
271:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 271b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #12
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
272:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 272b
	str r11, [r8, #136]
	ldr r1, [r8, #136]
	cmp r1, #0
	beq 273f
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #383
	add r1, r1, r2
	movw r12, #52160
	sub r0, r8, r12
	movw lr, #384
274:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 274b
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #112]
273:
267:
	ldr r1, [sp, #72]
	movw r2, #384
	add r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #76]
	sub r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #76]
	b 262f
261:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #112]
262:
	ldr r0, [sp, #112]
	cmp r0, #4
	beq 260b
	ldr r0, [sp, #72]
	ldr r1, [sp, #96]
	sub r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #56]
	ldr r0, [sp, #112]
	cmp r0, #1
	beq 275f
	ldr r0, [sp, #124]
	movw r1, #49152
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 277f
	b 278f
277:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
278:
	b 276f
275:
	movw r12, #53312
	sub r1, r8, r12
	movw r12, #51776
	sub r0, r8, r12
	movw lr, #384
279:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 279b
	movw r12, #53760
	sub r1, r8, r12
	movw r12, #51392
	sub r0, r8, r12
	movw lr, #32
280:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 280b
	movw r12, #52160
	sub r1, r8, r12
	movw r12, #51360
	sub r0, r8, r12
	movw lr, #384
281:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 281b
	movw r12, #51776
	sub r0, r8, r12
	movw r1, #800
	movw r2, #384
	mov r3, #32
	movw r12, #49792
	sub r4, r8, r12
	movw r5, #6224
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters_umaal}
	ldr r4, [sp], #32
	cmp r0, #1
	beq 282f
	b 283f
282:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #80]
283:
276:
257:
	b 255f
254:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
255:
217:
	b 215f
214:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
215:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 284f
	b 285f
284:
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #116]
	ldr r0, [sp, #52]
	sub r0, r0, #1
	add r12, sp, #0
	str r0, [r12, #52]
285:
	b 28f
27:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
28:
	b 26f
25:
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #80]
26:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 24b
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 286f
	ldr r0, [sp, #80]
	cmp r0, #2
	beq 288f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 289f
288:
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #384
	movt r1, #192
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 290f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 291f
290:
	movw r1, #32768
	movt r1, #1
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 292f
	b 293f
292:
	mov r0, r1
293:
	add r0, r0, r0
	movw r1, #384
	movt r1, #192
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 294f
	mov r0, r1
294:
	mov r3, r0
	ldr r2, [sp, #52]
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
291:
289:
	b 287f
286:
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
287:
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 295f
	ldr r0, [sp, #40]
	mov r3, #0
	movw lr, #800
297:
	strb r3, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 297b
	b 296f
295:
	ldr r0, [sp, #40]
	movw r12, #51776
	sub r1, r8, r12
	movw lr, #800
298:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 298b
296:
	ldr r1, [sp, #68]
	ldr r0, [sp, #108]
	mov r2, #0
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #112]
	str r0, [r1, #24]
	str r2, [r1, #28]
	ldr r1, [sp, #44]
	ldr r0, [sp, #60]
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #64]
	b 23f
22:
	ldr r8, [sp, #84]
	movw r12, #37504
	add r8, r8, r12
	mov r9, #64
	add r7, r9, #2
	lsl r7, r7, #2
	movw r12, #37504
	sub r0, r8, r12
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	str r3, [r0, #32]
	str r3, [r0, #36]
	str r3, [r0, #40]
	str r3, [r0, #44]
	str r3, [r0, #48]
	str r3, [r0, #52]
	str r3, [r0, #56]
	str r3, [r0, #60]
	mov r1, #128
	strb r1, [r0, #32]
	mov r1, #1
	strb r1, [r0, #62]
	mov r1, #0
	strb r1, [r0, #63]
299:
	ldr r0, [sp, #52]
	cmp r0, #0
	beq 2100f
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #32
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2102f
	ldr r0, [sp, #96]
	ldr r1, [sp, #116]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #48]
	add r1, r1, #32
	add r12, sp, #0
	str r1, [r12, #56]
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2104:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2104b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37376
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	movw r12, #37376
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	ldrb r1, [r0, #31]
	orr r1, r1, #1
	strb r1, [r0, #31]
	movw r12, #37376
	sub r1, r8, r12
	movw r12, #33408
	sub r0, r8, r12
	movw lr, #32
2105:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2105b
	movw r12, #33408
	sub r0, r8, r12
	movw r1, #4176
	movw r5, #256
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 2106f
	b 2107f
2106:
	ldr r2, [sp, #96]
2107:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime_umaal}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2108f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2108:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2109f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2111f
	b 2112f
2111:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #108]
2113:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #72]
	movw r12, #37088
	sub r0, r8, r12
	add r12, sp, #0
	str r0, [r12, #76]
2114:
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2115:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2115b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	ldr r2, [sp, #72]
	add r1, r1, r2
	mov r2, #32
2116:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2116b
	ldr r6, [sp, #76]
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	ldr r1, [sp, #72]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r0, [sp, #76]
	sub r0, r0, #32
	add r12, sp, #0
	str r0, [r12, #76]
	cmp r1, #8
	bne 2114b
	movw r12, #37312
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	str r9, [r8, #16]
	add r0, r8, #160
	mov lr, #15
	mul lr, lr, r7
	lsr lr, lr, #2
	mov r3, #0
2117:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2117b
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #1
	str r1, [r0, #0]
	movw r12, #37312
	sub r4, r8, r12
	movw r6, #256
	add r0, r8, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2118:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2118b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2119:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2119b
	movw r12, #37312
	sub r4, r8, r12
	movw r6, #256
	mov r0, #4
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2120:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2120b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2121:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2121b
	movw r12, #37376
	sub r4, r8, r12
	movw r6, #32
	mov r0, #2
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2122:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2122b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2123:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2123b
	add r1, r8, #160
	str r1, [r8, #0]
	add r1, r8, r7
	add r1, r1, #160
	str r1, [r8, #4]
	mov r1, #2
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #8]
	mov r1, #3
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #12]
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
	mov r3, #0
2124:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2124b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
2125:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r11, #0
2126:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2126b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
2127:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2127b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
	mov lr, r7
	mov r11, #0
2128:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2128b
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
2129:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2129b
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r11, r11, #1
	add r3, r3, r11
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 2125b
	mov r9, #64
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #4
	mla r10, r10, r7, r8
	add r10, r10, #160
	add r12, r8, r7
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2130:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2130b
	add r0, r8, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #120]
	mov r0, #6
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #13
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #2
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #120]
	mov r4, #0
	sub r4, r4, r11
2131:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2131b
	mov r0, #7
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #6
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2132:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2132b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #7
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2133:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2133b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	str r1, [r0, #0]
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2134:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2134b
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	eor r1, r1, #1
	str r1, [r0, #0]
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #255
	add r1, r1, r2
	movw r12, #36928
	sub r0, r8, r12
	movw lr, #256
2135:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2135b
	movw r12, #36928
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	and r1, r1, #128
	cmp r1, #0
	beq 2136f
	movw r12, #36928
	sub r1, r8, r12
	movw r12, #33408
	sub r0, r8, r12
	movw lr, #256
2137:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2137b
	movw r12, #33408
	sub r0, r8, r12
	movw r1, #4176
	movw r5, #2048
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 2138f
	b 2139f
2138:
	ldr r2, [sp, #96]
2139:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime_umaal}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2140f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2140:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2141f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2143f
	b 2144f
2143:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #108]
2144:
	b 2142f
2141:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #108]
2142:
2136:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2145f
	b 2146f
2145:
	ldr r1, [sp, #60]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #60]
	ldr r2, [sp, #64]
	add r2, r2, #8
	add r12, sp, #0
	str r2, [r12, #64]
	movw r2, #8192
	cmp r1, r2
	beq 2147f
	b 2148f
2147:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #108]
2148:
2146:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2113b
	ldr r0, [sp, #108]
	cmp r0, #0
	beq 2149f
	ldr r0, [sp, #108]
	cmp r0, #1
	beq 2151f
	b 2152f
2151:
	ldr r1, [sp, #56]
	ldr r0, [sp, #96]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #120]
	ldr r0, [sp, #100]
	sub r0, r0, r1
	movw r1, #32768
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2153f
	add r12, sp, #0
	str r1, [r12, #124]
	b 2154f
2153:
	add r12, sp, #0
	str r0, [r12, #124]
2154:
	ldr r1, [sp, #120]
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #124]
	add r12, sp, #0
	str r1, [r12, #76]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #112]
2155:
	ldr r0, [sp, #76]
	movw r1, #256
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2156f
	ldr r4, [sp, #72]
	movw r6, #256
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2158:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2158b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2159:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2159b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2160:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2160b
	str r11, [r8, #124]
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2161:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2161b
	str r11, [r8, #128]
	ldr r1, [r8, #124]
	ldr r2, [r8, #128]
	and r1, r1, r2
	str r1, [r8, #124]
	ldr r1, [r8, #124]
	cmp r1, #0
	beq 2162f
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #33152
	sub r0, r8, r12
	movw lr, #256
2163:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2163b
	mov r1, #10
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #31040
	sub r0, r8, r12
	movw lr, #256
2164:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2164b
	mov r1, #9
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #30248
	sub r0, r8, r12
	movw lr, #228
2165:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2165b
	movw r12, #33408
	sub r0, r8, r12
	movw r1, #4176
	bl {vg_dsa_pow_32_57_umaal}
	movw r12, #30776
	sub r1, r8, r12
	mov r0, #12
	mla r0, r0, r7, r8
	add r0, r0, #160
	movw lr, #256
2166:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2166b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #12
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2167:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2167b
	str r11, [r8, #136]
	ldr r1, [r8, #136]
	cmp r1, #0
	beq 2168f
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #255
	add r1, r1, r2
	movw r12, #35776
	sub r0, r8, r12
	movw lr, #256
2169:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2169b
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #112]
2168:
2162:
	ldr r1, [sp, #72]
	movw r2, #256
	add r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #76]
	sub r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #76]
	b 2157f
2156:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #112]
2157:
	ldr r0, [sp, #112]
	cmp r0, #4
	beq 2155b
	ldr r0, [sp, #72]
	ldr r1, [sp, #96]
	sub r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #56]
	ldr r0, [sp, #112]
	cmp r0, #1
	beq 2170f
	ldr r0, [sp, #124]
	movw r1, #32768
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2172f
	b 2173f
2172:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2173:
	b 2171f
2170:
	movw r12, #36928
	sub r1, r8, r12
	movw r12, #35392
	sub r0, r8, r12
	movw lr, #256
2174:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2174b
	movw r12, #37376
	sub r1, r8, r12
	movw r12, #35136
	sub r0, r8, r12
	movw lr, #32
2175:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2175b
	movw r12, #35776
	sub r1, r8, r12
	movw r12, #35104
	sub r0, r8, r12
	movw lr, #256
2176:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2176b
	movw r12, #35392
	sub r0, r8, r12
	movw r1, #544
	movw r2, #256
	mov r3, #32
	movw r12, #33408
	sub r4, r8, r12
	movw r5, #4176
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters_umaal}
	ldr r4, [sp], #32
	cmp r0, #1
	beq 2177f
	b 2178f
2177:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #80]
2178:
2171:
2152:
	b 2150f
2149:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2150:
2112:
	b 2110f
2109:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2110:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2179f
	b 2180f
2179:
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #116]
	ldr r0, [sp, #52]
	sub r0, r0, #1
	add r12, sp, #0
	str r0, [r12, #52]
2180:
	b 2103f
2102:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2103:
	b 2101f
2100:
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #80]
2101:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 299b
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2181f
	ldr r0, [sp, #80]
	cmp r0, #2
	beq 2183f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2184f
2183:
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #256
	movt r1, #128
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2185f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2186f
2185:
	movw r1, #0
	movt r1, #1
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2187f
	b 2188f
2187:
	mov r0, r1
2188:
	add r0, r0, r0
	movw r1, #256
	movt r1, #128
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2189f
	mov r0, r1
2189:
	mov r3, r0
	ldr r2, [sp, #52]
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2186:
2184:
	b 2182f
2181:
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2182:
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2190f
	ldr r0, [sp, #40]
	mov r3, #0
	movw lr, #544
2192:
	strb r3, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2192b
	b 2191f
2190:
	ldr r0, [sp, #40]
	movw r12, #35392
	sub r1, r8, r12
	movw lr, #544
2193:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2193b
2191:
	ldr r1, [sp, #68]
	ldr r0, [sp, #108]
	mov r2, #0
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #112]
	str r0, [r1, #24]
	str r2, [r1, #28]
	ldr r1, [sp, #44]
	ldr r0, [sp, #60]
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #64]
23:
	b 21f
20:
	ldr r8, [sp, #84]
	movw r12, #21120
	add r8, r8, r12
	mov r9, #32
	add r7, r9, #2
	lsl r7, r7, #2
	movw r12, #21120
	sub r0, r8, r12
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	str r3, [r0, #32]
	str r3, [r0, #36]
	str r3, [r0, #40]
	str r3, [r0, #44]
	str r3, [r0, #48]
	str r3, [r0, #52]
	str r3, [r0, #56]
	str r3, [r0, #60]
	mov r1, #128
	strb r1, [r0, #20]
	mov r1, #0
	strb r1, [r0, #62]
	mov r1, #160
	strb r1, [r0, #63]
2194:
	ldr r0, [sp, #52]
	cmp r0, #0
	beq 2195f
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #20
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2197f
	ldr r0, [sp, #96]
	ldr r1, [sp, #116]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #48]
	add r1, r1, #20
	add r12, sp, #0
	str r1, [r12, #56]
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2199:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2199b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20992
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	movw r12, #20992
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	ldrb r1, [r0, #19]
	orr r1, r1, #1
	strb r1, [r0, #19]
	movw r12, #20992
	sub r1, r8, r12
	movw r12, #17024
	sub r0, r8, r12
	movw lr, #20
2200:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2200b
	movw r12, #17024
	sub r0, r8, r12
	movw r1, #2128
	movw r5, #160
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 2201f
	b 2202f
2201:
	ldr r2, [sp, #96]
2202:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime_umaal}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2203f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2203:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2204f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2206f
	b 2207f
2206:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #108]
2208:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #72]
	movw r12, #20820
	sub r0, r8, r12
	add r12, sp, #0
	str r0, [r12, #76]
2209:
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2210:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2210b
	movw r12, #21101
	sub r0, r8, r12
	ldr r1, [sp, #64]
	ldr r2, [sp, #72]
	add r1, r1, r2
	mov r2, #20
2211:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2211b
	ldr r6, [sp, #76]
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	ldr r1, [sp, #72]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r0, [sp, #76]
	sub r0, r0, #20
	add r12, sp, #0
	str r0, [r12, #76]
	cmp r1, #7
	bne 2209b
	movw r12, #20928
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	str r9, [r8, #16]
	add r0, r8, #160
	mov lr, #15
	mul lr, lr, r7
	lsr lr, lr, #2
	mov r3, #0
2212:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2212b
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #1
	str r1, [r0, #0]
	movw r12, #20928
	sub r4, r8, r12
	movw r6, #128
	add r0, r8, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2213:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2213b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2214:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2214b
	movw r12, #20928
	sub r4, r8, r12
	movw r6, #128
	mov r0, #4
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2215:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2215b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2216:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2216b
	movw r12, #20992
	sub r4, r8, r12
	movw r6, #20
	mov r0, #2
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2217:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2217b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2218:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2218b
	add r1, r8, #160
	str r1, [r8, #0]
	add r1, r8, r7
	add r1, r1, #160
	str r1, [r8, #4]
	mov r1, #2
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #8]
	mov r1, #3
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #12]
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
	mov r3, #0
2219:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2219b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
2220:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r11, #0
2221:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2221b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
2222:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2222b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
	mov lr, r7
	mov r11, #0
2223:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2223b
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
2224:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2224b
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r11, r11, #1
	add r3, r3, r11
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 2220b
	mov r9, #32
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #4
	mla r10, r10, r7, r8
	add r10, r10, #160
	add r12, r8, r7
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2225:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2225b
	add r0, r8, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #120]
	mov r0, #6
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #13
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #2
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #120]
	mov r4, #0
	sub r4, r4, r11
2226:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2226b
	mov r0, #7
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #6
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2227:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2227b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #7
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2228:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2228b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	str r1, [r0, #0]
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2229:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2229b
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	eor r1, r1, #1
	str r1, [r0, #0]
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #127
	add r1, r1, r2
	movw r12, #20544
	sub r0, r8, r12
	movw lr, #128
2230:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2230b
	movw r12, #20544
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	and r1, r1, #128
	cmp r1, #0
	beq 2231f
	movw r12, #20544
	sub r1, r8, r12
	movw r12, #17024
	sub r0, r8, r12
	movw lr, #128
2232:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2232b
	movw r12, #17024
	sub r0, r8, r12
	movw r1, #2128
	movw r5, #1024
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 2233f
	b 2234f
2233:
	ldr r2, [sp, #96]
2234:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime_umaal}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2235f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2235:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2236f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2238f
	b 2239f
2238:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #108]
2239:
	b 2237f
2236:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #108]
2237:
2231:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2240f
	b 2241f
2240:
	ldr r1, [sp, #60]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #60]
	ldr r2, [sp, #64]
	add r2, r2, #7
	add r12, sp, #0
	str r2, [r12, #64]
	movw r2, #4096
	cmp r1, r2
	beq 2242f
	b 2243f
2242:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #108]
2243:
2241:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2208b
	ldr r0, [sp, #108]
	cmp r0, #0
	beq 2244f
	ldr r0, [sp, #108]
	cmp r0, #1
	beq 2246f
	b 2247f
2246:
	ldr r1, [sp, #56]
	ldr r0, [sp, #96]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #120]
	ldr r0, [sp, #100]
	sub r0, r0, r1
	movw r1, #16384
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2248f
	add r12, sp, #0
	str r1, [r12, #124]
	b 2249f
2248:
	add r12, sp, #0
	str r0, [r12, #124]
2249:
	ldr r1, [sp, #120]
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #124]
	add r12, sp, #0
	str r1, [r12, #76]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #112]
2250:
	ldr r0, [sp, #76]
	movw r1, #128
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2251f
	ldr r4, [sp, #72]
	movw r6, #128
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2253:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2253b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2254:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2254b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2255:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2255b
	str r11, [r8, #124]
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2256:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2256b
	str r11, [r8, #128]
	ldr r1, [r8, #124]
	ldr r2, [r8, #128]
	and r1, r1, r2
	str r1, [r8, #124]
	ldr r1, [r8, #124]
	cmp r1, #0
	beq 2257f
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #16768
	sub r0, r8, r12
	movw lr, #128
2258:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2258b
	mov r1, #10
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #15680
	sub r0, r8, r12
	movw lr, #128
2259:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2259b
	mov r1, #9
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #15272
	sub r0, r8, r12
	movw lr, #112
2260:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2260b
	movw r12, #17024
	sub r0, r8, r12
	movw r1, #2128
	bl {vg_dsa_pow_16_28_umaal}
	movw r12, #15544
	sub r1, r8, r12
	mov r0, #12
	mla r0, r0, r7, r8
	add r0, r0, #160
	movw lr, #128
2261:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2261b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #12
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2262:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2262b
	str r11, [r8, #136]
	ldr r1, [r8, #136]
	cmp r1, #0
	beq 2263f
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #127
	add r1, r1, r2
	movw r12, #19392
	sub r0, r8, r12
	movw lr, #128
2264:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2264b
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #112]
2263:
2257:
	ldr r1, [sp, #72]
	movw r2, #128
	add r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #76]
	sub r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #76]
	b 2252f
2251:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #112]
2252:
	ldr r0, [sp, #112]
	cmp r0, #4
	beq 2250b
	ldr r0, [sp, #72]
	ldr r1, [sp, #96]
	sub r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #56]
	ldr r0, [sp, #112]
	cmp r0, #1
	beq 2265f
	ldr r0, [sp, #124]
	movw r1, #16384
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2267f
	b 2268f
2267:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2268:
	b 2266f
2265:
	movw r12, #20544
	sub r1, r8, r12
	movw r12, #19008
	sub r0, r8, r12
	movw lr, #128
2269:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2269b
	movw r12, #20992
	sub r1, r8, r12
	movw r12, #18880
	sub r0, r8, r12
	movw lr, #20
2270:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2270b
	movw r12, #19392
	sub r1, r8, r12
	movw r12, #18860
	sub r0, r8, r12
	movw lr, #128
2271:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2271b
	movw r12, #19008
	sub r0, r8, r12
	movw r1, #276
	movw r2, #128
	mov r3, #20
	movw r12, #17024
	sub r4, r8, r12
	movw r5, #2128
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters_umaal}
	ldr r4, [sp], #32
	cmp r0, #1
	beq 2272f
	b 2273f
2272:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #80]
2273:
2266:
2247:
	b 2245f
2244:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2245:
2207:
	b 2205f
2204:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2205:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2274f
	b 2275f
2274:
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #116]
	ldr r0, [sp, #52]
	sub r0, r0, #1
	add r12, sp, #0
	str r0, [r12, #52]
2275:
	b 2198f
2197:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2198:
	b 2196f
2195:
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #80]
2196:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2194b
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2276f
	ldr r0, [sp, #80]
	cmp r0, #2
	beq 2278f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2279f
2278:
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #128
	movt r1, #64
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2280f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2281f
2280:
	movw r1, #32768
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2282f
	b 2283f
2282:
	mov r0, r1
2283:
	add r0, r0, r0
	movw r1, #128
	movt r1, #64
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2284f
	mov r0, r1
2284:
	mov r3, r0
	ldr r2, [sp, #52]
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2281:
2279:
	b 2277f
2276:
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2277:
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2285f
	ldr r0, [sp, #40]
	mov r3, #0
	movw lr, #276
2287:
	strb r3, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2287b
	b 2286f
2285:
	ldr r0, [sp, #40]
	movw r12, #19008
	sub r1, r8, r12
	movw lr, #276
2288:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2288b
2286:
	ldr r1, [sp, #68]
	ldr r0, [sp, #108]
	mov r2, #0
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #112]
	str r0, [r1, #24]
	str r2, [r1, #28]
	ldr r1, [sp, #44]
	ldr r0, [sp, #60]
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #64]
21:
	ldr r4, [sp, #0]
	ldr r5, [sp, #4]
	ldr r6, [sp, #8]
	ldr r7, [sp, #12]
	ldr r8, [sp, #16]
	ldr r9, [sp, #20]
	ldr r10, [sp, #24]
	ldr r11, [sp, #28]
	ldr lr, [sp, #32]
	add sp, sp, #128
	sub sp, sp, #352
	add r12, sp, #0
	mov r2, #0
	mov r3, #11
2289:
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
	bne 2289b
	add sp, sp, #352
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_dsa_parameter_search:
	sub sp, sp, #128
	add r12, sp, #0
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	str r0, [r12, #40]
	str r2, [r12, #44]
	str r3, [r12, #96]
	ldr r1, [sp, #128]
	str r1, [r12, #100]
	ldr r1, [sp, #132]
	str r1, [r12, #84]
	ldr r1, [sp, #140]
	str r1, [r12, #68]
	mov r1, #0
	str r1, [r12, #116]
	str r1, [r12, #80]
	ldr r1, [sp, #140]
	ldr r2, [r1, #8]
	ldr r1, [r1, #0]
	add r12, sp, #0
	str r1, [r12, #52]
	cmp r2, #128
	beq 20f
	cmp r2, #256
	beq 22f
	ldr r8, [sp, #84]
	movw r12, #53888
	add r8, r8, r12
	mov r9, #96
	add r7, r9, #2
	lsl r7, r7, #2
	movw r12, #53888
	sub r0, r8, r12
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	str r3, [r0, #32]
	str r3, [r0, #36]
	str r3, [r0, #40]
	str r3, [r0, #44]
	str r3, [r0, #48]
	str r3, [r0, #52]
	str r3, [r0, #56]
	str r3, [r0, #60]
	mov r1, #128
	strb r1, [r0, #32]
	mov r1, #1
	strb r1, [r0, #62]
	mov r1, #0
	strb r1, [r0, #63]
24:
	ldr r0, [sp, #52]
	cmp r0, #0
	beq 25f
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #32
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 27f
	ldr r0, [sp, #96]
	ldr r1, [sp, #116]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #48]
	add r1, r1, #32
	add r12, sp, #0
	str r1, [r12, #56]
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
29:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 29b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53760
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	movw r12, #53760
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	ldrb r1, [r0, #31]
	orr r1, r1, #1
	strb r1, [r0, #31]
	movw r12, #53760
	sub r1, r8, r12
	movw r12, #49792
	sub r0, r8, r12
	movw lr, #32
210:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 210b
	movw r12, #49792
	sub r0, r8, r12
	movw r1, #6224
	movw r5, #256
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 211f
	b 212f
211:
	ldr r2, [sp, #96]
212:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 213f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
213:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 214f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 216f
	b 217f
216:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #108]
218:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #72]
	movw r12, #53344
	sub r0, r8, r12
	add r12, sp, #0
	str r0, [r12, #76]
219:
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
220:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 220b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	ldr r2, [sp, #72]
	add r1, r1, r2
	mov r2, #32
221:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 221b
	ldr r6, [sp, #76]
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #72]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r0, [sp, #76]
	sub r0, r0, #32
	add r12, sp, #0
	str r0, [r12, #76]
	cmp r1, #12
	bne 219b
	movw r12, #53696
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	str r9, [r8, #16]
	add r0, r8, #160
	mov lr, #15
	mul lr, lr, r7
	lsr lr, lr, #2
	mov r3, #0
222:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 222b
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #1
	str r1, [r0, #0]
	movw r12, #53696
	sub r4, r8, r12
	movw r6, #384
	add r0, r8, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
223:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 223b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
224:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 224b
	movw r12, #53696
	sub r4, r8, r12
	movw r6, #384
	mov r0, #4
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
225:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 225b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
226:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 226b
	movw r12, #53760
	sub r4, r8, r12
	movw r6, #32
	mov r0, #2
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
227:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 227b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
228:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 228b
	add r1, r8, #160
	str r1, [r8, #0]
	add r1, r8, r7
	add r1, r1, #160
	str r1, [r8, #4]
	mov r1, #2
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #8]
	mov r1, #3
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #12]
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
	mov r3, #0
229:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 229b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
230:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r11, #0
231:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 231b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
232:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 232b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
	mov lr, r7
	mov r11, #0
233:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 233b
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
234:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 234b
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r11, r11, #1
	add r3, r3, r11
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 230b
	mov r9, #96
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #4
	mla r10, r10, r7, r8
	add r10, r10, #160
	add r12, r8, r7
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
235:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 235b
	add r0, r8, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #120]
	mov r0, #6
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #13
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #2
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #120]
	mov r4, #0
	sub r4, r4, r11
236:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 236b
	mov r0, #7
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #6
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
237:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 237b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #7
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
238:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 238b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	str r1, [r0, #0]
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
239:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 239b
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	eor r1, r1, #1
	str r1, [r0, #0]
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #383
	add r1, r1, r2
	movw r12, #53312
	sub r0, r8, r12
	movw lr, #384
240:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 240b
	movw r12, #53312
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	and r1, r1, #128
	cmp r1, #0
	beq 241f
	movw r12, #53312
	sub r1, r8, r12
	movw r12, #49792
	sub r0, r8, r12
	movw lr, #384
242:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 242b
	movw r12, #49792
	sub r0, r8, r12
	movw r1, #6224
	movw r5, #3072
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 243f
	b 244f
243:
	ldr r2, [sp, #96]
244:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 245f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
245:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 246f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 248f
	b 249f
248:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #108]
249:
	b 247f
246:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #108]
247:
241:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 250f
	b 251f
250:
	ldr r1, [sp, #60]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #60]
	ldr r2, [sp, #64]
	add r2, r2, #12
	add r12, sp, #0
	str r2, [r12, #64]
	movw r2, #12288
	cmp r1, r2
	beq 252f
	b 253f
252:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #108]
253:
251:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 218b
	ldr r0, [sp, #108]
	cmp r0, #0
	beq 254f
	ldr r0, [sp, #108]
	cmp r0, #1
	beq 256f
	b 257f
256:
	ldr r1, [sp, #56]
	ldr r0, [sp, #96]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #120]
	ldr r0, [sp, #100]
	sub r0, r0, r1
	movw r1, #49152
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 258f
	add r12, sp, #0
	str r1, [r12, #124]
	b 259f
258:
	add r12, sp, #0
	str r0, [r12, #124]
259:
	ldr r1, [sp, #120]
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #124]
	add r12, sp, #0
	str r1, [r12, #76]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #112]
260:
	ldr r0, [sp, #76]
	movw r1, #384
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 261f
	ldr r4, [sp, #72]
	movw r6, #384
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
263:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 263b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
264:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 264b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
265:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 265b
	str r11, [r8, #124]
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
266:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 266b
	str r11, [r8, #128]
	ldr r1, [r8, #124]
	ldr r2, [r8, #128]
	and r1, r1, r2
	str r1, [r8, #124]
	ldr r1, [r8, #124]
	cmp r1, #0
	beq 267f
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #49536
	sub r0, r8, r12
	movw lr, #384
268:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 268b
	mov r1, #10
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #46400
	sub r0, r8, r12
	movw lr, #384
269:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 269b
	mov r1, #9
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #45224
	sub r0, r8, r12
	movw lr, #356
270:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 270b
	movw r12, #49792
	sub r0, r8, r12
	movw r1, #6224
	bl {vg_dsa_pow_48_89}
	movw r12, #46008
	sub r1, r8, r12
	mov r0, #12
	mla r0, r0, r7, r8
	add r0, r0, #160
	movw lr, #384
271:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 271b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #12
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
272:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 272b
	str r11, [r8, #136]
	ldr r1, [r8, #136]
	cmp r1, #0
	beq 273f
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #383
	add r1, r1, r2
	movw r12, #52160
	sub r0, r8, r12
	movw lr, #384
274:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 274b
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #112]
273:
267:
	ldr r1, [sp, #72]
	movw r2, #384
	add r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #76]
	sub r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #76]
	b 262f
261:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #112]
262:
	ldr r0, [sp, #112]
	cmp r0, #4
	beq 260b
	ldr r0, [sp, #72]
	ldr r1, [sp, #96]
	sub r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #56]
	ldr r0, [sp, #112]
	cmp r0, #1
	beq 275f
	ldr r0, [sp, #124]
	movw r1, #49152
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 277f
	b 278f
277:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
278:
	b 276f
275:
	movw r12, #53312
	sub r1, r8, r12
	movw r12, #51776
	sub r0, r8, r12
	movw lr, #384
279:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 279b
	movw r12, #53760
	sub r1, r8, r12
	movw r12, #51392
	sub r0, r8, r12
	movw lr, #32
280:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 280b
	movw r12, #52160
	sub r1, r8, r12
	movw r12, #51360
	sub r0, r8, r12
	movw lr, #384
281:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 281b
	movw r12, #51776
	sub r0, r8, r12
	movw r1, #800
	movw r2, #384
	mov r3, #32
	movw r12, #49792
	sub r4, r8, r12
	movw r5, #6224
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters}
	ldr r4, [sp], #32
	cmp r0, #1
	beq 282f
	b 283f
282:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #80]
283:
276:
257:
	b 255f
254:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
255:
217:
	b 215f
214:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
215:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 284f
	b 285f
284:
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #116]
	ldr r0, [sp, #52]
	sub r0, r0, #1
	add r12, sp, #0
	str r0, [r12, #52]
285:
	b 28f
27:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
28:
	b 26f
25:
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #80]
26:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 24b
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 286f
	ldr r0, [sp, #80]
	cmp r0, #2
	beq 288f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 289f
288:
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #384
	movt r1, #192
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 290f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 291f
290:
	movw r1, #32768
	movt r1, #1
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 292f
	b 293f
292:
	mov r0, r1
293:
	add r0, r0, r0
	movw r1, #384
	movt r1, #192
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 294f
	mov r0, r1
294:
	mov r3, r0
	ldr r2, [sp, #52]
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
291:
289:
	b 287f
286:
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
287:
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 295f
	ldr r0, [sp, #40]
	mov r3, #0
	movw lr, #800
297:
	strb r3, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 297b
	b 296f
295:
	ldr r0, [sp, #40]
	movw r12, #51776
	sub r1, r8, r12
	movw lr, #800
298:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 298b
296:
	ldr r1, [sp, #68]
	ldr r0, [sp, #108]
	mov r2, #0
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #112]
	str r0, [r1, #24]
	str r2, [r1, #28]
	ldr r1, [sp, #44]
	ldr r0, [sp, #60]
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #64]
	b 23f
22:
	ldr r8, [sp, #84]
	movw r12, #37504
	add r8, r8, r12
	mov r9, #64
	add r7, r9, #2
	lsl r7, r7, #2
	movw r12, #37504
	sub r0, r8, r12
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	str r3, [r0, #32]
	str r3, [r0, #36]
	str r3, [r0, #40]
	str r3, [r0, #44]
	str r3, [r0, #48]
	str r3, [r0, #52]
	str r3, [r0, #56]
	str r3, [r0, #60]
	mov r1, #128
	strb r1, [r0, #32]
	mov r1, #1
	strb r1, [r0, #62]
	mov r1, #0
	strb r1, [r0, #63]
299:
	ldr r0, [sp, #52]
	cmp r0, #0
	beq 2100f
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #32
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2102f
	ldr r0, [sp, #96]
	ldr r1, [sp, #116]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #48]
	add r1, r1, #32
	add r12, sp, #0
	str r1, [r12, #56]
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2104:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2104b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37376
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	movw r12, #37376
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	ldrb r1, [r0, #31]
	orr r1, r1, #1
	strb r1, [r0, #31]
	movw r12, #37376
	sub r1, r8, r12
	movw r12, #33408
	sub r0, r8, r12
	movw lr, #32
2105:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2105b
	movw r12, #33408
	sub r0, r8, r12
	movw r1, #4176
	movw r5, #256
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 2106f
	b 2107f
2106:
	ldr r2, [sp, #96]
2107:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2108f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2108:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2109f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2111f
	b 2112f
2111:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #108]
2113:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #72]
	movw r12, #37088
	sub r0, r8, r12
	add r12, sp, #0
	str r0, [r12, #76]
2114:
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2115:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2115b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	ldr r2, [sp, #72]
	add r1, r1, r2
	mov r2, #32
2116:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2116b
	ldr r6, [sp, #76]
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	ldr r1, [sp, #72]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r0, [sp, #76]
	sub r0, r0, #32
	add r12, sp, #0
	str r0, [r12, #76]
	cmp r1, #8
	bne 2114b
	movw r12, #37312
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	str r9, [r8, #16]
	add r0, r8, #160
	mov lr, #15
	mul lr, lr, r7
	lsr lr, lr, #2
	mov r3, #0
2117:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2117b
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #1
	str r1, [r0, #0]
	movw r12, #37312
	sub r4, r8, r12
	movw r6, #256
	add r0, r8, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2118:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2118b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2119:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2119b
	movw r12, #37312
	sub r4, r8, r12
	movw r6, #256
	mov r0, #4
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2120:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2120b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2121:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2121b
	movw r12, #37376
	sub r4, r8, r12
	movw r6, #32
	mov r0, #2
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2122:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2122b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2123:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2123b
	add r1, r8, #160
	str r1, [r8, #0]
	add r1, r8, r7
	add r1, r1, #160
	str r1, [r8, #4]
	mov r1, #2
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #8]
	mov r1, #3
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #12]
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
	mov r3, #0
2124:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2124b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
2125:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r11, #0
2126:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2126b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
2127:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2127b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
	mov lr, r7
	mov r11, #0
2128:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2128b
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
2129:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2129b
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r11, r11, #1
	add r3, r3, r11
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 2125b
	mov r9, #64
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #4
	mla r10, r10, r7, r8
	add r10, r10, #160
	add r12, r8, r7
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2130:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2130b
	add r0, r8, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #120]
	mov r0, #6
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #13
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #2
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #120]
	mov r4, #0
	sub r4, r4, r11
2131:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2131b
	mov r0, #7
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #6
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2132:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2132b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #7
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2133:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2133b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	str r1, [r0, #0]
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2134:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2134b
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	eor r1, r1, #1
	str r1, [r0, #0]
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #255
	add r1, r1, r2
	movw r12, #36928
	sub r0, r8, r12
	movw lr, #256
2135:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2135b
	movw r12, #36928
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	and r1, r1, #128
	cmp r1, #0
	beq 2136f
	movw r12, #36928
	sub r1, r8, r12
	movw r12, #33408
	sub r0, r8, r12
	movw lr, #256
2137:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2137b
	movw r12, #33408
	sub r0, r8, r12
	movw r1, #4176
	movw r5, #2048
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 2138f
	b 2139f
2138:
	ldr r2, [sp, #96]
2139:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2140f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2140:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2141f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2143f
	b 2144f
2143:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #108]
2144:
	b 2142f
2141:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #108]
2142:
2136:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2145f
	b 2146f
2145:
	ldr r1, [sp, #60]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #60]
	ldr r2, [sp, #64]
	add r2, r2, #8
	add r12, sp, #0
	str r2, [r12, #64]
	movw r2, #8192
	cmp r1, r2
	beq 2147f
	b 2148f
2147:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #108]
2148:
2146:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2113b
	ldr r0, [sp, #108]
	cmp r0, #0
	beq 2149f
	ldr r0, [sp, #108]
	cmp r0, #1
	beq 2151f
	b 2152f
2151:
	ldr r1, [sp, #56]
	ldr r0, [sp, #96]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #120]
	ldr r0, [sp, #100]
	sub r0, r0, r1
	movw r1, #32768
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2153f
	add r12, sp, #0
	str r1, [r12, #124]
	b 2154f
2153:
	add r12, sp, #0
	str r0, [r12, #124]
2154:
	ldr r1, [sp, #120]
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #124]
	add r12, sp, #0
	str r1, [r12, #76]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #112]
2155:
	ldr r0, [sp, #76]
	movw r1, #256
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2156f
	ldr r4, [sp, #72]
	movw r6, #256
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2158:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2158b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2159:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2159b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2160:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2160b
	str r11, [r8, #124]
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2161:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2161b
	str r11, [r8, #128]
	ldr r1, [r8, #124]
	ldr r2, [r8, #128]
	and r1, r1, r2
	str r1, [r8, #124]
	ldr r1, [r8, #124]
	cmp r1, #0
	beq 2162f
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #33152
	sub r0, r8, r12
	movw lr, #256
2163:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2163b
	mov r1, #10
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #31040
	sub r0, r8, r12
	movw lr, #256
2164:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2164b
	mov r1, #9
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #30248
	sub r0, r8, r12
	movw lr, #228
2165:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2165b
	movw r12, #33408
	sub r0, r8, r12
	movw r1, #4176
	bl {vg_dsa_pow_32_57}
	movw r12, #30776
	sub r1, r8, r12
	mov r0, #12
	mla r0, r0, r7, r8
	add r0, r0, #160
	movw lr, #256
2166:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2166b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #12
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2167:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2167b
	str r11, [r8, #136]
	ldr r1, [r8, #136]
	cmp r1, #0
	beq 2168f
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #255
	add r1, r1, r2
	movw r12, #35776
	sub r0, r8, r12
	movw lr, #256
2169:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2169b
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #112]
2168:
2162:
	ldr r1, [sp, #72]
	movw r2, #256
	add r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #76]
	sub r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #76]
	b 2157f
2156:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #112]
2157:
	ldr r0, [sp, #112]
	cmp r0, #4
	beq 2155b
	ldr r0, [sp, #72]
	ldr r1, [sp, #96]
	sub r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #56]
	ldr r0, [sp, #112]
	cmp r0, #1
	beq 2170f
	ldr r0, [sp, #124]
	movw r1, #32768
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2172f
	b 2173f
2172:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2173:
	b 2171f
2170:
	movw r12, #36928
	sub r1, r8, r12
	movw r12, #35392
	sub r0, r8, r12
	movw lr, #256
2174:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2174b
	movw r12, #37376
	sub r1, r8, r12
	movw r12, #35136
	sub r0, r8, r12
	movw lr, #32
2175:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2175b
	movw r12, #35776
	sub r1, r8, r12
	movw r12, #35104
	sub r0, r8, r12
	movw lr, #256
2176:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2176b
	movw r12, #35392
	sub r0, r8, r12
	movw r1, #544
	movw r2, #256
	mov r3, #32
	movw r12, #33408
	sub r4, r8, r12
	movw r5, #4176
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters}
	ldr r4, [sp], #32
	cmp r0, #1
	beq 2177f
	b 2178f
2177:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #80]
2178:
2171:
2152:
	b 2150f
2149:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2150:
2112:
	b 2110f
2109:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2110:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2179f
	b 2180f
2179:
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #116]
	ldr r0, [sp, #52]
	sub r0, r0, #1
	add r12, sp, #0
	str r0, [r12, #52]
2180:
	b 2103f
2102:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2103:
	b 2101f
2100:
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #80]
2101:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 299b
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2181f
	ldr r0, [sp, #80]
	cmp r0, #2
	beq 2183f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2184f
2183:
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #256
	movt r1, #128
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2185f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2186f
2185:
	movw r1, #0
	movt r1, #1
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2187f
	b 2188f
2187:
	mov r0, r1
2188:
	add r0, r0, r0
	movw r1, #256
	movt r1, #128
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2189f
	mov r0, r1
2189:
	mov r3, r0
	ldr r2, [sp, #52]
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2186:
2184:
	b 2182f
2181:
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2182:
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2190f
	ldr r0, [sp, #40]
	mov r3, #0
	movw lr, #544
2192:
	strb r3, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2192b
	b 2191f
2190:
	ldr r0, [sp, #40]
	movw r12, #35392
	sub r1, r8, r12
	movw lr, #544
2193:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2193b
2191:
	ldr r1, [sp, #68]
	ldr r0, [sp, #108]
	mov r2, #0
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #112]
	str r0, [r1, #24]
	str r2, [r1, #28]
	ldr r1, [sp, #44]
	ldr r0, [sp, #60]
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #64]
23:
	b 21f
20:
	ldr r8, [sp, #84]
	movw r12, #21120
	add r8, r8, r12
	mov r9, #32
	add r7, r9, #2
	lsl r7, r7, #2
	movw r12, #21120
	sub r0, r8, r12
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	str r3, [r0, #32]
	str r3, [r0, #36]
	str r3, [r0, #40]
	str r3, [r0, #44]
	str r3, [r0, #48]
	str r3, [r0, #52]
	str r3, [r0, #56]
	str r3, [r0, #60]
	mov r1, #128
	strb r1, [r0, #20]
	mov r1, #0
	strb r1, [r0, #62]
	mov r1, #160
	strb r1, [r0, #63]
2194:
	ldr r0, [sp, #52]
	cmp r0, #0
	beq 2195f
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #20
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2197f
	ldr r0, [sp, #96]
	ldr r1, [sp, #116]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #48]
	add r1, r1, #20
	add r12, sp, #0
	str r1, [r12, #56]
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2199:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2199b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20992
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	movw r12, #20992
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	ldrb r1, [r0, #19]
	orr r1, r1, #1
	strb r1, [r0, #19]
	movw r12, #20992
	sub r1, r8, r12
	movw r12, #17024
	sub r0, r8, r12
	movw lr, #20
2200:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2200b
	movw r12, #17024
	sub r0, r8, r12
	movw r1, #2128
	movw r5, #160
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 2201f
	b 2202f
2201:
	ldr r2, [sp, #96]
2202:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2203f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2203:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2204f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2206f
	b 2207f
2206:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #108]
2208:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #72]
	movw r12, #20820
	sub r0, r8, r12
	add r12, sp, #0
	str r0, [r12, #76]
2209:
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2210:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2210b
	movw r12, #21101
	sub r0, r8, r12
	ldr r1, [sp, #64]
	ldr r2, [sp, #72]
	add r1, r1, r2
	mov r2, #20
2211:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2211b
	ldr r6, [sp, #76]
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	ldr r1, [sp, #72]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r0, [sp, #76]
	sub r0, r0, #20
	add r12, sp, #0
	str r0, [r12, #76]
	cmp r1, #7
	bne 2209b
	movw r12, #20928
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	str r9, [r8, #16]
	add r0, r8, #160
	mov lr, #15
	mul lr, lr, r7
	lsr lr, lr, #2
	mov r3, #0
2212:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2212b
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #1
	str r1, [r0, #0]
	movw r12, #20928
	sub r4, r8, r12
	movw r6, #128
	add r0, r8, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2213:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2213b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2214:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2214b
	movw r12, #20928
	sub r4, r8, r12
	movw r6, #128
	mov r0, #4
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2215:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2215b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2216:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2216b
	movw r12, #20992
	sub r4, r8, r12
	movw r6, #20
	mov r0, #2
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2217:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2217b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2218:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2218b
	add r1, r8, #160
	str r1, [r8, #0]
	add r1, r8, r7
	add r1, r1, #160
	str r1, [r8, #4]
	mov r1, #2
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #8]
	mov r1, #3
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #12]
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
	mov r3, #0
2219:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2219b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
2220:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r11, #0
2221:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2221b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
2222:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2222b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
	mov lr, r7
	mov r11, #0
2223:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2223b
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
2224:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2224b
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r11, r11, #1
	add r3, r3, r11
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 2220b
	mov r9, #32
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #4
	mla r10, r10, r7, r8
	add r10, r10, #160
	add r12, r8, r7
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2225:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2225b
	add r0, r8, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #120]
	mov r0, #6
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #13
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #2
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #120]
	mov r4, #0
	sub r4, r4, r11
2226:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2226b
	mov r0, #7
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #6
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2227:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2227b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #7
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2228:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2228b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	str r1, [r0, #0]
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2229:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2229b
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	eor r1, r1, #1
	str r1, [r0, #0]
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #127
	add r1, r1, r2
	movw r12, #20544
	sub r0, r8, r12
	movw lr, #128
2230:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2230b
	movw r12, #20544
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	and r1, r1, #128
	cmp r1, #0
	beq 2231f
	movw r12, #20544
	sub r1, r8, r12
	movw r12, #17024
	sub r0, r8, r12
	movw lr, #128
2232:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2232b
	movw r12, #17024
	sub r0, r8, r12
	movw r1, #2128
	movw r5, #1024
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 2233f
	b 2234f
2233:
	ldr r2, [sp, #96]
2234:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2235f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2235:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2236f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2238f
	b 2239f
2238:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #108]
2239:
	b 2237f
2236:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #108]
2237:
2231:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2240f
	b 2241f
2240:
	ldr r1, [sp, #60]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #60]
	ldr r2, [sp, #64]
	add r2, r2, #7
	add r12, sp, #0
	str r2, [r12, #64]
	movw r2, #4096
	cmp r1, r2
	beq 2242f
	b 2243f
2242:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #108]
2243:
2241:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2208b
	ldr r0, [sp, #108]
	cmp r0, #0
	beq 2244f
	ldr r0, [sp, #108]
	cmp r0, #1
	beq 2246f
	b 2247f
2246:
	ldr r1, [sp, #56]
	ldr r0, [sp, #96]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #120]
	ldr r0, [sp, #100]
	sub r0, r0, r1
	movw r1, #16384
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2248f
	add r12, sp, #0
	str r1, [r12, #124]
	b 2249f
2248:
	add r12, sp, #0
	str r0, [r12, #124]
2249:
	ldr r1, [sp, #120]
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #124]
	add r12, sp, #0
	str r1, [r12, #76]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #112]
2250:
	ldr r0, [sp, #76]
	movw r1, #128
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2251f
	ldr r4, [sp, #72]
	movw r6, #128
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2253:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2253b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2254:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2254b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2255:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2255b
	str r11, [r8, #124]
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2256:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2256b
	str r11, [r8, #128]
	ldr r1, [r8, #124]
	ldr r2, [r8, #128]
	and r1, r1, r2
	str r1, [r8, #124]
	ldr r1, [r8, #124]
	cmp r1, #0
	beq 2257f
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #16768
	sub r0, r8, r12
	movw lr, #128
2258:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2258b
	mov r1, #10
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #15680
	sub r0, r8, r12
	movw lr, #128
2259:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2259b
	mov r1, #9
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #15272
	sub r0, r8, r12
	movw lr, #112
2260:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2260b
	movw r12, #17024
	sub r0, r8, r12
	movw r1, #2128
	bl {vg_dsa_pow_16_28}
	movw r12, #15544
	sub r1, r8, r12
	mov r0, #12
	mla r0, r0, r7, r8
	add r0, r0, #160
	movw lr, #128
2261:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2261b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #12
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2262:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2262b
	str r11, [r8, #136]
	ldr r1, [r8, #136]
	cmp r1, #0
	beq 2263f
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #127
	add r1, r1, r2
	movw r12, #19392
	sub r0, r8, r12
	movw lr, #128
2264:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2264b
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #112]
2263:
2257:
	ldr r1, [sp, #72]
	movw r2, #128
	add r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #76]
	sub r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #76]
	b 2252f
2251:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #112]
2252:
	ldr r0, [sp, #112]
	cmp r0, #4
	beq 2250b
	ldr r0, [sp, #72]
	ldr r1, [sp, #96]
	sub r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #56]
	ldr r0, [sp, #112]
	cmp r0, #1
	beq 2265f
	ldr r0, [sp, #124]
	movw r1, #16384
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2267f
	b 2268f
2267:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2268:
	b 2266f
2265:
	movw r12, #20544
	sub r1, r8, r12
	movw r12, #19008
	sub r0, r8, r12
	movw lr, #128
2269:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2269b
	movw r12, #20992
	sub r1, r8, r12
	movw r12, #18880
	sub r0, r8, r12
	movw lr, #20
2270:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2270b
	movw r12, #19392
	sub r1, r8, r12
	movw r12, #18860
	sub r0, r8, r12
	movw lr, #128
2271:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2271b
	movw r12, #19008
	sub r0, r8, r12
	movw r1, #276
	movw r2, #128
	mov r3, #20
	movw r12, #17024
	sub r4, r8, r12
	movw r5, #2128
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters}
	ldr r4, [sp], #32
	cmp r0, #1
	beq 2272f
	b 2273f
2272:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #80]
2273:
2266:
2247:
	b 2245f
2244:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2245:
2207:
	b 2205f
2204:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2205:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2274f
	b 2275f
2274:
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #116]
	ldr r0, [sp, #52]
	sub r0, r0, #1
	add r12, sp, #0
	str r0, [r12, #52]
2275:
	b 2198f
2197:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2198:
	b 2196f
2195:
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #80]
2196:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2194b
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2276f
	ldr r0, [sp, #80]
	cmp r0, #2
	beq 2278f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2279f
2278:
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #128
	movt r1, #64
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2280f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2281f
2280:
	movw r1, #32768
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2282f
	b 2283f
2282:
	mov r0, r1
2283:
	add r0, r0, r0
	movw r1, #128
	movt r1, #64
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2284f
	mov r0, r1
2284:
	mov r3, r0
	ldr r2, [sp, #52]
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2281:
2279:
	b 2277f
2276:
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2277:
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2285f
	ldr r0, [sp, #40]
	mov r3, #0
	movw lr, #276
2287:
	strb r3, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2287b
	b 2286f
2285:
	ldr r0, [sp, #40]
	movw r12, #19008
	sub r1, r8, r12
	movw lr, #276
2288:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2288b
2286:
	ldr r1, [sp, #68]
	ldr r0, [sp, #108]
	mov r2, #0
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #112]
	str r0, [r1, #24]
	str r2, [r1, #28]
	ldr r1, [sp, #44]
	ldr r0, [sp, #60]
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #64]
21:
	ldr r4, [sp, #0]
	ldr r5, [sp, #4]
	ldr r6, [sp, #8]
	ldr r7, [sp, #12]
	ldr r8, [sp, #16]
	ldr r9, [sp, #20]
	ldr r10, [sp, #24]
	ldr r11, [sp, #28]
	ldr lr, [sp, #32]
	add sp, sp, #128
	sub sp, sp, #352
	add r12, sp, #0
	mov r2, #0
	mov r3, #11
2289:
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
	bne 2289b
	add sp, sp, #352
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6
