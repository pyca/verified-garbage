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
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #40
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #48]
	str lr, [r12, #0]
	ldr lr, [sp, #52]
	str lr, [r12, #4]
	ldr lr, [sp, #56]
	str lr, [r12, #8]
	ldr lr, [sp, #60]
	str lr, [r12, #12]
	ldr lr, [sp, #64]
	str lr, [r12, #16]
	ldr lr, [sp, #68]
	str lr, [r12, #20]
	ldr lr, [sp, #72]
	str lr, [r12, #24]
	ldr lr, [sp, #76]
	str lr, [r12, #28]
	ldr lr, [sp, #80]
	str lr, [r12, #32]
	ldr lr, [sp, #44]
	sub sp, sp, #112
	ldr r12, [sp]
	mov r12, #0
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
	mov r10, r12
	str r0, [r10, #96]
	str r1, [r10, #100]
	str r2, [r10, #104]
	str r3, [r10, #108]
	mov r0, #0
	str r0, [r10, #36]
	mov r0, #8
	str r0, [r10, #40]
	mov r0, #0
	str r0, [r10, #64]
	str r0, [r10, #68]
	str r0, [r10, #72]
	str r0, [r10, #76]
	str r0, [r10, #80]
	str r0, [r10, #84]
	str r0, [r10, #88]
	str r0, [r10, #92]
	ldr r1, [r10, #108]
	ldr r0, [r10, #116]
	add r1, r1, r0
	ldr r2, [r10, #120]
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
	ldr r1, [r10, #108]
	ldr r0, [r10, #116]
	add r1, r1, r0
	ldr r0, [r10, #120]
	add r1, r1, r0
	sub r1, r1, r3
	str r1, [r10, #48]
	str r3, [r10, #52]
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
	str r5, [r10, #56]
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
	str r0, [r10, #44]
	mov r0, #4
	str r0, [r10, #60]
224:
	ldr r0, [r10, #136]
	ldr r7, [r10, #36]
	sub r0, r0, r7
	ldr r7, [r10, #52]
	subs r0, r0, r7
	mov r0, #0
	adc r0, r0, #0
	cmp r0, #0
	beq 225f
	ldr r1, [r10, #132]
	ldr r0, [r10, #36]
	add r1, r1, r0
	ldr r2, [r10, #52]
	add r4, r10, #64
	ldr r0, [r10, #120]
	add r4, r4, r0
	sub r4, r4, r2
	ldrb r0, [r1, #0]
	ldr r7, [r10, #56]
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
	ldr r0, [r10, #36]
	ldr r7, [r10, #52]
	add r0, r0, r7
	str r0, [r10, #36]
	add r4, r10, #64
	ldr r0, [r10, #120]
	add r4, r4, r0
	ldr r1, [r10, #48]
	ldr r2, [r10, #52]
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
	ldr r0, [r10, #44]
	subs r0, r0, #1
	str r0, [r10, #44]
	beq 233f
	b 234f
233:
	str r0, [r10, #60]
234:
	b 232f
231:
	mov r0, #1
	str r0, [r10, #60]
232:
	b 226f
225:
	mov r0, #2
	str r0, [r10, #60]
226:
	ldr r0, [r10, #60]
	cmp r0, #4
	beq 224b
	ldr r0, [r10, #60]
	cmp r0, #1
	beq 235f
	b 236f
235:
	ldr r0, [r10, #96]
	ldr r1, [r10, #100]
	ldr r2, [r10, #108]
	ldr r3, [r10, #112]
	ldr r4, [r10, #116]
	add r5, r10, #64
	ldr r6, [r10, #120]
	ldr r7, [r10, #124]
	ldr r8, [r10, #128]
	ldr r9, [r10, #140]
	ldr r10, [r10, #144]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_sign_prevalidated_umaal}
	ldr r4, [sp], #32
	add r10, sp, #0
	str r0, [r10, #60]
	cmp r0, #0
	beq 237f
	b 238f
237:
	ldr r0, [r10, #40]
	subs r0, r0, #1
	str r0, [r10, #40]
	bne 239f
	b 240f
239:
	mov r0, #4
	str r0, [r10, #60]
240:
238:
236:
	ldr r0, [r10, #60]
	cmp r0, #4
	beq 223b
	b 222f
221:
	str r0, [r10, #60]
222:
	ldr r0, [r10, #60]
	cmp r0, #1
	bne 241f
	b 242f
241:
	ldr r1, [r10, #96]
	ldr r2, [r10, #100]
	mov r0, #0
243:
	strb r0, [r1, #0]
	add r1, r1, #1
	subs r2, r2, #1
	bne 243b
242:
	mov r0, #0
	str r0, [r10, #64]
	str r0, [r10, #68]
	str r0, [r10, #72]
	str r0, [r10, #76]
	str r0, [r10, #80]
	str r0, [r10, #84]
	str r0, [r10, #88]
	str r0, [r10, #92]
	ldr r4, [r10, #104]
	ldr r0, [r10, #36]
	str r0, [r4, #0]
	mov r0, #0
	str r0, [r4, #4]
	ldr r0, [r10, #60]
	ldr r4, [r10, #0]
	ldr r5, [r10, #4]
	ldr r6, [r10, #8]
	ldr r7, [r10, #12]
	ldr r8, [r10, #16]
	ldr r9, [r10, #20]
	ldr r11, [r10, #28]
	ldr lr, [r10, #32]
	ldr r10, [r10, #24]
	add sp, sp, #112
	sub sp, sp, #144
	ldr r12, [sp]
	mov r12, #0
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
	add sp, sp, #40
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_validate_private_key_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #20]
	str lr, [r12, #4]
	ldr lr, [sp, #12]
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
	ldr r10, [r12, #80]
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
	bl {vg_dsa_pow_32_5_umaal}
	mov r12, r10
	movw r10, #14944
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
	ldr r10, [r12, #64]
	movw r8, #380
	add r8, r10, r8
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
	ldr r10, [r12, #72]
	movw r8, #380
	add r8, r10, r8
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
	ldr r10, [r12, #80]
	movw r8, #28
	add r8, r10, r8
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
	mov r10, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_pow_48_8_umaal}
	mov r12, r10
	movw r10, #14944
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
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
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
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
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
	ldr r10, [r12, #80]
	movw r8, #28
	add r8, r10, r8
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
	mov r10, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_8_umaal}
	mov r12, r10
	movw r10, #14944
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
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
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
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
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
	ldr r10, [r12, #80]
	movw r8, #24
	add r8, r10, r8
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
	mov r10, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7_umaal}
	mov r12, r10
	movw r10, #14944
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
	ldr r10, [r12, #64]
	movw r8, #124
	add r8, r10, r8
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
	ldr r10, [r12, #72]
	movw r8, #124
	add r8, r10, r8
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
	ldr r10, [r12, #80]
	movw r8, #16
	add r8, r10, r8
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
	mov r10, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_pow_16_5_umaal}
	mov r12, r10
	movw r10, #14944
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
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_derive_key_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #32]
	str lr, [r12, #0]
	ldr lr, [sp, #36]
	str lr, [r12, #4]
	ldr lr, [sp, #40]
	str lr, [r12, #8]
	ldr lr, [sp, #44]
	str lr, [r12, #12]
	ldr lr, [sp, #48]
	str lr, [r12, #16]
	ldr lr, [sp, #28]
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
	bl {vg_dsa_pow_32_5_umaal}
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
	bl {vg_dsa_parameters_384_32_umaal}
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
	bl {vg_dsa_pow_48_8_umaal}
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
	bl {vg_dsa_parameters_256_32_umaal}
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
	bl {vg_dsa_pow_32_8_umaal}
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
	bl {vg_dsa_parameters_256_28_umaal}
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
	bl {vg_dsa_pow_32_7_umaal}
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
	bl {vg_dsa_parameters_128_20_umaal}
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
	bl {vg_dsa_pow_16_5_umaal}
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
	ldr r11, [r12, #156]
	ldr lr, [r12, #160]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_generate_key_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #32
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #40]
	str lr, [r12, #0]
	ldr lr, [sp, #44]
	str lr, [r12, #4]
	ldr lr, [sp, #48]
	str lr, [r12, #8]
	ldr lr, [sp, #52]
	str lr, [r12, #12]
	ldr lr, [sp, #56]
	str lr, [r12, #16]
	ldr lr, [sp, #60]
	str lr, [r12, #20]
	ldr lr, [sp, #64]
	str lr, [r12, #24]
	ldr lr, [sp, #36]
	sub sp, sp, #112
	ldr r12, [sp]
	mov r12, #0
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
	mov r10, r12
	str r0, [r10, #96]
	str r1, [r10, #100]
	str r2, [r10, #104]
	str r3, [r10, #108]
	mov r0, #0
	str r0, [r10, #36]
	str r0, [r10, #60]
	ldr r0, [r10, #108]
	ldr r1, [r10, #112]
	ldr r2, [r10, #116]
	ldr r3, [r10, #120]
	ldr r4, [r10, #132]
	ldr r5, [r10, #136]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters_umaal}
	ldr r4, [sp], #32
	cmp r0, #0
	beq 20f
	mov r0, #0
	str r0, [r10, #64]
	str r0, [r10, #68]
	str r0, [r10, #72]
	str r0, [r10, #76]
	str r0, [r10, #80]
	str r0, [r10, #84]
	str r0, [r10, #88]
	str r0, [r10, #92]
	ldr r1, [r10, #108]
	ldr r0, [r10, #116]
	add r1, r1, r0
	ldr r2, [r10, #120]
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
	ldr r1, [r10, #108]
	ldr r0, [r10, #116]
	add r1, r1, r0
	ldr r0, [r10, #120]
	add r1, r1, r0
	sub r1, r1, r3
	str r1, [r10, #48]
	str r3, [r10, #52]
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
	str r5, [r10, #56]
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
	str r0, [r10, #44]
	mov r0, #4
	str r0, [r10, #60]
222:
	ldr r0, [r10, #128]
	ldr r7, [r10, #36]
	sub r0, r0, r7
	ldr r7, [r10, #52]
	subs r0, r0, r7
	mov r0, #0
	adc r0, r0, #0
	cmp r0, #0
	beq 223f
	ldr r1, [r10, #124]
	ldr r0, [r10, #36]
	add r1, r1, r0
	ldr r2, [r10, #52]
	add r4, r10, #64
	ldr r0, [r10, #120]
	add r4, r4, r0
	sub r4, r4, r2
	ldrb r0, [r1, #0]
	ldr r7, [r10, #56]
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
	ldr r0, [r10, #36]
	ldr r7, [r10, #52]
	add r0, r0, r7
	str r0, [r10, #36]
	add r4, r10, #64
	ldr r0, [r10, #120]
	add r4, r4, r0
	ldr r1, [r10, #48]
	ldr r2, [r10, #52]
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
	ldr r0, [r10, #44]
	subs r0, r0, #1
	str r0, [r10, #44]
	beq 231f
	b 232f
231:
	str r0, [r10, #60]
232:
	b 230f
229:
	mov r0, #1
	str r0, [r10, #60]
230:
	b 224f
223:
	mov r0, #2
	str r0, [r10, #60]
224:
	ldr r0, [r10, #60]
	cmp r0, #4
	beq 222b
	ldr r0, [r10, #60]
	cmp r0, #1
	beq 233f
	b 234f
233:
	ldr r0, [r10, #96]
	ldr r1, [r10, #100]
	ldr r2, [r10, #108]
	ldr r3, [r10, #112]
	ldr r4, [r10, #116]
	add r5, r10, #64
	ldr r6, [r10, #120]
	ldr r7, [r10, #132]
	ldr r8, [r10, #136]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_derive_key_checked_umaal}
	ldr r4, [sp], #32
	str r0, [r10, #60]
234:
20:
	ldr r0, [r10, #60]
	cmp r0, #1
	bne 235f
	b 236f
235:
	ldr r1, [r10, #96]
	ldr r2, [r10, #100]
	mov r0, #0
237:
	strb r0, [r1, #0]
	add r1, r1, #1
	subs r2, r2, #1
	bne 237b
236:
	mov r0, #0
	str r0, [r10, #64]
	str r0, [r10, #68]
	str r0, [r10, #72]
	str r0, [r10, #76]
	str r0, [r10, #80]
	str r0, [r10, #84]
	str r0, [r10, #88]
	str r0, [r10, #92]
	ldr r4, [r10, #104]
	ldr r0, [r10, #36]
	str r0, [r4, #0]
	mov r0, #0
	str r0, [r4, #4]
	ldr r0, [r10, #60]
	ldr r4, [r10, #0]
	ldr r5, [r10, #4]
	ldr r6, [r10, #8]
	ldr r7, [r10, #12]
	ldr r8, [r10, #16]
	ldr r9, [r10, #20]
	ldr r11, [r10, #28]
	ldr lr, [r10, #32]
	ldr r10, [r10, #24]
	add sp, sp, #112
	sub sp, sp, #144
	ldr r12, [sp]
	mov r12, #0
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
	add sp, sp, #32
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_validate_public_key_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #20]
	str lr, [r12, #4]
	ldr lr, [sp, #12]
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
	mov r10, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #788
	bl {vg_dsa_public_validate_256_20_umaal}
	mov r12, r10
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
	mov r10, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #1184
	bl {vg_dsa_public_validate_384_32_umaal}
	mov r12, r10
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
	mov r10, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #800
	bl {vg_dsa_public_validate_256_32_umaal}
	mov r12, r10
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
	mov r10, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #796
	bl {vg_dsa_public_validate_256_28_umaal}
	mov r12, r10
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
	mov r10, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #404
	bl {vg_dsa_public_validate_128_20_umaal}
	mov r12, r10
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
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_verify_prevalidated_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #32]
	str lr, [r12, #0]
	ldr lr, [sp, #36]
	str lr, [r12, #4]
	ldr lr, [sp, #40]
	str lr, [r12, #8]
	ldr lr, [sp, #44]
	str lr, [r12, #12]
	ldr lr, [sp, #48]
	str lr, [r12, #16]
	ldr lr, [sp, #52]
	str lr, [r12, #20]
	ldr lr, [sp, #28]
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
	mov r0, r12
	bl {vg_dsa_minus_20_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_20_264_296}
	mov r0, r12
	bl {vg_dsa_range_20_264_s}
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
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
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #16
	add r8, r10, r8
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
	movw r10, #14912
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
224:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 224b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_pow_3_5_umaal}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
225:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 225b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
226:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 226b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
227:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 227b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
228:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 228b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14880
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
229:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 229b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
230:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 230b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
231:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 231b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
232:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 232b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
233:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 233b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
234:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 234b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
235:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 235b
	ldr r10, [r12, #76]
	movw r8, #252
	add r8, r10, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
236:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 236b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7932
	add r9, r12, r9
237:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 237b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
238:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 238b
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
239:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 239b
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
240:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 240b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
241:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 241b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
242:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 242b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32_umaal}
	mov r12, r4
	mov r10, r12
	mov r0, r12
	bl {vg_dsa_table2_32_umaal}
	mov r12, r10
	movw lr, #48
243:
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
	bne 243b
	mov r10, r12
	mov r0, r12
	movw r1, #80
	bl {vg_dsa_pow2_32_8_umaal}
	mov r12, r10
	movw r10, #14944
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
244:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 244b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
245:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 245b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14944
	add r10, r12, r10
	movw lr, #256
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
246:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 246b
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
	beq 247f
	mov r0, r12
	bl {vg_dsa_minus_32_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_32_264_296}
	mov r0, r12
	bl {vg_dsa_range_32_264_s}
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
249:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 249b
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
250:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 250b
	movw r10, #14912
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
251:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 251b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_8_umaal}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
252:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 252b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
253:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 253b
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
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
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
255:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 255b
	movw r10, #14880
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
256:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 256b
	movw r10, #14784
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
257:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 257b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
258:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 258b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
259:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 259b
	ldr r10, [r12, #84]
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
260:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 260b
	movw r10, #14784
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
261:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 261b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
262:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 262b
	ldr r10, [r12, #76]
	movw r8, #380
	add r8, r10, r8
	movw r10, #11232
	add r10, r12, r10
	movw r9, #11616
	add r9, r12, r9
263:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 263b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #11624
	add r10, r12, r10
	movw r9, #11656
	add r9, r12, r9
264:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 264b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
265:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 265b
	ldr r10, [r12, #64]
	movw r8, #380
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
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
	movw r8, #380
	add r8, r10, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
267:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 267b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
268:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 268b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
269:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 269b
	mov r4, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_context_48_umaal}
	mov r12, r4
	movw lr, #3784
	add lr, r12, lr
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
270:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 270b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #2608
	add r10, r12, r10
	movw r9, #2992
	add r9, r12, r9
271:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 271b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #4960
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
272:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 272b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
273:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 273b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
274:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 274b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #5352
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
275:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 275b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #11232
	add r10, r12, r10
	movw r9, #11616
	add r9, r12, r9
276:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 276b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
277:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 277b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #6528
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
278:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 278b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
279:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 279b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
280:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 280b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #5744
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
281:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 281b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
282:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 282b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
283:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 283b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #6136
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
284:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 284b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
285:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 285b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
286:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 286b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #6920
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
287:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 287b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
288:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 288b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
289:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 289b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #7312
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
290:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 290b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
291:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 291b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
292:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 292b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #7704
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
293:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 293b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
294:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 294b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
295:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 295b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #8096
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
296:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 296b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
297:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 297b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
298:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 298b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #8488
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
299:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 299b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2100:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2100b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
2101:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2101b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #8880
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2102:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2102b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2103:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2103b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
2104:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2104b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #9272
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2105:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2105b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2106:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2106b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
2107:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2107b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #9664
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2108:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2108b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2109:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2109b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
2110:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2110b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #10056
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2111:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2111b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2112:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2112b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
2113:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2113b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #10448
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2114:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2114b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2115:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2115b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
2116:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2116b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #10840
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2117:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2117b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #1816
	add r9, r12, r9
	mov r7, #0
2118:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2118b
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
2119:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #2608
	add r8, r12, r8
	movw r9, #2992
	add r9, r12, r9
2120:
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
	bne 2120b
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
2121:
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
	bne 2121b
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
	bne 2119b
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
2122:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2122b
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
	movw lr, #128
2124:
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
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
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
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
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
2137:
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
	bne 2137b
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
2138:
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
	bne 2138b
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
2139:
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
	bne 2139b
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
2140:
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
	bne 2140b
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
2141:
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
	bne 2141b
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
2142:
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
	bne 2142b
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
2143:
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
	bne 2143b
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
2144:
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
	bne 2144b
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
2145:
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
	bne 2145b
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
2146:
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
	bne 2146b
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
2147:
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
	bne 2147b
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
2148:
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
	bne 2148b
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
2149:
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
	bne 2149b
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
2150:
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
	bne 2150b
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
2151:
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
	bne 2151b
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
2152:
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
	bne 2152b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #1816
	add r9, r12, r9
	mov r7, #0
2153:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2153b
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
2154:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #4176
	add r8, r12, r8
	movw r9, #4560
	add r9, r12, r9
2155:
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
	bne 2155b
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
2156:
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
	bne 2156b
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
	bne 2154b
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
2157:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2157b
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
2158:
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
	bne 2158b
	subs lr, lr, #1
	bne 2124b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #1816
	add r9, r12, r9
	mov r7, #0
2159:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2159b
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
2160:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #2608
	add r8, r12, r8
	movw r9, #2992
	add r9, r12, r9
2161:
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
	bne 2161b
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
2162:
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
	bne 2162b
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
	bne 2160b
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
2163:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2163b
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
2164:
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
	bne 2164b
	movw r10, #14944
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
2165:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2165b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2166:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2166b
	movw r10, #14944
	add r10, r12, r10
	movw lr, #384
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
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
	mov r0, r12
	bl {vg_dsa_equal_32_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 248f
247:
	mov r0, #0
248:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2168f
	mov r0, r12
	bl {vg_dsa_minus_32_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_32_264_296}
	mov r0, r12
	bl {vg_dsa_range_32_264_s}
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2170:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2170b
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2171:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2171b
	movw r10, #14912
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2172:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2172b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_8_umaal}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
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
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2174:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2174b
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2175:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2175b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2176:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2176b
	movw r10, #14880
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2177:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2177b
	movw r10, #14784
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2178:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2178b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2179:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2179b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2180:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2180b
	ldr r10, [r12, #84]
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2181:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2181b
	movw r10, #14784
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2182:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2182b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2183:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2183b
	ldr r10, [r12, #76]
	movw r8, #252
	add r8, r10, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
2184:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2184b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7944
	add r9, r12, r9
2185:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2185b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2186:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2186b
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2187:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2187b
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2188:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2188b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
2189:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2189b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2190:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2190b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32_umaal}
	mov r12, r4
	mov r10, r12
	mov r0, r12
	bl {vg_dsa_table2_32_umaal}
	mov r12, r10
	mov r10, r12
	mov r0, r12
	movw r1, #128
	bl {vg_dsa_pow2_32_8_umaal}
	mov r12, r10
	movw r10, #14944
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
2191:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2191b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2192:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2192b
	movw r10, #14944
	add r10, r12, r10
	movw lr, #256
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2193:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2193b
	mov r0, r12
	bl {vg_dsa_equal_32_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2169f
2168:
	mov r0, #0
2169:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2194f
	mov r0, r12
	bl {vg_dsa_minus_28_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_28_264_296}
	mov r0, r12
	bl {vg_dsa_range_28_264_s}
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2196:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2196b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2197:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2197b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14912
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2198:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2198b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_7_umaal}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2199:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2199b
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2200:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2200b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2201:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2201b
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2202:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2202b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14880
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2203:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2203b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2204:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2204b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2205:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2205b
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2206:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2206b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	movw r8, #24
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2207:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2207b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2208:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2208b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2209:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2209b
	ldr r10, [r12, #76]
	movw r8, #252
	add r8, r10, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
2210:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2210b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7940
	add r9, r12, r9
2211:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2211b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2212:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2212b
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2213:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2213b
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2214:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2214b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
2215:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2215b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2216:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2216b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32_umaal}
	mov r12, r4
	mov r10, r12
	mov r0, r12
	bl {vg_dsa_table2_32_umaal}
	mov r12, r10
	movw lr, #16
2217:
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
	bne 2217b
	mov r10, r12
	mov r0, r12
	movw r1, #112
	bl {vg_dsa_pow2_32_8_umaal}
	mov r12, r10
	movw r10, #14944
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
2218:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2218b
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2219:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2219b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14944
	add r10, r12, r10
	movw lr, #256
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2220:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2220b
	mov r0, r12
	bl {vg_dsa_equal_28_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2195f
2194:
	mov r0, #0
2195:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2221f
	mov r0, r12
	bl {vg_dsa_minus_20_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_20_264_296}
	mov r0, r12
	bl {vg_dsa_range_20_264_s}
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2223:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2223b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2224:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2224b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14912
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2225:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2225b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_pow_3_5_umaal}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2226:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2226b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2227:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2227b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2228:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2228b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2229:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2229b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14880
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2230:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2230b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2231:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2231b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2232:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2232b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2233:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2233b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2234:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2234b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2235:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2235b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2236:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2236b
	ldr r10, [r12, #76]
	movw r8, #124
	add r8, r10, r8
	movw r10, #4064
	add r10, r12, r10
	movw r9, #4192
	add r9, r12, r9
2237:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2237b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #4200
	add r10, r12, r10
	movw r9, #4220
	add r9, r12, r9
2238:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2238b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2239:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2239b
	ldr r10, [r12, #64]
	movw r8, #124
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2240:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2240b
	ldr r10, [r12, #72]
	movw r8, #124
	add r8, r10, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2241:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2241b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
2242:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2242b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2243:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2243b
	mov r4, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_context_16_umaal}
	mov r12, r4
	movw lr, #1480
	add lr, r12, lr
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2244:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2244b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #1072
	add r10, r12, r10
	movw r9, #1200
	add r9, r12, r9
2245:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2245b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #1888
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2246:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2246b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2247:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2247b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2248:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2248b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #2024
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2249:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2249b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #4064
	add r10, r12, r10
	movw r9, #4192
	add r9, r12, r9
2250:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2250b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2251:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2251b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #2432
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2252:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2252b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2253:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2253b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2254:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2254b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #2160
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2255:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2255b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2256:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2256b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2257:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2257b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #2296
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2258:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2258b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2259:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2259b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2260:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2260b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #2568
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2261:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2261b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2262:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2262b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2263:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2263b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #2704
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2264:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2264b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2265:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2265b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2266:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2266b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #2840
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2267:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2267b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2268:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2268b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2269:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2269b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #2976
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2270:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2270b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2271:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2271b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2272:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2272b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #3112
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2273:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2273b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2274:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2274b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2275:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2275b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #3248
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2276:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2276b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2277:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2277b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2278:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2278b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #3384
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2279:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2279b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2280:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2280b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2281:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2281b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #3520
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2282:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2282b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2283:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2283b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2284:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2284b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #3656
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2285:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2285b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2286:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2286b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2287:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2287b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #3792
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2288:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2288b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2289:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2289b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2290:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2290b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #3928
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2291:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2291b
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2292:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2292b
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
2293:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1072
	add r8, r12, r8
	movw r9, #1200
	add r9, r12, r9
2294:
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
	bne 2294b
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
2295:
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
	bne 2295b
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
	bne 2293b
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
2296:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2296b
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
2297:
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
	bne 2297b
	movw lr, #80
2298:
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2299:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2299b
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
2300:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2301:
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
	bne 2301b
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
2302:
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
	bne 2302b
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
	bne 2300b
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
2303:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2303b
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
2304:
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
	bne 2304b
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2305:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2305b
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
2306:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2307:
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
	bne 2307b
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
2308:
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
	bne 2308b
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
	bne 2306b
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
2309:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2309b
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
2310:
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
	bne 2310b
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
2311:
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
	bne 2311b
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
2312:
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
	bne 2312b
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
2313:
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
	bne 2313b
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
2314:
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
	bne 2314b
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
2315:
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
	bne 2315b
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
2316:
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
	bne 2316b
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
2317:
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
	bne 2317b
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
2318:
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
	bne 2318b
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
2319:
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
	bne 2319b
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
2320:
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
	bne 2320b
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
2321:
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
	bne 2321b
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
2322:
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
	bne 2322b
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
2323:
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
	bne 2323b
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
2324:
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
	bne 2324b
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
2325:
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
	bne 2325b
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
2326:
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
	bne 2326b
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2327:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2327b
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
2328:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1616
	add r8, r12, r8
	movw r9, #1744
	add r9, r12, r9
2329:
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
	bne 2329b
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
2330:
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
	bne 2330b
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
	bne 2328b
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
2331:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2331b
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
2332:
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
	bne 2332b
	subs lr, lr, #1
	bne 2298b
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2333:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2333b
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
2334:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1072
	add r8, r12, r8
	movw r9, #1200
	add r9, r12, r9
2335:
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
	bne 2335b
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
2336:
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
	bne 2336b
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
	bne 2334b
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
2337:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2337b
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
2338:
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
	bne 2338b
	movw r10, #14944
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
2339:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2339b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2340:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2340b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14944
	add r10, r12, r10
	movw lr, #128
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2341:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2341b
	mov r0, r12
	bl {vg_dsa_equal_20_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2222f
2221:
	mov r0, #0
2222:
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
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_sign_random_prevalidated:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #40
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #48]
	str lr, [r12, #0]
	ldr lr, [sp, #52]
	str lr, [r12, #4]
	ldr lr, [sp, #56]
	str lr, [r12, #8]
	ldr lr, [sp, #60]
	str lr, [r12, #12]
	ldr lr, [sp, #64]
	str lr, [r12, #16]
	ldr lr, [sp, #68]
	str lr, [r12, #20]
	ldr lr, [sp, #72]
	str lr, [r12, #24]
	ldr lr, [sp, #76]
	str lr, [r12, #28]
	ldr lr, [sp, #80]
	str lr, [r12, #32]
	ldr lr, [sp, #44]
	sub sp, sp, #112
	ldr r12, [sp]
	mov r12, #0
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
	mov r10, r12
	str r0, [r10, #96]
	str r1, [r10, #100]
	str r2, [r10, #104]
	str r3, [r10, #108]
	mov r0, #0
	str r0, [r10, #36]
	mov r0, #8
	str r0, [r10, #40]
	mov r0, #0
	str r0, [r10, #64]
	str r0, [r10, #68]
	str r0, [r10, #72]
	str r0, [r10, #76]
	str r0, [r10, #80]
	str r0, [r10, #84]
	str r0, [r10, #88]
	str r0, [r10, #92]
	ldr r1, [r10, #108]
	ldr r0, [r10, #116]
	add r1, r1, r0
	ldr r2, [r10, #120]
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
	ldr r1, [r10, #108]
	ldr r0, [r10, #116]
	add r1, r1, r0
	ldr r0, [r10, #120]
	add r1, r1, r0
	sub r1, r1, r3
	str r1, [r10, #48]
	str r3, [r10, #52]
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
	str r5, [r10, #56]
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
	str r0, [r10, #44]
	mov r0, #4
	str r0, [r10, #60]
224:
	ldr r0, [r10, #136]
	ldr r7, [r10, #36]
	sub r0, r0, r7
	ldr r7, [r10, #52]
	subs r0, r0, r7
	mov r0, #0
	adc r0, r0, #0
	cmp r0, #0
	beq 225f
	ldr r1, [r10, #132]
	ldr r0, [r10, #36]
	add r1, r1, r0
	ldr r2, [r10, #52]
	add r4, r10, #64
	ldr r0, [r10, #120]
	add r4, r4, r0
	sub r4, r4, r2
	ldrb r0, [r1, #0]
	ldr r7, [r10, #56]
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
	ldr r0, [r10, #36]
	ldr r7, [r10, #52]
	add r0, r0, r7
	str r0, [r10, #36]
	add r4, r10, #64
	ldr r0, [r10, #120]
	add r4, r4, r0
	ldr r1, [r10, #48]
	ldr r2, [r10, #52]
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
	ldr r0, [r10, #44]
	subs r0, r0, #1
	str r0, [r10, #44]
	beq 233f
	b 234f
233:
	str r0, [r10, #60]
234:
	b 232f
231:
	mov r0, #1
	str r0, [r10, #60]
232:
	b 226f
225:
	mov r0, #2
	str r0, [r10, #60]
226:
	ldr r0, [r10, #60]
	cmp r0, #4
	beq 224b
	ldr r0, [r10, #60]
	cmp r0, #1
	beq 235f
	b 236f
235:
	ldr r0, [r10, #96]
	ldr r1, [r10, #100]
	ldr r2, [r10, #108]
	ldr r3, [r10, #112]
	ldr r4, [r10, #116]
	add r5, r10, #64
	ldr r6, [r10, #120]
	ldr r7, [r10, #124]
	ldr r8, [r10, #128]
	ldr r9, [r10, #140]
	ldr r10, [r10, #144]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_sign_prevalidated}
	ldr r4, [sp], #32
	add r10, sp, #0
	str r0, [r10, #60]
	cmp r0, #0
	beq 237f
	b 238f
237:
	ldr r0, [r10, #40]
	subs r0, r0, #1
	str r0, [r10, #40]
	bne 239f
	b 240f
239:
	mov r0, #4
	str r0, [r10, #60]
240:
238:
236:
	ldr r0, [r10, #60]
	cmp r0, #4
	beq 223b
	b 222f
221:
	str r0, [r10, #60]
222:
	ldr r0, [r10, #60]
	cmp r0, #1
	bne 241f
	b 242f
241:
	ldr r1, [r10, #96]
	ldr r2, [r10, #100]
	mov r0, #0
243:
	strb r0, [r1, #0]
	add r1, r1, #1
	subs r2, r2, #1
	bne 243b
242:
	mov r0, #0
	str r0, [r10, #64]
	str r0, [r10, #68]
	str r0, [r10, #72]
	str r0, [r10, #76]
	str r0, [r10, #80]
	str r0, [r10, #84]
	str r0, [r10, #88]
	str r0, [r10, #92]
	ldr r4, [r10, #104]
	ldr r0, [r10, #36]
	str r0, [r4, #0]
	mov r0, #0
	str r0, [r4, #4]
	ldr r0, [r10, #60]
	ldr r4, [r10, #0]
	ldr r5, [r10, #4]
	ldr r6, [r10, #8]
	ldr r7, [r10, #12]
	ldr r8, [r10, #16]
	ldr r9, [r10, #20]
	ldr r11, [r10, #28]
	ldr lr, [r10, #32]
	ldr r10, [r10, #24]
	add sp, sp, #112
	sub sp, sp, #144
	ldr r12, [sp]
	mov r12, #0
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
	add sp, sp, #40
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_validate_private_key:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #20]
	str lr, [r12, #4]
	ldr lr, [sp, #12]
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
	ldr r10, [r12, #80]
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
	movw r10, #14944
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
	ldr r10, [r12, #64]
	movw r8, #380
	add r8, r10, r8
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
	ldr r10, [r12, #72]
	movw r8, #380
	add r8, r10, r8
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
	ldr r10, [r12, #80]
	movw r8, #28
	add r8, r10, r8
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
	mov r10, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_pow_48_8}
	mov r12, r10
	movw r10, #14944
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
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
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
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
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
	ldr r10, [r12, #80]
	movw r8, #28
	add r8, r10, r8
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
	mov r10, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_8}
	mov r12, r10
	movw r10, #14944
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
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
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
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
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
	ldr r10, [r12, #80]
	movw r8, #24
	add r8, r10, r8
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
	mov r10, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7}
	mov r12, r10
	movw r10, #14944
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
	ldr r10, [r12, #64]
	movw r8, #124
	add r8, r10, r8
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
	ldr r10, [r12, #72]
	movw r8, #124
	add r8, r10, r8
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
	ldr r10, [r12, #80]
	movw r8, #16
	add r8, r10, r8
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
	mov r10, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_pow_16_5}
	mov r12, r10
	movw r10, #14944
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
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_derive_key:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #32]
	str lr, [r12, #0]
	ldr lr, [sp, #36]
	str lr, [r12, #4]
	ldr lr, [sp, #40]
	str lr, [r12, #8]
	ldr lr, [sp, #44]
	str lr, [r12, #12]
	ldr lr, [sp, #48]
	str lr, [r12, #16]
	ldr lr, [sp, #28]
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
	ldr r11, [r12, #156]
	ldr lr, [r12, #160]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_generate_key:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #32
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #40]
	str lr, [r12, #0]
	ldr lr, [sp, #44]
	str lr, [r12, #4]
	ldr lr, [sp, #48]
	str lr, [r12, #8]
	ldr lr, [sp, #52]
	str lr, [r12, #12]
	ldr lr, [sp, #56]
	str lr, [r12, #16]
	ldr lr, [sp, #60]
	str lr, [r12, #20]
	ldr lr, [sp, #64]
	str lr, [r12, #24]
	ldr lr, [sp, #36]
	sub sp, sp, #112
	ldr r12, [sp]
	mov r12, #0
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
	mov r10, r12
	str r0, [r10, #96]
	str r1, [r10, #100]
	str r2, [r10, #104]
	str r3, [r10, #108]
	mov r0, #0
	str r0, [r10, #36]
	str r0, [r10, #60]
	ldr r0, [r10, #108]
	ldr r1, [r10, #112]
	ldr r2, [r10, #116]
	ldr r3, [r10, #120]
	ldr r4, [r10, #132]
	ldr r5, [r10, #136]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters}
	ldr r4, [sp], #32
	cmp r0, #0
	beq 20f
	mov r0, #0
	str r0, [r10, #64]
	str r0, [r10, #68]
	str r0, [r10, #72]
	str r0, [r10, #76]
	str r0, [r10, #80]
	str r0, [r10, #84]
	str r0, [r10, #88]
	str r0, [r10, #92]
	ldr r1, [r10, #108]
	ldr r0, [r10, #116]
	add r1, r1, r0
	ldr r2, [r10, #120]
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
	ldr r1, [r10, #108]
	ldr r0, [r10, #116]
	add r1, r1, r0
	ldr r0, [r10, #120]
	add r1, r1, r0
	sub r1, r1, r3
	str r1, [r10, #48]
	str r3, [r10, #52]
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
	str r5, [r10, #56]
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
	str r0, [r10, #44]
	mov r0, #4
	str r0, [r10, #60]
222:
	ldr r0, [r10, #128]
	ldr r7, [r10, #36]
	sub r0, r0, r7
	ldr r7, [r10, #52]
	subs r0, r0, r7
	mov r0, #0
	adc r0, r0, #0
	cmp r0, #0
	beq 223f
	ldr r1, [r10, #124]
	ldr r0, [r10, #36]
	add r1, r1, r0
	ldr r2, [r10, #52]
	add r4, r10, #64
	ldr r0, [r10, #120]
	add r4, r4, r0
	sub r4, r4, r2
	ldrb r0, [r1, #0]
	ldr r7, [r10, #56]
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
	ldr r0, [r10, #36]
	ldr r7, [r10, #52]
	add r0, r0, r7
	str r0, [r10, #36]
	add r4, r10, #64
	ldr r0, [r10, #120]
	add r4, r4, r0
	ldr r1, [r10, #48]
	ldr r2, [r10, #52]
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
	ldr r0, [r10, #44]
	subs r0, r0, #1
	str r0, [r10, #44]
	beq 231f
	b 232f
231:
	str r0, [r10, #60]
232:
	b 230f
229:
	mov r0, #1
	str r0, [r10, #60]
230:
	b 224f
223:
	mov r0, #2
	str r0, [r10, #60]
224:
	ldr r0, [r10, #60]
	cmp r0, #4
	beq 222b
	ldr r0, [r10, #60]
	cmp r0, #1
	beq 233f
	b 234f
233:
	ldr r0, [r10, #96]
	ldr r1, [r10, #100]
	ldr r2, [r10, #108]
	ldr r3, [r10, #112]
	ldr r4, [r10, #116]
	add r5, r10, #64
	ldr r6, [r10, #120]
	ldr r7, [r10, #132]
	ldr r8, [r10, #136]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_derive_key_checked}
	ldr r4, [sp], #32
	str r0, [r10, #60]
234:
20:
	ldr r0, [r10, #60]
	cmp r0, #1
	bne 235f
	b 236f
235:
	ldr r1, [r10, #96]
	ldr r2, [r10, #100]
	mov r0, #0
237:
	strb r0, [r1, #0]
	add r1, r1, #1
	subs r2, r2, #1
	bne 237b
236:
	mov r0, #0
	str r0, [r10, #64]
	str r0, [r10, #68]
	str r0, [r10, #72]
	str r0, [r10, #76]
	str r0, [r10, #80]
	str r0, [r10, #84]
	str r0, [r10, #88]
	str r0, [r10, #92]
	ldr r4, [r10, #104]
	ldr r0, [r10, #36]
	str r0, [r4, #0]
	mov r0, #0
	str r0, [r4, #4]
	ldr r0, [r10, #60]
	ldr r4, [r10, #0]
	ldr r5, [r10, #4]
	ldr r6, [r10, #8]
	ldr r7, [r10, #12]
	ldr r8, [r10, #16]
	ldr r9, [r10, #20]
	ldr r11, [r10, #28]
	ldr lr, [r10, #32]
	ldr r10, [r10, #24]
	add sp, sp, #112
	sub sp, sp, #144
	ldr r12, [sp]
	mov r12, #0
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
	add sp, sp, #32
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_validate_public_key:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #20]
	str lr, [r12, #4]
	ldr lr, [sp, #12]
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
	mov r10, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #788
	bl {vg_dsa_public_validate_256_20}
	mov r12, r10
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
	mov r10, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #1184
	bl {vg_dsa_public_validate_384_32}
	mov r12, r10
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
	mov r10, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #800
	bl {vg_dsa_public_validate_256_32}
	mov r12, r10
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
	mov r10, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #796
	bl {vg_dsa_public_validate_256_28}
	mov r12, r10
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
	mov r10, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #404
	bl {vg_dsa_public_validate_128_20}
	mov r12, r10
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
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_verify_prevalidated:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #32]
	str lr, [r12, #0]
	ldr lr, [sp, #36]
	str lr, [r12, #4]
	ldr lr, [sp, #40]
	str lr, [r12, #8]
	ldr lr, [sp, #44]
	str lr, [r12, #12]
	ldr lr, [sp, #48]
	str lr, [r12, #16]
	ldr lr, [sp, #52]
	str lr, [r12, #20]
	ldr lr, [sp, #28]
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
	mov r0, r12
	bl {vg_dsa_minus_20_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_20_264_296}
	mov r0, r12
	bl {vg_dsa_range_20_264_s}
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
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
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #16
	add r8, r10, r8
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
	movw r10, #14912
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
224:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 224b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_pow_3_5}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
225:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 225b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
226:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 226b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
227:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 227b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
228:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 228b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14880
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
229:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 229b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
230:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 230b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
231:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 231b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
232:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 232b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
233:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 233b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
234:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 234b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
235:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 235b
	ldr r10, [r12, #76]
	movw r8, #252
	add r8, r10, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
236:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 236b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7932
	add r9, r12, r9
237:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 237b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
238:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 238b
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
239:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 239b
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
240:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 240b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
241:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 241b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
242:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 242b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32}
	mov r12, r4
	mov r10, r12
	mov r0, r12
	bl {vg_dsa_table2_32}
	mov r12, r10
	movw lr, #48
243:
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
	bne 243b
	mov r10, r12
	mov r0, r12
	movw r1, #80
	bl {vg_dsa_pow2_32_8}
	mov r12, r10
	movw r10, #14944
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
244:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 244b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
245:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 245b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14944
	add r10, r12, r10
	movw lr, #256
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
246:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 246b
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
	beq 247f
	mov r0, r12
	bl {vg_dsa_minus_32_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_32_264_296}
	mov r0, r12
	bl {vg_dsa_range_32_264_s}
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
249:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 249b
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
250:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 250b
	movw r10, #14912
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
251:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 251b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_8}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
252:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 252b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
253:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 253b
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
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
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
255:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 255b
	movw r10, #14880
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
256:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 256b
	movw r10, #14784
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
257:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 257b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
258:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 258b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
259:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 259b
	ldr r10, [r12, #84]
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
260:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 260b
	movw r10, #14784
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
261:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 261b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
262:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 262b
	ldr r10, [r12, #76]
	movw r8, #380
	add r8, r10, r8
	movw r10, #11232
	add r10, r12, r10
	movw r9, #11616
	add r9, r12, r9
263:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 263b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #11624
	add r10, r12, r10
	movw r9, #11656
	add r9, r12, r9
264:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 264b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
265:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 265b
	ldr r10, [r12, #64]
	movw r8, #380
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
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
	movw r8, #380
	add r8, r10, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
267:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 267b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
268:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 268b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
269:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 269b
	mov r4, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_context_48}
	mov r12, r4
	movw lr, #3784
	add lr, r12, lr
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
270:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 270b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #2608
	add r10, r12, r10
	movw r9, #2992
	add r9, r12, r9
271:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 271b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #4960
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
272:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 272b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
273:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 273b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
274:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 274b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #5352
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
275:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 275b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #11232
	add r10, r12, r10
	movw r9, #11616
	add r9, r12, r9
276:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 276b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
277:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 277b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #6528
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
278:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 278b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
279:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 279b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
280:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 280b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #5744
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
281:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 281b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
282:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 282b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
283:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 283b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #6136
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
284:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 284b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
285:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 285b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
286:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 286b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #6920
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
287:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 287b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
288:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 288b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
289:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 289b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #7312
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
290:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 290b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
291:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 291b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
292:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 292b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #7704
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
293:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 293b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
294:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 294b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
295:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 295b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #8096
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
296:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 296b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
297:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 297b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
298:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 298b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #8488
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
299:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 299b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2100:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2100b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
2101:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2101b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #8880
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2102:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2102b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2103:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2103b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
2104:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2104b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #9272
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2105:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2105b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2106:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2106b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
2107:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2107b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #9664
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2108:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2108b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2109:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2109b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
2110:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2110b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #10056
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2111:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2111b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2112:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2112b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
2113:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2113b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #10448
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2114:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2114b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2115:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2115b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
2116:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2116b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #10840
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2117:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2117b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
2118:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2118b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3000
	add r1, r12, r1
2119:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #2608
	add r8, r12, r8
	movw r9, #2992
	add r9, r12, r9
2120:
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
	bne 2120b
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
2121:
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
	bne 2121b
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
2122:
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
	bne 2122b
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
2123:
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
	bne 2123b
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
	bne 2119b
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
2124:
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
	bne 2124b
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
2125:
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
	bne 2125b
	movw lr, #128
2126:
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
2127:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2127b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2128:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2129:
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
	bne 2129b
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
2130:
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
	bne 2130b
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
2131:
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
	bne 2131b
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
2132:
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
	bne 2132b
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
	bne 2128b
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
2133:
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
	bne 2133b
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
2134:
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
	bne 2134b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
2135:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2135b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2136:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2137:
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
	bne 2137b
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
2138:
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
	bne 2138b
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
2139:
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
	bne 2139b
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
2140:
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
	bne 2140b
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
	bne 2136b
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
2141:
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
	bne 2141b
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
2142:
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
	bne 2142b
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
2143:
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
	bne 2143b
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
2144:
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
	bne 2144b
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
2145:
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
	bne 2145b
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
2146:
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
	bne 2146b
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
2147:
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
	bne 2147b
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
2148:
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
	bne 2148b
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
2149:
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
	bne 2149b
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
2150:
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
	bne 2150b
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
2151:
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
	bne 2151b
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
2152:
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
	bne 2152b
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
2153:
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
	bne 2153b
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
2154:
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
	bne 2154b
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
2155:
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
	bne 2155b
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
2156:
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
	bne 2156b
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
2157:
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
	bne 2157b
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
2158:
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
	bne 2158b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
2159:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2159b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2160:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #4176
	add r8, r12, r8
	movw r9, #4560
	add r9, r12, r9
2161:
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
	bne 2161b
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
2162:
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
	bne 2162b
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
2163:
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
	bne 2163b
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
2164:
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
	bne 2164b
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
	bne 2160b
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
2165:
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
	bne 2165b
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
2166:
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
	bne 2166b
	subs lr, lr, #1
	bne 2126b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
2167:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2167b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2168:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #2608
	add r8, r12, r8
	movw r9, #2992
	add r9, r12, r9
2169:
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
	bne 2169b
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
2170:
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
	bne 2170b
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
2171:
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
	bne 2171b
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
2172:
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
	bne 2172b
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
	bne 2168b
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
2173:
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
	bne 2173b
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
2174:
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
	bne 2174b
	movw r10, #14944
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
2175:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2175b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2176:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2176b
	movw r10, #14944
	add r10, r12, r10
	movw lr, #384
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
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
	mov r0, r12
	bl {vg_dsa_equal_32_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 248f
247:
	mov r0, #0
248:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2178f
	mov r0, r12
	bl {vg_dsa_minus_32_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_32_264_296}
	mov r0, r12
	bl {vg_dsa_range_32_264_s}
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2180:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2180b
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2181:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2181b
	movw r10, #14912
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2182:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2182b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_8}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2183:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2183b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2184:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2184b
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2185:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2185b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2186:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2186b
	movw r10, #14880
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2187:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2187b
	movw r10, #14784
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2188:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2188b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2189:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2189b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2190:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2190b
	ldr r10, [r12, #84]
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2191:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2191b
	movw r10, #14784
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2192:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2192b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2193:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2193b
	ldr r10, [r12, #76]
	movw r8, #252
	add r8, r10, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
2194:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2194b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7944
	add r9, r12, r9
2195:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2195b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2196:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2196b
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2197:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2197b
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2198:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2198b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
2199:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2199b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2200:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2200b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32}
	mov r12, r4
	mov r10, r12
	mov r0, r12
	bl {vg_dsa_table2_32}
	mov r12, r10
	mov r10, r12
	mov r0, r12
	movw r1, #128
	bl {vg_dsa_pow2_32_8}
	mov r12, r10
	movw r10, #14944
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
2201:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2201b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2202:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2202b
	movw r10, #14944
	add r10, r12, r10
	movw lr, #256
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2203:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2203b
	mov r0, r12
	bl {vg_dsa_equal_32_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2179f
2178:
	mov r0, #0
2179:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2204f
	mov r0, r12
	bl {vg_dsa_minus_28_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_28_264_296}
	mov r0, r12
	bl {vg_dsa_range_28_264_s}
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2206:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2206b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2207:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2207b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14912
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2208:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2208b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_7}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2209:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2209b
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2210:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2210b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2211:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2211b
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2212:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2212b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14880
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2213:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2213b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2214:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2214b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2215:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2215b
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2216:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2216b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	movw r8, #24
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2217:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2217b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2218:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2218b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2219:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2219b
	ldr r10, [r12, #76]
	movw r8, #252
	add r8, r10, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
2220:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2220b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7940
	add r9, r12, r9
2221:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2221b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2222:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2222b
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2223:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2223b
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2224:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2224b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
2225:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2225b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2226:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2226b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32}
	mov r12, r4
	mov r10, r12
	mov r0, r12
	bl {vg_dsa_table2_32}
	mov r12, r10
	movw lr, #16
2227:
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
	bne 2227b
	mov r10, r12
	mov r0, r12
	movw r1, #112
	bl {vg_dsa_pow2_32_8}
	mov r12, r10
	movw r10, #14944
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
2228:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2228b
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2229:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2229b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14944
	add r10, r12, r10
	movw lr, #256
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2230:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2230b
	mov r0, r12
	bl {vg_dsa_equal_28_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2205f
2204:
	mov r0, #0
2205:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2231f
	mov r0, r12
	bl {vg_dsa_minus_20_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_20_264_296}
	mov r0, r12
	bl {vg_dsa_range_20_264_s}
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2233:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2233b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2234:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2234b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14912
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2235:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2235b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_pow_3_5}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2236:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2236b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2237:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2237b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2238:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2238b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2239:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2239b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14880
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2240:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2240b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2241:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2241b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2242:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2242b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2243:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2243b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2244:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2244b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2245:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2245b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2246:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2246b
	ldr r10, [r12, #76]
	movw r8, #124
	add r8, r10, r8
	movw r10, #4064
	add r10, r12, r10
	movw r9, #4192
	add r9, r12, r9
2247:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2247b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #4200
	add r10, r12, r10
	movw r9, #4220
	add r9, r12, r9
2248:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2248b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2249:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2249b
	ldr r10, [r12, #64]
	movw r8, #124
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2250:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2250b
	ldr r10, [r12, #72]
	movw r8, #124
	add r8, r10, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2251:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2251b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
2252:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2252b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2253:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2253b
	mov r4, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_context_16}
	mov r12, r4
	movw lr, #1480
	add lr, r12, lr
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2254:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2254b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #1072
	add r10, r12, r10
	movw r9, #1200
	add r9, r12, r9
2255:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2255b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #1888
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2256:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2256b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2257:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2257b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2258:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2258b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #2024
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2259:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2259b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #4064
	add r10, r12, r10
	movw r9, #4192
	add r9, r12, r9
2260:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2260b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2261:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2261b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #2432
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2262:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2262b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2263:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2263b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2264:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2264b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #2160
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2265:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2265b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2266:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2266b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2267:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2267b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #2296
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2268:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2268b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2269:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2269b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2270:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2270b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #2568
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2271:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2271b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2272:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2272b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2273:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2273b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #2704
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2274:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2274b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2275:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2275b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2276:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2276b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #2840
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2277:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2277b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2278:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2278b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2279:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2279b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #2976
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2280:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2280b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2281:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2281b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2282:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2282b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #3112
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2283:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2283b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2284:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2284b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2285:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2285b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #3248
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2286:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2286b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2287:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2287b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2288:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2288b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #3384
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2289:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2289b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2290:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2290b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2291:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2291b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #3520
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2292:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2292b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2293:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2293b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2294:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2294b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #3656
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2295:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2295b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2296:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2296b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2297:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2297b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #3792
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2298:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2298b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2299:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2299b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2300:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2300b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #3928
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2301:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2301b
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2302:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2302b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1208
	add r1, r12, r1
2303:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1072
	add r8, r12, r8
	movw r9, #1200
	add r9, r12, r9
2304:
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
	bne 2304b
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
2305:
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
	bne 2305b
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
2306:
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
	bne 2306b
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
2307:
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
	bne 2307b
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
	bne 2303b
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
2308:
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
	bne 2308b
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
2309:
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
	bne 2309b
	movw lr, #80
2310:
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2311:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2311b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2312:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2313:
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
	bne 2313b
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
2314:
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
	bne 2314b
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
2315:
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
	bne 2315b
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
2316:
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
	bne 2316b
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
	bne 2312b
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
2317:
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
	bne 2317b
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
2318:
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
	bne 2318b
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2319:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2319b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2320:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2321:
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
	bne 2321b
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
2322:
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
	bne 2322b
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
2323:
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
	bne 2323b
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
2324:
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
	bne 2324b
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
	bne 2320b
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
2325:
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
	bne 2325b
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
2326:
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
	bne 2326b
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
2327:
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
	bne 2327b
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
2328:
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
	bne 2328b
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
2329:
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
	bne 2329b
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
2330:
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
	bne 2330b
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
2331:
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
	bne 2331b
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
2332:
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
	bne 2332b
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
2333:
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
	bne 2333b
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
2334:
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
	bne 2334b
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
2335:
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
	bne 2335b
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
2336:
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
	bne 2336b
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
2337:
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
	bne 2337b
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
2338:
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
	bne 2338b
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
2339:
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
	bne 2339b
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
2340:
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
	bne 2340b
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
2341:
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
	bne 2341b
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
2342:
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
	bne 2342b
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2343:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2343b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2344:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1616
	add r8, r12, r8
	movw r9, #1744
	add r9, r12, r9
2345:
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
	bne 2345b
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
2346:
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
	bne 2346b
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
2347:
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
	bne 2347b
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
2348:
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
	bne 2348b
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
	bne 2344b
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
2349:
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
	bne 2349b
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
2350:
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
	bne 2350b
	subs lr, lr, #1
	bne 2310b
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2351:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2351b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2352:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1072
	add r8, r12, r8
	movw r9, #1200
	add r9, r12, r9
2353:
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
	bne 2353b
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
2354:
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
	bne 2354b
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
2355:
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
	bne 2355b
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
2356:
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
	bne 2356b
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
	bne 2352b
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
2357:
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
	bne 2357b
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
2358:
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
	bne 2358b
	movw r10, #14944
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
2359:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2359b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2360:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2360b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14944
	add r10, r12, r10
	movw lr, #128
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2361:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2361b
	mov r0, r12
	bl {vg_dsa_equal_20_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2232f
2231:
	mov r0, #0
2232:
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
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_parameter_search_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	ldr lr, [sp, #28]
	str lr, [r12, #4]
	ldr lr, [sp, #32]
	str lr, [r12, #8]
	ldr lr, [sp, #36]
	str lr, [r12, #12]
	ldr lr, [sp, #20]
	sub sp, sp, #128
	ldr r12, [sp]
	mov r12, #0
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
	mov r5, #0
231:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 231b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
232:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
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
	mov r5, #0
233:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	sub r4, r4, r5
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
	eor r5, r5, #1
	add r3, r3, r5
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
	mov r5, #0
235:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	ldr r5, [r8, #120]
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
237:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
265:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 265b
	str r5, [r8, #124]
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
	mov r5, #0
266:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 266b
	str r5, [r8, #128]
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
	mov r5, #0
272:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 272b
	str r5, [r8, #136]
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
	mov r5, #0
2126:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2126b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
2127:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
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
	mov r5, #0
2128:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	sub r4, r4, r5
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
	eor r5, r5, #1
	add r3, r3, r5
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
	mov r5, #0
2130:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	ldr r5, [r8, #120]
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
2132:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
2160:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2160b
	str r5, [r8, #124]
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
	mov r5, #0
2161:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2161b
	str r5, [r8, #128]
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
	mov r5, #0
2167:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2167b
	str r5, [r8, #136]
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
	mov r5, #0
2221:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2221b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
2222:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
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
	mov r5, #0
2223:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	sub r4, r4, r5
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
	eor r5, r5, #1
	add r3, r3, r5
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
	mov r5, #0
2225:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	ldr r5, [r8, #120]
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
2227:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
2255:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2255b
	str r5, [r8, #124]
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
	mov r5, #0
2256:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2256b
	str r5, [r8, #128]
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
	mov r5, #0
2262:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2262b
	str r5, [r8, #136]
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
	ldr r12, [sp]
	mov r12, #0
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
	add sp, sp, #16
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_parameter_search:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	ldr lr, [sp, #28]
	str lr, [r12, #4]
	ldr lr, [sp, #32]
	str lr, [r12, #8]
	ldr lr, [sp, #36]
	str lr, [r12, #12]
	ldr lr, [sp, #20]
	sub sp, sp, #128
	ldr r12, [sp]
	mov r12, #0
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
	mov r5, #0
231:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 231b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
232:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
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
	mov r5, #0
233:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	sub r4, r4, r5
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
	eor r5, r5, #1
	add r3, r3, r5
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
	mov r5, #0
235:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	ldr r5, [r8, #120]
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
237:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
265:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 265b
	str r5, [r8, #124]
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
	mov r5, #0
266:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 266b
	str r5, [r8, #128]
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
	mov r5, #0
272:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 272b
	str r5, [r8, #136]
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
	mov r5, #0
2126:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2126b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
2127:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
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
	mov r5, #0
2128:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	sub r4, r4, r5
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
	eor r5, r5, #1
	add r3, r3, r5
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
	mov r5, #0
2130:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	ldr r5, [r8, #120]
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
2132:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
2160:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2160b
	str r5, [r8, #124]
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
	mov r5, #0
2161:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2161b
	str r5, [r8, #128]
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
	mov r5, #0
2167:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2167b
	str r5, [r8, #136]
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
	mov r5, #0
2221:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2221b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
2222:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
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
	mov r5, #0
2223:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	sub r4, r4, r5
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
	eor r5, r5, #1
	add r3, r3, r5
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
	mov r5, #0
2225:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	ldr r5, [r8, #120]
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
2227:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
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
	mov r5, #0
2255:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2255b
	str r5, [r8, #124]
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
	mov r5, #0
2256:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2256b
	str r5, [r8, #128]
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
	mov r5, #0
2262:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2262b
	str r5, [r8, #136]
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
	ldr r12, [sp]
	mov r12, #0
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
	add sp, sp, #16
	ldr r11, [sp], #8
	bx lr
	.p2align 6
