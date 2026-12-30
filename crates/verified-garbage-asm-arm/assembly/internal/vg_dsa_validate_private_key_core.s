// The functions of `src/internal/vg_dsa_validate_private_key_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_validate_private_key_core:
	ldr r12, [sp, #0]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str lr, [r12, #156]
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
	ldr lr, [r12, #156]
	bx lr
	.p2align 6
