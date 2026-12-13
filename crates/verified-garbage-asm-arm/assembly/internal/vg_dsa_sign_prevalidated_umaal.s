// The functions of `src/internal/vg_dsa_sign_prevalidated_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_sign_prevalidated_umaal:
	ldr r12, [sp, #20]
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
	ldr r4, [sp, #12]
	str r4, [r12, #92]
	ldr r4, [sp, #16]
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
	ldr r11, [r12, #96]
	ldr r4, [r12, #104]
	add lr, r11, r4
	add lr, lr, r4
	mov r4, #0
220:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 220b
	mov r0, #0
	b 219f
218:
	mov r0, r12
	bl {vg_dsa_shape_256_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 221f
	mov r0, r12
	bl {vg_dsa_minus_20_264_2_14912}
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
	bl {vg_dsa_store_256_14944}
	mov r0, r12
	bl {vg_dsa_load_3_20_256_264}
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
	mov r0, r12
	bl {vg_dsa_store_20_14720}
	mov r0, r12
	bl {vg_dsa_load_3_20_256_264}
	mov r0, r12
	bl {vg_dsa_load_3_20_512_304}
	mov r0, r12
	bl {vg_dsa_load_3_20_608_l14912}
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_pow_3_5_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_20_14784}
	mov r0, r12
	bl {vg_dsa_load_3_20_256_264}
	mov r0, r12
	bl {vg_dsa_load_3_20_512_288}
	mov r0, r12
	bl {vg_dsa_load_3_20_608_l14720}
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_20_14816}
	mov r0, r12
	bl {vg_dsa_load_3_20_256_264}
	ldr r11, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_20_14880}
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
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
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r11, #14880
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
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
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
225:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 225b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r0, #608
	add r0, r12, r0
	movw r8, #320
	add r8, r12, r8
	movw r9, #536
	add r9, r12, r9
226:
	ldr r7, [r10, #0]
	ldr r2, [r0, #0]
	and r4, r7, r6
	and r5, r2, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r8, #0]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r2, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r8, #4]
	lsr r3, r4, #16
	add r10, r10, #4
	add r0, r0, #4
	add r8, r8, #8
	cmp r10, r9
	bne 226b
	str r3, [r8, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #320
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #288
	add r8, r12, r8
	movw r9, #280
	add r9, r12, r9
227:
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
	bne 227b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #320
	add r10, r12, r10
	movw r8, #288
	add r8, r12, r8
	movw r1, #544
	add r1, r12, r1
	movw r9, #312
	add r9, r12, r9
228:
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
	bne 228b
	movw r11, #14848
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
229:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 229b
	mov r0, r12
	bl {vg_dsa_load_3_20_256_264}
	mov r0, r12
	bl {vg_dsa_load_3_20_512_l14784}
	mov r0, r12
	bl {vg_dsa_load_3_20_608_l14848}
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_20_14752}
	mov r0, r12
	bl {vg_dsa_zero_20_l14720_nonzero}
	mov r0, r12
	bl {vg_dsa_zero_20_l14752_nonzero}
	movw r11, #14720
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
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
	ldr r11, [r12, #96]
	ldr r3, [r12, #116]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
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
	movw r11, #14752
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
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
	ldr r11, [r12, #96]
	movw r4, #20
	add r11, r11, r4
	ldr r3, [r12, #116]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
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
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 222f
221:
	ldr r11, [r12, #96]
	ldr r4, [r12, #104]
	add lr, r11, r4
	add lr, lr, r4
	mov r4, #0
234:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 234b
	mov r0, #0
222:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 235f
	mov r0, r12
	bl {vg_dsa_minus_32_264_2_14912}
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
	bl {vg_dsa_store_384_14944}
	mov r0, r12
	bl {vg_dsa_load_4_32_256_264}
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
	mov r0, r12
	bl {vg_dsa_store_32_14720}
	mov r0, r12
	bl {vg_dsa_load_4_32_256_264}
	mov r0, r12
	bl {vg_dsa_load_4_32_576_304}
	mov r0, r12
	bl {vg_dsa_load_4_32_696_l14912}
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_8_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_32_14784}
	mov r0, r12
	bl {vg_dsa_load_4_32_256_264}
	mov r0, r12
	bl {vg_dsa_load_4_32_576_288}
	mov r0, r12
	bl {vg_dsa_load_4_32_696_l14720}
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_32_14816}
	mov r0, r12
	bl {vg_dsa_load_4_32_256_264}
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
	mov r0, r12
	bl {vg_dsa_store_32_14880}
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
237:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 237b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r11, #14880
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
238:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 238b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
239:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 239b
	movw r6, #65535
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r0, #696
	add r0, r12, r0
	movw r8, #336
	add r8, r12, r8
	movw r9, #608
	add r9, r12, r9
240:
	ldr r7, [r10, #0]
	ldr r2, [r0, #0]
	and r4, r7, r6
	and r5, r2, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r8, #0]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r2, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r8, #4]
	lsr r3, r4, #16
	add r10, r10, #4
	add r0, r0, #4
	add r8, r8, #8
	cmp r10, r9
	bne 240b
	str r3, [r8, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #336
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #296
	add r8, r12, r8
	movw r9, #288
	add r9, r12, r9
241:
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
	bne 241b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #336
	add r10, r12, r10
	movw r8, #296
	add r8, r12, r8
	movw r1, #616
	add r1, r12, r1
	movw r9, #328
	add r9, r12, r9
242:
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
	bne 242b
	movw r11, #14848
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
243:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 243b
	mov r0, r12
	bl {vg_dsa_load_4_32_256_264}
	mov r0, r12
	bl {vg_dsa_load_4_32_576_l14784}
	mov r0, r12
	bl {vg_dsa_load_4_32_696_l14848}
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_32_14752}
	mov r0, r12
	bl {vg_dsa_zero_32_l14720_nonzero}
	mov r0, r12
	bl {vg_dsa_zero_32_l14752_nonzero}
	movw r11, #14720
	add r11, r12, r11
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
	ldr r11, [r12, #96]
	ldr r3, [r12, #116]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
245:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 245b
	movw r11, #14752
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
246:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 246b
	ldr r11, [r12, #96]
	movw r4, #32
	add r11, r11, r4
	ldr r3, [r12, #116]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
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
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 236f
235:
	ldr r11, [r12, #96]
	ldr r4, [r12, #104]
	add lr, r11, r4
	add lr, lr, r4
	mov r4, #0
248:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 248b
	mov r0, #0
236:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 249f
	mov r0, r12
	bl {vg_dsa_minus_32_264_2_14912}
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
	bl {vg_dsa_store_256_14944}
	mov r0, r12
	bl {vg_dsa_load_4_32_256_264}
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
	mov r0, r12
	bl {vg_dsa_store_32_14720}
	mov r0, r12
	bl {vg_dsa_load_4_32_256_264}
	mov r0, r12
	bl {vg_dsa_load_4_32_576_304}
	mov r0, r12
	bl {vg_dsa_load_4_32_696_l14912}
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_8_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_32_14784}
	mov r0, r12
	bl {vg_dsa_load_4_32_256_264}
	mov r0, r12
	bl {vg_dsa_load_4_32_576_288}
	mov r0, r12
	bl {vg_dsa_load_4_32_696_l14720}
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_32_14816}
	mov r0, r12
	bl {vg_dsa_load_4_32_256_264}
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
	mov r0, r12
	bl {vg_dsa_store_32_14880}
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
251:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 251b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r11, #14880
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
252:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 252b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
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
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r0, #696
	add r0, r12, r0
	movw r8, #336
	add r8, r12, r8
	movw r9, #608
	add r9, r12, r9
254:
	ldr r7, [r10, #0]
	ldr r2, [r0, #0]
	and r4, r7, r6
	and r5, r2, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r8, #0]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r2, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r8, #4]
	lsr r3, r4, #16
	add r10, r10, #4
	add r0, r0, #4
	add r8, r8, #8
	cmp r10, r9
	bne 254b
	str r3, [r8, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #336
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #296
	add r8, r12, r8
	movw r9, #288
	add r9, r12, r9
255:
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
	bne 255b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #336
	add r10, r12, r10
	movw r8, #296
	add r8, r12, r8
	movw r1, #616
	add r1, r12, r1
	movw r9, #328
	add r9, r12, r9
256:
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
	bne 256b
	movw r11, #14848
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
257:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 257b
	mov r0, r12
	bl {vg_dsa_load_4_32_256_264}
	mov r0, r12
	bl {vg_dsa_load_4_32_576_l14784}
	mov r0, r12
	bl {vg_dsa_load_4_32_696_l14848}
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_32_14752}
	mov r0, r12
	bl {vg_dsa_zero_32_l14720_nonzero}
	mov r0, r12
	bl {vg_dsa_zero_32_l14752_nonzero}
	movw r11, #14720
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
258:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 258b
	ldr r11, [r12, #96]
	ldr r3, [r12, #116]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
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
	movw r11, #14752
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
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
	ldr r11, [r12, #96]
	movw r4, #32
	add r11, r11, r4
	ldr r3, [r12, #116]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
261:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 261b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 250f
249:
	ldr r11, [r12, #96]
	ldr r4, [r12, #104]
	add lr, r11, r4
	add lr, lr, r4
	mov r4, #0
262:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 262b
	mov r0, #0
250:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 263f
	mov r0, r12
	bl {vg_dsa_minus_28_264_2_14912}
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
	bl {vg_dsa_store_256_14944}
	mov r0, r12
	bl {vg_dsa_load_4_28_256_264}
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
	mov r0, r12
	bl {vg_dsa_store_28_14720}
	mov r0, r12
	bl {vg_dsa_load_4_28_256_264}
	mov r0, r12
	bl {vg_dsa_load_4_28_576_304}
	mov r0, r12
	bl {vg_dsa_load_4_28_696_l14912}
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_7_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_28_14784}
	mov r0, r12
	bl {vg_dsa_load_4_28_256_264}
	mov r0, r12
	bl {vg_dsa_load_4_28_576_288}
	mov r0, r12
	bl {vg_dsa_load_4_28_696_l14720}
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_28_14816}
	mov r0, r12
	bl {vg_dsa_load_4_28_256_264}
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
	mov r0, r12
	bl {vg_dsa_store_28_14880}
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
265:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 265b
	mov r4, #0
	str r4, [r10, #0]
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r11, #14880
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
266:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 266b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14816
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
267:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 267b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r0, #696
	add r0, r12, r0
	movw r8, #336
	add r8, r12, r8
	movw r9, #608
	add r9, r12, r9
268:
	ldr r7, [r10, #0]
	ldr r2, [r0, #0]
	and r4, r7, r6
	and r5, r2, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r8, #0]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r2, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r8, #4]
	lsr r3, r4, #16
	add r10, r10, #4
	add r0, r0, #4
	add r8, r8, #8
	cmp r10, r9
	bne 268b
	str r3, [r8, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #336
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #296
	add r8, r12, r8
	movw r9, #288
	add r9, r12, r9
269:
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
	bne 269b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #336
	add r10, r12, r10
	movw r8, #296
	add r8, r12, r8
	movw r1, #616
	add r1, r12, r1
	movw r9, #328
	add r9, r12, r9
270:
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
	bne 270b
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
271:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 271b
	mov r0, r12
	bl {vg_dsa_load_4_28_256_264}
	mov r0, r12
	bl {vg_dsa_load_4_28_576_l14784}
	mov r0, r12
	bl {vg_dsa_load_4_28_696_l14848}
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_28_14752}
	mov r0, r12
	bl {vg_dsa_zero_28_l14720_nonzero}
	mov r0, r12
	bl {vg_dsa_zero_28_l14752_nonzero}
	movw r11, #14720
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
272:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 272b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #96]
	ldr r3, [r12, #116]
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
273:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 273b
	movw r11, #14752
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
274:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 274b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #96]
	movw r4, #28
	add r11, r11, r4
	ldr r3, [r12, #116]
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
275:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 275b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 264f
263:
	ldr r11, [r12, #96]
	ldr r4, [r12, #104]
	add lr, r11, r4
	add lr, lr, r4
	mov r4, #0
276:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 276b
	mov r0, #0
264:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 277f
	mov r0, r12
	bl {vg_dsa_minus_20_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_20_264_304}
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
279:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 279b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
280:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 280b
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
281:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 281b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
282:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 282b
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
283:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 283b
	mov r0, r12
	bl {vg_dsa_load_3_20_256_264}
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
	mov r0, r12
	bl {vg_dsa_store_20_14720}
	mov r0, r12
	bl {vg_dsa_load_3_20_256_264}
	mov r0, r12
	bl {vg_dsa_load_3_20_512_304}
	mov r0, r12
	bl {vg_dsa_load_3_20_608_l14912}
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_pow_3_5_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_20_14784}
	mov r0, r12
	bl {vg_dsa_load_3_20_256_264}
	mov r0, r12
	bl {vg_dsa_load_3_20_512_288}
	mov r0, r12
	bl {vg_dsa_load_3_20_608_l14720}
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_20_14816}
	mov r0, r12
	bl {vg_dsa_load_3_20_256_264}
	ldr r11, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_20_14880}
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
284:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 284b
	mov r4, #0
	str r4, [r10, #0]
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r11, #14880
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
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
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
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
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r0, #608
	add r0, r12, r0
	movw r8, #320
	add r8, r12, r8
	movw r9, #536
	add r9, r12, r9
287:
	ldr r7, [r10, #0]
	ldr r2, [r0, #0]
	and r4, r7, r6
	and r5, r2, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r8, #0]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r2, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r8, #4]
	lsr r3, r4, #16
	add r10, r10, #4
	add r0, r0, #4
	add r8, r8, #8
	cmp r10, r9
	bne 287b
	str r3, [r8, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #320
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #288
	add r8, r12, r8
	movw r9, #280
	add r9, r12, r9
288:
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
	bne 288b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #320
	add r10, r12, r10
	movw r8, #288
	add r8, r12, r8
	movw r1, #544
	add r1, r12, r1
	movw r9, #312
	add r9, r12, r9
289:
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
	bne 289b
	movw r11, #14848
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
290:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 290b
	mov r0, r12
	bl {vg_dsa_load_3_20_256_264}
	mov r0, r12
	bl {vg_dsa_load_3_20_512_l14784}
	mov r0, r12
	bl {vg_dsa_load_3_20_608_l14848}
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_20_14752}
	mov r0, r12
	bl {vg_dsa_zero_20_l14720_nonzero}
	mov r0, r12
	bl {vg_dsa_zero_20_l14752_nonzero}
	movw r11, #14720
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
291:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 291b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #96]
	ldr r3, [r12, #116]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
292:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 292b
	movw r11, #14752
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
293:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 293b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #96]
	movw r4, #20
	add r11, r11, r4
	ldr r3, [r12, #116]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
294:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 294b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 278f
277:
	ldr r11, [r12, #96]
	ldr r4, [r12, #104]
	add lr, r11, r4
	add lr, lr, r4
	mov r4, #0
295:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 295b
	mov r0, #0
278:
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
