// The functions of `src/internal/vg_mldsa44_verify_with_cache.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa44_verify_with_cache:
	str r4, [r3, #840]
	str r5, [r3, #844]
	str r6, [r3, #848]
	str r7, [r3, #852]
	str r8, [r3, #856]
	str r9, [r3, #860]
	str r10, [r3, #864]
	str r11, [r3, #868]
	str lr, [r3, #872]
	mov r4, r0
	mov r5, r1
	mov r6, r2
	mov r7, r3
	mov r11, #1
	ldr r8, [sp, #0]
	movw r0, #2336
	movt r0, #0
	add r0, r6, r0
	movw r1, #84
	movt r1, #0
	movw r2, #80
	movt r2, #0
	movw r3, #8192
	movt r3, #0
	add r3, r7, r3
	movw r12, #1024
	movt r12, #0
	push {r12}
	bl {vg_mldsa_hint_bit_unpack}
	ldr r12, [sp], #4
	mov r11, r0
	cmp r11, #0
	bne 20f
	b 21f
20:
	movw r0, #32
	movt r0, #0
	add r0, r6, r0
	movw r1, #576
	movt r1, #0
	movw r2, #65535
	movt r2, #1
	movw r3, #0
	movt r3, #2
	movw r12, #16384
	movt r12, #0
	add r12, r7, r12
	push {r12}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #4
	movw r0, #16384
	movt r0, #0
	add r0, r7, r0
	movw r1, #65458
	movt r1, #1
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	movw r0, #608
	movt r0, #0
	add r0, r6, r0
	movw r1, #576
	movt r1, #0
	movw r2, #65535
	movt r2, #1
	movw r3, #0
	movt r3, #2
	movw r12, #17408
	movt r12, #0
	add r12, r7, r12
	push {r12}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #4
	movw r0, #17408
	movt r0, #0
	add r0, r7, r0
	movw r1, #65458
	movt r1, #1
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	movw r0, #1184
	movt r0, #0
	add r0, r6, r0
	movw r1, #576
	movt r1, #0
	movw r2, #65535
	movt r2, #1
	movw r3, #0
	movt r3, #2
	movw r12, #18432
	movt r12, #0
	add r12, r7, r12
	push {r12}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #4
	movw r0, #18432
	movt r0, #0
	add r0, r7, r0
	movw r1, #65458
	movt r1, #1
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	movw r0, #1760
	movt r0, #0
	add r0, r6, r0
	movw r1, #576
	movt r1, #0
	movw r2, #65535
	movt r2, #1
	movw r3, #0
	movt r3, #2
	movw r12, #19456
	movt r12, #0
	add r12, r7, r12
	push {r12}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #4
	movw r0, #19456
	movt r0, #0
	add r0, r7, r0
	movw r1, #65458
	movt r1, #1
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	cmp r11, #0
	bne 22f
	b 23f
22:
	add r0, r4, #0
	add r1, r7, #896
	mov r2, #32
24:
	ldrb r3, [r0, #0]
	strb r3, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs r2, r2, #1
	bne 24b
	movw r0, #0
	movt r0, #0
	add r0, r6, r0
	movw r1, #32
	movt r1, #0
	movw r2, #39
	movt r2, #0
	movw r3, #23552
	movt r3, #0
	add r3, r7, r3
	movw r12, #4096
	movt r12, #0
	add r12, r7, r12
	push {r12}
	bl {vg_mldsa_sample_in_ball}
	ldr r12, [sp], #4
	and r11, r11, r0
	mov r12, #0
	sub r12, r12, r0
	movw r1, #23552
	movt r1, #0
	add r1, r7, r1
	mov r2, #256
25:
	ldr r3, [r1, #0]
	and r3, r3, r12
	str r3, [r1, #0]
	add r1, r1, #4
	subs r2, r2, #1
	bne 25b
	movw r0, #16384
	movt r0, #0
	add r0, r7, r0
	movw r1, #4096
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #17408
	movt r0, #0
	add r0, r7, r0
	movw r1, #4096
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #18432
	movt r0, #0
	add r0, r7, r0
	movw r1, #4096
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #19456
	movt r0, #0
	add r0, r7, r0
	movw r1, #4096
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #23552
	movt r0, #0
	add r0, r7, r0
	movw r1, #4096
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	cmp r8, #0
	bne 26f
	movw r12, #0
	strb r12, [r7, #928]
	movw r12, #0
	strb r12, [r7, #929]
	movw r0, #896
	movt r0, #0
	add r0, r7, r0
	movw r1, #28672
	movt r1, #0
	add r1, r7, r1
	movw r2, #4096
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	and r11, r11, r0
	mov r12, #0
	sub r12, r12, r0
	movw r1, #28672
	movt r1, #0
	add r1, r7, r1
	mov r2, #256
28:
	ldr r3, [r1, #0]
	and r3, r3, r12
	str r3, [r1, #0]
	add r1, r1, #4
	subs r2, r2, #1
	bne 28b
	movw r12, #1
	strb r12, [r7, #928]
	movw r12, #0
	strb r12, [r7, #929]
	movw r0, #896
	movt r0, #0
	add r0, r7, r0
	movw r1, #29696
	movt r1, #0
	add r1, r7, r1
	movw r2, #4096
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	and r11, r11, r0
	mov r12, #0
	sub r12, r12, r0
	movw r1, #29696
	movt r1, #0
	add r1, r7, r1
	mov r2, #256
29:
	ldr r3, [r1, #0]
	and r3, r3, r12
	str r3, [r1, #0]
	add r1, r1, #4
	subs r2, r2, #1
	bne 29b
	movw r12, #2
	strb r12, [r7, #928]
	movw r12, #0
	strb r12, [r7, #929]
	movw r0, #896
	movt r0, #0
	add r0, r7, r0
	movw r1, #30720
	movt r1, #0
	add r1, r7, r1
	movw r2, #4096
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	and r11, r11, r0
	mov r12, #0
	sub r12, r12, r0
	movw r1, #30720
	movt r1, #0
	add r1, r7, r1
	mov r2, #256
210:
	ldr r3, [r1, #0]
	and r3, r3, r12
	str r3, [r1, #0]
	add r1, r1, #4
	subs r2, r2, #1
	bne 210b
	movw r12, #3
	strb r12, [r7, #928]
	movw r12, #0
	strb r12, [r7, #929]
	movw r0, #896
	movt r0, #0
	add r0, r7, r0
	movw r1, #31744
	movt r1, #0
	add r1, r7, r1
	movw r2, #4096
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	and r11, r11, r0
	mov r12, #0
	sub r12, r12, r0
	movw r1, #31744
	movt r1, #0
	add r1, r7, r1
	mov r2, #256
211:
	ldr r3, [r1, #0]
	and r3, r3, r12
	str r3, [r1, #0]
	add r1, r1, #4
	subs r2, r2, #1
	bne 211b
	b 27f
26:
	add r0, r8, #1024
	add r1, r7, #28672
	mov r2, #1024
212:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 212b
27:
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #28672
	movt r1, #0
	add r1, r7, r1
	movw r2, #16384
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #29696
	movt r1, #0
	add r1, r7, r1
	movw r2, #17408
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #30720
	movt r1, #0
	add r1, r7, r1
	movw r2, #18432
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #31744
	movt r1, #0
	add r1, r7, r1
	movw r2, #19456
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	cmp r8, #0
	bne 213f
	movw r0, #32
	movt r0, #0
	add r0, r4, r0
	movw r1, #24576
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_unpack_t1}
	movw r0, #24576
	movt r0, #0
	add r0, r7, r0
	movw r1, #4096
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	b 214f
213:
	add r0, r8, #0
	add r1, r7, #24576
	mov r2, #256
215:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 215b
214:
	movw r0, #25600
	movt r0, #0
	add r0, r7, r0
	movw r1, #23552
	movt r1, #0
	add r1, r7, r1
	movw r2, #24576
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #25600
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #4096
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #26624
	movt r1, #0
	add r1, r7, r1
	movw r2, #29696
	movt r2, #1
	movw r3, #27648
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_use_hint}
	movw r0, #27648
	movt r0, #0
	add r0, r7, r0
	movw r1, #43
	movt r1, #0
	movw r2, #1024
	movt r2, #0
	add r2, r7, r2
	movw r3, #192
	movt r3, #0
	bl {vg_mldsa_simple_bit_pack}
	cmp r8, #0
	bne 216f
	movw r12, #0
	strb r12, [r7, #928]
	movw r12, #1
	strb r12, [r7, #929]
	movw r0, #896
	movt r0, #0
	add r0, r7, r0
	movw r1, #28672
	movt r1, #0
	add r1, r7, r1
	movw r2, #4096
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	and r11, r11, r0
	mov r12, #0
	sub r12, r12, r0
	movw r1, #28672
	movt r1, #0
	add r1, r7, r1
	mov r2, #256
218:
	ldr r3, [r1, #0]
	and r3, r3, r12
	str r3, [r1, #0]
	add r1, r1, #4
	subs r2, r2, #1
	bne 218b
	movw r12, #1
	strb r12, [r7, #928]
	movw r12, #1
	strb r12, [r7, #929]
	movw r0, #896
	movt r0, #0
	add r0, r7, r0
	movw r1, #29696
	movt r1, #0
	add r1, r7, r1
	movw r2, #4096
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	and r11, r11, r0
	mov r12, #0
	sub r12, r12, r0
	movw r1, #29696
	movt r1, #0
	add r1, r7, r1
	mov r2, #256
219:
	ldr r3, [r1, #0]
	and r3, r3, r12
	str r3, [r1, #0]
	add r1, r1, #4
	subs r2, r2, #1
	bne 219b
	movw r12, #2
	strb r12, [r7, #928]
	movw r12, #1
	strb r12, [r7, #929]
	movw r0, #896
	movt r0, #0
	add r0, r7, r0
	movw r1, #30720
	movt r1, #0
	add r1, r7, r1
	movw r2, #4096
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	and r11, r11, r0
	mov r12, #0
	sub r12, r12, r0
	movw r1, #30720
	movt r1, #0
	add r1, r7, r1
	mov r2, #256
220:
	ldr r3, [r1, #0]
	and r3, r3, r12
	str r3, [r1, #0]
	add r1, r1, #4
	subs r2, r2, #1
	bne 220b
	movw r12, #3
	strb r12, [r7, #928]
	movw r12, #1
	strb r12, [r7, #929]
	movw r0, #896
	movt r0, #0
	add r0, r7, r0
	movw r1, #31744
	movt r1, #0
	add r1, r7, r1
	movw r2, #4096
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	and r11, r11, r0
	mov r12, #0
	sub r12, r12, r0
	movw r1, #31744
	movt r1, #0
	add r1, r7, r1
	mov r2, #256
221:
	ldr r3, [r1, #0]
	and r3, r3, r12
	str r3, [r1, #0]
	add r1, r1, #4
	subs r2, r2, #1
	bne 221b
	b 217f
216:
	add r0, r8, #6144
	add r1, r7, #28672
	mov r2, #1024
222:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 222b
217:
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #28672
	movt r1, #0
	add r1, r7, r1
	movw r2, #16384
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #29696
	movt r1, #0
	add r1, r7, r1
	movw r2, #17408
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #30720
	movt r1, #0
	add r1, r7, r1
	movw r2, #18432
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #31744
	movt r1, #0
	add r1, r7, r1
	movw r2, #19456
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	cmp r8, #0
	bne 223f
	movw r0, #352
	movt r0, #0
	add r0, r4, r0
	movw r1, #24576
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_unpack_t1}
	movw r0, #24576
	movt r0, #0
	add r0, r7, r0
	movw r1, #4096
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	b 224f
223:
	add r0, r8, #5120
	add r1, r7, #24576
	mov r2, #256
225:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 225b
224:
	movw r0, #25600
	movt r0, #0
	add r0, r7, r0
	movw r1, #23552
	movt r1, #0
	add r1, r7, r1
	movw r2, #24576
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #25600
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #4096
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #9216
	movt r0, #0
	add r0, r7, r0
	movw r1, #26624
	movt r1, #0
	add r1, r7, r1
	movw r2, #29696
	movt r2, #1
	movw r3, #27648
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_use_hint}
	movw r0, #27648
	movt r0, #0
	add r0, r7, r0
	movw r1, #43
	movt r1, #0
	movw r2, #1216
	movt r2, #0
	add r2, r7, r2
	movw r3, #192
	movt r3, #0
	bl {vg_mldsa_simple_bit_pack}
	cmp r8, #0
	bne 226f
	movw r12, #0
	strb r12, [r7, #928]
	movw r12, #2
	strb r12, [r7, #929]
	movw r0, #896
	movt r0, #0
	add r0, r7, r0
	movw r1, #28672
	movt r1, #0
	add r1, r7, r1
	movw r2, #4096
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	and r11, r11, r0
	mov r12, #0
	sub r12, r12, r0
	movw r1, #28672
	movt r1, #0
	add r1, r7, r1
	mov r2, #256
228:
	ldr r3, [r1, #0]
	and r3, r3, r12
	str r3, [r1, #0]
	add r1, r1, #4
	subs r2, r2, #1
	bne 228b
	movw r12, #1
	strb r12, [r7, #928]
	movw r12, #2
	strb r12, [r7, #929]
	movw r0, #896
	movt r0, #0
	add r0, r7, r0
	movw r1, #29696
	movt r1, #0
	add r1, r7, r1
	movw r2, #4096
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	and r11, r11, r0
	mov r12, #0
	sub r12, r12, r0
	movw r1, #29696
	movt r1, #0
	add r1, r7, r1
	mov r2, #256
229:
	ldr r3, [r1, #0]
	and r3, r3, r12
	str r3, [r1, #0]
	add r1, r1, #4
	subs r2, r2, #1
	bne 229b
	movw r12, #2
	strb r12, [r7, #928]
	movw r12, #2
	strb r12, [r7, #929]
	movw r0, #896
	movt r0, #0
	add r0, r7, r0
	movw r1, #30720
	movt r1, #0
	add r1, r7, r1
	movw r2, #4096
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	and r11, r11, r0
	mov r12, #0
	sub r12, r12, r0
	movw r1, #30720
	movt r1, #0
	add r1, r7, r1
	mov r2, #256
230:
	ldr r3, [r1, #0]
	and r3, r3, r12
	str r3, [r1, #0]
	add r1, r1, #4
	subs r2, r2, #1
	bne 230b
	movw r12, #3
	strb r12, [r7, #928]
	movw r12, #2
	strb r12, [r7, #929]
	movw r0, #896
	movt r0, #0
	add r0, r7, r0
	movw r1, #31744
	movt r1, #0
	add r1, r7, r1
	movw r2, #4096
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	and r11, r11, r0
	mov r12, #0
	sub r12, r12, r0
	movw r1, #31744
	movt r1, #0
	add r1, r7, r1
	mov r2, #256
231:
	ldr r3, [r1, #0]
	and r3, r3, r12
	str r3, [r1, #0]
	add r1, r1, #4
	subs r2, r2, #1
	bne 231b
	b 227f
226:
	add r0, r8, #11264
	add r1, r7, #28672
	mov r2, #1024
232:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 232b
227:
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #28672
	movt r1, #0
	add r1, r7, r1
	movw r2, #16384
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #29696
	movt r1, #0
	add r1, r7, r1
	movw r2, #17408
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #30720
	movt r1, #0
	add r1, r7, r1
	movw r2, #18432
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #31744
	movt r1, #0
	add r1, r7, r1
	movw r2, #19456
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	cmp r8, #0
	bne 233f
	movw r0, #672
	movt r0, #0
	add r0, r4, r0
	movw r1, #24576
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_unpack_t1}
	movw r0, #24576
	movt r0, #0
	add r0, r7, r0
	movw r1, #4096
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	b 234f
233:
	add r0, r8, #10240
	add r1, r7, #24576
	mov r2, #256
235:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 235b
234:
	movw r0, #25600
	movt r0, #0
	add r0, r7, r0
	movw r1, #23552
	movt r1, #0
	add r1, r7, r1
	movw r2, #24576
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #25600
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #4096
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #10240
	movt r0, #0
	add r0, r7, r0
	movw r1, #26624
	movt r1, #0
	add r1, r7, r1
	movw r2, #29696
	movt r2, #1
	movw r3, #27648
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_use_hint}
	movw r0, #27648
	movt r0, #0
	add r0, r7, r0
	movw r1, #43
	movt r1, #0
	movw r2, #1408
	movt r2, #0
	add r2, r7, r2
	movw r3, #192
	movt r3, #0
	bl {vg_mldsa_simple_bit_pack}
	cmp r8, #0
	bne 236f
	movw r12, #0
	strb r12, [r7, #928]
	movw r12, #3
	strb r12, [r7, #929]
	movw r0, #896
	movt r0, #0
	add r0, r7, r0
	movw r1, #28672
	movt r1, #0
	add r1, r7, r1
	movw r2, #4096
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	and r11, r11, r0
	mov r12, #0
	sub r12, r12, r0
	movw r1, #28672
	movt r1, #0
	add r1, r7, r1
	mov r2, #256
238:
	ldr r3, [r1, #0]
	and r3, r3, r12
	str r3, [r1, #0]
	add r1, r1, #4
	subs r2, r2, #1
	bne 238b
	movw r12, #1
	strb r12, [r7, #928]
	movw r12, #3
	strb r12, [r7, #929]
	movw r0, #896
	movt r0, #0
	add r0, r7, r0
	movw r1, #29696
	movt r1, #0
	add r1, r7, r1
	movw r2, #4096
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	and r11, r11, r0
	mov r12, #0
	sub r12, r12, r0
	movw r1, #29696
	movt r1, #0
	add r1, r7, r1
	mov r2, #256
239:
	ldr r3, [r1, #0]
	and r3, r3, r12
	str r3, [r1, #0]
	add r1, r1, #4
	subs r2, r2, #1
	bne 239b
	movw r12, #2
	strb r12, [r7, #928]
	movw r12, #3
	strb r12, [r7, #929]
	movw r0, #896
	movt r0, #0
	add r0, r7, r0
	movw r1, #30720
	movt r1, #0
	add r1, r7, r1
	movw r2, #4096
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	and r11, r11, r0
	mov r12, #0
	sub r12, r12, r0
	movw r1, #30720
	movt r1, #0
	add r1, r7, r1
	mov r2, #256
240:
	ldr r3, [r1, #0]
	and r3, r3, r12
	str r3, [r1, #0]
	add r1, r1, #4
	subs r2, r2, #1
	bne 240b
	movw r12, #3
	strb r12, [r7, #928]
	movw r12, #3
	strb r12, [r7, #929]
	movw r0, #896
	movt r0, #0
	add r0, r7, r0
	movw r1, #31744
	movt r1, #0
	add r1, r7, r1
	movw r2, #4096
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	and r11, r11, r0
	mov r12, #0
	sub r12, r12, r0
	movw r1, #31744
	movt r1, #0
	add r1, r7, r1
	mov r2, #256
241:
	ldr r3, [r1, #0]
	and r3, r3, r12
	str r3, [r1, #0]
	add r1, r1, #4
	subs r2, r2, #1
	bne 241b
	b 237f
236:
	add r0, r8, #16384
	add r1, r7, #28672
	mov r2, #1024
242:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 242b
237:
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #28672
	movt r1, #0
	add r1, r7, r1
	movw r2, #16384
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #29696
	movt r1, #0
	add r1, r7, r1
	movw r2, #17408
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #30720
	movt r1, #0
	add r1, r7, r1
	movw r2, #18432
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #31744
	movt r1, #0
	add r1, r7, r1
	movw r2, #19456
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	cmp r8, #0
	bne 243f
	movw r0, #992
	movt r0, #0
	add r0, r4, r0
	movw r1, #24576
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_unpack_t1}
	movw r0, #24576
	movt r0, #0
	add r0, r7, r0
	movw r1, #4096
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	b 244f
243:
	add r0, r8, #15360
	add r1, r7, #24576
	mov r2, #256
245:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 245b
244:
	movw r0, #25600
	movt r0, #0
	add r0, r7, r0
	movw r1, #23552
	movt r1, #0
	add r1, r7, r1
	movw r2, #24576
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #25600
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #4096
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #11264
	movt r0, #0
	add r0, r7, r0
	movw r1, #26624
	movt r1, #0
	add r1, r7, r1
	movw r2, #29696
	movt r2, #1
	movw r3, #27648
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_use_hint}
	movw r0, #27648
	movt r0, #0
	add r0, r7, r0
	movw r1, #43
	movt r1, #0
	movw r2, #1600
	movt r2, #0
	add r2, r7, r2
	movw r3, #192
	movt r3, #0
	bl {vg_mldsa_simple_bit_pack}
	mov r12, #0
	str r12, [r7, #0]
	str r12, [r7, #4]
	str r12, [r7, #8]
	str r12, [r7, #12]
	str r12, [r7, #16]
	str r12, [r7, #20]
	str r12, [r7, #24]
	str r12, [r7, #28]
	str r12, [r7, #32]
	str r12, [r7, #36]
	str r12, [r7, #40]
	str r12, [r7, #44]
	str r12, [r7, #48]
	str r12, [r7, #52]
	str r12, [r7, #56]
	str r12, [r7, #60]
	str r12, [r7, #64]
	str r12, [r7, #68]
	str r12, [r7, #72]
	str r12, [r7, #76]
	str r12, [r7, #80]
	str r12, [r7, #84]
	str r12, [r7, #88]
	str r12, [r7, #92]
	str r12, [r7, #96]
	str r12, [r7, #100]
	str r12, [r7, #104]
	str r12, [r7, #108]
	str r12, [r7, #112]
	str r12, [r7, #116]
	str r12, [r7, #120]
	str r12, [r7, #124]
	str r12, [r7, #128]
	str r12, [r7, #132]
	str r12, [r7, #136]
	str r12, [r7, #140]
	str r12, [r7, #144]
	str r12, [r7, #148]
	str r12, [r7, #152]
	str r12, [r7, #156]
	str r12, [r7, #160]
	str r12, [r7, #164]
	str r12, [r7, #168]
	str r12, [r7, #172]
	str r12, [r7, #176]
	str r12, [r7, #180]
	str r12, [r7, #184]
	str r12, [r7, #188]
	str r12, [r7, #192]
	str r12, [r7, #196]
	mov r2, #0
	mov r0, r7
	mov r1, #136
	add lr, r7, #200
	add r3, r5, #0
	mov r12, #64
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	mov r0, r7
	mov r1, #136
	add lr, r7, #200
	add r3, r7, #1024
	mov r12, #768
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	mov r0, r7
	mov r1, #136
	add lr, r7, #200
	mov r3, #31
	push {lr}
	bl {vg_keccak_pad_scratch}
	ldr r12, [sp], #4
	mov r2, #0
	mov r0, r7
	mov r1, #136
	add lr, r7, #200
	add r3, r7, #2048
	mov r12, #32
	push {r12, lr}
	bl {vg_keccak_squeeze_scratch}
	ldr r12, [sp], #8
	movw r0, #2048
	movt r0, #0
	add r0, r7, r0
	movw r1, #0
	movt r1, #0
	add r1, r6, r1
	movw r9, #32
	movt r9, #0
	mov r12, #0
246:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	orr r12, r12, r2
	add r0, r0, #1
	add r1, r1, #1
	subs r9, r9, #1
	bne 246b
	sub r12, r12, #1
	lsr r12, r12, #31
	and r11, r11, r12
23:
21:
	mov r0, r11
	mov r3, r7
	ldr r4, [r3, #840]
	ldr r5, [r3, #844]
	ldr r6, [r3, #848]
	ldr r7, [r3, #852]
	ldr r8, [r3, #856]
	ldr r9, [r3, #860]
	ldr r10, [r3, #864]
	ldr r11, [r3, #868]
	ldr lr, [r3, #872]
	bx lr
	.p2align 6
