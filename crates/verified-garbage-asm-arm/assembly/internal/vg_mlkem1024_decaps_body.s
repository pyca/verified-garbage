// The functions of `src/internal/vg_mlkem1024_decaps_body.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_decaps_body:
	str r4, [r3, #840]
	str r5, [r3, #844]
	str r6, [r3, #848]
	str r7, [r3, #852]
	str r8, [r3, #856]
	str r9, [r3, #860]
	str r10, [r3, #864]
	str r11, [r3, #868]
	str lr, [r3, #872]
	str r2, [r3, #876]
	mov r4, r0
	mov r6, r1
	mov r7, r3
	add r0, r6, #0
	add r1, r7, #24576
	mov r2, #1568
20:
	ldrb r3, [r0, #0]
	strb r3, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs r2, r2, #1
	bne 20b
	add r6, r7, #24576
	mov r9, #0
21:
	add r0, r6, r9, lsl #8
	add r0, r0, r9, lsl #6
	add r0, r0, r9, lsl #5
	mov r1, #352
	mov r2, #11
	add r3, r7, r9, lsl #10
	add r3, r3, #6144
	bl {vg_mlkem1024_decode_decompress}
	add r0, r7, r9, lsl #10
	add r0, r0, #6144
	add r1, r7, #21504
	bl {vg_mlkem_ntt}
	add r9, r9, #1
	cmp r9, #4
	bne 21b
	mov r9, #0
22:
	add r0, r4, r9, lsl #8
	add r0, r0, r9, lsl #7
	add r1, r7, r9, lsl #10
	add r1, r1, #2048
	bl {vg_mlkem_decode12}
	add r9, r9, #1
	cmp r9, #4
	bne 22b
	add r0, r7, #16384
	mov r1, #0
	mov r2, #256
23:
	str r1, [r0, #0]
	add r0, r0, #4
	subs r2, r2, #1
	bne 23b
	mov r10, #0
24:
	add r0, r7, #16384
	add r1, r7, r10, lsl #10
	add r1, r1, #2048
	add r2, r7, r10, lsl #10
	add r2, r2, #6144
	add r3, r7, #21504
	bl {vg_mlkem_multiply_add_ntts}
	add r10, r10, #1
	cmp r10, #4
	bne 24b
	add r0, r7, #16384
	add r1, r7, #21504
	bl {vg_mlkem_inv_ntt}
	add r0, r6, #1408
	mov r1, #160
	mov r2, #5
	add r3, r7, #14336
	bl {vg_mlkem1024_decode_decompress}
	add r0, r7, #14336
	add r1, r7, #16384
	bl {vg_mlkem_sub}
	add r0, r7, #14336
	mov r1, #1
	add r2, r7, #992
	mov r3, #32
	bl {vg_mlkem_compress_encode}
	mov r0, r7
	mov r12, #0
	mov r1, #10
25:
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	str r12, [r0, #16]
	add r0, r0, #20
	subs r1, r1, #1
	bne 25b
	mov r2, #0
	mov r0, r7
	mov r1, #72
	add lr, r7, #200
	add r3, r7, #992
	mov r12, #32
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	mov r0, r7
	mov r1, #72
	add lr, r7, #200
	add r3, r4, #3104
	mov r12, #32
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	mov r0, r7
	mov r1, #72
	add lr, r7, #200
	mov r3, #6
	push {lr}
	bl {vg_keccak_pad_scratch}
	ldr r12, [sp], #4
	mov r2, #0
	mov r0, r7
	mov r1, #72
	add lr, r7, #200
	add r3, r7, #888
	mov r12, #64
	push {r12, lr}
	bl {vg_keccak_squeeze_scratch}
	ldr r12, [sp], #8
	mov r0, r7
	mov r12, #0
	mov r1, #10
26:
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	str r12, [r0, #16]
	add r0, r0, #20
	subs r1, r1, #1
	bne 26b
	mov r2, #0
	mov r0, r7
	mov r1, #136
	add lr, r7, #200
	add r3, r4, #3136
	mov r12, #32
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	mov r0, r7
	mov r1, #136
	add lr, r7, #200
	add r3, r7, #24576
	mov r12, #1568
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
	add r3, r7, #1184
	mov r12, #32
	push {r12, lr}
	bl {vg_keccak_squeeze_scratch}
	ldr r12, [sp], #8
	add r4, r4, #1536
	add r5, r7, #992
	add r8, r7, #22528
	add r0, r4, #1536
	add r1, r7, #1216
	mov r2, #32
27:
	ldrb r3, [r0, #0]
	strb r3, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs r2, r2, #1
	bne 27b
	mov r9, #0
28:
	add r0, r4, r9, lsl #8
	add r0, r0, r9, lsl #7
	add r1, r7, r9, lsl #10
	add r1, r1, #2048
	bl {vg_mlkem_decode12}
	add r9, r9, #1
	cmp r9, #4
	bne 28b
	mov r9, #0
29:
	strb r9, [r7, #952]
	mov r0, r7
	mov r12, #0
	mov r1, #10
210:
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	str r12, [r0, #16]
	add r0, r0, #20
	subs r1, r1, #1
	bne 210b
	mov r2, #0
	mov r0, r7
	mov r1, #136
	add lr, r7, #200
	add r3, r7, #920
	mov r12, #33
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
	add r3, r7, #1024
	mov r12, #128
	push {r12, lr}
	bl {vg_keccak_squeeze_scratch}
	ldr r12, [sp], #8
	add r0, r7, #1024
	add r1, r7, r9, lsl #10
	add r1, r1, #6144
	bl {vg_mlkem_cbd2}
	add r0, r7, r9, lsl #10
	add r0, r0, #6144
	add r1, r7, #21504
	bl {vg_mlkem_ntt}
	add r9, r9, #1
	cmp r9, #4
	bne 29b
	mov r9, #4
211:
	strb r9, [r7, #952]
	mov r0, r7
	mov r12, #0
	mov r1, #10
212:
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	str r12, [r0, #16]
	add r0, r0, #20
	subs r1, r1, #1
	bne 212b
	mov r2, #0
	mov r0, r7
	mov r1, #136
	add lr, r7, #200
	add r3, r7, #920
	mov r12, #33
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
	add r3, r7, #1024
	mov r12, #128
	push {r12, lr}
	bl {vg_keccak_squeeze_scratch}
	ldr r12, [sp], #8
	add r0, r7, #1024
	add r1, r7, r9, lsl #10
	add r1, r1, #6144
	bl {vg_mlkem_cbd2}
	add r9, r9, #1
	cmp r9, #9
	bne 211b
	mov r0, r5
	mov r1, #32
	mov r2, #1
	add r3, r7, #15360
	bl {vg_mlkem_decode_decompress}
	mov r11, #1
	mov r9, #0
213:
	add r0, r7, #16384
	mov r1, #0
	mov r2, #256
214:
	str r1, [r0, #0]
	add r0, r0, #4
	subs r2, r2, #1
	bne 214b
	mov r10, #0
215:
	strb r9, [r7, #1248]
	strb r10, [r7, #1249]
	add r0, r7, #1216
	add r1, r7, #18432
	add r2, r7, #19456
	bl {vg_mlkem_sample_ntt}
	and r11, r11, r0
	cmp r0, #0
	beq 216f
	add r1, r7, #18432
	b 217f
216:
	add r1, r7, r10, lsl #10
	add r1, r1, #6144
217:
	add r0, r7, #16384
	add r2, r7, r10, lsl #10
	add r2, r2, #6144
	add r3, r7, #21504
	bl {vg_mlkem_multiply_add_ntts}
	add r10, r10, #1
	cmp r10, #4
	bne 215b
	add r0, r7, #16384
	add r1, r7, #21504
	bl {vg_mlkem_inv_ntt}
	add r0, r7, #16384
	add r1, r7, r9, lsl #10
	add r1, r1, #10240
	bl {vg_mlkem_add}
	add r0, r7, #16384
	mov r1, #11
	add r2, r8, r9, lsl #8
	add r2, r2, r9, lsl #6
	add r2, r2, r9, lsl #5
	mov r3, #352
	bl {vg_mlkem1024_compress_encode}
	add r9, r9, #1
	cmp r9, #4
	bne 213b
	add r0, r7, #16384
	mov r1, #0
	mov r2, #256
218:
	str r1, [r0, #0]
	add r0, r0, #4
	subs r2, r2, #1
	bne 218b
	mov r10, #0
219:
	add r0, r7, #16384
	add r1, r7, r10, lsl #10
	add r1, r1, #2048
	add r2, r7, r10, lsl #10
	add r2, r2, #6144
	add r3, r7, #21504
	bl {vg_mlkem_multiply_add_ntts}
	add r10, r10, #1
	cmp r10, #4
	bne 219b
	add r0, r7, #16384
	add r1, r7, #21504
	bl {vg_mlkem_inv_ntt}
	add r0, r7, #16384
	add r1, r7, #14336
	bl {vg_mlkem_add}
	add r0, r7, #16384
	add r1, r7, #15360
	bl {vg_mlkem_add}
	add r0, r7, #16384
	mov r1, #5
	add r2, r8, #1408
	mov r3, #160
	bl {vg_mlkem1024_compress_encode}
	mov r0, r6
	add r1, r7, #22528
	mov r12, #0
	mov r9, #1568
220:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	orr r12, r12, r2
	add r0, r0, #1
	add r1, r1, #1
	subs r9, r9, #1
	bne 220b
	sub r12, r12, #1
	lsr r12, r12, #31
	mov r3, #0
	sub r12, r3, r12
	add r0, r7, #888
	add r1, r7, #1184
	ldr r2, [r7, #876]
	mov r9, #32
221:
	ldrb r3, [r0, #0]
	ldrb r10, [r1, #0]
	eor r3, r3, r10
	and r3, r3, r12
	eor r3, r3, r10
	strb r3, [r2, #0]
	add r0, r0, #1
	add r1, r1, #1
	add r2, r2, #1
	subs r9, r9, #1
	bne 221b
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
