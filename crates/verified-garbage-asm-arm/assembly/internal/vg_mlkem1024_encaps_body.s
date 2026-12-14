// The functions of `src/internal/vg_mlkem1024_encaps_body.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_encaps_body:
	ldr r12, [sp, #0]
	str r4, [r12, #840]
	str r5, [r12, #844]
	str r6, [r12, #848]
	str r7, [r12, #852]
	str r8, [r12, #856]
	str r9, [r12, #860]
	str r10, [r12, #864]
	str r11, [r12, #868]
	str lr, [r12, #872]
	mov r4, r0
	mov r5, r1
	mov r6, r2
	mov r8, r3
	mov r7, r12
	add r0, r5, #0
	add r1, r7, #992
	mov r2, #32
20:
	ldrb r3, [r0, #0]
	strb r3, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs r2, r2, #1
	bne 20b
	add r5, r7, #992
	mov r0, r7
	mov r12, #0
	mov r1, #10
21:
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	str r12, [r0, #16]
	add r0, r0, #20
	subs r1, r1, #1
	bne 21b
	mov r2, #0
	mov r0, r7
	mov r1, #136
	add lr, r7, #200
	add r3, r4, #0
	mov r12, #1568
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	mov r0, r7
	mov r1, #136
	add lr, r7, #200
	mov r3, #6
	push {lr}
	bl {vg_keccak_pad_scratch}
	ldr r12, [sp], #4
	mov r2, #0
	mov r0, r7
	mov r1, #136
	add lr, r7, #200
	add r3, r7, #960
	mov r12, #32
	push {r12, lr}
	bl {vg_keccak_squeeze_scratch}
	ldr r12, [sp], #8
	mov r0, r7
	mov r12, #0
	mov r1, #10
22:
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	str r12, [r0, #16]
	add r0, r0, #20
	subs r1, r1, #1
	bne 22b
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
	add r3, r7, #960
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
	add r0, r7, #888
	add r1, r6, #0
	mov r2, #32
23:
	ldrb r3, [r0, #0]
	strb r3, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs r2, r2, #1
	bne 23b
	add r0, r4, #1536
	add r1, r7, #1216
	mov r2, #32
24:
	ldrb r3, [r0, #0]
	strb r3, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs r2, r2, #1
	bne 24b
	mov r9, #0
25:
	add r0, r4, r9, lsl #8
	add r0, r0, r9, lsl #7
	add r1, r7, r9, lsl #10
	add r1, r1, #2048
	bl {vg_mlkem_decode12}
	add r9, r9, #1
	cmp r9, #4
	bne 25b
	mov r9, #0
26:
	strb r9, [r7, #952]
	mov r0, r7
	mov r12, #0
	mov r1, #10
27:
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	str r12, [r0, #16]
	add r0, r0, #20
	subs r1, r1, #1
	bne 27b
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
	bne 26b
	mov r9, #4
28:
	strb r9, [r7, #952]
	mov r0, r7
	mov r12, #0
	mov r1, #10
29:
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	str r12, [r0, #16]
	add r0, r0, #20
	subs r1, r1, #1
	bne 29b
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
	bne 28b
	mov r0, r5
	mov r1, #32
	mov r2, #1
	add r3, r7, #15360
	bl {vg_mlkem_decode_decompress}
	mov r11, #1
	mov r9, #0
210:
	add r0, r7, #16384
	mov r1, #0
	mov r2, #256
211:
	str r1, [r0, #0]
	add r0, r0, #4
	subs r2, r2, #1
	bne 211b
	mov r10, #0
212:
	strb r9, [r7, #1248]
	strb r10, [r7, #1249]
	add r0, r7, #1216
	add r1, r7, #18432
	add r2, r7, #19456
	bl {vg_mlkem_sample_ntt}
	and r11, r11, r0
	cmp r0, #0
	beq 213f
	add r1, r7, #18432
	b 214f
213:
	add r1, r7, r10, lsl #10
	add r1, r1, #6144
214:
	add r0, r7, #16384
	add r2, r7, r10, lsl #10
	add r2, r2, #6144
	add r3, r7, #21504
	bl {vg_mlkem_multiply_add_ntts}
	add r10, r10, #1
	cmp r10, #4
	bne 212b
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
	bne 210b
	add r0, r7, #16384
	mov r1, #0
	mov r2, #256
215:
	str r1, [r0, #0]
	add r0, r0, #4
	subs r2, r2, #1
	bne 215b
	mov r10, #0
216:
	add r0, r7, #16384
	add r1, r7, r10, lsl #10
	add r1, r1, #2048
	add r2, r7, r10, lsl #10
	add r2, r2, #6144
	add r3, r7, #21504
	bl {vg_mlkem_multiply_add_ntts}
	add r10, r10, #1
	cmp r10, #4
	bne 216b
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
