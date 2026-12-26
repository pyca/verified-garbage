// The functions of `src/internal/vg_mldsa87_sign_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_sign_core:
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
	mov r7, r12
	mov r4, r0
	mov r5, r1
	mov r6, r2
	mov r8, r3
	movw r11, #4896
	movt r11, #0
	add r11, r4, r11
	ldr r11, [r11, #0]
	cmp r11, #0
	bne 20f
	b 21f
20:
	movw r0, #128
	movt r0, #0
	add r0, r4, r0
	movw r1, #96
	movt r1, #0
	movw r2, #2
	movt r2, #0
	movw r3, #2
	movt r3, #0
	movw r12, #40960
	movt r12, #0
	add r12, r7, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #40960
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #224
	movt r0, #0
	add r0, r4, r0
	movw r1, #96
	movt r1, #0
	movw r2, #2
	movt r2, #0
	movw r3, #2
	movt r3, #0
	movw r12, #41984
	movt r12, #0
	add r12, r7, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #41984
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #320
	movt r0, #0
	add r0, r4, r0
	movw r1, #96
	movt r1, #0
	movw r2, #2
	movt r2, #0
	movw r3, #2
	movt r3, #0
	movw r12, #43008
	movt r12, #0
	add r12, r7, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #43008
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #416
	movt r0, #0
	add r0, r4, r0
	movw r1, #96
	movt r1, #0
	movw r2, #2
	movt r2, #0
	movw r3, #2
	movt r3, #0
	movw r12, #44032
	movt r12, #0
	add r12, r7, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #44032
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #512
	movt r0, #0
	add r0, r4, r0
	movw r1, #96
	movt r1, #0
	movw r2, #2
	movt r2, #0
	movw r3, #2
	movt r3, #0
	movw r12, #45056
	movt r12, #0
	add r12, r7, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #45056
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #608
	movt r0, #0
	add r0, r4, r0
	movw r1, #96
	movt r1, #0
	movw r2, #2
	movt r2, #0
	movw r3, #2
	movt r3, #0
	movw r12, #46080
	movt r12, #0
	add r12, r7, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #46080
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #704
	movt r0, #0
	add r0, r4, r0
	movw r1, #96
	movt r1, #0
	movw r2, #2
	movt r2, #0
	movw r3, #2
	movt r3, #0
	movw r12, #47104
	movt r12, #0
	add r12, r7, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #47104
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #800
	movt r0, #0
	add r0, r4, r0
	movw r1, #96
	movt r1, #0
	movw r2, #2
	movt r2, #0
	movw r3, #2
	movt r3, #0
	movw r12, #48128
	movt r12, #0
	add r12, r7, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #48128
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #896
	movt r0, #0
	add r0, r4, r0
	movw r1, #96
	movt r1, #0
	movw r2, #2
	movt r2, #0
	movw r3, #2
	movt r3, #0
	movw r12, #49152
	movt r12, #0
	add r12, r7, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #49152
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #992
	movt r0, #0
	add r0, r4, r0
	movw r1, #96
	movt r1, #0
	movw r2, #2
	movt r2, #0
	movw r3, #2
	movt r3, #0
	movw r12, #50176
	movt r12, #0
	add r12, r7, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #50176
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #1088
	movt r0, #0
	add r0, r4, r0
	movw r1, #96
	movt r1, #0
	movw r2, #2
	movt r2, #0
	movw r3, #2
	movt r3, #0
	movw r12, #51200
	movt r12, #0
	add r12, r7, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #51200
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #1184
	movt r0, #0
	add r0, r4, r0
	movw r1, #96
	movt r1, #0
	movw r2, #2
	movt r2, #0
	movw r3, #2
	movt r3, #0
	movw r12, #52224
	movt r12, #0
	add r12, r7, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #52224
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #1280
	movt r0, #0
	add r0, r4, r0
	movw r1, #96
	movt r1, #0
	movw r2, #2
	movt r2, #0
	movw r3, #2
	movt r3, #0
	movw r12, #53248
	movt r12, #0
	add r12, r7, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #53248
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #1376
	movt r0, #0
	add r0, r4, r0
	movw r1, #96
	movt r1, #0
	movw r2, #2
	movt r2, #0
	movw r3, #2
	movt r3, #0
	movw r12, #54272
	movt r12, #0
	add r12, r7, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #54272
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #1472
	movt r0, #0
	add r0, r4, r0
	movw r1, #96
	movt r1, #0
	movw r2, #2
	movt r2, #0
	movw r3, #2
	movt r3, #0
	movw r12, #55296
	movt r12, #0
	add r12, r7, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #55296
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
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
	movw r0, #0
	movt r0, #0
	add r0, r7, r0
	movw r1, #136
	movt r1, #0
	movw r2, #0
	movt r2, #0
	movw r3, #32
	movt r3, #0
	add r3, r4, r3
	movw r12, #32
	movt r12, #0
	movw lr, #200
	movt lr, #0
	add lr, r7, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	movw r0, #0
	movt r0, #0
	add r0, r7, r0
	movw r1, #136
	movt r1, #0
	movw r2, #32
	movt r2, #0
	movw r3, #0
	movt r3, #0
	add r3, r6, r3
	movw r12, #32
	movt r12, #0
	movw lr, #200
	movt lr, #0
	add lr, r7, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	movw r0, #0
	movt r0, #0
	add r0, r7, r0
	movw r1, #136
	movt r1, #0
	movw r2, #64
	movt r2, #0
	movw r3, #0
	movt r3, #0
	add r3, r5, r3
	movw r12, #64
	movt r12, #0
	movw lr, #200
	movt lr, #0
	add lr, r7, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	movw r0, #0
	movt r0, #0
	add r0, r7, r0
	movw r1, #136
	movt r1, #0
	movw r2, #128
	movt r2, #0
	movw r3, #31
	movt r3, #0
	movw lr, #200
	movt lr, #0
	add lr, r7, lr
	push {lr}
	bl {vg_keccak_pad_scratch}
	ldr r12, [sp], #4
	movw r0, #0
	movt r0, #0
	add r0, r7, r0
	movw r1, #136
	movt r1, #0
	movw r2, #0
	movt r2, #0
	movw r3, #960
	movt r3, #0
	add r3, r7, r3
	movw r12, #64
	movt r12, #0
	movw lr, #200
	movt lr, #0
	add lr, r7, lr
	push {r12, lr}
	bl {vg_keccak_squeeze_scratch}
	ldr r12, [sp], #8
	movw r0, #0
	movt r0, #0
	str r0, [r7, #896]
	movw r0, #814
	movt r0, #0
	str r0, [r7, #888]
22:
	ldr r0, [r7, #896]
	add r0, r0, #0
	strb r0, [r7, #1024]
	lsr r0, r0, #8
	strb r0, [r7, #1025]
	movw r0, #960
	movt r0, #0
	add r0, r7, r0
	movw r1, #0
	movt r1, #8
	movw r2, #18432
	movt r2, #0
	add r2, r7, r2
	movw r3, #3072
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_expand_mask_poly}
	movw r0, #18432
	movt r0, #0
	add r0, r7, r0
	movw r1, #25600
	movt r1, #0
	add r1, r7, r1
	movw r2, #256
	movt r2, #0
23:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 23b
	movw r0, #25600
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	ldr r0, [r7, #896]
	add r0, r0, #1
	strb r0, [r7, #1024]
	lsr r0, r0, #8
	strb r0, [r7, #1025]
	movw r0, #960
	movt r0, #0
	add r0, r7, r0
	movw r1, #0
	movt r1, #8
	movw r2, #19456
	movt r2, #0
	add r2, r7, r2
	movw r3, #3072
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_expand_mask_poly}
	movw r0, #19456
	movt r0, #0
	add r0, r7, r0
	movw r1, #26624
	movt r1, #0
	add r1, r7, r1
	movw r2, #256
	movt r2, #0
24:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 24b
	movw r0, #26624
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	ldr r0, [r7, #896]
	add r0, r0, #2
	strb r0, [r7, #1024]
	lsr r0, r0, #8
	strb r0, [r7, #1025]
	movw r0, #960
	movt r0, #0
	add r0, r7, r0
	movw r1, #0
	movt r1, #8
	movw r2, #20480
	movt r2, #0
	add r2, r7, r2
	movw r3, #3072
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_expand_mask_poly}
	movw r0, #20480
	movt r0, #0
	add r0, r7, r0
	movw r1, #27648
	movt r1, #0
	add r1, r7, r1
	movw r2, #256
	movt r2, #0
25:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 25b
	movw r0, #27648
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	ldr r0, [r7, #896]
	add r0, r0, #3
	strb r0, [r7, #1024]
	lsr r0, r0, #8
	strb r0, [r7, #1025]
	movw r0, #960
	movt r0, #0
	add r0, r7, r0
	movw r1, #0
	movt r1, #8
	movw r2, #21504
	movt r2, #0
	add r2, r7, r2
	movw r3, #3072
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_expand_mask_poly}
	movw r0, #21504
	movt r0, #0
	add r0, r7, r0
	movw r1, #28672
	movt r1, #0
	add r1, r7, r1
	movw r2, #256
	movt r2, #0
26:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 26b
	movw r0, #28672
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	ldr r0, [r7, #896]
	add r0, r0, #4
	strb r0, [r7, #1024]
	lsr r0, r0, #8
	strb r0, [r7, #1025]
	movw r0, #960
	movt r0, #0
	add r0, r7, r0
	movw r1, #0
	movt r1, #8
	movw r2, #22528
	movt r2, #0
	add r2, r7, r2
	movw r3, #3072
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_expand_mask_poly}
	movw r0, #22528
	movt r0, #0
	add r0, r7, r0
	movw r1, #29696
	movt r1, #0
	add r1, r7, r1
	movw r2, #256
	movt r2, #0
27:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 27b
	movw r0, #29696
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	ldr r0, [r7, #896]
	add r0, r0, #5
	strb r0, [r7, #1024]
	lsr r0, r0, #8
	strb r0, [r7, #1025]
	movw r0, #960
	movt r0, #0
	add r0, r7, r0
	movw r1, #0
	movt r1, #8
	movw r2, #23552
	movt r2, #0
	add r2, r7, r2
	movw r3, #3072
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_expand_mask_poly}
	movw r0, #23552
	movt r0, #0
	add r0, r7, r0
	movw r1, #30720
	movt r1, #0
	add r1, r7, r1
	movw r2, #256
	movt r2, #0
28:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 28b
	movw r0, #30720
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	ldr r0, [r7, #896]
	add r0, r0, #6
	strb r0, [r7, #1024]
	lsr r0, r0, #8
	strb r0, [r7, #1025]
	movw r0, #960
	movt r0, #0
	add r0, r7, r0
	movw r1, #0
	movt r1, #8
	movw r2, #24576
	movt r2, #0
	add r2, r7, r2
	movw r3, #3072
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_expand_mask_poly}
	movw r0, #24576
	movt r0, #0
	add r0, r7, r0
	movw r1, #31744
	movt r1, #0
	add r1, r7, r1
	movw r2, #256
	movt r2, #0
29:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 29b
	movw r0, #31744
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	movw r0, #32768
	movt r0, #0
	add r0, r7, r0
	movw r1, #5952
	movt r1, #0
	add r1, r4, r1
	movw r2, #25600
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #32768
	movt r0, #0
	add r0, r7, r0
	movw r1, #6976
	movt r1, #0
	add r1, r4, r1
	movw r2, #26624
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #32768
	movt r0, #0
	add r0, r7, r0
	movw r1, #8000
	movt r1, #0
	add r1, r4, r1
	movw r2, #27648
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #32768
	movt r0, #0
	add r0, r7, r0
	movw r1, #9024
	movt r1, #0
	add r1, r4, r1
	movw r2, #28672
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #32768
	movt r0, #0
	add r0, r7, r0
	movw r1, #10048
	movt r1, #0
	add r1, r4, r1
	movw r2, #29696
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #32768
	movt r0, #0
	add r0, r7, r0
	movw r1, #11072
	movt r1, #0
	add r1, r4, r1
	movw r2, #30720
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #32768
	movt r0, #0
	add r0, r7, r0
	movw r1, #12096
	movt r1, #0
	add r1, r4, r1
	movw r2, #31744
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #32768
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #33792
	movt r0, #0
	add r0, r7, r0
	movw r1, #14144
	movt r1, #0
	add r1, r4, r1
	movw r2, #25600
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #33792
	movt r0, #0
	add r0, r7, r0
	movw r1, #15168
	movt r1, #0
	add r1, r4, r1
	movw r2, #26624
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #33792
	movt r0, #0
	add r0, r7, r0
	movw r1, #16192
	movt r1, #0
	add r1, r4, r1
	movw r2, #27648
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #33792
	movt r0, #0
	add r0, r7, r0
	movw r1, #17216
	movt r1, #0
	add r1, r4, r1
	movw r2, #28672
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #33792
	movt r0, #0
	add r0, r7, r0
	movw r1, #18240
	movt r1, #0
	add r1, r4, r1
	movw r2, #29696
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #33792
	movt r0, #0
	add r0, r7, r0
	movw r1, #19264
	movt r1, #0
	add r1, r4, r1
	movw r2, #30720
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #33792
	movt r0, #0
	add r0, r7, r0
	movw r1, #20288
	movt r1, #0
	add r1, r4, r1
	movw r2, #31744
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #33792
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #34816
	movt r0, #0
	add r0, r7, r0
	movw r1, #22336
	movt r1, #0
	add r1, r4, r1
	movw r2, #25600
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #34816
	movt r0, #0
	add r0, r7, r0
	movw r1, #23360
	movt r1, #0
	add r1, r4, r1
	movw r2, #26624
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #34816
	movt r0, #0
	add r0, r7, r0
	movw r1, #24384
	movt r1, #0
	add r1, r4, r1
	movw r2, #27648
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #34816
	movt r0, #0
	add r0, r7, r0
	movw r1, #25408
	movt r1, #0
	add r1, r4, r1
	movw r2, #28672
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #34816
	movt r0, #0
	add r0, r7, r0
	movw r1, #26432
	movt r1, #0
	add r1, r4, r1
	movw r2, #29696
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #34816
	movt r0, #0
	add r0, r7, r0
	movw r1, #27456
	movt r1, #0
	add r1, r4, r1
	movw r2, #30720
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #34816
	movt r0, #0
	add r0, r7, r0
	movw r1, #28480
	movt r1, #0
	add r1, r4, r1
	movw r2, #31744
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #34816
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #35840
	movt r0, #0
	add r0, r7, r0
	movw r1, #30528
	movt r1, #0
	add r1, r4, r1
	movw r2, #25600
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #35840
	movt r0, #0
	add r0, r7, r0
	movw r1, #31552
	movt r1, #0
	add r1, r4, r1
	movw r2, #26624
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #35840
	movt r0, #0
	add r0, r7, r0
	movw r1, #32576
	movt r1, #0
	add r1, r4, r1
	movw r2, #27648
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #35840
	movt r0, #0
	add r0, r7, r0
	movw r1, #33600
	movt r1, #0
	add r1, r4, r1
	movw r2, #28672
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #35840
	movt r0, #0
	add r0, r7, r0
	movw r1, #34624
	movt r1, #0
	add r1, r4, r1
	movw r2, #29696
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #35840
	movt r0, #0
	add r0, r7, r0
	movw r1, #35648
	movt r1, #0
	add r1, r4, r1
	movw r2, #30720
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #35840
	movt r0, #0
	add r0, r7, r0
	movw r1, #36672
	movt r1, #0
	add r1, r4, r1
	movw r2, #31744
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #35840
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #36864
	movt r0, #0
	add r0, r7, r0
	movw r1, #38720
	movt r1, #0
	add r1, r4, r1
	movw r2, #25600
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #36864
	movt r0, #0
	add r0, r7, r0
	movw r1, #39744
	movt r1, #0
	add r1, r4, r1
	movw r2, #26624
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #36864
	movt r0, #0
	add r0, r7, r0
	movw r1, #40768
	movt r1, #0
	add r1, r4, r1
	movw r2, #27648
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #36864
	movt r0, #0
	add r0, r7, r0
	movw r1, #41792
	movt r1, #0
	add r1, r4, r1
	movw r2, #28672
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #36864
	movt r0, #0
	add r0, r7, r0
	movw r1, #42816
	movt r1, #0
	add r1, r4, r1
	movw r2, #29696
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #36864
	movt r0, #0
	add r0, r7, r0
	movw r1, #43840
	movt r1, #0
	add r1, r4, r1
	movw r2, #30720
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #36864
	movt r0, #0
	add r0, r7, r0
	movw r1, #44864
	movt r1, #0
	add r1, r4, r1
	movw r2, #31744
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #36864
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #37888
	movt r0, #0
	add r0, r7, r0
	movw r1, #46912
	movt r1, #0
	add r1, r4, r1
	movw r2, #25600
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #37888
	movt r0, #0
	add r0, r7, r0
	movw r1, #47936
	movt r1, #0
	add r1, r4, r1
	movw r2, #26624
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #37888
	movt r0, #0
	add r0, r7, r0
	movw r1, #48960
	movt r1, #0
	add r1, r4, r1
	movw r2, #27648
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #37888
	movt r0, #0
	add r0, r7, r0
	movw r1, #49984
	movt r1, #0
	add r1, r4, r1
	movw r2, #28672
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #37888
	movt r0, #0
	add r0, r7, r0
	movw r1, #51008
	movt r1, #0
	add r1, r4, r1
	movw r2, #29696
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #37888
	movt r0, #0
	add r0, r7, r0
	movw r1, #52032
	movt r1, #0
	add r1, r4, r1
	movw r2, #30720
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #37888
	movt r0, #0
	add r0, r7, r0
	movw r1, #53056
	movt r1, #0
	add r1, r4, r1
	movw r2, #31744
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #37888
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #38912
	movt r0, #0
	add r0, r7, r0
	movw r1, #55104
	movt r1, #0
	add r1, r4, r1
	movw r2, #25600
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #38912
	movt r0, #0
	add r0, r7, r0
	movw r1, #56128
	movt r1, #0
	add r1, r4, r1
	movw r2, #26624
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #38912
	movt r0, #0
	add r0, r7, r0
	movw r1, #57152
	movt r1, #0
	add r1, r4, r1
	movw r2, #27648
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #38912
	movt r0, #0
	add r0, r7, r0
	movw r1, #58176
	movt r1, #0
	add r1, r4, r1
	movw r2, #28672
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #38912
	movt r0, #0
	add r0, r7, r0
	movw r1, #59200
	movt r1, #0
	add r1, r4, r1
	movw r2, #29696
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #38912
	movt r0, #0
	add r0, r7, r0
	movw r1, #60224
	movt r1, #0
	add r1, r4, r1
	movw r2, #30720
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #38912
	movt r0, #0
	add r0, r7, r0
	movw r1, #61248
	movt r1, #0
	add r1, r4, r1
	movw r2, #31744
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #38912
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #39936
	movt r0, #0
	add r0, r7, r0
	movw r1, #63296
	movt r1, #0
	add r1, r4, r1
	movw r2, #25600
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #39936
	movt r0, #0
	add r0, r7, r0
	movw r1, #64320
	movt r1, #0
	add r1, r4, r1
	movw r2, #26624
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #39936
	movt r0, #0
	add r0, r7, r0
	movw r1, #65344
	movt r1, #0
	add r1, r4, r1
	movw r2, #27648
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #39936
	movt r0, #0
	add r0, r7, r0
	movw r1, #832
	movt r1, #1
	add r1, r4, r1
	movw r2, #28672
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #39936
	movt r0, #0
	add r0, r7, r0
	movw r1, #1856
	movt r1, #1
	add r1, r4, r1
	movw r2, #29696
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #39936
	movt r0, #0
	add r0, r7, r0
	movw r1, #2880
	movt r1, #1
	add r1, r4, r1
	movw r2, #30720
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #39936
	movt r0, #0
	add r0, r7, r0
	movw r1, #3904
	movt r1, #1
	add r1, r4, r1
	movw r2, #31744
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_add_ntt}
	movw r0, #39936
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #32768
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	movw r2, #6144
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_high_bits}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #15
	movt r1, #0
	movw r2, #2048
	movt r2, #0
	add r2, r7, r2
	movw r3, #128
	movt r3, #0
	bl {vg_mldsa_simple_bit_pack}
	movw r0, #33792
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	movw r2, #6144
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_high_bits}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #15
	movt r1, #0
	movw r2, #2176
	movt r2, #0
	add r2, r7, r2
	movw r3, #128
	movt r3, #0
	bl {vg_mldsa_simple_bit_pack}
	movw r0, #34816
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	movw r2, #6144
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_high_bits}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #15
	movt r1, #0
	movw r2, #2304
	movt r2, #0
	add r2, r7, r2
	movw r3, #128
	movt r3, #0
	bl {vg_mldsa_simple_bit_pack}
	movw r0, #35840
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	movw r2, #6144
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_high_bits}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #15
	movt r1, #0
	movw r2, #2432
	movt r2, #0
	add r2, r7, r2
	movw r3, #128
	movt r3, #0
	bl {vg_mldsa_simple_bit_pack}
	movw r0, #36864
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	movw r2, #6144
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_high_bits}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #15
	movt r1, #0
	movw r2, #2560
	movt r2, #0
	add r2, r7, r2
	movw r3, #128
	movt r3, #0
	bl {vg_mldsa_simple_bit_pack}
	movw r0, #37888
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	movw r2, #6144
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_high_bits}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #15
	movt r1, #0
	movw r2, #2688
	movt r2, #0
	add r2, r7, r2
	movw r3, #128
	movt r3, #0
	bl {vg_mldsa_simple_bit_pack}
	movw r0, #38912
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	movw r2, #6144
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_high_bits}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #15
	movt r1, #0
	movw r2, #2816
	movt r2, #0
	add r2, r7, r2
	movw r3, #128
	movt r3, #0
	bl {vg_mldsa_simple_bit_pack}
	movw r0, #39936
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	movw r2, #6144
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_high_bits}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #15
	movt r1, #0
	movw r2, #2944
	movt r2, #0
	add r2, r7, r2
	movw r3, #128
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
	movw r0, #0
	movt r0, #0
	add r0, r7, r0
	movw r1, #136
	movt r1, #0
	movw r2, #0
	movt r2, #0
	movw r3, #0
	movt r3, #0
	add r3, r5, r3
	movw r12, #64
	movt r12, #0
	movw lr, #200
	movt lr, #0
	add lr, r7, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	movw r0, #0
	movt r0, #0
	add r0, r7, r0
	movw r1, #136
	movt r1, #0
	movw r2, #64
	movt r2, #0
	movw r3, #2048
	movt r3, #0
	add r3, r7, r3
	movw r12, #1024
	movt r12, #0
	movw lr, #200
	movt lr, #0
	add lr, r7, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	movw r0, #0
	movt r0, #0
	add r0, r7, r0
	movw r1, #136
	movt r1, #0
	movw r2, #0
	movt r2, #0
	movw r3, #31
	movt r3, #0
	movw lr, #200
	movt lr, #0
	add lr, r7, lr
	push {lr}
	bl {vg_keccak_pad_scratch}
	ldr r12, [sp], #4
	movw r0, #0
	movt r0, #0
	add r0, r7, r0
	movw r1, #136
	movt r1, #0
	movw r2, #0
	movt r2, #0
	movw r3, #1040
	movt r3, #0
	add r3, r7, r3
	movw r12, #64
	movt r12, #0
	movw lr, #200
	movt lr, #0
	add lr, r7, lr
	push {r12, lr}
	bl {vg_keccak_squeeze_scratch}
	ldr r12, [sp], #8
	movw r0, #1040
	movt r0, #0
	add r0, r7, r0
	movw r1, #64
	movt r1, #0
	movw r2, #60
	movt r2, #0
	movw r3, #5120
	movt r3, #0
	add r3, r7, r3
	movw r12, #3072
	movt r12, #0
	add r12, r7, r12
	push {r12, lr}
	bl {vg_mldsa_sample_in_ball}
	ldr r12, [sp], #8
	cmp r0, #0
	bne 210f
	mov r11, #0
	movw r0, #1
	movt r0, #0
	str r0, [r7, #888]
	b 211f
210:
	movw r0, #5120
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	mov r11, #1
	movw r0, #0
	movt r0, #0
	str r0, [r7, #904]
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #40960
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #18432
	movt r0, #0
	add r0, r7, r0
	movw r1, #6144
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_add}
	movw r0, #18432
	movt r0, #0
	add r0, r7, r0
	movw r1, #65416
	movt r1, #7
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	cmp r11, #0
	bne 212f
	b 213f
212:
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #41984
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #19456
	movt r0, #0
	add r0, r7, r0
	movw r1, #6144
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_add}
	movw r0, #19456
	movt r0, #0
	add r0, r7, r0
	movw r1, #65416
	movt r1, #7
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	cmp r11, #0
	bne 214f
	b 215f
214:
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #43008
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #20480
	movt r0, #0
	add r0, r7, r0
	movw r1, #6144
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_add}
	movw r0, #20480
	movt r0, #0
	add r0, r7, r0
	movw r1, #65416
	movt r1, #7
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	cmp r11, #0
	bne 216f
	b 217f
216:
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #44032
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #21504
	movt r0, #0
	add r0, r7, r0
	movw r1, #6144
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_add}
	movw r0, #21504
	movt r0, #0
	add r0, r7, r0
	movw r1, #65416
	movt r1, #7
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	cmp r11, #0
	bne 218f
	b 219f
218:
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #45056
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #22528
	movt r0, #0
	add r0, r7, r0
	movw r1, #6144
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_add}
	movw r0, #22528
	movt r0, #0
	add r0, r7, r0
	movw r1, #65416
	movt r1, #7
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	cmp r11, #0
	bne 220f
	b 221f
220:
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #46080
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #23552
	movt r0, #0
	add r0, r7, r0
	movw r1, #6144
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_add}
	movw r0, #23552
	movt r0, #0
	add r0, r7, r0
	movw r1, #65416
	movt r1, #7
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	cmp r11, #0
	bne 222f
	b 223f
222:
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #47104
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #24576
	movt r0, #0
	add r0, r7, r0
	movw r1, #6144
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_add}
	movw r0, #24576
	movt r0, #0
	add r0, r7, r0
	movw r1, #65416
	movt r1, #7
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	cmp r11, #0
	bne 224f
224:
223:
221:
219:
217:
215:
213:
	cmp r11, #0
	bne 225f
	b 226f
225:
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #48128
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #32768
	movt r0, #0
	add r0, r7, r0
	movw r1, #6144
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #32768
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	movw r2, #7168
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_low_bits}
	movw r0, #7168
	movt r0, #0
	add r0, r7, r0
	movw r1, #65160
	movt r1, #3
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	cmp r11, #0
	bne 227f
	b 228f
227:
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #49152
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #33792
	movt r0, #0
	add r0, r7, r0
	movw r1, #6144
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #33792
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	movw r2, #7168
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_low_bits}
	movw r0, #7168
	movt r0, #0
	add r0, r7, r0
	movw r1, #65160
	movt r1, #3
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	cmp r11, #0
	bne 229f
	b 230f
229:
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #50176
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #34816
	movt r0, #0
	add r0, r7, r0
	movw r1, #6144
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #34816
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	movw r2, #7168
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_low_bits}
	movw r0, #7168
	movt r0, #0
	add r0, r7, r0
	movw r1, #65160
	movt r1, #3
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	cmp r11, #0
	bne 231f
	b 232f
231:
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #51200
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #35840
	movt r0, #0
	add r0, r7, r0
	movw r1, #6144
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #35840
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	movw r2, #7168
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_low_bits}
	movw r0, #7168
	movt r0, #0
	add r0, r7, r0
	movw r1, #65160
	movt r1, #3
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	cmp r11, #0
	bne 233f
	b 234f
233:
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #52224
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #36864
	movt r0, #0
	add r0, r7, r0
	movw r1, #6144
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #36864
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	movw r2, #7168
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_low_bits}
	movw r0, #7168
	movt r0, #0
	add r0, r7, r0
	movw r1, #65160
	movt r1, #3
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	cmp r11, #0
	bne 235f
	b 236f
235:
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #53248
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #37888
	movt r0, #0
	add r0, r7, r0
	movw r1, #6144
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #37888
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	movw r2, #7168
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_low_bits}
	movw r0, #7168
	movt r0, #0
	add r0, r7, r0
	movw r1, #65160
	movt r1, #3
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	cmp r11, #0
	bne 237f
	b 238f
237:
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #54272
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #38912
	movt r0, #0
	add r0, r7, r0
	movw r1, #6144
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #38912
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	movw r2, #7168
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_low_bits}
	movw r0, #7168
	movt r0, #0
	add r0, r7, r0
	movw r1, #65160
	movt r1, #3
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	cmp r11, #0
	bne 239f
	b 240f
239:
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #55296
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #6144
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #39936
	movt r0, #0
	add r0, r7, r0
	movw r1, #6144
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #39936
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	movw r2, #7168
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_low_bits}
	movw r0, #7168
	movt r0, #0
	add r0, r7, r0
	movw r1, #65160
	movt r1, #3
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	cmp r11, #0
	bne 241f
241:
240:
238:
236:
234:
232:
230:
228:
	cmp r11, #0
	bne 242f
	b 243f
242:
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #4928
	movt r2, #0
	add r2, r4, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	movw r0, #32768
	movt r0, #0
	add r0, r7, r0
	movw r1, #9216
	movt r1, #0
	add r1, r7, r1
	movw r2, #256
	movt r2, #0
244:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 244b
	movw r0, #32768
	movt r0, #0
	add r0, r7, r0
	movw r1, #8192
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_add}
	movw r0, #9216
	movt r0, #0
	add r0, r7, r0
	movw r1, #32768
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #9216
	movt r0, #0
	add r0, r7, r0
	movw r1, #32768
	movt r1, #0
	add r1, r7, r1
	movw r2, #65280
	movt r2, #3
	movw r3, #10240
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_make_hint}
	ldr r1, [r7, #904]
	add r1, r1, r0
	str r1, [r7, #904]
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #13120
	movt r2, #0
	add r2, r4, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	movw r0, #33792
	movt r0, #0
	add r0, r7, r0
	movw r1, #9216
	movt r1, #0
	add r1, r7, r1
	movw r2, #256
	movt r2, #0
245:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 245b
	movw r0, #33792
	movt r0, #0
	add r0, r7, r0
	movw r1, #8192
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_add}
	movw r0, #9216
	movt r0, #0
	add r0, r7, r0
	movw r1, #33792
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #9216
	movt r0, #0
	add r0, r7, r0
	movw r1, #33792
	movt r1, #0
	add r1, r7, r1
	movw r2, #65280
	movt r2, #3
	movw r3, #11264
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_make_hint}
	ldr r1, [r7, #904]
	add r1, r1, r0
	str r1, [r7, #904]
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #21312
	movt r2, #0
	add r2, r4, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	movw r0, #34816
	movt r0, #0
	add r0, r7, r0
	movw r1, #9216
	movt r1, #0
	add r1, r7, r1
	movw r2, #256
	movt r2, #0
246:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 246b
	movw r0, #34816
	movt r0, #0
	add r0, r7, r0
	movw r1, #8192
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_add}
	movw r0, #9216
	movt r0, #0
	add r0, r7, r0
	movw r1, #34816
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #9216
	movt r0, #0
	add r0, r7, r0
	movw r1, #34816
	movt r1, #0
	add r1, r7, r1
	movw r2, #65280
	movt r2, #3
	movw r3, #12288
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_make_hint}
	ldr r1, [r7, #904]
	add r1, r1, r0
	str r1, [r7, #904]
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #29504
	movt r2, #0
	add r2, r4, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	movw r0, #35840
	movt r0, #0
	add r0, r7, r0
	movw r1, #9216
	movt r1, #0
	add r1, r7, r1
	movw r2, #256
	movt r2, #0
247:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 247b
	movw r0, #35840
	movt r0, #0
	add r0, r7, r0
	movw r1, #8192
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_add}
	movw r0, #9216
	movt r0, #0
	add r0, r7, r0
	movw r1, #35840
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #9216
	movt r0, #0
	add r0, r7, r0
	movw r1, #35840
	movt r1, #0
	add r1, r7, r1
	movw r2, #65280
	movt r2, #3
	movw r3, #13312
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_make_hint}
	ldr r1, [r7, #904]
	add r1, r1, r0
	str r1, [r7, #904]
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #37696
	movt r2, #0
	add r2, r4, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	movw r0, #36864
	movt r0, #0
	add r0, r7, r0
	movw r1, #9216
	movt r1, #0
	add r1, r7, r1
	movw r2, #256
	movt r2, #0
248:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 248b
	movw r0, #36864
	movt r0, #0
	add r0, r7, r0
	movw r1, #8192
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_add}
	movw r0, #9216
	movt r0, #0
	add r0, r7, r0
	movw r1, #36864
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #9216
	movt r0, #0
	add r0, r7, r0
	movw r1, #36864
	movt r1, #0
	add r1, r7, r1
	movw r2, #65280
	movt r2, #3
	movw r3, #14336
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_make_hint}
	ldr r1, [r7, #904]
	add r1, r1, r0
	str r1, [r7, #904]
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #45888
	movt r2, #0
	add r2, r4, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	movw r0, #37888
	movt r0, #0
	add r0, r7, r0
	movw r1, #9216
	movt r1, #0
	add r1, r7, r1
	movw r2, #256
	movt r2, #0
249:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 249b
	movw r0, #37888
	movt r0, #0
	add r0, r7, r0
	movw r1, #8192
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_add}
	movw r0, #9216
	movt r0, #0
	add r0, r7, r0
	movw r1, #37888
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #9216
	movt r0, #0
	add r0, r7, r0
	movw r1, #37888
	movt r1, #0
	add r1, r7, r1
	movw r2, #65280
	movt r2, #3
	movw r3, #15360
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_make_hint}
	ldr r1, [r7, #904]
	add r1, r1, r0
	str r1, [r7, #904]
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #54080
	movt r2, #0
	add r2, r4, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	movw r0, #38912
	movt r0, #0
	add r0, r7, r0
	movw r1, #9216
	movt r1, #0
	add r1, r7, r1
	movw r2, #256
	movt r2, #0
250:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 250b
	movw r0, #38912
	movt r0, #0
	add r0, r7, r0
	movw r1, #8192
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_add}
	movw r0, #9216
	movt r0, #0
	add r0, r7, r0
	movw r1, #38912
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #9216
	movt r0, #0
	add r0, r7, r0
	movw r1, #38912
	movt r1, #0
	add r1, r7, r1
	movw r2, #65280
	movt r2, #3
	movw r3, #16384
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_make_hint}
	ldr r1, [r7, #904]
	add r1, r1, r0
	str r1, [r7, #904]
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r7, r1
	movw r2, #62272
	movt r2, #0
	add r2, r4, r2
	bl {vg_mldsa_multiply_ntt}
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_inv_ntt}
	movw r0, #8192
	movt r0, #0
	add r0, r7, r0
	movw r1, #65280
	movt r1, #3
	bl {vg_mldsa_norm_lt}
	and r11, r11, r0
	movw r0, #39936
	movt r0, #0
	add r0, r7, r0
	movw r1, #9216
	movt r1, #0
	add r1, r7, r1
	movw r2, #256
	movt r2, #0
251:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 251b
	movw r0, #39936
	movt r0, #0
	add r0, r7, r0
	movw r1, #8192
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_add}
	movw r0, #9216
	movt r0, #0
	add r0, r7, r0
	movw r1, #39936
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_sub}
	movw r0, #9216
	movt r0, #0
	add r0, r7, r0
	movw r1, #39936
	movt r1, #0
	add r1, r7, r1
	movw r2, #65280
	movt r2, #3
	movw r3, #17408
	movt r3, #0
	add r3, r7, r3
	bl {vg_mldsa_make_hint}
	ldr r1, [r7, #904]
	add r1, r1, r0
	str r1, [r7, #904]
	ldr r0, [r7, #904]
	sub r0, r0, #76
	lsr r0, r0, #31
	and r11, r11, r0
243:
226:
	cmp r11, #0
	bne 252f
	ldr r0, [r7, #896]
	add r0, r0, #7
	str r0, [r7, #896]
	b 253f
252:
	movw r0, #1
	movt r0, #0
	str r0, [r7, #888]
253:
211:
	ldr r0, [r7, #888]
	subs r0, r0, #1
	str r0, [r7, #888]
	bne 22b
	cmp r11, #0
	bne 254f
	b 255f
254:
	movw r0, #1040
	movt r0, #0
	add r0, r7, r0
	movw r1, #0
	movt r1, #0
	add r1, r8, r1
	movw r2, #16
	movt r2, #0
256:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 256b
	movw r0, #18432
	movt r0, #0
	add r0, r7, r0
	movw r1, #65535
	movt r1, #7
	movw r2, #0
	movt r2, #8
	movw r3, #64
	movt r3, #0
	add r3, r8, r3
	movw r12, #640
	movt r12, #0
	push {r12, lr}
	bl {vg_mldsa_bit_pack}
	ldr r12, [sp], #8
	movw r0, #19456
	movt r0, #0
	add r0, r7, r0
	movw r1, #65535
	movt r1, #7
	movw r2, #0
	movt r2, #8
	movw r3, #704
	movt r3, #0
	add r3, r8, r3
	movw r12, #640
	movt r12, #0
	push {r12, lr}
	bl {vg_mldsa_bit_pack}
	ldr r12, [sp], #8
	movw r0, #20480
	movt r0, #0
	add r0, r7, r0
	movw r1, #65535
	movt r1, #7
	movw r2, #0
	movt r2, #8
	movw r3, #1344
	movt r3, #0
	add r3, r8, r3
	movw r12, #640
	movt r12, #0
	push {r12, lr}
	bl {vg_mldsa_bit_pack}
	ldr r12, [sp], #8
	movw r0, #21504
	movt r0, #0
	add r0, r7, r0
	movw r1, #65535
	movt r1, #7
	movw r2, #0
	movt r2, #8
	movw r3, #1984
	movt r3, #0
	add r3, r8, r3
	movw r12, #640
	movt r12, #0
	push {r12, lr}
	bl {vg_mldsa_bit_pack}
	ldr r12, [sp], #8
	movw r0, #22528
	movt r0, #0
	add r0, r7, r0
	movw r1, #65535
	movt r1, #7
	movw r2, #0
	movt r2, #8
	movw r3, #2624
	movt r3, #0
	add r3, r8, r3
	movw r12, #640
	movt r12, #0
	push {r12, lr}
	bl {vg_mldsa_bit_pack}
	ldr r12, [sp], #8
	movw r0, #23552
	movt r0, #0
	add r0, r7, r0
	movw r1, #65535
	movt r1, #7
	movw r2, #0
	movt r2, #8
	movw r3, #3264
	movt r3, #0
	add r3, r8, r3
	movw r12, #640
	movt r12, #0
	push {r12, lr}
	bl {vg_mldsa_bit_pack}
	ldr r12, [sp], #8
	movw r0, #24576
	movt r0, #0
	add r0, r7, r0
	movw r1, #65535
	movt r1, #7
	movw r2, #0
	movt r2, #8
	movw r3, #3904
	movt r3, #0
	add r3, r8, r3
	movw r12, #640
	movt r12, #0
	push {r12, lr}
	bl {vg_mldsa_bit_pack}
	ldr r12, [sp], #8
	movw r0, #10240
	movt r0, #0
	add r0, r7, r0
	movw r1, #2048
	movt r1, #0
	movw r2, #75
	movt r2, #0
	movw r3, #4544
	movt r3, #0
	add r3, r8, r3
	movw r12, #83
	movt r12, #0
	push {r12, lr}
	bl {vg_mldsa_hint_bit_pack}
	ldr r12, [sp], #8
255:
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
