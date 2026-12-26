// The functions of `src/internal/vg_mldsa65_prepare_signing_key_matrix_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_prepare_signing_key_matrix_core:
	push {r4, r7, r8, lr}
	mov r4, r0
	mov r8, r1
	mov r7, r2
	movw r0, #0
	movt r0, #0
	add r0, r4, r0
	movw r1, #0
	movt r1, #0
	add r1, r8, r1
	movw r2, #1008
	movt r2, #0
20:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 20b
	movw r0, #0
	movt r0, #0
	add r0, r4, r0
	movw r1, #912
	movt r1, #0
	add r1, r7, r1
	movw r2, #8
	movt r2, #0
21:
	ldr r3, [r0, #0]
	str r3, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r2, r2, #1
	bne 21b
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	mov r0, #1
	str r0, [r1, #0]
	mov r0, #0
	str r0, [r1, #4]
	movw r0, #1536
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #4096
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #4096
	movt r0, #0
	add r0, r8, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	mov r0, #0
	strb r0, [r7, #944]
	mov r0, #0
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #5120
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #1
	strb r0, [r7, #944]
	mov r0, #0
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #6144
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #2
	strb r0, [r7, #944]
	mov r0, #0
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #7168
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #3
	strb r0, [r7, #944]
	mov r0, #0
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #8192
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #4
	strb r0, [r7, #944]
	mov r0, #0
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #9216
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	movw r0, #1952
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #10240
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #10240
	movt r0, #0
	add r0, r8, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	mov r0, #0
	strb r0, [r7, #944]
	mov r0, #1
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #11264
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #1
	strb r0, [r7, #944]
	mov r0, #1
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #12288
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #2
	strb r0, [r7, #944]
	mov r0, #1
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #13312
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #3
	strb r0, [r7, #944]
	mov r0, #1
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #14336
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #4
	strb r0, [r7, #944]
	mov r0, #1
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #15360
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	movw r0, #2368
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #16384
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #16384
	movt r0, #0
	add r0, r8, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	mov r0, #0
	strb r0, [r7, #944]
	mov r0, #2
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #17408
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #1
	strb r0, [r7, #944]
	mov r0, #2
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #18432
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #2
	strb r0, [r7, #944]
	mov r0, #2
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #19456
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #3
	strb r0, [r7, #944]
	mov r0, #2
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #20480
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #4
	strb r0, [r7, #944]
	mov r0, #2
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #21504
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	movw r0, #2784
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #22528
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #22528
	movt r0, #0
	add r0, r8, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	mov r0, #0
	strb r0, [r7, #944]
	mov r0, #3
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #23552
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #1
	strb r0, [r7, #944]
	mov r0, #3
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #24576
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #2
	strb r0, [r7, #944]
	mov r0, #3
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #25600
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #3
	strb r0, [r7, #944]
	mov r0, #3
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #26624
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #4
	strb r0, [r7, #944]
	mov r0, #3
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #27648
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	movw r0, #3200
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #28672
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #28672
	movt r0, #0
	add r0, r8, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	mov r0, #0
	strb r0, [r7, #944]
	mov r0, #4
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #29696
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #1
	strb r0, [r7, #944]
	mov r0, #4
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #30720
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #2
	strb r0, [r7, #944]
	mov r0, #4
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #31744
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #3
	strb r0, [r7, #944]
	mov r0, #4
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #32768
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #4
	strb r0, [r7, #944]
	mov r0, #4
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #33792
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	movw r0, #3616
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #34816
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #34816
	movt r0, #0
	add r0, r8, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	mov r0, #0
	strb r0, [r7, #944]
	mov r0, #5
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #35840
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #1
	strb r0, [r7, #944]
	mov r0, #5
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #36864
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #2
	strb r0, [r7, #944]
	mov r0, #5
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #37888
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #3
	strb r0, [r7, #944]
	mov r0, #5
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #38912
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #4
	strb r0, [r7, #944]
	mov r0, #5
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #39936
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4032
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	ldr r7, [sp, #4]
	ldr r8, [sp, #8]
	ldr lr, [sp, #12]
	ldr r4, [sp], #16
	bx lr
	.p2align 6
