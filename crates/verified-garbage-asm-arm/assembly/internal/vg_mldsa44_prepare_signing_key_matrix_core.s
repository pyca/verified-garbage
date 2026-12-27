// The functions of `src/internal/vg_mldsa44_prepare_signing_key_matrix_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa44_prepare_signing_key_matrix_core:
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
	movw r2, #640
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
	movw r1, #2560
	movt r1, #0
	add r1, r8, r1
	mov r0, #1
	str r0, [r1, #0]
	mov r0, #0
	str r0, [r1, #4]
	movw r0, #896
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #2624
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #2624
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
	movw r1, #3648
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #2560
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
	movw r1, #4672
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #2560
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
	movw r1, #5696
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #2560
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
	movw r1, #6720
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #2560
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	movw r0, #1312
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #7744
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #7744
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
	movw r1, #8768
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #2560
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
	movw r1, #9792
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #2560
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
	movw r1, #10816
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #2560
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
	movw r1, #11840
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #2560
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	movw r0, #1728
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #12864
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #12864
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
	movw r1, #13888
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #2560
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
	movw r1, #14912
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #2560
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
	movw r1, #15936
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #2560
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
	movw r1, #16960
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #2560
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	movw r0, #2144
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #17984
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #17984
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
	movw r1, #19008
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #2560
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
	movw r1, #20032
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #2560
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
	movw r1, #21056
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #2560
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
	movw r1, #22080
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #2560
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
