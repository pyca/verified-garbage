// The functions of `src/internal/vg_mldsa87_prepare_signing_key_matrix_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_prepare_signing_key_matrix_core:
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
	movw r2, #1224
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
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	mov r0, #1
	str r0, [r1, #0]
	mov r0, #0
	str r0, [r1, #4]
	movw r0, #1568
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #4928
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #4928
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
	movw r1, #5952
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #6976
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #8000
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #9024
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #10048
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #5
	strb r0, [r7, #944]
	mov r0, #0
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #11072
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #6
	strb r0, [r7, #944]
	mov r0, #0
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #12096
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	movw r0, #1984
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #13120
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #13120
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
	movw r1, #14144
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #15168
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #16192
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #17216
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #18240
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #5
	strb r0, [r7, #944]
	mov r0, #1
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #19264
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #6
	strb r0, [r7, #944]
	mov r0, #1
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #20288
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	movw r0, #2400
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #21312
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #21312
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
	movw r1, #22336
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #23360
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #24384
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #25408
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #26432
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #5
	strb r0, [r7, #944]
	mov r0, #2
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #27456
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #6
	strb r0, [r7, #944]
	mov r0, #2
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #28480
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	movw r0, #2816
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #29504
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #29504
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
	movw r1, #30528
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #31552
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #32576
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #33600
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #34624
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #5
	strb r0, [r7, #944]
	mov r0, #3
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #35648
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #6
	strb r0, [r7, #944]
	mov r0, #3
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #36672
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	movw r0, #3232
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #37696
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #37696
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
	movw r1, #38720
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #39744
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #40768
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #41792
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #42816
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #5
	strb r0, [r7, #944]
	mov r0, #4
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #43840
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #6
	strb r0, [r7, #944]
	mov r0, #4
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #44864
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	movw r0, #3648
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #45888
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #45888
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
	movw r1, #46912
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #47936
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #48960
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #49984
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
	movw r1, #51008
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #5
	strb r0, [r7, #944]
	mov r0, #5
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #52032
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #6
	strb r0, [r7, #944]
	mov r0, #5
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #53056
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	movw r0, #4064
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #54080
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #54080
	movt r0, #0
	add r0, r8, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	mov r0, #0
	strb r0, [r7, #944]
	mov r0, #6
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #55104
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #1
	strb r0, [r7, #944]
	mov r0, #6
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #56128
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #2
	strb r0, [r7, #944]
	mov r0, #6
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #57152
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #3
	strb r0, [r7, #944]
	mov r0, #6
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #58176
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #4
	strb r0, [r7, #944]
	mov r0, #6
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #59200
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #5
	strb r0, [r7, #944]
	mov r0, #6
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #60224
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #6
	strb r0, [r7, #944]
	mov r0, #6
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #61248
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	movw r0, #4480
	movt r0, #0
	add r0, r4, r0
	movw r1, #416
	movt r1, #0
	movw r2, #4095
	movt r2, #0
	movw r3, #4096
	movt r3, #0
	movw r12, #62272
	movt r12, #0
	add r12, r8, r12
	push {r12, lr}
	bl {vg_mldsa_bit_unpack}
	ldr r12, [sp], #8
	movw r0, #62272
	movt r0, #0
	add r0, r8, r0
	movw r1, #3072
	movt r1, #0
	add r1, r7, r1
	bl {vg_mldsa_ntt}
	mov r0, #0
	strb r0, [r7, #944]
	mov r0, #7
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #63296
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #1
	strb r0, [r7, #944]
	mov r0, #7
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #64320
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #2
	strb r0, [r7, #944]
	mov r0, #7
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #65344
	movt r1, #0
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #3
	strb r0, [r7, #944]
	mov r0, #7
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #832
	movt r1, #1
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #4
	strb r0, [r7, #944]
	mov r0, #7
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #1856
	movt r1, #1
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #5
	strb r0, [r7, #944]
	mov r0, #7
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #2880
	movt r1, #1
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
	movt r1, #0
	add r1, r8, r1
	ldr r2, [r1, #0]
	and r2, r2, r0
	str r2, [r1, #0]
	mov r0, #6
	strb r0, [r7, #944]
	mov r0, #7
	strb r0, [r7, #945]
	movw r0, #912
	movt r0, #0
	add r0, r7, r0
	movw r1, #3904
	movt r1, #1
	add r1, r8, r1
	movw r2, #3072
	movt r2, #0
	add r2, r7, r2
	bl {vg_mldsa_rej_ntt_poly}
	movw r1, #4896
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
