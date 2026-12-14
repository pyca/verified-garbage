// The functions of `src/rsa_pkcs1_sig.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_verify_precomputed:
	.option push
	.option arch, +m, +c
	addi t0, sp, 0
	ld t0, 0(t0)
	sub t0, t0, a1
	bnez t0, 20f
	addi sp, sp, -2032
	addi sp, sp, -96
	addi t0, sp, 0
	sd s1, 16(t0)
	sd s2, 24(t0)
	sd s3, 32(t0)
	sd s4, 40(t0)
	sd ra, 48(t0)
	addi s1, a1, 0
	slli s2, a4, 32
	srli s2, s2, 32
	addi s3, a5, 0
	addi s4, a6, 0
	addi a4, a2, 0
	addi a5, a3, 0
	addi a6, a7, 0
	addi a7, a1, 0
	addi t6, sp, 2032
	addi t6, t6, 96
	ld t1, 8(t6)
	sd t1, 0(t0)
	ld t1, 16(t6)
	sd t1, 8(t0)
	ld a2, 24(t6)
	ld a3, 32(t6)
	addi a0, t0, 72
	addi a1, s1, 0
	call {vg_rsa_public_precomputed_checked}
	addi t0, sp, 0
	sd a0, 56(t0)
	addi a1, t0, 1096
	addi a2, s1, 0
	addi a3, s2, 0
	addi a4, s3, 0
	addi a5, s4, 0
	call {vg_rsa_pkcs1_encode}
	beqz a0, 22f
	addi t0, sp, 0
	addi a1, t0, 72
	addi a2, t0, 1096
	addi a3, s1, 0
	addi t4, zero, 0
24:
	lbu t0, 0(a1)
	lbu t1, 0(a2)
	xor t0, t0, t1
	or t4, t4, t0
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 24b
	addi a0, t4, -1
	srli a0, a0, 63
	j 23f
22:
	addi a0, zero, 0
23:
	addi t0, sp, 0
	ld a1, 56(t0)
	and a0, a0, a1
	addi t0, sp, 0
	ld s1, 16(t0)
	ld s2, 24(t0)
	ld s3, 32(t0)
	ld s4, 40(t0)
	ld ra, 48(t0)
	addi sp, sp, 96
	addi sp, sp, 2032
	j 21f
20:
	addi a0, zero, 0
21:
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	addi t1, sp, 0
	addi t2, zero, 32
25:
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	addi t1, t1, 64
	addi t2, t2, -1
	bnez t2, 25b
	addi sp, sp, -80
	addi t1, sp, 0
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	sd t0, 64(t1)
	sd t0, 72(t1)
	addi sp, sp, 80
	addi sp, sp, 16
	addi sp, sp, 2032
	addiw a0, a0, 0
	addi a1, zero, 0
	addi a2, zero, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	addi a7, zero, 0
	addi t0, zero, 0
	addi t1, zero, 0
	addi t2, zero, 0
	addi t3, zero, 0
	addi t4, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	ret
	.p2align 6
	.option pop

vg_rsa_pkcs1_recover_precomputed:
	.option push
	.option arch, +m, +c
	addi t0, sp, 0
	ld t0, 0(t0)
	sub t0, t0, a3
	bnez t0, 20f
	addi sp, sp, -2032
	addi sp, sp, -96
	addi t0, sp, 0
	sd s1, 16(t0)
	sd s2, 24(t0)
	sd s3, 32(t0)
	sd s4, 40(t0)
	sd ra, 48(t0)
	addi s1, a0, 0
	addi s2, a1, 0
	addi s3, a3, 0
	slli s4, a6, 32
	srli s4, s4, 32
	addi a6, a7, 0
	addi a7, a3, 0
	addi t6, sp, 2032
	addi t6, t6, 96
	ld t1, 8(t6)
	sd t1, 0(t0)
	ld t1, 16(t6)
	sd t1, 8(t0)
	ld a2, 24(t6)
	ld a3, 32(t6)
	addi a0, t0, 72
	addi a1, s3, 0
	call {vg_rsa_public_precomputed_checked}
	addi t0, sp, 0
	sd a0, 56(t0)
	addi a1, t0, 1096
	addi a2, s3, 0
	addi a3, s4, 0
	addi a5, s2, 0
	addi a4, t0, 72
	add a4, a4, s3
	sub a4, a4, s2
	call {vg_rsa_pkcs1_encode}
	beqz a0, 22f
	addi t0, sp, 0
	addi a1, t0, 72
	addi a2, t0, 1096
	addi a3, s3, 0
	addi t4, zero, 0
24:
	lbu t0, 0(a1)
	lbu t1, 0(a2)
	xor t0, t0, t1
	or t4, t4, t0
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 24b
	addi a1, t4, -1
	srli a1, a1, 63
	addi t0, sp, 0
	ld a2, 56(t0)
	slli a2, a2, 32
	srli a2, a2, 32
	addi a3, zero, 0
	sub a2, a3, a2
	srli a2, a2, 63
	and a1, a1, a2
	sub a1, a3, a1
	sd a1, 64(t0)
	addi a1, s1, 0
	addi a5, s2, 0
	addi a4, t0, 72
	add a4, a4, s3
	sub a4, a4, s2
25:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 25b
	addi t0, sp, 0
	ld a3, 64(t0)
	addi a1, s1, 0
	addi a5, s2, 0
26:
	lbu t1, 0(a1)
	and t1, t1, a3
	sb t1, 0(a1)
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 26b
	addi a0, zero, 1
	and a0, a0, a3
	j 23f
22:
	addi a1, s1, 0
	addi t5, s2, 0
	addi t0, zero, 0
27:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 27b
	addi a0, zero, 0
23:
	addi t0, sp, 0
	ld s1, 16(t0)
	ld s2, 24(t0)
	ld s3, 32(t0)
	ld s4, 40(t0)
	ld ra, 48(t0)
	addi sp, sp, 96
	addi sp, sp, 2032
	j 21f
20:
	addi t5, a1, 0
	addi a1, a0, 0
	addi t0, zero, 0
28:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 28b
	addi a0, zero, 0
21:
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	addi t1, sp, 0
	addi t2, zero, 32
29:
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	addi t1, t1, 64
	addi t2, t2, -1
	bnez t2, 29b
	addi sp, sp, -80
	addi t1, sp, 0
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	sd t0, 64(t1)
	sd t0, 72(t1)
	addi sp, sp, 80
	addi sp, sp, 16
	addi sp, sp, 2032
	addiw a0, a0, 0
	addi a1, zero, 0
	addi a2, zero, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	addi a7, zero, 0
	addi t0, zero, 0
	addi t1, zero, 0
	addi t2, zero, 0
	addi t3, zero, 0
	addi t4, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	ret
	.p2align 6
	.option pop

vg_rsa_pkcs1_sign_precomputed:
	.option push
	.option arch, +m, +c
	addi sp, sp, -1184
	addi t0, sp, 0
	sd s1, 112(t0)
	sd s2, 120(t0)
	sd s3, 128(t0)
	sd s4, 136(t0)
	sd s5, 144(t0)
	sd ra, 152(t0)
	addi s1, a0, 0
	addi s2, a2, 0
	addi s3, a3, 0
	addi s4, a4, 0
	addi s5, a5, 0
	addi t6, sp, 1184
	addi a1, t0, 160
	addi a2, s3, 0
	slli a3, a6, 32
	srli a3, a3, 32
	addi a4, a7, 0
	ld a5, 0(t6)
	call {vg_rsa_pkcs1_encode}
	beqz a0, 20f
	addi t0, sp, 0
	addi t6, sp, 1184
	ld t1, 8(t6)
	sd t1, 0(t0)
	ld t1, 16(t6)
	sd t1, 8(t0)
	ld t1, 24(t6)
	sd t1, 16(t0)
	ld t1, 32(t6)
	sd t1, 24(t0)
	ld t1, 40(t6)
	sd t1, 32(t0)
	ld t1, 48(t6)
	sd t1, 40(t0)
	ld t1, 56(t6)
	sd t1, 48(t0)
	ld t1, 64(t6)
	sd t1, 56(t0)
	ld t1, 72(t6)
	sd t1, 64(t0)
	ld t1, 80(t6)
	sd t1, 72(t0)
	ld t1, 88(t6)
	sd t1, 80(t0)
	ld t1, 96(t6)
	sd t1, 88(t0)
	ld t1, 104(t6)
	sd t1, 96(t0)
	ld t1, 112(t6)
	sd t1, 104(t0)
	addi a0, s1, 0
	addi a1, s3, 0
	addi a2, s2, 0
	addi a3, s3, 0
	addi a4, s4, 0
	addi a5, s5, 0
	addi a6, t0, 160
	addi a7, s3, 0
	call {vg_rsa_private_checked_precomputed}
	addi t0, sp, 0
	addi a1, t0, 160
	addi t5, s3, 0
	addi t0, zero, 0
22:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 22b
	j 21f
20:
	addi a1, s1, 0
	addi t5, s3, 0
	addi t0, zero, 0
23:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 23b
21:
	addi t0, sp, 0
	ld s1, 112(t0)
	ld s2, 120(t0)
	ld s3, 128(t0)
	ld s4, 136(t0)
	ld s5, 144(t0)
	ld ra, 152(t0)
	addi sp, sp, 1184
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	addi t1, sp, 0
	addi t2, zero, 32
24:
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	addi t1, t1, 64
	addi t2, t2, -1
	bnez t2, 24b
	addi sp, sp, -2032
	addi sp, sp, -16
	addi t1, sp, 0
	addi t2, zero, 32
25:
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	addi t1, t1, 64
	addi t2, t2, -1
	bnez t2, 25b
	addi sp, sp, -336
	addi t1, sp, 0
	addi t2, zero, 5
26:
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	addi t1, t1, 64
	addi t2, t2, -1
	bnez t2, 26b
	sd t0, 0(t1)
	sd t0, 8(t1)
	addi sp, sp, 336
	addi sp, sp, 16
	addi sp, sp, 2032
	addi sp, sp, 16
	addi sp, sp, 2032
	addiw a0, a0, 0
	addi a1, zero, 0
	addi a2, zero, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	addi a7, zero, 0
	addi t0, zero, 0
	addi t1, zero, 0
	addi t2, zero, 0
	addi t3, zero, 0
	addi t4, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	ret
	.p2align 6
	.option pop
