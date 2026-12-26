// The functions of `src/sm4_cfb.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_cfb128_encrypt:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -2032
	addi sp, sp, -1216
	ld zero, 0(sp)
	addi t0, sp, 0
	sd s1, 0(t0)
	sd s2, 8(t0)
	sd s3, 16(t0)
	sd s4, 24(t0)
	addi s4, t0, 0
	addi s1, a1, 0
	addi s2, a1, 0
	addi s3, a3, 0
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	lbu t0, 8(s2)
	lbu t2, 9(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 40(s4)
	lbu t0, 12(s2)
	lbu t2, 13(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 44(s4)
	addi s2, a2, 0
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_prepare_encrypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	andi t0, s2, 3
	beqz t0, 20f
	beqz s3, 22f
23:
	lwu t0, 32(s4)
	sw t0, 824(s4)
	lwu t0, 36(s4)
	sw t0, 828(s4)
	lwu t0, 40(s4)
	sw t0, 832(s4)
	lwu t0, 44(s4)
	sw t0, 836(s4)
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_crypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 824(s4)
	xor t0, t0, t1
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 828(s4)
	xor t0, t0, t1
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	lbu t0, 8(s2)
	lbu t2, 9(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 832(s4)
	xor t0, t0, t1
	sb t0, 8(s2)
	srli t2, t0, 8
	sb t2, 9(s2)
	srli t2, t0, 16
	sb t2, 10(s2)
	srli t2, t0, 24
	sb t2, 11(s2)
	lbu t0, 12(s2)
	lbu t2, 13(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 836(s4)
	xor t0, t0, t1
	sb t0, 12(s2)
	srli t2, t0, 8
	sb t2, 13(s2)
	srli t2, t0, 16
	sb t2, 14(s2)
	srli t2, t0, 24
	sb t2, 15(s2)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	lbu t0, 8(s2)
	lbu t2, 9(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 40(s4)
	lbu t0, 12(s2)
	lbu t2, 13(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 44(s4)
	addi s2, s2, 16
	addi s3, s3, -1
	bnez s3, 23b
22:
	j 21f
20:
	beqz s3, 24f
25:
	lwu t0, 32(s4)
	sw t0, 824(s4)
	lwu t0, 36(s4)
	sw t0, 828(s4)
	lwu t0, 40(s4)
	sw t0, 832(s4)
	lwu t0, 44(s4)
	sw t0, 836(s4)
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_crypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	lwu t0, 0(s2)
	lwu t1, 824(s4)
	xor t0, t0, t1
	sw t0, 0(s2)
	lwu t0, 4(s2)
	lwu t1, 828(s4)
	xor t0, t0, t1
	sw t0, 4(s2)
	lwu t0, 8(s2)
	lwu t1, 832(s4)
	xor t0, t0, t1
	sw t0, 8(s2)
	lwu t0, 12(s2)
	lwu t1, 836(s4)
	xor t0, t0, t1
	sw t0, 12(s2)
	lwu t0, 0(s2)
	sw t0, 32(s4)
	lwu t0, 4(s2)
	sw t0, 36(s4)
	lwu t0, 8(s2)
	sw t0, 40(s4)
	lwu t0, 12(s2)
	sw t0, 44(s4)
	addi s2, s2, 16
	addi s3, s3, -1
	bnez s3, 25b
24:
21:
	addi s2, s1, 0
	lwu t0, 32(s4)
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lwu t0, 36(s4)
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	lwu t0, 40(s4)
	sb t0, 8(s2)
	srli t2, t0, 8
	sb t2, 9(s2)
	srli t2, t0, 16
	sb t2, 10(s2)
	srli t2, t0, 24
	sb t2, 11(s2)
	lwu t0, 44(s4)
	sb t0, 12(s2)
	srli t2, t0, 8
	sb t2, 13(s2)
	srli t2, t0, 16
	sb t2, 14(s2)
	srli t2, t0, 24
	sb t2, 15(s2)
	addi t3, s4, 0
	ld s1, 0(t3)
	ld s2, 8(t3)
	ld s3, 16(t3)
	ld s4, 24(t3)
	addi t0, zero, 0
	addi t1, t3, 0
	addi t2, zero, 406
26:
	sd t0, 0(t1)
	addi t1, t1, 8
	addi t2, t2, -1
	bnez t2, 26b
	addi sp, sp, 1216
	addi sp, sp, 2032
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
27:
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
	bnez t2, 27b
	addi sp, sp, -1200
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 18
28:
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
	bnez t2, 28b
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	addi sp, sp, 1200
	addi sp, sp, 16
	addi sp, sp, 2032
	addi a0, zero, 0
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
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop

vg_sm4_cfb128_decrypt:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -2032
	addi sp, sp, -1216
	ld zero, 0(sp)
	addi t0, sp, 0
	sd s1, 0(t0)
	sd s2, 8(t0)
	sd s3, 16(t0)
	sd s4, 24(t0)
	addi s4, t0, 0
	addi s1, a1, 0
	addi s2, a1, 0
	addi s3, a3, 0
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	lbu t0, 8(s2)
	lbu t2, 9(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 40(s4)
	lbu t0, 12(s2)
	lbu t2, 13(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 44(s4)
	addi s2, a2, 0
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_prepare_encrypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	andi t0, s2, 3
	beqz t0, 20f
	srli t0, s3, 4
	beqz t0, 22f
23:
	addi t3, s4, 824
	addi t4, s2, 0
	addi t5, zero, 16
24:
	lwu t0, 32(s4)
	sw t0, 0(t3)
	lwu t0, 36(s4)
	sw t0, 4(t3)
	lwu t0, 40(s4)
	sw t0, 8(t3)
	lwu t0, 44(s4)
	sw t0, 12(t3)
	lbu t0, 0(t4)
	lbu t2, 1(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(t4)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(t4)
	lbu t2, 5(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(t4)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	lbu t0, 8(t4)
	lbu t2, 9(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(t4)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 40(s4)
	lbu t0, 12(t4)
	lbu t2, 13(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(t4)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 44(s4)
	addi t3, t3, 16
	addi t4, t4, 16
	addi t5, t5, -1
	bnez t5, 24b
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_crypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	addi t3, s4, 824
	addi t4, s2, 0
	addi t5, zero, 16
25:
	lbu t0, 0(t4)
	lbu t2, 1(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(t4)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 0(t3)
	xor t0, t0, t1
	sb t0, 0(t4)
	srli t2, t0, 8
	sb t2, 1(t4)
	srli t2, t0, 16
	sb t2, 2(t4)
	srli t2, t0, 24
	sb t2, 3(t4)
	lbu t0, 4(t4)
	lbu t2, 5(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(t4)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 4(t3)
	xor t0, t0, t1
	sb t0, 4(t4)
	srli t2, t0, 8
	sb t2, 5(t4)
	srli t2, t0, 16
	sb t2, 6(t4)
	srli t2, t0, 24
	sb t2, 7(t4)
	lbu t0, 8(t4)
	lbu t2, 9(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(t4)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 8(t3)
	xor t0, t0, t1
	sb t0, 8(t4)
	srli t2, t0, 8
	sb t2, 9(t4)
	srli t2, t0, 16
	sb t2, 10(t4)
	srli t2, t0, 24
	sb t2, 11(t4)
	lbu t0, 12(t4)
	lbu t2, 13(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(t4)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 12(t3)
	xor t0, t0, t1
	sb t0, 12(t4)
	srli t2, t0, 8
	sb t2, 13(t4)
	srli t2, t0, 16
	sb t2, 14(t4)
	srli t2, t0, 24
	sb t2, 15(t4)
	addi t3, t3, 16
	addi t4, t4, 16
	addi t5, t5, -1
	bnez t5, 25b
	addi s2, s2, 256
	addi s3, s3, -16
	srli t0, s3, 4
	bnez t0, 23b
22:
	srli t0, s3, 3
	beqz t0, 26f
27:
	addi t3, s4, 824
	addi t4, s2, 0
	addi t5, zero, 8
28:
	lwu t0, 32(s4)
	sw t0, 0(t3)
	lwu t0, 36(s4)
	sw t0, 4(t3)
	lwu t0, 40(s4)
	sw t0, 8(t3)
	lwu t0, 44(s4)
	sw t0, 12(t3)
	lbu t0, 0(t4)
	lbu t2, 1(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(t4)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(t4)
	lbu t2, 5(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(t4)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	lbu t0, 8(t4)
	lbu t2, 9(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(t4)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 40(s4)
	lbu t0, 12(t4)
	lbu t2, 13(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(t4)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 44(s4)
	addi t3, t3, 16
	addi t4, t4, 16
	addi t5, t5, -1
	bnez t5, 28b
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_crypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	addi t3, s4, 824
	addi t4, s2, 0
	addi t5, zero, 8
29:
	lbu t0, 0(t4)
	lbu t2, 1(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(t4)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 0(t3)
	xor t0, t0, t1
	sb t0, 0(t4)
	srli t2, t0, 8
	sb t2, 1(t4)
	srli t2, t0, 16
	sb t2, 2(t4)
	srli t2, t0, 24
	sb t2, 3(t4)
	lbu t0, 4(t4)
	lbu t2, 5(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(t4)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 4(t3)
	xor t0, t0, t1
	sb t0, 4(t4)
	srli t2, t0, 8
	sb t2, 5(t4)
	srli t2, t0, 16
	sb t2, 6(t4)
	srli t2, t0, 24
	sb t2, 7(t4)
	lbu t0, 8(t4)
	lbu t2, 9(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(t4)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 8(t3)
	xor t0, t0, t1
	sb t0, 8(t4)
	srli t2, t0, 8
	sb t2, 9(t4)
	srli t2, t0, 16
	sb t2, 10(t4)
	srli t2, t0, 24
	sb t2, 11(t4)
	lbu t0, 12(t4)
	lbu t2, 13(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(t4)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 12(t3)
	xor t0, t0, t1
	sb t0, 12(t4)
	srli t2, t0, 8
	sb t2, 13(t4)
	srli t2, t0, 16
	sb t2, 14(t4)
	srli t2, t0, 24
	sb t2, 15(t4)
	addi t3, t3, 16
	addi t4, t4, 16
	addi t5, t5, -1
	bnez t5, 29b
	addi s2, s2, 128
	addi s3, s3, -8
	srli t0, s3, 3
	bnez t0, 27b
26:
	srli t0, s3, 2
	beqz t0, 210f
211:
	addi t3, s4, 824
	addi t4, s2, 0
	addi t5, zero, 4
212:
	lwu t0, 32(s4)
	sw t0, 0(t3)
	lwu t0, 36(s4)
	sw t0, 4(t3)
	lwu t0, 40(s4)
	sw t0, 8(t3)
	lwu t0, 44(s4)
	sw t0, 12(t3)
	lbu t0, 0(t4)
	lbu t2, 1(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(t4)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(t4)
	lbu t2, 5(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(t4)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	lbu t0, 8(t4)
	lbu t2, 9(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(t4)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 40(s4)
	lbu t0, 12(t4)
	lbu t2, 13(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(t4)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 44(s4)
	addi t3, t3, 16
	addi t4, t4, 16
	addi t5, t5, -1
	bnez t5, 212b
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_crypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	addi t3, s4, 824
	addi t4, s2, 0
	addi t5, zero, 4
213:
	lbu t0, 0(t4)
	lbu t2, 1(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(t4)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 0(t3)
	xor t0, t0, t1
	sb t0, 0(t4)
	srli t2, t0, 8
	sb t2, 1(t4)
	srli t2, t0, 16
	sb t2, 2(t4)
	srli t2, t0, 24
	sb t2, 3(t4)
	lbu t0, 4(t4)
	lbu t2, 5(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(t4)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 4(t3)
	xor t0, t0, t1
	sb t0, 4(t4)
	srli t2, t0, 8
	sb t2, 5(t4)
	srli t2, t0, 16
	sb t2, 6(t4)
	srli t2, t0, 24
	sb t2, 7(t4)
	lbu t0, 8(t4)
	lbu t2, 9(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(t4)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 8(t3)
	xor t0, t0, t1
	sb t0, 8(t4)
	srli t2, t0, 8
	sb t2, 9(t4)
	srli t2, t0, 16
	sb t2, 10(t4)
	srli t2, t0, 24
	sb t2, 11(t4)
	lbu t0, 12(t4)
	lbu t2, 13(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(t4)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 12(t3)
	xor t0, t0, t1
	sb t0, 12(t4)
	srli t2, t0, 8
	sb t2, 13(t4)
	srli t2, t0, 16
	sb t2, 14(t4)
	srli t2, t0, 24
	sb t2, 15(t4)
	addi t3, t3, 16
	addi t4, t4, 16
	addi t5, t5, -1
	bnez t5, 213b
	addi s2, s2, 64
	addi s3, s3, -4
	srli t0, s3, 2
	bnez t0, 211b
210:
	srli t0, s3, 1
	beqz t0, 214f
215:
	addi t3, s4, 824
	addi t4, s2, 0
	addi t5, zero, 2
216:
	lwu t0, 32(s4)
	sw t0, 0(t3)
	lwu t0, 36(s4)
	sw t0, 4(t3)
	lwu t0, 40(s4)
	sw t0, 8(t3)
	lwu t0, 44(s4)
	sw t0, 12(t3)
	lbu t0, 0(t4)
	lbu t2, 1(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(t4)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(t4)
	lbu t2, 5(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(t4)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	lbu t0, 8(t4)
	lbu t2, 9(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(t4)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 40(s4)
	lbu t0, 12(t4)
	lbu t2, 13(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(t4)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 44(s4)
	addi t3, t3, 16
	addi t4, t4, 16
	addi t5, t5, -1
	bnez t5, 216b
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_crypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	addi t3, s4, 824
	addi t4, s2, 0
	addi t5, zero, 2
217:
	lbu t0, 0(t4)
	lbu t2, 1(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(t4)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 0(t3)
	xor t0, t0, t1
	sb t0, 0(t4)
	srli t2, t0, 8
	sb t2, 1(t4)
	srli t2, t0, 16
	sb t2, 2(t4)
	srli t2, t0, 24
	sb t2, 3(t4)
	lbu t0, 4(t4)
	lbu t2, 5(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(t4)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 4(t3)
	xor t0, t0, t1
	sb t0, 4(t4)
	srli t2, t0, 8
	sb t2, 5(t4)
	srli t2, t0, 16
	sb t2, 6(t4)
	srli t2, t0, 24
	sb t2, 7(t4)
	lbu t0, 8(t4)
	lbu t2, 9(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(t4)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 8(t3)
	xor t0, t0, t1
	sb t0, 8(t4)
	srli t2, t0, 8
	sb t2, 9(t4)
	srli t2, t0, 16
	sb t2, 10(t4)
	srli t2, t0, 24
	sb t2, 11(t4)
	lbu t0, 12(t4)
	lbu t2, 13(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(t4)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(t4)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 12(t3)
	xor t0, t0, t1
	sb t0, 12(t4)
	srli t2, t0, 8
	sb t2, 13(t4)
	srli t2, t0, 16
	sb t2, 14(t4)
	srli t2, t0, 24
	sb t2, 15(t4)
	addi t3, t3, 16
	addi t4, t4, 16
	addi t5, t5, -1
	bnez t5, 217b
	addi s2, s2, 32
	addi s3, s3, -2
	srli t0, s3, 1
	bnez t0, 215b
214:
	beqz s3, 218f
219:
	lwu t0, 32(s4)
	sw t0, 824(s4)
	lwu t0, 36(s4)
	sw t0, 828(s4)
	lwu t0, 40(s4)
	sw t0, 832(s4)
	lwu t0, 44(s4)
	sw t0, 836(s4)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	lbu t0, 8(s2)
	lbu t2, 9(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 40(s4)
	lbu t0, 12(s2)
	lbu t2, 13(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 44(s4)
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_crypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 824(s4)
	xor t0, t0, t1
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 828(s4)
	xor t0, t0, t1
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	lbu t0, 8(s2)
	lbu t2, 9(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 832(s4)
	xor t0, t0, t1
	sb t0, 8(s2)
	srli t2, t0, 8
	sb t2, 9(s2)
	srli t2, t0, 16
	sb t2, 10(s2)
	srli t2, t0, 24
	sb t2, 11(s2)
	lbu t0, 12(s2)
	lbu t2, 13(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 836(s4)
	xor t0, t0, t1
	sb t0, 12(s2)
	srli t2, t0, 8
	sb t2, 13(s2)
	srli t2, t0, 16
	sb t2, 14(s2)
	srli t2, t0, 24
	sb t2, 15(s2)
	addi s2, s2, 16
	addi s3, s3, -1
	bnez s3, 219b
218:
	j 21f
20:
	srli t0, s3, 4
	beqz t0, 220f
221:
	addi t3, s4, 824
	addi t4, s2, 0
	addi t5, zero, 16
222:
	lwu t0, 32(s4)
	sw t0, 0(t3)
	lwu t0, 36(s4)
	sw t0, 4(t3)
	lwu t0, 40(s4)
	sw t0, 8(t3)
	lwu t0, 44(s4)
	sw t0, 12(t3)
	lwu t0, 0(t4)
	sw t0, 32(s4)
	lwu t0, 4(t4)
	sw t0, 36(s4)
	lwu t0, 8(t4)
	sw t0, 40(s4)
	lwu t0, 12(t4)
	sw t0, 44(s4)
	addi t3, t3, 16
	addi t4, t4, 16
	addi t5, t5, -1
	bnez t5, 222b
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_crypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	addi t3, s4, 824
	addi t4, s2, 0
	addi t5, zero, 16
223:
	lwu t0, 0(t4)
	lwu t1, 0(t3)
	xor t0, t0, t1
	sw t0, 0(t4)
	lwu t0, 4(t4)
	lwu t1, 4(t3)
	xor t0, t0, t1
	sw t0, 4(t4)
	lwu t0, 8(t4)
	lwu t1, 8(t3)
	xor t0, t0, t1
	sw t0, 8(t4)
	lwu t0, 12(t4)
	lwu t1, 12(t3)
	xor t0, t0, t1
	sw t0, 12(t4)
	addi t3, t3, 16
	addi t4, t4, 16
	addi t5, t5, -1
	bnez t5, 223b
	addi s2, s2, 256
	addi s3, s3, -16
	srli t0, s3, 4
	bnez t0, 221b
220:
	srli t0, s3, 3
	beqz t0, 224f
225:
	addi t3, s4, 824
	addi t4, s2, 0
	addi t5, zero, 8
226:
	lwu t0, 32(s4)
	sw t0, 0(t3)
	lwu t0, 36(s4)
	sw t0, 4(t3)
	lwu t0, 40(s4)
	sw t0, 8(t3)
	lwu t0, 44(s4)
	sw t0, 12(t3)
	lwu t0, 0(t4)
	sw t0, 32(s4)
	lwu t0, 4(t4)
	sw t0, 36(s4)
	lwu t0, 8(t4)
	sw t0, 40(s4)
	lwu t0, 12(t4)
	sw t0, 44(s4)
	addi t3, t3, 16
	addi t4, t4, 16
	addi t5, t5, -1
	bnez t5, 226b
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_crypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	addi t3, s4, 824
	addi t4, s2, 0
	addi t5, zero, 8
227:
	lwu t0, 0(t4)
	lwu t1, 0(t3)
	xor t0, t0, t1
	sw t0, 0(t4)
	lwu t0, 4(t4)
	lwu t1, 4(t3)
	xor t0, t0, t1
	sw t0, 4(t4)
	lwu t0, 8(t4)
	lwu t1, 8(t3)
	xor t0, t0, t1
	sw t0, 8(t4)
	lwu t0, 12(t4)
	lwu t1, 12(t3)
	xor t0, t0, t1
	sw t0, 12(t4)
	addi t3, t3, 16
	addi t4, t4, 16
	addi t5, t5, -1
	bnez t5, 227b
	addi s2, s2, 128
	addi s3, s3, -8
	srli t0, s3, 3
	bnez t0, 225b
224:
	srli t0, s3, 2
	beqz t0, 228f
229:
	addi t3, s4, 824
	addi t4, s2, 0
	addi t5, zero, 4
230:
	lwu t0, 32(s4)
	sw t0, 0(t3)
	lwu t0, 36(s4)
	sw t0, 4(t3)
	lwu t0, 40(s4)
	sw t0, 8(t3)
	lwu t0, 44(s4)
	sw t0, 12(t3)
	lwu t0, 0(t4)
	sw t0, 32(s4)
	lwu t0, 4(t4)
	sw t0, 36(s4)
	lwu t0, 8(t4)
	sw t0, 40(s4)
	lwu t0, 12(t4)
	sw t0, 44(s4)
	addi t3, t3, 16
	addi t4, t4, 16
	addi t5, t5, -1
	bnez t5, 230b
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_crypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	addi t3, s4, 824
	addi t4, s2, 0
	addi t5, zero, 4
231:
	lwu t0, 0(t4)
	lwu t1, 0(t3)
	xor t0, t0, t1
	sw t0, 0(t4)
	lwu t0, 4(t4)
	lwu t1, 4(t3)
	xor t0, t0, t1
	sw t0, 4(t4)
	lwu t0, 8(t4)
	lwu t1, 8(t3)
	xor t0, t0, t1
	sw t0, 8(t4)
	lwu t0, 12(t4)
	lwu t1, 12(t3)
	xor t0, t0, t1
	sw t0, 12(t4)
	addi t3, t3, 16
	addi t4, t4, 16
	addi t5, t5, -1
	bnez t5, 231b
	addi s2, s2, 64
	addi s3, s3, -4
	srli t0, s3, 2
	bnez t0, 229b
228:
	srli t0, s3, 1
	beqz t0, 232f
233:
	addi t3, s4, 824
	addi t4, s2, 0
	addi t5, zero, 2
234:
	lwu t0, 32(s4)
	sw t0, 0(t3)
	lwu t0, 36(s4)
	sw t0, 4(t3)
	lwu t0, 40(s4)
	sw t0, 8(t3)
	lwu t0, 44(s4)
	sw t0, 12(t3)
	lwu t0, 0(t4)
	sw t0, 32(s4)
	lwu t0, 4(t4)
	sw t0, 36(s4)
	lwu t0, 8(t4)
	sw t0, 40(s4)
	lwu t0, 12(t4)
	sw t0, 44(s4)
	addi t3, t3, 16
	addi t4, t4, 16
	addi t5, t5, -1
	bnez t5, 234b
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_crypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	addi t3, s4, 824
	addi t4, s2, 0
	addi t5, zero, 2
235:
	lwu t0, 0(t4)
	lwu t1, 0(t3)
	xor t0, t0, t1
	sw t0, 0(t4)
	lwu t0, 4(t4)
	lwu t1, 4(t3)
	xor t0, t0, t1
	sw t0, 4(t4)
	lwu t0, 8(t4)
	lwu t1, 8(t3)
	xor t0, t0, t1
	sw t0, 8(t4)
	lwu t0, 12(t4)
	lwu t1, 12(t3)
	xor t0, t0, t1
	sw t0, 12(t4)
	addi t3, t3, 16
	addi t4, t4, 16
	addi t5, t5, -1
	bnez t5, 235b
	addi s2, s2, 32
	addi s3, s3, -2
	srli t0, s3, 1
	bnez t0, 233b
232:
	beqz s3, 236f
237:
	lwu t0, 32(s4)
	sw t0, 824(s4)
	lwu t0, 36(s4)
	sw t0, 828(s4)
	lwu t0, 40(s4)
	sw t0, 832(s4)
	lwu t0, 44(s4)
	sw t0, 836(s4)
	lwu t0, 0(s2)
	sw t0, 32(s4)
	lwu t0, 4(s2)
	sw t0, 36(s4)
	lwu t0, 8(s2)
	sw t0, 40(s4)
	lwu t0, 12(s2)
	sw t0, 44(s4)
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_crypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	lwu t0, 0(s2)
	lwu t1, 824(s4)
	xor t0, t0, t1
	sw t0, 0(s2)
	lwu t0, 4(s2)
	lwu t1, 828(s4)
	xor t0, t0, t1
	sw t0, 4(s2)
	lwu t0, 8(s2)
	lwu t1, 832(s4)
	xor t0, t0, t1
	sw t0, 8(s2)
	lwu t0, 12(s2)
	lwu t1, 836(s4)
	xor t0, t0, t1
	sw t0, 12(s2)
	addi s2, s2, 16
	addi s3, s3, -1
	bnez s3, 237b
236:
21:
	addi s2, s1, 0
	lwu t0, 32(s4)
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lwu t0, 36(s4)
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	lwu t0, 40(s4)
	sb t0, 8(s2)
	srli t2, t0, 8
	sb t2, 9(s2)
	srli t2, t0, 16
	sb t2, 10(s2)
	srli t2, t0, 24
	sb t2, 11(s2)
	lwu t0, 44(s4)
	sb t0, 12(s2)
	srli t2, t0, 8
	sb t2, 13(s2)
	srli t2, t0, 16
	sb t2, 14(s2)
	srli t2, t0, 24
	sb t2, 15(s2)
	addi t3, s4, 0
	ld s1, 0(t3)
	ld s2, 8(t3)
	ld s3, 16(t3)
	ld s4, 24(t3)
	addi t0, zero, 0
	addi t1, t3, 0
	addi t2, zero, 406
238:
	sd t0, 0(t1)
	addi t1, t1, 8
	addi t2, t2, -1
	bnez t2, 238b
	addi sp, sp, 1216
	addi sp, sp, 2032
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
239:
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
	bnez t2, 239b
	addi sp, sp, -1200
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 18
240:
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
	bnez t2, 240b
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	addi sp, sp, 1200
	addi sp, sp, 16
	addi sp, sp, 2032
	addi a0, zero, 0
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
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop

vg_sm4_cfb128_encrypt_final:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -2032
	addi sp, sp, -1216
	ld zero, 0(sp)
	addi t0, sp, 0
	sd s1, 0(t0)
	sd s2, 8(t0)
	sd s3, 16(t0)
	sd s4, 24(t0)
	addi s4, t0, 0
	addi s1, a1, 0
	addi s2, a1, 0
	addi s3, a3, 0
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	lbu t0, 8(s2)
	lbu t2, 9(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 40(s4)
	lbu t0, 12(s2)
	lbu t2, 13(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 44(s4)
	addi s2, a2, 0
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_prepare_encrypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	andi t0, s2, 3
	beqz t0, 20f
	beqz s3, 22f
23:
	lwu t0, 32(s4)
	sw t0, 824(s4)
	lwu t0, 36(s4)
	sw t0, 828(s4)
	lwu t0, 40(s4)
	sw t0, 832(s4)
	lwu t0, 44(s4)
	sw t0, 836(s4)
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_crypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	addi t0, zero, 16
	bltu s3, t0, 24f
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 824(s4)
	xor t0, t0, t1
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 828(s4)
	xor t0, t0, t1
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	lbu t0, 8(s2)
	lbu t2, 9(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 832(s4)
	xor t0, t0, t1
	sb t0, 8(s2)
	srli t2, t0, 8
	sb t2, 9(s2)
	srli t2, t0, 16
	sb t2, 10(s2)
	srli t2, t0, 24
	sb t2, 11(s2)
	lbu t0, 12(s2)
	lbu t2, 13(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 836(s4)
	xor t0, t0, t1
	sb t0, 12(s2)
	srli t2, t0, 8
	sb t2, 13(s2)
	srli t2, t0, 16
	sb t2, 14(s2)
	srli t2, t0, 24
	sb t2, 15(s2)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	lbu t0, 8(s2)
	lbu t2, 9(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 40(s4)
	lbu t0, 12(s2)
	lbu t2, 13(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 44(s4)
	addi s2, s2, 16
	addi s3, s3, -16
	j 25f
24:
	lwu t0, 824(s4)
	sw t0, 32(s4)
	lwu t0, 828(s4)
	sw t0, 36(s4)
	lwu t0, 832(s4)
	sw t0, 40(s4)
	lwu t0, 836(s4)
	sw t0, 44(s4)
	addi t2, s4, 824
26:
	lbu t0, 0(s2)
	lbu t1, 0(t2)
	xor t0, t0, t1
	sb t0, 0(s2)
	addi s2, s2, 1
	addi t2, t2, 1
	addi s3, s3, -1
	bnez s3, 26b
25:
	bnez s3, 23b
22:
	j 21f
20:
	beqz s3, 27f
28:
	lwu t0, 32(s4)
	sw t0, 824(s4)
	lwu t0, 36(s4)
	sw t0, 828(s4)
	lwu t0, 40(s4)
	sw t0, 832(s4)
	lwu t0, 44(s4)
	sw t0, 836(s4)
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_crypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	addi t0, zero, 16
	bltu s3, t0, 29f
	lwu t0, 0(s2)
	lwu t1, 824(s4)
	xor t0, t0, t1
	sw t0, 0(s2)
	lwu t0, 4(s2)
	lwu t1, 828(s4)
	xor t0, t0, t1
	sw t0, 4(s2)
	lwu t0, 8(s2)
	lwu t1, 832(s4)
	xor t0, t0, t1
	sw t0, 8(s2)
	lwu t0, 12(s2)
	lwu t1, 836(s4)
	xor t0, t0, t1
	sw t0, 12(s2)
	lwu t0, 0(s2)
	sw t0, 32(s4)
	lwu t0, 4(s2)
	sw t0, 36(s4)
	lwu t0, 8(s2)
	sw t0, 40(s4)
	lwu t0, 12(s2)
	sw t0, 44(s4)
	addi s2, s2, 16
	addi s3, s3, -16
	j 210f
29:
	lwu t0, 824(s4)
	sw t0, 32(s4)
	lwu t0, 828(s4)
	sw t0, 36(s4)
	lwu t0, 832(s4)
	sw t0, 40(s4)
	lwu t0, 836(s4)
	sw t0, 44(s4)
	addi t2, s4, 824
211:
	lbu t0, 0(s2)
	lbu t1, 0(t2)
	xor t0, t0, t1
	sb t0, 0(s2)
	addi s2, s2, 1
	addi t2, t2, 1
	addi s3, s3, -1
	bnez s3, 211b
210:
	bnez s3, 28b
27:
21:
	addi s2, s1, 0
	lwu t0, 32(s4)
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lwu t0, 36(s4)
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	lwu t0, 40(s4)
	sb t0, 8(s2)
	srli t2, t0, 8
	sb t2, 9(s2)
	srli t2, t0, 16
	sb t2, 10(s2)
	srli t2, t0, 24
	sb t2, 11(s2)
	lwu t0, 44(s4)
	sb t0, 12(s2)
	srli t2, t0, 8
	sb t2, 13(s2)
	srli t2, t0, 16
	sb t2, 14(s2)
	srli t2, t0, 24
	sb t2, 15(s2)
	addi t3, s4, 0
	ld s1, 0(t3)
	ld s2, 8(t3)
	ld s3, 16(t3)
	ld s4, 24(t3)
	addi t0, zero, 0
	addi t1, t3, 0
	addi t2, zero, 406
212:
	sd t0, 0(t1)
	addi t1, t1, 8
	addi t2, t2, -1
	bnez t2, 212b
	addi sp, sp, 1216
	addi sp, sp, 2032
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
213:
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
	bnez t2, 213b
	addi sp, sp, -1200
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 18
214:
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
	bnez t2, 214b
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	addi sp, sp, 1200
	addi sp, sp, 16
	addi sp, sp, 2032
	addi a0, zero, 0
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
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop

vg_sm4_cfb128_decrypt_final:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -2032
	addi sp, sp, -1216
	ld zero, 0(sp)
	addi t0, sp, 0
	sd s1, 0(t0)
	sd s2, 8(t0)
	sd s3, 16(t0)
	sd s4, 24(t0)
	addi s4, t0, 0
	addi s1, a1, 0
	addi s2, a1, 0
	addi s3, a3, 0
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	lbu t0, 8(s2)
	lbu t2, 9(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 40(s4)
	lbu t0, 12(s2)
	lbu t2, 13(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 44(s4)
	addi s2, a2, 0
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_prepare_encrypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	andi t0, s2, 3
	beqz t0, 20f
	beqz s3, 22f
23:
	lwu t0, 32(s4)
	sw t0, 824(s4)
	lwu t0, 36(s4)
	sw t0, 828(s4)
	lwu t0, 40(s4)
	sw t0, 832(s4)
	lwu t0, 44(s4)
	sw t0, 836(s4)
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_crypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	addi t0, zero, 16
	bltu s3, t0, 24f
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	lbu t0, 8(s2)
	lbu t2, 9(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 40(s4)
	lbu t0, 12(s2)
	lbu t2, 13(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 44(s4)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 824(s4)
	xor t0, t0, t1
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 828(s4)
	xor t0, t0, t1
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	lbu t0, 8(s2)
	lbu t2, 9(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 832(s4)
	xor t0, t0, t1
	sb t0, 8(s2)
	srli t2, t0, 8
	sb t2, 9(s2)
	srli t2, t0, 16
	sb t2, 10(s2)
	srli t2, t0, 24
	sb t2, 11(s2)
	lbu t0, 12(s2)
	lbu t2, 13(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 14(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 15(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 836(s4)
	xor t0, t0, t1
	sb t0, 12(s2)
	srli t2, t0, 8
	sb t2, 13(s2)
	srli t2, t0, 16
	sb t2, 14(s2)
	srli t2, t0, 24
	sb t2, 15(s2)
	addi s2, s2, 16
	addi s3, s3, -16
	j 25f
24:
	lwu t0, 824(s4)
	sw t0, 32(s4)
	lwu t0, 828(s4)
	sw t0, 36(s4)
	lwu t0, 832(s4)
	sw t0, 40(s4)
	lwu t0, 836(s4)
	sw t0, 44(s4)
	addi t2, s4, 824
26:
	lbu t0, 0(s2)
	lbu t1, 0(t2)
	xor t0, t0, t1
	sb t0, 0(s2)
	addi s2, s2, 1
	addi t2, t2, 1
	addi s3, s3, -1
	bnez s3, 26b
25:
	bnez s3, 23b
22:
	j 21f
20:
	beqz s3, 27f
28:
	lwu t0, 32(s4)
	sw t0, 824(s4)
	lwu t0, 36(s4)
	sw t0, 828(s4)
	lwu t0, 40(s4)
	sw t0, 832(s4)
	lwu t0, 44(s4)
	sw t0, 836(s4)
	addi t6, s4, 2032
	addi t6, t6, 1200
	sd ra, 0(t6)
	call {vg_sm4_modes_crypt}
	addi t6, s4, 2032
	addi t6, t6, 1200
	ld ra, 0(t6)
	addi t0, zero, 16
	bltu s3, t0, 29f
	lwu t0, 0(s2)
	sw t0, 32(s4)
	lwu t0, 4(s2)
	sw t0, 36(s4)
	lwu t0, 8(s2)
	sw t0, 40(s4)
	lwu t0, 12(s2)
	sw t0, 44(s4)
	lwu t0, 0(s2)
	lwu t1, 824(s4)
	xor t0, t0, t1
	sw t0, 0(s2)
	lwu t0, 4(s2)
	lwu t1, 828(s4)
	xor t0, t0, t1
	sw t0, 4(s2)
	lwu t0, 8(s2)
	lwu t1, 832(s4)
	xor t0, t0, t1
	sw t0, 8(s2)
	lwu t0, 12(s2)
	lwu t1, 836(s4)
	xor t0, t0, t1
	sw t0, 12(s2)
	addi s2, s2, 16
	addi s3, s3, -16
	j 210f
29:
	lwu t0, 824(s4)
	sw t0, 32(s4)
	lwu t0, 828(s4)
	sw t0, 36(s4)
	lwu t0, 832(s4)
	sw t0, 40(s4)
	lwu t0, 836(s4)
	sw t0, 44(s4)
	addi t2, s4, 824
211:
	lbu t0, 0(s2)
	lbu t1, 0(t2)
	xor t0, t0, t1
	sb t0, 0(s2)
	addi s2, s2, 1
	addi t2, t2, 1
	addi s3, s3, -1
	bnez s3, 211b
210:
	bnez s3, 28b
27:
21:
	addi s2, s1, 0
	lwu t0, 32(s4)
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lwu t0, 36(s4)
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	lwu t0, 40(s4)
	sb t0, 8(s2)
	srli t2, t0, 8
	sb t2, 9(s2)
	srli t2, t0, 16
	sb t2, 10(s2)
	srli t2, t0, 24
	sb t2, 11(s2)
	lwu t0, 44(s4)
	sb t0, 12(s2)
	srli t2, t0, 8
	sb t2, 13(s2)
	srli t2, t0, 16
	sb t2, 14(s2)
	srli t2, t0, 24
	sb t2, 15(s2)
	addi t3, s4, 0
	ld s1, 0(t3)
	ld s2, 8(t3)
	ld s3, 16(t3)
	ld s4, 24(t3)
	addi t0, zero, 0
	addi t1, t3, 0
	addi t2, zero, 406
212:
	sd t0, 0(t1)
	addi t1, t1, 8
	addi t2, t2, -1
	bnez t2, 212b
	addi sp, sp, 1216
	addi sp, sp, 2032
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
213:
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
	bnez t2, 213b
	addi sp, sp, -1200
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 18
214:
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
	bnez t2, 214b
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	addi sp, sp, 1200
	addi sp, sp, 16
	addi sp, sp, 2032
	addi a0, zero, 0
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
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop
