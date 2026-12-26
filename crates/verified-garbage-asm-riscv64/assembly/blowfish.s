// The functions of `src/blowfish.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blowfish_expand_key:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -2032
	ld zero, 0(sp)
	addi sp, sp, -2032
	ld zero, 0(sp)
	addi sp, sp, -112
	ld zero, 0(sp)
	addi a7, sp, 0
	lla t1, {VG_BLOWFISH_INIT}
	addi t0, a7, 0
	addi t4, zero, 521
20:
	ld t2, 0(t1)
	sd t2, 0(t0)
	addi t1, t1, 8
	addi t0, t0, 8
	addi t4, t4, -1
	bnez t4, 20b
	addi t1, zero, 0
	addi a6, a7, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
	addi t5, zero, 18
21:
	addi t2, zero, 0
	add t4, a0, t1
	lbu t3, 0(t4)
	slli t2, t2, 8
	or t2, t2, t3
	addi t1, t1, 1
	sub t4, t1, a1
	beqz t4, 22f
	j 23f
22:
	addi t1, zero, 0
23:
	add t4, a0, t1
	lbu t3, 0(t4)
	slli t2, t2, 8
	or t2, t2, t3
	addi t1, t1, 1
	sub t4, t1, a1
	beqz t4, 24f
	j 25f
24:
	addi t1, zero, 0
25:
	add t4, a0, t1
	lbu t3, 0(t4)
	slli t2, t2, 8
	or t2, t2, t3
	addi t1, t1, 1
	sub t4, t1, a1
	beqz t4, 26f
	j 27f
26:
	addi t1, zero, 0
27:
	add t4, a0, t1
	lbu t3, 0(t4)
	slli t2, t2, 8
	or t2, t2, t3
	addi t1, t1, 1
	sub t4, t1, a1
	beqz t4, 28f
	j 29f
28:
	addi t1, zero, 0
29:
	lwu t3, 0(a6)
	xor t3, t3, t2
	sw t3, 0(a6)
	addi a6, a6, 4
	addi t5, t5, -1
	bnez t5, 21b
	addi a3, zero, 0
	addi a4, zero, 0
	addi t0, a7, 2047
	addi t0, t0, 2047
	addi t0, t0, 74
	sd ra, 0(t0)
	addi a1, a7, 2047
	addi a1, a1, 2047
	addi a1, a1, 2
	addi a0, zero, 9
210:
	call {vg_blowfish_cipher}
	sw a3, 0(a1)
	sw a4, 4(a1)
	addi a1, a1, 8
	addi a0, a0, -1
	bnez a0, 210b
	addi a1, a7, 0
	addi a0, zero, 512
211:
	call {vg_blowfish_cipher}
	sb a3, 0(a1)
	srliw t4, a3, 8
	sb t4, 256(a1)
	srliw t4, a3, 16
	sb t4, 512(a1)
	srliw t4, a3, 24
	sb t4, 768(a1)
	sb a4, 1(a1)
	srliw t4, a4, 8
	sb t4, 257(a1)
	srliw t4, a4, 16
	sb t4, 513(a1)
	srliw t4, a4, 24
	sb t4, 769(a1)
	addi a1, a1, 2
	sub t4, a1, a7
	slli t4, t4, 56
	beqz t4, 212f
	j 213f
212:
	addi a1, a1, 768
213:
	addi a0, a0, -1
	bnez a0, 211b
	addi t0, a7, 2047
	addi t0, t0, 2047
	addi t0, t0, 74
	ld ra, 0(t0)
	addi t0, a7, 0
	addi t4, zero, 1042
	slli t4, t4, 2
214:
	lbu t1, 0(t0)
	sb t1, 0(a2)
	addi t0, t0, 1
	addi a2, a2, 1
	addi t4, t4, -1
	bnez t4, 214b
	addi t1, zero, 0
	addi t0, a7, 0
	addi t4, zero, 522
215:
	sd t1, 0(t0)
	addi t0, t0, 8
	addi t4, t4, -1
	bnez t4, 215b
	addi sp, sp, 112
	addi sp, sp, 2032
	addi sp, sp, 2032
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
216:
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
	bnez t2, 216b
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
217:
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
	bnez t2, 217b
	addi sp, sp, -80
	ld zero, 0(sp)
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

vg_blowfish_ecb_encrypt:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	beqz a2, 20f
	addi sp, sp, -80
	ld zero, 0(sp)
	addi t0, sp, 0
	sd s1, 0(t0)
	sd s2, 8(t0)
	sd s3, 16(t0)
	sd s4, 24(t0)
	sd s5, 32(t0)
	sd s6, 40(t0)
	sd s7, 48(t0)
	sd s8, 56(t0)
	sd s9, 64(t0)
	sd s10, 72(t0)
	addi sp, sp, -2032
	ld zero, 0(sp)
	addi sp, sp, -2032
	ld zero, 0(sp)
	addi sp, sp, -112
	ld zero, 0(sp)
	addi a7, sp, 0
	addi t0, a7, 0
	addi t4, zero, 1042
	slli t4, t4, 2
21:
	lbu t1, 0(a0)
	sb t1, 0(t0)
	addi a0, a0, 1
	addi t0, t0, 1
	addi t4, t4, -1
	bnez t4, 21b
	addi a0, ra, 0
	srli t1, a2, 1
	beqz t1, 22f
23:
	lbu a3, 0(a1)
	slli a3, a3, 24
	lbu t4, 1(a1)
	slli t4, t4, 16
	or a3, a3, t4
	lbu t4, 2(a1)
	slli t4, t4, 8
	or a3, a3, t4
	lbu t4, 3(a1)
	or a3, a3, t4
	lbu a4, 4(a1)
	slli a4, a4, 24
	lbu t4, 5(a1)
	slli t4, t4, 16
	or a4, a4, t4
	lbu t4, 6(a1)
	slli t4, t4, 8
	or a4, a4, t4
	lbu t4, 7(a1)
	or a4, a4, t4
	lbu s1, 8(a1)
	slli s1, s1, 24
	lbu t4, 9(a1)
	slli t4, t4, 16
	or s1, s1, t4
	lbu t4, 10(a1)
	slli t4, t4, 8
	or s1, s1, t4
	lbu t4, 11(a1)
	or s1, s1, t4
	lbu s2, 12(a1)
	slli s2, s2, 24
	lbu t4, 13(a1)
	slli t4, t4, 16
	or s2, s2, t4
	lbu t4, 14(a1)
	slli t4, t4, 8
	or s2, s2, t4
	lbu t4, 15(a1)
	or s2, s2, t4
	call {vg_blowfish_cipher2}
	srli t4, a3, 24
	sb t4, 0(a1)
	srli t4, a3, 16
	sb t4, 1(a1)
	srli t4, a3, 8
	sb t4, 2(a1)
	srli t4, a3, 0
	sb t4, 3(a1)
	srli t4, a4, 24
	sb t4, 4(a1)
	srli t4, a4, 16
	sb t4, 5(a1)
	srli t4, a4, 8
	sb t4, 6(a1)
	srli t4, a4, 0
	sb t4, 7(a1)
	srli t4, s1, 24
	sb t4, 8(a1)
	srli t4, s1, 16
	sb t4, 9(a1)
	srli t4, s1, 8
	sb t4, 10(a1)
	srli t4, s1, 0
	sb t4, 11(a1)
	srli t4, s2, 24
	sb t4, 12(a1)
	srli t4, s2, 16
	sb t4, 13(a1)
	srli t4, s2, 8
	sb t4, 14(a1)
	srli t4, s2, 0
	sb t4, 15(a1)
	addi a1, a1, 16
	addi a2, a2, -2
	srli t1, a2, 1
	bnez t1, 23b
22:
	beqz a2, 24f
	lbu a3, 0(a1)
	slli a3, a3, 24
	lbu t4, 1(a1)
	slli t4, t4, 16
	or a3, a3, t4
	lbu t4, 2(a1)
	slli t4, t4, 8
	or a3, a3, t4
	lbu t4, 3(a1)
	or a3, a3, t4
	lbu a4, 4(a1)
	slli a4, a4, 24
	lbu t4, 5(a1)
	slli t4, t4, 16
	or a4, a4, t4
	lbu t4, 6(a1)
	slli t4, t4, 8
	or a4, a4, t4
	lbu t4, 7(a1)
	or a4, a4, t4
	call {vg_blowfish_cipher}
	srli t4, a3, 24
	sb t4, 0(a1)
	srli t4, a3, 16
	sb t4, 1(a1)
	srli t4, a3, 8
	sb t4, 2(a1)
	srli t4, a3, 0
	sb t4, 3(a1)
	srli t4, a4, 24
	sb t4, 4(a1)
	srli t4, a4, 16
	sb t4, 5(a1)
	srli t4, a4, 8
	sb t4, 6(a1)
	srli t4, a4, 0
	sb t4, 7(a1)
	addi a1, a1, 8
	addi a2, a2, -1
24:
	addi ra, a0, 0
	addi t1, zero, 0
	addi t0, a7, 0
	addi t4, zero, 522
25:
	sd t1, 0(t0)
	addi t0, t0, 8
	addi t4, t4, -1
	bnez t4, 25b
	addi sp, sp, 112
	addi sp, sp, 2032
	addi sp, sp, 2032
	addi t0, sp, 0
	ld s1, 0(t0)
	ld s2, 8(t0)
	ld s3, 16(t0)
	ld s4, 24(t0)
	ld s5, 32(t0)
	ld s6, 40(t0)
	ld s7, 48(t0)
	ld s8, 56(t0)
	ld s9, 64(t0)
	ld s10, 72(t0)
	addi sp, sp, 80
20:
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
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
	addi sp, sp, -160
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 2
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
	addi sp, sp, 160
	addi sp, sp, 16
	addi sp, sp, 2032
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

vg_blowfish_ecb_decrypt:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	beqz a2, 20f
	addi sp, sp, -80
	ld zero, 0(sp)
	addi t0, sp, 0
	sd s1, 0(t0)
	sd s2, 8(t0)
	sd s3, 16(t0)
	sd s4, 24(t0)
	sd s5, 32(t0)
	sd s6, 40(t0)
	sd s7, 48(t0)
	sd s8, 56(t0)
	sd s9, 64(t0)
	sd s10, 72(t0)
	addi sp, sp, -2032
	ld zero, 0(sp)
	addi sp, sp, -2032
	ld zero, 0(sp)
	addi sp, sp, -112
	ld zero, 0(sp)
	addi a7, sp, 0
	addi t0, a7, 0
	addi t4, zero, 1042
	slli t4, t4, 2
21:
	lbu t1, 0(a0)
	sb t1, 0(t0)
	addi a0, a0, 1
	addi t0, t0, 1
	addi t4, t4, -1
	bnez t4, 21b
	addi t1, a7, 2047
	addi t1, t1, 2047
	addi t1, t1, 2
	lwu t2, 0(t1)
	lwu t3, 68(t1)
	sw t3, 0(t1)
	sw t2, 68(t1)
	lwu t2, 4(t1)
	lwu t3, 64(t1)
	sw t3, 4(t1)
	sw t2, 64(t1)
	lwu t2, 8(t1)
	lwu t3, 60(t1)
	sw t3, 8(t1)
	sw t2, 60(t1)
	lwu t2, 12(t1)
	lwu t3, 56(t1)
	sw t3, 12(t1)
	sw t2, 56(t1)
	lwu t2, 16(t1)
	lwu t3, 52(t1)
	sw t3, 16(t1)
	sw t2, 52(t1)
	lwu t2, 20(t1)
	lwu t3, 48(t1)
	sw t3, 20(t1)
	sw t2, 48(t1)
	lwu t2, 24(t1)
	lwu t3, 44(t1)
	sw t3, 24(t1)
	sw t2, 44(t1)
	lwu t2, 28(t1)
	lwu t3, 40(t1)
	sw t3, 28(t1)
	sw t2, 40(t1)
	lwu t2, 32(t1)
	lwu t3, 36(t1)
	sw t3, 32(t1)
	sw t2, 36(t1)
	addi a0, ra, 0
	srli t1, a2, 1
	beqz t1, 22f
23:
	lbu a3, 0(a1)
	slli a3, a3, 24
	lbu t4, 1(a1)
	slli t4, t4, 16
	or a3, a3, t4
	lbu t4, 2(a1)
	slli t4, t4, 8
	or a3, a3, t4
	lbu t4, 3(a1)
	or a3, a3, t4
	lbu a4, 4(a1)
	slli a4, a4, 24
	lbu t4, 5(a1)
	slli t4, t4, 16
	or a4, a4, t4
	lbu t4, 6(a1)
	slli t4, t4, 8
	or a4, a4, t4
	lbu t4, 7(a1)
	or a4, a4, t4
	lbu s1, 8(a1)
	slli s1, s1, 24
	lbu t4, 9(a1)
	slli t4, t4, 16
	or s1, s1, t4
	lbu t4, 10(a1)
	slli t4, t4, 8
	or s1, s1, t4
	lbu t4, 11(a1)
	or s1, s1, t4
	lbu s2, 12(a1)
	slli s2, s2, 24
	lbu t4, 13(a1)
	slli t4, t4, 16
	or s2, s2, t4
	lbu t4, 14(a1)
	slli t4, t4, 8
	or s2, s2, t4
	lbu t4, 15(a1)
	or s2, s2, t4
	call {vg_blowfish_cipher2}
	srli t4, a3, 24
	sb t4, 0(a1)
	srli t4, a3, 16
	sb t4, 1(a1)
	srli t4, a3, 8
	sb t4, 2(a1)
	srli t4, a3, 0
	sb t4, 3(a1)
	srli t4, a4, 24
	sb t4, 4(a1)
	srli t4, a4, 16
	sb t4, 5(a1)
	srli t4, a4, 8
	sb t4, 6(a1)
	srli t4, a4, 0
	sb t4, 7(a1)
	srli t4, s1, 24
	sb t4, 8(a1)
	srli t4, s1, 16
	sb t4, 9(a1)
	srli t4, s1, 8
	sb t4, 10(a1)
	srli t4, s1, 0
	sb t4, 11(a1)
	srli t4, s2, 24
	sb t4, 12(a1)
	srli t4, s2, 16
	sb t4, 13(a1)
	srli t4, s2, 8
	sb t4, 14(a1)
	srli t4, s2, 0
	sb t4, 15(a1)
	addi a1, a1, 16
	addi a2, a2, -2
	srli t1, a2, 1
	bnez t1, 23b
22:
	beqz a2, 24f
	lbu a3, 0(a1)
	slli a3, a3, 24
	lbu t4, 1(a1)
	slli t4, t4, 16
	or a3, a3, t4
	lbu t4, 2(a1)
	slli t4, t4, 8
	or a3, a3, t4
	lbu t4, 3(a1)
	or a3, a3, t4
	lbu a4, 4(a1)
	slli a4, a4, 24
	lbu t4, 5(a1)
	slli t4, t4, 16
	or a4, a4, t4
	lbu t4, 6(a1)
	slli t4, t4, 8
	or a4, a4, t4
	lbu t4, 7(a1)
	or a4, a4, t4
	call {vg_blowfish_cipher}
	srli t4, a3, 24
	sb t4, 0(a1)
	srli t4, a3, 16
	sb t4, 1(a1)
	srli t4, a3, 8
	sb t4, 2(a1)
	srli t4, a3, 0
	sb t4, 3(a1)
	srli t4, a4, 24
	sb t4, 4(a1)
	srli t4, a4, 16
	sb t4, 5(a1)
	srli t4, a4, 8
	sb t4, 6(a1)
	srli t4, a4, 0
	sb t4, 7(a1)
	addi a1, a1, 8
	addi a2, a2, -1
24:
	addi ra, a0, 0
	addi t1, zero, 0
	addi t0, a7, 0
	addi t4, zero, 522
25:
	sd t1, 0(t0)
	addi t0, t0, 8
	addi t4, t4, -1
	bnez t4, 25b
	addi sp, sp, 112
	addi sp, sp, 2032
	addi sp, sp, 2032
	addi t0, sp, 0
	ld s1, 0(t0)
	ld s2, 8(t0)
	ld s3, 16(t0)
	ld s4, 24(t0)
	ld s5, 32(t0)
	ld s6, 40(t0)
	ld s7, 48(t0)
	ld s8, 56(t0)
	ld s9, 64(t0)
	ld s10, 72(t0)
	addi sp, sp, 80
20:
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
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
	addi sp, sp, -160
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 2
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
	addi sp, sp, 160
	addi sp, sp, 16
	addi sp, sp, 2032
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
