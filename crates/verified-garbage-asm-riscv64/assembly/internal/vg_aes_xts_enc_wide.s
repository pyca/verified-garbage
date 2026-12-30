// The functions of `src/internal/vg_aes_xts_enc_wide.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_xts_enc_wide:
	.option push
	.option arch, +m, +c
	beqz a4, 20f
	addi a5, a5, 7
	andi a5, a5, -8
	sd s1, 328(a5)
	sd s2, 336(a5)
	sd s3, 344(a5)
	sd s4, 352(a5)
	sd s5, 360(a5)
	sd s6, 368(a5)
	sd s7, 376(a5)
	sd s8, 384(a5)
	sd s9, 392(a5)
	sd s10, 400(a5)
	sd s11, 408(a5)
	lui t0, 349525
	addiw t0, t0, 1365
	slli t0, t0, 32
	lui t1, 349525
	addiw t1, t1, 1365
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 416(a5)
	lui t0, 209715
	addiw t0, t0, 819
	slli t0, t0, 32
	lui t1, 209715
	addiw t1, t1, 819
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 424(a5)
	lui t0, 61681
	addiw t0, t0, -241
	slli t0, t0, 32
	lui t1, 61681
	addiw t1, t1, -241
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 432(a5)
	lui t0, 4080
	addiw t0, t0, 255
	slli t0, t0, 32
	lui t1, 4080
	addiw t1, t1, 255
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 440(a5)
	lui t0, 16
	addiw t0, t0, -1
	slli t0, t0, 32
	lui t1, 16
	addiw t1, t1, -1
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 448(a5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 456(a5)
	lui t0, 4080
	addiw t0, t0, 255
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 512(a5)
	lui t0, 1048560
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 1048560
	addiw t1, t1, 0
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 520(a5)
	lui t0, 65521
	addiw t0, t0, -1
	slli t0, t0, 32
	lui t1, 65521
	addiw t1, t1, -1
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 528(a5)
	lui t0, 4080
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 4080
	addiw t1, t1, 0
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 536(a5)
	sd ra, 496(a5)
	addi ra, a2, 0
	slli t0, a1, 4
	add a0, a0, t0
	addi a2, a5, 1920
	addi a1, a1, 1
21:
	andi t0, a1, 1
	bnez t0, 22f
	lbu s11, 0(a0)
	lbu t0, 13(a0)
	slli t0, t0, 8
	or s11, s11, t0
	lbu t0, 10(a0)
	slli t0, t0, 16
	or s11, s11, t0
	lbu t0, 7(a0)
	slli t0, t0, 24
	or s11, s11, t0
	lbu t0, 4(a0)
	slli t0, t0, 32
	or s11, s11, t0
	lbu t0, 1(a0)
	slli t0, t0, 40
	or s11, s11, t0
	lbu t0, 14(a0)
	slli t0, t0, 48
	or s11, s11, t0
	lbu t0, 11(a0)
	slli t0, t0, 56
	or s11, s11, t0
	lbu s4, 8(a0)
	lbu t0, 5(a0)
	slli t0, t0, 8
	or s4, s4, t0
	lbu t0, 2(a0)
	slli t0, t0, 16
	or s4, s4, t0
	lbu t0, 15(a0)
	slli t0, t0, 24
	or s4, s4, t0
	lbu t0, 12(a0)
	slli t0, t0, 32
	or s4, s4, t0
	lbu t0, 9(a0)
	slli t0, t0, 40
	or s4, s4, t0
	lbu t0, 6(a0)
	slli t0, t0, 48
	or s4, s4, t0
	lbu t0, 3(a0)
	slli t0, t0, 56
	or s4, s4, t0
	j 23f
22:
	lbu s11, 0(a0)
	lbu t0, 1(a0)
	slli t0, t0, 8
	or s11, s11, t0
	lbu t0, 2(a0)
	slli t0, t0, 16
	or s11, s11, t0
	lbu t0, 3(a0)
	slli t0, t0, 24
	or s11, s11, t0
	lbu t0, 4(a0)
	slli t0, t0, 32
	or s11, s11, t0
	lbu t0, 5(a0)
	slli t0, t0, 40
	or s11, s11, t0
	lbu t0, 6(a0)
	slli t0, t0, 48
	or s11, s11, t0
	lbu t0, 7(a0)
	slli t0, t0, 56
	or s11, s11, t0
	lbu s4, 8(a0)
	lbu t0, 9(a0)
	slli t0, t0, 8
	or s4, s4, t0
	lbu t0, 10(a0)
	slli t0, t0, 16
	or s4, s4, t0
	lbu t0, 11(a0)
	slli t0, t0, 24
	or s4, s4, t0
	lbu t0, 12(a0)
	slli t0, t0, 32
	or s4, s4, t0
	lbu t0, 13(a0)
	slli t0, t0, 40
	or s4, s4, t0
	lbu t0, 14(a0)
	slli t0, t0, 48
	or s4, s4, t0
	lbu t0, 15(a0)
	slli t0, t0, 56
	or s4, s4, t0
23:
	ld t1, 440(a5)
	srli t0, s11, 8
	xor t0, t0, s4
	and t0, t0, t1
	xor s4, s4, t0
	slli t0, t0, 8
	xor s11, s11, t0
	ld t1, 448(a5)
	srli t0, s11, 16
	xor t0, t0, s4
	and t0, t0, t1
	xor s4, s4, t0
	slli t0, t0, 16
	xor s11, s11, t0
	ld t1, 456(a5)
	srli t0, s11, 32
	xor t0, t0, s4
	and t0, t0, t1
	xor s4, s4, t0
	slli t0, t0, 32
	xor s11, s11, t0
	ld t1, 432(a5)
	srli t0, s11, 4
	xor t0, t0, s4
	and t0, t0, t1
	xor s4, s4, t0
	slli t0, t0, 4
	xor s11, s11, t0
	ld t1, 424(a5)
	srli t0, s11, 2
	xor t0, t0, s11
	and t0, t0, t1
	xor s2, s11, t0
	slli t0, t0, 2
	xor s11, s11, t0
	srli t0, s4, 2
	xor t0, t0, s4
	and t0, t0, t1
	xor s6, s4, t0
	slli t0, t0, 2
	xor s4, s4, t0
	ld t1, 416(a5)
	srli t0, s11, 1
	xor t0, t0, s11
	and t0, t0, t1
	xor s1, s11, t0
	slli t0, t0, 1
	xor s11, s11, t0
	srli t0, s2, 1
	xor t0, t0, s2
	and t0, t0, t1
	xor s3, s2, t0
	slli t0, t0, 1
	xor s2, s2, t0
	srli t0, s4, 1
	xor t0, t0, s4
	and t0, t0, t1
	xor s5, s4, t0
	slli t0, t0, 1
	xor s4, s4, t0
	srli t0, s6, 1
	xor t0, t0, s6
	and t0, t0, t1
	xor s7, s6, t0
	slli t0, t0, 1
	xor s6, s6, t0
	addi t0, a1, -1
	bnez t0, 24f
	j 25f
24:
	xori s11, s11, -1
	xori s1, s1, -1
	xori s5, s5, -1
	xori s6, s6, -1
25:
	sd s11, 0(a2)
	sd s1, 8(a2)
	sd s2, 16(a2)
	sd s3, 24(a2)
	sd s4, 32(a2)
	sd s5, 40(a2)
	sd s6, 48(a2)
	sd s7, 56(a2)
	addi a0, a0, -16
	addi a2, a2, -64
	addi a1, a1, -1
	bnez a1, 21b
	addi a0, a2, 64
	lbu s11, 0(ra)
	lbu t0, 1(ra)
	slli t0, t0, 8
	or s11, s11, t0
	lbu t0, 2(ra)
	slli t0, t0, 16
	or s11, s11, t0
	lbu t0, 3(ra)
	slli t0, t0, 24
	or s11, s11, t0
	lbu t1, 4(ra)
	lbu t0, 5(ra)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 6(ra)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 7(ra)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s11, s11, t1
	lbu s4, 8(ra)
	lbu t0, 9(ra)
	slli t0, t0, 8
	or s4, s4, t0
	lbu t0, 10(ra)
	slli t0, t0, 16
	or s4, s4, t0
	lbu t0, 11(ra)
	slli t0, t0, 24
	or s4, s4, t0
	lbu t1, 12(ra)
	lbu t0, 13(ra)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 14(ra)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 15(ra)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s4, s4, t1
	addi a2, ra, 0
	sd s11, 624(a5)
	sd s4, 632(a5)
26:
	andi t0, a3, 7
	beqz t0, 27f
	srli t0, a4, 2
	bnez t0, 29f
	ld t2, 624(a5)
	sd t2, 640(a5)
	lbu s11, 0(a3)
	lbu t0, 1(a3)
	slli t0, t0, 8
	or s11, s11, t0
	lbu t0, 2(a3)
	slli t0, t0, 16
	or s11, s11, t0
	lbu t0, 3(a3)
	slli t0, t0, 24
	or s11, s11, t0
	lbu t1, 4(a3)
	lbu t0, 5(a3)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 6(a3)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 7(a3)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s11, s11, t1
	xor s11, s11, t2
	ld t2, 632(a5)
	sd t2, 648(a5)
	lbu s4, 8(a3)
	lbu t0, 9(a3)
	slli t0, t0, 8
	or s4, s4, t0
	lbu t0, 10(a3)
	slli t0, t0, 16
	or s4, s4, t0
	lbu t0, 11(a3)
	slli t0, t0, 24
	or s4, s4, t0
	lbu t1, 12(a3)
	lbu t0, 13(a3)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 14(a3)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 15(a3)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s4, s4, t1
	xor s4, s4, t2
	ld t0, 624(a5)
	ld t1, 632(a5)
	srli t2, t1, 63
	addi t3, zero, 0
	sub t2, t3, t2
	addi t3, zero, 135
	and t2, t2, t3
	srli t3, t0, 63
	slli t0, t0, 1
	xor t0, t0, t2
	slli t1, t1, 1
	or t1, t1, t3
	sd t0, 624(a5)
	sd t1, 632(a5)
	addi t0, a4, -1
	bnez t0, 211f
	j 212f
211:
	ld t2, 624(a5)
	sd t2, 656(a5)
	lbu s1, 16(a3)
	lbu t0, 17(a3)
	slli t0, t0, 8
	or s1, s1, t0
	lbu t0, 18(a3)
	slli t0, t0, 16
	or s1, s1, t0
	lbu t0, 19(a3)
	slli t0, t0, 24
	or s1, s1, t0
	lbu t1, 20(a3)
	lbu t0, 21(a3)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 22(a3)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 23(a3)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s1, s1, t1
	xor s1, s1, t2
	ld t2, 632(a5)
	sd t2, 664(a5)
	lbu s5, 24(a3)
	lbu t0, 25(a3)
	slli t0, t0, 8
	or s5, s5, t0
	lbu t0, 26(a3)
	slli t0, t0, 16
	or s5, s5, t0
	lbu t0, 27(a3)
	slli t0, t0, 24
	or s5, s5, t0
	lbu t1, 28(a3)
	lbu t0, 29(a3)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 30(a3)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 31(a3)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s5, s5, t1
	xor s5, s5, t2
	ld t0, 624(a5)
	ld t1, 632(a5)
	srli t2, t1, 63
	addi t3, zero, 0
	sub t2, t3, t2
	addi t3, zero, 135
	and t2, t2, t3
	srli t3, t0, 63
	slli t0, t0, 1
	xor t0, t0, t2
	slli t1, t1, 1
	or t1, t1, t3
	sd t0, 624(a5)
	sd t1, 632(a5)
	addi t0, a4, -3
	beqz t0, 213f
	j 214f
213:
	ld t2, 624(a5)
	sd t2, 672(a5)
	lbu s2, 32(a3)
	lbu t0, 33(a3)
	slli t0, t0, 8
	or s2, s2, t0
	lbu t0, 34(a3)
	slli t0, t0, 16
	or s2, s2, t0
	lbu t0, 35(a3)
	slli t0, t0, 24
	or s2, s2, t0
	lbu t1, 36(a3)
	lbu t0, 37(a3)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 38(a3)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 39(a3)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s2, s2, t1
	xor s2, s2, t2
	ld t2, 632(a5)
	sd t2, 680(a5)
	lbu s6, 40(a3)
	lbu t0, 41(a3)
	slli t0, t0, 8
	or s6, s6, t0
	lbu t0, 42(a3)
	slli t0, t0, 16
	or s6, s6, t0
	lbu t0, 43(a3)
	slli t0, t0, 24
	or s6, s6, t0
	lbu t1, 44(a3)
	lbu t0, 45(a3)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 46(a3)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 47(a3)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s6, s6, t1
	xor s6, s6, t2
	ld t0, 624(a5)
	ld t1, 632(a5)
	srli t2, t1, 63
	addi t3, zero, 0
	sub t2, t3, t2
	addi t3, zero, 135
	and t2, t2, t3
	srli t3, t0, 63
	slli t0, t0, 1
	xor t0, t0, t2
	slli t1, t1, 1
	or t1, t1, t3
	sd t0, 624(a5)
	sd t1, 632(a5)
214:
212:
	j 210f
29:
	ld t2, 624(a5)
	sd t2, 640(a5)
	lbu s11, 0(a3)
	lbu t0, 1(a3)
	slli t0, t0, 8
	or s11, s11, t0
	lbu t0, 2(a3)
	slli t0, t0, 16
	or s11, s11, t0
	lbu t0, 3(a3)
	slli t0, t0, 24
	or s11, s11, t0
	lbu t1, 4(a3)
	lbu t0, 5(a3)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 6(a3)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 7(a3)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s11, s11, t1
	xor s11, s11, t2
	ld t2, 632(a5)
	sd t2, 648(a5)
	lbu s4, 8(a3)
	lbu t0, 9(a3)
	slli t0, t0, 8
	or s4, s4, t0
	lbu t0, 10(a3)
	slli t0, t0, 16
	or s4, s4, t0
	lbu t0, 11(a3)
	slli t0, t0, 24
	or s4, s4, t0
	lbu t1, 12(a3)
	lbu t0, 13(a3)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 14(a3)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 15(a3)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s4, s4, t1
	xor s4, s4, t2
	ld t0, 624(a5)
	ld t1, 632(a5)
	srli t2, t1, 63
	addi t3, zero, 0
	sub t2, t3, t2
	addi t3, zero, 135
	and t2, t2, t3
	srli t3, t0, 63
	slli t0, t0, 1
	xor t0, t0, t2
	slli t1, t1, 1
	or t1, t1, t3
	sd t0, 624(a5)
	sd t1, 632(a5)
	ld t2, 624(a5)
	sd t2, 656(a5)
	lbu s1, 16(a3)
	lbu t0, 17(a3)
	slli t0, t0, 8
	or s1, s1, t0
	lbu t0, 18(a3)
	slli t0, t0, 16
	or s1, s1, t0
	lbu t0, 19(a3)
	slli t0, t0, 24
	or s1, s1, t0
	lbu t1, 20(a3)
	lbu t0, 21(a3)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 22(a3)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 23(a3)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s1, s1, t1
	xor s1, s1, t2
	ld t2, 632(a5)
	sd t2, 664(a5)
	lbu s5, 24(a3)
	lbu t0, 25(a3)
	slli t0, t0, 8
	or s5, s5, t0
	lbu t0, 26(a3)
	slli t0, t0, 16
	or s5, s5, t0
	lbu t0, 27(a3)
	slli t0, t0, 24
	or s5, s5, t0
	lbu t1, 28(a3)
	lbu t0, 29(a3)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 30(a3)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 31(a3)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s5, s5, t1
	xor s5, s5, t2
	ld t0, 624(a5)
	ld t1, 632(a5)
	srli t2, t1, 63
	addi t3, zero, 0
	sub t2, t3, t2
	addi t3, zero, 135
	and t2, t2, t3
	srli t3, t0, 63
	slli t0, t0, 1
	xor t0, t0, t2
	slli t1, t1, 1
	or t1, t1, t3
	sd t0, 624(a5)
	sd t1, 632(a5)
	ld t2, 624(a5)
	sd t2, 672(a5)
	lbu s2, 32(a3)
	lbu t0, 33(a3)
	slli t0, t0, 8
	or s2, s2, t0
	lbu t0, 34(a3)
	slli t0, t0, 16
	or s2, s2, t0
	lbu t0, 35(a3)
	slli t0, t0, 24
	or s2, s2, t0
	lbu t1, 36(a3)
	lbu t0, 37(a3)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 38(a3)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 39(a3)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s2, s2, t1
	xor s2, s2, t2
	ld t2, 632(a5)
	sd t2, 680(a5)
	lbu s6, 40(a3)
	lbu t0, 41(a3)
	slli t0, t0, 8
	or s6, s6, t0
	lbu t0, 42(a3)
	slli t0, t0, 16
	or s6, s6, t0
	lbu t0, 43(a3)
	slli t0, t0, 24
	or s6, s6, t0
	lbu t1, 44(a3)
	lbu t0, 45(a3)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 46(a3)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 47(a3)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s6, s6, t1
	xor s6, s6, t2
	ld t0, 624(a5)
	ld t1, 632(a5)
	srli t2, t1, 63
	addi t3, zero, 0
	sub t2, t3, t2
	addi t3, zero, 135
	and t2, t2, t3
	srli t3, t0, 63
	slli t0, t0, 1
	xor t0, t0, t2
	slli t1, t1, 1
	or t1, t1, t3
	sd t0, 624(a5)
	sd t1, 632(a5)
	ld t2, 624(a5)
	sd t2, 688(a5)
	lbu s3, 48(a3)
	lbu t0, 49(a3)
	slli t0, t0, 8
	or s3, s3, t0
	lbu t0, 50(a3)
	slli t0, t0, 16
	or s3, s3, t0
	lbu t0, 51(a3)
	slli t0, t0, 24
	or s3, s3, t0
	lbu t1, 52(a3)
	lbu t0, 53(a3)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 54(a3)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 55(a3)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s3, s3, t1
	xor s3, s3, t2
	ld t2, 632(a5)
	sd t2, 696(a5)
	lbu s7, 56(a3)
	lbu t0, 57(a3)
	slli t0, t0, 8
	or s7, s7, t0
	lbu t0, 58(a3)
	slli t0, t0, 16
	or s7, s7, t0
	lbu t0, 59(a3)
	slli t0, t0, 24
	or s7, s7, t0
	lbu t1, 60(a3)
	lbu t0, 61(a3)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 62(a3)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 63(a3)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s7, s7, t1
	xor s7, s7, t2
	ld t0, 624(a5)
	ld t1, 632(a5)
	srli t2, t1, 63
	addi t3, zero, 0
	sub t2, t3, t2
	addi t3, zero, 135
	and t2, t2, t3
	srli t3, t0, 63
	slli t0, t0, 1
	xor t0, t0, t2
	slli t1, t1, 1
	or t1, t1, t3
	sd t0, 624(a5)
	sd t1, 632(a5)
210:
	j 28f
27:
	srli t0, a4, 2
	bnez t0, 215f
	ld t2, 624(a5)
	sd t2, 640(a5)
	ld s11, 0(a3)
	xor s11, s11, t2
	ld t2, 632(a5)
	sd t2, 648(a5)
	ld s4, 8(a3)
	xor s4, s4, t2
	ld t0, 624(a5)
	ld t1, 632(a5)
	srli t2, t1, 63
	addi t3, zero, 0
	sub t2, t3, t2
	addi t3, zero, 135
	and t2, t2, t3
	srli t3, t0, 63
	slli t0, t0, 1
	xor t0, t0, t2
	slli t1, t1, 1
	or t1, t1, t3
	sd t0, 624(a5)
	sd t1, 632(a5)
	addi t0, a4, -1
	bnez t0, 217f
	j 218f
217:
	ld t2, 624(a5)
	sd t2, 656(a5)
	ld s1, 16(a3)
	xor s1, s1, t2
	ld t2, 632(a5)
	sd t2, 664(a5)
	ld s5, 24(a3)
	xor s5, s5, t2
	ld t0, 624(a5)
	ld t1, 632(a5)
	srli t2, t1, 63
	addi t3, zero, 0
	sub t2, t3, t2
	addi t3, zero, 135
	and t2, t2, t3
	srli t3, t0, 63
	slli t0, t0, 1
	xor t0, t0, t2
	slli t1, t1, 1
	or t1, t1, t3
	sd t0, 624(a5)
	sd t1, 632(a5)
	addi t0, a4, -3
	beqz t0, 219f
	j 220f
219:
	ld t2, 624(a5)
	sd t2, 672(a5)
	ld s2, 32(a3)
	xor s2, s2, t2
	ld t2, 632(a5)
	sd t2, 680(a5)
	ld s6, 40(a3)
	xor s6, s6, t2
	ld t0, 624(a5)
	ld t1, 632(a5)
	srli t2, t1, 63
	addi t3, zero, 0
	sub t2, t3, t2
	addi t3, zero, 135
	and t2, t2, t3
	srli t3, t0, 63
	slli t0, t0, 1
	xor t0, t0, t2
	slli t1, t1, 1
	or t1, t1, t3
	sd t0, 624(a5)
	sd t1, 632(a5)
220:
218:
	j 216f
215:
	ld t2, 624(a5)
	sd t2, 640(a5)
	ld s11, 0(a3)
	xor s11, s11, t2
	ld t2, 632(a5)
	sd t2, 648(a5)
	ld s4, 8(a3)
	xor s4, s4, t2
	ld t0, 624(a5)
	ld t1, 632(a5)
	srli t2, t1, 63
	addi t3, zero, 0
	sub t2, t3, t2
	addi t3, zero, 135
	and t2, t2, t3
	srli t3, t0, 63
	slli t0, t0, 1
	xor t0, t0, t2
	slli t1, t1, 1
	or t1, t1, t3
	sd t0, 624(a5)
	sd t1, 632(a5)
	ld t2, 624(a5)
	sd t2, 656(a5)
	ld s1, 16(a3)
	xor s1, s1, t2
	ld t2, 632(a5)
	sd t2, 664(a5)
	ld s5, 24(a3)
	xor s5, s5, t2
	ld t0, 624(a5)
	ld t1, 632(a5)
	srli t2, t1, 63
	addi t3, zero, 0
	sub t2, t3, t2
	addi t3, zero, 135
	and t2, t2, t3
	srli t3, t0, 63
	slli t0, t0, 1
	xor t0, t0, t2
	slli t1, t1, 1
	or t1, t1, t3
	sd t0, 624(a5)
	sd t1, 632(a5)
	ld t2, 624(a5)
	sd t2, 672(a5)
	ld s2, 32(a3)
	xor s2, s2, t2
	ld t2, 632(a5)
	sd t2, 680(a5)
	ld s6, 40(a3)
	xor s6, s6, t2
	ld t0, 624(a5)
	ld t1, 632(a5)
	srli t2, t1, 63
	addi t3, zero, 0
	sub t2, t3, t2
	addi t3, zero, 135
	and t2, t2, t3
	srli t3, t0, 63
	slli t0, t0, 1
	xor t0, t0, t2
	slli t1, t1, 1
	or t1, t1, t3
	sd t0, 624(a5)
	sd t1, 632(a5)
	ld t2, 624(a5)
	sd t2, 688(a5)
	ld s3, 48(a3)
	xor s3, s3, t2
	ld t2, 632(a5)
	sd t2, 696(a5)
	ld s7, 56(a3)
	xor s7, s7, t2
	ld t0, 624(a5)
	ld t1, 632(a5)
	srli t2, t1, 63
	addi t3, zero, 0
	sub t2, t3, t2
	addi t3, zero, 135
	and t2, t2, t3
	srli t3, t0, 63
	slli t0, t0, 1
	xor t0, t0, t2
	slli t1, t1, 1
	or t1, t1, t3
	sd t0, 624(a5)
	sd t1, 632(a5)
216:
28:
	call {vg_aes_encrypt4}
	andi t0, a3, 7
	beqz t0, 221f
	srli t0, a4, 2
	bnez t0, 223f
	ld t2, 640(a5)
	xor t2, t2, s11
	sb t2, 0(a3)
	srli t0, t2, 8
	sb t0, 1(a3)
	srli t0, t2, 16
	sb t0, 2(a3)
	srli t0, t2, 24
	sb t0, 3(a3)
	srli t1, t2, 32
	sb t1, 4(a3)
	srli t0, t1, 8
	sb t0, 5(a3)
	srli t0, t1, 16
	sb t0, 6(a3)
	srli t0, t1, 24
	sb t0, 7(a3)
	ld t2, 648(a5)
	xor t2, t2, s4
	sb t2, 8(a3)
	srli t0, t2, 8
	sb t0, 9(a3)
	srli t0, t2, 16
	sb t0, 10(a3)
	srli t0, t2, 24
	sb t0, 11(a3)
	srli t1, t2, 32
	sb t1, 12(a3)
	srli t0, t1, 8
	sb t0, 13(a3)
	srli t0, t1, 16
	sb t0, 14(a3)
	srli t0, t1, 24
	sb t0, 15(a3)
	addi t0, a4, -1
	bnez t0, 225f
	j 226f
225:
	ld t2, 656(a5)
	xor t2, t2, s1
	sb t2, 16(a3)
	srli t0, t2, 8
	sb t0, 17(a3)
	srli t0, t2, 16
	sb t0, 18(a3)
	srli t0, t2, 24
	sb t0, 19(a3)
	srli t1, t2, 32
	sb t1, 20(a3)
	srli t0, t1, 8
	sb t0, 21(a3)
	srli t0, t1, 16
	sb t0, 22(a3)
	srli t0, t1, 24
	sb t0, 23(a3)
	ld t2, 664(a5)
	xor t2, t2, s5
	sb t2, 24(a3)
	srli t0, t2, 8
	sb t0, 25(a3)
	srli t0, t2, 16
	sb t0, 26(a3)
	srli t0, t2, 24
	sb t0, 27(a3)
	srli t1, t2, 32
	sb t1, 28(a3)
	srli t0, t1, 8
	sb t0, 29(a3)
	srli t0, t1, 16
	sb t0, 30(a3)
	srli t0, t1, 24
	sb t0, 31(a3)
	addi t0, a4, -3
	beqz t0, 227f
	j 228f
227:
	ld t2, 672(a5)
	xor t2, t2, s2
	sb t2, 32(a3)
	srli t0, t2, 8
	sb t0, 33(a3)
	srli t0, t2, 16
	sb t0, 34(a3)
	srli t0, t2, 24
	sb t0, 35(a3)
	srli t1, t2, 32
	sb t1, 36(a3)
	srli t0, t1, 8
	sb t0, 37(a3)
	srli t0, t1, 16
	sb t0, 38(a3)
	srli t0, t1, 24
	sb t0, 39(a3)
	ld t2, 680(a5)
	xor t2, t2, s6
	sb t2, 40(a3)
	srli t0, t2, 8
	sb t0, 41(a3)
	srli t0, t2, 16
	sb t0, 42(a3)
	srli t0, t2, 24
	sb t0, 43(a3)
	srli t1, t2, 32
	sb t1, 44(a3)
	srli t0, t1, 8
	sb t0, 45(a3)
	srli t0, t1, 16
	sb t0, 46(a3)
	srli t0, t1, 24
	sb t0, 47(a3)
228:
226:
	addi a4, zero, 0
	j 224f
223:
	ld t2, 640(a5)
	xor t2, t2, s11
	sb t2, 0(a3)
	srli t0, t2, 8
	sb t0, 1(a3)
	srli t0, t2, 16
	sb t0, 2(a3)
	srli t0, t2, 24
	sb t0, 3(a3)
	srli t1, t2, 32
	sb t1, 4(a3)
	srli t0, t1, 8
	sb t0, 5(a3)
	srli t0, t1, 16
	sb t0, 6(a3)
	srli t0, t1, 24
	sb t0, 7(a3)
	ld t2, 648(a5)
	xor t2, t2, s4
	sb t2, 8(a3)
	srli t0, t2, 8
	sb t0, 9(a3)
	srli t0, t2, 16
	sb t0, 10(a3)
	srli t0, t2, 24
	sb t0, 11(a3)
	srli t1, t2, 32
	sb t1, 12(a3)
	srli t0, t1, 8
	sb t0, 13(a3)
	srli t0, t1, 16
	sb t0, 14(a3)
	srli t0, t1, 24
	sb t0, 15(a3)
	ld t2, 656(a5)
	xor t2, t2, s1
	sb t2, 16(a3)
	srli t0, t2, 8
	sb t0, 17(a3)
	srli t0, t2, 16
	sb t0, 18(a3)
	srli t0, t2, 24
	sb t0, 19(a3)
	srli t1, t2, 32
	sb t1, 20(a3)
	srli t0, t1, 8
	sb t0, 21(a3)
	srli t0, t1, 16
	sb t0, 22(a3)
	srli t0, t1, 24
	sb t0, 23(a3)
	ld t2, 664(a5)
	xor t2, t2, s5
	sb t2, 24(a3)
	srli t0, t2, 8
	sb t0, 25(a3)
	srli t0, t2, 16
	sb t0, 26(a3)
	srli t0, t2, 24
	sb t0, 27(a3)
	srli t1, t2, 32
	sb t1, 28(a3)
	srli t0, t1, 8
	sb t0, 29(a3)
	srli t0, t1, 16
	sb t0, 30(a3)
	srli t0, t1, 24
	sb t0, 31(a3)
	ld t2, 672(a5)
	xor t2, t2, s2
	sb t2, 32(a3)
	srli t0, t2, 8
	sb t0, 33(a3)
	srli t0, t2, 16
	sb t0, 34(a3)
	srli t0, t2, 24
	sb t0, 35(a3)
	srli t1, t2, 32
	sb t1, 36(a3)
	srli t0, t1, 8
	sb t0, 37(a3)
	srli t0, t1, 16
	sb t0, 38(a3)
	srli t0, t1, 24
	sb t0, 39(a3)
	ld t2, 680(a5)
	xor t2, t2, s6
	sb t2, 40(a3)
	srli t0, t2, 8
	sb t0, 41(a3)
	srli t0, t2, 16
	sb t0, 42(a3)
	srli t0, t2, 24
	sb t0, 43(a3)
	srli t1, t2, 32
	sb t1, 44(a3)
	srli t0, t1, 8
	sb t0, 45(a3)
	srli t0, t1, 16
	sb t0, 46(a3)
	srli t0, t1, 24
	sb t0, 47(a3)
	ld t2, 688(a5)
	xor t2, t2, s3
	sb t2, 48(a3)
	srli t0, t2, 8
	sb t0, 49(a3)
	srli t0, t2, 16
	sb t0, 50(a3)
	srli t0, t2, 24
	sb t0, 51(a3)
	srli t1, t2, 32
	sb t1, 52(a3)
	srli t0, t1, 8
	sb t0, 53(a3)
	srli t0, t1, 16
	sb t0, 54(a3)
	srli t0, t1, 24
	sb t0, 55(a3)
	ld t2, 696(a5)
	xor t2, t2, s7
	sb t2, 56(a3)
	srli t0, t2, 8
	sb t0, 57(a3)
	srli t0, t2, 16
	sb t0, 58(a3)
	srli t0, t2, 24
	sb t0, 59(a3)
	srli t1, t2, 32
	sb t1, 60(a3)
	srli t0, t1, 8
	sb t0, 61(a3)
	srli t0, t1, 16
	sb t0, 62(a3)
	srli t0, t1, 24
	sb t0, 63(a3)
	addi a3, a3, 64
	addi a4, a4, -4
224:
	j 222f
221:
	srli t0, a4, 2
	bnez t0, 229f
	ld t2, 640(a5)
	xor t2, t2, s11
	sd t2, 0(a3)
	ld t2, 648(a5)
	xor t2, t2, s4
	sd t2, 8(a3)
	addi t0, a4, -1
	bnez t0, 231f
	j 232f
231:
	ld t2, 656(a5)
	xor t2, t2, s1
	sd t2, 16(a3)
	ld t2, 664(a5)
	xor t2, t2, s5
	sd t2, 24(a3)
	addi t0, a4, -3
	beqz t0, 233f
	j 234f
233:
	ld t2, 672(a5)
	xor t2, t2, s2
	sd t2, 32(a3)
	ld t2, 680(a5)
	xor t2, t2, s6
	sd t2, 40(a3)
234:
232:
	addi a4, zero, 0
	j 230f
229:
	ld t2, 640(a5)
	xor t2, t2, s11
	sd t2, 0(a3)
	ld t2, 648(a5)
	xor t2, t2, s4
	sd t2, 8(a3)
	ld t2, 656(a5)
	xor t2, t2, s1
	sd t2, 16(a3)
	ld t2, 664(a5)
	xor t2, t2, s5
	sd t2, 24(a3)
	ld t2, 672(a5)
	xor t2, t2, s2
	sd t2, 32(a3)
	ld t2, 680(a5)
	xor t2, t2, s6
	sd t2, 40(a3)
	ld t2, 688(a5)
	xor t2, t2, s3
	sd t2, 48(a3)
	ld t2, 696(a5)
	xor t2, t2, s7
	sd t2, 56(a3)
	addi a3, a3, 64
	addi a4, a4, -4
230:
222:
	bnez a4, 26b
	ld s11, 624(a5)
	ld s4, 632(a5)
	addi ra, a2, 0
	sb s11, 0(ra)
	srli t0, s11, 8
	sb t0, 1(ra)
	srli t0, s11, 16
	sb t0, 2(ra)
	srli t0, s11, 24
	sb t0, 3(ra)
	srli t1, s11, 32
	sb t1, 4(ra)
	srli t0, t1, 8
	sb t0, 5(ra)
	srli t0, t1, 16
	sb t0, 6(ra)
	srli t0, t1, 24
	sb t0, 7(ra)
	sb s4, 8(ra)
	srli t0, s4, 8
	sb t0, 9(ra)
	srli t0, s4, 16
	sb t0, 10(ra)
	srli t0, s4, 24
	sb t0, 11(ra)
	srli t1, s4, 32
	sb t1, 12(ra)
	srli t0, t1, 8
	sb t0, 13(ra)
	srli t0, t1, 16
	sb t0, 14(ra)
	srli t0, t1, 24
	sb t0, 15(ra)
	ld ra, 496(a5)
	ld s1, 328(a5)
	ld s2, 336(a5)
	ld s3, 344(a5)
	ld s4, 352(a5)
	ld s5, 360(a5)
	ld s6, 368(a5)
	ld s7, 376(a5)
	ld s8, 384(a5)
	ld s9, 392(a5)
	ld s10, 400(a5)
	ld s11, 408(a5)
20:
	ret
	.p2align 6
	.option pop
