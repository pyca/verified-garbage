// The functions of `src/internal/vg_aes_ctr32.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_ctr32:
	.option push
	.option arch, +m, +c
	addi a5, a5, 7
	andi a5, a5, -8
	sd ra, 496(a5)
	sd s0, 320(a5)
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
	lbu t0, 0(a2)
	lbu t1, 1(a2)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 2(a2)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 3(a2)
	slli t1, t1, 24
	or t0, t0, t1
	lbu t2, 4(a2)
	lbu t1, 5(a2)
	slli t1, t1, 8
	or t2, t2, t1
	lbu t1, 6(a2)
	slli t1, t1, 16
	or t2, t2, t1
	lbu t1, 7(a2)
	slli t1, t1, 24
	or t2, t2, t1
	slli t2, t2, 32
	or t0, t0, t2
	sd t0, 472(a5)
	lbu t0, 8(a2)
	lbu t1, 9(a2)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 10(a2)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 11(a2)
	slli t1, t1, 24
	or t0, t0, t1
	sd t0, 480(a5)
	lbu t0, 12(a2)
	slli t0, t0, 24
	lbu t1, 13(a2)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 14(a2)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 15(a2)
	or t0, t0, t1
	sd t0, 488(a5)
	add t0, t0, a4
	srli t1, t0, 24
	sb t1, 12(a2)
	srli t1, t0, 16
	sb t1, 13(a2)
	srli t1, t0, 8
	sb t1, 14(a2)
	srli t1, t0, 0
	sb t1, 15(a2)
	slli t0, a1, 4
	add a0, a0, t0
	addi a2, a5, 1920
	addi a1, a1, 1
20:
	andi t0, a1, 1
	bnez t0, 21f
	lbu s0, 0(a0)
	lbu t0, 13(a0)
	slli t0, t0, 8
	or s0, s0, t0
	lbu t0, 10(a0)
	slli t0, t0, 16
	or s0, s0, t0
	lbu t0, 7(a0)
	slli t0, t0, 24
	or s0, s0, t0
	lbu t0, 4(a0)
	slli t0, t0, 32
	or s0, s0, t0
	lbu t0, 1(a0)
	slli t0, t0, 40
	or s0, s0, t0
	lbu t0, 14(a0)
	slli t0, t0, 48
	or s0, s0, t0
	lbu t0, 11(a0)
	slli t0, t0, 56
	or s0, s0, t0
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
	j 22f
21:
	lbu s0, 0(a0)
	lbu t0, 1(a0)
	slli t0, t0, 8
	or s0, s0, t0
	lbu t0, 2(a0)
	slli t0, t0, 16
	or s0, s0, t0
	lbu t0, 3(a0)
	slli t0, t0, 24
	or s0, s0, t0
	lbu t0, 4(a0)
	slli t0, t0, 32
	or s0, s0, t0
	lbu t0, 5(a0)
	slli t0, t0, 40
	or s0, s0, t0
	lbu t0, 6(a0)
	slli t0, t0, 48
	or s0, s0, t0
	lbu t0, 7(a0)
	slli t0, t0, 56
	or s0, s0, t0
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
22:
	ld t1, 440(a5)
	srli t0, s0, 8
	xor t0, t0, s4
	and t0, t0, t1
	xor s4, s4, t0
	slli t0, t0, 8
	xor s0, s0, t0
	ld t1, 448(a5)
	srli t0, s0, 16
	xor t0, t0, s4
	and t0, t0, t1
	xor s4, s4, t0
	slli t0, t0, 16
	xor s0, s0, t0
	ld t1, 456(a5)
	srli t0, s0, 32
	xor t0, t0, s4
	and t0, t0, t1
	xor s4, s4, t0
	slli t0, t0, 32
	xor s0, s0, t0
	ld t1, 432(a5)
	srli t0, s0, 4
	xor t0, t0, s4
	and t0, t0, t1
	xor s4, s4, t0
	slli t0, t0, 4
	xor s0, s0, t0
	ld t1, 424(a5)
	srli t0, s0, 2
	xor t0, t0, s0
	and t0, t0, t1
	xor s2, s0, t0
	slli t0, t0, 2
	xor s0, s0, t0
	srli t0, s4, 2
	xor t0, t0, s4
	and t0, t0, t1
	xor s6, s4, t0
	slli t0, t0, 2
	xor s4, s4, t0
	ld t1, 416(a5)
	srli t0, s0, 1
	xor t0, t0, s0
	and t0, t0, t1
	xor s1, s0, t0
	slli t0, t0, 1
	xor s0, s0, t0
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
	bnez t0, 23f
	j 24f
23:
	xori s0, s0, -1
	xori s1, s1, -1
	xori s5, s5, -1
	xori s6, s6, -1
24:
	sd s0, 0(a2)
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
	bnez a1, 20b
	addi a0, a2, 64
	beqz a4, 25f
	andi t0, a3, 7
	beqz t0, 27f
29:
	ld s0, 472(a5)
	ld t0, 488(a5)
	addi t0, t0, 0
	srli t1, t0, 24
	sb t1, 484(a5)
	srli t1, t0, 16
	sb t1, 485(a5)
	srli t1, t0, 8
	sb t1, 486(a5)
	srli t1, t0, 0
	sb t1, 487(a5)
	ld s4, 480(a5)
	ld s1, 472(a5)
	ld t0, 488(a5)
	addi t0, t0, 1
	srli t1, t0, 24
	sb t1, 484(a5)
	srli t1, t0, 16
	sb t1, 485(a5)
	srli t1, t0, 8
	sb t1, 486(a5)
	srli t1, t0, 0
	sb t1, 487(a5)
	ld s5, 480(a5)
	ld s2, 472(a5)
	ld t0, 488(a5)
	addi t0, t0, 2
	srli t1, t0, 24
	sb t1, 484(a5)
	srli t1, t0, 16
	sb t1, 485(a5)
	srli t1, t0, 8
	sb t1, 486(a5)
	srli t1, t0, 0
	sb t1, 487(a5)
	ld s6, 480(a5)
	ld s3, 472(a5)
	ld t0, 488(a5)
	addi t0, t0, 3
	srli t1, t0, 24
	sb t1, 484(a5)
	srli t1, t0, 16
	sb t1, 485(a5)
	srli t1, t0, 8
	sb t1, 486(a5)
	srli t1, t0, 0
	sb t1, 487(a5)
	ld s7, 480(a5)
	ld t0, 488(a5)
	addi t0, t0, 4
	sd t0, 488(a5)
	call {vg_aes_ctr_encrypt4}
	srli t0, a4, 2
	bnez t0, 210f
	lbu t0, 0(a3)
	lbu t1, 1(a3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 2(a3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 3(a3)
	slli t1, t1, 24
	or t0, t0, t1
	lbu t2, 4(a3)
	lbu t1, 5(a3)
	slli t1, t1, 8
	or t2, t2, t1
	lbu t1, 6(a3)
	slli t1, t1, 16
	or t2, t2, t1
	lbu t1, 7(a3)
	slli t1, t1, 24
	or t2, t2, t1
	slli t2, t2, 32
	or t0, t0, t2
	xor t0, t0, s0
	sb t0, 0(a3)
	srli t1, t0, 8
	sb t1, 1(a3)
	srli t1, t0, 16
	sb t1, 2(a3)
	srli t1, t0, 24
	sb t1, 3(a3)
	srli t2, t0, 32
	sb t2, 4(a3)
	srli t1, t2, 8
	sb t1, 5(a3)
	srli t1, t2, 16
	sb t1, 6(a3)
	srli t1, t2, 24
	sb t1, 7(a3)
	lbu t0, 8(a3)
	lbu t1, 9(a3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 10(a3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 11(a3)
	slli t1, t1, 24
	or t0, t0, t1
	lbu t2, 12(a3)
	lbu t1, 13(a3)
	slli t1, t1, 8
	or t2, t2, t1
	lbu t1, 14(a3)
	slli t1, t1, 16
	or t2, t2, t1
	lbu t1, 15(a3)
	slli t1, t1, 24
	or t2, t2, t1
	slli t2, t2, 32
	or t0, t0, t2
	xor t0, t0, s4
	sb t0, 8(a3)
	srli t1, t0, 8
	sb t1, 9(a3)
	srli t1, t0, 16
	sb t1, 10(a3)
	srli t1, t0, 24
	sb t1, 11(a3)
	srli t2, t0, 32
	sb t2, 12(a3)
	srli t1, t2, 8
	sb t1, 13(a3)
	srli t1, t2, 16
	sb t1, 14(a3)
	srli t1, t2, 24
	sb t1, 15(a3)
	addi t0, a4, -1
	bnez t0, 212f
	j 213f
212:
	lbu t0, 16(a3)
	lbu t1, 17(a3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 18(a3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 19(a3)
	slli t1, t1, 24
	or t0, t0, t1
	lbu t2, 20(a3)
	lbu t1, 21(a3)
	slli t1, t1, 8
	or t2, t2, t1
	lbu t1, 22(a3)
	slli t1, t1, 16
	or t2, t2, t1
	lbu t1, 23(a3)
	slli t1, t1, 24
	or t2, t2, t1
	slli t2, t2, 32
	or t0, t0, t2
	xor t0, t0, s1
	sb t0, 16(a3)
	srli t1, t0, 8
	sb t1, 17(a3)
	srli t1, t0, 16
	sb t1, 18(a3)
	srli t1, t0, 24
	sb t1, 19(a3)
	srli t2, t0, 32
	sb t2, 20(a3)
	srli t1, t2, 8
	sb t1, 21(a3)
	srli t1, t2, 16
	sb t1, 22(a3)
	srli t1, t2, 24
	sb t1, 23(a3)
	lbu t0, 24(a3)
	lbu t1, 25(a3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 26(a3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 27(a3)
	slli t1, t1, 24
	or t0, t0, t1
	lbu t2, 28(a3)
	lbu t1, 29(a3)
	slli t1, t1, 8
	or t2, t2, t1
	lbu t1, 30(a3)
	slli t1, t1, 16
	or t2, t2, t1
	lbu t1, 31(a3)
	slli t1, t1, 24
	or t2, t2, t1
	slli t2, t2, 32
	or t0, t0, t2
	xor t0, t0, s5
	sb t0, 24(a3)
	srli t1, t0, 8
	sb t1, 25(a3)
	srli t1, t0, 16
	sb t1, 26(a3)
	srli t1, t0, 24
	sb t1, 27(a3)
	srli t2, t0, 32
	sb t2, 28(a3)
	srli t1, t2, 8
	sb t1, 29(a3)
	srli t1, t2, 16
	sb t1, 30(a3)
	srli t1, t2, 24
	sb t1, 31(a3)
	addi t0, a4, -3
	beqz t0, 214f
	j 215f
214:
	lbu t0, 32(a3)
	lbu t1, 33(a3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 34(a3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 35(a3)
	slli t1, t1, 24
	or t0, t0, t1
	lbu t2, 36(a3)
	lbu t1, 37(a3)
	slli t1, t1, 8
	or t2, t2, t1
	lbu t1, 38(a3)
	slli t1, t1, 16
	or t2, t2, t1
	lbu t1, 39(a3)
	slli t1, t1, 24
	or t2, t2, t1
	slli t2, t2, 32
	or t0, t0, t2
	xor t0, t0, s2
	sb t0, 32(a3)
	srli t1, t0, 8
	sb t1, 33(a3)
	srli t1, t0, 16
	sb t1, 34(a3)
	srli t1, t0, 24
	sb t1, 35(a3)
	srli t2, t0, 32
	sb t2, 36(a3)
	srli t1, t2, 8
	sb t1, 37(a3)
	srli t1, t2, 16
	sb t1, 38(a3)
	srli t1, t2, 24
	sb t1, 39(a3)
	lbu t0, 40(a3)
	lbu t1, 41(a3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 42(a3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 43(a3)
	slli t1, t1, 24
	or t0, t0, t1
	lbu t2, 44(a3)
	lbu t1, 45(a3)
	slli t1, t1, 8
	or t2, t2, t1
	lbu t1, 46(a3)
	slli t1, t1, 16
	or t2, t2, t1
	lbu t1, 47(a3)
	slli t1, t1, 24
	or t2, t2, t1
	slli t2, t2, 32
	or t0, t0, t2
	xor t0, t0, s6
	sb t0, 40(a3)
	srli t1, t0, 8
	sb t1, 41(a3)
	srli t1, t0, 16
	sb t1, 42(a3)
	srli t1, t0, 24
	sb t1, 43(a3)
	srli t2, t0, 32
	sb t2, 44(a3)
	srli t1, t2, 8
	sb t1, 45(a3)
	srli t1, t2, 16
	sb t1, 46(a3)
	srli t1, t2, 24
	sb t1, 47(a3)
215:
213:
	addi a4, zero, 0
	j 211f
210:
	lbu t0, 0(a3)
	lbu t1, 1(a3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 2(a3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 3(a3)
	slli t1, t1, 24
	or t0, t0, t1
	lbu t2, 4(a3)
	lbu t1, 5(a3)
	slli t1, t1, 8
	or t2, t2, t1
	lbu t1, 6(a3)
	slli t1, t1, 16
	or t2, t2, t1
	lbu t1, 7(a3)
	slli t1, t1, 24
	or t2, t2, t1
	slli t2, t2, 32
	or t0, t0, t2
	xor t0, t0, s0
	sb t0, 0(a3)
	srli t1, t0, 8
	sb t1, 1(a3)
	srli t1, t0, 16
	sb t1, 2(a3)
	srli t1, t0, 24
	sb t1, 3(a3)
	srli t2, t0, 32
	sb t2, 4(a3)
	srli t1, t2, 8
	sb t1, 5(a3)
	srli t1, t2, 16
	sb t1, 6(a3)
	srli t1, t2, 24
	sb t1, 7(a3)
	lbu t0, 8(a3)
	lbu t1, 9(a3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 10(a3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 11(a3)
	slli t1, t1, 24
	or t0, t0, t1
	lbu t2, 12(a3)
	lbu t1, 13(a3)
	slli t1, t1, 8
	or t2, t2, t1
	lbu t1, 14(a3)
	slli t1, t1, 16
	or t2, t2, t1
	lbu t1, 15(a3)
	slli t1, t1, 24
	or t2, t2, t1
	slli t2, t2, 32
	or t0, t0, t2
	xor t0, t0, s4
	sb t0, 8(a3)
	srli t1, t0, 8
	sb t1, 9(a3)
	srli t1, t0, 16
	sb t1, 10(a3)
	srli t1, t0, 24
	sb t1, 11(a3)
	srli t2, t0, 32
	sb t2, 12(a3)
	srli t1, t2, 8
	sb t1, 13(a3)
	srli t1, t2, 16
	sb t1, 14(a3)
	srli t1, t2, 24
	sb t1, 15(a3)
	lbu t0, 16(a3)
	lbu t1, 17(a3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 18(a3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 19(a3)
	slli t1, t1, 24
	or t0, t0, t1
	lbu t2, 20(a3)
	lbu t1, 21(a3)
	slli t1, t1, 8
	or t2, t2, t1
	lbu t1, 22(a3)
	slli t1, t1, 16
	or t2, t2, t1
	lbu t1, 23(a3)
	slli t1, t1, 24
	or t2, t2, t1
	slli t2, t2, 32
	or t0, t0, t2
	xor t0, t0, s1
	sb t0, 16(a3)
	srli t1, t0, 8
	sb t1, 17(a3)
	srli t1, t0, 16
	sb t1, 18(a3)
	srli t1, t0, 24
	sb t1, 19(a3)
	srli t2, t0, 32
	sb t2, 20(a3)
	srli t1, t2, 8
	sb t1, 21(a3)
	srli t1, t2, 16
	sb t1, 22(a3)
	srli t1, t2, 24
	sb t1, 23(a3)
	lbu t0, 24(a3)
	lbu t1, 25(a3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 26(a3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 27(a3)
	slli t1, t1, 24
	or t0, t0, t1
	lbu t2, 28(a3)
	lbu t1, 29(a3)
	slli t1, t1, 8
	or t2, t2, t1
	lbu t1, 30(a3)
	slli t1, t1, 16
	or t2, t2, t1
	lbu t1, 31(a3)
	slli t1, t1, 24
	or t2, t2, t1
	slli t2, t2, 32
	or t0, t0, t2
	xor t0, t0, s5
	sb t0, 24(a3)
	srli t1, t0, 8
	sb t1, 25(a3)
	srli t1, t0, 16
	sb t1, 26(a3)
	srli t1, t0, 24
	sb t1, 27(a3)
	srli t2, t0, 32
	sb t2, 28(a3)
	srli t1, t2, 8
	sb t1, 29(a3)
	srli t1, t2, 16
	sb t1, 30(a3)
	srli t1, t2, 24
	sb t1, 31(a3)
	lbu t0, 32(a3)
	lbu t1, 33(a3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 34(a3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 35(a3)
	slli t1, t1, 24
	or t0, t0, t1
	lbu t2, 36(a3)
	lbu t1, 37(a3)
	slli t1, t1, 8
	or t2, t2, t1
	lbu t1, 38(a3)
	slli t1, t1, 16
	or t2, t2, t1
	lbu t1, 39(a3)
	slli t1, t1, 24
	or t2, t2, t1
	slli t2, t2, 32
	or t0, t0, t2
	xor t0, t0, s2
	sb t0, 32(a3)
	srli t1, t0, 8
	sb t1, 33(a3)
	srli t1, t0, 16
	sb t1, 34(a3)
	srli t1, t0, 24
	sb t1, 35(a3)
	srli t2, t0, 32
	sb t2, 36(a3)
	srli t1, t2, 8
	sb t1, 37(a3)
	srli t1, t2, 16
	sb t1, 38(a3)
	srli t1, t2, 24
	sb t1, 39(a3)
	lbu t0, 40(a3)
	lbu t1, 41(a3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 42(a3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 43(a3)
	slli t1, t1, 24
	or t0, t0, t1
	lbu t2, 44(a3)
	lbu t1, 45(a3)
	slli t1, t1, 8
	or t2, t2, t1
	lbu t1, 46(a3)
	slli t1, t1, 16
	or t2, t2, t1
	lbu t1, 47(a3)
	slli t1, t1, 24
	or t2, t2, t1
	slli t2, t2, 32
	or t0, t0, t2
	xor t0, t0, s6
	sb t0, 40(a3)
	srli t1, t0, 8
	sb t1, 41(a3)
	srli t1, t0, 16
	sb t1, 42(a3)
	srli t1, t0, 24
	sb t1, 43(a3)
	srli t2, t0, 32
	sb t2, 44(a3)
	srli t1, t2, 8
	sb t1, 45(a3)
	srli t1, t2, 16
	sb t1, 46(a3)
	srli t1, t2, 24
	sb t1, 47(a3)
	lbu t0, 48(a3)
	lbu t1, 49(a3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 50(a3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 51(a3)
	slli t1, t1, 24
	or t0, t0, t1
	lbu t2, 52(a3)
	lbu t1, 53(a3)
	slli t1, t1, 8
	or t2, t2, t1
	lbu t1, 54(a3)
	slli t1, t1, 16
	or t2, t2, t1
	lbu t1, 55(a3)
	slli t1, t1, 24
	or t2, t2, t1
	slli t2, t2, 32
	or t0, t0, t2
	xor t0, t0, s3
	sb t0, 48(a3)
	srli t1, t0, 8
	sb t1, 49(a3)
	srli t1, t0, 16
	sb t1, 50(a3)
	srli t1, t0, 24
	sb t1, 51(a3)
	srli t2, t0, 32
	sb t2, 52(a3)
	srli t1, t2, 8
	sb t1, 53(a3)
	srli t1, t2, 16
	sb t1, 54(a3)
	srli t1, t2, 24
	sb t1, 55(a3)
	lbu t0, 56(a3)
	lbu t1, 57(a3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 58(a3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 59(a3)
	slli t1, t1, 24
	or t0, t0, t1
	lbu t2, 60(a3)
	lbu t1, 61(a3)
	slli t1, t1, 8
	or t2, t2, t1
	lbu t1, 62(a3)
	slli t1, t1, 16
	or t2, t2, t1
	lbu t1, 63(a3)
	slli t1, t1, 24
	or t2, t2, t1
	slli t2, t2, 32
	or t0, t0, t2
	xor t0, t0, s7
	sb t0, 56(a3)
	srli t1, t0, 8
	sb t1, 57(a3)
	srli t1, t0, 16
	sb t1, 58(a3)
	srli t1, t0, 24
	sb t1, 59(a3)
	srli t2, t0, 32
	sb t2, 60(a3)
	srli t1, t2, 8
	sb t1, 61(a3)
	srli t1, t2, 16
	sb t1, 62(a3)
	srli t1, t2, 24
	sb t1, 63(a3)
	addi a3, a3, 64
	addi a4, a4, -4
211:
	bnez a4, 29b
	j 28f
27:
216:
	ld s0, 472(a5)
	ld t0, 488(a5)
	addi t0, t0, 0
	srli t1, t0, 24
	sb t1, 484(a5)
	srli t1, t0, 16
	sb t1, 485(a5)
	srli t1, t0, 8
	sb t1, 486(a5)
	srli t1, t0, 0
	sb t1, 487(a5)
	ld s4, 480(a5)
	ld s1, 472(a5)
	ld t0, 488(a5)
	addi t0, t0, 1
	srli t1, t0, 24
	sb t1, 484(a5)
	srli t1, t0, 16
	sb t1, 485(a5)
	srli t1, t0, 8
	sb t1, 486(a5)
	srli t1, t0, 0
	sb t1, 487(a5)
	ld s5, 480(a5)
	ld s2, 472(a5)
	ld t0, 488(a5)
	addi t0, t0, 2
	srli t1, t0, 24
	sb t1, 484(a5)
	srli t1, t0, 16
	sb t1, 485(a5)
	srli t1, t0, 8
	sb t1, 486(a5)
	srli t1, t0, 0
	sb t1, 487(a5)
	ld s6, 480(a5)
	ld s3, 472(a5)
	ld t0, 488(a5)
	addi t0, t0, 3
	srli t1, t0, 24
	sb t1, 484(a5)
	srli t1, t0, 16
	sb t1, 485(a5)
	srli t1, t0, 8
	sb t1, 486(a5)
	srli t1, t0, 0
	sb t1, 487(a5)
	ld s7, 480(a5)
	ld t0, 488(a5)
	addi t0, t0, 4
	sd t0, 488(a5)
	call {vg_aes_ctr_encrypt4}
	srli t0, a4, 2
	bnez t0, 217f
	ld t0, 0(a3)
	xor t0, t0, s0
	sd t0, 0(a3)
	ld t0, 8(a3)
	xor t0, t0, s4
	sd t0, 8(a3)
	addi t0, a4, -1
	bnez t0, 219f
	j 220f
219:
	ld t0, 16(a3)
	xor t0, t0, s1
	sd t0, 16(a3)
	ld t0, 24(a3)
	xor t0, t0, s5
	sd t0, 24(a3)
	addi t0, a4, -3
	beqz t0, 221f
	j 222f
221:
	ld t0, 32(a3)
	xor t0, t0, s2
	sd t0, 32(a3)
	ld t0, 40(a3)
	xor t0, t0, s6
	sd t0, 40(a3)
222:
220:
	addi a4, zero, 0
	j 218f
217:
	ld t0, 0(a3)
	xor t0, t0, s0
	sd t0, 0(a3)
	ld t0, 8(a3)
	xor t0, t0, s4
	sd t0, 8(a3)
	ld t0, 16(a3)
	xor t0, t0, s1
	sd t0, 16(a3)
	ld t0, 24(a3)
	xor t0, t0, s5
	sd t0, 24(a3)
	ld t0, 32(a3)
	xor t0, t0, s2
	sd t0, 32(a3)
	ld t0, 40(a3)
	xor t0, t0, s6
	sd t0, 40(a3)
	ld t0, 48(a3)
	xor t0, t0, s3
	sd t0, 48(a3)
	ld t0, 56(a3)
	xor t0, t0, s7
	sd t0, 56(a3)
	addi a3, a3, 64
	addi a4, a4, -4
218:
	bnez a4, 216b
28:
	j 26f
25:
26:
	ld s0, 320(a5)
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
	ld ra, 496(a5)
	ret
	.option pop
