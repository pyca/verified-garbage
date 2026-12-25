// The functions of `src/internal/vg_aes_decrypt_blocks.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_decrypt_blocks:
	.option push
	.option arch, +m, +c
	addi a5, a4, 0
	addi a4, a3, 0
	addi a3, a2, 0
	addi a5, a5, 7
	andi a5, a5, -8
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
	slli t0, a1, 4
	add a0, a0, t0
	addi a2, a5, 1920
	addi a1, a1, 1
20:
	andi t0, a1, 1
	bnez t0, 21f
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
	j 22f
21:
	andi t0, a0, 7
	beqz t0, 23f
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
	j 24f
23:
	ld s11, 0(a0)
	ld s4, 8(a0)
24:
22:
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
	bnez t0, 25f
	j 26f
25:
	xori s11, s11, -1
	xori s1, s1, -1
	xori s5, s5, -1
	xori s6, s6, -1
26:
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
	bnez a1, 20b
	addi a0, a2, 64
	beqz a4, 27f
28:
	srli t0, a4, 2
	andi t1, a3, 7
	bnez t1, 29f
	bnez t0, 211f
	ld s11, 0(a3)
	ld s4, 8(a3)
	addi t0, a4, -1
	bnez t0, 213f
	j 214f
213:
	ld s1, 16(a3)
	ld s5, 24(a3)
	addi t0, a4, -3
	beqz t0, 215f
	j 216f
215:
	ld s2, 32(a3)
	ld s6, 40(a3)
216:
214:
	j 212f
211:
	ld s11, 0(a3)
	ld s4, 8(a3)
	ld s1, 16(a3)
	ld s5, 24(a3)
	ld s2, 32(a3)
	ld s6, 40(a3)
	ld s3, 48(a3)
	ld s7, 56(a3)
212:
	j 210f
29:
	bnez t0, 217f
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
	addi t0, a4, -1
	bnez t0, 219f
	j 220f
219:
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
	addi t0, a4, -3
	beqz t0, 221f
	j 222f
221:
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
222:
220:
	j 218f
217:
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
218:
210:
	ld t1, 440(a5)
	srli t0, s11, 8
	xor t0, t0, s4
	and t0, t0, t1
	xor s4, s4, t0
	slli t0, t0, 8
	xor s11, s11, t0
	srli t0, s1, 8
	xor t0, t0, s5
	and t0, t0, t1
	xor s5, s5, t0
	slli t0, t0, 8
	xor s1, s1, t0
	srli t0, s2, 8
	xor t0, t0, s6
	and t0, t0, t1
	xor s6, s6, t0
	slli t0, t0, 8
	xor s2, s2, t0
	srli t0, s3, 8
	xor t0, t0, s7
	and t0, t0, t1
	xor s7, s7, t0
	slli t0, t0, 8
	xor s3, s3, t0
	ld t1, 448(a5)
	srli t0, s11, 16
	xor t0, t0, s4
	and t0, t0, t1
	xor s4, s4, t0
	slli t0, t0, 16
	xor s11, s11, t0
	srli t0, s1, 16
	xor t0, t0, s5
	and t0, t0, t1
	xor s5, s5, t0
	slli t0, t0, 16
	xor s1, s1, t0
	srli t0, s2, 16
	xor t0, t0, s6
	and t0, t0, t1
	xor s6, s6, t0
	slli t0, t0, 16
	xor s2, s2, t0
	srli t0, s3, 16
	xor t0, t0, s7
	and t0, t0, t1
	xor s7, s7, t0
	slli t0, t0, 16
	xor s3, s3, t0
	ld t1, 456(a5)
	srli t0, s11, 32
	xor t0, t0, s4
	and t0, t0, t1
	xor s4, s4, t0
	slli t0, t0, 32
	xor s11, s11, t0
	srli t0, s1, 32
	xor t0, t0, s5
	and t0, t0, t1
	xor s5, s5, t0
	slli t0, t0, 32
	xor s1, s1, t0
	srli t0, s2, 32
	xor t0, t0, s6
	and t0, t0, t1
	xor s6, s6, t0
	slli t0, t0, 32
	xor s2, s2, t0
	srli t0, s3, 32
	xor t0, t0, s7
	and t0, t0, t1
	xor s7, s7, t0
	slli t0, t0, 32
	xor s3, s3, t0
	ld t1, 432(a5)
	srli t0, s11, 4
	xor t0, t0, s4
	and t0, t0, t1
	xor s4, s4, t0
	slli t0, t0, 4
	xor s11, s11, t0
	srli t0, s1, 4
	xor t0, t0, s5
	and t0, t0, t1
	xor s5, s5, t0
	slli t0, t0, 4
	xor s1, s1, t0
	srli t0, s2, 4
	xor t0, t0, s6
	and t0, t0, t1
	xor s6, s6, t0
	slli t0, t0, 4
	xor s2, s2, t0
	srli t0, s3, 4
	xor t0, t0, s7
	and t0, t0, t1
	xor s7, s7, t0
	slli t0, t0, 4
	xor s3, s3, t0
	ld t1, 424(a5)
	srli t0, s11, 2
	xor t0, t0, s2
	and t0, t0, t1
	xor s2, s2, t0
	slli t0, t0, 2
	xor s11, s11, t0
	srli t0, s1, 2
	xor t0, t0, s3
	and t0, t0, t1
	xor s3, s3, t0
	slli t0, t0, 2
	xor s1, s1, t0
	srli t0, s4, 2
	xor t0, t0, s6
	and t0, t0, t1
	xor s6, s6, t0
	slli t0, t0, 2
	xor s4, s4, t0
	srli t0, s5, 2
	xor t0, t0, s7
	and t0, t0, t1
	xor s7, s7, t0
	slli t0, t0, 2
	xor s5, s5, t0
	ld t1, 416(a5)
	srli t0, s11, 1
	xor t0, t0, s1
	and t0, t0, t1
	xor s1, s1, t0
	slli t0, t0, 1
	xor s11, s11, t0
	srli t0, s2, 1
	xor t0, t0, s3
	and t0, t0, t1
	xor s3, s3, t0
	slli t0, t0, 1
	xor s2, s2, t0
	srli t0, s4, 1
	xor t0, t0, s5
	and t0, t0, t1
	xor s5, s5, t0
	slli t0, t0, 1
	xor s4, s4, t0
	srli t0, s6, 1
	xor t0, t0, s7
	and t0, t0, t1
	xor s7, s7, t0
	slli t0, t0, 1
	xor s6, s6, t0
	addi a1, a5, 1920
	ld t0, 0(a1)
	xor s11, s11, t0
	ld t0, 8(a1)
	xor s1, s1, t0
	ld t0, 16(a1)
	xor s2, s2, t0
	ld t0, 24(a1)
	xor s3, s3, t0
	ld t0, 32(a1)
	xor s4, s4, t0
	ld t0, 40(a1)
	xor s5, s5, t0
	ld t0, 48(a1)
	xor s6, s6, t0
	ld t0, 56(a1)
	xor s7, s7, t0
223:
	addi a1, a1, -64
	ld a6, 536(a5)
	srli t0, s11, 8
	xor t0, t0, s11
	and t0, t0, a6
	xor s11, s11, t0
	slli t0, t0, 8
	xor s11, s11, t0
	srli t0, s1, 8
	xor t0, t0, s1
	and t0, t0, a6
	xor s1, s1, t0
	slli t0, t0, 8
	xor s1, s1, t0
	srli t0, s2, 8
	xor t0, t0, s2
	and t0, t0, a6
	xor s2, s2, t0
	slli t0, t0, 8
	xor s2, s2, t0
	srli t0, s3, 8
	xor t0, t0, s3
	and t0, t0, a6
	xor s3, s3, t0
	slli t0, t0, 8
	xor s3, s3, t0
	srli t0, s4, 8
	xor t0, t0, s4
	and t0, t0, a6
	xor s4, s4, t0
	slli t0, t0, 8
	xor s4, s4, t0
	srli t0, s5, 8
	xor t0, t0, s5
	and t0, t0, a6
	xor s5, s5, t0
	slli t0, t0, 8
	xor s5, s5, t0
	srli t0, s6, 8
	xor t0, t0, s6
	and t0, t0, a6
	xor s6, s6, t0
	slli t0, t0, 8
	xor s6, s6, t0
	srli t0, s7, 8
	xor t0, t0, s7
	and t0, t0, a6
	xor s7, s7, t0
	slli t0, t0, 8
	xor s7, s7, t0
	xor t2, s5, s4
	xor s1, t2, s1
	xor t1, s1, s6
	xor s5, t1, s5
	xor s3, s1, s3
	xor s6, s7, s6
	xor s8, s3, s5
	xor t3, s4, s2
	xor s10, t3, s11
	xor a6, s8, s7
	xor s11, s6, s11
	xor t4, t1, s11
	and s9, s5, s11
	and a7, s3, t1
	xor t0, s11, s4
	and t5, s8, t4
	xor t6, s3, t0
	xor s4, s1, s2
	sd t4, 0(a5)
	and t4, t6, a6
	xor t5, t5, a7
	xor s9, s9, a7
	xor t4, t5, t4
	xor s6, s6, s10
	xor s7, s4, s7
	xor a7, s7, t6
	sd s8, 8(a5)
	and s8, a7, s6
	xor t4, t4, s8
	sd s11, 16(a5)
	xor s11, a6, t1
	xor s8, s9, s8
	sd t1, 24(a5)
	xor t1, a6, s6
	sd s3, 32(a5)
	and s3, s7, t1
	xor s3, s8, s3
	xor s8, s11, t3
	xor t4, t4, s4
	xor s4, a6, s4
	xor s2, s3, s2
	and s3, s4, s8
	xor s3, s9, s3
	xor s1, t1, s1
	and s9, s1, t3
	xor s3, s3, s9
	xor t5, t5, s9
	and s9, t0, s11
	xor s9, t5, s9
	xor s10, s3, s10
	xor s9, s9, t2
	and s3, s10, s2
	xor t2, s2, t4
	xor t5, s9, s3
	xor s10, s10, s9
	and t5, t5, t2
	xor s3, t4, s3
	xor t5, t4, t5
	xor s2, s2, t5
	xor t2, s3, t5
	and t4, t4, t2
	and s1, t5, s1
	xor s2, t4, s2
	xor t2, s2, t5
	xor t4, s3, t4
	and s11, s2, s11
	and s3, s10, s3
	and t0, s2, t0
	xor s3, s9, s3
	and s8, t2, s8
	and t4, s3, t4
	and s6, s3, s6
	xor t4, t4, s10
	and t3, t5, t3
	and t6, t4, t6
	and t2, t2, s4
	xor t5, t5, s3
	xor s2, s2, t4
	and a6, t4, a6
	xor t4, t4, s3
	and t1, t4, t1
	and a7, s3, a7
	and t4, t4, s7
	and s5, t5, s5
	xor s3, s5, t2
	xor s4, s6, s11
	xor t2, t2, t0
	xor t3, t3, t6
	xor s4, t3, s4
	xor t2, t2, t4
	ld s5, 32(a5)
	and s5, s2, s5
	xor s3, s3, s5
	xor s4, s4, a6
	xor a7, s4, a7
	xor s3, s3, s1
	ld s7, 24(a5)
	and s7, s2, s7
	xor s2, s2, t5
	xor t0, a7, t0
	xor t6, t2, t6
	xor t0, t0, s1
	xor s7, s7, t1
	ld s1, 16(a5)
	and t5, t5, s1
	xor t5, t0, t5
	ld s1, 8(a5)
	and s1, s2, s1
	xor t3, s1, s5
	ld s1, 0(a5)
	and s1, s2, s1
	xor s5, t3, a7
	xor s1, t5, s1
	xor s8, s3, s8
	xor t5, t5, s6
	xor t5, t5, s7
	xor s11, s1, s11
	xor s1, s1, a6
	xor s2, t2, s4
	xor s7, t6, t5
	xor s6, s11, s8
	xor s4, s1, t1
	xor s1, t5, s6
	addi s11, t0, 0
	ld t0, 0(a1)
	xor s11, s11, t0
	ld t0, 8(a1)
	xor s1, s1, t0
	ld t0, 16(a1)
	xor s2, s2, t0
	ld t0, 24(a1)
	xor s3, s3, t0
	ld t0, 32(a1)
	xor s4, s4, t0
	ld t0, 40(a1)
	xor s5, s5, t0
	ld t0, 48(a1)
	xor s6, s6, t0
	ld t0, 56(a1)
	xor s7, s7, t0
	ld s10, 440(a5)
	srli t0, s11, 32
	slli t1, s11, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, s10
	xor t0, t0, t1
	xor t2, s11, t0
	srli t0, s1, 32
	slli t1, s1, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, s10
	xor t0, t0, t1
	xor t3, s1, t0
	srli t0, s2, 32
	slli t1, s2, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, s10
	xor t0, t0, t1
	xor t4, s2, t0
	srli t0, s3, 32
	slli t1, s3, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, s10
	xor t0, t0, t1
	xor t5, s3, t0
	srli t0, s4, 32
	slli t1, s4, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, s10
	xor t0, t0, t1
	xor t6, s4, t0
	srli t0, s5, 32
	slli t1, s5, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, s10
	xor t0, t0, t1
	xor a6, s5, t0
	srli t0, s6, 32
	slli t1, s6, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, s10
	xor t0, t0, t1
	xor s9, s6, t0
	srli t0, s7, 32
	slli t1, s7, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, s10
	xor t0, t0, t1
	xor s8, s7, t0
	xor t0, s9, s8
	xor s11, s11, s9
	xor s1, s1, t0
	xor s2, s2, t2
	xor s2, s2, s8
	xor s3, s3, t3
	xor s3, s3, s9
	xor s4, s4, t4
	xor s4, s4, t0
	xor s5, s5, t5
	xor s5, s5, s8
	xor s6, s6, t6
	xor s7, s7, a6
	ld a6, 528(a5)
	ld a7, 440(a5)
	srli t0, s7, 4
	slli t1, s7, 12
	xor t0, t0, t1
	and t0, t0, a6
	xor t0, t0, t1
	srli t1, t0, 16
	slli t0, t0, 48
	xor t6, t0, t1
	xor t2, s7, t6
	srli t0, s6, 4
	slli t1, s6, 12
	xor t0, t0, t1
	and t0, t0, a6
	xor t0, t0, t1
	srli t1, t0, 16
	slli t0, t0, 48
	xor t5, t0, t1
	xor t3, s6, t5
	srli t0, t2, 32
	slli t1, t2, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	xor s7, t0, t6
	xor s7, s7, t3
	srli t0, s5, 4
	slli t1, s5, 12
	xor t0, t0, t1
	and t0, t0, a6
	xor t0, t0, t1
	srli t1, t0, 16
	slli t0, t0, 48
	xor t6, t0, t1
	xor t4, s5, t6
	srli t0, t3, 32
	slli t1, t3, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	xor s6, t0, t5
	xor s6, s6, t4
	srli t0, s4, 4
	slli t1, s4, 12
	xor t0, t0, t1
	and t0, t0, a6
	xor t0, t0, t1
	srli t1, t0, 16
	slli t0, t0, 48
	xor t5, t0, t1
	xor t3, s4, t5
	srli t0, t4, 32
	slli t1, t4, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	xor s5, t0, t6
	xor s5, s5, t3
	srli t0, s3, 4
	slli t1, s3, 12
	xor t0, t0, t1
	and t0, t0, a6
	xor t0, t0, t1
	srli t1, t0, 16
	slli t0, t0, 48
	xor t6, t0, t1
	xor t4, s3, t6
	srli t0, t3, 32
	slli t1, t3, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	xor s4, t0, t5
	xor s4, s4, t4
	xor s4, s4, t2
	srli t0, s2, 4
	slli t1, s2, 12
	xor t0, t0, t1
	and t0, t0, a6
	xor t0, t0, t1
	srli t1, t0, 16
	slli t0, t0, 48
	xor t5, t0, t1
	xor t3, s2, t5
	srli t0, t4, 32
	slli t1, t4, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	xor s3, t0, t6
	xor s3, s3, t3
	xor s3, s3, t2
	srli t0, s1, 4
	slli t1, s1, 12
	xor t0, t0, t1
	and t0, t0, a6
	xor t0, t0, t1
	srli t1, t0, 16
	slli t0, t0, 48
	xor t6, t0, t1
	xor t4, s1, t6
	srli t0, t3, 32
	slli t1, t3, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	xor s2, t0, t5
	xor s2, s2, t4
	srli t0, s11, 4
	slli t1, s11, 12
	xor t0, t0, t1
	and t0, t0, a6
	xor t0, t0, t1
	srli t1, t0, 16
	slli t0, t0, 48
	xor t5, t0, t1
	xor t3, s11, t5
	srli t0, t4, 32
	slli t1, t4, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	xor s1, t0, t6
	xor s1, s1, t3
	xor s1, s1, t2
	srli t0, t3, 32
	slli t1, t3, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	xor s11, t0, t5
	xor s11, s11, t2
	addi a1, a1, -64
	xor t2, s5, s4
	xor s1, t2, s1
	xor t1, s1, s6
	xor s5, t1, s5
	xor s3, s1, s3
	xor s6, s7, s6
	xor s8, s3, s5
	xor t3, s4, s2
	xor s10, t3, s11
	xor a6, s8, s7
	xor s11, s6, s11
	xor t4, t1, s11
	and s9, s5, s11
	and a7, s3, t1
	xor t0, s11, s4
	and t5, s8, t4
	xor t6, s3, t0
	xor s4, s1, s2
	sd t4, 0(a5)
	and t4, t6, a6
	xor t5, t5, a7
	xor s9, s9, a7
	xor t4, t5, t4
	xor s6, s6, s10
	xor s7, s4, s7
	xor a7, s7, t6
	sd s8, 8(a5)
	and s8, a7, s6
	xor t4, t4, s8
	sd s11, 16(a5)
	xor s11, a6, t1
	xor s8, s9, s8
	sd t1, 24(a5)
	xor t1, a6, s6
	sd s3, 32(a5)
	and s3, s7, t1
	xor s3, s8, s3
	xor s8, s11, t3
	xor t4, t4, s4
	xor s4, a6, s4
	xor s2, s3, s2
	and s3, s4, s8
	xor s3, s9, s3
	xor s1, t1, s1
	and s9, s1, t3
	xor s3, s3, s9
	xor t5, t5, s9
	and s9, t0, s11
	xor s9, t5, s9
	xor s10, s3, s10
	xor s9, s9, t2
	and s3, s10, s2
	xor t2, s2, t4
	xor t5, s9, s3
	xor s10, s10, s9
	and t5, t5, t2
	xor s3, t4, s3
	xor t5, t4, t5
	xor s2, s2, t5
	xor t2, s3, t5
	and t4, t4, t2
	and s1, t5, s1
	xor s2, t4, s2
	xor t2, s2, t5
	xor t4, s3, t4
	and s11, s2, s11
	and s3, s10, s3
	and t0, s2, t0
	xor s3, s9, s3
	and s8, t2, s8
	and t4, s3, t4
	and s6, s3, s6
	xor t4, t4, s10
	and t3, t5, t3
	and t6, t4, t6
	and t2, t2, s4
	xor t5, t5, s3
	xor s2, s2, t4
	and a6, t4, a6
	xor t4, t4, s3
	and t1, t4, t1
	and a7, s3, a7
	and t4, t4, s7
	and s5, t5, s5
	xor s3, s5, t2
	xor s4, s6, s11
	xor t2, t2, t0
	xor t3, t3, t6
	xor s4, t3, s4
	xor t2, t2, t4
	ld s5, 32(a5)
	and s5, s2, s5
	xor s3, s3, s5
	xor s4, s4, a6
	xor a7, s4, a7
	xor s3, s3, s1
	ld s7, 24(a5)
	and s7, s2, s7
	xor s2, s2, t5
	xor t0, a7, t0
	xor t6, t2, t6
	xor t0, t0, s1
	xor s7, s7, t1
	ld s1, 16(a5)
	and t5, t5, s1
	xor t5, t0, t5
	ld s1, 8(a5)
	and s1, s2, s1
	xor t3, s1, s5
	ld s1, 0(a5)
	and s1, s2, s1
	xor s5, t3, a7
	xor s1, t5, s1
	xor s8, s3, s8
	xor t5, t5, s6
	xor t5, t5, s7
	xor s11, s1, s11
	xor s1, s1, a6
	xor s2, t2, s4
	xor s7, t6, t5
	xor s6, s11, s8
	xor s4, s1, t1
	xor s1, t5, s6
	addi s11, t0, 0
	ld t0, 0(a1)
	xor s11, s11, t0
	ld t0, 8(a1)
	xor s1, s1, t0
	ld t0, 16(a1)
	xor s2, s2, t0
	ld t0, 24(a1)
	xor s3, s3, t0
	ld t0, 32(a1)
	xor s4, s4, t0
	ld t0, 40(a1)
	xor s5, s5, t0
	ld t0, 48(a1)
	xor s6, s6, t0
	ld t0, 56(a1)
	xor s7, s7, t0
	srli t0, s11, 32
	slli t1, s11, 32
	xor t0, t0, t1
	xor t2, s11, t0
	srli t0, s1, 32
	slli t1, s1, 32
	xor t0, t0, t1
	xor t3, s1, t0
	srli t0, s2, 32
	slli t1, s2, 32
	xor t0, t0, t1
	xor t4, s2, t0
	srli t0, s3, 32
	slli t1, s3, 32
	xor t0, t0, t1
	xor t5, s3, t0
	srli t0, s4, 32
	slli t1, s4, 32
	xor t0, t0, t1
	xor t6, s4, t0
	srli t0, s5, 32
	slli t1, s5, 32
	xor t0, t0, t1
	xor a6, s5, t0
	srli t0, s6, 32
	slli t1, s6, 32
	xor t0, t0, t1
	xor s9, s6, t0
	srli t0, s7, 32
	slli t1, s7, 32
	xor t0, t0, t1
	xor s8, s7, t0
	xor t0, s9, s8
	xor s11, s11, s9
	xor s1, s1, t0
	xor s2, s2, t2
	xor s2, s2, s8
	xor s3, s3, t3
	xor s3, s3, s9
	xor s4, s4, t4
	xor s4, s4, t0
	xor s5, s5, t5
	xor s5, s5, s8
	xor s6, s6, t6
	xor s7, s7, a6
	srli t0, s7, 16
	slli t1, s7, 48
	xor t6, t0, t1
	xor t2, s7, t6
	srli t0, s6, 16
	slli t1, s6, 48
	xor t5, t0, t1
	xor t3, s6, t5
	srli t0, t2, 32
	slli t1, t2, 32
	xor t0, t0, t1
	xor s7, t0, t6
	xor s7, s7, t3
	srli t0, s5, 16
	slli t1, s5, 48
	xor t6, t0, t1
	xor t4, s5, t6
	srli t0, t3, 32
	slli t1, t3, 32
	xor t0, t0, t1
	xor s6, t0, t5
	xor s6, s6, t4
	srli t0, s4, 16
	slli t1, s4, 48
	xor t5, t0, t1
	xor t3, s4, t5
	srli t0, t4, 32
	slli t1, t4, 32
	xor t0, t0, t1
	xor s5, t0, t6
	xor s5, s5, t3
	srli t0, s3, 16
	slli t1, s3, 48
	xor t6, t0, t1
	xor t4, s3, t6
	srli t0, t3, 32
	slli t1, t3, 32
	xor t0, t0, t1
	xor s4, t0, t5
	xor s4, s4, t4
	xor s4, s4, t2
	srli t0, s2, 16
	slli t1, s2, 48
	xor t5, t0, t1
	xor t3, s2, t5
	srli t0, t4, 32
	slli t1, t4, 32
	xor t0, t0, t1
	xor s3, t0, t6
	xor s3, s3, t3
	xor s3, s3, t2
	srli t0, s1, 16
	slli t1, s1, 48
	xor t6, t0, t1
	xor t4, s1, t6
	srli t0, t3, 32
	slli t1, t3, 32
	xor t0, t0, t1
	xor s2, t0, t5
	xor s2, s2, t4
	srli t0, s11, 16
	slli t1, s11, 48
	xor t5, t0, t1
	xor t3, s11, t5
	srli t0, t4, 32
	slli t1, t4, 32
	xor t0, t0, t1
	xor s1, t0, t6
	xor s1, s1, t3
	xor s1, s1, t2
	srli t0, t3, 32
	slli t1, t3, 32
	xor t0, t0, t1
	xor s11, t0, t5
	xor s11, s11, t2
	sub t0, a1, a0
	addi t0, t0, -128
	bnez t0, 223b
	addi a1, a1, -64
	ld a6, 536(a5)
	srli t0, s11, 8
	xor t0, t0, s11
	and t0, t0, a6
	xor s11, s11, t0
	slli t0, t0, 8
	xor s11, s11, t0
	srli t0, s1, 8
	xor t0, t0, s1
	and t0, t0, a6
	xor s1, s1, t0
	slli t0, t0, 8
	xor s1, s1, t0
	srli t0, s2, 8
	xor t0, t0, s2
	and t0, t0, a6
	xor s2, s2, t0
	slli t0, t0, 8
	xor s2, s2, t0
	srli t0, s3, 8
	xor t0, t0, s3
	and t0, t0, a6
	xor s3, s3, t0
	slli t0, t0, 8
	xor s3, s3, t0
	srli t0, s4, 8
	xor t0, t0, s4
	and t0, t0, a6
	xor s4, s4, t0
	slli t0, t0, 8
	xor s4, s4, t0
	srli t0, s5, 8
	xor t0, t0, s5
	and t0, t0, a6
	xor s5, s5, t0
	slli t0, t0, 8
	xor s5, s5, t0
	srli t0, s6, 8
	xor t0, t0, s6
	and t0, t0, a6
	xor s6, s6, t0
	slli t0, t0, 8
	xor s6, s6, t0
	srli t0, s7, 8
	xor t0, t0, s7
	and t0, t0, a6
	xor s7, s7, t0
	slli t0, t0, 8
	xor s7, s7, t0
	xor t2, s5, s4
	xor s1, t2, s1
	xor t1, s1, s6
	xor s5, t1, s5
	xor s3, s1, s3
	xor s6, s7, s6
	xor s8, s3, s5
	xor t3, s4, s2
	xor s10, t3, s11
	xor a6, s8, s7
	xor s11, s6, s11
	xor t4, t1, s11
	and s9, s5, s11
	and a7, s3, t1
	xor t0, s11, s4
	and t5, s8, t4
	xor t6, s3, t0
	xor s4, s1, s2
	sd t4, 0(a5)
	and t4, t6, a6
	xor t5, t5, a7
	xor s9, s9, a7
	xor t4, t5, t4
	xor s6, s6, s10
	xor s7, s4, s7
	xor a7, s7, t6
	sd s8, 8(a5)
	and s8, a7, s6
	xor t4, t4, s8
	sd s11, 16(a5)
	xor s11, a6, t1
	xor s8, s9, s8
	sd t1, 24(a5)
	xor t1, a6, s6
	sd s3, 32(a5)
	and s3, s7, t1
	xor s3, s8, s3
	xor s8, s11, t3
	xor t4, t4, s4
	xor s4, a6, s4
	xor s2, s3, s2
	and s3, s4, s8
	xor s3, s9, s3
	xor s1, t1, s1
	and s9, s1, t3
	xor s3, s3, s9
	xor t5, t5, s9
	and s9, t0, s11
	xor s9, t5, s9
	xor s10, s3, s10
	xor s9, s9, t2
	and s3, s10, s2
	xor t2, s2, t4
	xor t5, s9, s3
	xor s10, s10, s9
	and t5, t5, t2
	xor s3, t4, s3
	xor t5, t4, t5
	xor s2, s2, t5
	xor t2, s3, t5
	and t4, t4, t2
	and s1, t5, s1
	xor s2, t4, s2
	xor t2, s2, t5
	xor t4, s3, t4
	and s11, s2, s11
	and s3, s10, s3
	and t0, s2, t0
	xor s3, s9, s3
	and s8, t2, s8
	and t4, s3, t4
	and s6, s3, s6
	xor t4, t4, s10
	and t3, t5, t3
	and t6, t4, t6
	and t2, t2, s4
	xor t5, t5, s3
	xor s2, s2, t4
	and a6, t4, a6
	xor t4, t4, s3
	and t1, t4, t1
	and a7, s3, a7
	and t4, t4, s7
	and s5, t5, s5
	xor s3, s5, t2
	xor s4, s6, s11
	xor t2, t2, t0
	xor t3, t3, t6
	xor s4, t3, s4
	xor t2, t2, t4
	ld s5, 32(a5)
	and s5, s2, s5
	xor s3, s3, s5
	xor s4, s4, a6
	xor a7, s4, a7
	xor s3, s3, s1
	ld s7, 24(a5)
	and s7, s2, s7
	xor s2, s2, t5
	xor t0, a7, t0
	xor t6, t2, t6
	xor t0, t0, s1
	xor s7, s7, t1
	ld s1, 16(a5)
	and t5, t5, s1
	xor t5, t0, t5
	ld s1, 8(a5)
	and s1, s2, s1
	xor t3, s1, s5
	ld s1, 0(a5)
	and s1, s2, s1
	xor s5, t3, a7
	xor s1, t5, s1
	xor s8, s3, s8
	xor t5, t5, s6
	xor t5, t5, s7
	xor s11, s1, s11
	xor s1, s1, a6
	xor s2, t2, s4
	xor s7, t6, t5
	xor s6, s11, s8
	xor s4, s1, t1
	xor s1, t5, s6
	addi s11, t0, 0
	ld t0, 0(a1)
	xor s11, s11, t0
	ld t0, 8(a1)
	xor s1, s1, t0
	ld t0, 16(a1)
	xor s2, s2, t0
	ld t0, 24(a1)
	xor s3, s3, t0
	ld t0, 32(a1)
	xor s4, s4, t0
	ld t0, 40(a1)
	xor s5, s5, t0
	ld t0, 48(a1)
	xor s6, s6, t0
	ld t0, 56(a1)
	xor s7, s7, t0
	ld s10, 440(a5)
	srli t0, s11, 32
	slli t1, s11, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, s10
	xor t0, t0, t1
	xor t2, s11, t0
	srli t0, s1, 32
	slli t1, s1, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, s10
	xor t0, t0, t1
	xor t3, s1, t0
	srli t0, s2, 32
	slli t1, s2, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, s10
	xor t0, t0, t1
	xor t4, s2, t0
	srli t0, s3, 32
	slli t1, s3, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, s10
	xor t0, t0, t1
	xor t5, s3, t0
	srli t0, s4, 32
	slli t1, s4, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, s10
	xor t0, t0, t1
	xor t6, s4, t0
	srli t0, s5, 32
	slli t1, s5, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, s10
	xor t0, t0, t1
	xor a6, s5, t0
	srli t0, s6, 32
	slli t1, s6, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, s10
	xor t0, t0, t1
	xor s9, s6, t0
	srli t0, s7, 32
	slli t1, s7, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, s10
	xor t0, t0, t1
	xor s8, s7, t0
	xor t0, s9, s8
	xor s11, s11, s9
	xor s1, s1, t0
	xor s2, s2, t2
	xor s2, s2, s8
	xor s3, s3, t3
	xor s3, s3, s9
	xor s4, s4, t4
	xor s4, s4, t0
	xor s5, s5, t5
	xor s5, s5, s8
	xor s6, s6, t6
	xor s7, s7, a6
	ld a6, 528(a5)
	ld a7, 440(a5)
	srli t0, s7, 4
	slli t1, s7, 12
	xor t0, t0, t1
	and t0, t0, a6
	xor t0, t0, t1
	srli t1, t0, 16
	slli t0, t0, 48
	xor t6, t0, t1
	xor t2, s7, t6
	srli t0, s6, 4
	slli t1, s6, 12
	xor t0, t0, t1
	and t0, t0, a6
	xor t0, t0, t1
	srli t1, t0, 16
	slli t0, t0, 48
	xor t5, t0, t1
	xor t3, s6, t5
	srli t0, t2, 32
	slli t1, t2, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	xor s7, t0, t6
	xor s7, s7, t3
	srli t0, s5, 4
	slli t1, s5, 12
	xor t0, t0, t1
	and t0, t0, a6
	xor t0, t0, t1
	srli t1, t0, 16
	slli t0, t0, 48
	xor t6, t0, t1
	xor t4, s5, t6
	srli t0, t3, 32
	slli t1, t3, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	xor s6, t0, t5
	xor s6, s6, t4
	srli t0, s4, 4
	slli t1, s4, 12
	xor t0, t0, t1
	and t0, t0, a6
	xor t0, t0, t1
	srli t1, t0, 16
	slli t0, t0, 48
	xor t5, t0, t1
	xor t3, s4, t5
	srli t0, t4, 32
	slli t1, t4, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	xor s5, t0, t6
	xor s5, s5, t3
	srli t0, s3, 4
	slli t1, s3, 12
	xor t0, t0, t1
	and t0, t0, a6
	xor t0, t0, t1
	srli t1, t0, 16
	slli t0, t0, 48
	xor t6, t0, t1
	xor t4, s3, t6
	srli t0, t3, 32
	slli t1, t3, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	xor s4, t0, t5
	xor s4, s4, t4
	xor s4, s4, t2
	srli t0, s2, 4
	slli t1, s2, 12
	xor t0, t0, t1
	and t0, t0, a6
	xor t0, t0, t1
	srli t1, t0, 16
	slli t0, t0, 48
	xor t5, t0, t1
	xor t3, s2, t5
	srli t0, t4, 32
	slli t1, t4, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	xor s3, t0, t6
	xor s3, s3, t3
	xor s3, s3, t2
	srli t0, s1, 4
	slli t1, s1, 12
	xor t0, t0, t1
	and t0, t0, a6
	xor t0, t0, t1
	srli t1, t0, 16
	slli t0, t0, 48
	xor t6, t0, t1
	xor t4, s1, t6
	srli t0, t3, 32
	slli t1, t3, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	xor s2, t0, t5
	xor s2, s2, t4
	srli t0, s11, 4
	slli t1, s11, 12
	xor t0, t0, t1
	and t0, t0, a6
	xor t0, t0, t1
	srli t1, t0, 16
	slli t0, t0, 48
	xor t5, t0, t1
	xor t3, s11, t5
	srli t0, t4, 32
	slli t1, t4, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	xor s1, t0, t6
	xor s1, s1, t3
	xor s1, s1, t2
	srli t0, t3, 32
	slli t1, t3, 32
	xor t0, t0, t1
	srli t1, t0, 8
	slli t0, t0, 8
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	xor s11, t0, t5
	xor s11, s11, t2
	addi a1, a1, -64
	xor t2, s5, s4
	xor s1, t2, s1
	xor t1, s1, s6
	xor s5, t1, s5
	xor s3, s1, s3
	xor s6, s7, s6
	xor s8, s3, s5
	xor t3, s4, s2
	xor s10, t3, s11
	xor a6, s8, s7
	xor s11, s6, s11
	xor t4, t1, s11
	and s9, s5, s11
	and a7, s3, t1
	xor t0, s11, s4
	and t5, s8, t4
	xor t6, s3, t0
	xor s4, s1, s2
	sd t4, 0(a5)
	and t4, t6, a6
	xor t5, t5, a7
	xor s9, s9, a7
	xor t4, t5, t4
	xor s6, s6, s10
	xor s7, s4, s7
	xor a7, s7, t6
	sd s8, 8(a5)
	and s8, a7, s6
	xor t4, t4, s8
	sd s11, 16(a5)
	xor s11, a6, t1
	xor s8, s9, s8
	sd t1, 24(a5)
	xor t1, a6, s6
	sd s3, 32(a5)
	and s3, s7, t1
	xor s3, s8, s3
	xor s8, s11, t3
	xor t4, t4, s4
	xor s4, a6, s4
	xor s2, s3, s2
	and s3, s4, s8
	xor s3, s9, s3
	xor s1, t1, s1
	and s9, s1, t3
	xor s3, s3, s9
	xor t5, t5, s9
	and s9, t0, s11
	xor s9, t5, s9
	xor s10, s3, s10
	xor s9, s9, t2
	and s3, s10, s2
	xor t2, s2, t4
	xor t5, s9, s3
	xor s10, s10, s9
	and t5, t5, t2
	xor s3, t4, s3
	xor t5, t4, t5
	xor s2, s2, t5
	xor t2, s3, t5
	and t4, t4, t2
	and s1, t5, s1
	xor s2, t4, s2
	xor t2, s2, t5
	xor t4, s3, t4
	and s11, s2, s11
	and s3, s10, s3
	and t0, s2, t0
	xor s3, s9, s3
	and s8, t2, s8
	and t4, s3, t4
	and s6, s3, s6
	xor t4, t4, s10
	and t3, t5, t3
	and t6, t4, t6
	and t2, t2, s4
	xor t5, t5, s3
	xor s2, s2, t4
	and a6, t4, a6
	xor t4, t4, s3
	and t1, t4, t1
	and a7, s3, a7
	and t4, t4, s7
	and s5, t5, s5
	xor s3, s5, t2
	xor s4, s6, s11
	xor t2, t2, t0
	xor t3, t3, t6
	xor s4, t3, s4
	xor t2, t2, t4
	ld s5, 32(a5)
	and s5, s2, s5
	xor s3, s3, s5
	xor s4, s4, a6
	xor a7, s4, a7
	xor s3, s3, s1
	ld s7, 24(a5)
	and s7, s2, s7
	xor s2, s2, t5
	xor t0, a7, t0
	xor t6, t2, t6
	xor t0, t0, s1
	xor s7, s7, t1
	ld s1, 16(a5)
	and t5, t5, s1
	xor t5, t0, t5
	ld s1, 8(a5)
	and s1, s2, s1
	xor t3, s1, s5
	ld s1, 0(a5)
	and s1, s2, s1
	xor s5, t3, a7
	xor s1, t5, s1
	xor s8, s3, s8
	xor t5, t5, s6
	xor t5, t5, s7
	xor s11, s1, s11
	xor s1, s1, a6
	xor s2, t2, s4
	xor s7, t6, t5
	xor s6, s11, s8
	xor s4, s1, t1
	xor s1, t5, s6
	addi s11, t0, 0
	ld t0, 0(a1)
	xor s11, s11, t0
	ld t0, 8(a1)
	xor s1, s1, t0
	ld t0, 16(a1)
	xor s2, s2, t0
	ld t0, 24(a1)
	xor s3, s3, t0
	ld t0, 32(a1)
	xor s4, s4, t0
	ld t0, 40(a1)
	xor s5, s5, t0
	ld t0, 48(a1)
	xor s6, s6, t0
	ld t0, 56(a1)
	xor s7, s7, t0
	ld t1, 416(a5)
	srli t0, s11, 1
	xor t0, t0, s1
	and t0, t0, t1
	xor s1, s1, t0
	slli t0, t0, 1
	xor s11, s11, t0
	srli t0, s2, 1
	xor t0, t0, s3
	and t0, t0, t1
	xor s3, s3, t0
	slli t0, t0, 1
	xor s2, s2, t0
	srli t0, s4, 1
	xor t0, t0, s5
	and t0, t0, t1
	xor s5, s5, t0
	slli t0, t0, 1
	xor s4, s4, t0
	srli t0, s6, 1
	xor t0, t0, s7
	and t0, t0, t1
	xor s7, s7, t0
	slli t0, t0, 1
	xor s6, s6, t0
	ld t1, 424(a5)
	srli t0, s11, 2
	xor t0, t0, s2
	and t0, t0, t1
	xor s2, s2, t0
	slli t0, t0, 2
	xor s11, s11, t0
	srli t0, s1, 2
	xor t0, t0, s3
	and t0, t0, t1
	xor s3, s3, t0
	slli t0, t0, 2
	xor s1, s1, t0
	srli t0, s4, 2
	xor t0, t0, s6
	and t0, t0, t1
	xor s6, s6, t0
	slli t0, t0, 2
	xor s4, s4, t0
	srli t0, s5, 2
	xor t0, t0, s7
	and t0, t0, t1
	xor s7, s7, t0
	slli t0, t0, 2
	xor s5, s5, t0
	ld t1, 432(a5)
	srli t0, s11, 4
	xor t0, t0, s4
	and t0, t0, t1
	xor s4, s4, t0
	slli t0, t0, 4
	xor s11, s11, t0
	srli t0, s1, 4
	xor t0, t0, s5
	and t0, t0, t1
	xor s5, s5, t0
	slli t0, t0, 4
	xor s1, s1, t0
	srli t0, s2, 4
	xor t0, t0, s6
	and t0, t0, t1
	xor s6, s6, t0
	slli t0, t0, 4
	xor s2, s2, t0
	srli t0, s3, 4
	xor t0, t0, s7
	and t0, t0, t1
	xor s7, s7, t0
	slli t0, t0, 4
	xor s3, s3, t0
	ld t1, 456(a5)
	srli t0, s11, 32
	xor t0, t0, s4
	and t0, t0, t1
	xor s4, s4, t0
	slli t0, t0, 32
	xor s11, s11, t0
	srli t0, s1, 32
	xor t0, t0, s5
	and t0, t0, t1
	xor s5, s5, t0
	slli t0, t0, 32
	xor s1, s1, t0
	srli t0, s2, 32
	xor t0, t0, s6
	and t0, t0, t1
	xor s6, s6, t0
	slli t0, t0, 32
	xor s2, s2, t0
	srli t0, s3, 32
	xor t0, t0, s7
	and t0, t0, t1
	xor s7, s7, t0
	slli t0, t0, 32
	xor s3, s3, t0
	ld t1, 448(a5)
	srli t0, s11, 16
	xor t0, t0, s4
	and t0, t0, t1
	xor s4, s4, t0
	slli t0, t0, 16
	xor s11, s11, t0
	srli t0, s1, 16
	xor t0, t0, s5
	and t0, t0, t1
	xor s5, s5, t0
	slli t0, t0, 16
	xor s1, s1, t0
	srli t0, s2, 16
	xor t0, t0, s6
	and t0, t0, t1
	xor s6, s6, t0
	slli t0, t0, 16
	xor s2, s2, t0
	srli t0, s3, 16
	xor t0, t0, s7
	and t0, t0, t1
	xor s7, s7, t0
	slli t0, t0, 16
	xor s3, s3, t0
	ld t1, 440(a5)
	srli t0, s11, 8
	xor t0, t0, s4
	and t0, t0, t1
	xor s4, s4, t0
	slli t0, t0, 8
	xor s11, s11, t0
	srli t0, s1, 8
	xor t0, t0, s5
	and t0, t0, t1
	xor s5, s5, t0
	slli t0, t0, 8
	xor s1, s1, t0
	srli t0, s2, 8
	xor t0, t0, s6
	and t0, t0, t1
	xor s6, s6, t0
	slli t0, t0, 8
	xor s2, s2, t0
	srli t0, s3, 8
	xor t0, t0, s7
	and t0, t0, t1
	xor s7, s7, t0
	slli t0, t0, 8
	xor s3, s3, t0
	srli t0, a4, 2
	andi t1, a3, 7
	bnez t1, 224f
	bnez t0, 226f
	sd s11, 0(a3)
	sd s4, 8(a3)
	addi t0, a4, -1
	bnez t0, 228f
	j 229f
228:
	sd s1, 16(a3)
	sd s5, 24(a3)
	addi t0, a4, -3
	beqz t0, 230f
	j 231f
230:
	sd s2, 32(a3)
	sd s6, 40(a3)
231:
229:
	addi a4, zero, 0
	j 227f
226:
	sd s11, 0(a3)
	sd s4, 8(a3)
	sd s1, 16(a3)
	sd s5, 24(a3)
	sd s2, 32(a3)
	sd s6, 40(a3)
	sd s3, 48(a3)
	sd s7, 56(a3)
	addi a3, a3, 64
	addi a4, a4, -4
227:
	j 225f
224:
	bnez t0, 232f
	sb s11, 0(a3)
	srli t0, s11, 8
	sb t0, 1(a3)
	srli t0, s11, 16
	sb t0, 2(a3)
	srli t0, s11, 24
	sb t0, 3(a3)
	srli t1, s11, 32
	sb t1, 4(a3)
	srli t0, t1, 8
	sb t0, 5(a3)
	srli t0, t1, 16
	sb t0, 6(a3)
	srli t0, t1, 24
	sb t0, 7(a3)
	sb s4, 8(a3)
	srli t0, s4, 8
	sb t0, 9(a3)
	srli t0, s4, 16
	sb t0, 10(a3)
	srli t0, s4, 24
	sb t0, 11(a3)
	srli t1, s4, 32
	sb t1, 12(a3)
	srli t0, t1, 8
	sb t0, 13(a3)
	srli t0, t1, 16
	sb t0, 14(a3)
	srli t0, t1, 24
	sb t0, 15(a3)
	addi t0, a4, -1
	bnez t0, 234f
	j 235f
234:
	sb s1, 16(a3)
	srli t0, s1, 8
	sb t0, 17(a3)
	srli t0, s1, 16
	sb t0, 18(a3)
	srli t0, s1, 24
	sb t0, 19(a3)
	srli t1, s1, 32
	sb t1, 20(a3)
	srli t0, t1, 8
	sb t0, 21(a3)
	srli t0, t1, 16
	sb t0, 22(a3)
	srli t0, t1, 24
	sb t0, 23(a3)
	sb s5, 24(a3)
	srli t0, s5, 8
	sb t0, 25(a3)
	srli t0, s5, 16
	sb t0, 26(a3)
	srli t0, s5, 24
	sb t0, 27(a3)
	srli t1, s5, 32
	sb t1, 28(a3)
	srli t0, t1, 8
	sb t0, 29(a3)
	srli t0, t1, 16
	sb t0, 30(a3)
	srli t0, t1, 24
	sb t0, 31(a3)
	addi t0, a4, -3
	beqz t0, 236f
	j 237f
236:
	sb s2, 32(a3)
	srli t0, s2, 8
	sb t0, 33(a3)
	srli t0, s2, 16
	sb t0, 34(a3)
	srli t0, s2, 24
	sb t0, 35(a3)
	srli t1, s2, 32
	sb t1, 36(a3)
	srli t0, t1, 8
	sb t0, 37(a3)
	srli t0, t1, 16
	sb t0, 38(a3)
	srli t0, t1, 24
	sb t0, 39(a3)
	sb s6, 40(a3)
	srli t0, s6, 8
	sb t0, 41(a3)
	srli t0, s6, 16
	sb t0, 42(a3)
	srli t0, s6, 24
	sb t0, 43(a3)
	srli t1, s6, 32
	sb t1, 44(a3)
	srli t0, t1, 8
	sb t0, 45(a3)
	srli t0, t1, 16
	sb t0, 46(a3)
	srli t0, t1, 24
	sb t0, 47(a3)
237:
235:
	addi a4, zero, 0
	j 233f
232:
	sb s11, 0(a3)
	srli t0, s11, 8
	sb t0, 1(a3)
	srli t0, s11, 16
	sb t0, 2(a3)
	srli t0, s11, 24
	sb t0, 3(a3)
	srli t1, s11, 32
	sb t1, 4(a3)
	srli t0, t1, 8
	sb t0, 5(a3)
	srli t0, t1, 16
	sb t0, 6(a3)
	srli t0, t1, 24
	sb t0, 7(a3)
	sb s4, 8(a3)
	srli t0, s4, 8
	sb t0, 9(a3)
	srli t0, s4, 16
	sb t0, 10(a3)
	srli t0, s4, 24
	sb t0, 11(a3)
	srli t1, s4, 32
	sb t1, 12(a3)
	srli t0, t1, 8
	sb t0, 13(a3)
	srli t0, t1, 16
	sb t0, 14(a3)
	srli t0, t1, 24
	sb t0, 15(a3)
	sb s1, 16(a3)
	srli t0, s1, 8
	sb t0, 17(a3)
	srli t0, s1, 16
	sb t0, 18(a3)
	srli t0, s1, 24
	sb t0, 19(a3)
	srli t1, s1, 32
	sb t1, 20(a3)
	srli t0, t1, 8
	sb t0, 21(a3)
	srli t0, t1, 16
	sb t0, 22(a3)
	srli t0, t1, 24
	sb t0, 23(a3)
	sb s5, 24(a3)
	srli t0, s5, 8
	sb t0, 25(a3)
	srli t0, s5, 16
	sb t0, 26(a3)
	srli t0, s5, 24
	sb t0, 27(a3)
	srli t1, s5, 32
	sb t1, 28(a3)
	srli t0, t1, 8
	sb t0, 29(a3)
	srli t0, t1, 16
	sb t0, 30(a3)
	srli t0, t1, 24
	sb t0, 31(a3)
	sb s2, 32(a3)
	srli t0, s2, 8
	sb t0, 33(a3)
	srli t0, s2, 16
	sb t0, 34(a3)
	srli t0, s2, 24
	sb t0, 35(a3)
	srli t1, s2, 32
	sb t1, 36(a3)
	srli t0, t1, 8
	sb t0, 37(a3)
	srli t0, t1, 16
	sb t0, 38(a3)
	srli t0, t1, 24
	sb t0, 39(a3)
	sb s6, 40(a3)
	srli t0, s6, 8
	sb t0, 41(a3)
	srli t0, s6, 16
	sb t0, 42(a3)
	srli t0, s6, 24
	sb t0, 43(a3)
	srli t1, s6, 32
	sb t1, 44(a3)
	srli t0, t1, 8
	sb t0, 45(a3)
	srli t0, t1, 16
	sb t0, 46(a3)
	srli t0, t1, 24
	sb t0, 47(a3)
	sb s3, 48(a3)
	srli t0, s3, 8
	sb t0, 49(a3)
	srli t0, s3, 16
	sb t0, 50(a3)
	srli t0, s3, 24
	sb t0, 51(a3)
	srli t1, s3, 32
	sb t1, 52(a3)
	srli t0, t1, 8
	sb t0, 53(a3)
	srli t0, t1, 16
	sb t0, 54(a3)
	srli t0, t1, 24
	sb t0, 55(a3)
	sb s7, 56(a3)
	srli t0, s7, 8
	sb t0, 57(a3)
	srli t0, s7, 16
	sb t0, 58(a3)
	srli t0, s7, 24
	sb t0, 59(a3)
	srli t1, s7, 32
	sb t1, 60(a3)
	srli t0, t1, 8
	sb t0, 61(a3)
	srli t0, t1, 16
	sb t0, 62(a3)
	srli t0, t1, 24
	sb t0, 63(a3)
	addi a3, a3, 64
	addi a4, a4, -4
233:
225:
	bnez a4, 28b
27:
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
	ret
	.p2align 6
	.option pop
