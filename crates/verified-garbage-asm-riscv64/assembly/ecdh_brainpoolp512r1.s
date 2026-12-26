// The functions of `src/ecdh_brainpoolp512r1.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdh_brainpoolp512r1:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	sd s5, 0(a3)
	sd s1, 8(a3)
	sd s2, 16(a3)
	sd ra, 24(a3)
	sd s3, 32(a3)
	addi s5, a3, 0
	addi s3, a3, 0
	addi s2, a0, 0
	lbu t0, 0(a1)
	slli t0, t0, 8
	lbu t1, 1(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 2(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 3(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 4(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 5(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 6(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 7(a1)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 57(s5)
	addi s5, s5, -2047
	lbu t0, 8(a1)
	slli t0, t0, 8
	lbu t1, 9(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 10(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 11(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 12(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 13(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 14(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 15(a1)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 49(s5)
	addi s5, s5, -2047
	lbu t0, 16(a1)
	slli t0, t0, 8
	lbu t1, 17(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 18(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 19(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 20(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 21(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 22(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 23(a1)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 41(s5)
	addi s5, s5, -2047
	lbu t0, 24(a1)
	slli t0, t0, 8
	lbu t1, 25(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 26(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 27(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 28(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 29(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 30(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 31(a1)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 33(s5)
	addi s5, s5, -2047
	lbu t0, 32(a1)
	slli t0, t0, 8
	lbu t1, 33(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 34(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 35(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 36(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 37(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 38(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 39(a1)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 25(s5)
	addi s5, s5, -2047
	lbu t0, 40(a1)
	slli t0, t0, 8
	lbu t1, 41(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 42(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 43(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 44(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 45(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 46(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 47(a1)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 17(s5)
	addi s5, s5, -2047
	lbu t0, 48(a1)
	slli t0, t0, 8
	lbu t1, 49(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 50(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 51(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 52(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 53(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 54(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 55(a1)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 9(s5)
	addi s5, s5, -2047
	lbu t0, 56(a1)
	slli t0, t0, 8
	lbu t1, 57(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 58(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 59(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 60(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 61(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 62(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 63(a1)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 1(s5)
	addi s5, s5, -2047
	lbu t0, 1(a2)
	slli t0, t0, 8
	lbu t1, 2(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 3(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 4(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 5(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 6(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 7(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 8(a2)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 185(s5)
	addi s5, s5, -2047
	lbu t0, 9(a2)
	slli t0, t0, 8
	lbu t1, 10(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 11(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 12(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 13(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 14(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 15(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 16(a2)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 177(s5)
	addi s5, s5, -2047
	lbu t0, 17(a2)
	slli t0, t0, 8
	lbu t1, 18(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 19(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 20(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 21(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 22(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 23(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 24(a2)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 169(s5)
	addi s5, s5, -2047
	lbu t0, 25(a2)
	slli t0, t0, 8
	lbu t1, 26(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 27(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 28(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 29(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 30(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 31(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 32(a2)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 161(s5)
	addi s5, s5, -2047
	lbu t0, 33(a2)
	slli t0, t0, 8
	lbu t1, 34(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 35(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 36(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 37(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 38(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 39(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 40(a2)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 153(s5)
	addi s5, s5, -2047
	lbu t0, 41(a2)
	slli t0, t0, 8
	lbu t1, 42(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 43(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 44(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 45(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 46(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 47(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 48(a2)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 145(s5)
	addi s5, s5, -2047
	lbu t0, 49(a2)
	slli t0, t0, 8
	lbu t1, 50(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 51(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 52(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 53(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 54(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 55(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 56(a2)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 137(s5)
	addi s5, s5, -2047
	lbu t0, 57(a2)
	slli t0, t0, 8
	lbu t1, 58(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 59(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 60(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 61(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 62(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 63(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 64(a2)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 129(s5)
	addi s5, s5, -2047
	lbu t0, 65(a2)
	slli t0, t0, 8
	lbu t1, 66(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 67(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 68(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 69(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 70(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 71(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 72(a2)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 377(s5)
	addi s5, s5, -2047
	lbu t0, 73(a2)
	slli t0, t0, 8
	lbu t1, 74(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 75(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 76(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 77(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 78(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 79(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 80(a2)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 369(s5)
	addi s5, s5, -2047
	lbu t0, 81(a2)
	slli t0, t0, 8
	lbu t1, 82(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 83(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 84(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 85(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 86(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 87(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 88(a2)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 361(s5)
	addi s5, s5, -2047
	lbu t0, 89(a2)
	slli t0, t0, 8
	lbu t1, 90(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 91(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 92(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 93(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 94(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 95(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 96(a2)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 353(s5)
	addi s5, s5, -2047
	lbu t0, 97(a2)
	slli t0, t0, 8
	lbu t1, 98(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 99(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 100(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 101(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 102(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 103(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 104(a2)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 345(s5)
	addi s5, s5, -2047
	lbu t0, 105(a2)
	slli t0, t0, 8
	lbu t1, 106(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 107(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 108(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 109(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 110(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 111(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 112(a2)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 337(s5)
	addi s5, s5, -2047
	lbu t0, 113(a2)
	slli t0, t0, 8
	lbu t1, 114(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 115(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 116(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 117(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 118(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 119(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 120(a2)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 329(s5)
	addi s5, s5, -2047
	lbu t0, 121(a2)
	slli t0, t0, 8
	lbu t1, 122(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 123(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 124(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 125(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 126(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 127(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 128(a2)
	or t0, t0, t1
	addi s5, s5, 2047
	sd t0, 321(s5)
	addi s5, s5, -2047
	lbu t0, 0(a2)
	xori t0, t0, 4
	addi t0, t0, -1
	srli t0, t0, 63
	addi t1, zero, 0
	sub a7, t1, t0
	addi s5, s5, 2047
	sd a7, 833(s5)
	addi s5, s5, -2047
	call {vg_brainpoolp512r1_consts}
	addi a0, s5, 0
	call {vg_brainpoolp512r1_check_point}
	addi s5, s3, 0
	addi t0, s5, 2047
	ld t0, 449(t0)
	sd t0, 960(s5)
	addi t0, s5, 2047
	ld t0, 457(t0)
	sd t0, 968(s5)
	addi t0, s5, 2047
	ld t0, 465(t0)
	sd t0, 976(s5)
	addi t0, s5, 2047
	ld t0, 473(t0)
	sd t0, 984(s5)
	addi t0, s5, 2047
	ld t0, 481(t0)
	sd t0, 992(s5)
	addi t0, s5, 2047
	ld t0, 489(t0)
	sd t0, 1000(s5)
	addi t0, s5, 2047
	ld t0, 497(t0)
	sd t0, 1008(s5)
	addi t0, s5, 2047
	ld t0, 505(t0)
	sd t0, 1016(s5)
	addi t0, s5, 2047
	ld t0, 769(t0)
	sd t0, 1024(s5)
	addi t0, s5, 2047
	ld t0, 777(t0)
	sd t0, 1032(s5)
	addi t0, s5, 2047
	ld t0, 785(t0)
	sd t0, 1040(s5)
	addi t0, s5, 2047
	ld t0, 793(t0)
	sd t0, 1048(s5)
	addi t0, s5, 2047
	ld t0, 801(t0)
	sd t0, 1056(s5)
	addi t0, s5, 2047
	ld t0, 809(t0)
	sd t0, 1064(s5)
	addi t0, s5, 2047
	ld t0, 817(t0)
	sd t0, 1072(s5)
	addi t0, s5, 2047
	ld t0, 825(t0)
	sd t0, 1080(s5)
	addi t5, zero, 0
	addi t3, s5, 2047
	ld t3, 1(t3)
	ld t4, 128(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t3, s5, 2047
	ld t3, 9(t3)
	ld t4, 136(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t3, s5, 2047
	ld t3, 17(t3)
	ld t4, 144(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t3, s5, 2047
	ld t3, 25(t3)
	ld t4, 152(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t3, s5, 2047
	ld t3, 33(t3)
	ld t4, 160(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t3, s5, 2047
	ld t3, 41(t3)
	ld t4, 168(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t3, s5, 2047
	ld t3, 49(t3)
	ld t4, 176(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t3, s5, 2047
	ld t3, 57(t3)
	ld t4, 184(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t6, zero, 0
	sub a7, t6, t5
	addi t0, s5, 2047
	ld t0, 833(t0)
	and t0, t0, a7
	addi s5, s5, 2047
	sd t0, 833(s5)
	addi s5, s5, -2047
	addi t3, zero, 0
	addi t4, s5, 2047
	ld t4, 1(t4)
	or t3, t3, t4
	addi t4, s5, 2047
	ld t4, 9(t4)
	or t3, t3, t4
	addi t4, s5, 2047
	ld t4, 17(t4)
	or t3, t3, t4
	addi t4, s5, 2047
	ld t4, 25(t4)
	or t3, t3, t4
	addi t4, s5, 2047
	ld t4, 33(t4)
	or t3, t3, t4
	addi t4, s5, 2047
	ld t4, 41(t4)
	or t3, t3, t4
	addi t4, s5, 2047
	ld t4, 49(t4)
	or t3, t3, t4
	addi t4, s5, 2047
	ld t4, 57(t4)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	xori a7, a7, -1
	addi t0, s5, 2047
	ld t0, 833(t0)
	and t0, t0, a7
	addi s5, s5, 2047
	sd t0, 833(s5)
	addi s5, s5, -2047
	addi a0, s5, 0
	call {vg_brainpoolp512r1_mul}
	addi s5, s3, 0
	call {vg_brainpoolp512r1_inv_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1152
	addi a2, zero, 960
	addi a3, zero, 1920
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1152
	addi a3, zero, 320
	call {vg_brainpoolp512r1_mul_mod_p}
	addi t3, zero, 0
	ld t4, 1088(s5)
	or t3, t3, t4
	ld t4, 1096(s5)
	or t3, t3, t4
	ld t4, 1104(s5)
	or t3, t3, t4
	ld t4, 1112(s5)
	or t3, t3, t4
	ld t4, 1120(s5)
	or t3, t3, t4
	ld t4, 1128(s5)
	or t3, t3, t4
	ld t4, 1136(s5)
	or t3, t3, t4
	ld t4, 1144(s5)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	xori a7, a7, -1
	addi t0, s5, 2047
	ld t0, 833(t0)
	and t0, t0, a7
	addi s5, s5, 2047
	sd t0, 833(s5)
	addi s5, s5, -2047
	addi a7, s5, 2047
	ld a7, 833(a7)
	ld t0, 1272(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 0(s2)
	srli t1, t0, 48
	sb t1, 1(s2)
	srli t1, t0, 40
	sb t1, 2(s2)
	srli t1, t0, 32
	sb t1, 3(s2)
	srli t1, t0, 24
	sb t1, 4(s2)
	srli t1, t0, 16
	sb t1, 5(s2)
	srli t1, t0, 8
	sb t1, 6(s2)
	srli t1, t0, 0
	sb t1, 7(s2)
	ld t0, 1264(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 8(s2)
	srli t1, t0, 48
	sb t1, 9(s2)
	srli t1, t0, 40
	sb t1, 10(s2)
	srli t1, t0, 32
	sb t1, 11(s2)
	srli t1, t0, 24
	sb t1, 12(s2)
	srli t1, t0, 16
	sb t1, 13(s2)
	srli t1, t0, 8
	sb t1, 14(s2)
	srli t1, t0, 0
	sb t1, 15(s2)
	ld t0, 1256(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 16(s2)
	srli t1, t0, 48
	sb t1, 17(s2)
	srli t1, t0, 40
	sb t1, 18(s2)
	srli t1, t0, 32
	sb t1, 19(s2)
	srli t1, t0, 24
	sb t1, 20(s2)
	srli t1, t0, 16
	sb t1, 21(s2)
	srli t1, t0, 8
	sb t1, 22(s2)
	srli t1, t0, 0
	sb t1, 23(s2)
	ld t0, 1248(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 24(s2)
	srli t1, t0, 48
	sb t1, 25(s2)
	srli t1, t0, 40
	sb t1, 26(s2)
	srli t1, t0, 32
	sb t1, 27(s2)
	srli t1, t0, 24
	sb t1, 28(s2)
	srli t1, t0, 16
	sb t1, 29(s2)
	srli t1, t0, 8
	sb t1, 30(s2)
	srli t1, t0, 0
	sb t1, 31(s2)
	ld t0, 1240(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 32(s2)
	srli t1, t0, 48
	sb t1, 33(s2)
	srli t1, t0, 40
	sb t1, 34(s2)
	srli t1, t0, 32
	sb t1, 35(s2)
	srli t1, t0, 24
	sb t1, 36(s2)
	srli t1, t0, 16
	sb t1, 37(s2)
	srli t1, t0, 8
	sb t1, 38(s2)
	srli t1, t0, 0
	sb t1, 39(s2)
	ld t0, 1232(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 40(s2)
	srli t1, t0, 48
	sb t1, 41(s2)
	srli t1, t0, 40
	sb t1, 42(s2)
	srli t1, t0, 32
	sb t1, 43(s2)
	srli t1, t0, 24
	sb t1, 44(s2)
	srli t1, t0, 16
	sb t1, 45(s2)
	srli t1, t0, 8
	sb t1, 46(s2)
	srli t1, t0, 0
	sb t1, 47(s2)
	ld t0, 1224(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 48(s2)
	srli t1, t0, 48
	sb t1, 49(s2)
	srli t1, t0, 40
	sb t1, 50(s2)
	srli t1, t0, 32
	sb t1, 51(s2)
	srli t1, t0, 24
	sb t1, 52(s2)
	srli t1, t0, 16
	sb t1, 53(s2)
	srli t1, t0, 8
	sb t1, 54(s2)
	srli t1, t0, 0
	sb t1, 55(s2)
	ld t0, 1216(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 56(s2)
	srli t1, t0, 48
	sb t1, 57(s2)
	srli t1, t0, 40
	sb t1, 58(s2)
	srli t1, t0, 32
	sb t1, 59(s2)
	srli t1, t0, 24
	sb t1, 60(s2)
	srli t1, t0, 16
	sb t1, 61(s2)
	srli t1, t0, 8
	sb t1, 62(s2)
	srli t1, t0, 0
	sb t1, 63(s2)
	addi a0, s5, 2047
	ld a0, 833(a0)
	andi a0, a0, 1
	ld ra, 24(s5)
	ld s2, 16(s5)
	ld s1, 8(s5)
	ld s3, 32(s5)
	ld s5, 0(s5)
	addi t0, zero, 0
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
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop
