// The functions of `src/internal/vg_slhdsa_shake_fors_128f.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_fors_128f:
	.option push
	.option arch, +m, +c
	sd s2, 256(a0)
	sd s3, 264(a0)
	sd s4, 272(a0)
	sd s5, 280(a0)
	sd s6, 288(a0)
	sd s7, 296(a0)
	sd s8, 304(a0)
	sd s9, 312(a0)
	sd ra, 320(a0)
	addi s2, a0, 0
	addi s6, a1, 0
	addi s3, a2, 0
	lbu t0, 768(s2)
	slli t0, t0, 16
	lbu t2, 769(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 770(s2)
	or t0, t0, t2
	srli t0, t0, 18
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1536(s2)
	lbu t0, 768(s2)
	slli t0, t0, 16
	lbu t2, 769(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 770(s2)
	or t0, t0, t2
	srli t0, t0, 12
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1544(s2)
	lbu t0, 769(s2)
	slli t0, t0, 16
	lbu t2, 770(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 771(s2)
	or t0, t0, t2
	srli t0, t0, 14
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1552(s2)
	lbu t0, 770(s2)
	slli t0, t0, 16
	lbu t2, 771(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 772(s2)
	or t0, t0, t2
	srli t0, t0, 16
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1560(s2)
	lbu t0, 771(s2)
	slli t0, t0, 16
	lbu t2, 772(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 773(s2)
	or t0, t0, t2
	srli t0, t0, 18
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1568(s2)
	lbu t0, 771(s2)
	slli t0, t0, 16
	lbu t2, 772(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 773(s2)
	or t0, t0, t2
	srli t0, t0, 12
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1576(s2)
	lbu t0, 772(s2)
	slli t0, t0, 16
	lbu t2, 773(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 774(s2)
	or t0, t0, t2
	srli t0, t0, 14
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1584(s2)
	lbu t0, 773(s2)
	slli t0, t0, 16
	lbu t2, 774(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 775(s2)
	or t0, t0, t2
	srli t0, t0, 16
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1592(s2)
	lbu t0, 774(s2)
	slli t0, t0, 16
	lbu t2, 775(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 776(s2)
	or t0, t0, t2
	srli t0, t0, 18
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1600(s2)
	lbu t0, 774(s2)
	slli t0, t0, 16
	lbu t2, 775(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 776(s2)
	or t0, t0, t2
	srli t0, t0, 12
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1608(s2)
	lbu t0, 775(s2)
	slli t0, t0, 16
	lbu t2, 776(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 777(s2)
	or t0, t0, t2
	srli t0, t0, 14
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1616(s2)
	lbu t0, 776(s2)
	slli t0, t0, 16
	lbu t2, 777(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 778(s2)
	or t0, t0, t2
	srli t0, t0, 16
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1624(s2)
	lbu t0, 777(s2)
	slli t0, t0, 16
	lbu t2, 778(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 779(s2)
	or t0, t0, t2
	srli t0, t0, 18
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1632(s2)
	lbu t0, 777(s2)
	slli t0, t0, 16
	lbu t2, 778(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 779(s2)
	or t0, t0, t2
	srli t0, t0, 12
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1640(s2)
	lbu t0, 778(s2)
	slli t0, t0, 16
	lbu t2, 779(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 780(s2)
	or t0, t0, t2
	srli t0, t0, 14
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1648(s2)
	lbu t0, 779(s2)
	slli t0, t0, 16
	lbu t2, 780(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 781(s2)
	or t0, t0, t2
	srli t0, t0, 16
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1656(s2)
	lbu t0, 780(s2)
	slli t0, t0, 16
	lbu t2, 781(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 782(s2)
	or t0, t0, t2
	srli t0, t0, 18
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1664(s2)
	lbu t0, 780(s2)
	slli t0, t0, 16
	lbu t2, 781(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 782(s2)
	or t0, t0, t2
	srli t0, t0, 12
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1672(s2)
	lbu t0, 781(s2)
	slli t0, t0, 16
	lbu t2, 782(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 783(s2)
	or t0, t0, t2
	srli t0, t0, 14
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1680(s2)
	lbu t0, 782(s2)
	slli t0, t0, 16
	lbu t2, 783(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 784(s2)
	or t0, t0, t2
	srli t0, t0, 16
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1688(s2)
	lbu t0, 783(s2)
	slli t0, t0, 16
	lbu t2, 784(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 785(s2)
	or t0, t0, t2
	srli t0, t0, 18
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1696(s2)
	lbu t0, 783(s2)
	slli t0, t0, 16
	lbu t2, 784(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 785(s2)
	or t0, t0, t2
	srli t0, t0, 12
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1704(s2)
	lbu t0, 784(s2)
	slli t0, t0, 16
	lbu t2, 785(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 786(s2)
	or t0, t0, t2
	srli t0, t0, 14
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1712(s2)
	lbu t0, 785(s2)
	slli t0, t0, 16
	lbu t2, 786(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 787(s2)
	or t0, t0, t2
	srli t0, t0, 16
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1720(s2)
	lbu t0, 786(s2)
	slli t0, t0, 16
	lbu t2, 787(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 788(s2)
	or t0, t0, t2
	srli t0, t0, 18
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1728(s2)
	lbu t0, 786(s2)
	slli t0, t0, 16
	lbu t2, 787(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 788(s2)
	or t0, t0, t2
	srli t0, t0, 12
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1736(s2)
	lbu t0, 787(s2)
	slli t0, t0, 16
	lbu t2, 788(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 789(s2)
	or t0, t0, t2
	srli t0, t0, 14
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1744(s2)
	lbu t0, 788(s2)
	slli t0, t0, 16
	lbu t2, 789(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 790(s2)
	or t0, t0, t2
	srli t0, t0, 16
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1752(s2)
	lbu t0, 789(s2)
	slli t0, t0, 16
	lbu t2, 790(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 791(s2)
	or t0, t0, t2
	srli t0, t0, 18
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1760(s2)
	lbu t0, 789(s2)
	slli t0, t0, 16
	lbu t2, 790(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 791(s2)
	or t0, t0, t2
	srli t0, t0, 12
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1768(s2)
	lbu t0, 790(s2)
	slli t0, t0, 16
	lbu t2, 791(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 792(s2)
	or t0, t0, t2
	srli t0, t0, 14
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1776(s2)
	lbu t0, 791(s2)
	slli t0, t0, 16
	lbu t2, 792(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 793(s2)
	or t0, t0, t2
	srli t0, t0, 16
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1784(s2)
	lbu t0, 792(s2)
	slli t0, t0, 16
	lbu t2, 793(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 794(s2)
	or t0, t0, t2
	srli t0, t0, 18
	addi t2, zero, 63
	and t0, t0, t2
	sd t0, 1792(s2)
	addi s5, zero, 0
	addi s9, zero, 0
20:
	slli t0, s5, 3
	add t0, t0, s2
	ld s4, 1536(t0)
	addi a5, zero, 0
	sb a5, 0(s6)
	sb a5, 1(s6)
	sb a5, 2(s6)
	sb a5, 3(s6)
	sb a5, 4(s6)
	sb a5, 5(s6)
	sb a5, 6(s6)
	sb a5, 7(s6)
	sb a5, 8(s6)
	sb a5, 9(s6)
	sb a5, 10(s6)
	sb a5, 11(s6)
	sb a5, 12(s6)
	sb a5, 13(s6)
	sb a5, 14(s6)
	sb a5, 15(s6)
	sb a5, 16(s6)
	sb a5, 17(s6)
	sb a5, 18(s6)
	sb a5, 19(s6)
	sb a5, 20(s6)
	sb a5, 21(s6)
	sb a5, 22(s6)
	sb a5, 23(s6)
	sb a5, 24(s6)
	sb a5, 25(s6)
	sb a5, 26(s6)
	sb a5, 27(s6)
	sb a5, 28(s6)
	sb a5, 29(s6)
	sb a5, 30(s6)
	sb a5, 31(s6)
	sb a5, 32(s6)
	sb a5, 33(s6)
	sb a5, 34(s6)
	sb a5, 35(s6)
	sb a5, 36(s6)
	sb a5, 37(s6)
	sb a5, 38(s6)
	sb a5, 39(s6)
	sb a5, 40(s6)
	sb a5, 41(s6)
	sb a5, 42(s6)
	sb a5, 43(s6)
	sb a5, 44(s6)
	sb a5, 45(s6)
	sb a5, 46(s6)
	sb a5, 47(s6)
	sb a5, 48(s6)
	sb a5, 49(s6)
	sb a5, 50(s6)
	sb a5, 51(s6)
	sb a5, 52(s6)
	sb a5, 53(s6)
	sb a5, 54(s6)
	sb a5, 55(s6)
	sb a5, 56(s6)
	sb a5, 57(s6)
	sb a5, 58(s6)
	sb a5, 59(s6)
	sb a5, 60(s6)
	sb a5, 61(s6)
	sb a5, 62(s6)
	sb a5, 63(s6)
	sb a5, 64(s6)
	sb a5, 65(s6)
	sb a5, 66(s6)
	sb a5, 67(s6)
	sb a5, 68(s6)
	sb a5, 69(s6)
	sb a5, 70(s6)
	sb a5, 71(s6)
	sb a5, 72(s6)
	sb a5, 73(s6)
	sb a5, 74(s6)
	sb a5, 75(s6)
	sb a5, 76(s6)
	sb a5, 77(s6)
	sb a5, 78(s6)
	sb a5, 79(s6)
	sb a5, 80(s6)
	sb a5, 81(s6)
	sb a5, 82(s6)
	sb a5, 83(s6)
	sb a5, 84(s6)
	sb a5, 85(s6)
	sb a5, 86(s6)
	sb a5, 87(s6)
	sb a5, 88(s6)
	sb a5, 89(s6)
	sb a5, 90(s6)
	sb a5, 91(s6)
	sb a5, 92(s6)
	sb a5, 93(s6)
	sb a5, 94(s6)
	sb a5, 95(s6)
	sb a5, 96(s6)
	sb a5, 97(s6)
	sb a5, 98(s6)
	sb a5, 99(s6)
	sb a5, 100(s6)
	sb a5, 101(s6)
	sb a5, 102(s6)
	sb a5, 103(s6)
	sb a5, 104(s6)
	sb a5, 105(s6)
	sb a5, 106(s6)
	sb a5, 107(s6)
	sb a5, 108(s6)
	sb a5, 109(s6)
	sb a5, 110(s6)
	sb a5, 111(s6)
	addi s7, zero, 0
21:
	addi s8, zero, 0
22:
	add t2, s9, s7
	add t2, t2, s8
	lui t0, 24576
	addiw t0, t0, 0
	sw t0, 1056(s2)
	srli t0, s3, 24
	sb t0, 1060(s2)
	srli t0, s3, 16
	sb t0, 1061(s2)
	srli t0, s3, 8
	sb t0, 1062(s2)
	srli t0, s3, 0
	sb t0, 1063(s2)
	addi t0, zero, 0
	sw t0, 1064(s2)
	addi t3, t2, 0
	srli t0, t3, 24
	sb t0, 1068(s2)
	srli t0, t3, 16
	sb t0, 1069(s2)
	srli t0, t3, 8
	sb t0, 1070(s2)
	srli t0, t3, 0
	sb t0, 1071(s2)
	ld t6, 640(s2)
	sd t6, 1072(s2)
	ld t6, 648(s2)
	sd t6, 1080(s2)
	lui t0, 24576
	addiw t0, t0, 0
	sw t0, 1184(s2)
	srli t0, s3, 24
	sb t0, 1188(s2)
	srli t0, s3, 16
	sb t0, 1189(s2)
	srli t0, s3, 8
	sb t0, 1190(s2)
	srli t0, s3, 0
	sb t0, 1191(s2)
	addi t0, zero, 0
	sw t0, 1192(s2)
	addi t3, t2, 1
	srli t0, t3, 24
	sb t0, 1196(s2)
	srli t0, t3, 16
	sb t0, 1197(s2)
	srli t0, t3, 8
	sb t0, 1198(s2)
	srli t0, t3, 0
	sb t0, 1199(s2)
	ld t6, 640(s2)
	sd t6, 1200(s2)
	ld t6, 648(s2)
	sd t6, 1208(s2)
	lui t0, 24576
	addiw t0, t0, 0
	sw t0, 1312(s2)
	srli t0, s3, 24
	sb t0, 1316(s2)
	srli t0, s3, 16
	sb t0, 1317(s2)
	srli t0, s3, 8
	sb t0, 1318(s2)
	srli t0, s3, 0
	sb t0, 1319(s2)
	addi t0, zero, 0
	sw t0, 1320(s2)
	addi t3, t2, 2
	srli t0, t3, 24
	sb t0, 1324(s2)
	srli t0, t3, 16
	sb t0, 1325(s2)
	srli t0, t3, 8
	sb t0, 1326(s2)
	srli t0, t3, 0
	sb t0, 1327(s2)
	ld t6, 640(s2)
	sd t6, 1328(s2)
	ld t6, 648(s2)
	sd t6, 1336(s2)
	lui t0, 24576
	addiw t0, t0, 0
	sw t0, 1440(s2)
	srli t0, s3, 24
	sb t0, 1444(s2)
	srli t0, s3, 16
	sb t0, 1445(s2)
	srli t0, s3, 8
	sb t0, 1446(s2)
	srli t0, s3, 0
	sb t0, 1447(s2)
	addi t0, zero, 0
	sw t0, 1448(s2)
	addi t3, t2, 3
	srli t0, t3, 24
	sb t0, 1452(s2)
	srli t0, t3, 16
	sb t0, 1453(s2)
	srli t0, t3, 8
	sb t0, 1454(s2)
	srli t0, t3, 0
	sb t0, 1455(s2)
	ld t6, 640(s2)
	sd t6, 1456(s2)
	ld t6, 648(s2)
	sd t6, 1464(s2)
	addi a0, s2, 1024
	addi a1, zero, 128
	addi a2, zero, 64
	addi a3, a0, 48
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash4_n16}
	add t3, s7, s8
	addi t4, t3, 0
	xor t4, t4, s4
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1072(s2)
	and t6, t6, t4
	lbu a5, 0(s6)
	lbu a6, 1(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(s6)
	lbu a6, 5(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 0(s6)
	srli a6, a5, 8
	sb a6, 1(s6)
	srli a6, a5, 16
	sb a6, 2(s6)
	srli a6, a5, 24
	sb a6, 3(s6)
	srli a6, a5, 32
	sb a6, 4(s6)
	srli a7, a6, 8
	sb a7, 5(s6)
	srli a7, a6, 16
	sb a7, 6(s6)
	srli a7, a6, 24
	sb a7, 7(s6)
	ld t6, 1080(s2)
	and t6, t6, t4
	lbu a5, 8(s6)
	lbu a6, 9(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(s6)
	lbu a6, 13(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 8(s6)
	srli a6, a5, 8
	sb a6, 9(s6)
	srli a6, a5, 16
	sb a6, 10(s6)
	srli a6, a5, 24
	sb a6, 11(s6)
	srli a6, a5, 32
	sb a6, 12(s6)
	srli a7, a6, 8
	sb a7, 13(s6)
	srli a7, a6, 16
	sb a7, 14(s6)
	srli a7, a6, 24
	sb a7, 15(s6)
	addi t4, t3, 1
	xor t4, t4, s4
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1200(s2)
	and t6, t6, t4
	lbu a5, 0(s6)
	lbu a6, 1(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(s6)
	lbu a6, 5(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 0(s6)
	srli a6, a5, 8
	sb a6, 1(s6)
	srli a6, a5, 16
	sb a6, 2(s6)
	srli a6, a5, 24
	sb a6, 3(s6)
	srli a6, a5, 32
	sb a6, 4(s6)
	srli a7, a6, 8
	sb a7, 5(s6)
	srli a7, a6, 16
	sb a7, 6(s6)
	srli a7, a6, 24
	sb a7, 7(s6)
	ld t6, 1208(s2)
	and t6, t6, t4
	lbu a5, 8(s6)
	lbu a6, 9(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(s6)
	lbu a6, 13(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 8(s6)
	srli a6, a5, 8
	sb a6, 9(s6)
	srli a6, a5, 16
	sb a6, 10(s6)
	srli a6, a5, 24
	sb a6, 11(s6)
	srli a6, a5, 32
	sb a6, 12(s6)
	srli a7, a6, 8
	sb a7, 13(s6)
	srli a7, a6, 16
	sb a7, 14(s6)
	srli a7, a6, 24
	sb a7, 15(s6)
	addi t4, t3, 2
	xor t4, t4, s4
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1328(s2)
	and t6, t6, t4
	lbu a5, 0(s6)
	lbu a6, 1(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(s6)
	lbu a6, 5(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 0(s6)
	srli a6, a5, 8
	sb a6, 1(s6)
	srli a6, a5, 16
	sb a6, 2(s6)
	srli a6, a5, 24
	sb a6, 3(s6)
	srli a6, a5, 32
	sb a6, 4(s6)
	srli a7, a6, 8
	sb a7, 5(s6)
	srli a7, a6, 16
	sb a7, 6(s6)
	srli a7, a6, 24
	sb a7, 7(s6)
	ld t6, 1336(s2)
	and t6, t6, t4
	lbu a5, 8(s6)
	lbu a6, 9(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(s6)
	lbu a6, 13(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 8(s6)
	srli a6, a5, 8
	sb a6, 9(s6)
	srli a6, a5, 16
	sb a6, 10(s6)
	srli a6, a5, 24
	sb a6, 11(s6)
	srli a6, a5, 32
	sb a6, 12(s6)
	srli a7, a6, 8
	sb a7, 13(s6)
	srli a7, a6, 16
	sb a7, 14(s6)
	srli a7, a6, 24
	sb a7, 15(s6)
	addi t4, t3, 3
	xor t4, t4, s4
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1456(s2)
	and t6, t6, t4
	lbu a5, 0(s6)
	lbu a6, 1(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(s6)
	lbu a6, 5(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 0(s6)
	srli a6, a5, 8
	sb a6, 1(s6)
	srli a6, a5, 16
	sb a6, 2(s6)
	srli a6, a5, 24
	sb a6, 3(s6)
	srli a6, a5, 32
	sb a6, 4(s6)
	srli a7, a6, 8
	sb a7, 5(s6)
	srli a7, a6, 16
	sb a7, 6(s6)
	srli a7, a6, 24
	sb a7, 7(s6)
	ld t6, 1464(s2)
	and t6, t6, t4
	lbu a5, 8(s6)
	lbu a6, 9(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(s6)
	lbu a6, 13(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 8(s6)
	srli a6, a5, 8
	sb a6, 9(s6)
	srli a6, a5, 16
	sb a6, 10(s6)
	srli a6, a5, 24
	sb a6, 11(s6)
	srli a6, a5, 32
	sb a6, 12(s6)
	srli a7, a6, 8
	sb a7, 13(s6)
	srli a7, a6, 16
	sb a7, 14(s6)
	srli a7, a6, 24
	sb a7, 15(s6)
	lui t0, 12288
	addiw t0, t0, 0
	sw t0, 1056(s2)
	lui t0, 12288
	addiw t0, t0, 0
	sw t0, 1184(s2)
	lui t0, 12288
	addiw t0, t0, 0
	sw t0, 1312(s2)
	lui t0, 12288
	addiw t0, t0, 0
	sw t0, 1440(s2)
	addi a0, s2, 1024
	addi a1, zero, 128
	addi a2, zero, 64
	addi a3, a0, 48
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash4_n16}
	addi t2, s8, 0
	slli t2, t2, 4
	add t2, t2, s2
	lui t3, 3
	addiw t3, t3, 32
	add t3, t2, t3
	ld t6, 1072(s2)
	sd t6, 0(t3)
	ld t6, 1080(s2)
	sd t6, 8(t3)
	ld t6, 1200(s2)
	sd t6, 16(t3)
	ld t6, 1208(s2)
	sd t6, 24(t3)
	ld t6, 1328(s2)
	sd t6, 32(t3)
	ld t6, 1336(s2)
	sd t6, 40(t3)
	ld t6, 1456(s2)
	sd t6, 48(t3)
	ld t6, 1464(s2)
	sd t6, 56(t3)
	addi s8, s8, 4
	addi t0, s8, -64
	bnez t0, 22b
	addi t2, s6, 16
	add t3, s9, s7
	addi t0, s7, 0
	sd t0, 472(s2)
	addi t0, t3, 0
	sd t0, 480(s2)
	addi t0, zero, 3
	sd t0, 488(s2)
	addi t0, s3, 0
	sd t0, 496(s2)
	addi a0, s2, 0
	lui a1, 3
	addiw a1, a1, 32
	add a1, s2, a1
	addi a2, zero, 64
	addi a3, zero, 0
	addi a4, t2, 0
	addi a5, s4, 0
	call {vg_slhdsa_shake_levels_n16}
	srli t2, s7, 6
	slli t2, t2, 4
	add t2, t2, s2
	lui t3, 7
	addiw t3, t3, 288
	add t3, t2, t3
	lui t4, 3
	addiw t4, t4, 32
	add t4, s2, t4
	ld t6, 0(t4)
	sd t6, 0(t3)
	ld t6, 8(t4)
	sd t6, 8(t3)
	addi s7, s7, 64
	addi t2, zero, 64
	sub t0, s7, t2
	bnez t0, 21b
	addi t2, s5, 0
	slli t2, t2, 4
	add t2, t2, s2
	lui t3, 1
	addiw t3, t3, -560
	add t3, t2, t3
	lui t4, 7
	addiw t4, t4, 288
	add t4, s2, t4
	ld t6, 0(t4)
	sd t6, 0(t3)
	ld t6, 8(t4)
	sd t6, 8(t3)
	addi t2, s6, 112
	addi s6, t2, 0
	addi t2, zero, 64
	add s9, s9, t2
	addi s5, s5, 1
	addi t0, s5, -33
	bnez t0, 20b
	lui t2, 1
	addiw t2, t2, -592
	add t2, s2, t2
	lui t0, 16384
	addiw t0, t0, 0
	sw t0, 16(t2)
	srli t0, s3, 24
	sb t0, 20(t2)
	srli t0, s3, 16
	sb t0, 21(t2)
	srli t0, s3, 8
	sb t0, 22(t2)
	srli t0, s3, 0
	sb t0, 23(t2)
	addi t0, zero, 0
	sw t0, 24(t2)
	addi t0, zero, 0
	sw t0, 28(t2)
	lui a0, 1
	addiw a0, a0, -608
	add a0, s2, a0
	lui a1, 1
	addiw a1, a1, -1888
	addi a2, zero, 576
	addi a3, a0, 48
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash1_n16}
	lui t2, 1
	addiw t2, t2, -560
	add t2, s2, t2
	ld t6, 0(t2)
	sd t6, 960(s2)
	ld t6, 8(t2)
	sd t6, 968(s2)
	ld s3, 264(s2)
	ld s4, 272(s2)
	ld s5, 280(s2)
	ld s6, 288(s2)
	ld s7, 296(s2)
	ld s8, 304(s2)
	ld s9, 312(s2)
	ld ra, 320(s2)
	ld s2, 256(s2)
	ret
	.p2align 6
	.option pop
