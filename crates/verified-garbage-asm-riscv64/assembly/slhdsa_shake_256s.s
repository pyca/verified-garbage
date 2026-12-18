// The functions of `src/slhdsa_shake_256s.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_256s_keygen:
	.option push
	.option arch, +m, +c
	sd s2, 512(a3)
	sd s3, 520(a3)
	sd s4, 528(a3)
	sd s5, 536(a3)
	sd s6, 544(a3)
	sd s7, 552(a3)
	sd s8, 560(a3)
	sd ra, 568(a3)
	addi s2, a3, 0
	addi s3, a1, 0
	addi s4, a2, 0
	lbu a5, 0(a0)
	lbu a6, 1(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(a0)
	lbu a6, 5(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 640(s2)
	lbu a5, 8(a0)
	lbu a6, 9(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(a0)
	lbu a6, 13(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 648(s2)
	lbu a5, 16(a0)
	lbu a6, 17(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(a0)
	lbu a6, 21(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 656(s2)
	lbu a5, 24(a0)
	lbu a6, 25(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(a0)
	lbu a6, 29(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 664(s2)
	lbu a5, 32(a0)
	lbu a6, 33(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 34(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 35(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 36(a0)
	lbu a6, 37(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 38(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 39(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 672(s2)
	lbu a5, 40(a0)
	lbu a6, 41(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 42(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 43(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 44(a0)
	lbu a6, 45(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 46(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 47(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 680(s2)
	lbu a5, 48(a0)
	lbu a6, 49(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 50(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 51(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 52(a0)
	lbu a6, 53(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 54(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 55(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 688(s2)
	lbu a5, 56(a0)
	lbu a6, 57(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 58(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 59(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 60(a0)
	lbu a6, 61(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 62(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 63(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 696(s2)
	lbu a5, 64(a0)
	lbu a6, 65(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 66(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 67(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 68(a0)
	lbu a6, 69(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 70(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 71(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 704(s2)
	lbu a5, 72(a0)
	lbu a6, 73(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 74(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 75(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 76(a0)
	lbu a6, 77(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 78(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 79(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 712(s2)
	lbu a5, 80(a0)
	lbu a6, 81(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 82(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 83(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 84(a0)
	lbu a6, 85(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 86(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 87(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 720(s2)
	lbu a5, 88(a0)
	lbu a6, 89(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 90(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 91(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 92(a0)
	lbu a6, 93(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 94(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 95(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 728(s2)
	lui t3, 1
	addiw t3, t3, -2048
	add t3, s2, t3
	addi t4, s2, 704
	ld t6, 704(s2)
	sd t6, 1024(s2)
	ld t6, 712(s2)
	sd t6, 1032(s2)
	ld t6, 720(s2)
	sd t6, 1040(s2)
	ld t6, 728(s2)
	sd t6, 1048(s2)
	lui t2, 1
	addiw t2, t2, -608
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 720(s2)
	sd t6, 16(t2)
	ld t6, 728(s2)
	sd t6, 24(t2)
	ld t6, 704(s2)
	sd t6, 1152(s2)
	ld t6, 712(s2)
	sd t6, 1160(s2)
	ld t6, 720(s2)
	sd t6, 1168(s2)
	ld t6, 728(s2)
	sd t6, 1176(s2)
	lui t2, 1
	addiw t2, t2, 1600
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 720(s2)
	sd t6, 16(t2)
	ld t6, 728(s2)
	sd t6, 24(t2)
	ld t6, 704(s2)
	sd t6, 1280(s2)
	ld t6, 712(s2)
	sd t6, 1288(s2)
	ld t6, 720(s2)
	sd t6, 1296(s2)
	ld t6, 728(s2)
	sd t6, 1304(s2)
	lui t2, 2
	addiw t2, t2, -288
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 720(s2)
	sd t6, 16(t2)
	ld t6, 728(s2)
	sd t6, 24(t2)
	ld t6, 704(s2)
	sd t6, 1408(s2)
	ld t6, 712(s2)
	sd t6, 1416(s2)
	ld t6, 720(s2)
	sd t6, 1424(s2)
	ld t6, 728(s2)
	sd t6, 1432(s2)
	lui t2, 2
	addiw t2, t2, 1920
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 720(s2)
	sd t6, 16(t2)
	ld t6, 728(s2)
	sd t6, 24(t2)
	addi t3, zero, 7
	addi t4, zero, 0
	addi t1, zero, 0
	srli t0, t3, 24
	sb t0, 1056(s2)
	srli t0, t3, 16
	sb t0, 1057(s2)
	srli t0, t3, 8
	sb t0, 1058(s2)
	srli t0, t3, 0
	sb t0, 1059(s2)
	sw t1, 1060(s2)
	srli t0, t4, 56
	sb t0, 1064(s2)
	srli t0, t4, 48
	sb t0, 1065(s2)
	srli t0, t4, 40
	sb t0, 1066(s2)
	srli t0, t4, 32
	sb t0, 1067(s2)
	srli t0, t4, 24
	sb t0, 1068(s2)
	srli t0, t4, 16
	sb t0, 1069(s2)
	srli t0, t4, 8
	sb t0, 1070(s2)
	srli t0, t4, 0
	sb t0, 1071(s2)
	lui t2, 1
	addiw t2, t2, -576
	add t2, s2, t2
	srli t0, t3, 24
	sb t0, 0(t2)
	srli t0, t3, 16
	sb t0, 1(t2)
	srli t0, t3, 8
	sb t0, 2(t2)
	srli t0, t3, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, t4, 56
	sb t0, 8(t2)
	srli t0, t4, 48
	sb t0, 9(t2)
	srli t0, t4, 40
	sb t0, 10(t2)
	srli t0, t4, 32
	sb t0, 11(t2)
	srli t0, t4, 24
	sb t0, 12(t2)
	srli t0, t4, 16
	sb t0, 13(t2)
	srli t0, t4, 8
	sb t0, 14(t2)
	srli t0, t4, 0
	sb t0, 15(t2)
	srli t0, t3, 24
	sb t0, 1184(s2)
	srli t0, t3, 16
	sb t0, 1185(s2)
	srli t0, t3, 8
	sb t0, 1186(s2)
	srli t0, t3, 0
	sb t0, 1187(s2)
	sw t1, 1188(s2)
	srli t0, t4, 56
	sb t0, 1192(s2)
	srli t0, t4, 48
	sb t0, 1193(s2)
	srli t0, t4, 40
	sb t0, 1194(s2)
	srli t0, t4, 32
	sb t0, 1195(s2)
	srli t0, t4, 24
	sb t0, 1196(s2)
	srli t0, t4, 16
	sb t0, 1197(s2)
	srli t0, t4, 8
	sb t0, 1198(s2)
	srli t0, t4, 0
	sb t0, 1199(s2)
	lui t2, 1
	addiw t2, t2, 1632
	add t2, s2, t2
	srli t0, t3, 24
	sb t0, 0(t2)
	srli t0, t3, 16
	sb t0, 1(t2)
	srli t0, t3, 8
	sb t0, 2(t2)
	srli t0, t3, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, t4, 56
	sb t0, 8(t2)
	srli t0, t4, 48
	sb t0, 9(t2)
	srli t0, t4, 40
	sb t0, 10(t2)
	srli t0, t4, 32
	sb t0, 11(t2)
	srli t0, t4, 24
	sb t0, 12(t2)
	srli t0, t4, 16
	sb t0, 13(t2)
	srli t0, t4, 8
	sb t0, 14(t2)
	srli t0, t4, 0
	sb t0, 15(t2)
	srli t0, t3, 24
	sb t0, 1312(s2)
	srli t0, t3, 16
	sb t0, 1313(s2)
	srli t0, t3, 8
	sb t0, 1314(s2)
	srli t0, t3, 0
	sb t0, 1315(s2)
	sw t1, 1316(s2)
	srli t0, t4, 56
	sb t0, 1320(s2)
	srli t0, t4, 48
	sb t0, 1321(s2)
	srli t0, t4, 40
	sb t0, 1322(s2)
	srli t0, t4, 32
	sb t0, 1323(s2)
	srli t0, t4, 24
	sb t0, 1324(s2)
	srli t0, t4, 16
	sb t0, 1325(s2)
	srli t0, t4, 8
	sb t0, 1326(s2)
	srli t0, t4, 0
	sb t0, 1327(s2)
	lui t2, 2
	addiw t2, t2, -256
	add t2, s2, t2
	srli t0, t3, 24
	sb t0, 0(t2)
	srli t0, t3, 16
	sb t0, 1(t2)
	srli t0, t3, 8
	sb t0, 2(t2)
	srli t0, t3, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, t4, 56
	sb t0, 8(t2)
	srli t0, t4, 48
	sb t0, 9(t2)
	srli t0, t4, 40
	sb t0, 10(t2)
	srli t0, t4, 32
	sb t0, 11(t2)
	srli t0, t4, 24
	sb t0, 12(t2)
	srli t0, t4, 16
	sb t0, 13(t2)
	srli t0, t4, 8
	sb t0, 14(t2)
	srli t0, t4, 0
	sb t0, 15(t2)
	srli t0, t3, 24
	sb t0, 1440(s2)
	srli t0, t3, 16
	sb t0, 1441(s2)
	srli t0, t3, 8
	sb t0, 1442(s2)
	srli t0, t3, 0
	sb t0, 1443(s2)
	sw t1, 1444(s2)
	srli t0, t4, 56
	sb t0, 1448(s2)
	srli t0, t4, 48
	sb t0, 1449(s2)
	srli t0, t4, 40
	sb t0, 1450(s2)
	srli t0, t4, 32
	sb t0, 1451(s2)
	srli t0, t4, 24
	sb t0, 1452(s2)
	srli t0, t4, 16
	sb t0, 1453(s2)
	srli t0, t4, 8
	sb t0, 1454(s2)
	srli t0, t4, 0
	sb t0, 1455(s2)
	lui t2, 2
	addiw t2, t2, 1952
	add t2, s2, t2
	srli t0, t3, 24
	sb t0, 0(t2)
	srli t0, t3, 16
	sb t0, 1(t2)
	srli t0, t3, 8
	sb t0, 2(t2)
	srli t0, t3, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, t4, 56
	sb t0, 8(t2)
	srli t0, t4, 48
	sb t0, 9(t2)
	srli t0, t4, 40
	sb t0, 10(t2)
	srli t0, t4, 32
	sb t0, 11(t2)
	srli t0, t4, 24
	sb t0, 12(t2)
	srli t0, t4, 16
	sb t0, 13(t2)
	srli t0, t4, 8
	sb t0, 14(t2)
	srli t0, t4, 0
	sb t0, 15(t2)
	addi a0, s2, 0
	addi a1, zero, -1
	srli a1, a1, 32
	lui a2, 7
	addiw a2, a2, 1312
	add a2, s2, a2
	call {vg_slhdsa_shake_xmss_256s}
	ld t6, 960(s2)
	sd t6, 736(s2)
	ld t6, 968(s2)
	sd t6, 744(s2)
	ld t6, 976(s2)
	sd t6, 752(s2)
	ld t6, 984(s2)
	sd t6, 760(s2)
	ld a5, 640(s2)
	sb a5, 0(s3)
	srli a6, a5, 8
	sb a6, 1(s3)
	srli a6, a5, 16
	sb a6, 2(s3)
	srli a6, a5, 24
	sb a6, 3(s3)
	srli a6, a5, 32
	sb a6, 4(s3)
	srli a7, a6, 8
	sb a7, 5(s3)
	srli a7, a6, 16
	sb a7, 6(s3)
	srli a7, a6, 24
	sb a7, 7(s3)
	ld a5, 648(s2)
	sb a5, 8(s3)
	srli a6, a5, 8
	sb a6, 9(s3)
	srli a6, a5, 16
	sb a6, 10(s3)
	srli a6, a5, 24
	sb a6, 11(s3)
	srli a6, a5, 32
	sb a6, 12(s3)
	srli a7, a6, 8
	sb a7, 13(s3)
	srli a7, a6, 16
	sb a7, 14(s3)
	srli a7, a6, 24
	sb a7, 15(s3)
	ld a5, 656(s2)
	sb a5, 16(s3)
	srli a6, a5, 8
	sb a6, 17(s3)
	srli a6, a5, 16
	sb a6, 18(s3)
	srli a6, a5, 24
	sb a6, 19(s3)
	srli a6, a5, 32
	sb a6, 20(s3)
	srli a7, a6, 8
	sb a7, 21(s3)
	srli a7, a6, 16
	sb a7, 22(s3)
	srli a7, a6, 24
	sb a7, 23(s3)
	ld a5, 664(s2)
	sb a5, 24(s3)
	srli a6, a5, 8
	sb a6, 25(s3)
	srli a6, a5, 16
	sb a6, 26(s3)
	srli a6, a5, 24
	sb a6, 27(s3)
	srli a6, a5, 32
	sb a6, 28(s3)
	srli a7, a6, 8
	sb a7, 29(s3)
	srli a7, a6, 16
	sb a7, 30(s3)
	srli a7, a6, 24
	sb a7, 31(s3)
	ld a5, 672(s2)
	sb a5, 32(s3)
	srli a6, a5, 8
	sb a6, 33(s3)
	srli a6, a5, 16
	sb a6, 34(s3)
	srli a6, a5, 24
	sb a6, 35(s3)
	srli a6, a5, 32
	sb a6, 36(s3)
	srli a7, a6, 8
	sb a7, 37(s3)
	srli a7, a6, 16
	sb a7, 38(s3)
	srli a7, a6, 24
	sb a7, 39(s3)
	ld a5, 680(s2)
	sb a5, 40(s3)
	srli a6, a5, 8
	sb a6, 41(s3)
	srli a6, a5, 16
	sb a6, 42(s3)
	srli a6, a5, 24
	sb a6, 43(s3)
	srli a6, a5, 32
	sb a6, 44(s3)
	srli a7, a6, 8
	sb a7, 45(s3)
	srli a7, a6, 16
	sb a7, 46(s3)
	srli a7, a6, 24
	sb a7, 47(s3)
	ld a5, 688(s2)
	sb a5, 48(s3)
	srli a6, a5, 8
	sb a6, 49(s3)
	srli a6, a5, 16
	sb a6, 50(s3)
	srli a6, a5, 24
	sb a6, 51(s3)
	srli a6, a5, 32
	sb a6, 52(s3)
	srli a7, a6, 8
	sb a7, 53(s3)
	srli a7, a6, 16
	sb a7, 54(s3)
	srli a7, a6, 24
	sb a7, 55(s3)
	ld a5, 696(s2)
	sb a5, 56(s3)
	srli a6, a5, 8
	sb a6, 57(s3)
	srli a6, a5, 16
	sb a6, 58(s3)
	srli a6, a5, 24
	sb a6, 59(s3)
	srli a6, a5, 32
	sb a6, 60(s3)
	srli a7, a6, 8
	sb a7, 61(s3)
	srli a7, a6, 16
	sb a7, 62(s3)
	srli a7, a6, 24
	sb a7, 63(s3)
	ld a5, 704(s2)
	sb a5, 64(s3)
	srli a6, a5, 8
	sb a6, 65(s3)
	srli a6, a5, 16
	sb a6, 66(s3)
	srli a6, a5, 24
	sb a6, 67(s3)
	srli a6, a5, 32
	sb a6, 68(s3)
	srli a7, a6, 8
	sb a7, 69(s3)
	srli a7, a6, 16
	sb a7, 70(s3)
	srli a7, a6, 24
	sb a7, 71(s3)
	ld a5, 712(s2)
	sb a5, 72(s3)
	srli a6, a5, 8
	sb a6, 73(s3)
	srli a6, a5, 16
	sb a6, 74(s3)
	srli a6, a5, 24
	sb a6, 75(s3)
	srli a6, a5, 32
	sb a6, 76(s3)
	srli a7, a6, 8
	sb a7, 77(s3)
	srli a7, a6, 16
	sb a7, 78(s3)
	srli a7, a6, 24
	sb a7, 79(s3)
	ld a5, 720(s2)
	sb a5, 80(s3)
	srli a6, a5, 8
	sb a6, 81(s3)
	srli a6, a5, 16
	sb a6, 82(s3)
	srli a6, a5, 24
	sb a6, 83(s3)
	srli a6, a5, 32
	sb a6, 84(s3)
	srli a7, a6, 8
	sb a7, 85(s3)
	srli a7, a6, 16
	sb a7, 86(s3)
	srli a7, a6, 24
	sb a7, 87(s3)
	ld a5, 728(s2)
	sb a5, 88(s3)
	srli a6, a5, 8
	sb a6, 89(s3)
	srli a6, a5, 16
	sb a6, 90(s3)
	srli a6, a5, 24
	sb a6, 91(s3)
	srli a6, a5, 32
	sb a6, 92(s3)
	srli a7, a6, 8
	sb a7, 93(s3)
	srli a7, a6, 16
	sb a7, 94(s3)
	srli a7, a6, 24
	sb a7, 95(s3)
	ld a5, 736(s2)
	sb a5, 96(s3)
	srli a6, a5, 8
	sb a6, 97(s3)
	srli a6, a5, 16
	sb a6, 98(s3)
	srli a6, a5, 24
	sb a6, 99(s3)
	srli a6, a5, 32
	sb a6, 100(s3)
	srli a7, a6, 8
	sb a7, 101(s3)
	srli a7, a6, 16
	sb a7, 102(s3)
	srli a7, a6, 24
	sb a7, 103(s3)
	ld a5, 744(s2)
	sb a5, 104(s3)
	srli a6, a5, 8
	sb a6, 105(s3)
	srli a6, a5, 16
	sb a6, 106(s3)
	srli a6, a5, 24
	sb a6, 107(s3)
	srli a6, a5, 32
	sb a6, 108(s3)
	srli a7, a6, 8
	sb a7, 109(s3)
	srli a7, a6, 16
	sb a7, 110(s3)
	srli a7, a6, 24
	sb a7, 111(s3)
	ld a5, 752(s2)
	sb a5, 112(s3)
	srli a6, a5, 8
	sb a6, 113(s3)
	srli a6, a5, 16
	sb a6, 114(s3)
	srli a6, a5, 24
	sb a6, 115(s3)
	srli a6, a5, 32
	sb a6, 116(s3)
	srli a7, a6, 8
	sb a7, 117(s3)
	srli a7, a6, 16
	sb a7, 118(s3)
	srli a7, a6, 24
	sb a7, 119(s3)
	ld a5, 760(s2)
	sb a5, 120(s3)
	srli a6, a5, 8
	sb a6, 121(s3)
	srli a6, a5, 16
	sb a6, 122(s3)
	srli a6, a5, 24
	sb a6, 123(s3)
	srli a6, a5, 32
	sb a6, 124(s3)
	srli a7, a6, 8
	sb a7, 125(s3)
	srli a7, a6, 16
	sb a7, 126(s3)
	srli a7, a6, 24
	sb a7, 127(s3)
	ld a5, 704(s2)
	sb a5, 0(s4)
	srli a6, a5, 8
	sb a6, 1(s4)
	srli a6, a5, 16
	sb a6, 2(s4)
	srli a6, a5, 24
	sb a6, 3(s4)
	srli a6, a5, 32
	sb a6, 4(s4)
	srli a7, a6, 8
	sb a7, 5(s4)
	srli a7, a6, 16
	sb a7, 6(s4)
	srli a7, a6, 24
	sb a7, 7(s4)
	ld a5, 712(s2)
	sb a5, 8(s4)
	srli a6, a5, 8
	sb a6, 9(s4)
	srli a6, a5, 16
	sb a6, 10(s4)
	srli a6, a5, 24
	sb a6, 11(s4)
	srli a6, a5, 32
	sb a6, 12(s4)
	srli a7, a6, 8
	sb a7, 13(s4)
	srli a7, a6, 16
	sb a7, 14(s4)
	srli a7, a6, 24
	sb a7, 15(s4)
	ld a5, 720(s2)
	sb a5, 16(s4)
	srli a6, a5, 8
	sb a6, 17(s4)
	srli a6, a5, 16
	sb a6, 18(s4)
	srli a6, a5, 24
	sb a6, 19(s4)
	srli a6, a5, 32
	sb a6, 20(s4)
	srli a7, a6, 8
	sb a7, 21(s4)
	srli a7, a6, 16
	sb a7, 22(s4)
	srli a7, a6, 24
	sb a7, 23(s4)
	ld a5, 728(s2)
	sb a5, 24(s4)
	srli a6, a5, 8
	sb a6, 25(s4)
	srli a6, a5, 16
	sb a6, 26(s4)
	srli a6, a5, 24
	sb a6, 27(s4)
	srli a6, a5, 32
	sb a6, 28(s4)
	srli a7, a6, 8
	sb a7, 29(s4)
	srli a7, a6, 16
	sb a7, 30(s4)
	srli a7, a6, 24
	sb a7, 31(s4)
	ld a5, 736(s2)
	sb a5, 32(s4)
	srli a6, a5, 8
	sb a6, 33(s4)
	srli a6, a5, 16
	sb a6, 34(s4)
	srli a6, a5, 24
	sb a6, 35(s4)
	srli a6, a5, 32
	sb a6, 36(s4)
	srli a7, a6, 8
	sb a7, 37(s4)
	srli a7, a6, 16
	sb a7, 38(s4)
	srli a7, a6, 24
	sb a7, 39(s4)
	ld a5, 744(s2)
	sb a5, 40(s4)
	srli a6, a5, 8
	sb a6, 41(s4)
	srli a6, a5, 16
	sb a6, 42(s4)
	srli a6, a5, 24
	sb a6, 43(s4)
	srli a6, a5, 32
	sb a6, 44(s4)
	srli a7, a6, 8
	sb a7, 45(s4)
	srli a7, a6, 16
	sb a7, 46(s4)
	srli a7, a6, 24
	sb a7, 47(s4)
	ld a5, 752(s2)
	sb a5, 48(s4)
	srli a6, a5, 8
	sb a6, 49(s4)
	srli a6, a5, 16
	sb a6, 50(s4)
	srli a6, a5, 24
	sb a6, 51(s4)
	srli a6, a5, 32
	sb a6, 52(s4)
	srli a7, a6, 8
	sb a7, 53(s4)
	srli a7, a6, 16
	sb a7, 54(s4)
	srli a7, a6, 24
	sb a7, 55(s4)
	ld a5, 760(s2)
	sb a5, 56(s4)
	srli a6, a5, 8
	sb a6, 57(s4)
	srli a6, a5, 16
	sb a6, 58(s4)
	srli a6, a5, 24
	sb a6, 59(s4)
	srli a6, a5, 32
	sb a6, 60(s4)
	srli a7, a6, 8
	sb a7, 61(s4)
	srli a7, a6, 16
	sb a7, 62(s4)
	srli a7, a6, 24
	sb a7, 63(s4)
	ld s3, 520(s2)
	ld s4, 528(s2)
	ld s5, 536(s2)
	ld s6, 544(s2)
	ld s7, 552(s2)
	ld s8, 560(s2)
	ld ra, 568(s2)
	ld s2, 512(s2)
	addi t0, zero, 0
	addi sp, sp, -608
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 9
20:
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
	bnez t2, 20b
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	addi sp, sp, 608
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
	ret
	.p2align 6
	.option pop

vg_slhdsa_shake_256s_sign:
	.option push
	.option arch, +m, +c
	srli t0, a4, 8
	bnez t0, 20f
	sd s2, 512(a7)
	sd s3, 520(a7)
	sd s4, 528(a7)
	sd s5, 536(a7)
	sd s6, 544(a7)
	sd s7, 552(a7)
	sd s8, 560(a7)
	sd ra, 568(a7)
	addi s2, a7, 0
	addi s3, a1, 0
	addi s4, a2, 0
	addi s5, a3, 0
	addi s6, a4, 0
	addi s7, a5, 0
	addi s8, a6, 0
	addi t0, zero, 0
	sb t0, 608(s2)
	sb s6, 609(s2)
	lbu a5, 0(a0)
	lbu a6, 1(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(a0)
	lbu a6, 5(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 640(s2)
	lbu a5, 8(a0)
	lbu a6, 9(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(a0)
	lbu a6, 13(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 648(s2)
	lbu a5, 16(a0)
	lbu a6, 17(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(a0)
	lbu a6, 21(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 656(s2)
	lbu a5, 24(a0)
	lbu a6, 25(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(a0)
	lbu a6, 29(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 664(s2)
	lbu a5, 32(a0)
	lbu a6, 33(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 34(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 35(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 36(a0)
	lbu a6, 37(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 38(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 39(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 672(s2)
	lbu a5, 40(a0)
	lbu a6, 41(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 42(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 43(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 44(a0)
	lbu a6, 45(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 46(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 47(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 680(s2)
	lbu a5, 48(a0)
	lbu a6, 49(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 50(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 51(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 52(a0)
	lbu a6, 53(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 54(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 55(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 688(s2)
	lbu a5, 56(a0)
	lbu a6, 57(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 58(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 59(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 60(a0)
	lbu a6, 61(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 62(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 63(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 696(s2)
	lbu a5, 64(a0)
	lbu a6, 65(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 66(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 67(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 68(a0)
	lbu a6, 69(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 70(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 71(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 704(s2)
	lbu a5, 72(a0)
	lbu a6, 73(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 74(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 75(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 76(a0)
	lbu a6, 77(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 78(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 79(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 712(s2)
	lbu a5, 80(a0)
	lbu a6, 81(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 82(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 83(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 84(a0)
	lbu a6, 85(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 86(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 87(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 720(s2)
	lbu a5, 88(a0)
	lbu a6, 89(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 90(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 91(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 92(a0)
	lbu a6, 93(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 94(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 95(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 728(s2)
	lbu a5, 96(a0)
	lbu a6, 97(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 98(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 99(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 100(a0)
	lbu a6, 101(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 102(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 103(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 736(s2)
	lbu a5, 104(a0)
	lbu a6, 105(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 106(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 107(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 108(a0)
	lbu a6, 109(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 110(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 111(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 744(s2)
	lbu a5, 112(a0)
	lbu a6, 113(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 114(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 115(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 116(a0)
	lbu a6, 117(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 118(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 119(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 752(s2)
	lbu a5, 120(a0)
	lbu a6, 121(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 122(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 123(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 124(a0)
	lbu a6, 125(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 126(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 127(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 760(s2)
	addi t6, zero, 0
	sd t6, 1824(s2)
	sd t6, 1832(s2)
	sd t6, 1840(s2)
	sd t6, 1848(s2)
	sd t6, 1856(s2)
	sd t6, 1864(s2)
	sd t6, 1872(s2)
	sd t6, 1880(s2)
	sd t6, 1888(s2)
	sd t6, 1896(s2)
	sd t6, 1904(s2)
	sd t6, 1912(s2)
	sd t6, 1920(s2)
	sd t6, 1928(s2)
	sd t6, 1936(s2)
	sd t6, 1944(s2)
	sd t6, 1952(s2)
	sd t6, 1960(s2)
	sd t6, 1968(s2)
	sd t6, 1976(s2)
	sd t6, 1984(s2)
	sd t6, 1992(s2)
	sd t6, 2000(s2)
	sd t6, 2008(s2)
	sd t6, 2016(s2)
	addi a2, zero, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s2, 672
	addi a4, zero, 32
	call {vg_keccak_absorb}
	addi a2, zero, 32
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s7, 0
	addi a4, zero, 32
	call {vg_keccak_absorb}
	addi a2, zero, 64
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s2, 608
	addi a4, zero, 2
	call {vg_keccak_absorb}
	addi a2, a0, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s5, 0
	addi a4, s6, 0
	call {vg_keccak_absorb}
	addi a2, a0, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s3, 0
	addi a4, s4, 0
	call {vg_keccak_absorb}
	addi a2, a0, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, zero, 31
	call {vg_keccak_pad}
	addi a2, zero, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s8, 0
	addi a4, zero, 32
	call {vg_keccak_squeeze}
	addi t6, zero, 0
	sd t6, 1824(s2)
	sd t6, 1832(s2)
	sd t6, 1840(s2)
	sd t6, 1848(s2)
	sd t6, 1856(s2)
	sd t6, 1864(s2)
	sd t6, 1872(s2)
	sd t6, 1880(s2)
	sd t6, 1888(s2)
	sd t6, 1896(s2)
	sd t6, 1904(s2)
	sd t6, 1912(s2)
	sd t6, 1920(s2)
	sd t6, 1928(s2)
	sd t6, 1936(s2)
	sd t6, 1944(s2)
	sd t6, 1952(s2)
	sd t6, 1960(s2)
	sd t6, 1968(s2)
	sd t6, 1976(s2)
	sd t6, 1984(s2)
	sd t6, 1992(s2)
	sd t6, 2000(s2)
	sd t6, 2008(s2)
	sd t6, 2016(s2)
	addi a2, zero, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s8, 0
	addi a4, zero, 32
	call {vg_keccak_absorb}
	addi a2, zero, 32
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s2, 704
	addi a4, zero, 32
	call {vg_keccak_absorb}
	addi a2, zero, 64
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s2, 736
	addi a4, zero, 32
	call {vg_keccak_absorb}
	addi a2, zero, 96
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s2, 608
	addi a4, zero, 2
	call {vg_keccak_absorb}
	addi a2, a0, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s5, 0
	addi a4, s6, 0
	call {vg_keccak_absorb}
	addi a2, a0, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s3, 0
	addi a4, s4, 0
	call {vg_keccak_absorb}
	addi a2, a0, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, zero, 31
	call {vg_keccak_pad}
	addi a2, zero, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s2, 768
	addi a4, zero, 47
	call {vg_keccak_squeeze}
	lui t3, 1
	addiw t3, t3, -2048
	add t3, s2, t3
	addi t4, s2, 704
	ld t6, 704(s2)
	sd t6, 1024(s2)
	ld t6, 712(s2)
	sd t6, 1032(s2)
	ld t6, 720(s2)
	sd t6, 1040(s2)
	ld t6, 728(s2)
	sd t6, 1048(s2)
	lui t2, 1
	addiw t2, t2, -608
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 720(s2)
	sd t6, 16(t2)
	ld t6, 728(s2)
	sd t6, 24(t2)
	ld t6, 704(s2)
	sd t6, 1152(s2)
	ld t6, 712(s2)
	sd t6, 1160(s2)
	ld t6, 720(s2)
	sd t6, 1168(s2)
	ld t6, 728(s2)
	sd t6, 1176(s2)
	lui t2, 1
	addiw t2, t2, 1600
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 720(s2)
	sd t6, 16(t2)
	ld t6, 728(s2)
	sd t6, 24(t2)
	ld t6, 704(s2)
	sd t6, 1280(s2)
	ld t6, 712(s2)
	sd t6, 1288(s2)
	ld t6, 720(s2)
	sd t6, 1296(s2)
	ld t6, 728(s2)
	sd t6, 1304(s2)
	lui t2, 2
	addiw t2, t2, -288
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 720(s2)
	sd t6, 16(t2)
	ld t6, 728(s2)
	sd t6, 24(t2)
	ld t6, 704(s2)
	sd t6, 1408(s2)
	ld t6, 712(s2)
	sd t6, 1416(s2)
	ld t6, 720(s2)
	sd t6, 1424(s2)
	ld t6, 728(s2)
	sd t6, 1432(s2)
	lui t2, 2
	addiw t2, t2, 1920
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 720(s2)
	sd t6, 16(t2)
	ld t6, 728(s2)
	sd t6, 24(t2)
	addi t2, zero, 0
	slli t2, t2, 8
	lbu t0, 807(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 808(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 809(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 810(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 811(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 812(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 813(s2)
	or t2, t2, t0
	slli t2, t2, 8
	srli t2, t2, 8
	addi s5, t2, 0
	addi t2, zero, 0
	slli t2, t2, 8
	lbu t0, 814(s2)
	or t2, t2, t0
	addi t3, zero, 255
	and s6, t2, t3
	addi t3, zero, 0
	addi t1, zero, 0
	srli t0, t3, 24
	sb t0, 1056(s2)
	srli t0, t3, 16
	sb t0, 1057(s2)
	srli t0, t3, 8
	sb t0, 1058(s2)
	srli t0, t3, 0
	sb t0, 1059(s2)
	sw t1, 1060(s2)
	srli t0, s5, 56
	sb t0, 1064(s2)
	srli t0, s5, 48
	sb t0, 1065(s2)
	srli t0, s5, 40
	sb t0, 1066(s2)
	srli t0, s5, 32
	sb t0, 1067(s2)
	srli t0, s5, 24
	sb t0, 1068(s2)
	srli t0, s5, 16
	sb t0, 1069(s2)
	srli t0, s5, 8
	sb t0, 1070(s2)
	srli t0, s5, 0
	sb t0, 1071(s2)
	lui t2, 1
	addiw t2, t2, -576
	add t2, s2, t2
	srli t0, t3, 24
	sb t0, 0(t2)
	srli t0, t3, 16
	sb t0, 1(t2)
	srli t0, t3, 8
	sb t0, 2(t2)
	srli t0, t3, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, s5, 56
	sb t0, 8(t2)
	srli t0, s5, 48
	sb t0, 9(t2)
	srli t0, s5, 40
	sb t0, 10(t2)
	srli t0, s5, 32
	sb t0, 11(t2)
	srli t0, s5, 24
	sb t0, 12(t2)
	srli t0, s5, 16
	sb t0, 13(t2)
	srli t0, s5, 8
	sb t0, 14(t2)
	srli t0, s5, 0
	sb t0, 15(t2)
	srli t0, t3, 24
	sb t0, 1184(s2)
	srli t0, t3, 16
	sb t0, 1185(s2)
	srli t0, t3, 8
	sb t0, 1186(s2)
	srli t0, t3, 0
	sb t0, 1187(s2)
	sw t1, 1188(s2)
	srli t0, s5, 56
	sb t0, 1192(s2)
	srli t0, s5, 48
	sb t0, 1193(s2)
	srli t0, s5, 40
	sb t0, 1194(s2)
	srli t0, s5, 32
	sb t0, 1195(s2)
	srli t0, s5, 24
	sb t0, 1196(s2)
	srli t0, s5, 16
	sb t0, 1197(s2)
	srli t0, s5, 8
	sb t0, 1198(s2)
	srli t0, s5, 0
	sb t0, 1199(s2)
	lui t2, 1
	addiw t2, t2, 1632
	add t2, s2, t2
	srli t0, t3, 24
	sb t0, 0(t2)
	srli t0, t3, 16
	sb t0, 1(t2)
	srli t0, t3, 8
	sb t0, 2(t2)
	srli t0, t3, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, s5, 56
	sb t0, 8(t2)
	srli t0, s5, 48
	sb t0, 9(t2)
	srli t0, s5, 40
	sb t0, 10(t2)
	srli t0, s5, 32
	sb t0, 11(t2)
	srli t0, s5, 24
	sb t0, 12(t2)
	srli t0, s5, 16
	sb t0, 13(t2)
	srli t0, s5, 8
	sb t0, 14(t2)
	srli t0, s5, 0
	sb t0, 15(t2)
	srli t0, t3, 24
	sb t0, 1312(s2)
	srli t0, t3, 16
	sb t0, 1313(s2)
	srli t0, t3, 8
	sb t0, 1314(s2)
	srli t0, t3, 0
	sb t0, 1315(s2)
	sw t1, 1316(s2)
	srli t0, s5, 56
	sb t0, 1320(s2)
	srli t0, s5, 48
	sb t0, 1321(s2)
	srli t0, s5, 40
	sb t0, 1322(s2)
	srli t0, s5, 32
	sb t0, 1323(s2)
	srli t0, s5, 24
	sb t0, 1324(s2)
	srli t0, s5, 16
	sb t0, 1325(s2)
	srli t0, s5, 8
	sb t0, 1326(s2)
	srli t0, s5, 0
	sb t0, 1327(s2)
	lui t2, 2
	addiw t2, t2, -256
	add t2, s2, t2
	srli t0, t3, 24
	sb t0, 0(t2)
	srli t0, t3, 16
	sb t0, 1(t2)
	srli t0, t3, 8
	sb t0, 2(t2)
	srli t0, t3, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, s5, 56
	sb t0, 8(t2)
	srli t0, s5, 48
	sb t0, 9(t2)
	srli t0, s5, 40
	sb t0, 10(t2)
	srli t0, s5, 32
	sb t0, 11(t2)
	srli t0, s5, 24
	sb t0, 12(t2)
	srli t0, s5, 16
	sb t0, 13(t2)
	srli t0, s5, 8
	sb t0, 14(t2)
	srli t0, s5, 0
	sb t0, 15(t2)
	srli t0, t3, 24
	sb t0, 1440(s2)
	srli t0, t3, 16
	sb t0, 1441(s2)
	srli t0, t3, 8
	sb t0, 1442(s2)
	srli t0, t3, 0
	sb t0, 1443(s2)
	sw t1, 1444(s2)
	srli t0, s5, 56
	sb t0, 1448(s2)
	srli t0, s5, 48
	sb t0, 1449(s2)
	srli t0, s5, 40
	sb t0, 1450(s2)
	srli t0, s5, 32
	sb t0, 1451(s2)
	srli t0, s5, 24
	sb t0, 1452(s2)
	srli t0, s5, 16
	sb t0, 1453(s2)
	srli t0, s5, 8
	sb t0, 1454(s2)
	srli t0, s5, 0
	sb t0, 1455(s2)
	lui t2, 2
	addiw t2, t2, 1952
	add t2, s2, t2
	srli t0, t3, 24
	sb t0, 0(t2)
	srli t0, t3, 16
	sb t0, 1(t2)
	srli t0, t3, 8
	sb t0, 2(t2)
	srli t0, t3, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, s5, 56
	sb t0, 8(t2)
	srli t0, s5, 48
	sb t0, 9(t2)
	srli t0, s5, 40
	sb t0, 10(t2)
	srli t0, s5, 32
	sb t0, 11(t2)
	srli t0, s5, 24
	sb t0, 12(t2)
	srli t0, s5, 16
	sb t0, 13(t2)
	srli t0, s5, 8
	sb t0, 14(t2)
	srli t0, s5, 0
	sb t0, 15(t2)
	addi a0, s2, 0
	addi a1, s8, 32
	addi a2, s6, 0
	call {vg_slhdsa_shake_fors_256s}
	addi s4, zero, 0
	lui s3, 3
	addiw s3, s3, -1696
	add s3, s8, s3
22:
	addi t1, zero, 0
	srli t0, s4, 24
	sb t0, 1056(s2)
	srli t0, s4, 16
	sb t0, 1057(s2)
	srli t0, s4, 8
	sb t0, 1058(s2)
	srli t0, s4, 0
	sb t0, 1059(s2)
	sw t1, 1060(s2)
	srli t0, s5, 56
	sb t0, 1064(s2)
	srli t0, s5, 48
	sb t0, 1065(s2)
	srli t0, s5, 40
	sb t0, 1066(s2)
	srli t0, s5, 32
	sb t0, 1067(s2)
	srli t0, s5, 24
	sb t0, 1068(s2)
	srli t0, s5, 16
	sb t0, 1069(s2)
	srli t0, s5, 8
	sb t0, 1070(s2)
	srli t0, s5, 0
	sb t0, 1071(s2)
	lui t2, 1
	addiw t2, t2, -576
	add t2, s2, t2
	srli t0, s4, 24
	sb t0, 0(t2)
	srli t0, s4, 16
	sb t0, 1(t2)
	srli t0, s4, 8
	sb t0, 2(t2)
	srli t0, s4, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, s5, 56
	sb t0, 8(t2)
	srli t0, s5, 48
	sb t0, 9(t2)
	srli t0, s5, 40
	sb t0, 10(t2)
	srli t0, s5, 32
	sb t0, 11(t2)
	srli t0, s5, 24
	sb t0, 12(t2)
	srli t0, s5, 16
	sb t0, 13(t2)
	srli t0, s5, 8
	sb t0, 14(t2)
	srli t0, s5, 0
	sb t0, 15(t2)
	srli t0, s4, 24
	sb t0, 1184(s2)
	srli t0, s4, 16
	sb t0, 1185(s2)
	srli t0, s4, 8
	sb t0, 1186(s2)
	srli t0, s4, 0
	sb t0, 1187(s2)
	sw t1, 1188(s2)
	srli t0, s5, 56
	sb t0, 1192(s2)
	srli t0, s5, 48
	sb t0, 1193(s2)
	srli t0, s5, 40
	sb t0, 1194(s2)
	srli t0, s5, 32
	sb t0, 1195(s2)
	srli t0, s5, 24
	sb t0, 1196(s2)
	srli t0, s5, 16
	sb t0, 1197(s2)
	srli t0, s5, 8
	sb t0, 1198(s2)
	srli t0, s5, 0
	sb t0, 1199(s2)
	lui t2, 1
	addiw t2, t2, 1632
	add t2, s2, t2
	srli t0, s4, 24
	sb t0, 0(t2)
	srli t0, s4, 16
	sb t0, 1(t2)
	srli t0, s4, 8
	sb t0, 2(t2)
	srli t0, s4, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, s5, 56
	sb t0, 8(t2)
	srli t0, s5, 48
	sb t0, 9(t2)
	srli t0, s5, 40
	sb t0, 10(t2)
	srli t0, s5, 32
	sb t0, 11(t2)
	srli t0, s5, 24
	sb t0, 12(t2)
	srli t0, s5, 16
	sb t0, 13(t2)
	srli t0, s5, 8
	sb t0, 14(t2)
	srli t0, s5, 0
	sb t0, 15(t2)
	srli t0, s4, 24
	sb t0, 1312(s2)
	srli t0, s4, 16
	sb t0, 1313(s2)
	srli t0, s4, 8
	sb t0, 1314(s2)
	srli t0, s4, 0
	sb t0, 1315(s2)
	sw t1, 1316(s2)
	srli t0, s5, 56
	sb t0, 1320(s2)
	srli t0, s5, 48
	sb t0, 1321(s2)
	srli t0, s5, 40
	sb t0, 1322(s2)
	srli t0, s5, 32
	sb t0, 1323(s2)
	srli t0, s5, 24
	sb t0, 1324(s2)
	srli t0, s5, 16
	sb t0, 1325(s2)
	srli t0, s5, 8
	sb t0, 1326(s2)
	srli t0, s5, 0
	sb t0, 1327(s2)
	lui t2, 2
	addiw t2, t2, -256
	add t2, s2, t2
	srli t0, s4, 24
	sb t0, 0(t2)
	srli t0, s4, 16
	sb t0, 1(t2)
	srli t0, s4, 8
	sb t0, 2(t2)
	srli t0, s4, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, s5, 56
	sb t0, 8(t2)
	srli t0, s5, 48
	sb t0, 9(t2)
	srli t0, s5, 40
	sb t0, 10(t2)
	srli t0, s5, 32
	sb t0, 11(t2)
	srli t0, s5, 24
	sb t0, 12(t2)
	srli t0, s5, 16
	sb t0, 13(t2)
	srli t0, s5, 8
	sb t0, 14(t2)
	srli t0, s5, 0
	sb t0, 15(t2)
	srli t0, s4, 24
	sb t0, 1440(s2)
	srli t0, s4, 16
	sb t0, 1441(s2)
	srli t0, s4, 8
	sb t0, 1442(s2)
	srli t0, s4, 0
	sb t0, 1443(s2)
	sw t1, 1444(s2)
	srli t0, s5, 56
	sb t0, 1448(s2)
	srli t0, s5, 48
	sb t0, 1449(s2)
	srli t0, s5, 40
	sb t0, 1450(s2)
	srli t0, s5, 32
	sb t0, 1451(s2)
	srli t0, s5, 24
	sb t0, 1452(s2)
	srli t0, s5, 16
	sb t0, 1453(s2)
	srli t0, s5, 8
	sb t0, 1454(s2)
	srli t0, s5, 0
	sb t0, 1455(s2)
	lui t2, 2
	addiw t2, t2, 1952
	add t2, s2, t2
	srli t0, s4, 24
	sb t0, 0(t2)
	srli t0, s4, 16
	sb t0, 1(t2)
	srli t0, s4, 8
	sb t0, 2(t2)
	srli t0, s4, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, s5, 56
	sb t0, 8(t2)
	srli t0, s5, 48
	sb t0, 9(t2)
	srli t0, s5, 40
	sb t0, 10(t2)
	srli t0, s5, 32
	sb t0, 11(t2)
	srli t0, s5, 24
	sb t0, 12(t2)
	srli t0, s5, 16
	sb t0, 13(t2)
	srli t0, s5, 8
	sb t0, 14(t2)
	srli t0, s5, 0
	sb t0, 15(t2)
	addi a0, s2, 0
	addi a1, s6, 0
	addi a2, s3, 0
	call {vg_slhdsa_shake_xmss_256s}
	lui t2, 1
	addiw t2, t2, -1696
	add s3, s3, t2
	addi t3, zero, 255
	and s6, s5, t3
	srli s5, s5, 8
	addi s4, s4, 1
	addi t0, s4, -8
	bnez t0, 22b
	ld s3, 520(s2)
	ld s4, 528(s2)
	ld s5, 536(s2)
	ld s6, 544(s2)
	ld s7, 552(s2)
	ld s8, 560(s2)
	ld ra, 568(s2)
	ld s2, 512(s2)
	addi a0, zero, 1
	j 21f
20:
	addi a0, zero, 2
21:
	addi t0, zero, 0
	addi sp, sp, -1168
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 18
23:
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
	bnez t2, 23b
	sd t0, 0(t1)
	sd t0, 8(t1)
	addi sp, sp, 1168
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

vg_slhdsa_shake_256s_sign_deterministic:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	addi a7, a6, 0
	addi a6, a5, 0
	addi a5, a0, 64
	call {vg_slhdsa_shake_256s_sign}
	ld ra, 8(sp)
	addi sp, sp, 16
	addi t0, zero, 0
	addi sp, sp, -1184
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 18
20:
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
	bnez t2, 20b
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	addi sp, sp, 1184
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

vg_slhdsa_shake_256s_verify:
	.option push
	.option arch, +m, +c
	srli t0, a4, 8
	lui t2, 7
	addiw t2, t2, 1120
	sub t2, a6, t2
	or t0, t0, t2
	bnez t0, 20f
	sd s2, 512(a7)
	sd s3, 520(a7)
	sd s4, 528(a7)
	sd s5, 536(a7)
	sd s6, 544(a7)
	sd s7, 552(a7)
	sd s8, 560(a7)
	sd ra, 568(a7)
	addi s2, a7, 0
	addi s3, a1, 0
	addi s4, a2, 0
	addi s5, a3, 0
	addi s6, a4, 0
	addi s7, a5, 0
	addi t0, zero, 0
	sb t0, 608(s2)
	sb s6, 609(s2)
	lbu a5, 0(a0)
	lbu a6, 1(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(a0)
	lbu a6, 5(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 704(s2)
	lbu a5, 8(a0)
	lbu a6, 9(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(a0)
	lbu a6, 13(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 712(s2)
	lbu a5, 16(a0)
	lbu a6, 17(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(a0)
	lbu a6, 21(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 720(s2)
	lbu a5, 24(a0)
	lbu a6, 25(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(a0)
	lbu a6, 29(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 728(s2)
	lbu a5, 32(a0)
	lbu a6, 33(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 34(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 35(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 36(a0)
	lbu a6, 37(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 38(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 39(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 736(s2)
	lbu a5, 40(a0)
	lbu a6, 41(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 42(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 43(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 44(a0)
	lbu a6, 45(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 46(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 47(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 744(s2)
	lbu a5, 48(a0)
	lbu a6, 49(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 50(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 51(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 52(a0)
	lbu a6, 53(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 54(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 55(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 752(s2)
	lbu a5, 56(a0)
	lbu a6, 57(a0)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 58(a0)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 59(a0)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 60(a0)
	lbu a6, 61(a0)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 62(a0)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 63(a0)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 760(s2)
	addi t6, zero, 0
	sd t6, 1824(s2)
	sd t6, 1832(s2)
	sd t6, 1840(s2)
	sd t6, 1848(s2)
	sd t6, 1856(s2)
	sd t6, 1864(s2)
	sd t6, 1872(s2)
	sd t6, 1880(s2)
	sd t6, 1888(s2)
	sd t6, 1896(s2)
	sd t6, 1904(s2)
	sd t6, 1912(s2)
	sd t6, 1920(s2)
	sd t6, 1928(s2)
	sd t6, 1936(s2)
	sd t6, 1944(s2)
	sd t6, 1952(s2)
	sd t6, 1960(s2)
	sd t6, 1968(s2)
	sd t6, 1976(s2)
	sd t6, 1984(s2)
	sd t6, 1992(s2)
	sd t6, 2000(s2)
	sd t6, 2008(s2)
	sd t6, 2016(s2)
	addi a2, zero, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s7, 0
	addi a4, zero, 32
	call {vg_keccak_absorb}
	addi a2, zero, 32
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s2, 704
	addi a4, zero, 32
	call {vg_keccak_absorb}
	addi a2, zero, 64
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s2, 736
	addi a4, zero, 32
	call {vg_keccak_absorb}
	addi a2, zero, 96
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s2, 608
	addi a4, zero, 2
	call {vg_keccak_absorb}
	addi a2, a0, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s5, 0
	addi a4, s6, 0
	call {vg_keccak_absorb}
	addi a2, a0, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s3, 0
	addi a4, s4, 0
	call {vg_keccak_absorb}
	addi a2, a0, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, zero, 31
	call {vg_keccak_pad}
	addi a2, zero, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s2, 768
	addi a4, zero, 47
	call {vg_keccak_squeeze}
	lui t3, 1
	addiw t3, t3, -2048
	add t3, s2, t3
	addi t4, s2, 704
	ld t6, 704(s2)
	sd t6, 1024(s2)
	ld t6, 712(s2)
	sd t6, 1032(s2)
	ld t6, 720(s2)
	sd t6, 1040(s2)
	ld t6, 728(s2)
	sd t6, 1048(s2)
	lui t2, 1
	addiw t2, t2, -608
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 720(s2)
	sd t6, 16(t2)
	ld t6, 728(s2)
	sd t6, 24(t2)
	ld t6, 704(s2)
	sd t6, 1152(s2)
	ld t6, 712(s2)
	sd t6, 1160(s2)
	ld t6, 720(s2)
	sd t6, 1168(s2)
	ld t6, 728(s2)
	sd t6, 1176(s2)
	lui t2, 1
	addiw t2, t2, 1600
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 720(s2)
	sd t6, 16(t2)
	ld t6, 728(s2)
	sd t6, 24(t2)
	ld t6, 704(s2)
	sd t6, 1280(s2)
	ld t6, 712(s2)
	sd t6, 1288(s2)
	ld t6, 720(s2)
	sd t6, 1296(s2)
	ld t6, 728(s2)
	sd t6, 1304(s2)
	lui t2, 2
	addiw t2, t2, -288
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 720(s2)
	sd t6, 16(t2)
	ld t6, 728(s2)
	sd t6, 24(t2)
	ld t6, 704(s2)
	sd t6, 1408(s2)
	ld t6, 712(s2)
	sd t6, 1416(s2)
	ld t6, 720(s2)
	sd t6, 1424(s2)
	ld t6, 728(s2)
	sd t6, 1432(s2)
	lui t2, 2
	addiw t2, t2, 1920
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 720(s2)
	sd t6, 16(t2)
	ld t6, 728(s2)
	sd t6, 24(t2)
	addi t2, zero, 0
	slli t2, t2, 8
	lbu t0, 807(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 808(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 809(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 810(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 811(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 812(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 813(s2)
	or t2, t2, t0
	slli t2, t2, 8
	srli t2, t2, 8
	addi s5, t2, 0
	addi t2, zero, 0
	slli t2, t2, 8
	lbu t0, 814(s2)
	or t2, t2, t0
	addi t3, zero, 255
	and s6, t2, t3
	addi t3, zero, 0
	addi t1, zero, 0
	srli t0, t3, 24
	sb t0, 1056(s2)
	srli t0, t3, 16
	sb t0, 1057(s2)
	srli t0, t3, 8
	sb t0, 1058(s2)
	srli t0, t3, 0
	sb t0, 1059(s2)
	sw t1, 1060(s2)
	srli t0, s5, 56
	sb t0, 1064(s2)
	srli t0, s5, 48
	sb t0, 1065(s2)
	srli t0, s5, 40
	sb t0, 1066(s2)
	srli t0, s5, 32
	sb t0, 1067(s2)
	srli t0, s5, 24
	sb t0, 1068(s2)
	srli t0, s5, 16
	sb t0, 1069(s2)
	srli t0, s5, 8
	sb t0, 1070(s2)
	srli t0, s5, 0
	sb t0, 1071(s2)
	lui t2, 1
	addiw t2, t2, -576
	add t2, s2, t2
	srli t0, t3, 24
	sb t0, 0(t2)
	srli t0, t3, 16
	sb t0, 1(t2)
	srli t0, t3, 8
	sb t0, 2(t2)
	srli t0, t3, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, s5, 56
	sb t0, 8(t2)
	srli t0, s5, 48
	sb t0, 9(t2)
	srli t0, s5, 40
	sb t0, 10(t2)
	srli t0, s5, 32
	sb t0, 11(t2)
	srli t0, s5, 24
	sb t0, 12(t2)
	srli t0, s5, 16
	sb t0, 13(t2)
	srli t0, s5, 8
	sb t0, 14(t2)
	srli t0, s5, 0
	sb t0, 15(t2)
	srli t0, t3, 24
	sb t0, 1184(s2)
	srli t0, t3, 16
	sb t0, 1185(s2)
	srli t0, t3, 8
	sb t0, 1186(s2)
	srli t0, t3, 0
	sb t0, 1187(s2)
	sw t1, 1188(s2)
	srli t0, s5, 56
	sb t0, 1192(s2)
	srli t0, s5, 48
	sb t0, 1193(s2)
	srli t0, s5, 40
	sb t0, 1194(s2)
	srli t0, s5, 32
	sb t0, 1195(s2)
	srli t0, s5, 24
	sb t0, 1196(s2)
	srli t0, s5, 16
	sb t0, 1197(s2)
	srli t0, s5, 8
	sb t0, 1198(s2)
	srli t0, s5, 0
	sb t0, 1199(s2)
	lui t2, 1
	addiw t2, t2, 1632
	add t2, s2, t2
	srli t0, t3, 24
	sb t0, 0(t2)
	srli t0, t3, 16
	sb t0, 1(t2)
	srli t0, t3, 8
	sb t0, 2(t2)
	srli t0, t3, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, s5, 56
	sb t0, 8(t2)
	srli t0, s5, 48
	sb t0, 9(t2)
	srli t0, s5, 40
	sb t0, 10(t2)
	srli t0, s5, 32
	sb t0, 11(t2)
	srli t0, s5, 24
	sb t0, 12(t2)
	srli t0, s5, 16
	sb t0, 13(t2)
	srli t0, s5, 8
	sb t0, 14(t2)
	srli t0, s5, 0
	sb t0, 15(t2)
	srli t0, t3, 24
	sb t0, 1312(s2)
	srli t0, t3, 16
	sb t0, 1313(s2)
	srli t0, t3, 8
	sb t0, 1314(s2)
	srli t0, t3, 0
	sb t0, 1315(s2)
	sw t1, 1316(s2)
	srli t0, s5, 56
	sb t0, 1320(s2)
	srli t0, s5, 48
	sb t0, 1321(s2)
	srli t0, s5, 40
	sb t0, 1322(s2)
	srli t0, s5, 32
	sb t0, 1323(s2)
	srli t0, s5, 24
	sb t0, 1324(s2)
	srli t0, s5, 16
	sb t0, 1325(s2)
	srli t0, s5, 8
	sb t0, 1326(s2)
	srli t0, s5, 0
	sb t0, 1327(s2)
	lui t2, 2
	addiw t2, t2, -256
	add t2, s2, t2
	srli t0, t3, 24
	sb t0, 0(t2)
	srli t0, t3, 16
	sb t0, 1(t2)
	srli t0, t3, 8
	sb t0, 2(t2)
	srli t0, t3, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, s5, 56
	sb t0, 8(t2)
	srli t0, s5, 48
	sb t0, 9(t2)
	srli t0, s5, 40
	sb t0, 10(t2)
	srli t0, s5, 32
	sb t0, 11(t2)
	srli t0, s5, 24
	sb t0, 12(t2)
	srli t0, s5, 16
	sb t0, 13(t2)
	srli t0, s5, 8
	sb t0, 14(t2)
	srli t0, s5, 0
	sb t0, 15(t2)
	srli t0, t3, 24
	sb t0, 1440(s2)
	srli t0, t3, 16
	sb t0, 1441(s2)
	srli t0, t3, 8
	sb t0, 1442(s2)
	srli t0, t3, 0
	sb t0, 1443(s2)
	sw t1, 1444(s2)
	srli t0, s5, 56
	sb t0, 1448(s2)
	srli t0, s5, 48
	sb t0, 1449(s2)
	srli t0, s5, 40
	sb t0, 1450(s2)
	srli t0, s5, 32
	sb t0, 1451(s2)
	srli t0, s5, 24
	sb t0, 1452(s2)
	srli t0, s5, 16
	sb t0, 1453(s2)
	srli t0, s5, 8
	sb t0, 1454(s2)
	srli t0, s5, 0
	sb t0, 1455(s2)
	lui t2, 2
	addiw t2, t2, 1952
	add t2, s2, t2
	srli t0, t3, 24
	sb t0, 0(t2)
	srli t0, t3, 16
	sb t0, 1(t2)
	srli t0, t3, 8
	sb t0, 2(t2)
	srli t0, t3, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, s5, 56
	sb t0, 8(t2)
	srli t0, s5, 48
	sb t0, 9(t2)
	srli t0, s5, 40
	sb t0, 10(t2)
	srli t0, s5, 32
	sb t0, 11(t2)
	srli t0, s5, 24
	sb t0, 12(t2)
	srli t0, s5, 16
	sb t0, 13(t2)
	srli t0, s5, 8
	sb t0, 14(t2)
	srli t0, s5, 0
	sb t0, 15(t2)
	addi a0, s2, 0
	addi a1, s7, 32
	addi a2, s6, 0
	call {vg_slhdsa_shake_forspk_256s}
	addi s4, zero, 0
	lui s3, 3
	addiw s3, s3, -1696
	add s3, s7, s3
22:
	addi t1, zero, 0
	srli t0, s4, 24
	sb t0, 1056(s2)
	srli t0, s4, 16
	sb t0, 1057(s2)
	srli t0, s4, 8
	sb t0, 1058(s2)
	srli t0, s4, 0
	sb t0, 1059(s2)
	sw t1, 1060(s2)
	srli t0, s5, 56
	sb t0, 1064(s2)
	srli t0, s5, 48
	sb t0, 1065(s2)
	srli t0, s5, 40
	sb t0, 1066(s2)
	srli t0, s5, 32
	sb t0, 1067(s2)
	srli t0, s5, 24
	sb t0, 1068(s2)
	srli t0, s5, 16
	sb t0, 1069(s2)
	srli t0, s5, 8
	sb t0, 1070(s2)
	srli t0, s5, 0
	sb t0, 1071(s2)
	lui t2, 1
	addiw t2, t2, -576
	add t2, s2, t2
	srli t0, s4, 24
	sb t0, 0(t2)
	srli t0, s4, 16
	sb t0, 1(t2)
	srli t0, s4, 8
	sb t0, 2(t2)
	srli t0, s4, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, s5, 56
	sb t0, 8(t2)
	srli t0, s5, 48
	sb t0, 9(t2)
	srli t0, s5, 40
	sb t0, 10(t2)
	srli t0, s5, 32
	sb t0, 11(t2)
	srli t0, s5, 24
	sb t0, 12(t2)
	srli t0, s5, 16
	sb t0, 13(t2)
	srli t0, s5, 8
	sb t0, 14(t2)
	srli t0, s5, 0
	sb t0, 15(t2)
	srli t0, s4, 24
	sb t0, 1184(s2)
	srli t0, s4, 16
	sb t0, 1185(s2)
	srli t0, s4, 8
	sb t0, 1186(s2)
	srli t0, s4, 0
	sb t0, 1187(s2)
	sw t1, 1188(s2)
	srli t0, s5, 56
	sb t0, 1192(s2)
	srli t0, s5, 48
	sb t0, 1193(s2)
	srli t0, s5, 40
	sb t0, 1194(s2)
	srli t0, s5, 32
	sb t0, 1195(s2)
	srli t0, s5, 24
	sb t0, 1196(s2)
	srli t0, s5, 16
	sb t0, 1197(s2)
	srli t0, s5, 8
	sb t0, 1198(s2)
	srli t0, s5, 0
	sb t0, 1199(s2)
	lui t2, 1
	addiw t2, t2, 1632
	add t2, s2, t2
	srli t0, s4, 24
	sb t0, 0(t2)
	srli t0, s4, 16
	sb t0, 1(t2)
	srli t0, s4, 8
	sb t0, 2(t2)
	srli t0, s4, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, s5, 56
	sb t0, 8(t2)
	srli t0, s5, 48
	sb t0, 9(t2)
	srli t0, s5, 40
	sb t0, 10(t2)
	srli t0, s5, 32
	sb t0, 11(t2)
	srli t0, s5, 24
	sb t0, 12(t2)
	srli t0, s5, 16
	sb t0, 13(t2)
	srli t0, s5, 8
	sb t0, 14(t2)
	srli t0, s5, 0
	sb t0, 15(t2)
	srli t0, s4, 24
	sb t0, 1312(s2)
	srli t0, s4, 16
	sb t0, 1313(s2)
	srli t0, s4, 8
	sb t0, 1314(s2)
	srli t0, s4, 0
	sb t0, 1315(s2)
	sw t1, 1316(s2)
	srli t0, s5, 56
	sb t0, 1320(s2)
	srli t0, s5, 48
	sb t0, 1321(s2)
	srli t0, s5, 40
	sb t0, 1322(s2)
	srli t0, s5, 32
	sb t0, 1323(s2)
	srli t0, s5, 24
	sb t0, 1324(s2)
	srli t0, s5, 16
	sb t0, 1325(s2)
	srli t0, s5, 8
	sb t0, 1326(s2)
	srli t0, s5, 0
	sb t0, 1327(s2)
	lui t2, 2
	addiw t2, t2, -256
	add t2, s2, t2
	srli t0, s4, 24
	sb t0, 0(t2)
	srli t0, s4, 16
	sb t0, 1(t2)
	srli t0, s4, 8
	sb t0, 2(t2)
	srli t0, s4, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, s5, 56
	sb t0, 8(t2)
	srli t0, s5, 48
	sb t0, 9(t2)
	srli t0, s5, 40
	sb t0, 10(t2)
	srli t0, s5, 32
	sb t0, 11(t2)
	srli t0, s5, 24
	sb t0, 12(t2)
	srli t0, s5, 16
	sb t0, 13(t2)
	srli t0, s5, 8
	sb t0, 14(t2)
	srli t0, s5, 0
	sb t0, 15(t2)
	srli t0, s4, 24
	sb t0, 1440(s2)
	srli t0, s4, 16
	sb t0, 1441(s2)
	srli t0, s4, 8
	sb t0, 1442(s2)
	srli t0, s4, 0
	sb t0, 1443(s2)
	sw t1, 1444(s2)
	srli t0, s5, 56
	sb t0, 1448(s2)
	srli t0, s5, 48
	sb t0, 1449(s2)
	srli t0, s5, 40
	sb t0, 1450(s2)
	srli t0, s5, 32
	sb t0, 1451(s2)
	srli t0, s5, 24
	sb t0, 1452(s2)
	srli t0, s5, 16
	sb t0, 1453(s2)
	srli t0, s5, 8
	sb t0, 1454(s2)
	srli t0, s5, 0
	sb t0, 1455(s2)
	lui t2, 2
	addiw t2, t2, 1952
	add t2, s2, t2
	srli t0, s4, 24
	sb t0, 0(t2)
	srli t0, s4, 16
	sb t0, 1(t2)
	srli t0, s4, 8
	sb t0, 2(t2)
	srli t0, s4, 0
	sb t0, 3(t2)
	sw t1, 4(t2)
	srli t0, s5, 56
	sb t0, 8(t2)
	srli t0, s5, 48
	sb t0, 9(t2)
	srli t0, s5, 40
	sb t0, 10(t2)
	srli t0, s5, 32
	sb t0, 11(t2)
	srli t0, s5, 24
	sb t0, 12(t2)
	srli t0, s5, 16
	sb t0, 13(t2)
	srli t0, s5, 8
	sb t0, 14(t2)
	srli t0, s5, 0
	sb t0, 15(t2)
	addi a0, s2, 0
	addi a1, s6, 0
	addi a2, s3, 0
	call {vg_slhdsa_shake_xmsspk_256s}
	lui t2, 1
	addiw t2, t2, -1696
	add s3, s3, t2
	addi t3, zero, 255
	and s6, s5, t3
	srli s5, s5, 8
	addi s4, s4, 1
	addi t0, s4, -8
	bnez t0, 22b
	addi t0, zero, 0
	ld t2, 960(s2)
	ld t3, 736(s2)
	xor t2, t2, t3
	or t0, t0, t2
	ld t2, 968(s2)
	ld t3, 744(s2)
	xor t2, t2, t3
	or t0, t0, t2
	ld t2, 976(s2)
	ld t3, 752(s2)
	xor t2, t2, t3
	or t0, t0, t2
	ld t2, 984(s2)
	ld t3, 760(s2)
	xor t2, t2, t3
	or t0, t0, t2
	addi t2, zero, 0
	sub t2, t2, t0
	or t2, t2, t0
	srli t2, t2, 63
	addi t3, zero, 1
	sub t0, t3, t2
	ld s3, 520(s2)
	ld s4, 528(s2)
	ld s5, 536(s2)
	ld s6, 544(s2)
	ld s7, 552(s2)
	ld s8, 560(s2)
	ld ra, 568(s2)
	ld s2, 512(s2)
	addi a0, t0, 0
	j 21f
20:
	addi a0, zero, 0
21:
	addi t0, zero, 0
	addi sp, sp, -1168
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 18
23:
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
	bnez t2, 23b
	sd t0, 0(t1)
	sd t0, 8(t1)
	addi sp, sp, 1168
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

vg_slhdsa_shake_256s_public_key:
	.option push
	.option arch, +m, +c
	lbu t0, 64(a0)
	sb t0, 0(a1)
	lbu t0, 65(a0)
	sb t0, 1(a1)
	lbu t0, 66(a0)
	sb t0, 2(a1)
	lbu t0, 67(a0)
	sb t0, 3(a1)
	lbu t0, 68(a0)
	sb t0, 4(a1)
	lbu t0, 69(a0)
	sb t0, 5(a1)
	lbu t0, 70(a0)
	sb t0, 6(a1)
	lbu t0, 71(a0)
	sb t0, 7(a1)
	lbu t0, 72(a0)
	sb t0, 8(a1)
	lbu t0, 73(a0)
	sb t0, 9(a1)
	lbu t0, 74(a0)
	sb t0, 10(a1)
	lbu t0, 75(a0)
	sb t0, 11(a1)
	lbu t0, 76(a0)
	sb t0, 12(a1)
	lbu t0, 77(a0)
	sb t0, 13(a1)
	lbu t0, 78(a0)
	sb t0, 14(a1)
	lbu t0, 79(a0)
	sb t0, 15(a1)
	lbu t0, 80(a0)
	sb t0, 16(a1)
	lbu t0, 81(a0)
	sb t0, 17(a1)
	lbu t0, 82(a0)
	sb t0, 18(a1)
	lbu t0, 83(a0)
	sb t0, 19(a1)
	lbu t0, 84(a0)
	sb t0, 20(a1)
	lbu t0, 85(a0)
	sb t0, 21(a1)
	lbu t0, 86(a0)
	sb t0, 22(a1)
	lbu t0, 87(a0)
	sb t0, 23(a1)
	lbu t0, 88(a0)
	sb t0, 24(a1)
	lbu t0, 89(a0)
	sb t0, 25(a1)
	lbu t0, 90(a0)
	sb t0, 26(a1)
	lbu t0, 91(a0)
	sb t0, 27(a1)
	lbu t0, 92(a0)
	sb t0, 28(a1)
	lbu t0, 93(a0)
	sb t0, 29(a1)
	lbu t0, 94(a0)
	sb t0, 30(a1)
	lbu t0, 95(a0)
	sb t0, 31(a1)
	lbu t0, 96(a0)
	sb t0, 32(a1)
	lbu t0, 97(a0)
	sb t0, 33(a1)
	lbu t0, 98(a0)
	sb t0, 34(a1)
	lbu t0, 99(a0)
	sb t0, 35(a1)
	lbu t0, 100(a0)
	sb t0, 36(a1)
	lbu t0, 101(a0)
	sb t0, 37(a1)
	lbu t0, 102(a0)
	sb t0, 38(a1)
	lbu t0, 103(a0)
	sb t0, 39(a1)
	lbu t0, 104(a0)
	sb t0, 40(a1)
	lbu t0, 105(a0)
	sb t0, 41(a1)
	lbu t0, 106(a0)
	sb t0, 42(a1)
	lbu t0, 107(a0)
	sb t0, 43(a1)
	lbu t0, 108(a0)
	sb t0, 44(a1)
	lbu t0, 109(a0)
	sb t0, 45(a1)
	lbu t0, 110(a0)
	sb t0, 46(a1)
	lbu t0, 111(a0)
	sb t0, 47(a1)
	lbu t0, 112(a0)
	sb t0, 48(a1)
	lbu t0, 113(a0)
	sb t0, 49(a1)
	lbu t0, 114(a0)
	sb t0, 50(a1)
	lbu t0, 115(a0)
	sb t0, 51(a1)
	lbu t0, 116(a0)
	sb t0, 52(a1)
	lbu t0, 117(a0)
	sb t0, 53(a1)
	lbu t0, 118(a0)
	sb t0, 54(a1)
	lbu t0, 119(a0)
	sb t0, 55(a1)
	lbu t0, 120(a0)
	sb t0, 56(a1)
	lbu t0, 121(a0)
	sb t0, 57(a1)
	lbu t0, 122(a0)
	sb t0, 58(a1)
	lbu t0, 123(a0)
	sb t0, 59(a1)
	lbu t0, 124(a0)
	sb t0, 60(a1)
	lbu t0, 125(a0)
	sb t0, 61(a1)
	lbu t0, 126(a0)
	sb t0, 62(a1)
	lbu t0, 127(a0)
	sb t0, 63(a1)
	addi t0, zero, 0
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
	ret
	.p2align 6
	.option pop
