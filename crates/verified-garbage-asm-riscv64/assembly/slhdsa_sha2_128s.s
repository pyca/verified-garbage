// The functions of `src/slhdsa_sha2_128s.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_128s_keygen:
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
	sd a5, 672(s2)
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
	sd a5, 680(s2)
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
	sd a5, 704(s2)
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
	sd a5, 712(s2)
	lui t3, 1
	addiw t3, t3, -2048
	add t3, s2, t3
	addi t4, s2, 704
	ld t0, 0(t4)
	sd t0, 640(t3)
	ld t0, 8(t4)
	sd t0, 648(t3)
	addi t0, zero, 0
	sd t0, 656(t3)
	sd t0, 664(t3)
	sd t0, 672(t3)
	sd t0, 680(t3)
	sd t0, 688(t3)
	sd t0, 696(t3)
	lui t0, 434334
	addiw t0, t0, 1639
	sw t0, 1408(t3)
	lui t0, 767611
	addiw t0, t0, -379
	sw t0, 1412(t3)
	lui t0, 247535
	addiw t0, t0, 882
	sw t0, 1416(t3)
	lui t0, 677119
	addiw t0, t0, 1338
	sw t0, 1420(t3)
	lui t0, 332005
	addiw t0, t0, 639
	sw t0, 1424(t3)
	lui t0, 634967
	addiw t0, t0, -1908
	sw t0, 1428(t3)
	lui t0, 129086
	addiw t0, t0, -1621
	sw t0, 1432(t3)
	lui t0, 376333
	addiw t0, t0, -743
	sw t0, 1436(t3)
	addi a0, t3, 1408
	addi a1, t3, 640
	addi a2, zero, 1
	addi a3, t3, 768
	call {vg_sha256_compress}
	ld t6, 704(s2)
	sd t6, 1024(s2)
	ld t6, 712(s2)
	sd t6, 1032(s2)
	lui t2, 1
	addiw t2, t2, -608
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 704(s2)
	sd t6, 1152(s2)
	ld t6, 712(s2)
	sd t6, 1160(s2)
	lui t2, 1
	addiw t2, t2, 1600
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 704(s2)
	sd t6, 1280(s2)
	ld t6, 712(s2)
	sd t6, 1288(s2)
	lui t2, 2
	addiw t2, t2, -288
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 704(s2)
	sd t6, 1408(s2)
	ld t6, 712(s2)
	sd t6, 1416(s2)
	lui t2, 2
	addiw t2, t2, 1920
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	addi t3, zero, 6
	addi t4, zero, 0
	addi t1, zero, 0
	srli t0, t3, 24
	sb t0, 1040(s2)
	srli t0, t3, 16
	sb t0, 1041(s2)
	srli t0, t3, 8
	sb t0, 1042(s2)
	srli t0, t3, 0
	sb t0, 1043(s2)
	sw t1, 1044(s2)
	srli t0, t4, 56
	sb t0, 1048(s2)
	srli t0, t4, 48
	sb t0, 1049(s2)
	srli t0, t4, 40
	sb t0, 1050(s2)
	srli t0, t4, 32
	sb t0, 1051(s2)
	srli t0, t4, 24
	sb t0, 1052(s2)
	srli t0, t4, 16
	sb t0, 1053(s2)
	srli t0, t4, 8
	sb t0, 1054(s2)
	srli t0, t4, 0
	sb t0, 1055(s2)
	lui t2, 1
	addiw t2, t2, -592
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
	sb t0, 1168(s2)
	srli t0, t3, 16
	sb t0, 1169(s2)
	srli t0, t3, 8
	sb t0, 1170(s2)
	srli t0, t3, 0
	sb t0, 1171(s2)
	sw t1, 1172(s2)
	srli t0, t4, 56
	sb t0, 1176(s2)
	srli t0, t4, 48
	sb t0, 1177(s2)
	srli t0, t4, 40
	sb t0, 1178(s2)
	srli t0, t4, 32
	sb t0, 1179(s2)
	srli t0, t4, 24
	sb t0, 1180(s2)
	srli t0, t4, 16
	sb t0, 1181(s2)
	srli t0, t4, 8
	sb t0, 1182(s2)
	srli t0, t4, 0
	sb t0, 1183(s2)
	lui t2, 1
	addiw t2, t2, 1616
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
	sb t0, 1296(s2)
	srli t0, t3, 16
	sb t0, 1297(s2)
	srli t0, t3, 8
	sb t0, 1298(s2)
	srli t0, t3, 0
	sb t0, 1299(s2)
	sw t1, 1300(s2)
	srli t0, t4, 56
	sb t0, 1304(s2)
	srli t0, t4, 48
	sb t0, 1305(s2)
	srli t0, t4, 40
	sb t0, 1306(s2)
	srli t0, t4, 32
	sb t0, 1307(s2)
	srli t0, t4, 24
	sb t0, 1308(s2)
	srli t0, t4, 16
	sb t0, 1309(s2)
	srli t0, t4, 8
	sb t0, 1310(s2)
	srli t0, t4, 0
	sb t0, 1311(s2)
	lui t2, 2
	addiw t2, t2, -272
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
	sb t0, 1424(s2)
	srli t0, t3, 16
	sb t0, 1425(s2)
	srli t0, t3, 8
	sb t0, 1426(s2)
	srli t0, t3, 0
	sb t0, 1427(s2)
	sw t1, 1428(s2)
	srli t0, t4, 56
	sb t0, 1432(s2)
	srli t0, t4, 48
	sb t0, 1433(s2)
	srli t0, t4, 40
	sb t0, 1434(s2)
	srli t0, t4, 32
	sb t0, 1435(s2)
	srli t0, t4, 24
	sb t0, 1436(s2)
	srli t0, t4, 16
	sb t0, 1437(s2)
	srli t0, t4, 8
	sb t0, 1438(s2)
	srli t0, t4, 0
	sb t0, 1439(s2)
	lui t2, 2
	addiw t2, t2, 1936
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
	call {vg_slhdsa_sha2_xmss_128s}
	ld t6, 960(s2)
	sd t6, 736(s2)
	ld t6, 968(s2)
	sd t6, 744(s2)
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
	ld a5, 672(s2)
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
	ld a5, 680(s2)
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
	ld a5, 704(s2)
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
	ld a5, 712(s2)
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
	ld a5, 736(s2)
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
	ld a5, 744(s2)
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
	ld a5, 736(s2)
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
	ld a5, 744(s2)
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

vg_slhdsa_sha2_128s_sign:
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
	sd a5, 672(s2)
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
	sd a5, 680(s2)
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
	sd a5, 704(s2)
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
	sd a5, 712(s2)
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
	sd a5, 736(s2)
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
	sd a5, 744(s2)
	lui t5, 222051
	addiw t5, t5, 1590
	slli t5, t5, 32
	lui t6, 222051
	addiw t6, t6, 1590
	slli t6, t6, 32
	srli t6, t6, 32
	or t5, t5, t6
	lui t3, 8
	addiw t3, t3, -352
	add t3, s2, t3
	ld t2, 672(s2)
	xor t2, t2, t5
	sd t2, 0(t3)
	ld t2, 680(s2)
	xor t2, t2, t5
	sd t2, 8(t3)
	sd t5, 16(t3)
	sd t5, 24(t3)
	sd t5, 32(t3)
	sd t5, 40(t3)
	sd t5, 48(t3)
	sd t5, 56(t3)
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	call {vg_sha256_init_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 0
	lui a2, 8
	addiw a2, a2, -352
	add a2, s2, a2
	addi a3, zero, 64
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 64
	addi a2, s7, 0
	addi a3, zero, 16
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 80
	addi a2, s2, 608
	addi a3, zero, 2
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 82
	addi a2, s5, 0
	addi a3, s6, 0
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, s6, 82
	addi a2, s3, 0
	addi a3, s4, 0
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, s6, 82
	add a1, a1, s4
	lui a2, 8
	addiw a2, a2, -288
	add a2, s2, a2
	call {vg_sha256_finalize_core}
	lui t5, 378310
	addiw t5, t5, -932
	slli t5, t5, 32
	lui t6, 378310
	addiw t6, t6, -932
	slli t6, t6, 32
	srli t6, t6, 32
	or t5, t5, t6
	lui t3, 8
	addiw t3, t3, -352
	add t3, s2, t3
	ld t2, 672(s2)
	xor t2, t2, t5
	sd t2, 0(t3)
	ld t2, 680(s2)
	xor t2, t2, t5
	sd t2, 8(t3)
	sd t5, 16(t3)
	sd t5, 24(t3)
	sd t5, 32(t3)
	sd t5, 40(t3)
	sd t5, 48(t3)
	sd t5, 56(t3)
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	call {vg_sha256_init_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 0
	lui a2, 8
	addiw a2, a2, -352
	add a2, s2, a2
	addi a3, zero, 64
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 64
	lui a2, 8
	addiw a2, a2, -288
	add a2, s2, a2
	addi a3, zero, 32
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 96
	addi a2, s8, 0
	call {vg_sha256_finalize_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	call {vg_sha256_init_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 0
	addi a2, s8, 0
	addi a3, zero, 16
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 16
	addi a2, s2, 704
	addi a3, zero, 16
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 32
	addi a2, s2, 736
	addi a3, zero, 16
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 48
	addi a2, s2, 608
	addi a3, zero, 2
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 50
	addi a2, s5, 0
	addi a3, s6, 0
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, s6, 50
	addi a2, s3, 0
	addi a3, s4, 0
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, s6, 50
	add a1, a1, s4
	lui a2, 8
	addiw a2, a2, -224
	add a2, s2, a2
	call {vg_sha256_finalize_core}
	lui t3, 8
	addiw t3, t3, -256
	add t3, s2, t3
	lbu a5, 0(s8)
	lbu a6, 1(s8)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(s8)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(s8)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(s8)
	lbu a6, 5(s8)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(s8)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(s8)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 0(t3)
	lbu a5, 8(s8)
	lbu a6, 9(s8)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(s8)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(s8)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(s8)
	lbu a6, 13(s8)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(s8)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(s8)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 8(t3)
	ld t6, 704(s2)
	sd t6, 16(t3)
	ld t6, 712(s2)
	sd t6, 24(t3)
	addi t2, zero, 0
	sw t2, 64(t3)
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	call {vg_sha256_init_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 0
	lui a2, 8
	addiw a2, a2, -256
	add a2, s2, a2
	addi a3, zero, 68
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 68
	addi a2, s2, 768
	call {vg_sha256_finalize_core}
	lui t3, 1
	addiw t3, t3, -2048
	add t3, s2, t3
	addi t4, s2, 704
	ld t0, 0(t4)
	sd t0, 640(t3)
	ld t0, 8(t4)
	sd t0, 648(t3)
	addi t0, zero, 0
	sd t0, 656(t3)
	sd t0, 664(t3)
	sd t0, 672(t3)
	sd t0, 680(t3)
	sd t0, 688(t3)
	sd t0, 696(t3)
	lui t0, 434334
	addiw t0, t0, 1639
	sw t0, 1408(t3)
	lui t0, 767611
	addiw t0, t0, -379
	sw t0, 1412(t3)
	lui t0, 247535
	addiw t0, t0, 882
	sw t0, 1416(t3)
	lui t0, 677119
	addiw t0, t0, 1338
	sw t0, 1420(t3)
	lui t0, 332005
	addiw t0, t0, 639
	sw t0, 1424(t3)
	lui t0, 634967
	addiw t0, t0, -1908
	sw t0, 1428(t3)
	lui t0, 129086
	addiw t0, t0, -1621
	sw t0, 1432(t3)
	lui t0, 376333
	addiw t0, t0, -743
	sw t0, 1436(t3)
	addi a0, t3, 1408
	addi a1, t3, 640
	addi a2, zero, 1
	addi a3, t3, 768
	call {vg_sha256_compress}
	ld t6, 704(s2)
	sd t6, 1024(s2)
	ld t6, 712(s2)
	sd t6, 1032(s2)
	lui t2, 1
	addiw t2, t2, -608
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 704(s2)
	sd t6, 1152(s2)
	ld t6, 712(s2)
	sd t6, 1160(s2)
	lui t2, 1
	addiw t2, t2, 1600
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 704(s2)
	sd t6, 1280(s2)
	ld t6, 712(s2)
	sd t6, 1288(s2)
	lui t2, 2
	addiw t2, t2, -288
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 704(s2)
	sd t6, 1408(s2)
	ld t6, 712(s2)
	sd t6, 1416(s2)
	lui t2, 2
	addiw t2, t2, 1920
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	addi t2, zero, 0
	slli t2, t2, 8
	lbu t0, 789(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 790(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 791(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 792(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 793(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 794(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 795(s2)
	or t2, t2, t0
	slli t2, t2, 10
	srli t2, t2, 10
	addi s5, t2, 0
	addi t2, zero, 0
	slli t2, t2, 8
	lbu t0, 796(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 797(s2)
	or t2, t2, t0
	addi t3, zero, 511
	and s6, t2, t3
	addi t3, zero, 0
	addi t1, zero, 0
	srli t0, t3, 24
	sb t0, 1040(s2)
	srli t0, t3, 16
	sb t0, 1041(s2)
	srli t0, t3, 8
	sb t0, 1042(s2)
	srli t0, t3, 0
	sb t0, 1043(s2)
	sw t1, 1044(s2)
	srli t0, s5, 56
	sb t0, 1048(s2)
	srli t0, s5, 48
	sb t0, 1049(s2)
	srli t0, s5, 40
	sb t0, 1050(s2)
	srli t0, s5, 32
	sb t0, 1051(s2)
	srli t0, s5, 24
	sb t0, 1052(s2)
	srli t0, s5, 16
	sb t0, 1053(s2)
	srli t0, s5, 8
	sb t0, 1054(s2)
	srli t0, s5, 0
	sb t0, 1055(s2)
	lui t2, 1
	addiw t2, t2, -592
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
	sb t0, 1168(s2)
	srli t0, t3, 16
	sb t0, 1169(s2)
	srli t0, t3, 8
	sb t0, 1170(s2)
	srli t0, t3, 0
	sb t0, 1171(s2)
	sw t1, 1172(s2)
	srli t0, s5, 56
	sb t0, 1176(s2)
	srli t0, s5, 48
	sb t0, 1177(s2)
	srli t0, s5, 40
	sb t0, 1178(s2)
	srli t0, s5, 32
	sb t0, 1179(s2)
	srli t0, s5, 24
	sb t0, 1180(s2)
	srli t0, s5, 16
	sb t0, 1181(s2)
	srli t0, s5, 8
	sb t0, 1182(s2)
	srli t0, s5, 0
	sb t0, 1183(s2)
	lui t2, 1
	addiw t2, t2, 1616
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
	sb t0, 1296(s2)
	srli t0, t3, 16
	sb t0, 1297(s2)
	srli t0, t3, 8
	sb t0, 1298(s2)
	srli t0, t3, 0
	sb t0, 1299(s2)
	sw t1, 1300(s2)
	srli t0, s5, 56
	sb t0, 1304(s2)
	srli t0, s5, 48
	sb t0, 1305(s2)
	srli t0, s5, 40
	sb t0, 1306(s2)
	srli t0, s5, 32
	sb t0, 1307(s2)
	srli t0, s5, 24
	sb t0, 1308(s2)
	srli t0, s5, 16
	sb t0, 1309(s2)
	srli t0, s5, 8
	sb t0, 1310(s2)
	srli t0, s5, 0
	sb t0, 1311(s2)
	lui t2, 2
	addiw t2, t2, -272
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
	sb t0, 1424(s2)
	srli t0, t3, 16
	sb t0, 1425(s2)
	srli t0, t3, 8
	sb t0, 1426(s2)
	srli t0, t3, 0
	sb t0, 1427(s2)
	sw t1, 1428(s2)
	srli t0, s5, 56
	sb t0, 1432(s2)
	srli t0, s5, 48
	sb t0, 1433(s2)
	srli t0, s5, 40
	sb t0, 1434(s2)
	srli t0, s5, 32
	sb t0, 1435(s2)
	srli t0, s5, 24
	sb t0, 1436(s2)
	srli t0, s5, 16
	sb t0, 1437(s2)
	srli t0, s5, 8
	sb t0, 1438(s2)
	srli t0, s5, 0
	sb t0, 1439(s2)
	lui t2, 2
	addiw t2, t2, 1936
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
	addi a1, s8, 16
	addi a2, s6, 0
	call {vg_slhdsa_sha2_fors_128s}
	addi s4, zero, 0
	lui s3, 1
	addiw s3, s3, -1168
	add s3, s8, s3
22:
	addi t1, zero, 0
	srli t0, s4, 24
	sb t0, 1040(s2)
	srli t0, s4, 16
	sb t0, 1041(s2)
	srli t0, s4, 8
	sb t0, 1042(s2)
	srli t0, s4, 0
	sb t0, 1043(s2)
	sw t1, 1044(s2)
	srli t0, s5, 56
	sb t0, 1048(s2)
	srli t0, s5, 48
	sb t0, 1049(s2)
	srli t0, s5, 40
	sb t0, 1050(s2)
	srli t0, s5, 32
	sb t0, 1051(s2)
	srli t0, s5, 24
	sb t0, 1052(s2)
	srli t0, s5, 16
	sb t0, 1053(s2)
	srli t0, s5, 8
	sb t0, 1054(s2)
	srli t0, s5, 0
	sb t0, 1055(s2)
	lui t2, 1
	addiw t2, t2, -592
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
	sb t0, 1168(s2)
	srli t0, s4, 16
	sb t0, 1169(s2)
	srli t0, s4, 8
	sb t0, 1170(s2)
	srli t0, s4, 0
	sb t0, 1171(s2)
	sw t1, 1172(s2)
	srli t0, s5, 56
	sb t0, 1176(s2)
	srli t0, s5, 48
	sb t0, 1177(s2)
	srli t0, s5, 40
	sb t0, 1178(s2)
	srli t0, s5, 32
	sb t0, 1179(s2)
	srli t0, s5, 24
	sb t0, 1180(s2)
	srli t0, s5, 16
	sb t0, 1181(s2)
	srli t0, s5, 8
	sb t0, 1182(s2)
	srli t0, s5, 0
	sb t0, 1183(s2)
	lui t2, 1
	addiw t2, t2, 1616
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
	sb t0, 1296(s2)
	srli t0, s4, 16
	sb t0, 1297(s2)
	srli t0, s4, 8
	sb t0, 1298(s2)
	srli t0, s4, 0
	sb t0, 1299(s2)
	sw t1, 1300(s2)
	srli t0, s5, 56
	sb t0, 1304(s2)
	srli t0, s5, 48
	sb t0, 1305(s2)
	srli t0, s5, 40
	sb t0, 1306(s2)
	srli t0, s5, 32
	sb t0, 1307(s2)
	srli t0, s5, 24
	sb t0, 1308(s2)
	srli t0, s5, 16
	sb t0, 1309(s2)
	srli t0, s5, 8
	sb t0, 1310(s2)
	srli t0, s5, 0
	sb t0, 1311(s2)
	lui t2, 2
	addiw t2, t2, -272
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
	sb t0, 1424(s2)
	srli t0, s4, 16
	sb t0, 1425(s2)
	srli t0, s4, 8
	sb t0, 1426(s2)
	srli t0, s4, 0
	sb t0, 1427(s2)
	sw t1, 1428(s2)
	srli t0, s5, 56
	sb t0, 1432(s2)
	srli t0, s5, 48
	sb t0, 1433(s2)
	srli t0, s5, 40
	sb t0, 1434(s2)
	srli t0, s5, 32
	sb t0, 1435(s2)
	srli t0, s5, 24
	sb t0, 1436(s2)
	srli t0, s5, 16
	sb t0, 1437(s2)
	srli t0, s5, 8
	sb t0, 1438(s2)
	srli t0, s5, 0
	sb t0, 1439(s2)
	lui t2, 2
	addiw t2, t2, 1936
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
	call {vg_slhdsa_sha2_xmss_128s}
	addi t2, zero, 704
	add s3, s3, t2
	addi t3, zero, 511
	and s6, s5, t3
	srli s5, s5, 9
	addi s4, s4, 1
	addi t0, s4, -7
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
	addi sp, sp, -608
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 9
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
	sd t0, 16(t1)
	sd t0, 24(t1)
	addi sp, sp, 608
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

vg_slhdsa_sha2_128s_sign_deterministic:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	addi a7, a6, 0
	addi a6, a5, 0
	addi a5, a0, 32
	call {vg_slhdsa_sha2_128s_sign}
	ld ra, 8(sp)
	addi sp, sp, 16
	addi t0, zero, 0
	addi sp, sp, -624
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
	sd t0, 32(t1)
	sd t0, 40(t1)
	addi sp, sp, 624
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

vg_slhdsa_sha2_128s_verify:
	.option push
	.option arch, +m, +c
	srli t0, a4, 8
	lui t2, 2
	addiw t2, t2, -336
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
	sd a5, 736(s2)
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
	sd a5, 744(s2)
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	call {vg_sha256_init_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 0
	addi a2, s7, 0
	addi a3, zero, 16
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 16
	addi a2, s2, 704
	addi a3, zero, 16
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 32
	addi a2, s2, 736
	addi a3, zero, 16
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 48
	addi a2, s2, 608
	addi a3, zero, 2
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 50
	addi a2, s5, 0
	addi a3, s6, 0
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, s6, 50
	addi a2, s3, 0
	addi a3, s4, 0
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, s6, 50
	add a1, a1, s4
	lui a2, 8
	addiw a2, a2, -224
	add a2, s2, a2
	call {vg_sha256_finalize_core}
	lui t3, 8
	addiw t3, t3, -256
	add t3, s2, t3
	lbu a5, 0(s7)
	lbu a6, 1(s7)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(s7)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(s7)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(s7)
	lbu a6, 5(s7)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(s7)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(s7)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 0(t3)
	lbu a5, 8(s7)
	lbu a6, 9(s7)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(s7)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(s7)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(s7)
	lbu a6, 13(s7)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(s7)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(s7)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 8(t3)
	ld t6, 704(s2)
	sd t6, 16(t3)
	ld t6, 712(s2)
	sd t6, 24(t3)
	addi t2, zero, 0
	sw t2, 64(t3)
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	call {vg_sha256_init_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 0
	lui a2, 8
	addiw a2, a2, -256
	add a2, s2, a2
	addi a3, zero, 68
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 68
	addi a2, s2, 768
	call {vg_sha256_finalize_core}
	lui t3, 1
	addiw t3, t3, -2048
	add t3, s2, t3
	addi t4, s2, 704
	ld t0, 0(t4)
	sd t0, 640(t3)
	ld t0, 8(t4)
	sd t0, 648(t3)
	addi t0, zero, 0
	sd t0, 656(t3)
	sd t0, 664(t3)
	sd t0, 672(t3)
	sd t0, 680(t3)
	sd t0, 688(t3)
	sd t0, 696(t3)
	lui t0, 434334
	addiw t0, t0, 1639
	sw t0, 1408(t3)
	lui t0, 767611
	addiw t0, t0, -379
	sw t0, 1412(t3)
	lui t0, 247535
	addiw t0, t0, 882
	sw t0, 1416(t3)
	lui t0, 677119
	addiw t0, t0, 1338
	sw t0, 1420(t3)
	lui t0, 332005
	addiw t0, t0, 639
	sw t0, 1424(t3)
	lui t0, 634967
	addiw t0, t0, -1908
	sw t0, 1428(t3)
	lui t0, 129086
	addiw t0, t0, -1621
	sw t0, 1432(t3)
	lui t0, 376333
	addiw t0, t0, -743
	sw t0, 1436(t3)
	addi a0, t3, 1408
	addi a1, t3, 640
	addi a2, zero, 1
	addi a3, t3, 768
	call {vg_sha256_compress}
	ld t6, 704(s2)
	sd t6, 1024(s2)
	ld t6, 712(s2)
	sd t6, 1032(s2)
	lui t2, 1
	addiw t2, t2, -608
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 704(s2)
	sd t6, 1152(s2)
	ld t6, 712(s2)
	sd t6, 1160(s2)
	lui t2, 1
	addiw t2, t2, 1600
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 704(s2)
	sd t6, 1280(s2)
	ld t6, 712(s2)
	sd t6, 1288(s2)
	lui t2, 2
	addiw t2, t2, -288
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 704(s2)
	sd t6, 1408(s2)
	ld t6, 712(s2)
	sd t6, 1416(s2)
	lui t2, 2
	addiw t2, t2, 1920
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	addi t2, zero, 0
	slli t2, t2, 8
	lbu t0, 789(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 790(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 791(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 792(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 793(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 794(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 795(s2)
	or t2, t2, t0
	slli t2, t2, 10
	srli t2, t2, 10
	addi s5, t2, 0
	addi t2, zero, 0
	slli t2, t2, 8
	lbu t0, 796(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 797(s2)
	or t2, t2, t0
	addi t3, zero, 511
	and s6, t2, t3
	addi t3, zero, 0
	addi t1, zero, 0
	srli t0, t3, 24
	sb t0, 1040(s2)
	srli t0, t3, 16
	sb t0, 1041(s2)
	srli t0, t3, 8
	sb t0, 1042(s2)
	srli t0, t3, 0
	sb t0, 1043(s2)
	sw t1, 1044(s2)
	srli t0, s5, 56
	sb t0, 1048(s2)
	srli t0, s5, 48
	sb t0, 1049(s2)
	srli t0, s5, 40
	sb t0, 1050(s2)
	srli t0, s5, 32
	sb t0, 1051(s2)
	srli t0, s5, 24
	sb t0, 1052(s2)
	srli t0, s5, 16
	sb t0, 1053(s2)
	srli t0, s5, 8
	sb t0, 1054(s2)
	srli t0, s5, 0
	sb t0, 1055(s2)
	lui t2, 1
	addiw t2, t2, -592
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
	sb t0, 1168(s2)
	srli t0, t3, 16
	sb t0, 1169(s2)
	srli t0, t3, 8
	sb t0, 1170(s2)
	srli t0, t3, 0
	sb t0, 1171(s2)
	sw t1, 1172(s2)
	srli t0, s5, 56
	sb t0, 1176(s2)
	srli t0, s5, 48
	sb t0, 1177(s2)
	srli t0, s5, 40
	sb t0, 1178(s2)
	srli t0, s5, 32
	sb t0, 1179(s2)
	srli t0, s5, 24
	sb t0, 1180(s2)
	srli t0, s5, 16
	sb t0, 1181(s2)
	srli t0, s5, 8
	sb t0, 1182(s2)
	srli t0, s5, 0
	sb t0, 1183(s2)
	lui t2, 1
	addiw t2, t2, 1616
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
	sb t0, 1296(s2)
	srli t0, t3, 16
	sb t0, 1297(s2)
	srli t0, t3, 8
	sb t0, 1298(s2)
	srli t0, t3, 0
	sb t0, 1299(s2)
	sw t1, 1300(s2)
	srli t0, s5, 56
	sb t0, 1304(s2)
	srli t0, s5, 48
	sb t0, 1305(s2)
	srli t0, s5, 40
	sb t0, 1306(s2)
	srli t0, s5, 32
	sb t0, 1307(s2)
	srli t0, s5, 24
	sb t0, 1308(s2)
	srli t0, s5, 16
	sb t0, 1309(s2)
	srli t0, s5, 8
	sb t0, 1310(s2)
	srli t0, s5, 0
	sb t0, 1311(s2)
	lui t2, 2
	addiw t2, t2, -272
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
	sb t0, 1424(s2)
	srli t0, t3, 16
	sb t0, 1425(s2)
	srli t0, t3, 8
	sb t0, 1426(s2)
	srli t0, t3, 0
	sb t0, 1427(s2)
	sw t1, 1428(s2)
	srli t0, s5, 56
	sb t0, 1432(s2)
	srli t0, s5, 48
	sb t0, 1433(s2)
	srli t0, s5, 40
	sb t0, 1434(s2)
	srli t0, s5, 32
	sb t0, 1435(s2)
	srli t0, s5, 24
	sb t0, 1436(s2)
	srli t0, s5, 16
	sb t0, 1437(s2)
	srli t0, s5, 8
	sb t0, 1438(s2)
	srli t0, s5, 0
	sb t0, 1439(s2)
	lui t2, 2
	addiw t2, t2, 1936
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
	addi a1, s7, 16
	addi a2, s6, 0
	call {vg_slhdsa_sha2_forspk_128s}
	addi s4, zero, 0
	lui s3, 1
	addiw s3, s3, -1168
	add s3, s7, s3
22:
	addi t1, zero, 0
	srli t0, s4, 24
	sb t0, 1040(s2)
	srli t0, s4, 16
	sb t0, 1041(s2)
	srli t0, s4, 8
	sb t0, 1042(s2)
	srli t0, s4, 0
	sb t0, 1043(s2)
	sw t1, 1044(s2)
	srli t0, s5, 56
	sb t0, 1048(s2)
	srli t0, s5, 48
	sb t0, 1049(s2)
	srli t0, s5, 40
	sb t0, 1050(s2)
	srli t0, s5, 32
	sb t0, 1051(s2)
	srli t0, s5, 24
	sb t0, 1052(s2)
	srli t0, s5, 16
	sb t0, 1053(s2)
	srli t0, s5, 8
	sb t0, 1054(s2)
	srli t0, s5, 0
	sb t0, 1055(s2)
	lui t2, 1
	addiw t2, t2, -592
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
	sb t0, 1168(s2)
	srli t0, s4, 16
	sb t0, 1169(s2)
	srli t0, s4, 8
	sb t0, 1170(s2)
	srli t0, s4, 0
	sb t0, 1171(s2)
	sw t1, 1172(s2)
	srli t0, s5, 56
	sb t0, 1176(s2)
	srli t0, s5, 48
	sb t0, 1177(s2)
	srli t0, s5, 40
	sb t0, 1178(s2)
	srli t0, s5, 32
	sb t0, 1179(s2)
	srli t0, s5, 24
	sb t0, 1180(s2)
	srli t0, s5, 16
	sb t0, 1181(s2)
	srli t0, s5, 8
	sb t0, 1182(s2)
	srli t0, s5, 0
	sb t0, 1183(s2)
	lui t2, 1
	addiw t2, t2, 1616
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
	sb t0, 1296(s2)
	srli t0, s4, 16
	sb t0, 1297(s2)
	srli t0, s4, 8
	sb t0, 1298(s2)
	srli t0, s4, 0
	sb t0, 1299(s2)
	sw t1, 1300(s2)
	srli t0, s5, 56
	sb t0, 1304(s2)
	srli t0, s5, 48
	sb t0, 1305(s2)
	srli t0, s5, 40
	sb t0, 1306(s2)
	srli t0, s5, 32
	sb t0, 1307(s2)
	srli t0, s5, 24
	sb t0, 1308(s2)
	srli t0, s5, 16
	sb t0, 1309(s2)
	srli t0, s5, 8
	sb t0, 1310(s2)
	srli t0, s5, 0
	sb t0, 1311(s2)
	lui t2, 2
	addiw t2, t2, -272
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
	sb t0, 1424(s2)
	srli t0, s4, 16
	sb t0, 1425(s2)
	srli t0, s4, 8
	sb t0, 1426(s2)
	srli t0, s4, 0
	sb t0, 1427(s2)
	sw t1, 1428(s2)
	srli t0, s5, 56
	sb t0, 1432(s2)
	srli t0, s5, 48
	sb t0, 1433(s2)
	srli t0, s5, 40
	sb t0, 1434(s2)
	srli t0, s5, 32
	sb t0, 1435(s2)
	srli t0, s5, 24
	sb t0, 1436(s2)
	srli t0, s5, 16
	sb t0, 1437(s2)
	srli t0, s5, 8
	sb t0, 1438(s2)
	srli t0, s5, 0
	sb t0, 1439(s2)
	lui t2, 2
	addiw t2, t2, 1936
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
	call {vg_slhdsa_sha2_xmsspk_128s}
	addi t2, zero, 704
	add s3, s3, t2
	addi t3, zero, 511
	and s6, s5, t3
	srli s5, s5, 9
	addi s4, s4, 1
	addi t0, s4, -7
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
	addi sp, sp, -608
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 9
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
	sd t0, 16(t1)
	sd t0, 24(t1)
	addi sp, sp, 608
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

vg_slhdsa_sha2_128s_public_key:
	.option push
	.option arch, +m, +c
	lbu t0, 32(a0)
	sb t0, 0(a1)
	lbu t0, 33(a0)
	sb t0, 1(a1)
	lbu t0, 34(a0)
	sb t0, 2(a1)
	lbu t0, 35(a0)
	sb t0, 3(a1)
	lbu t0, 36(a0)
	sb t0, 4(a1)
	lbu t0, 37(a0)
	sb t0, 5(a1)
	lbu t0, 38(a0)
	sb t0, 6(a1)
	lbu t0, 39(a0)
	sb t0, 7(a1)
	lbu t0, 40(a0)
	sb t0, 8(a1)
	lbu t0, 41(a0)
	sb t0, 9(a1)
	lbu t0, 42(a0)
	sb t0, 10(a1)
	lbu t0, 43(a0)
	sb t0, 11(a1)
	lbu t0, 44(a0)
	sb t0, 12(a1)
	lbu t0, 45(a0)
	sb t0, 13(a1)
	lbu t0, 46(a0)
	sb t0, 14(a1)
	lbu t0, 47(a0)
	sb t0, 15(a1)
	lbu t0, 48(a0)
	sb t0, 16(a1)
	lbu t0, 49(a0)
	sb t0, 17(a1)
	lbu t0, 50(a0)
	sb t0, 18(a1)
	lbu t0, 51(a0)
	sb t0, 19(a1)
	lbu t0, 52(a0)
	sb t0, 20(a1)
	lbu t0, 53(a0)
	sb t0, 21(a1)
	lbu t0, 54(a0)
	sb t0, 22(a1)
	lbu t0, 55(a0)
	sb t0, 23(a1)
	lbu t0, 56(a0)
	sb t0, 24(a1)
	lbu t0, 57(a0)
	sb t0, 25(a1)
	lbu t0, 58(a0)
	sb t0, 26(a1)
	lbu t0, 59(a0)
	sb t0, 27(a1)
	lbu t0, 60(a0)
	sb t0, 28(a1)
	lbu t0, 61(a0)
	sb t0, 29(a1)
	lbu t0, 62(a0)
	sb t0, 30(a1)
	lbu t0, 63(a0)
	sb t0, 31(a1)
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
