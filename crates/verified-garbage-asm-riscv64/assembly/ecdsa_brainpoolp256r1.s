// The functions of `src/ecdsa_brainpoolp256r1.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp256r1_verify:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -80
	ld zero, 0(sp)
	addi a5, sp, 0
	addi t0, zero, 32
	bltu a2, t0, 20f
	addi t2, a5, 0
22:
	lbu t1, 0(a1)
	sb t1, 0(t2)
	addi a1, a1, 1
	addi t2, t2, 1
	addi t0, t0, -1
	bnez t0, 22b
	j 21f
20:
	addi t1, zero, 0
	addi t2, a5, 0
	addi t0, zero, 9
23:
	sd t1, 0(t2)
	addi t2, t2, 8
	addi t0, t0, -1
	bnez t0, 23b
	addi t2, a5, 32
	sub t2, t2, a2
	beqz a2, 24f
25:
	lbu t1, 0(a1)
	sb t1, 0(t2)
	addi a1, a1, 1
	addi t2, t2, 1
	addi a2, a2, -1
	bnez a2, 25b
24:
21:
	addi a1, a5, 0
	addi a2, a3, 0
	addi a3, a4, 0
	sd s5, 0(a3)
	sd s1, 8(a3)
	sd s2, 16(a3)
	sd ra, 24(a3)
	sd s3, 32(a3)
	addi s5, a3, 0
	addi s3, a3, 0
	addi s2, a0, 0
	lbu t0, 1(a0)
	slli t0, t0, 8
	lbu t1, 2(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 3(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 4(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 5(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 6(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 7(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 8(a0)
	or t0, t0, t1
	sd t0, 1144(s5)
	lbu t0, 9(a0)
	slli t0, t0, 8
	lbu t1, 10(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 11(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 12(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 13(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 14(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 15(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 16(a0)
	or t0, t0, t1
	sd t0, 1136(s5)
	lbu t0, 17(a0)
	slli t0, t0, 8
	lbu t1, 18(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 19(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 20(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 21(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 22(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 23(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 24(a0)
	or t0, t0, t1
	sd t0, 1128(s5)
	lbu t0, 25(a0)
	slli t0, t0, 8
	lbu t1, 26(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 27(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 28(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 29(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 30(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 31(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 32(a0)
	or t0, t0, t1
	sd t0, 1120(s5)
	lbu t0, 33(a0)
	slli t0, t0, 8
	lbu t1, 34(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 35(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 36(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 37(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 38(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 39(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 40(a0)
	or t0, t0, t1
	sd t0, 1240(s5)
	lbu t0, 41(a0)
	slli t0, t0, 8
	lbu t1, 42(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 43(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 44(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 45(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 46(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 47(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 48(a0)
	or t0, t0, t1
	sd t0, 1232(s5)
	lbu t0, 49(a0)
	slli t0, t0, 8
	lbu t1, 50(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 51(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 52(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 53(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 54(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 55(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 56(a0)
	or t0, t0, t1
	sd t0, 1224(s5)
	lbu t0, 57(a0)
	slli t0, t0, 8
	lbu t1, 58(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 59(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 60(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 61(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 62(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 63(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 64(a0)
	or t0, t0, t1
	sd t0, 1216(s5)
	lbu t0, 0(a0)
	xori t0, t0, 4
	addi t0, t0, -1
	srli t0, t0, 63
	addi t1, zero, 0
	sub a7, t1, t0
	sd a7, 1472(s5)
	lui t0, 131381
	addiw t0, t0, -2019
	slli t0, t0, 32
	lui t1, 128741
	addiw t1, t1, 887
	add t0, t0, t1
	sd t0, 64(s5)
	lui t0, 451519
	addiw t0, t0, 1572
	slli t0, t0, 32
	lui t1, 873058
	addiw t1, t1, 40
	add t0, t0, t1
	sd t0, 72(s5)
	lui t0, 255585
	addiw t0, t0, -1391
	slli t0, t0, 32
	lui t1, 645177
	addiw t1, t1, -654
	add t0, t0, t1
	sd t0, 80(s5)
	lui t0, 696245
	addiw t0, t0, 2012
	slli t0, t0, 32
	lui t1, 663275
	addiw t1, t1, -1604
	add t0, t0, t1
	sd t0, 88(s5)
	lui t0, 590305
	addiw t0, t0, -381
	slli t0, t0, 32
	lui t1, 619653
	addiw t1, t1, 1703
	add t0, t0, t1
	sd t0, 96(s5)
	lui t0, 574360
	addiw t0, t0, -1372
	slli t0, t0, 32
	lui t1, 742938
	addiw t1, t1, 1783
	add t0, t0, t1
	sd t0, 104(s5)
	lui t0, 255585
	addiw t0, t0, -1391
	slli t0, t0, 32
	lui t1, 645177
	addiw t1, t1, -655
	add t0, t0, t1
	sd t0, 112(s5)
	lui t0, 696245
	addiw t0, t0, 2012
	slli t0, t0, 32
	lui t1, 663275
	addiw t1, t1, -1604
	add t0, t0, t1
	sd t0, 120(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 160(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 168(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 176(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 184(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 1
	add t0, t0, t1
	sd t0, 192(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 200(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 208(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 216(s5)
	lui t0, 917195
	addiw t0, t0, 2019
	slli t0, t0, 32
	lui t1, 919835
	addiw t1, t1, -887
	add t0, t0, t1
	sd t0, 224(s5)
	lui t0, 597057
	addiw t0, t0, -1572
	slli t0, t0, 32
	lui t1, 175518
	addiw t1, t1, -41
	add t0, t0, t1
	sd t0, 232(s5)
	lui t0, 792991
	addiw t0, t0, 1391
	slli t0, t0, 32
	lui t1, 403399
	addiw t1, t1, 653
	add t0, t0, t1
	sd t0, 240(s5)
	lui t0, 352331
	addiw t0, t0, -2012
	slli t0, t0, 32
	lui t1, 385301
	addiw t1, t1, 1603
	add t0, t0, t1
	sd t0, 248(s5)
	lui t0, 875801
	addiw t0, t0, -289
	slli t0, t0, 32
	lui t1, 431766
	addiw t1, t1, 609
	add t0, t0, t1
	sd t0, 256(s5)
	lui t0, 682002
	addiw t0, t0, 1010
	slli t0, t0, 32
	lui t1, 793889
	addiw t1, t1, -924
	add t0, t0, t1
	sd t0, 264(s5)
	lui t0, 614082
	addiw t0, t0, -418
	slli t0, t0, 32
	lui t1, 407941
	addiw t1, t1, 1390
	add t0, t0, t1
	sd t0, 272(s5)
	lui t0, 124007
	addiw t0, t0, 1708
	slli t0, t0, 32
	lui t1, 878188
	addiw t1, t1, -1001
	add t0, t0, t1
	sd t0, 280(s5)
	lui t0, 71535
	addiw t0, t0, -1960
	slli t0, t0, 32
	lui t1, 271406
	addiw t1, t1, -1459
	add t0, t0, t1
	sd t0, 288(s5)
	lui t0, 132254
	addiw t0, t0, -291
	slli t0, t0, 32
	lui t1, 413524
	addiw t1, t1, -501
	add t0, t0, t1
	sd t0, 296(s5)
	lui t0, 189949
	addiw t0, t0, -1606
	slli t0, t0, 32
	lui t1, 32140
	addiw t1, t1, -629
	add t0, t0, t1
	sd t0, 304(s5)
	lui t0, 272878
	addiw t0, t0, 99
	slli t0, t0, 32
	lui t1, 868022
	addiw t1, t1, -1093
	add t0, t0, t1
	sd t0, 312(s5)
	lui t0, 162830
	addiw t0, t0, -1747
	slli t0, t0, 32
	lui t1, 217597
	addiw t1, t1, 268
	add t0, t0, t1
	sd t0, 320(s5)
	lui t0, 527845
	addiw t0, t0, -613
	slli t0, t0, 32
	lui t1, 759759
	addiw t1, t1, 778
	add t0, t0, t1
	sd t0, 328(s5)
	lui t0, 459971
	addiw t0, t0, 285
	slli t0, t0, 32
	lui t1, 440467
	addiw t1, t1, -1325
	add t0, t0, t1
	sd t0, 336(s5)
	lui t0, 582135
	addiw t0, t0, 1659
	slli t0, t0, 32
	lui t1, 647450
	addiw t1, t1, -1057
	add t0, t0, t1
	sd t0, 344(s5)
	lui t0, 632063
	addiw t0, t0, -1719
	slli t0, t0, 32
	lui t1, 657688
	addiw t1, t1, -1513
	add t0, t0, t1
	sd t0, 352(s5)
	lui t0, 680335
	addiw t0, t0, 602
	slli t0, t0, 32
	lui t1, 842064
	addiw t1, t1, 354
	add t0, t0, t1
	sd t0, 360(s5)
	lui t0, 94175
	addiw t0, t0, 1769
	slli t0, t0, 32
	lui t1, 916441
	addiw t1, t1, -1277
	add t0, t0, t1
	sd t0, 368(s5)
	lui t0, 85688
	addiw t0, t0, -1850
	slli t0, t0, 32
	lui t1, 9963
	addiw t1, t1, 162
	add t0, t0, t1
	sd t0, 376(s5)
	lui t0, 131381
	addiw t0, t0, -2019
	slli t0, t0, 32
	lui t1, 128741
	addiw t1, t1, 885
	add t0, t0, t1
	sd t0, 448(s5)
	lui t0, 451519
	addiw t0, t0, 1572
	slli t0, t0, 32
	lui t1, 873058
	addiw t1, t1, 40
	add t0, t0, t1
	sd t0, 456(s5)
	lui t0, 255585
	addiw t0, t0, -1391
	slli t0, t0, 32
	lui t1, 645177
	addiw t1, t1, -654
	add t0, t0, t1
	sd t0, 464(s5)
	lui t0, 696245
	addiw t0, t0, 2012
	slli t0, t0, 32
	lui t1, 663275
	addiw t1, t1, -1604
	add t0, t0, t1
	sd t0, 472(s5)
	lui t0, 577518
	addiw t0, t0, -132
	slli t0, t0, 32
	lui t1, 681062
	addiw t1, t1, -1172
	add t0, t0, t1
	sd t0, 1312(s5)
	lui t0, 380133
	addiw t0, t0, -986
	slli t0, t0, 32
	lui t1, 398549
	addiw t1, t1, -179
	add t0, t0, t1
	sd t0, 1320(s5)
	lui t0, 663246
	addiw t0, t0, -1331
	slli t0, t0, 32
	lui t1, 438701
	addiw t1, t1, -2041
	add t0, t0, t1
	sd t0, 1328(s5)
	lui t0, 291195
	addiw t0, t0, -1502
	slli t0, t0, 32
	lui t1, 940376
	addiw t1, t1, -88
	add t0, t0, t1
	sd t0, 1336(s5)
	lui t0, 23845
	addiw t0, t0, -653
	slli t0, t0, 32
	lui t1, 789519
	addiw t1, t1, 879
	add t0, t0, t1
	sd t0, 1344(s5)
	lui t0, 44085
	addiw t0, t0, -1462
	slli t0, t0, 32
	lui t1, 836892
	addiw t1, t1, -167
	add t0, t0, t1
	sd t0, 1352(s5)
	lui t0, 412842
	addiw t0, t0, -1901
	slli t0, t0, 32
	lui t1, 360239
	addiw t1, t1, -1575
	add t0, t0, t1
	sd t0, 1360(s5)
	lui t0, 90959
	addiw t0, t0, 1398
	slli t0, t0, 32
	lui t1, 289341
	addiw t1, t1, -1730
	add t0, t0, t1
	sd t0, 1368(s5)
	lbu t0, 0(a2)
	slli t0, t0, 8
	lbu t1, 1(a2)
	or t0, t0, t1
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
	sd t0, 408(s5)
	lbu t0, 8(a2)
	slli t0, t0, 8
	lbu t1, 9(a2)
	or t0, t0, t1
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
	sd t0, 400(s5)
	lbu t0, 16(a2)
	slli t0, t0, 8
	lbu t1, 17(a2)
	or t0, t0, t1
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
	sd t0, 392(s5)
	lbu t0, 24(a2)
	slli t0, t0, 8
	lbu t1, 25(a2)
	or t0, t0, t1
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
	sd t0, 384(s5)
	lbu t0, 32(a2)
	slli t0, t0, 8
	lbu t1, 33(a2)
	or t0, t0, t1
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
	sd t0, 440(s5)
	lbu t0, 40(a2)
	slli t0, t0, 8
	lbu t1, 41(a2)
	or t0, t0, t1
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
	sd t0, 432(s5)
	lbu t0, 48(a2)
	slli t0, t0, 8
	lbu t1, 49(a2)
	or t0, t0, t1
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
	sd t0, 424(s5)
	lbu t0, 56(a2)
	slli t0, t0, 8
	lbu t1, 57(a2)
	or t0, t0, t1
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
	sd t0, 416(s5)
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
	sd t0, 1112(s5)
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
	sd t0, 1104(s5)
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
	sd t0, 1096(s5)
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
	sd t0, 1088(s5)
	addi t5, zero, 0
	ld t3, 384(s5)
	ld t4, 96(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 392(s5)
	ld t4, 104(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 400(s5)
	ld t4, 112(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 408(s5)
	ld t4, 120(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t6, zero, 0
	sub a7, t6, t5
	ld t0, 1472(s5)
	and t0, t0, a7
	sd t0, 1472(s5)
	addi t3, zero, 0
	ld t4, 384(s5)
	or t3, t3, t4
	ld t4, 392(s5)
	or t3, t3, t4
	ld t4, 400(s5)
	or t3, t3, t4
	ld t4, 408(s5)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	xori a7, a7, -1
	ld t0, 1472(s5)
	and t0, t0, a7
	sd t0, 1472(s5)
	addi t5, zero, 0
	ld t3, 416(s5)
	ld t4, 96(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 424(s5)
	ld t4, 104(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 432(s5)
	ld t4, 112(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 440(s5)
	ld t4, 120(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t6, zero, 0
	sub a7, t6, t5
	ld t0, 1472(s5)
	and t0, t0, a7
	sd t0, 1472(s5)
	addi t3, zero, 0
	ld t4, 416(s5)
	or t3, t3, t4
	ld t4, 424(s5)
	or t3, t3, t4
	ld t4, 432(s5)
	or t3, t3, t4
	ld t4, 440(s5)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	xori a7, a7, -1
	ld t0, 1472(s5)
	and t0, t0, a7
	sd t0, 1472(s5)
	addi a0, s5, 0
	call {vg_brainpoolp256r1_check_point}
	addi s5, s3, 0
	lui t0, 925070
	addiw t0, t0, -1826
	slli t0, t0, 32
	lui t1, 209200
	addiw t1, t1, -858
	add t0, t0, t1
	sd t0, 1184(s5)
	lui t0, 996817
	addiw t0, t0, 1898
	slli t0, t0, 32
	lui t1, 70478
	addiw t1, t1, 1184
	add t0, t0, t1
	sd t0, 1192(s5)
	lui t0, 636914
	addiw t0, t0, 1511
	slli t0, t0, 32
	lui t1, 444438
	addiw t1, t1, -848
	add t0, t0, t1
	sd t0, 1200(s5)
	lui t0, 45663
	addiw t0, t0, 442
	slli t0, t0, 32
	lui t1, 799286
	addiw t1, t1, 1890
	add t0, t0, t1
	sd t0, 1208(s5)
	lui t0, 458271
	addiw t0, t0, 381
	slli t0, t0, 32
	lui t1, 428923
	addiw t1, t1, -1703
	add t0, t0, t1
	sd t0, 1216(s5)
	lui t0, 474216
	addiw t0, t0, 1372
	slli t0, t0, 32
	lui t1, 305638
	addiw t1, t1, -1784
	add t0, t0, t1
	sd t0, 1224(s5)
	lui t0, 792991
	addiw t0, t0, 1391
	slli t0, t0, 32
	lui t1, 403399
	addiw t1, t1, 654
	add t0, t0, t1
	sd t0, 1232(s5)
	lui t0, 352331
	addiw t0, t0, -2012
	slli t0, t0, 32
	lui t1, 385301
	addiw t1, t1, 1603
	add t0, t0, t1
	sd t0, 1240(s5)
	lui t0, 590305
	addiw t0, t0, -381
	slli t0, t0, 32
	lui t1, 619653
	addiw t1, t1, 1701
	add t0, t0, t1
	sd t0, 1248(s5)
	lui t0, 574360
	addiw t0, t0, -1372
	slli t0, t0, 32
	lui t1, 742938
	addiw t1, t1, 1783
	add t0, t0, t1
	sd t0, 1256(s5)
	lui t0, 255585
	addiw t0, t0, -1391
	slli t0, t0, 32
	lui t1, 645177
	addiw t1, t1, -655
	add t0, t0, t1
	sd t0, 1264(s5)
	lui t0, 696245
	addiw t0, t0, 2012
	slli t0, t0, 32
	lui t1, 663275
	addiw t1, t1, -1604
	add t0, t0, t1
	sd t0, 1272(s5)
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 416
	addi a3, zero, 1184
	call {vg_brainpoolp256r1_mul_mod_n}
	call {vg_brainpoolp256r1_inv_mod_n}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 1088
	addi a3, zero, 1184
	call {vg_brainpoolp256r1_mul_mod_n}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 736
	addi a3, zero, 992
	call {vg_brainpoolp256r1_mul_mod_n}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 768
	addi a3, zero, 192
	call {vg_brainpoolp256r1_mul_mod_n}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 384
	addi a3, zero, 1184
	call {vg_brainpoolp256r1_mul_mod_n}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 768
	addi a3, zero, 992
	call {vg_brainpoolp256r1_mul_mod_n}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 832
	addi a3, zero, 192
	call {vg_brainpoolp256r1_mul_mod_n}
	ld t0, 1216(s5)
	sd t0, 1056(s5)
	ld t0, 1224(s5)
	sd t0, 1064(s5)
	ld t0, 1232(s5)
	sd t0, 1072(s5)
	ld t0, 1240(s5)
	sd t0, 1080(s5)
	ld t0, 1280(s5)
	sd t0, 512(s5)
	ld t0, 1288(s5)
	sd t0, 520(s5)
	ld t0, 1296(s5)
	sd t0, 528(s5)
	ld t0, 1304(s5)
	sd t0, 536(s5)
	ld t0, 1440(s5)
	sd t0, 544(s5)
	ld t0, 1448(s5)
	sd t0, 552(s5)
	ld t0, 1456(s5)
	sd t0, 560(s5)
	ld t0, 1464(s5)
	sd t0, 568(s5)
	addi a0, s5, 0
	call {vg_brainpoolp256r1_mul}
	addi s5, s3, 0
	addi t3, zero, 0
	ld t4, 1216(s5)
	or t3, t3, t4
	ld t4, 1224(s5)
	or t3, t3, t4
	ld t4, 1232(s5)
	or t3, t3, t4
	ld t4, 1240(s5)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	ld t0, 512(s5)
	ld t1, 160(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 512(s5)
	ld t0, 520(s5)
	ld t1, 168(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 520(s5)
	ld t0, 528(s5)
	ld t1, 176(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 528(s5)
	ld t0, 536(s5)
	ld t1, 184(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 536(s5)
	ld t0, 544(s5)
	ld t1, 224(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 544(s5)
	ld t0, 552(s5)
	ld t1, 232(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 552(s5)
	ld t0, 560(s5)
	ld t1, 240(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 560(s5)
	ld t0, 568(s5)
	ld t1, 248(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 568(s5)
	ld t0, 576(s5)
	ld t1, 160(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 576(s5)
	ld t0, 584(s5)
	ld t1, 168(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 584(s5)
	ld t0, 592(s5)
	ld t1, 176(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 592(s5)
	ld t0, 600(s5)
	ld t1, 184(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 600(s5)
	lui t0, 23845
	addiw t0, t0, -653
	slli t0, t0, 32
	lui t1, 789519
	addiw t1, t1, 879
	add t0, t0, t1
	sd t0, 1344(s5)
	lui t0, 44085
	addiw t0, t0, -1462
	slli t0, t0, 32
	lui t1, 836892
	addiw t1, t1, -167
	add t0, t0, t1
	sd t0, 1352(s5)
	lui t0, 412842
	addiw t0, t0, -1901
	slli t0, t0, 32
	lui t1, 360239
	addiw t1, t1, -1575
	add t0, t0, t1
	sd t0, 1360(s5)
	lui t0, 90959
	addiw t0, t0, 1398
	slli t0, t0, 32
	lui t1, 289341
	addiw t1, t1, -1730
	add t0, t0, t1
	sd t0, 1368(s5)
	ld t0, 512(s5)
	sd t0, 320(s5)
	ld t0, 520(s5)
	sd t0, 328(s5)
	ld t0, 528(s5)
	sd t0, 336(s5)
	ld t0, 536(s5)
	sd t0, 344(s5)
	ld t0, 544(s5)
	sd t0, 1280(s5)
	ld t0, 552(s5)
	sd t0, 1288(s5)
	ld t0, 560(s5)
	sd t0, 1296(s5)
	ld t0, 568(s5)
	sd t0, 1304(s5)
	ld t0, 576(s5)
	sd t0, 1440(s5)
	ld t0, 584(s5)
	sd t0, 1448(s5)
	ld t0, 592(s5)
	sd t0, 1456(s5)
	ld t0, 600(s5)
	sd t0, 1464(s5)
	ld t0, 1120(s5)
	sd t0, 1056(s5)
	ld t0, 1128(s5)
	sd t0, 1064(s5)
	ld t0, 1136(s5)
	sd t0, 1072(s5)
	ld t0, 1144(s5)
	sd t0, 1080(s5)
	addi a0, s5, 0
	call {vg_brainpoolp256r1_mul_g}
	addi s5, s3, 0
	addi t3, zero, 0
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
	ld t0, 512(s5)
	ld t1, 160(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 512(s5)
	ld t0, 520(s5)
	ld t1, 168(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 520(s5)
	ld t0, 528(s5)
	ld t1, 176(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 528(s5)
	ld t0, 536(s5)
	ld t1, 184(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 536(s5)
	ld t0, 544(s5)
	ld t1, 224(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 544(s5)
	ld t0, 552(s5)
	ld t1, 232(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 552(s5)
	ld t0, 560(s5)
	ld t1, 240(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 560(s5)
	ld t0, 568(s5)
	ld t1, 248(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 568(s5)
	ld t0, 576(s5)
	ld t1, 160(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 576(s5)
	ld t0, 584(s5)
	ld t1, 168(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 584(s5)
	ld t0, 592(s5)
	ld t1, 176(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 592(s5)
	ld t0, 600(s5)
	ld t1, 184(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 600(s5)
	lui t0, 23845
	addiw t0, t0, -653
	slli t0, t0, 32
	lui t1, 789519
	addiw t1, t1, 879
	add t0, t0, t1
	sd t0, 1344(s5)
	lui t0, 44085
	addiw t0, t0, -1462
	slli t0, t0, 32
	lui t1, 836892
	addiw t1, t1, -167
	add t0, t0, t1
	sd t0, 1352(s5)
	lui t0, 412842
	addiw t0, t0, -1901
	slli t0, t0, 32
	lui t1, 360239
	addiw t1, t1, -1575
	add t0, t0, t1
	sd t0, 1360(s5)
	lui t0, 90959
	addiw t0, t0, 1398
	slli t0, t0, 32
	lui t1, 289341
	addiw t1, t1, -1730
	add t0, t0, t1
	sd t0, 1368(s5)
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 512
	addi a3, zero, 320
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 544
	addi a3, zero, 1280
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 576
	addi a3, zero, 1440
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 320
	addi a3, zero, 1280
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 576
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 320
	addi a3, zero, 1440
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 544
	addi a3, zero, 576
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 1280
	addi a3, zero, 1440
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	ld t0, 704(s5)
	sd t0, 512(s5)
	ld t0, 712(s5)
	sd t0, 520(s5)
	ld t0, 720(s5)
	sd t0, 528(s5)
	ld t0, 728(s5)
	sd t0, 536(s5)
	ld t0, 736(s5)
	sd t0, 544(s5)
	ld t0, 744(s5)
	sd t0, 552(s5)
	ld t0, 752(s5)
	sd t0, 560(s5)
	ld t0, 760(s5)
	sd t0, 568(s5)
	ld t0, 768(s5)
	sd t0, 576(s5)
	ld t0, 776(s5)
	sd t0, 584(s5)
	ld t0, 784(s5)
	sd t0, 592(s5)
	ld t0, 792(s5)
	sd t0, 600(s5)
	call {vg_brainpoolp256r1_inv_mod_p}
	addi a0, s5, 0
	addi a1, zero, 608
	addi a2, zero, 512
	addi a3, zero, 992
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 640
	addi a2, zero, 608
	addi a3, zero, 192
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 672
	addi a2, zero, 640
	addi a3, zero, 160
	call {vg_brainpoolp256r1_add_mod_n}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 384
	addi a3, zero, 160
	call {vg_brainpoolp256r1_add_mod_n}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 672
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_n}
	addi t3, zero, 0
	ld t4, 576(s5)
	or t3, t3, t4
	ld t4, 584(s5)
	or t3, t3, t4
	ld t4, 592(s5)
	or t3, t3, t4
	ld t4, 600(s5)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	xori a7, a7, -1
	ld t0, 1472(s5)
	and t0, t0, a7
	sd t0, 1472(s5)
	addi t3, zero, 0
	ld t4, 736(s5)
	or t3, t3, t4
	ld t4, 744(s5)
	or t3, t3, t4
	ld t4, 752(s5)
	or t3, t3, t4
	ld t4, 760(s5)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	ld t0, 1472(s5)
	and t0, t0, a7
	sd t0, 1472(s5)
	ld a0, 1472(s5)
	andi a0, a0, 1
	ld ra, 24(s5)
	ld s2, 16(s5)
	ld s1, 8(s5)
	ld s3, 32(s5)
	ld s5, 0(s5)
	addi sp, sp, 80
	addi t0, zero, 0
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

vg_ecdsa_brainpoolp256r1_sign:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -512
	ld zero, 0(sp)
	addi t0, sp, 0
	sd ra, 0(t0)
	sd s5, 8(t0)
	sd s1, 16(t0)
	sd s2, 24(t0)
	sd s3, 32(t0)
	sd s4, 40(t0)
	sd s10, 48(t0)
	sd s6, 56(t0)
	sd s7, 64(t0)
	sd s8, 72(t0)
	sd s9, 80(t0)
	addi s1, t0, 0
	addi s2, a0, 0
	addi s3, a1, 0
	addi s4, a2, 0
	addi s5, a4, 0
	addi s6, a5, 0
	ld s7, 32(a5)
	ld s8, 40(a5)
	addi t0, zero, 0
	sd t0, 232(s1)
	sd t0, 240(s1)
	sd t0, 248(s1)
	sd t0, 256(s1)
	sd t0, 264(s1)
	sd t0, 272(s1)
	sd t0, 280(s1)
	sd t0, 288(s1)
	sd t0, 296(s1)
	addi t1, zero, 32
	sub t2, s7, t1
	srli t3, t2, 63
	addi t4, zero, 0
	sub t3, t4, t3
	and t2, t2, t3
	add a6, t1, t2
	addi a4, s4, 0
	addi a5, s1, 264
	sub a5, a5, a6
20:
	lbu t1, 0(a4)
	sb t1, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 20b
	lbu t0, 232(s1)
	slli t0, t0, 8
	lbu t1, 233(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 234(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 235(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 236(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 237(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 238(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 239(s1)
	or t0, t0, t1
	sd t0, 24(s5)
	lbu t0, 240(s1)
	slli t0, t0, 8
	lbu t1, 241(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 242(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 243(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 244(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 245(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 246(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 247(s1)
	or t0, t0, t1
	sd t0, 16(s5)
	lbu t0, 248(s1)
	slli t0, t0, 8
	lbu t1, 249(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 250(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 251(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 252(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 253(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 254(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 255(s1)
	or t0, t0, t1
	sd t0, 8(s5)
	lbu t0, 256(s1)
	slli t0, t0, 8
	lbu t1, 257(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 258(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 259(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 260(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 261(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 262(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 263(s1)
	or t0, t0, t1
	sd t0, 0(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 32(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 40(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 48(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 56(s5)
	addi a0, s5, 0
	addi a1, zero, 64
	addi a2, zero, 0
	addi a3, zero, 32
	call {vg_brainpoolp256r1_add_mod_n}
	addi a7, zero, -1
	ld t0, 88(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 304(s1)
	srli t1, t0, 48
	sb t1, 305(s1)
	srli t1, t0, 40
	sb t1, 306(s1)
	srli t1, t0, 32
	sb t1, 307(s1)
	srli t1, t0, 24
	sb t1, 308(s1)
	srli t1, t0, 16
	sb t1, 309(s1)
	srli t1, t0, 8
	sb t1, 310(s1)
	srli t1, t0, 0
	sb t1, 311(s1)
	ld t0, 80(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 312(s1)
	srli t1, t0, 48
	sb t1, 313(s1)
	srli t1, t0, 40
	sb t1, 314(s1)
	srli t1, t0, 32
	sb t1, 315(s1)
	srli t1, t0, 24
	sb t1, 316(s1)
	srli t1, t0, 16
	sb t1, 317(s1)
	srli t1, t0, 8
	sb t1, 318(s1)
	srli t1, t0, 0
	sb t1, 319(s1)
	ld t0, 72(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 320(s1)
	srli t1, t0, 48
	sb t1, 321(s1)
	srli t1, t0, 40
	sb t1, 322(s1)
	srli t1, t0, 32
	sb t1, 323(s1)
	srli t1, t0, 24
	sb t1, 324(s1)
	srli t1, t0, 16
	sb t1, 325(s1)
	srli t1, t0, 8
	sb t1, 326(s1)
	srli t1, t0, 0
	sb t1, 327(s1)
	ld t0, 64(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 328(s1)
	srli t1, t0, 48
	sb t1, 329(s1)
	srli t1, t0, 40
	sb t1, 330(s1)
	srli t1, t0, 32
	sb t1, 331(s1)
	srli t1, t0, 24
	sb t1, 332(s1)
	srli t1, t0, 16
	sb t1, 333(s1)
	srli t1, t0, 8
	sb t1, 334(s1)
	srli t1, t0, 0
	sb t1, 335(s1)
	addi t0, zero, 257
	slli t1, t0, 16
	or t0, t0, t1
	slli t1, t0, 32
	or t0, t0, t1
	addi t1, zero, 0
	sd t1, 96(s1)
	sd t0, 160(s1)
	sd t1, 104(s1)
	sd t0, 168(s1)
	sd t1, 112(s1)
	sd t0, 176(s1)
	sd t1, 120(s1)
	sd t0, 184(s1)
	sd t1, 128(s1)
	sd t0, 192(s1)
	sd t1, 136(s1)
	sd t0, 200(s1)
	sd t1, 144(s1)
	sd t0, 208(s1)
	sd t1, 152(s1)
	sd t0, 216(s1)
	add t0, s1, s7
	addi t1, zero, 0
	sb t1, 160(t0)
	addi a0, s5, 0
	addi a1, s5, 192
	addi a2, s1, 96
	addi a3, s7, 0
	ld t1, 0(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s8, 0
	addi a2, s1, 160
	addi a3, s7, 1
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	add a1, s8, s7
	addi a1, a1, 1
	addi a2, s3, 0
	addi a3, zero, 32
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	add a1, s8, s7
	addi a1, a1, 33
	addi a2, s1, 304
	addi a3, zero, 32
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	add a2, s8, s7
	addi a2, a2, 65
	addi a3, s1, 96
	ld t1, 16(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	addi a2, s1, 96
	addi a3, s7, 0
	ld t1, 0(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s8, 0
	addi a2, s1, 160
	addi a3, s7, 0
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	add a2, s8, s7
	addi a2, a2, 0
	addi a3, s1, 160
	ld t1, 16(s6)
	jalr ra, 0(t1)
	add t0, s1, s7
	addi t1, zero, 1
	sb t1, 160(t0)
	addi a0, s5, 0
	addi a1, s5, 192
	addi a2, s1, 96
	addi a3, s7, 0
	ld t1, 0(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s8, 0
	addi a2, s1, 160
	addi a3, s7, 1
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	add a1, s8, s7
	addi a1, a1, 1
	addi a2, s3, 0
	addi a3, zero, 32
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	add a1, s8, s7
	addi a1, a1, 33
	addi a2, s1, 304
	addi a3, zero, 32
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	add a2, s8, s7
	addi a2, a2, 65
	addi a3, s1, 96
	ld t1, 16(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	addi a2, s1, 96
	addi a3, s7, 0
	ld t1, 0(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s8, 0
	addi a2, s1, 160
	addi a3, s7, 0
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	add a2, s8, s7
	addi a2, a2, 0
	addi a3, s1, 160
	ld t1, 16(s6)
	jalr ra, 0(t1)
	addi s10, zero, 128
21:
	addi s9, zero, 0
22:
	addi a0, s5, 0
	addi a1, s5, 192
	addi a2, s1, 96
	addi a3, s7, 0
	ld t1, 0(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s8, 0
	addi a2, s1, 160
	addi a3, s7, 0
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	add a2, s8, s7
	addi a2, a2, 0
	addi a3, s1, 160
	ld t1, 16(s6)
	jalr ra, 0(t1)
	addi a4, s1, 160
	addi a5, s1, 368
	add a5, a5, s9
	addi a6, s7, 0
23:
	lbu t1, 0(a4)
	sb t1, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 23b
	add s9, s9, s7
	addi t0, zero, 32
	sltu t6, s9, t0
	bnez t6, 22b
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s1, 232
	addi a3, s1, 368
	addi a4, s5, 0
	call {vg_ecdsa_brainpoolp256r1_sign_k}
	addi s10, s10, -1
	andi t0, a0, 1
	addi t0, t0, -1
	and t6, t0, s10
	bnez t6, 24f
	addi t6, zero, 0
	j 25f
24:
	add t0, s1, s7
	addi t1, zero, 0
	sb t1, 160(t0)
	addi a0, s5, 0
	addi a1, s5, 192
	addi a2, s1, 96
	addi a3, s7, 0
	ld t1, 0(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s8, 0
	addi a2, s1, 160
	addi a3, s7, 1
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	add a2, s8, s7
	addi a2, a2, 1
	addi a3, s1, 96
	ld t1, 16(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	addi a2, s1, 96
	addi a3, s7, 0
	ld t1, 0(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s8, 0
	addi a2, s1, 160
	addi a3, s7, 0
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	add a2, s8, s7
	addi a2, a2, 0
	addi a3, s1, 160
	ld t1, 16(s6)
	jalr ra, 0(t1)
	addi t6, zero, 1
25:
	bnez t6, 21b
	addi t0, zero, 0
	sd t0, 96(s1)
	sd t0, 104(s1)
	sd t0, 112(s1)
	sd t0, 120(s1)
	sd t0, 128(s1)
	sd t0, 136(s1)
	sd t0, 144(s1)
	sd t0, 152(s1)
	sd t0, 160(s1)
	sd t0, 168(s1)
	sd t0, 176(s1)
	sd t0, 184(s1)
	sd t0, 192(s1)
	sd t0, 200(s1)
	sd t0, 208(s1)
	sd t0, 216(s1)
	sd t0, 224(s1)
	sd t0, 232(s1)
	sd t0, 240(s1)
	sd t0, 248(s1)
	sd t0, 256(s1)
	sd t0, 264(s1)
	sd t0, 272(s1)
	sd t0, 280(s1)
	sd t0, 288(s1)
	sd t0, 296(s1)
	sd t0, 304(s1)
	sd t0, 312(s1)
	sd t0, 320(s1)
	sd t0, 328(s1)
	sd t0, 336(s1)
	sd t0, 344(s1)
	sd t0, 352(s1)
	sd t0, 360(s1)
	sd t0, 368(s1)
	sd t0, 376(s1)
	sd t0, 384(s1)
	sd t0, 392(s1)
	sd t0, 400(s1)
	sd t0, 408(s1)
	sd t0, 416(s1)
	sd t0, 424(s1)
	sd t0, 432(s1)
	sd t0, 440(s1)
	sd t0, 448(s1)
	sd t0, 456(s1)
	sd t0, 464(s1)
	sd t0, 472(s1)
	sd t0, 480(s1)
	sd t0, 488(s1)
	sd t0, 496(s1)
	ld ra, 0(s1)
	ld s5, 8(s1)
	ld s2, 24(s1)
	ld s3, 32(s1)
	ld s4, 40(s1)
	ld s10, 48(s1)
	ld s6, 56(s1)
	ld s7, 64(s1)
	ld s8, 72(s1)
	ld s9, 80(s1)
	ld s1, 16(s1)
	addi sp, sp, 512
	addi t0, zero, 0
	addi sp, sp, -1024
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 16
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
	addi sp, sp, 1024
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
