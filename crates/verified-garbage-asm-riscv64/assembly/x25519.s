// The functions of `src/x25519.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_x25519_exchange:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	addi t0, sp, 0
	sd a0, 0(t0)
	call {vg_x25519}
	addi t0, sp, 0
	ld t0, 0(t0)
	addi t1, zero, 0
	lbu t2, 0(t0)
	or t1, t1, t2
	lbu t2, 1(t0)
	or t1, t1, t2
	lbu t2, 2(t0)
	or t1, t1, t2
	lbu t2, 3(t0)
	or t1, t1, t2
	lbu t2, 4(t0)
	or t1, t1, t2
	lbu t2, 5(t0)
	or t1, t1, t2
	lbu t2, 6(t0)
	or t1, t1, t2
	lbu t2, 7(t0)
	or t1, t1, t2
	lbu t2, 8(t0)
	or t1, t1, t2
	lbu t2, 9(t0)
	or t1, t1, t2
	lbu t2, 10(t0)
	or t1, t1, t2
	lbu t2, 11(t0)
	or t1, t1, t2
	lbu t2, 12(t0)
	or t1, t1, t2
	lbu t2, 13(t0)
	or t1, t1, t2
	lbu t2, 14(t0)
	or t1, t1, t2
	lbu t2, 15(t0)
	or t1, t1, t2
	lbu t2, 16(t0)
	or t1, t1, t2
	lbu t2, 17(t0)
	or t1, t1, t2
	lbu t2, 18(t0)
	or t1, t1, t2
	lbu t2, 19(t0)
	or t1, t1, t2
	lbu t2, 20(t0)
	or t1, t1, t2
	lbu t2, 21(t0)
	or t1, t1, t2
	lbu t2, 22(t0)
	or t1, t1, t2
	lbu t2, 23(t0)
	or t1, t1, t2
	lbu t2, 24(t0)
	or t1, t1, t2
	lbu t2, 25(t0)
	or t1, t1, t2
	lbu t2, 26(t0)
	or t1, t1, t2
	lbu t2, 27(t0)
	or t1, t1, t2
	lbu t2, 28(t0)
	or t1, t1, t2
	lbu t2, 29(t0)
	or t1, t1, t2
	lbu t2, 30(t0)
	or t1, t1, t2
	lbu t2, 31(t0)
	or t1, t1, t2
	addi t2, zero, 0
	sltu a0, t2, t1
	ld ra, 8(sp)
	addi sp, sp, 16
	addi t0, zero, 0
	addi sp, sp, -16
	addi t1, sp, 0
	sd t0, 0(t1)
	sd t0, 8(t1)
	addi sp, sp, 16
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
	.option pop

vg_x25519_base:
	.option push
	.option arch, +m, +c
	addi a3, a2, 0
	sd s0, 1024(a3)
	sd s1, 1032(a3)
	sd s2, 1040(a3)
	sd s3, 1048(a3)
	sd s5, 1056(a3)
	sd s6, 1064(a3)
	sd ra, 1072(a3)
	addi s3, a0, 0
	addi s0, a1, 0
	addi a4, zero, 0
	sw a4, 64(a3)
	sw a4, 68(a3)
	sw a4, 72(a3)
	sw a4, 76(a3)
	sw a4, 80(a3)
	sw a4, 84(a3)
	sw a4, 88(a3)
	sw a4, 92(a3)
	sw a4, 96(a3)
	sw a4, 100(a3)
	sw a4, 104(a3)
	sw a4, 108(a3)
	sw a4, 112(a3)
	sw a4, 116(a3)
	sw a4, 120(a3)
	sw a4, 124(a3)
	sw a4, 128(a3)
	sw a4, 132(a3)
	sw a4, 136(a3)
	sw a4, 140(a3)
	sw a4, 144(a3)
	sw a4, 148(a3)
	sw a4, 152(a3)
	sw a4, 156(a3)
	sw a4, 160(a3)
	sw a4, 164(a3)
	sw a4, 168(a3)
	sw a4, 172(a3)
	sw a4, 176(a3)
	sw a4, 180(a3)
	sw a4, 184(a3)
	sw a4, 188(a3)
	sw a4, 192(a3)
	sw a4, 196(a3)
	sw a4, 200(a3)
	sw a4, 204(a3)
	sw a4, 208(a3)
	sw a4, 212(a3)
	sw a4, 216(a3)
	sw a4, 220(a3)
	sw a4, 224(a3)
	sw a4, 228(a3)
	sw a4, 232(a3)
	sw a4, 236(a3)
	sw a4, 240(a3)
	sw a4, 244(a3)
	sw a4, 248(a3)
	sw a4, 252(a3)
	sw a4, 256(a3)
	sw a4, 260(a3)
	sw a4, 264(a3)
	sw a4, 268(a3)
	sw a4, 272(a3)
	sw a4, 276(a3)
	sw a4, 280(a3)
	sw a4, 284(a3)
	sw a4, 288(a3)
	sw a4, 292(a3)
	sw a4, 296(a3)
	sw a4, 300(a3)
	sw a4, 304(a3)
	sw a4, 308(a3)
	sw a4, 312(a3)
	sw a4, 316(a3)
	sw a4, 320(a3)
	sw a4, 324(a3)
	sw a4, 328(a3)
	sw a4, 332(a3)
	sw a4, 336(a3)
	sw a4, 340(a3)
	sw a4, 344(a3)
	sw a4, 348(a3)
	sw a4, 352(a3)
	sw a4, 356(a3)
	sw a4, 360(a3)
	sw a4, 364(a3)
	sw a4, 368(a3)
	sw a4, 372(a3)
	sw a4, 376(a3)
	sw a4, 380(a3)
	sw a4, 384(a3)
	sw a4, 388(a3)
	sw a4, 392(a3)
	sw a4, 396(a3)
	sw a4, 400(a3)
	sw a4, 404(a3)
	sw a4, 408(a3)
	sw a4, 412(a3)
	sw a4, 416(a3)
	sw a4, 420(a3)
	sw a4, 424(a3)
	sw a4, 428(a3)
	sw a4, 432(a3)
	sw a4, 436(a3)
	sw a4, 440(a3)
	sw a4, 444(a3)
	sw a4, 448(a3)
	sw a4, 452(a3)
	sw a4, 456(a3)
	sw a4, 460(a3)
	sw a4, 464(a3)
	sw a4, 468(a3)
	sw a4, 472(a3)
	sw a4, 476(a3)
	sw a4, 480(a3)
	sw a4, 484(a3)
	sw a4, 488(a3)
	sw a4, 492(a3)
	sw a4, 496(a3)
	sw a4, 500(a3)
	sw a4, 504(a3)
	sw a4, 508(a3)
	sw a4, 512(a3)
	sw a4, 516(a3)
	sw a4, 520(a3)
	sw a4, 524(a3)
	sw a4, 528(a3)
	sw a4, 532(a3)
	sw a4, 536(a3)
	sw a4, 540(a3)
	sw a4, 544(a3)
	sw a4, 548(a3)
	sw a4, 552(a3)
	sw a4, 556(a3)
	sw a4, 560(a3)
	sw a4, 564(a3)
	sw a4, 568(a3)
	sw a4, 572(a3)
	sw a4, 576(a3)
	sw a4, 580(a3)
	sw a4, 584(a3)
	sw a4, 588(a3)
	sw a4, 592(a3)
	sw a4, 596(a3)
	sw a4, 600(a3)
	sw a4, 604(a3)
	sw a4, 608(a3)
	sw a4, 612(a3)
	sw a4, 616(a3)
	sw a4, 620(a3)
	sw a4, 624(a3)
	sw a4, 628(a3)
	sw a4, 632(a3)
	sw a4, 636(a3)
	sw a4, 640(a3)
	sw a4, 644(a3)
	sw a4, 648(a3)
	sw a4, 652(a3)
	sw a4, 656(a3)
	sw a4, 660(a3)
	sw a4, 664(a3)
	sw a4, 668(a3)
	sw a4, 672(a3)
	sw a4, 676(a3)
	sw a4, 680(a3)
	sw a4, 684(a3)
	sw a4, 688(a3)
	sw a4, 692(a3)
	sw a4, 696(a3)
	sw a4, 700(a3)
	sw a4, 704(a3)
	sw a4, 708(a3)
	sw a4, 712(a3)
	sw a4, 716(a3)
	sw a4, 720(a3)
	sw a4, 724(a3)
	sw a4, 728(a3)
	sw a4, 732(a3)
	sw a4, 736(a3)
	sw a4, 740(a3)
	sw a4, 744(a3)
	sw a4, 748(a3)
	sw a4, 752(a3)
	sw a4, 756(a3)
	sw a4, 760(a3)
	sw a4, 764(a3)
	lbu a4, 0(s0)
	sb a4, 1152(a3)
	lbu a4, 1(s0)
	sb a4, 1153(a3)
	lbu a4, 2(s0)
	sb a4, 1154(a3)
	lbu a4, 3(s0)
	sb a4, 1155(a3)
	lbu a4, 4(s0)
	sb a4, 1156(a3)
	lbu a4, 5(s0)
	sb a4, 1157(a3)
	lbu a4, 6(s0)
	sb a4, 1158(a3)
	lbu a4, 7(s0)
	sb a4, 1159(a3)
	lbu a4, 8(s0)
	sb a4, 1160(a3)
	lbu a4, 9(s0)
	sb a4, 1161(a3)
	lbu a4, 10(s0)
	sb a4, 1162(a3)
	lbu a4, 11(s0)
	sb a4, 1163(a3)
	lbu a4, 12(s0)
	sb a4, 1164(a3)
	lbu a4, 13(s0)
	sb a4, 1165(a3)
	lbu a4, 14(s0)
	sb a4, 1166(a3)
	lbu a4, 15(s0)
	sb a4, 1167(a3)
	lbu a4, 16(s0)
	sb a4, 1168(a3)
	lbu a4, 17(s0)
	sb a4, 1169(a3)
	lbu a4, 18(s0)
	sb a4, 1170(a3)
	lbu a4, 19(s0)
	sb a4, 1171(a3)
	lbu a4, 20(s0)
	sb a4, 1172(a3)
	lbu a4, 21(s0)
	sb a4, 1173(a3)
	lbu a4, 22(s0)
	sb a4, 1174(a3)
	lbu a4, 23(s0)
	sb a4, 1175(a3)
	lbu a4, 24(s0)
	sb a4, 1176(a3)
	lbu a4, 25(s0)
	sb a4, 1177(a3)
	lbu a4, 26(s0)
	sb a4, 1178(a3)
	lbu a4, 27(s0)
	sb a4, 1179(a3)
	lbu a4, 28(s0)
	sb a4, 1180(a3)
	lbu a4, 29(s0)
	sb a4, 1181(a3)
	lbu a4, 30(s0)
	sb a4, 1182(a3)
	lbu a4, 31(s0)
	sb a4, 1183(a3)
	lbu a4, 1152(a3)
	andi a4, a4, 248
	sb a4, 1152(a3)
	lbu a4, 1183(a3)
	andi a4, a4, 127
	ori a4, a4, 64
	sb a4, 1183(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 736(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 740(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 744(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 748(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 752(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 756(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 760(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 764(a3)
	lui a4, 62499
	addiw a4, a4, -1498
	sw a4, 64(a3)
	lui a4, 444688
	addiw a4, a4, -541
	sw a4, 68(a3)
	lui a4, 1035774
	addiw a4, a4, 1433
	sw a4, 72(a3)
	lui a4, 616706
	addiw a4, a4, 1014
	sw a4, 76(a3)
	lui a4, 445162
	addiw a4, a4, 1643
	sw a4, 80(a3)
	lui a4, 664045
	addiw a4, a4, 18
	sw a4, 84(a3)
	lui a4, 782944
	addiw a4, a4, -1778
	sw a4, 88(a3)
	lui a4, 405544
	addiw a4, a4, 1466
	sw a4, 92(a3)
	lui a4, 406044
	addiw a4, a4, 1280
	sw a4, 96(a3)
	lui a4, 820154
	addiw a4, a4, 74
	sw a4, 100(a3)
	lui a4, 1018994
	addiw a4, a4, -64
	sw a4, 104(a3)
	lui a4, 643895
	addiw a4, a4, -1201
	sw a4, 108(a3)
	lui a4, 911710
	addiw a4, a4, 1266
	sw a4, 112(a3)
	lui a4, 878035
	addiw a4, a4, 241
	sw a4, 116(a3)
	lui a4, 580174
	addiw a4, a4, 327
	sw a4, 120(a3)
	lui a4, 424941
	addiw a4, a4, 1156
	sw a4, 124(a3)
	lui a4, 0
	addiw a4, a4, 1
	sw a4, 128(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 132(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 136(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 140(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 144(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 148(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 152(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 156(a3)
	lui a4, 65124
	addiw a4, a4, -1087
	sw a4, 160(a3)
	lui a4, 432276
	addiw a4, a4, -745
	sw a4, 164(a3)
	lui a4, 63786
	addiw a4, a4, -1167
	sw a4, 168(a3)
	lui a4, 22955
	addiw a4, a4, -1010
	sw a4, 172(a3)
	lui a4, 30030
	addiw a4, a4, 652
	sw a4, 176(a3)
	lui a4, 224250
	addiw a4, a4, -1317
	sw a4, 180(a3)
	lui a4, 197398
	addiw a4, a4, 1497
	sw a4, 184(a3)
	lui a4, 276587
	addiw a4, a4, 1239
	sw a4, 188(a3)
	lui a4, 844961
	addiw a4, a4, 626
	sw a4, 608(a3)
	lui a4, 424198
	addiw a4, a4, 1693
	sw a4, 612(a3)
	lui a4, 59069
	addiw a4, a4, 849
	sw a4, 616(a3)
	lui a4, 1014361
	addiw a4, a4, 1772
	sw a4, 620(a3)
	lui a4, 15569
	addiw a4, a4, 1899
	sw a4, 624(a3)
	lui a4, 647252
	addiw a4, a4, -465
	sw a4, 628(a3)
	lui a4, 440783
	addiw a4, a4, -866
	sw a4, 632(a3)
	lui a4, 187311
	addiw a4, a4, -558
	sw a4, 636(a3)
	lui a4, 430543
	addiw a4, a4, 721
	sw a4, 640(a3)
	lui a4, 960543
	addiw a4, a4, 1324
	sw a4, 644(a3)
	lui a4, 552928
	addiw a4, a4, 1956
	sw a4, 648(a3)
	lui a4, 24756
	addiw a4, a4, -132
	sw a4, 652(a3)
	lui a4, 542833
	addiw a4, a4, -908
	sw a4, 656(a3)
	lui a4, 681624
	addiw a4, a4, -1348
	sw a4, 660(a3)
	lui a4, 591153
	addiw a4, a4, -951
	sw a4, 664(a3)
	lui a4, 238627
	addiw a4, a4, 734
	sw a4, 668(a3)
	lui a4, 0
	addiw a4, a4, 1
	sw a4, 672(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 676(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 680(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 684(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 688(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 692(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 696(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 700(a3)
	lui a4, 923899
	addiw a4, a4, 1522
	sw a4, 704(a3)
	lui a4, 743251
	addiw a4, a4, -1902
	sw a4, 708(a3)
	lui a4, 275276
	addiw a4, a4, -1596
	sw a4, 712(a3)
	lui a4, 511916
	addiw a4, a4, 1141
	sw a4, 716(a3)
	lui a4, 265212
	addiw a4, a4, 1109
	sw a4, 720(a3)
	lui a4, 201839
	addiw a4, a4, -1479
	sw a4, 724(a3)
	lui a4, 496545
	addiw a4, a4, 1043
	sw a4, 728(a3)
	lui a4, 343883
	addiw a4, a4, 762
	sw a4, 732(a3)
	addi a4, zero, 0
	sb a4, 1184(a3)
	lbu a4, 1183(a3)
	srli a4, a4, 7
	addi t0, zero, 0
	sub t0, t0, a4
	ld a2, 64(a3)
	ld a4, 608(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sd a2, 64(a3)
	sd a4, 608(a3)
	ld a2, 72(a3)
	ld a4, 616(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sd a2, 72(a3)
	sd a4, 616(a3)
	ld a2, 80(a3)
	ld a4, 624(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sd a2, 80(a3)
	sd a4, 624(a3)
	ld a2, 88(a3)
	ld a4, 632(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sd a2, 88(a3)
	sd a4, 632(a3)
	ld a2, 96(a3)
	ld a4, 640(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sd a2, 96(a3)
	sd a4, 640(a3)
	ld a2, 104(a3)
	ld a4, 648(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sd a2, 104(a3)
	sd a4, 648(a3)
	ld a2, 112(a3)
	ld a4, 656(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sd a2, 112(a3)
	sd a4, 656(a3)
	ld a2, 120(a3)
	ld a4, 664(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sd a2, 120(a3)
	sd a4, 664(a3)
	ld a2, 128(a3)
	ld a4, 672(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sd a2, 128(a3)
	sd a4, 672(a3)
	ld a2, 136(a3)
	ld a4, 680(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sd a2, 136(a3)
	sd a4, 680(a3)
	ld a2, 144(a3)
	ld a4, 688(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sd a2, 144(a3)
	sd a4, 688(a3)
	ld a2, 152(a3)
	ld a4, 696(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sd a2, 152(a3)
	sd a4, 696(a3)
	ld a2, 160(a3)
	ld a4, 704(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sd a2, 160(a3)
	sd a4, 704(a3)
	ld a2, 168(a3)
	ld a4, 712(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sd a2, 168(a3)
	sd a4, 712(a3)
	ld a2, 176(a3)
	ld a4, 720(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sd a2, 176(a3)
	sd a4, 720(a3)
	ld a2, 184(a3)
	ld a4, 728(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sd a2, 184(a3)
	sd a4, 728(a3)
	addi s1, zero, 5
	lla s2, {VG_ED25519_COMB}
	addi s6, zero, 255
20:
21:
	srli a1, s1, 3
	add a1, a3, a1
	lbu a2, 1152(a1)
	lbu a5, 1153(a1)
	slli a5, a5, 8
	or a2, a2, a5
	andi t0, s1, 7
	srl a4, a2, t0
	andi a4, a4, 31
	addi a0, zero, 0
	addi a4, a4, -16
	srli a5, a4, 63
	sub a5, a0, a5
	sd a5, 56(a3)
	xor a4, a4, a5
	sub a4, a4, a5
	addi t6, a4, -1
	srli t6, t6, 63
	addi a0, t6, 0
	addi a1, zero, 0
	addi a2, zero, 0
	addi a5, zero, 0
	addi a6, t6, 0
	addi a7, zero, 0
	addi t0, zero, 0
	addi t1, zero, 0
	addi t2, zero, 0
	addi t3, zero, 0
	addi t4, zero, 0
	addi t5, zero, 0
	xori t6, a4, 1
	addi t6, t6, -1
	srai t6, t6, 63
	ld s5, 0(s2)
	and s5, s5, t6
	or a0, a0, s5
	ld s5, 8(s2)
	and s5, s5, t6
	or a1, a1, s5
	ld s5, 16(s2)
	and s5, s5, t6
	or a2, a2, s5
	ld s5, 24(s2)
	and s5, s5, t6
	or a5, a5, s5
	ld s5, 32(s2)
	and s5, s5, t6
	or a6, a6, s5
	ld s5, 40(s2)
	and s5, s5, t6
	or a7, a7, s5
	ld s5, 48(s2)
	and s5, s5, t6
	or t0, t0, s5
	ld s5, 56(s2)
	and s5, s5, t6
	or t1, t1, s5
	ld s5, 64(s2)
	and s5, s5, t6
	or t2, t2, s5
	ld s5, 72(s2)
	and s5, s5, t6
	or t3, t3, s5
	ld s5, 80(s2)
	and s5, s5, t6
	or t4, t4, s5
	ld s5, 88(s2)
	and s5, s5, t6
	or t5, t5, s5
	xori t6, a4, 2
	addi t6, t6, -1
	srai t6, t6, 63
	ld s5, 96(s2)
	and s5, s5, t6
	or a0, a0, s5
	ld s5, 104(s2)
	and s5, s5, t6
	or a1, a1, s5
	ld s5, 112(s2)
	and s5, s5, t6
	or a2, a2, s5
	ld s5, 120(s2)
	and s5, s5, t6
	or a5, a5, s5
	ld s5, 128(s2)
	and s5, s5, t6
	or a6, a6, s5
	ld s5, 136(s2)
	and s5, s5, t6
	or a7, a7, s5
	ld s5, 144(s2)
	and s5, s5, t6
	or t0, t0, s5
	ld s5, 152(s2)
	and s5, s5, t6
	or t1, t1, s5
	ld s5, 160(s2)
	and s5, s5, t6
	or t2, t2, s5
	ld s5, 168(s2)
	and s5, s5, t6
	or t3, t3, s5
	ld s5, 176(s2)
	and s5, s5, t6
	or t4, t4, s5
	ld s5, 184(s2)
	and s5, s5, t6
	or t5, t5, s5
	xori t6, a4, 3
	addi t6, t6, -1
	srai t6, t6, 63
	ld s5, 192(s2)
	and s5, s5, t6
	or a0, a0, s5
	ld s5, 200(s2)
	and s5, s5, t6
	or a1, a1, s5
	ld s5, 208(s2)
	and s5, s5, t6
	or a2, a2, s5
	ld s5, 216(s2)
	and s5, s5, t6
	or a5, a5, s5
	ld s5, 224(s2)
	and s5, s5, t6
	or a6, a6, s5
	ld s5, 232(s2)
	and s5, s5, t6
	or a7, a7, s5
	ld s5, 240(s2)
	and s5, s5, t6
	or t0, t0, s5
	ld s5, 248(s2)
	and s5, s5, t6
	or t1, t1, s5
	ld s5, 256(s2)
	and s5, s5, t6
	or t2, t2, s5
	ld s5, 264(s2)
	and s5, s5, t6
	or t3, t3, s5
	ld s5, 272(s2)
	and s5, s5, t6
	or t4, t4, s5
	ld s5, 280(s2)
	and s5, s5, t6
	or t5, t5, s5
	xori t6, a4, 4
	addi t6, t6, -1
	srai t6, t6, 63
	ld s5, 288(s2)
	and s5, s5, t6
	or a0, a0, s5
	ld s5, 296(s2)
	and s5, s5, t6
	or a1, a1, s5
	ld s5, 304(s2)
	and s5, s5, t6
	or a2, a2, s5
	ld s5, 312(s2)
	and s5, s5, t6
	or a5, a5, s5
	ld s5, 320(s2)
	and s5, s5, t6
	or a6, a6, s5
	ld s5, 328(s2)
	and s5, s5, t6
	or a7, a7, s5
	ld s5, 336(s2)
	and s5, s5, t6
	or t0, t0, s5
	ld s5, 344(s2)
	and s5, s5, t6
	or t1, t1, s5
	ld s5, 352(s2)
	and s5, s5, t6
	or t2, t2, s5
	ld s5, 360(s2)
	and s5, s5, t6
	or t3, t3, s5
	ld s5, 368(s2)
	and s5, s5, t6
	or t4, t4, s5
	ld s5, 376(s2)
	and s5, s5, t6
	or t5, t5, s5
	xori t6, a4, 5
	addi t6, t6, -1
	srai t6, t6, 63
	ld s5, 384(s2)
	and s5, s5, t6
	or a0, a0, s5
	ld s5, 392(s2)
	and s5, s5, t6
	or a1, a1, s5
	ld s5, 400(s2)
	and s5, s5, t6
	or a2, a2, s5
	ld s5, 408(s2)
	and s5, s5, t6
	or a5, a5, s5
	ld s5, 416(s2)
	and s5, s5, t6
	or a6, a6, s5
	ld s5, 424(s2)
	and s5, s5, t6
	or a7, a7, s5
	ld s5, 432(s2)
	and s5, s5, t6
	or t0, t0, s5
	ld s5, 440(s2)
	and s5, s5, t6
	or t1, t1, s5
	ld s5, 448(s2)
	and s5, s5, t6
	or t2, t2, s5
	ld s5, 456(s2)
	and s5, s5, t6
	or t3, t3, s5
	ld s5, 464(s2)
	and s5, s5, t6
	or t4, t4, s5
	ld s5, 472(s2)
	and s5, s5, t6
	or t5, t5, s5
	xori t6, a4, 6
	addi t6, t6, -1
	srai t6, t6, 63
	ld s5, 480(s2)
	and s5, s5, t6
	or a0, a0, s5
	ld s5, 488(s2)
	and s5, s5, t6
	or a1, a1, s5
	ld s5, 496(s2)
	and s5, s5, t6
	or a2, a2, s5
	ld s5, 504(s2)
	and s5, s5, t6
	or a5, a5, s5
	ld s5, 512(s2)
	and s5, s5, t6
	or a6, a6, s5
	ld s5, 520(s2)
	and s5, s5, t6
	or a7, a7, s5
	ld s5, 528(s2)
	and s5, s5, t6
	or t0, t0, s5
	ld s5, 536(s2)
	and s5, s5, t6
	or t1, t1, s5
	ld s5, 544(s2)
	and s5, s5, t6
	or t2, t2, s5
	ld s5, 552(s2)
	and s5, s5, t6
	or t3, t3, s5
	ld s5, 560(s2)
	and s5, s5, t6
	or t4, t4, s5
	ld s5, 568(s2)
	and s5, s5, t6
	or t5, t5, s5
	xori t6, a4, 7
	addi t6, t6, -1
	srai t6, t6, 63
	ld s5, 576(s2)
	and s5, s5, t6
	or a0, a0, s5
	ld s5, 584(s2)
	and s5, s5, t6
	or a1, a1, s5
	ld s5, 592(s2)
	and s5, s5, t6
	or a2, a2, s5
	ld s5, 600(s2)
	and s5, s5, t6
	or a5, a5, s5
	ld s5, 608(s2)
	and s5, s5, t6
	or a6, a6, s5
	ld s5, 616(s2)
	and s5, s5, t6
	or a7, a7, s5
	ld s5, 624(s2)
	and s5, s5, t6
	or t0, t0, s5
	ld s5, 632(s2)
	and s5, s5, t6
	or t1, t1, s5
	ld s5, 640(s2)
	and s5, s5, t6
	or t2, t2, s5
	ld s5, 648(s2)
	and s5, s5, t6
	or t3, t3, s5
	ld s5, 656(s2)
	and s5, s5, t6
	or t4, t4, s5
	ld s5, 664(s2)
	and s5, s5, t6
	or t5, t5, s5
	xori t6, a4, 8
	addi t6, t6, -1
	srai t6, t6, 63
	ld s5, 672(s2)
	and s5, s5, t6
	or a0, a0, s5
	ld s5, 680(s2)
	and s5, s5, t6
	or a1, a1, s5
	ld s5, 688(s2)
	and s5, s5, t6
	or a2, a2, s5
	ld s5, 696(s2)
	and s5, s5, t6
	or a5, a5, s5
	ld s5, 704(s2)
	and s5, s5, t6
	or a6, a6, s5
	ld s5, 712(s2)
	and s5, s5, t6
	or a7, a7, s5
	ld s5, 720(s2)
	and s5, s5, t6
	or t0, t0, s5
	ld s5, 728(s2)
	and s5, s5, t6
	or t1, t1, s5
	ld s5, 736(s2)
	and s5, s5, t6
	or t2, t2, s5
	ld s5, 744(s2)
	and s5, s5, t6
	or t3, t3, s5
	ld s5, 752(s2)
	and s5, s5, t6
	or t4, t4, s5
	ld s5, 760(s2)
	and s5, s5, t6
	or t5, t5, s5
	xori t6, a4, 9
	addi t6, t6, -1
	srai t6, t6, 63
	ld s5, 768(s2)
	and s5, s5, t6
	or a0, a0, s5
	ld s5, 776(s2)
	and s5, s5, t6
	or a1, a1, s5
	ld s5, 784(s2)
	and s5, s5, t6
	or a2, a2, s5
	ld s5, 792(s2)
	and s5, s5, t6
	or a5, a5, s5
	ld s5, 800(s2)
	and s5, s5, t6
	or a6, a6, s5
	ld s5, 808(s2)
	and s5, s5, t6
	or a7, a7, s5
	ld s5, 816(s2)
	and s5, s5, t6
	or t0, t0, s5
	ld s5, 824(s2)
	and s5, s5, t6
	or t1, t1, s5
	ld s5, 832(s2)
	and s5, s5, t6
	or t2, t2, s5
	ld s5, 840(s2)
	and s5, s5, t6
	or t3, t3, s5
	ld s5, 848(s2)
	and s5, s5, t6
	or t4, t4, s5
	ld s5, 856(s2)
	and s5, s5, t6
	or t5, t5, s5
	xori t6, a4, 10
	addi t6, t6, -1
	srai t6, t6, 63
	ld s5, 864(s2)
	and s5, s5, t6
	or a0, a0, s5
	ld s5, 872(s2)
	and s5, s5, t6
	or a1, a1, s5
	ld s5, 880(s2)
	and s5, s5, t6
	or a2, a2, s5
	ld s5, 888(s2)
	and s5, s5, t6
	or a5, a5, s5
	ld s5, 896(s2)
	and s5, s5, t6
	or a6, a6, s5
	ld s5, 904(s2)
	and s5, s5, t6
	or a7, a7, s5
	ld s5, 912(s2)
	and s5, s5, t6
	or t0, t0, s5
	ld s5, 920(s2)
	and s5, s5, t6
	or t1, t1, s5
	ld s5, 928(s2)
	and s5, s5, t6
	or t2, t2, s5
	ld s5, 936(s2)
	and s5, s5, t6
	or t3, t3, s5
	ld s5, 944(s2)
	and s5, s5, t6
	or t4, t4, s5
	ld s5, 952(s2)
	and s5, s5, t6
	or t5, t5, s5
	xori t6, a4, 11
	addi t6, t6, -1
	srai t6, t6, 63
	ld s5, 960(s2)
	and s5, s5, t6
	or a0, a0, s5
	ld s5, 968(s2)
	and s5, s5, t6
	or a1, a1, s5
	ld s5, 976(s2)
	and s5, s5, t6
	or a2, a2, s5
	ld s5, 984(s2)
	and s5, s5, t6
	or a5, a5, s5
	ld s5, 992(s2)
	and s5, s5, t6
	or a6, a6, s5
	ld s5, 1000(s2)
	and s5, s5, t6
	or a7, a7, s5
	ld s5, 1008(s2)
	and s5, s5, t6
	or t0, t0, s5
	ld s5, 1016(s2)
	and s5, s5, t6
	or t1, t1, s5
	ld s5, 1024(s2)
	and s5, s5, t6
	or t2, t2, s5
	ld s5, 1032(s2)
	and s5, s5, t6
	or t3, t3, s5
	ld s5, 1040(s2)
	and s5, s5, t6
	or t4, t4, s5
	ld s5, 1048(s2)
	and s5, s5, t6
	or t5, t5, s5
	xori t6, a4, 12
	addi t6, t6, -1
	srai t6, t6, 63
	ld s5, 1056(s2)
	and s5, s5, t6
	or a0, a0, s5
	ld s5, 1064(s2)
	and s5, s5, t6
	or a1, a1, s5
	ld s5, 1072(s2)
	and s5, s5, t6
	or a2, a2, s5
	ld s5, 1080(s2)
	and s5, s5, t6
	or a5, a5, s5
	ld s5, 1088(s2)
	and s5, s5, t6
	or a6, a6, s5
	ld s5, 1096(s2)
	and s5, s5, t6
	or a7, a7, s5
	ld s5, 1104(s2)
	and s5, s5, t6
	or t0, t0, s5
	ld s5, 1112(s2)
	and s5, s5, t6
	or t1, t1, s5
	ld s5, 1120(s2)
	and s5, s5, t6
	or t2, t2, s5
	ld s5, 1128(s2)
	and s5, s5, t6
	or t3, t3, s5
	ld s5, 1136(s2)
	and s5, s5, t6
	or t4, t4, s5
	ld s5, 1144(s2)
	and s5, s5, t6
	or t5, t5, s5
	xori t6, a4, 13
	addi t6, t6, -1
	srai t6, t6, 63
	ld s5, 1152(s2)
	and s5, s5, t6
	or a0, a0, s5
	ld s5, 1160(s2)
	and s5, s5, t6
	or a1, a1, s5
	ld s5, 1168(s2)
	and s5, s5, t6
	or a2, a2, s5
	ld s5, 1176(s2)
	and s5, s5, t6
	or a5, a5, s5
	ld s5, 1184(s2)
	and s5, s5, t6
	or a6, a6, s5
	ld s5, 1192(s2)
	and s5, s5, t6
	or a7, a7, s5
	ld s5, 1200(s2)
	and s5, s5, t6
	or t0, t0, s5
	ld s5, 1208(s2)
	and s5, s5, t6
	or t1, t1, s5
	ld s5, 1216(s2)
	and s5, s5, t6
	or t2, t2, s5
	ld s5, 1224(s2)
	and s5, s5, t6
	or t3, t3, s5
	ld s5, 1232(s2)
	and s5, s5, t6
	or t4, t4, s5
	ld s5, 1240(s2)
	and s5, s5, t6
	or t5, t5, s5
	xori t6, a4, 14
	addi t6, t6, -1
	srai t6, t6, 63
	ld s5, 1248(s2)
	and s5, s5, t6
	or a0, a0, s5
	ld s5, 1256(s2)
	and s5, s5, t6
	or a1, a1, s5
	ld s5, 1264(s2)
	and s5, s5, t6
	or a2, a2, s5
	ld s5, 1272(s2)
	and s5, s5, t6
	or a5, a5, s5
	ld s5, 1280(s2)
	and s5, s5, t6
	or a6, a6, s5
	ld s5, 1288(s2)
	and s5, s5, t6
	or a7, a7, s5
	ld s5, 1296(s2)
	and s5, s5, t6
	or t0, t0, s5
	ld s5, 1304(s2)
	and s5, s5, t6
	or t1, t1, s5
	ld s5, 1312(s2)
	and s5, s5, t6
	or t2, t2, s5
	ld s5, 1320(s2)
	and s5, s5, t6
	or t3, t3, s5
	ld s5, 1328(s2)
	and s5, s5, t6
	or t4, t4, s5
	ld s5, 1336(s2)
	and s5, s5, t6
	or t5, t5, s5
	xori t6, a4, 15
	addi t6, t6, -1
	srai t6, t6, 63
	ld s5, 1344(s2)
	and s5, s5, t6
	or a0, a0, s5
	ld s5, 1352(s2)
	and s5, s5, t6
	or a1, a1, s5
	ld s5, 1360(s2)
	and s5, s5, t6
	or a2, a2, s5
	ld s5, 1368(s2)
	and s5, s5, t6
	or a5, a5, s5
	ld s5, 1376(s2)
	and s5, s5, t6
	or a6, a6, s5
	ld s5, 1384(s2)
	and s5, s5, t6
	or a7, a7, s5
	ld s5, 1392(s2)
	and s5, s5, t6
	or t0, t0, s5
	ld s5, 1400(s2)
	and s5, s5, t6
	or t1, t1, s5
	ld s5, 1408(s2)
	and s5, s5, t6
	or t2, t2, s5
	ld s5, 1416(s2)
	and s5, s5, t6
	or t3, t3, s5
	ld s5, 1424(s2)
	and s5, s5, t6
	or t4, t4, s5
	ld s5, 1432(s2)
	and s5, s5, t6
	or t5, t5, s5
	xori t6, a4, 16
	addi t6, t6, -1
	srai t6, t6, 63
	ld s5, 1440(s2)
	and s5, s5, t6
	or a0, a0, s5
	ld s5, 1448(s2)
	and s5, s5, t6
	or a1, a1, s5
	ld s5, 1456(s2)
	and s5, s5, t6
	or a2, a2, s5
	ld s5, 1464(s2)
	and s5, s5, t6
	or a5, a5, s5
	ld s5, 1472(s2)
	and s5, s5, t6
	or a6, a6, s5
	ld s5, 1480(s2)
	and s5, s5, t6
	or a7, a7, s5
	ld s5, 1488(s2)
	and s5, s5, t6
	or t0, t0, s5
	ld s5, 1496(s2)
	and s5, s5, t6
	or t1, t1, s5
	ld s5, 1504(s2)
	and s5, s5, t6
	or t2, t2, s5
	ld s5, 1512(s2)
	and s5, s5, t6
	or t3, t3, s5
	ld s5, 1520(s2)
	and s5, s5, t6
	or t4, t4, s5
	ld s5, 1528(s2)
	and s5, s5, t6
	or t5, t5, s5
	sd a0, 192(a3)
	sd a1, 200(a3)
	sd a2, 208(a3)
	sd a5, 216(a3)
	sd a6, 224(a3)
	sd a7, 232(a3)
	sd t0, 240(a3)
	sd t1, 248(a3)
	sd t2, 256(a3)
	sd t3, 264(a3)
	sd t4, 272(a3)
	sd t5, 280(a3)
	ld t3, 736(a3)
	ld a7, 256(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 744(a3)
	ld a7, 264(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 752(a3)
	ld a7, 272(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 760(a3)
	ld a7, 280(a3)
	sltu a6, t6, a7
	sub t6, t6, a7
	sltu a7, t6, a5
	sub t6, t6, a5
	add a5, a6, a7
	addi a4, zero, 38
	mul a7, a5, a4
	sltu t0, t3, a7
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	sub t6, t6, t0
	mul a7, a5, a4
	sltu t0, t3, a7
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	sub t6, t6, t0
	sd t3, 288(a3)
	sd t4, 296(a3)
	sd t5, 304(a3)
	sd t6, 312(a3)
	ld t0, 56(a3)
	lwu a2, 192(a3)
	lwu a4, 224(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 192(a3)
	sw a4, 224(a3)
	lwu a2, 196(a3)
	lwu a4, 228(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 196(a3)
	sw a4, 228(a3)
	lwu a2, 200(a3)
	lwu a4, 232(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 200(a3)
	sw a4, 232(a3)
	lwu a2, 204(a3)
	lwu a4, 236(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 204(a3)
	sw a4, 236(a3)
	lwu a2, 208(a3)
	lwu a4, 240(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 208(a3)
	sw a4, 240(a3)
	lwu a2, 212(a3)
	lwu a4, 244(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 212(a3)
	sw a4, 244(a3)
	lwu a2, 216(a3)
	lwu a4, 248(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 216(a3)
	sw a4, 248(a3)
	lwu a2, 220(a3)
	lwu a4, 252(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 220(a3)
	sw a4, 252(a3)
	lwu a2, 256(a3)
	lwu a4, 288(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 256(a3)
	sw a4, 288(a3)
	lwu a2, 260(a3)
	lwu a4, 292(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 260(a3)
	sw a4, 292(a3)
	lwu a2, 264(a3)
	lwu a4, 296(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 264(a3)
	sw a4, 296(a3)
	lwu a2, 268(a3)
	lwu a4, 300(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 268(a3)
	sw a4, 300(a3)
	lwu a2, 272(a3)
	lwu a4, 304(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 272(a3)
	sw a4, 304(a3)
	lwu a2, 276(a3)
	lwu a4, 308(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 276(a3)
	sw a4, 308(a3)
	lwu a2, 280(a3)
	lwu a4, 312(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 280(a3)
	sw a4, 312(a3)
	lwu a2, 284(a3)
	lwu a4, 316(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 284(a3)
	sw a4, 316(a3)
	ld t3, 96(a3)
	ld a7, 64(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 104(a3)
	ld a7, 72(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 112(a3)
	ld a7, 80(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 120(a3)
	ld a7, 88(a3)
	sltu a6, t6, a7
	sub t6, t6, a7
	sltu a7, t6, a5
	sub t6, t6, a5
	add a5, a6, a7
	addi a4, zero, 38
	mul a7, a5, a4
	sltu t0, t3, a7
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	sub t6, t6, t0
	mul a7, a5, a4
	sltu t0, t3, a7
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	sub t6, t6, t0
	sd t3, 320(a3)
	sd t4, 328(a3)
	sd t5, 336(a3)
	sd t6, 344(a3)
	ld t3, 192(a3)
	ld t4, 200(a3)
	ld t5, 208(a3)
	ld t6, 216(a3)
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	ld t0, 320(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 864(a3)
	addi a4, zero, 0
	ld t0, 328(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 320(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 872(a3)
	addi a5, zero, 0
	ld t0, 336(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 328(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 320(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 880(a3)
	addi a6, zero, 0
	ld t0, 344(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 336(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 328(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 320(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 888(a3)
	addi a4, zero, 0
	ld t0, 344(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 336(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 328(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 896(a3)
	addi a5, zero, 0
	ld t0, 344(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 336(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 904(a3)
	addi a6, zero, 0
	ld t0, 344(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 912(a3)
	addi a4, zero, 0
	sd a5, 920(a3)
	addi a5, zero, 0
	addi a4, zero, 38
	ld t3, 864(a3)
	ld a7, 896(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t3, t3, t0
	sltu a5, t3, t0
	ld t4, 872(a3)
	ld a7, 904(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t4, t4, t0
	sltu a6, t4, t0
	add t4, t4, a1
	sltu a7, t4, a1
	add a6, a6, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	ld t5, 880(a3)
	ld a7, 912(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t5, t5, t0
	sltu a5, t5, t0
	add t5, t5, a2
	sltu a7, t5, a2
	add a5, a5, a7
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	ld t6, 888(a3)
	ld a7, 920(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t6, t6, t0
	sltu a6, t6, t0
	add t6, t6, a1
	sltu a7, t6, a1
	add a6, a6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	add a5, a2, a6
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 320(a3)
	sd t4, 328(a3)
	sd t5, 336(a3)
	sd t6, 344(a3)
	ld t3, 96(a3)
	ld a7, 64(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 104(a3)
	ld a7, 72(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	ld t5, 112(a3)
	ld a7, 80(a3)
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 120(a3)
	ld a7, 88(a3)
	add t6, t6, a7
	sltu a6, t6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a5, a6, a7
	addi a4, zero, 38
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 352(a3)
	sd t4, 360(a3)
	sd t5, 368(a3)
	sd t6, 376(a3)
	ld t3, 224(a3)
	ld t4, 232(a3)
	ld t5, 240(a3)
	ld t6, 248(a3)
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	ld t0, 352(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 864(a3)
	addi a4, zero, 0
	ld t0, 360(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 352(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 872(a3)
	addi a5, zero, 0
	ld t0, 368(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 360(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 352(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 880(a3)
	addi a6, zero, 0
	ld t0, 376(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 368(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 360(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 352(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 888(a3)
	addi a4, zero, 0
	ld t0, 376(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 368(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 360(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 896(a3)
	addi a5, zero, 0
	ld t0, 376(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 368(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 904(a3)
	addi a6, zero, 0
	ld t0, 376(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 912(a3)
	addi a4, zero, 0
	sd a5, 920(a3)
	addi a5, zero, 0
	addi a4, zero, 38
	ld t3, 864(a3)
	ld a7, 896(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t3, t3, t0
	sltu a5, t3, t0
	ld t4, 872(a3)
	ld a7, 904(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t4, t4, t0
	sltu a6, t4, t0
	add t4, t4, a1
	sltu a7, t4, a1
	add a6, a6, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	ld t5, 880(a3)
	ld a7, 912(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t5, t5, t0
	sltu a5, t5, t0
	add t5, t5, a2
	sltu a7, t5, a2
	add a5, a5, a7
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	ld t6, 888(a3)
	ld a7, 920(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t6, t6, t0
	sltu a6, t6, t0
	add t6, t6, a1
	sltu a7, t6, a1
	add a6, a6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	add a5, a2, a6
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 352(a3)
	sd t4, 360(a3)
	sd t5, 368(a3)
	sd t6, 376(a3)
	ld t3, 256(a3)
	ld t4, 264(a3)
	ld t5, 272(a3)
	ld t6, 280(a3)
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	ld t0, 160(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 864(a3)
	addi a4, zero, 0
	ld t0, 168(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 160(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 872(a3)
	addi a5, zero, 0
	ld t0, 176(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 168(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 160(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 880(a3)
	addi a6, zero, 0
	ld t0, 184(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 176(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 168(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 160(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 888(a3)
	addi a4, zero, 0
	ld t0, 184(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 176(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 168(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 896(a3)
	addi a5, zero, 0
	ld t0, 184(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 176(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 904(a3)
	addi a6, zero, 0
	ld t0, 184(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 912(a3)
	addi a4, zero, 0
	sd a5, 920(a3)
	addi a5, zero, 0
	addi a4, zero, 38
	ld t3, 864(a3)
	ld a7, 896(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t3, t3, t0
	sltu a5, t3, t0
	ld t4, 872(a3)
	ld a7, 904(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t4, t4, t0
	sltu a6, t4, t0
	add t4, t4, a1
	sltu a7, t4, a1
	add a6, a6, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	ld t5, 880(a3)
	ld a7, 912(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t5, t5, t0
	sltu a5, t5, t0
	add t5, t5, a2
	sltu a7, t5, a2
	add a5, a5, a7
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	ld t6, 888(a3)
	ld a7, 920(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t6, t6, t0
	sltu a6, t6, t0
	add t6, t6, a1
	sltu a7, t6, a1
	add a6, a6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	add a5, a2, a6
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 384(a3)
	sd t4, 392(a3)
	sd t5, 400(a3)
	sd t6, 408(a3)
	ld t3, 128(a3)
	ld a7, 128(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 136(a3)
	ld a7, 136(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	ld t5, 144(a3)
	ld a7, 144(a3)
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 152(a3)
	ld a7, 152(a3)
	add t6, t6, a7
	sltu a6, t6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a5, a6, a7
	addi a4, zero, 38
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 416(a3)
	sd t4, 424(a3)
	sd t5, 432(a3)
	sd t6, 440(a3)
	ld t3, 352(a3)
	ld a7, 320(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 360(a3)
	ld a7, 328(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 368(a3)
	ld a7, 336(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 376(a3)
	ld a7, 344(a3)
	sltu a6, t6, a7
	sub t6, t6, a7
	sltu a7, t6, a5
	sub t6, t6, a5
	add a5, a6, a7
	addi a4, zero, 38
	mul a7, a5, a4
	sltu t0, t3, a7
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	sub t6, t6, t0
	mul a7, a5, a4
	sltu t0, t3, a7
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	sub t6, t6, t0
	sd t3, 448(a3)
	sd t4, 456(a3)
	sd t5, 464(a3)
	sd t6, 472(a3)
	ld t3, 352(a3)
	ld a7, 320(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 360(a3)
	ld a7, 328(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	ld t5, 368(a3)
	ld a7, 336(a3)
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 376(a3)
	ld a7, 344(a3)
	add t6, t6, a7
	sltu a6, t6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a5, a6, a7
	addi a4, zero, 38
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 480(a3)
	sd t4, 488(a3)
	sd t5, 496(a3)
	sd t6, 504(a3)
	ld t3, 416(a3)
	ld a7, 384(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 424(a3)
	ld a7, 392(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 432(a3)
	ld a7, 400(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 440(a3)
	ld a7, 408(a3)
	sltu a6, t6, a7
	sub t6, t6, a7
	sltu a7, t6, a5
	sub t6, t6, a5
	add a5, a6, a7
	addi a4, zero, 38
	mul a7, a5, a4
	sltu t0, t3, a7
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	sub t6, t6, t0
	mul a7, a5, a4
	sltu t0, t3, a7
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	sub t6, t6, t0
	sd t3, 512(a3)
	sd t4, 520(a3)
	sd t5, 528(a3)
	sd t6, 536(a3)
	ld t3, 416(a3)
	ld a7, 384(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 424(a3)
	ld a7, 392(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	ld t5, 432(a3)
	ld a7, 400(a3)
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 440(a3)
	ld a7, 408(a3)
	add t6, t6, a7
	sltu a6, t6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a5, a6, a7
	addi a4, zero, 38
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 544(a3)
	sd t4, 552(a3)
	sd t5, 560(a3)
	sd t6, 568(a3)
	ld t3, 512(a3)
	ld t4, 520(a3)
	ld t5, 528(a3)
	ld t6, 536(a3)
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	ld t0, 448(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 864(a3)
	addi a4, zero, 0
	ld t0, 456(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 448(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 872(a3)
	addi a5, zero, 0
	ld t0, 464(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 456(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 448(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 880(a3)
	addi a6, zero, 0
	ld t0, 472(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 464(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 456(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 448(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 888(a3)
	addi a4, zero, 0
	ld t0, 472(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 464(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 456(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 896(a3)
	addi a5, zero, 0
	ld t0, 472(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 464(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 904(a3)
	addi a6, zero, 0
	ld t0, 472(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 912(a3)
	addi a4, zero, 0
	sd a5, 920(a3)
	addi a5, zero, 0
	addi a4, zero, 38
	ld t3, 864(a3)
	ld a7, 896(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t3, t3, t0
	sltu a5, t3, t0
	ld t4, 872(a3)
	ld a7, 904(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t4, t4, t0
	sltu a6, t4, t0
	add t4, t4, a1
	sltu a7, t4, a1
	add a6, a6, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	ld t5, 880(a3)
	ld a7, 912(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t5, t5, t0
	sltu a5, t5, t0
	add t5, t5, a2
	sltu a7, t5, a2
	add a5, a5, a7
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	ld t6, 888(a3)
	ld a7, 920(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t6, t6, t0
	sltu a6, t6, t0
	add t6, t6, a1
	sltu a7, t6, a1
	add a6, a6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	add a5, a2, a6
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 64(a3)
	sd t4, 72(a3)
	sd t5, 80(a3)
	sd t6, 88(a3)
	ld t3, 480(a3)
	ld t4, 488(a3)
	ld t5, 496(a3)
	ld t6, 504(a3)
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	ld t0, 544(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 864(a3)
	addi a4, zero, 0
	ld t0, 552(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 544(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 872(a3)
	addi a5, zero, 0
	ld t0, 560(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 552(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 544(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 880(a3)
	addi a6, zero, 0
	ld t0, 568(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 560(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 552(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 544(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 888(a3)
	addi a4, zero, 0
	ld t0, 568(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 560(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 552(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 896(a3)
	addi a5, zero, 0
	ld t0, 568(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 560(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 904(a3)
	addi a6, zero, 0
	ld t0, 568(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 912(a3)
	addi a4, zero, 0
	sd a5, 920(a3)
	addi a5, zero, 0
	addi a4, zero, 38
	ld t3, 864(a3)
	ld a7, 896(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t3, t3, t0
	sltu a5, t3, t0
	ld t4, 872(a3)
	ld a7, 904(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t4, t4, t0
	sltu a6, t4, t0
	add t4, t4, a1
	sltu a7, t4, a1
	add a6, a6, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	ld t5, 880(a3)
	ld a7, 912(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t5, t5, t0
	sltu a5, t5, t0
	add t5, t5, a2
	sltu a7, t5, a2
	add a5, a5, a7
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	ld t6, 888(a3)
	ld a7, 920(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t6, t6, t0
	sltu a6, t6, t0
	add t6, t6, a1
	sltu a7, t6, a1
	add a6, a6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	add a5, a2, a6
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 96(a3)
	sd t4, 104(a3)
	sd t5, 112(a3)
	sd t6, 120(a3)
	ld t3, 544(a3)
	ld t4, 552(a3)
	ld t5, 560(a3)
	ld t6, 568(a3)
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	ld t0, 512(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 864(a3)
	addi a4, zero, 0
	ld t0, 520(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 512(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 872(a3)
	addi a5, zero, 0
	ld t0, 528(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 520(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 512(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 880(a3)
	addi a6, zero, 0
	ld t0, 536(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 528(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 520(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 512(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 888(a3)
	addi a4, zero, 0
	ld t0, 536(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 528(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 520(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 896(a3)
	addi a5, zero, 0
	ld t0, 536(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 528(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 904(a3)
	addi a6, zero, 0
	ld t0, 536(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 912(a3)
	addi a4, zero, 0
	sd a5, 920(a3)
	addi a5, zero, 0
	addi a4, zero, 38
	ld t3, 864(a3)
	ld a7, 896(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t3, t3, t0
	sltu a5, t3, t0
	ld t4, 872(a3)
	ld a7, 904(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t4, t4, t0
	sltu a6, t4, t0
	add t4, t4, a1
	sltu a7, t4, a1
	add a6, a6, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	ld t5, 880(a3)
	ld a7, 912(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t5, t5, t0
	sltu a5, t5, t0
	add t5, t5, a2
	sltu a7, t5, a2
	add a5, a5, a7
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	ld t6, 888(a3)
	ld a7, 920(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t6, t6, t0
	sltu a6, t6, t0
	add t6, t6, a1
	sltu a7, t6, a1
	add a6, a6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	add a5, a2, a6
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 128(a3)
	sd t4, 136(a3)
	sd t5, 144(a3)
	sd t6, 152(a3)
	ld t3, 480(a3)
	ld t4, 488(a3)
	ld t5, 496(a3)
	ld t6, 504(a3)
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	ld t0, 448(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 864(a3)
	addi a4, zero, 0
	ld t0, 456(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 448(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 872(a3)
	addi a5, zero, 0
	ld t0, 464(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 456(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 448(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 880(a3)
	addi a6, zero, 0
	ld t0, 472(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 464(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 456(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 448(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 888(a3)
	addi a4, zero, 0
	ld t0, 472(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 464(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 456(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 896(a3)
	addi a5, zero, 0
	ld t0, 472(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 464(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 904(a3)
	addi a6, zero, 0
	ld t0, 472(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 912(a3)
	addi a4, zero, 0
	sd a5, 920(a3)
	addi a5, zero, 0
	addi a4, zero, 38
	ld t3, 864(a3)
	ld a7, 896(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t3, t3, t0
	sltu a5, t3, t0
	ld t4, 872(a3)
	ld a7, 904(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t4, t4, t0
	sltu a6, t4, t0
	add t4, t4, a1
	sltu a7, t4, a1
	add a6, a6, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	ld t5, 880(a3)
	ld a7, 912(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t5, t5, t0
	sltu a5, t5, t0
	add t5, t5, a2
	sltu a7, t5, a2
	add a5, a5, a7
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	ld t6, 888(a3)
	ld a7, 920(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t6, t6, t0
	sltu a6, t6, t0
	add t6, t6, a1
	sltu a7, t6, a1
	add a6, a6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	add a5, a2, a6
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 160(a3)
	sd t4, 168(a3)
	sd t5, 176(a3)
	sd t6, 184(a3)
	addi s1, s1, 10
	addi s2, s2, 1536
	sub a4, s1, s6
	bnez a4, 21b
	addi a4, s6, -260
	bnez a4, 22f
	j 23f
22:
	addi s6, zero, 5
24:
	call {vg_ed25519_verify_double_xyz}
	addi s6, s6, -1
	bnez s6, 24b
	ld t3, 512(a3)
	ld t4, 520(a3)
	ld t5, 528(a3)
	ld t6, 536(a3)
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	ld t0, 416(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 864(a3)
	addi a4, zero, 0
	ld t0, 424(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 416(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 872(a3)
	addi a5, zero, 0
	ld t0, 432(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 424(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 416(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 880(a3)
	addi a6, zero, 0
	ld t0, 440(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 432(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 424(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 416(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 888(a3)
	addi a4, zero, 0
	ld t0, 440(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 432(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 424(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 896(a3)
	addi a5, zero, 0
	ld t0, 440(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 432(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 904(a3)
	addi a6, zero, 0
	ld t0, 440(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 912(a3)
	addi a4, zero, 0
	sd a5, 920(a3)
	addi a5, zero, 0
	addi a4, zero, 38
	ld t3, 864(a3)
	ld a7, 896(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t3, t3, t0
	sltu a5, t3, t0
	ld t4, 872(a3)
	ld a7, 904(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t4, t4, t0
	sltu a6, t4, t0
	add t4, t4, a1
	sltu a7, t4, a1
	add a6, a6, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	ld t5, 880(a3)
	ld a7, 912(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t5, t5, t0
	sltu a5, t5, t0
	add t5, t5, a2
	sltu a7, t5, a2
	add a5, a5, a7
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	ld t6, 888(a3)
	ld a7, 920(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t6, t6, t0
	sltu a6, t6, t0
	add t6, t6, a1
	sltu a7, t6, a1
	add a6, a6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	add a5, a2, a6
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 160(a3)
	sd t4, 168(a3)
	sd t5, 176(a3)
	sd t6, 184(a3)
	addi s1, zero, 0
	lla s2, {VG_ED25519_COMB}
	addi s6, zero, 260
	addi a4, zero, 1
23:
	bnez a4, 20b
	ld t3, 128(a3)
	ld a7, 96(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 136(a3)
	ld a7, 104(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	ld t5, 144(a3)
	ld a7, 112(a3)
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 152(a3)
	ld a7, 120(a3)
	add t6, t6, a7
	sltu a6, t6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a5, a6, a7
	addi a4, zero, 38
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 64(a3)
	sd t4, 72(a3)
	sd t5, 80(a3)
	sd t6, 88(a3)
	ld t3, 128(a3)
	ld a7, 96(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 136(a3)
	ld a7, 104(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 144(a3)
	ld a7, 112(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 152(a3)
	ld a7, 120(a3)
	sltu a6, t6, a7
	sub t6, t6, a7
	sltu a7, t6, a5
	sub t6, t6, a5
	add a5, a6, a7
	addi a4, zero, 38
	mul a7, a5, a4
	sltu t0, t3, a7
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	sub t6, t6, t0
	mul a7, a5, a4
	sltu t0, t3, a7
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	sub t6, t6, t0
	sd t3, 128(a3)
	sd t4, 136(a3)
	sd t5, 144(a3)
	sd t6, 152(a3)
	addi a0, a3, 0
	call {vg_gf25519_r32_pow250}
	addi a3, a0, 0
	addi t1, zero, 5
25:
	ld t3, 544(a3)
	ld t4, 552(a3)
	ld t5, 560(a3)
	ld t6, 568(a3)
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	sd a4, 864(a3)
	addi a4, zero, 0
	mul a7, t3, t4
	mulhu t0, t3, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 872(a3)
	addi a5, zero, 0
	mul a7, t3, t5
	mulhu t0, t3, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 880(a3)
	addi a6, zero, 0
	mul a7, t3, t6
	mulhu t0, t3, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	mul a7, t4, t5
	mulhu t0, t4, t5
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 888(a3)
	addi a4, zero, 0
	mul a7, t4, t6
	mulhu t0, t4, t6
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 896(a3)
	addi a5, zero, 0
	mul a7, t5, t6
	mulhu t0, t5, t6
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 904(a3)
	addi a6, zero, 0
	sd a4, 912(a3)
	addi a4, zero, 0
	sd a5, 920(a3)
	addi a5, zero, 0
	addi a5, zero, 0
	addi a4, zero, 0
	srli a7, a5, 63
	ld a5, 864(a3)
	slli a6, a5, 1
	or a6, a6, a7
	ld t3, 544(a3)
	mul t0, t3, t3
	mulhu t3, t3, t3
	add a6, a6, t0
	sltu a7, a6, t0
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 864(a3)
	srli a7, a5, 63
	ld a5, 872(a3)
	slli a6, a5, 1
	or a6, a6, a7
	add a6, a6, t3
	sltu a7, a6, t3
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 872(a3)
	srli a7, a5, 63
	ld a5, 880(a3)
	slli a6, a5, 1
	or a6, a6, a7
	ld t3, 552(a3)
	mul t0, t3, t3
	mulhu t3, t3, t3
	add a6, a6, t0
	sltu a7, a6, t0
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 880(a3)
	srli a7, a5, 63
	ld a5, 888(a3)
	slli a6, a5, 1
	or a6, a6, a7
	add a6, a6, t3
	sltu a7, a6, t3
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 888(a3)
	srli a7, a5, 63
	ld a5, 896(a3)
	slli a6, a5, 1
	or a6, a6, a7
	ld t3, 560(a3)
	mul t0, t3, t3
	mulhu t3, t3, t3
	add a6, a6, t0
	sltu a7, a6, t0
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 896(a3)
	srli a7, a5, 63
	ld a5, 904(a3)
	slli a6, a5, 1
	or a6, a6, a7
	add a6, a6, t3
	sltu a7, a6, t3
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 904(a3)
	srli a7, a5, 63
	ld a5, 912(a3)
	slli a6, a5, 1
	or a6, a6, a7
	ld t3, 568(a3)
	mul t0, t3, t3
	mulhu t3, t3, t3
	add a6, a6, t0
	sltu a7, a6, t0
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 912(a3)
	srli a7, a5, 63
	ld a5, 920(a3)
	slli a6, a5, 1
	or a6, a6, a7
	add a6, a6, t3
	sltu a7, a6, t3
	add a6, a6, a4
	sltu t0, a6, a4
	add a4, a7, t0
	sd a6, 920(a3)
	addi a4, zero, 38
	ld t3, 864(a3)
	ld a7, 896(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t3, t3, t0
	sltu a5, t3, t0
	ld t4, 872(a3)
	ld a7, 904(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t4, t4, t0
	sltu a6, t4, t0
	add t4, t4, a1
	sltu a7, t4, a1
	add a6, a6, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	ld t5, 880(a3)
	ld a7, 912(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t5, t5, t0
	sltu a5, t5, t0
	add t5, t5, a2
	sltu a7, t5, a2
	add a5, a5, a7
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	ld t6, 888(a3)
	ld a7, 920(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t6, t6, t0
	sltu a6, t6, t0
	add t6, t6, a1
	sltu a7, t6, a1
	add a6, a6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	add a5, a2, a6
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 544(a3)
	sd t4, 552(a3)
	sd t5, 560(a3)
	sd t6, 568(a3)
	addi t1, t1, -1
	bnez t1, 25b
	addi a0, a3, 0
	addi a1, zero, 544
	addi a2, zero, 544
	addi a3, zero, 512
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi a0, a3, 0
	addi a1, zero, 64
	addi a2, zero, 64
	addi a3, zero, 544
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi a0, a3, 0
	addi a1, zero, 96
	addi a2, zero, 96
	addi a3, zero, 544
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	lwu a4, 64(a3)
	sw a4, 864(a3)
	lwu a4, 68(a3)
	sw a4, 868(a3)
	lwu a4, 72(a3)
	sw a4, 872(a3)
	lwu a4, 76(a3)
	sw a4, 876(a3)
	lwu a4, 80(a3)
	sw a4, 880(a3)
	lwu a4, 84(a3)
	sw a4, 884(a3)
	lwu a4, 88(a3)
	sw a4, 888(a3)
	lwu a4, 92(a3)
	sw a4, 892(a3)
	lwu a4, 892(a3)
	srli a5, a4, 31
	slli a4, a4, 33
	srli a4, a4, 33
	sw a4, 892(a3)
	addi a2, zero, 19
	mul a5, a5, a2
	lwu a4, 864(a3)
	add a4, a4, a5
	sw a4, 864(a3)
	srli a5, a4, 32
	lwu a4, 868(a3)
	add a4, a4, a5
	sw a4, 868(a3)
	srli a5, a4, 32
	lwu a4, 872(a3)
	add a4, a4, a5
	sw a4, 872(a3)
	srli a5, a4, 32
	lwu a4, 876(a3)
	add a4, a4, a5
	sw a4, 876(a3)
	srli a5, a4, 32
	lwu a4, 880(a3)
	add a4, a4, a5
	sw a4, 880(a3)
	srli a5, a4, 32
	lwu a4, 884(a3)
	add a4, a4, a5
	sw a4, 884(a3)
	srli a5, a4, 32
	lwu a4, 888(a3)
	add a4, a4, a5
	sw a4, 888(a3)
	srli a5, a4, 32
	lwu a4, 892(a3)
	add a4, a4, a5
	sw a4, 892(a3)
	srli a5, a4, 32
	addi a5, zero, 19
	lwu a4, 864(a3)
	add a4, a4, a5
	sw a4, 896(a3)
	srli a5, a4, 32
	lwu a4, 868(a3)
	add a4, a4, a5
	sw a4, 900(a3)
	srli a5, a4, 32
	lwu a4, 872(a3)
	add a4, a4, a5
	sw a4, 904(a3)
	srli a5, a4, 32
	lwu a4, 876(a3)
	add a4, a4, a5
	sw a4, 908(a3)
	srli a5, a4, 32
	lwu a4, 880(a3)
	add a4, a4, a5
	sw a4, 912(a3)
	srli a5, a4, 32
	lwu a4, 884(a3)
	add a4, a4, a5
	sw a4, 916(a3)
	srli a5, a4, 32
	lwu a4, 888(a3)
	add a4, a4, a5
	sw a4, 920(a3)
	srli a5, a4, 32
	lwu a4, 892(a3)
	add a4, a4, a5
	sw a4, 924(a3)
	srli a5, a4, 32
	lwu a4, 924(a3)
	srli t0, a4, 31
	addi a1, zero, 0
	sub t0, a1, t0
	slli a4, a4, 33
	srli a4, a4, 33
	sw a4, 924(a3)
	lwu a4, 864(a3)
	lwu a2, 896(a3)
	xor a2, a2, a4
	and a2, a2, t0
	xor a4, a4, a2
	sw a4, 864(a3)
	lwu a4, 868(a3)
	lwu a2, 900(a3)
	xor a2, a2, a4
	and a2, a2, t0
	xor a4, a4, a2
	sw a4, 868(a3)
	lwu a4, 872(a3)
	lwu a2, 904(a3)
	xor a2, a2, a4
	and a2, a2, t0
	xor a4, a4, a2
	sw a4, 872(a3)
	lwu a4, 876(a3)
	lwu a2, 908(a3)
	xor a2, a2, a4
	and a2, a2, t0
	xor a4, a4, a2
	sw a4, 876(a3)
	lwu a4, 880(a3)
	lwu a2, 912(a3)
	xor a2, a2, a4
	and a2, a2, t0
	xor a4, a4, a2
	sw a4, 880(a3)
	lwu a4, 884(a3)
	lwu a2, 916(a3)
	xor a2, a2, a4
	and a2, a2, t0
	xor a4, a4, a2
	sw a4, 884(a3)
	lwu a4, 888(a3)
	lwu a2, 920(a3)
	xor a2, a2, a4
	and a2, a2, t0
	xor a4, a4, a2
	sw a4, 888(a3)
	lwu a4, 892(a3)
	lwu a2, 924(a3)
	xor a2, a2, a4
	and a2, a2, t0
	xor a4, a4, a2
	sw a4, 892(a3)
	addi s0, s3, 0
	lwu a4, 864(a3)
	sb a4, 0(s0)
	srli a5, a4, 8
	sb a5, 1(s0)
	srli a5, a4, 16
	sb a5, 2(s0)
	srli a5, a4, 24
	sb a5, 3(s0)
	lwu a4, 868(a3)
	sb a4, 4(s0)
	srli a5, a4, 8
	sb a5, 5(s0)
	srli a5, a4, 16
	sb a5, 6(s0)
	srli a5, a4, 24
	sb a5, 7(s0)
	lwu a4, 872(a3)
	sb a4, 8(s0)
	srli a5, a4, 8
	sb a5, 9(s0)
	srli a5, a4, 16
	sb a5, 10(s0)
	srli a5, a4, 24
	sb a5, 11(s0)
	lwu a4, 876(a3)
	sb a4, 12(s0)
	srli a5, a4, 8
	sb a5, 13(s0)
	srli a5, a4, 16
	sb a5, 14(s0)
	srli a5, a4, 24
	sb a5, 15(s0)
	lwu a4, 880(a3)
	sb a4, 16(s0)
	srli a5, a4, 8
	sb a5, 17(s0)
	srli a5, a4, 16
	sb a5, 18(s0)
	srli a5, a4, 24
	sb a5, 19(s0)
	lwu a4, 884(a3)
	sb a4, 20(s0)
	srli a5, a4, 8
	sb a5, 21(s0)
	srli a5, a4, 16
	sb a5, 22(s0)
	srli a5, a4, 24
	sb a5, 23(s0)
	lwu a4, 888(a3)
	sb a4, 24(s0)
	srli a5, a4, 8
	sb a5, 25(s0)
	srli a5, a4, 16
	sb a5, 26(s0)
	srli a5, a4, 24
	sb a5, 27(s0)
	lwu a4, 892(a3)
	sb a4, 28(s0)
	srli a5, a4, 8
	sb a5, 29(s0)
	srli a5, a4, 16
	sb a5, 30(s0)
	srli a5, a4, 24
	sb a5, 31(s0)
	ld s0, 1024(a3)
	ld s1, 1032(a3)
	ld s2, 1040(a3)
	ld s3, 1048(a3)
	ld s5, 1056(a3)
	ld s6, 1064(a3)
	ld ra, 1072(a3)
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
	.option pop
