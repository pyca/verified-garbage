// The functions of `src/internal/vg_slhdsa_shake_levels_n32.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_levels_n32:
	.option push
	.option arch, +m, +c
	sd s2, 384(a0)
	sd s3, 392(a0)
	sd s4, 400(a0)
	sd s5, 408(a0)
	sd s6, 416(a0)
	sd s7, 424(a0)
	sd s8, 432(a0)
	sd s9, 440(a0)
	sd s10, 448(a0)
	sd ra, 456(a0)
	addi s2, a0, 0
	addi s3, a1, 0
	addi s6, a2, 0
	addi s5, a3, 0
	addi s4, a4, 0
	addi s8, a5, 0
	ld s9, 472(s2)
	ld s10, 480(s2)
	srli s10, s10, 1
	beqz s5, 20f
	addi t0, s5, 0
21:
	srli s8, s8, 1
	srli s9, s9, 1
	srli s10, s10, 1
	addi t0, t0, -1
	bnez t0, 21b
20:
22:
	addi t0, zero, 1
	xor t5, s8, t0
	addi s7, zero, 0
	addi t2, s3, 0
23:
	add t3, s9, s7
	xor t3, t3, t5
	addi t3, t3, -1
	srli t3, t3, 63
	addi t4, zero, 0
	sub t3, t4, t3
	ld t6, 0(t2)
	and t6, t6, t3
	lbu a5, 0(s4)
	lbu a6, 1(s4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(s4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(s4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(s4)
	lbu a6, 5(s4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(s4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(s4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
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
	ld t6, 8(t2)
	and t6, t6, t3
	lbu a5, 8(s4)
	lbu a6, 9(s4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(s4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(s4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(s4)
	lbu a6, 13(s4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(s4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(s4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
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
	ld t6, 16(t2)
	and t6, t6, t3
	lbu a5, 16(s4)
	lbu a6, 17(s4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(s4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(s4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(s4)
	lbu a6, 21(s4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(s4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(s4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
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
	ld t6, 24(t2)
	and t6, t6, t3
	lbu a5, 24(s4)
	lbu a6, 25(s4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(s4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(s4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(s4)
	lbu a6, 29(s4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(s4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(s4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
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
	addi t2, t2, 32
	addi s7, s7, 1
	sub t0, s7, s6
	bnez t0, 23b
	srli s6, s6, 1
	addi s7, zero, 0
24:
	addi t2, s5, 1
	add t3, s10, s7
	addi t4, s7, 0
	slli t4, t4, 5
	add t4, t4, t4
	add t4, t4, s3
	lwu t1, 488(s2)
	srli t0, t1, 24
	sb t0, 1072(s2)
	srli t0, t1, 16
	sb t0, 1073(s2)
	srli t0, t1, 8
	sb t0, 1074(s2)
	srli t0, t1, 0
	sb t0, 1075(s2)
	lwu t1, 496(s2)
	srli t0, t1, 24
	sb t0, 1076(s2)
	srli t0, t1, 16
	sb t0, 1077(s2)
	srli t0, t1, 8
	sb t0, 1078(s2)
	srli t0, t1, 0
	sb t0, 1079(s2)
	srli t0, t2, 24
	sb t0, 1080(s2)
	srli t0, t2, 16
	sb t0, 1081(s2)
	srli t0, t2, 8
	sb t0, 1082(s2)
	srli t0, t2, 0
	sb t0, 1083(s2)
	addi t1, t3, 0
	srli t0, t1, 24
	sb t0, 1084(s2)
	srli t0, t1, 16
	sb t0, 1085(s2)
	srli t0, t1, 8
	sb t0, 1086(s2)
	srli t0, t1, 0
	sb t0, 1087(s2)
	ld t6, 0(t4)
	sd t6, 1088(s2)
	ld t6, 8(t4)
	sd t6, 1096(s2)
	ld t6, 16(t4)
	sd t6, 1104(s2)
	ld t6, 24(t4)
	sd t6, 1112(s2)
	ld t6, 32(t4)
	sd t6, 1120(s2)
	ld t6, 40(t4)
	sd t6, 1128(s2)
	ld t6, 48(t4)
	sd t6, 1136(s2)
	ld t6, 56(t4)
	sd t6, 1144(s2)
	lwu t1, 488(s2)
	srli t0, t1, 24
	sb t0, 1200(s2)
	srli t0, t1, 16
	sb t0, 1201(s2)
	srli t0, t1, 8
	sb t0, 1202(s2)
	srli t0, t1, 0
	sb t0, 1203(s2)
	lwu t1, 496(s2)
	srli t0, t1, 24
	sb t0, 1204(s2)
	srli t0, t1, 16
	sb t0, 1205(s2)
	srli t0, t1, 8
	sb t0, 1206(s2)
	srli t0, t1, 0
	sb t0, 1207(s2)
	srli t0, t2, 24
	sb t0, 1208(s2)
	srli t0, t2, 16
	sb t0, 1209(s2)
	srli t0, t2, 8
	sb t0, 1210(s2)
	srli t0, t2, 0
	sb t0, 1211(s2)
	addi t1, t3, 1
	srli t0, t1, 24
	sb t0, 1212(s2)
	srli t0, t1, 16
	sb t0, 1213(s2)
	srli t0, t1, 8
	sb t0, 1214(s2)
	srli t0, t1, 0
	sb t0, 1215(s2)
	ld t6, 64(t4)
	sd t6, 1216(s2)
	ld t6, 72(t4)
	sd t6, 1224(s2)
	ld t6, 80(t4)
	sd t6, 1232(s2)
	ld t6, 88(t4)
	sd t6, 1240(s2)
	ld t6, 96(t4)
	sd t6, 1248(s2)
	ld t6, 104(t4)
	sd t6, 1256(s2)
	ld t6, 112(t4)
	sd t6, 1264(s2)
	ld t6, 120(t4)
	sd t6, 1272(s2)
	lwu t1, 488(s2)
	srli t0, t1, 24
	sb t0, 1328(s2)
	srli t0, t1, 16
	sb t0, 1329(s2)
	srli t0, t1, 8
	sb t0, 1330(s2)
	srli t0, t1, 0
	sb t0, 1331(s2)
	lwu t1, 496(s2)
	srli t0, t1, 24
	sb t0, 1332(s2)
	srli t0, t1, 16
	sb t0, 1333(s2)
	srli t0, t1, 8
	sb t0, 1334(s2)
	srli t0, t1, 0
	sb t0, 1335(s2)
	srli t0, t2, 24
	sb t0, 1336(s2)
	srli t0, t2, 16
	sb t0, 1337(s2)
	srli t0, t2, 8
	sb t0, 1338(s2)
	srli t0, t2, 0
	sb t0, 1339(s2)
	addi t1, t3, 2
	srli t0, t1, 24
	sb t0, 1340(s2)
	srli t0, t1, 16
	sb t0, 1341(s2)
	srli t0, t1, 8
	sb t0, 1342(s2)
	srli t0, t1, 0
	sb t0, 1343(s2)
	ld t6, 128(t4)
	sd t6, 1344(s2)
	ld t6, 136(t4)
	sd t6, 1352(s2)
	ld t6, 144(t4)
	sd t6, 1360(s2)
	ld t6, 152(t4)
	sd t6, 1368(s2)
	ld t6, 160(t4)
	sd t6, 1376(s2)
	ld t6, 168(t4)
	sd t6, 1384(s2)
	ld t6, 176(t4)
	sd t6, 1392(s2)
	ld t6, 184(t4)
	sd t6, 1400(s2)
	lwu t1, 488(s2)
	srli t0, t1, 24
	sb t0, 1456(s2)
	srli t0, t1, 16
	sb t0, 1457(s2)
	srli t0, t1, 8
	sb t0, 1458(s2)
	srli t0, t1, 0
	sb t0, 1459(s2)
	lwu t1, 496(s2)
	srli t0, t1, 24
	sb t0, 1460(s2)
	srli t0, t1, 16
	sb t0, 1461(s2)
	srli t0, t1, 8
	sb t0, 1462(s2)
	srli t0, t1, 0
	sb t0, 1463(s2)
	srli t0, t2, 24
	sb t0, 1464(s2)
	srli t0, t2, 16
	sb t0, 1465(s2)
	srli t0, t2, 8
	sb t0, 1466(s2)
	srli t0, t2, 0
	sb t0, 1467(s2)
	addi t1, t3, 3
	srli t0, t1, 24
	sb t0, 1468(s2)
	srli t0, t1, 16
	sb t0, 1469(s2)
	srli t0, t1, 8
	sb t0, 1470(s2)
	srli t0, t1, 0
	sb t0, 1471(s2)
	ld t6, 192(t4)
	sd t6, 1472(s2)
	ld t6, 200(t4)
	sd t6, 1480(s2)
	ld t6, 208(t4)
	sd t6, 1488(s2)
	ld t6, 216(t4)
	sd t6, 1496(s2)
	ld t6, 224(t4)
	sd t6, 1504(s2)
	ld t6, 232(t4)
	sd t6, 1512(s2)
	ld t6, 240(t4)
	sd t6, 1520(s2)
	ld t6, 248(t4)
	sd t6, 1528(s2)
	addi a0, s2, 1024
	addi a1, zero, 128
	addi a2, zero, 128
	addi a3, a0, 64
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash4_n32}
	addi t2, s7, 0
	slli t2, t2, 5
	add t2, t2, s3
	ld t6, 1088(s2)
	sd t6, 0(t2)
	ld t6, 1096(s2)
	sd t6, 8(t2)
	ld t6, 1104(s2)
	sd t6, 16(t2)
	ld t6, 1112(s2)
	sd t6, 24(t2)
	ld t6, 1216(s2)
	sd t6, 32(t2)
	ld t6, 1224(s2)
	sd t6, 40(t2)
	ld t6, 1232(s2)
	sd t6, 48(t2)
	ld t6, 1240(s2)
	sd t6, 56(t2)
	ld t6, 1344(s2)
	sd t6, 64(t2)
	ld t6, 1352(s2)
	sd t6, 72(t2)
	ld t6, 1360(s2)
	sd t6, 80(t2)
	ld t6, 1368(s2)
	sd t6, 88(t2)
	ld t6, 1472(s2)
	sd t6, 96(t2)
	ld t6, 1480(s2)
	sd t6, 104(t2)
	ld t6, 1488(s2)
	sd t6, 112(t2)
	ld t6, 1496(s2)
	sd t6, 120(t2)
	addi s7, s7, 4
	sub t0, s7, s6
	srli t0, t0, 63
	bnez t0, 24b
	addi s4, s4, 32
	addi s5, s5, 1
	srli s8, s8, 1
	srli s9, s9, 1
	srli s10, s10, 1
	addi t0, s6, -1
	bnez t0, 22b
	ld s3, 392(s2)
	ld s4, 400(s2)
	ld s5, 408(s2)
	ld s6, 416(s2)
	ld s7, 424(s2)
	ld s8, 432(s2)
	ld s9, 440(s2)
	ld s10, 448(s2)
	ld ra, 456(s2)
	ld s2, 384(s2)
	ret
	.p2align 6
	.option pop
