// The functions of `src/internal/vg_slhdsa_shake_fors_256s.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_fors_256s:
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
	addi t1, zero, 0
	addi t3, s2, 1536
	addi t5, zero, 22
20:
	srli t4, t1, 3
	add t4, t4, s2
	lbu t0, 768(t4)
	slli t0, t0, 16
	lbu t2, 769(t4)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 770(t4)
	or t0, t0, t2
	andi t4, t1, 7
	addi t2, zero, 10
	sub t4, t2, t4
	srl t0, t0, t4
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 0(t3)
	addi t3, t3, 8
	addi t1, t1, 14
	addi t5, t5, -1
	bnez t5, 20b
	addi s5, zero, 0
	addi s9, zero, 0
21:
	slli t0, s5, 3
	add t0, t0, s2
	ld s4, 1536(t0)
	addi a5, zero, 0
	addi t0, s6, 480
22:
	addi t0, t0, -1
	sb a5, 0(t0)
	bne t0, s6, 22b
	addi s7, zero, 0
23:
	addi s8, zero, 0
24:
	add t2, s9, s7
	add t2, t2, s8
	lui t0, 24576
	addiw t0, t0, 0
	sw t0, 1072(s2)
	srli t0, s3, 24
	sb t0, 1076(s2)
	srli t0, s3, 16
	sb t0, 1077(s2)
	srli t0, s3, 8
	sb t0, 1078(s2)
	srli t0, s3, 0
	sb t0, 1079(s2)
	addi t0, zero, 0
	sw t0, 1080(s2)
	addi t3, t2, 0
	srli t0, t3, 24
	sb t0, 1084(s2)
	srli t0, t3, 16
	sb t0, 1085(s2)
	srli t0, t3, 8
	sb t0, 1086(s2)
	srli t0, t3, 0
	sb t0, 1087(s2)
	ld t6, 640(s2)
	sd t6, 1088(s2)
	ld t6, 648(s2)
	sd t6, 1096(s2)
	ld t6, 656(s2)
	sd t6, 1104(s2)
	ld t6, 664(s2)
	sd t6, 1112(s2)
	lui t0, 24576
	addiw t0, t0, 0
	sw t0, 1200(s2)
	srli t0, s3, 24
	sb t0, 1204(s2)
	srli t0, s3, 16
	sb t0, 1205(s2)
	srli t0, s3, 8
	sb t0, 1206(s2)
	srli t0, s3, 0
	sb t0, 1207(s2)
	addi t0, zero, 0
	sw t0, 1208(s2)
	addi t3, t2, 1
	srli t0, t3, 24
	sb t0, 1212(s2)
	srli t0, t3, 16
	sb t0, 1213(s2)
	srli t0, t3, 8
	sb t0, 1214(s2)
	srli t0, t3, 0
	sb t0, 1215(s2)
	ld t6, 640(s2)
	sd t6, 1216(s2)
	ld t6, 648(s2)
	sd t6, 1224(s2)
	ld t6, 656(s2)
	sd t6, 1232(s2)
	ld t6, 664(s2)
	sd t6, 1240(s2)
	lui t0, 24576
	addiw t0, t0, 0
	sw t0, 1328(s2)
	srli t0, s3, 24
	sb t0, 1332(s2)
	srli t0, s3, 16
	sb t0, 1333(s2)
	srli t0, s3, 8
	sb t0, 1334(s2)
	srli t0, s3, 0
	sb t0, 1335(s2)
	addi t0, zero, 0
	sw t0, 1336(s2)
	addi t3, t2, 2
	srli t0, t3, 24
	sb t0, 1340(s2)
	srli t0, t3, 16
	sb t0, 1341(s2)
	srli t0, t3, 8
	sb t0, 1342(s2)
	srli t0, t3, 0
	sb t0, 1343(s2)
	ld t6, 640(s2)
	sd t6, 1344(s2)
	ld t6, 648(s2)
	sd t6, 1352(s2)
	ld t6, 656(s2)
	sd t6, 1360(s2)
	ld t6, 664(s2)
	sd t6, 1368(s2)
	lui t0, 24576
	addiw t0, t0, 0
	sw t0, 1456(s2)
	srli t0, s3, 24
	sb t0, 1460(s2)
	srli t0, s3, 16
	sb t0, 1461(s2)
	srli t0, s3, 8
	sb t0, 1462(s2)
	srli t0, s3, 0
	sb t0, 1463(s2)
	addi t0, zero, 0
	sw t0, 1464(s2)
	addi t3, t2, 3
	srli t0, t3, 24
	sb t0, 1468(s2)
	srli t0, t3, 16
	sb t0, 1469(s2)
	srli t0, t3, 8
	sb t0, 1470(s2)
	srli t0, t3, 0
	sb t0, 1471(s2)
	ld t6, 640(s2)
	sd t6, 1472(s2)
	ld t6, 648(s2)
	sd t6, 1480(s2)
	ld t6, 656(s2)
	sd t6, 1488(s2)
	ld t6, 664(s2)
	sd t6, 1496(s2)
	addi a0, s2, 1024
	addi a1, zero, 128
	addi a2, zero, 96
	addi a3, a0, 64
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash4_n32}
	add t3, s7, s8
	addi t4, t3, 0
	xor t4, t4, s4
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1088(s2)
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
	ld t6, 1096(s2)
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
	ld t6, 1104(s2)
	and t6, t6, t4
	lbu a5, 16(s6)
	lbu a6, 17(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(s6)
	lbu a6, 21(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 16(s6)
	srli a6, a5, 8
	sb a6, 17(s6)
	srli a6, a5, 16
	sb a6, 18(s6)
	srli a6, a5, 24
	sb a6, 19(s6)
	srli a6, a5, 32
	sb a6, 20(s6)
	srli a7, a6, 8
	sb a7, 21(s6)
	srli a7, a6, 16
	sb a7, 22(s6)
	srli a7, a6, 24
	sb a7, 23(s6)
	ld t6, 1112(s2)
	and t6, t6, t4
	lbu a5, 24(s6)
	lbu a6, 25(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(s6)
	lbu a6, 29(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 24(s6)
	srli a6, a5, 8
	sb a6, 25(s6)
	srli a6, a5, 16
	sb a6, 26(s6)
	srli a6, a5, 24
	sb a6, 27(s6)
	srli a6, a5, 32
	sb a6, 28(s6)
	srli a7, a6, 8
	sb a7, 29(s6)
	srli a7, a6, 16
	sb a7, 30(s6)
	srli a7, a6, 24
	sb a7, 31(s6)
	addi t4, t3, 1
	xor t4, t4, s4
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1216(s2)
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
	ld t6, 1224(s2)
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
	ld t6, 1232(s2)
	and t6, t6, t4
	lbu a5, 16(s6)
	lbu a6, 17(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(s6)
	lbu a6, 21(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 16(s6)
	srli a6, a5, 8
	sb a6, 17(s6)
	srli a6, a5, 16
	sb a6, 18(s6)
	srli a6, a5, 24
	sb a6, 19(s6)
	srli a6, a5, 32
	sb a6, 20(s6)
	srli a7, a6, 8
	sb a7, 21(s6)
	srli a7, a6, 16
	sb a7, 22(s6)
	srli a7, a6, 24
	sb a7, 23(s6)
	ld t6, 1240(s2)
	and t6, t6, t4
	lbu a5, 24(s6)
	lbu a6, 25(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(s6)
	lbu a6, 29(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 24(s6)
	srli a6, a5, 8
	sb a6, 25(s6)
	srli a6, a5, 16
	sb a6, 26(s6)
	srli a6, a5, 24
	sb a6, 27(s6)
	srli a6, a5, 32
	sb a6, 28(s6)
	srli a7, a6, 8
	sb a7, 29(s6)
	srli a7, a6, 16
	sb a7, 30(s6)
	srli a7, a6, 24
	sb a7, 31(s6)
	addi t4, t3, 2
	xor t4, t4, s4
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1344(s2)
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
	ld t6, 1352(s2)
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
	ld t6, 1360(s2)
	and t6, t6, t4
	lbu a5, 16(s6)
	lbu a6, 17(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(s6)
	lbu a6, 21(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 16(s6)
	srli a6, a5, 8
	sb a6, 17(s6)
	srli a6, a5, 16
	sb a6, 18(s6)
	srli a6, a5, 24
	sb a6, 19(s6)
	srli a6, a5, 32
	sb a6, 20(s6)
	srli a7, a6, 8
	sb a7, 21(s6)
	srli a7, a6, 16
	sb a7, 22(s6)
	srli a7, a6, 24
	sb a7, 23(s6)
	ld t6, 1368(s2)
	and t6, t6, t4
	lbu a5, 24(s6)
	lbu a6, 25(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(s6)
	lbu a6, 29(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 24(s6)
	srli a6, a5, 8
	sb a6, 25(s6)
	srli a6, a5, 16
	sb a6, 26(s6)
	srli a6, a5, 24
	sb a6, 27(s6)
	srli a6, a5, 32
	sb a6, 28(s6)
	srli a7, a6, 8
	sb a7, 29(s6)
	srli a7, a6, 16
	sb a7, 30(s6)
	srli a7, a6, 24
	sb a7, 31(s6)
	addi t4, t3, 3
	xor t4, t4, s4
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1472(s2)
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
	ld t6, 1480(s2)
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
	ld t6, 1488(s2)
	and t6, t6, t4
	lbu a5, 16(s6)
	lbu a6, 17(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(s6)
	lbu a6, 21(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 16(s6)
	srli a6, a5, 8
	sb a6, 17(s6)
	srli a6, a5, 16
	sb a6, 18(s6)
	srli a6, a5, 24
	sb a6, 19(s6)
	srli a6, a5, 32
	sb a6, 20(s6)
	srli a7, a6, 8
	sb a7, 21(s6)
	srli a7, a6, 16
	sb a7, 22(s6)
	srli a7, a6, 24
	sb a7, 23(s6)
	ld t6, 1496(s2)
	and t6, t6, t4
	lbu a5, 24(s6)
	lbu a6, 25(s6)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(s6)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(s6)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(s6)
	lbu a6, 29(s6)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(s6)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(s6)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor a5, a5, t6
	sb a5, 24(s6)
	srli a6, a5, 8
	sb a6, 25(s6)
	srli a6, a5, 16
	sb a6, 26(s6)
	srli a6, a5, 24
	sb a6, 27(s6)
	srli a6, a5, 32
	sb a6, 28(s6)
	srli a7, a6, 8
	sb a7, 29(s6)
	srli a7, a6, 16
	sb a7, 30(s6)
	srli a7, a6, 24
	sb a7, 31(s6)
	lui t0, 12288
	addiw t0, t0, 0
	sw t0, 1072(s2)
	lui t0, 12288
	addiw t0, t0, 0
	sw t0, 1200(s2)
	lui t0, 12288
	addiw t0, t0, 0
	sw t0, 1328(s2)
	lui t0, 12288
	addiw t0, t0, 0
	sw t0, 1456(s2)
	addi a0, s2, 1024
	addi a1, zero, 128
	addi a2, zero, 96
	addi a3, a0, 64
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash4_n32}
	addi t2, s8, 0
	slli t2, t2, 5
	add t2, t2, s2
	lui t3, 3
	addiw t3, t3, 32
	add t3, t2, t3
	ld t6, 1088(s2)
	sd t6, 0(t3)
	ld t6, 1096(s2)
	sd t6, 8(t3)
	ld t6, 1104(s2)
	sd t6, 16(t3)
	ld t6, 1112(s2)
	sd t6, 24(t3)
	ld t6, 1216(s2)
	sd t6, 32(t3)
	ld t6, 1224(s2)
	sd t6, 40(t3)
	ld t6, 1232(s2)
	sd t6, 48(t3)
	ld t6, 1240(s2)
	sd t6, 56(t3)
	ld t6, 1344(s2)
	sd t6, 64(t3)
	ld t6, 1352(s2)
	sd t6, 72(t3)
	ld t6, 1360(s2)
	sd t6, 80(t3)
	ld t6, 1368(s2)
	sd t6, 88(t3)
	ld t6, 1472(s2)
	sd t6, 96(t3)
	ld t6, 1480(s2)
	sd t6, 104(t3)
	ld t6, 1488(s2)
	sd t6, 112(t3)
	ld t6, 1496(s2)
	sd t6, 120(t3)
	addi s8, s8, 4
	addi t0, s8, -512
	bnez t0, 24b
	addi t2, s6, 32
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
	addi a2, zero, 512
	addi a3, zero, 0
	addi a4, t2, 0
	addi a5, s4, 0
	call {vg_slhdsa_shake_levels_n32}
	srli t2, s7, 9
	slli t2, t2, 5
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
	ld t6, 16(t4)
	sd t6, 16(t3)
	ld t6, 24(t4)
	sd t6, 24(t3)
	addi s7, s7, 512
	lui t2, 4
	addiw t2, t2, 0
	sub t0, s7, t2
	bnez t0, 23b
	lui t3, 3
	addiw t3, t3, 32
	add t3, s2, t3
	lui t4, 7
	addiw t4, t4, 288
	add t4, s2, t4
	addi t5, t3, 1024
25:
	ld t6, 0(t4)
	sd t6, 0(t3)
	addi t4, t4, 8
	addi t3, t3, 8
	bne t3, t5, 25b
	addi t2, s6, 320
	addi t0, zero, 0
	sd t0, 472(s2)
	addi t0, s9, 0
	sd t0, 480(s2)
	addi t0, zero, 3
	sd t0, 488(s2)
	addi t0, s3, 0
	sd t0, 496(s2)
	addi a0, s2, 0
	lui a1, 3
	addiw a1, a1, 32
	add a1, s2, a1
	addi a2, zero, 32
	addi a3, zero, 9
	addi a4, t2, 0
	addi a5, s4, 0
	call {vg_slhdsa_shake_levels_n32}
	addi t2, s5, 0
	slli t2, t2, 5
	add t2, t2, s2
	lui t3, 1
	addiw t3, t3, -544
	add t3, t2, t3
	lui t4, 3
	addiw t4, t4, 32
	add t4, s2, t4
	ld t6, 0(t4)
	sd t6, 0(t3)
	ld t6, 8(t4)
	sd t6, 8(t3)
	ld t6, 16(t4)
	sd t6, 16(t3)
	ld t6, 24(t4)
	sd t6, 24(t3)
	addi t2, s6, 480
	addi s6, t2, 0
	lui t2, 4
	addiw t2, t2, 0
	add s9, s9, t2
	addi s5, s5, 1
	addi t0, s5, -22
	bnez t0, 21b
	lui t2, 1
	addiw t2, t2, -576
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
	addi a2, zero, 768
	addi a3, a0, 64
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash1_n32}
	lui t2, 1
	addiw t2, t2, -544
	add t2, s2, t2
	ld t6, 0(t2)
	sd t6, 960(s2)
	ld t6, 8(t2)
	sd t6, 968(s2)
	ld t6, 16(t2)
	sd t6, 976(s2)
	ld t6, 24(t2)
	sd t6, 984(s2)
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
