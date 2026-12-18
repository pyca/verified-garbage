// The functions of `src/internal/vg_slhdsa_shake_forspk_256s.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_forspk_256s:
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
	sd s10, 320(a0)
	sd ra, 328(a0)
	addi s2, a0, 0
	addi s4, a1, 0
	addi s3, a2, 0
	lbu t0, 768(s2)
	slli t0, t0, 16
	lbu t2, 769(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 770(s2)
	or t0, t0, t2
	srli t0, t0, 10
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1536(s2)
	lbu t0, 769(s2)
	slli t0, t0, 16
	lbu t2, 770(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 771(s2)
	or t0, t0, t2
	srli t0, t0, 4
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1544(s2)
	lbu t0, 771(s2)
	slli t0, t0, 16
	lbu t2, 772(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 773(s2)
	or t0, t0, t2
	srli t0, t0, 6
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1552(s2)
	lbu t0, 773(s2)
	slli t0, t0, 16
	lbu t2, 774(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 775(s2)
	or t0, t0, t2
	srli t0, t0, 8
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1560(s2)
	lbu t0, 775(s2)
	slli t0, t0, 16
	lbu t2, 776(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 777(s2)
	or t0, t0, t2
	srli t0, t0, 10
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1568(s2)
	lbu t0, 776(s2)
	slli t0, t0, 16
	lbu t2, 777(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 778(s2)
	or t0, t0, t2
	srli t0, t0, 4
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1576(s2)
	lbu t0, 778(s2)
	slli t0, t0, 16
	lbu t2, 779(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 780(s2)
	or t0, t0, t2
	srli t0, t0, 6
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1584(s2)
	lbu t0, 780(s2)
	slli t0, t0, 16
	lbu t2, 781(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 782(s2)
	or t0, t0, t2
	srli t0, t0, 8
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1592(s2)
	lbu t0, 782(s2)
	slli t0, t0, 16
	lbu t2, 783(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 784(s2)
	or t0, t0, t2
	srli t0, t0, 10
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1600(s2)
	lbu t0, 783(s2)
	slli t0, t0, 16
	lbu t2, 784(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 785(s2)
	or t0, t0, t2
	srli t0, t0, 4
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1608(s2)
	lbu t0, 785(s2)
	slli t0, t0, 16
	lbu t2, 786(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 787(s2)
	or t0, t0, t2
	srli t0, t0, 6
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1616(s2)
	lbu t0, 787(s2)
	slli t0, t0, 16
	lbu t2, 788(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 789(s2)
	or t0, t0, t2
	srli t0, t0, 8
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1624(s2)
	lbu t0, 789(s2)
	slli t0, t0, 16
	lbu t2, 790(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 791(s2)
	or t0, t0, t2
	srli t0, t0, 10
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1632(s2)
	lbu t0, 790(s2)
	slli t0, t0, 16
	lbu t2, 791(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 792(s2)
	or t0, t0, t2
	srli t0, t0, 4
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1640(s2)
	lbu t0, 792(s2)
	slli t0, t0, 16
	lbu t2, 793(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 794(s2)
	or t0, t0, t2
	srli t0, t0, 6
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1648(s2)
	lbu t0, 794(s2)
	slli t0, t0, 16
	lbu t2, 795(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 796(s2)
	or t0, t0, t2
	srli t0, t0, 8
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1656(s2)
	lbu t0, 796(s2)
	slli t0, t0, 16
	lbu t2, 797(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 798(s2)
	or t0, t0, t2
	srli t0, t0, 10
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1664(s2)
	lbu t0, 797(s2)
	slli t0, t0, 16
	lbu t2, 798(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 799(s2)
	or t0, t0, t2
	srli t0, t0, 4
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1672(s2)
	lbu t0, 799(s2)
	slli t0, t0, 16
	lbu t2, 800(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 801(s2)
	or t0, t0, t2
	srli t0, t0, 6
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1680(s2)
	lbu t0, 801(s2)
	slli t0, t0, 16
	lbu t2, 802(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 803(s2)
	or t0, t0, t2
	srli t0, t0, 8
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1688(s2)
	lbu t0, 803(s2)
	slli t0, t0, 16
	lbu t2, 804(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 805(s2)
	or t0, t0, t2
	srli t0, t0, 10
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1696(s2)
	lbu t0, 804(s2)
	slli t0, t0, 16
	lbu t2, 805(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 806(s2)
	or t0, t0, t2
	srli t0, t0, 4
	lui t2, 4
	addiw t2, t2, -1
	and t0, t0, t2
	sd t0, 1704(s2)
	addi s5, zero, 0
20:
	addi t2, s5, 0
	addi t5, zero, 21
	sub t5, t5, t2
	srli t5, t5, 63
	addi t6, t2, -21
	addi a4, zero, 0
	sub a4, a4, t5
	and t6, t6, a4
	sub t2, t2, t6
	slli t3, t2, 3
	add t3, t3, s2
	ld t3, 1536(t3)
	slli t5, t2, 14
	add s7, t3, t5
	addi t5, zero, 480
	mul t4, t2, t5
	add t4, t4, s4
	lui t0, 12288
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
	srli t0, s7, 24
	sb t0, 1084(s2)
	srli t0, s7, 16
	sb t0, 1085(s2)
	srli t0, s7, 8
	sb t0, 1086(s2)
	srli t0, s7, 0
	sb t0, 1087(s2)
	lbu a5, 0(t4)
	lbu a6, 1(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t4)
	lbu a6, 5(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1088(s2)
	lbu a5, 8(t4)
	lbu a6, 9(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t4)
	lbu a6, 13(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1096(s2)
	lbu a5, 16(t4)
	lbu a6, 17(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(t4)
	lbu a6, 21(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1104(s2)
	lbu a5, 24(t4)
	lbu a6, 25(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(t4)
	lbu a6, 29(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1112(s2)
	addi t2, s5, 1
	addi t5, zero, 21
	sub t5, t5, t2
	srli t5, t5, 63
	addi t6, t2, -21
	addi a4, zero, 0
	sub a4, a4, t5
	and t6, t6, a4
	sub t2, t2, t6
	slli t3, t2, 3
	add t3, t3, s2
	ld t3, 1536(t3)
	slli t5, t2, 14
	add s8, t3, t5
	addi t5, zero, 480
	mul t4, t2, t5
	add t4, t4, s4
	lui t0, 12288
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
	srli t0, s8, 24
	sb t0, 1212(s2)
	srli t0, s8, 16
	sb t0, 1213(s2)
	srli t0, s8, 8
	sb t0, 1214(s2)
	srli t0, s8, 0
	sb t0, 1215(s2)
	lbu a5, 0(t4)
	lbu a6, 1(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t4)
	lbu a6, 5(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1216(s2)
	lbu a5, 8(t4)
	lbu a6, 9(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t4)
	lbu a6, 13(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1224(s2)
	lbu a5, 16(t4)
	lbu a6, 17(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(t4)
	lbu a6, 21(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1232(s2)
	lbu a5, 24(t4)
	lbu a6, 25(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(t4)
	lbu a6, 29(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1240(s2)
	addi t2, s5, 2
	addi t5, zero, 21
	sub t5, t5, t2
	srli t5, t5, 63
	addi t6, t2, -21
	addi a4, zero, 0
	sub a4, a4, t5
	and t6, t6, a4
	sub t2, t2, t6
	slli t3, t2, 3
	add t3, t3, s2
	ld t3, 1536(t3)
	slli t5, t2, 14
	add s9, t3, t5
	addi t5, zero, 480
	mul t4, t2, t5
	add t4, t4, s4
	lui t0, 12288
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
	srli t0, s9, 24
	sb t0, 1340(s2)
	srli t0, s9, 16
	sb t0, 1341(s2)
	srli t0, s9, 8
	sb t0, 1342(s2)
	srli t0, s9, 0
	sb t0, 1343(s2)
	lbu a5, 0(t4)
	lbu a6, 1(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t4)
	lbu a6, 5(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1344(s2)
	lbu a5, 8(t4)
	lbu a6, 9(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t4)
	lbu a6, 13(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1352(s2)
	lbu a5, 16(t4)
	lbu a6, 17(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(t4)
	lbu a6, 21(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1360(s2)
	lbu a5, 24(t4)
	lbu a6, 25(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(t4)
	lbu a6, 29(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1368(s2)
	addi t2, s5, 3
	addi t5, zero, 21
	sub t5, t5, t2
	srli t5, t5, 63
	addi t6, t2, -21
	addi a4, zero, 0
	sub a4, a4, t5
	and t6, t6, a4
	sub t2, t2, t6
	slli t3, t2, 3
	add t3, t3, s2
	ld t3, 1536(t3)
	slli t5, t2, 14
	add s10, t3, t5
	addi t5, zero, 480
	mul t4, t2, t5
	add t4, t4, s4
	lui t0, 12288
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
	srli t0, s10, 24
	sb t0, 1468(s2)
	srli t0, s10, 16
	sb t0, 1469(s2)
	srli t0, s10, 8
	sb t0, 1470(s2)
	srli t0, s10, 0
	sb t0, 1471(s2)
	lbu a5, 0(t4)
	lbu a6, 1(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t4)
	lbu a6, 5(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1472(s2)
	lbu a5, 8(t4)
	lbu a6, 9(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t4)
	lbu a6, 13(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1480(s2)
	lbu a5, 16(t4)
	lbu a6, 17(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(t4)
	lbu a6, 21(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1488(s2)
	lbu a5, 24(t4)
	lbu a6, 25(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(t4)
	lbu a6, 29(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1496(s2)
	addi a0, s2, 1024
	addi a1, zero, 128
	addi a2, zero, 96
	addi a3, a0, 64
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash4_n32}
	addi s6, zero, 0
21:
	addi t2, s5, 0
	addi t5, zero, 21
	sub t5, t5, t2
	srli t5, t5, 63
	addi t6, t2, -21
	addi a4, zero, 0
	sub a4, a4, t5
	and t6, t6, a4
	sub t2, t2, t6
	addi t5, zero, 480
	mul t4, t2, t5
	add t4, t4, s4
	addi t5, s6, 0
	slli t5, t5, 5
	add t4, t4, t5
	addi t4, t4, 32
	addi t0, zero, 1
	and t0, s7, t0
	beqz t0, 22f
	ld t6, 1088(s2)
	sd t6, 1120(s2)
	ld t6, 1096(s2)
	sd t6, 1128(s2)
	ld t6, 1104(s2)
	sd t6, 1136(s2)
	ld t6, 1112(s2)
	sd t6, 1144(s2)
	lbu a5, 0(t4)
	lbu a6, 1(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t4)
	lbu a6, 5(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1088(s2)
	lbu a5, 8(t4)
	lbu a6, 9(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t4)
	lbu a6, 13(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1096(s2)
	lbu a5, 16(t4)
	lbu a6, 17(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(t4)
	lbu a6, 21(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1104(s2)
	lbu a5, 24(t4)
	lbu a6, 25(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(t4)
	lbu a6, 29(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1112(s2)
	j 23f
22:
	lbu a5, 0(t4)
	lbu a6, 1(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t4)
	lbu a6, 5(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1120(s2)
	lbu a5, 8(t4)
	lbu a6, 9(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t4)
	lbu a6, 13(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1128(s2)
	lbu a5, 16(t4)
	lbu a6, 17(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(t4)
	lbu a6, 21(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1136(s2)
	lbu a5, 24(t4)
	lbu a6, 25(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(t4)
	lbu a6, 29(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1144(s2)
23:
	srli s7, s7, 1
	addi t2, s6, 1
	srli t0, t2, 24
	sb t0, 1080(s2)
	srli t0, t2, 16
	sb t0, 1081(s2)
	srli t0, t2, 8
	sb t0, 1082(s2)
	srli t0, t2, 0
	sb t0, 1083(s2)
	srli t0, s7, 24
	sb t0, 1084(s2)
	srli t0, s7, 16
	sb t0, 1085(s2)
	srli t0, s7, 8
	sb t0, 1086(s2)
	srli t0, s7, 0
	sb t0, 1087(s2)
	addi t2, s5, 1
	addi t5, zero, 21
	sub t5, t5, t2
	srli t5, t5, 63
	addi t6, t2, -21
	addi a4, zero, 0
	sub a4, a4, t5
	and t6, t6, a4
	sub t2, t2, t6
	addi t5, zero, 480
	mul t4, t2, t5
	add t4, t4, s4
	addi t5, s6, 0
	slli t5, t5, 5
	add t4, t4, t5
	addi t4, t4, 32
	addi t0, zero, 1
	and t0, s8, t0
	beqz t0, 24f
	ld t6, 1216(s2)
	sd t6, 1248(s2)
	ld t6, 1224(s2)
	sd t6, 1256(s2)
	ld t6, 1232(s2)
	sd t6, 1264(s2)
	ld t6, 1240(s2)
	sd t6, 1272(s2)
	lbu a5, 0(t4)
	lbu a6, 1(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t4)
	lbu a6, 5(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1216(s2)
	lbu a5, 8(t4)
	lbu a6, 9(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t4)
	lbu a6, 13(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1224(s2)
	lbu a5, 16(t4)
	lbu a6, 17(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(t4)
	lbu a6, 21(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1232(s2)
	lbu a5, 24(t4)
	lbu a6, 25(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(t4)
	lbu a6, 29(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1240(s2)
	j 25f
24:
	lbu a5, 0(t4)
	lbu a6, 1(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t4)
	lbu a6, 5(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1248(s2)
	lbu a5, 8(t4)
	lbu a6, 9(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t4)
	lbu a6, 13(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1256(s2)
	lbu a5, 16(t4)
	lbu a6, 17(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(t4)
	lbu a6, 21(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1264(s2)
	lbu a5, 24(t4)
	lbu a6, 25(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(t4)
	lbu a6, 29(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1272(s2)
25:
	srli s8, s8, 1
	addi t2, s6, 1
	srli t0, t2, 24
	sb t0, 1208(s2)
	srli t0, t2, 16
	sb t0, 1209(s2)
	srli t0, t2, 8
	sb t0, 1210(s2)
	srli t0, t2, 0
	sb t0, 1211(s2)
	srli t0, s8, 24
	sb t0, 1212(s2)
	srli t0, s8, 16
	sb t0, 1213(s2)
	srli t0, s8, 8
	sb t0, 1214(s2)
	srli t0, s8, 0
	sb t0, 1215(s2)
	addi t2, s5, 2
	addi t5, zero, 21
	sub t5, t5, t2
	srli t5, t5, 63
	addi t6, t2, -21
	addi a4, zero, 0
	sub a4, a4, t5
	and t6, t6, a4
	sub t2, t2, t6
	addi t5, zero, 480
	mul t4, t2, t5
	add t4, t4, s4
	addi t5, s6, 0
	slli t5, t5, 5
	add t4, t4, t5
	addi t4, t4, 32
	addi t0, zero, 1
	and t0, s9, t0
	beqz t0, 26f
	ld t6, 1344(s2)
	sd t6, 1376(s2)
	ld t6, 1352(s2)
	sd t6, 1384(s2)
	ld t6, 1360(s2)
	sd t6, 1392(s2)
	ld t6, 1368(s2)
	sd t6, 1400(s2)
	lbu a5, 0(t4)
	lbu a6, 1(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t4)
	lbu a6, 5(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1344(s2)
	lbu a5, 8(t4)
	lbu a6, 9(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t4)
	lbu a6, 13(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1352(s2)
	lbu a5, 16(t4)
	lbu a6, 17(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(t4)
	lbu a6, 21(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1360(s2)
	lbu a5, 24(t4)
	lbu a6, 25(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(t4)
	lbu a6, 29(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1368(s2)
	j 27f
26:
	lbu a5, 0(t4)
	lbu a6, 1(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t4)
	lbu a6, 5(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1376(s2)
	lbu a5, 8(t4)
	lbu a6, 9(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t4)
	lbu a6, 13(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1384(s2)
	lbu a5, 16(t4)
	lbu a6, 17(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(t4)
	lbu a6, 21(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1392(s2)
	lbu a5, 24(t4)
	lbu a6, 25(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(t4)
	lbu a6, 29(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1400(s2)
27:
	srli s9, s9, 1
	addi t2, s6, 1
	srli t0, t2, 24
	sb t0, 1336(s2)
	srli t0, t2, 16
	sb t0, 1337(s2)
	srli t0, t2, 8
	sb t0, 1338(s2)
	srli t0, t2, 0
	sb t0, 1339(s2)
	srli t0, s9, 24
	sb t0, 1340(s2)
	srli t0, s9, 16
	sb t0, 1341(s2)
	srli t0, s9, 8
	sb t0, 1342(s2)
	srli t0, s9, 0
	sb t0, 1343(s2)
	addi t2, s5, 3
	addi t5, zero, 21
	sub t5, t5, t2
	srli t5, t5, 63
	addi t6, t2, -21
	addi a4, zero, 0
	sub a4, a4, t5
	and t6, t6, a4
	sub t2, t2, t6
	addi t5, zero, 480
	mul t4, t2, t5
	add t4, t4, s4
	addi t5, s6, 0
	slli t5, t5, 5
	add t4, t4, t5
	addi t4, t4, 32
	addi t0, zero, 1
	and t0, s10, t0
	beqz t0, 28f
	ld t6, 1472(s2)
	sd t6, 1504(s2)
	ld t6, 1480(s2)
	sd t6, 1512(s2)
	ld t6, 1488(s2)
	sd t6, 1520(s2)
	ld t6, 1496(s2)
	sd t6, 1528(s2)
	lbu a5, 0(t4)
	lbu a6, 1(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t4)
	lbu a6, 5(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1472(s2)
	lbu a5, 8(t4)
	lbu a6, 9(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t4)
	lbu a6, 13(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1480(s2)
	lbu a5, 16(t4)
	lbu a6, 17(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(t4)
	lbu a6, 21(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1488(s2)
	lbu a5, 24(t4)
	lbu a6, 25(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(t4)
	lbu a6, 29(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1496(s2)
	j 29f
28:
	lbu a5, 0(t4)
	lbu a6, 1(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t4)
	lbu a6, 5(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1504(s2)
	lbu a5, 8(t4)
	lbu a6, 9(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t4)
	lbu a6, 13(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1512(s2)
	lbu a5, 16(t4)
	lbu a6, 17(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 18(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 19(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 20(t4)
	lbu a6, 21(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 22(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 23(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1520(s2)
	lbu a5, 24(t4)
	lbu a6, 25(t4)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 26(t4)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 27(t4)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 28(t4)
	lbu a6, 29(t4)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 30(t4)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 31(t4)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 1528(s2)
29:
	srli s10, s10, 1
	addi t2, s6, 1
	srli t0, t2, 24
	sb t0, 1464(s2)
	srli t0, t2, 16
	sb t0, 1465(s2)
	srli t0, t2, 8
	sb t0, 1466(s2)
	srli t0, t2, 0
	sb t0, 1467(s2)
	srli t0, s10, 24
	sb t0, 1468(s2)
	srli t0, s10, 16
	sb t0, 1469(s2)
	srli t0, s10, 8
	sb t0, 1470(s2)
	srli t0, s10, 0
	sb t0, 1471(s2)
	addi a0, s2, 1024
	addi a1, zero, 128
	addi a2, zero, 128
	addi a3, a0, 64
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash4_n32}
	addi s6, s6, 1
	addi t0, s6, -14
	bnez t0, 21b
	addi t2, s5, 0
	addi t5, zero, 21
	sub t5, t5, t2
	srli t5, t5, 63
	addi t6, t2, -21
	addi a4, zero, 0
	sub a4, a4, t5
	and t6, t6, a4
	sub t2, t2, t6
	addi t3, t2, 0
	slli t3, t3, 5
	add t3, t3, s2
	lui t4, 1
	addiw t4, t4, -544
	add t4, t3, t4
	ld t6, 1088(s2)
	sd t6, 0(t4)
	ld t6, 1096(s2)
	sd t6, 8(t4)
	ld t6, 1104(s2)
	sd t6, 16(t4)
	ld t6, 1112(s2)
	sd t6, 24(t4)
	addi t2, s5, 1
	addi t5, zero, 21
	sub t5, t5, t2
	srli t5, t5, 63
	addi t6, t2, -21
	addi a4, zero, 0
	sub a4, a4, t5
	and t6, t6, a4
	sub t2, t2, t6
	addi t3, t2, 0
	slli t3, t3, 5
	add t3, t3, s2
	lui t4, 1
	addiw t4, t4, -544
	add t4, t3, t4
	ld t6, 1216(s2)
	sd t6, 0(t4)
	ld t6, 1224(s2)
	sd t6, 8(t4)
	ld t6, 1232(s2)
	sd t6, 16(t4)
	ld t6, 1240(s2)
	sd t6, 24(t4)
	addi t2, s5, 2
	addi t5, zero, 21
	sub t5, t5, t2
	srli t5, t5, 63
	addi t6, t2, -21
	addi a4, zero, 0
	sub a4, a4, t5
	and t6, t6, a4
	sub t2, t2, t6
	addi t3, t2, 0
	slli t3, t3, 5
	add t3, t3, s2
	lui t4, 1
	addiw t4, t4, -544
	add t4, t3, t4
	ld t6, 1344(s2)
	sd t6, 0(t4)
	ld t6, 1352(s2)
	sd t6, 8(t4)
	ld t6, 1360(s2)
	sd t6, 16(t4)
	ld t6, 1368(s2)
	sd t6, 24(t4)
	addi t2, s5, 3
	addi t5, zero, 21
	sub t5, t5, t2
	srli t5, t5, 63
	addi t6, t2, -21
	addi a4, zero, 0
	sub a4, a4, t5
	and t6, t6, a4
	sub t2, t2, t6
	addi t3, t2, 0
	slli t3, t3, 5
	add t3, t3, s2
	lui t4, 1
	addiw t4, t4, -544
	add t4, t3, t4
	ld t6, 1472(s2)
	sd t6, 0(t4)
	ld t6, 1480(s2)
	sd t6, 8(t4)
	ld t6, 1488(s2)
	sd t6, 16(t4)
	ld t6, 1496(s2)
	sd t6, 24(t4)
	addi s5, s5, 4
	addi t0, s5, -22
	srli t0, t0, 63
	bnez t0, 20b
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
	ld s10, 320(s2)
	ld ra, 328(s2)
	ld s2, 256(s2)
	ret
	.p2align 6
	.option pop
