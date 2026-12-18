// The functions of `src/internal/vg_slhdsa_shake_wots4_n16.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_wots4_n16:
	.option push
	.option arch, +m, +c
	sd s2, 0(a0)
	sd s3, 8(a0)
	sd s4, 16(a0)
	sd s5, 24(a0)
	sd s6, 32(a0)
	sd s7, 40(a0)
	sd ra, 48(a0)
	addi s2, a0, 0
	addi s3, a1, 0
	addi s6, a2, 0
	addi s7, a3, 0
	addi t1, s3, 0
	srli t0, t1, 24
	sb t0, 1060(s2)
	srli t0, t1, 16
	sb t0, 1061(s2)
	srli t0, t1, 8
	sb t0, 1062(s2)
	srli t0, t1, 0
	sb t0, 1063(s2)
	lui t2, 1
	addiw t2, t2, -592
	add t2, s2, t2
	srli t0, t1, 24
	sb t0, 20(t2)
	srli t0, t1, 16
	sb t0, 21(t2)
	srli t0, t1, 8
	sb t0, 22(t2)
	srli t0, t1, 0
	sb t0, 23(t2)
	lui t0, 4096
	addiw t0, t0, 0
	sw t0, 16(t2)
	addi t0, zero, 0
	sw t0, 24(t2)
	addi t0, zero, 0
	sw t0, 28(t2)
	addi t1, s3, 1
	srli t0, t1, 24
	sb t0, 1188(s2)
	srli t0, t1, 16
	sb t0, 1189(s2)
	srli t0, t1, 8
	sb t0, 1190(s2)
	srli t0, t1, 0
	sb t0, 1191(s2)
	lui t2, 1
	addiw t2, t2, 1616
	add t2, s2, t2
	srli t0, t1, 24
	sb t0, 20(t2)
	srli t0, t1, 16
	sb t0, 21(t2)
	srli t0, t1, 8
	sb t0, 22(t2)
	srli t0, t1, 0
	sb t0, 23(t2)
	lui t0, 4096
	addiw t0, t0, 0
	sw t0, 16(t2)
	addi t0, zero, 0
	sw t0, 24(t2)
	addi t0, zero, 0
	sw t0, 28(t2)
	addi t1, s3, 2
	srli t0, t1, 24
	sb t0, 1316(s2)
	srli t0, t1, 16
	sb t0, 1317(s2)
	srli t0, t1, 8
	sb t0, 1318(s2)
	srli t0, t1, 0
	sb t0, 1319(s2)
	lui t2, 2
	addiw t2, t2, -272
	add t2, s2, t2
	srli t0, t1, 24
	sb t0, 20(t2)
	srli t0, t1, 16
	sb t0, 21(t2)
	srli t0, t1, 8
	sb t0, 22(t2)
	srli t0, t1, 0
	sb t0, 23(t2)
	lui t0, 4096
	addiw t0, t0, 0
	sw t0, 16(t2)
	addi t0, zero, 0
	sw t0, 24(t2)
	addi t0, zero, 0
	sw t0, 28(t2)
	addi t1, s3, 3
	srli t0, t1, 24
	sb t0, 1444(s2)
	srli t0, t1, 16
	sb t0, 1445(s2)
	srli t0, t1, 8
	sb t0, 1446(s2)
	srli t0, t1, 0
	sb t0, 1447(s2)
	lui t2, 2
	addiw t2, t2, 1936
	add t2, s2, t2
	srli t0, t1, 24
	sb t0, 20(t2)
	srli t0, t1, 16
	sb t0, 21(t2)
	srli t0, t1, 8
	sb t0, 22(t2)
	srli t0, t1, 0
	sb t0, 23(t2)
	lui t0, 4096
	addiw t0, t0, 0
	sw t0, 16(t2)
	addi t0, zero, 0
	sw t0, 24(t2)
	addi t0, zero, 0
	sw t0, 28(t2)
	addi s4, zero, 0
20:
	lui t0, 20480
	addiw t0, t0, 0
	sw t0, 1056(s2)
	srli t0, s4, 24
	sb t0, 1064(s2)
	srli t0, s4, 16
	sb t0, 1065(s2)
	srli t0, s4, 8
	sb t0, 1066(s2)
	srli t0, s4, 0
	sb t0, 1067(s2)
	addi t0, zero, 0
	sw t0, 1068(s2)
	ld t6, 640(s2)
	sd t6, 1072(s2)
	ld t6, 648(s2)
	sd t6, 1080(s2)
	lui t0, 20480
	addiw t0, t0, 0
	sw t0, 1184(s2)
	srli t0, s4, 24
	sb t0, 1192(s2)
	srli t0, s4, 16
	sb t0, 1193(s2)
	srli t0, s4, 8
	sb t0, 1194(s2)
	srli t0, s4, 0
	sb t0, 1195(s2)
	addi t0, zero, 0
	sw t0, 1196(s2)
	ld t6, 640(s2)
	sd t6, 1200(s2)
	ld t6, 648(s2)
	sd t6, 1208(s2)
	lui t0, 20480
	addiw t0, t0, 0
	sw t0, 1312(s2)
	srli t0, s4, 24
	sb t0, 1320(s2)
	srli t0, s4, 16
	sb t0, 1321(s2)
	srli t0, s4, 8
	sb t0, 1322(s2)
	srli t0, s4, 0
	sb t0, 1323(s2)
	addi t0, zero, 0
	sw t0, 1324(s2)
	ld t6, 640(s2)
	sd t6, 1328(s2)
	ld t6, 648(s2)
	sd t6, 1336(s2)
	lui t0, 20480
	addiw t0, t0, 0
	sw t0, 1440(s2)
	srli t0, s4, 24
	sb t0, 1448(s2)
	srli t0, s4, 16
	sb t0, 1449(s2)
	srli t0, s4, 8
	sb t0, 1450(s2)
	srli t0, s4, 0
	sb t0, 1451(s2)
	addi t0, zero, 0
	sw t0, 1452(s2)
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
	addi t0, zero, 0
	sw t0, 1056(s2)
	addi t0, zero, 0
	sw t0, 1184(s2)
	addi t0, zero, 0
	sw t0, 1312(s2)
	addi t0, zero, 0
	sw t0, 1440(s2)
	addi s5, zero, 0
21:
	add t0, s2, s4
	lbu t0, 832(t0)
	xor t2, s5, t0
	addi t3, s4, 0
	slli t3, t3, 4
	add t3, t3, s7
	addi t4, s3, 0
	xor t4, t4, s6
	or t4, t4, t2
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1072(s2)
	lbu a5, 0(t3)
	lbu a6, 1(t3)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t3)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t3)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t3)
	lbu a6, 5(t3)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t3)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t3)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor t6, t6, a5
	and t6, t6, t4
	xor a5, a5, t6
	sb a5, 0(t3)
	srli a6, a5, 8
	sb a6, 1(t3)
	srli a6, a5, 16
	sb a6, 2(t3)
	srli a6, a5, 24
	sb a6, 3(t3)
	srli a6, a5, 32
	sb a6, 4(t3)
	srli a7, a6, 8
	sb a7, 5(t3)
	srli a7, a6, 16
	sb a7, 6(t3)
	srli a7, a6, 24
	sb a7, 7(t3)
	ld t6, 1080(s2)
	lbu a5, 8(t3)
	lbu a6, 9(t3)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t3)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t3)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t3)
	lbu a6, 13(t3)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t3)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t3)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor t6, t6, a5
	and t6, t6, t4
	xor a5, a5, t6
	sb a5, 8(t3)
	srli a6, a5, 8
	sb a6, 9(t3)
	srli a6, a5, 16
	sb a6, 10(t3)
	srli a6, a5, 24
	sb a6, 11(t3)
	srli a6, a5, 32
	sb a6, 12(t3)
	srli a7, a6, 8
	sb a7, 13(t3)
	srli a7, a6, 16
	sb a7, 14(t3)
	srli a7, a6, 24
	sb a7, 15(t3)
	addi t4, s3, 1
	xor t4, t4, s6
	or t4, t4, t2
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1200(s2)
	lbu a5, 0(t3)
	lbu a6, 1(t3)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t3)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t3)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t3)
	lbu a6, 5(t3)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t3)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t3)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor t6, t6, a5
	and t6, t6, t4
	xor a5, a5, t6
	sb a5, 0(t3)
	srli a6, a5, 8
	sb a6, 1(t3)
	srli a6, a5, 16
	sb a6, 2(t3)
	srli a6, a5, 24
	sb a6, 3(t3)
	srli a6, a5, 32
	sb a6, 4(t3)
	srli a7, a6, 8
	sb a7, 5(t3)
	srli a7, a6, 16
	sb a7, 6(t3)
	srli a7, a6, 24
	sb a7, 7(t3)
	ld t6, 1208(s2)
	lbu a5, 8(t3)
	lbu a6, 9(t3)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t3)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t3)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t3)
	lbu a6, 13(t3)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t3)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t3)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor t6, t6, a5
	and t6, t6, t4
	xor a5, a5, t6
	sb a5, 8(t3)
	srli a6, a5, 8
	sb a6, 9(t3)
	srli a6, a5, 16
	sb a6, 10(t3)
	srli a6, a5, 24
	sb a6, 11(t3)
	srli a6, a5, 32
	sb a6, 12(t3)
	srli a7, a6, 8
	sb a7, 13(t3)
	srli a7, a6, 16
	sb a7, 14(t3)
	srli a7, a6, 24
	sb a7, 15(t3)
	addi t4, s3, 2
	xor t4, t4, s6
	or t4, t4, t2
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1328(s2)
	lbu a5, 0(t3)
	lbu a6, 1(t3)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t3)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t3)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t3)
	lbu a6, 5(t3)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t3)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t3)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor t6, t6, a5
	and t6, t6, t4
	xor a5, a5, t6
	sb a5, 0(t3)
	srli a6, a5, 8
	sb a6, 1(t3)
	srli a6, a5, 16
	sb a6, 2(t3)
	srli a6, a5, 24
	sb a6, 3(t3)
	srli a6, a5, 32
	sb a6, 4(t3)
	srli a7, a6, 8
	sb a7, 5(t3)
	srli a7, a6, 16
	sb a7, 6(t3)
	srli a7, a6, 24
	sb a7, 7(t3)
	ld t6, 1336(s2)
	lbu a5, 8(t3)
	lbu a6, 9(t3)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t3)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t3)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t3)
	lbu a6, 13(t3)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t3)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t3)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor t6, t6, a5
	and t6, t6, t4
	xor a5, a5, t6
	sb a5, 8(t3)
	srli a6, a5, 8
	sb a6, 9(t3)
	srli a6, a5, 16
	sb a6, 10(t3)
	srli a6, a5, 24
	sb a6, 11(t3)
	srli a6, a5, 32
	sb a6, 12(t3)
	srli a7, a6, 8
	sb a7, 13(t3)
	srli a7, a6, 16
	sb a7, 14(t3)
	srli a7, a6, 24
	sb a7, 15(t3)
	addi t4, s3, 3
	xor t4, t4, s6
	or t4, t4, t2
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1456(s2)
	lbu a5, 0(t3)
	lbu a6, 1(t3)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t3)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t3)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t3)
	lbu a6, 5(t3)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t3)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t3)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor t6, t6, a5
	and t6, t6, t4
	xor a5, a5, t6
	sb a5, 0(t3)
	srli a6, a5, 8
	sb a6, 1(t3)
	srli a6, a5, 16
	sb a6, 2(t3)
	srli a6, a5, 24
	sb a6, 3(t3)
	srli a6, a5, 32
	sb a6, 4(t3)
	srli a7, a6, 8
	sb a7, 5(t3)
	srli a7, a6, 16
	sb a7, 6(t3)
	srli a7, a6, 24
	sb a7, 7(t3)
	ld t6, 1464(s2)
	lbu a5, 8(t3)
	lbu a6, 9(t3)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t3)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t3)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t3)
	lbu a6, 13(t3)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t3)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t3)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor t6, t6, a5
	and t6, t6, t4
	xor a5, a5, t6
	sb a5, 8(t3)
	srli a6, a5, 8
	sb a6, 9(t3)
	srli a6, a5, 16
	sb a6, 10(t3)
	srli a6, a5, 24
	sb a6, 11(t3)
	srli a6, a5, 32
	sb a6, 12(t3)
	srli a7, a6, 8
	sb a7, 13(t3)
	srli a7, a6, 16
	sb a7, 14(t3)
	srli a7, a6, 24
	sb a7, 15(t3)
	srli t0, s5, 24
	sb t0, 1068(s2)
	srli t0, s5, 16
	sb t0, 1069(s2)
	srli t0, s5, 8
	sb t0, 1070(s2)
	srli t0, s5, 0
	sb t0, 1071(s2)
	srli t0, s5, 24
	sb t0, 1196(s2)
	srli t0, s5, 16
	sb t0, 1197(s2)
	srli t0, s5, 8
	sb t0, 1198(s2)
	srli t0, s5, 0
	sb t0, 1199(s2)
	srli t0, s5, 24
	sb t0, 1324(s2)
	srli t0, s5, 16
	sb t0, 1325(s2)
	srli t0, s5, 8
	sb t0, 1326(s2)
	srli t0, s5, 0
	sb t0, 1327(s2)
	srli t0, s5, 24
	sb t0, 1452(s2)
	srli t0, s5, 16
	sb t0, 1453(s2)
	srli t0, s5, 8
	sb t0, 1454(s2)
	srli t0, s5, 0
	sb t0, 1455(s2)
	addi a0, s2, 1024
	addi a1, zero, 128
	addi a2, zero, 64
	addi a3, a0, 48
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash4_n16}
	addi s5, s5, 1
	addi t0, s5, -15
	bnez t0, 21b
	add t0, s2, s4
	lbu t0, 832(t0)
	xor t2, s5, t0
	addi t3, s4, 0
	slli t3, t3, 4
	add t3, t3, s7
	addi t4, s3, 0
	xor t4, t4, s6
	or t4, t4, t2
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1072(s2)
	lbu a5, 0(t3)
	lbu a6, 1(t3)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t3)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t3)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t3)
	lbu a6, 5(t3)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t3)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t3)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor t6, t6, a5
	and t6, t6, t4
	xor a5, a5, t6
	sb a5, 0(t3)
	srli a6, a5, 8
	sb a6, 1(t3)
	srli a6, a5, 16
	sb a6, 2(t3)
	srli a6, a5, 24
	sb a6, 3(t3)
	srli a6, a5, 32
	sb a6, 4(t3)
	srli a7, a6, 8
	sb a7, 5(t3)
	srli a7, a6, 16
	sb a7, 6(t3)
	srli a7, a6, 24
	sb a7, 7(t3)
	ld t6, 1080(s2)
	lbu a5, 8(t3)
	lbu a6, 9(t3)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t3)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t3)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t3)
	lbu a6, 13(t3)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t3)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t3)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor t6, t6, a5
	and t6, t6, t4
	xor a5, a5, t6
	sb a5, 8(t3)
	srli a6, a5, 8
	sb a6, 9(t3)
	srli a6, a5, 16
	sb a6, 10(t3)
	srli a6, a5, 24
	sb a6, 11(t3)
	srli a6, a5, 32
	sb a6, 12(t3)
	srli a7, a6, 8
	sb a7, 13(t3)
	srli a7, a6, 16
	sb a7, 14(t3)
	srli a7, a6, 24
	sb a7, 15(t3)
	addi t4, s3, 1
	xor t4, t4, s6
	or t4, t4, t2
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1200(s2)
	lbu a5, 0(t3)
	lbu a6, 1(t3)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t3)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t3)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t3)
	lbu a6, 5(t3)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t3)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t3)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor t6, t6, a5
	and t6, t6, t4
	xor a5, a5, t6
	sb a5, 0(t3)
	srli a6, a5, 8
	sb a6, 1(t3)
	srli a6, a5, 16
	sb a6, 2(t3)
	srli a6, a5, 24
	sb a6, 3(t3)
	srli a6, a5, 32
	sb a6, 4(t3)
	srli a7, a6, 8
	sb a7, 5(t3)
	srli a7, a6, 16
	sb a7, 6(t3)
	srli a7, a6, 24
	sb a7, 7(t3)
	ld t6, 1208(s2)
	lbu a5, 8(t3)
	lbu a6, 9(t3)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t3)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t3)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t3)
	lbu a6, 13(t3)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t3)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t3)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor t6, t6, a5
	and t6, t6, t4
	xor a5, a5, t6
	sb a5, 8(t3)
	srli a6, a5, 8
	sb a6, 9(t3)
	srli a6, a5, 16
	sb a6, 10(t3)
	srli a6, a5, 24
	sb a6, 11(t3)
	srli a6, a5, 32
	sb a6, 12(t3)
	srli a7, a6, 8
	sb a7, 13(t3)
	srli a7, a6, 16
	sb a7, 14(t3)
	srli a7, a6, 24
	sb a7, 15(t3)
	addi t4, s3, 2
	xor t4, t4, s6
	or t4, t4, t2
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1328(s2)
	lbu a5, 0(t3)
	lbu a6, 1(t3)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t3)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t3)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t3)
	lbu a6, 5(t3)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t3)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t3)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor t6, t6, a5
	and t6, t6, t4
	xor a5, a5, t6
	sb a5, 0(t3)
	srli a6, a5, 8
	sb a6, 1(t3)
	srli a6, a5, 16
	sb a6, 2(t3)
	srli a6, a5, 24
	sb a6, 3(t3)
	srli a6, a5, 32
	sb a6, 4(t3)
	srli a7, a6, 8
	sb a7, 5(t3)
	srli a7, a6, 16
	sb a7, 6(t3)
	srli a7, a6, 24
	sb a7, 7(t3)
	ld t6, 1336(s2)
	lbu a5, 8(t3)
	lbu a6, 9(t3)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t3)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t3)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t3)
	lbu a6, 13(t3)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t3)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t3)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor t6, t6, a5
	and t6, t6, t4
	xor a5, a5, t6
	sb a5, 8(t3)
	srli a6, a5, 8
	sb a6, 9(t3)
	srli a6, a5, 16
	sb a6, 10(t3)
	srli a6, a5, 24
	sb a6, 11(t3)
	srli a6, a5, 32
	sb a6, 12(t3)
	srli a7, a6, 8
	sb a7, 13(t3)
	srli a7, a6, 16
	sb a7, 14(t3)
	srli a7, a6, 24
	sb a7, 15(t3)
	addi t4, s3, 3
	xor t4, t4, s6
	or t4, t4, t2
	addi t4, t4, -1
	srli t4, t4, 63
	addi t5, zero, 0
	sub t4, t5, t4
	ld t6, 1456(s2)
	lbu a5, 0(t3)
	lbu a6, 1(t3)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(t3)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(t3)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(t3)
	lbu a6, 5(t3)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(t3)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(t3)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor t6, t6, a5
	and t6, t6, t4
	xor a5, a5, t6
	sb a5, 0(t3)
	srli a6, a5, 8
	sb a6, 1(t3)
	srli a6, a5, 16
	sb a6, 2(t3)
	srli a6, a5, 24
	sb a6, 3(t3)
	srli a6, a5, 32
	sb a6, 4(t3)
	srli a7, a6, 8
	sb a7, 5(t3)
	srli a7, a6, 16
	sb a7, 6(t3)
	srli a7, a6, 24
	sb a7, 7(t3)
	ld t6, 1464(s2)
	lbu a5, 8(t3)
	lbu a6, 9(t3)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(t3)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(t3)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(t3)
	lbu a6, 13(t3)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(t3)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(t3)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	xor t6, t6, a5
	and t6, t6, t4
	xor a5, a5, t6
	sb a5, 8(t3)
	srli a6, a5, 8
	sb a6, 9(t3)
	srli a6, a5, 16
	sb a6, 10(t3)
	srli a6, a5, 24
	sb a6, 11(t3)
	srli a6, a5, 32
	sb a6, 12(t3)
	srli a7, a6, 8
	sb a7, 13(t3)
	srli a7, a6, 16
	sb a7, 14(t3)
	srli a7, a6, 24
	sb a7, 15(t3)
	addi t2, s4, 0
	slli t2, t2, 4
	add t2, t2, s2
	lui t3, 1
	addiw t3, t3, -560
	add t3, t2, t3
	ld t6, 1072(s2)
	sd t6, 0(t3)
	ld t6, 1080(s2)
	sd t6, 8(t3)
	lui t3, 1
	addiw t3, t3, 1648
	add t3, t2, t3
	ld t6, 1200(s2)
	sd t6, 0(t3)
	ld t6, 1208(s2)
	sd t6, 8(t3)
	lui t3, 2
	addiw t3, t3, -240
	add t3, t2, t3
	ld t6, 1328(s2)
	sd t6, 0(t3)
	ld t6, 1336(s2)
	sd t6, 8(t3)
	lui t3, 2
	addiw t3, t3, 1968
	add t3, t2, t3
	ld t6, 1456(s2)
	sd t6, 0(t3)
	ld t6, 1464(s2)
	sd t6, 8(t3)
	addi s4, s4, 1
	addi t0, s4, -35
	bnez t0, 20b
	lui a0, 1
	addiw a0, a0, -608
	add a0, s2, a0
	lui a1, 1
	addiw a1, a1, -1888
	addi a2, zero, 608
	addi a3, a0, 48
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash4_n16}
	addi t2, s3, 0
	slli t2, t2, 4
	add t2, t2, s2
	lui t3, 3
	addiw t3, t3, 32
	add t3, t2, t3
	lui t4, 1
	addiw t4, t4, -560
	add t4, s2, t4
	ld t6, 0(t4)
	sd t6, 0(t3)
	ld t6, 8(t4)
	sd t6, 8(t3)
	lui t4, 1
	addiw t4, t4, 1648
	add t4, s2, t4
	ld t6, 0(t4)
	sd t6, 16(t3)
	ld t6, 8(t4)
	sd t6, 24(t3)
	lui t4, 2
	addiw t4, t4, -240
	add t4, s2, t4
	ld t6, 0(t4)
	sd t6, 32(t3)
	ld t6, 8(t4)
	sd t6, 40(t3)
	lui t4, 2
	addiw t4, t4, 1968
	add t4, s2, t4
	ld t6, 0(t4)
	sd t6, 48(t3)
	ld t6, 8(t4)
	sd t6, 56(t3)
	ld s3, 8(s2)
	ld s4, 16(s2)
	ld s5, 24(s2)
	ld s6, 32(s2)
	ld s7, 40(s2)
	ld ra, 48(s2)
	ld s2, 0(s2)
	ret
	.p2align 6
	.option pop
