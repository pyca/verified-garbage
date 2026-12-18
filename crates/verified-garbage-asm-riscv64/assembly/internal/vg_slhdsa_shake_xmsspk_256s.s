// The functions of `src/internal/vg_slhdsa_shake_xmsspk_256s.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_xmsspk_256s:
	.option push
	.option arch, +m, +c
	sd s2, 128(a0)
	sd s3, 136(a0)
	sd s4, 144(a0)
	sd s5, 152(a0)
	sd s6, 160(a0)
	sd s7, 168(a0)
	sd s8, 176(a0)
	sd s9, 184(a0)
	sd ra, 192(a0)
	addi s2, a0, 0
	addi s3, a1, 0
	addi s4, a2, 0
	addi t4, zero, 0
	addi t3, zero, 15
	addi t1, s2, 0
	addi t6, s2, 0
	addi t5, s2, 32
20:
	lbu t0, 960(t1)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 832(t6)
	sb t0, 833(t6)
	add t4, t4, t2
	add t4, t4, t0
	addi t1, t1, 1
	addi t6, t6, 2
	bne t1, t5, 20b
	addi t5, zero, 960
	sub t5, t5, t4
	srli t2, t5, 8
	and t2, t2, t3
	sb t2, 896(s2)
	srli t2, t5, 4
	and t2, t2, t3
	sb t2, 897(s2)
	and t2, t5, t3
	sb t2, 898(s2)
	addi s5, zero, 0
21:
	add t3, s2, s5
	lbu s6, 832(t3)
	addi t0, zero, 0
	sw t0, 1072(s2)
	srli t0, s3, 24
	sb t0, 1076(s2)
	srli t0, s3, 16
	sb t0, 1077(s2)
	srli t0, s3, 8
	sb t0, 1078(s2)
	srli t0, s3, 0
	sb t0, 1079(s2)
	srli t0, s5, 24
	sb t0, 1080(s2)
	srli t0, s5, 16
	sb t0, 1081(s2)
	srli t0, s5, 8
	sb t0, 1082(s2)
	srli t0, s5, 0
	sb t0, 1083(s2)
	addi t4, s5, 0
	slli t4, t4, 5
	add t4, t4, s4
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
	addi t0, s6, -15
	beqz t0, 22f
23:
	srli t0, s6, 24
	sb t0, 1084(s2)
	srli t0, s6, 16
	sb t0, 1085(s2)
	srli t0, s6, 8
	sb t0, 1086(s2)
	srli t0, s6, 0
	sb t0, 1087(s2)
	addi a0, s2, 1024
	addi a1, zero, 128
	addi a2, zero, 96
	addi a3, a0, 64
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash1_n32}
	addi s6, s6, 1
	addi t0, s6, -15
	bnez t0, 23b
22:
	addi t4, s5, 0
	slli t4, t4, 5
	add t4, t4, s2
	lui a4, 1
	addiw a4, a4, -544
	add a4, t4, a4
	ld t6, 1088(s2)
	sd t6, 0(a4)
	ld t6, 1096(s2)
	sd t6, 8(a4)
	ld t6, 1104(s2)
	sd t6, 16(a4)
	ld t6, 1112(s2)
	sd t6, 24(a4)
	addi s5, s5, 1
	addi t0, s5, -67
	bnez t0, 21b
	lui t2, 1
	addiw t2, t2, -576
	add t2, s2, t2
	lui t0, 4096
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
	lui a2, 1
	addiw a2, a2, -1888
	addi a3, a0, 64
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash1_n32}
	lui t2, 1
	addiw t2, t2, -544
	add t2, s2, t2
	ld t6, 0(t2)
	sd t6, 1088(s2)
	ld t6, 8(t2)
	sd t6, 1096(s2)
	ld t6, 16(t2)
	sd t6, 1104(s2)
	ld t6, 24(t2)
	sd t6, 1112(s2)
	addi s8, zero, 0
	addi s9, s3, 0
24:
	addi t4, s8, 0
	slli t4, t4, 5
	add t4, t4, s4
	lui t5, 1
	addiw t5, t5, -1952
	add t4, t4, t5
	addi t0, zero, 1
	and t0, s9, t0
	beqz t0, 25f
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
	j 26f
25:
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
26:
	lui t0, 8192
	addiw t0, t0, 0
	sw t0, 1072(s2)
	addi t0, zero, 0
	sw t0, 1076(s2)
	addi t2, s8, 1
	srli t0, t2, 24
	sb t0, 1080(s2)
	srli t0, t2, 16
	sb t0, 1081(s2)
	srli t0, t2, 8
	sb t0, 1082(s2)
	srli t0, t2, 0
	sb t0, 1083(s2)
	srli s9, s9, 1
	srli t0, s9, 24
	sb t0, 1084(s2)
	srli t0, s9, 16
	sb t0, 1085(s2)
	srli t0, s9, 8
	sb t0, 1086(s2)
	srli t0, s9, 0
	sb t0, 1087(s2)
	addi a0, s2, 1024
	addi a1, zero, 128
	addi a2, zero, 128
	addi a3, a0, 64
	lui a4, 1
	addiw a4, a4, -2048
	add a4, s2, a4
	call {vg_slhdsa_shake_thash1_n32}
	addi s8, s8, 1
	addi t0, s8, -8
	bnez t0, 24b
	ld t6, 1088(s2)
	sd t6, 960(s2)
	ld t6, 1096(s2)
	sd t6, 968(s2)
	ld t6, 1104(s2)
	sd t6, 976(s2)
	ld t6, 1112(s2)
	sd t6, 984(s2)
	ld s3, 136(s2)
	ld s4, 144(s2)
	ld s5, 152(s2)
	ld s6, 160(s2)
	ld s7, 168(s2)
	ld s8, 176(s2)
	ld s9, 184(s2)
	ld ra, 192(s2)
	ld s2, 128(s2)
	ret
	.p2align 6
	.option pop
