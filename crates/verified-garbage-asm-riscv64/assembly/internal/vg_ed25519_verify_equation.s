// The functions of `src/internal/vg_ed25519_verify_equation.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_verify_equation:
	.option push
	.option arch, +m, +c
	sd s0, 1024(a3)
	sd s1, 1032(a3)
	sd s2, 1040(a3)
	sd s3, 1048(a3)
	sd s4, 1056(a3)
	sd s5, 1064(a3)
	sd s6, 1072(a3)
	sd s7, 1080(a3)
	sd s8, 1088(a3)
	sd s9, 1096(a3)
	sd s10, 1104(a3)
	sd s11, 1112(a3)
	sd ra, 1120(a3)
	addi s9, a0, 0
	addi s10, a1, 0
	addi s11, a2, 0
	addi s0, s10, 32
	lbu a4, 0(s0)
	lbu a5, 1(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 2(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 3(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 160(a3)
	lbu a4, 4(s0)
	lbu a5, 5(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 6(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 7(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 164(a3)
	lbu a4, 8(s0)
	lbu a5, 9(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 10(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 11(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 168(a3)
	lbu a4, 12(s0)
	lbu a5, 13(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 14(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 15(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 172(a3)
	lbu a4, 16(s0)
	lbu a5, 17(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 18(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 19(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 176(a3)
	lbu a4, 20(s0)
	lbu a5, 21(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 22(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 23(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 180(a3)
	lbu a4, 24(s0)
	lbu a5, 25(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 26(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 27(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 184(a3)
	lbu a4, 28(s0)
	lbu a5, 29(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 30(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 31(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 188(a3)
	addi a5, zero, 1
	lwu a4, 160(a3)
	lui a2, 667811
	addiw a2, a2, -1006
	slli a2, a2, 32
	srli a2, a2, 32
	add a4, a4, a2
	add a4, a4, a5
	sw a4, 192(a3)
	srli a5, a4, 32
	lwu a4, 164(a3)
	lui a2, 687834
	addiw a2, a2, -795
	slli a2, a2, 32
	srli a2, a2, 32
	add a4, a4, a2
	add a4, a4, a5
	sw a4, 196(a3)
	srli a5, a4, 32
	lwu a4, 168(a3)
	lui a2, 381062
	addiw a2, a2, 809
	slli a2, a2, 32
	srli a2, a2, 32
	add a4, a4, a2
	add a4, a4, a5
	sw a4, 200(a3)
	srli a5, a4, 32
	lwu a4, 172(a3)
	lui a2, 963088
	addiw a2, a2, 1569
	slli a2, a2, 32
	srli a2, a2, 32
	add a4, a4, a2
	add a4, a4, a5
	sw a4, 204(a3)
	srli a5, a4, 32
	lwu a4, 176(a3)
	lui a2, 0
	addiw a2, a2, -1
	slli a2, a2, 32
	srli a2, a2, 32
	add a4, a4, a2
	add a4, a4, a5
	sw a4, 208(a3)
	srli a5, a4, 32
	lwu a4, 180(a3)
	lui a2, 0
	addiw a2, a2, -1
	slli a2, a2, 32
	srli a2, a2, 32
	add a4, a4, a2
	add a4, a4, a5
	sw a4, 212(a3)
	srli a5, a4, 32
	lwu a4, 184(a3)
	lui a2, 0
	addiw a2, a2, -1
	slli a2, a2, 32
	srli a2, a2, 32
	add a4, a4, a2
	add a4, a4, a5
	sw a4, 216(a3)
	srli a5, a4, 32
	lwu a4, 188(a3)
	lui a2, 983040
	addiw a2, a2, -1
	slli a2, a2, 32
	srli a2, a2, 32
	add a4, a4, a2
	add a4, a4, a5
	sw a4, 220(a3)
	srli a5, a4, 32
	beqz a5, 20f
	addi s3, zero, 0
	j 21f
20:
	addi a4, zero, 0
	addi a5, a3, 704
22:
	addi a5, a5, -32
	sd a4, 64(a5)
	sd a4, 72(a5)
	sd a4, 80(a5)
	sd a4, 88(a5)
	bne a5, a3, 22b
	addi s7, s9, 0
	lui s8, 2
	addiw s8, s8, -416
	addi s4, zero, 1
23:
	addi s0, s7, 0
	lbu a4, 0(s0)
	lbu a5, 1(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 2(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 3(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 96(a3)
	lbu a4, 4(s0)
	lbu a5, 5(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 6(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 7(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 100(a3)
	lbu a4, 8(s0)
	lbu a5, 9(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 10(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 11(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 104(a3)
	lbu a4, 12(s0)
	lbu a5, 13(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 14(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 15(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 108(a3)
	lbu a4, 16(s0)
	lbu a5, 17(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 18(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 19(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 112(a3)
	lbu a4, 20(s0)
	lbu a5, 21(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 22(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 23(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 116(a3)
	lbu a4, 24(s0)
	lbu a5, 25(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 26(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 27(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 120(a3)
	lbu a4, 28(s0)
	lbu a5, 29(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 30(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 31(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 124(a3)
	lwu a4, 124(a3)
	srli a5, a4, 31
	sw a5, 24(a3)
	slli a4, a4, 33
	srli a4, a4, 33
	sw a4, 124(a3)
	lwu a4, 96(a3)
	sw a4, 864(a3)
	lwu a4, 100(a3)
	sw a4, 868(a3)
	lwu a4, 104(a3)
	sw a4, 872(a3)
	lwu a4, 108(a3)
	sw a4, 876(a3)
	lwu a4, 112(a3)
	sw a4, 880(a3)
	lwu a4, 116(a3)
	sw a4, 884(a3)
	lwu a4, 120(a3)
	sw a4, 888(a3)
	lwu a4, 124(a3)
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
	addi a2, zero, 0
	lwu a4, 96(a3)
	lwu a5, 864(a3)
	xor a4, a4, a5
	or a2, a2, a4
	lwu a4, 100(a3)
	lwu a5, 868(a3)
	xor a4, a4, a5
	or a2, a2, a4
	lwu a4, 104(a3)
	lwu a5, 872(a3)
	xor a4, a4, a5
	or a2, a2, a4
	lwu a4, 108(a3)
	lwu a5, 876(a3)
	xor a4, a4, a5
	or a2, a2, a4
	lwu a4, 112(a3)
	lwu a5, 880(a3)
	xor a4, a4, a5
	or a2, a2, a4
	lwu a4, 116(a3)
	lwu a5, 884(a3)
	xor a4, a4, a5
	or a2, a2, a4
	lwu a4, 120(a3)
	lwu a5, 888(a3)
	xor a4, a4, a5
	or a2, a2, a4
	lwu a4, 124(a3)
	lwu a5, 892(a3)
	xor a4, a4, a5
	or a2, a2, a4
	beqz a2, 24f
	addi s3, zero, 0
	j 25f
24:
	lui a4, 79256
	addiw a4, a4, -1885
	sw a4, 576(a3)
	lui a4, 482997
	addiw a4, a4, -566
	sw a4, 580(a3)
	lui a4, 267294
	addiw a4, a4, -1877
	sw a4, 584(a3)
	lui a4, 1793
	addiw a4, a4, -1459
	sw a4, 588(a3)
	lui a4, 489375
	addiw a4, a4, -1896
	sw a4, 592(a3)
	lui a4, 576628
	addiw a4, a4, 121
	sw a4, 596(a3)
	lui a4, 177920
	addiw a4, a4, -397
	sw a4, 600(a3)
	lui a4, 335927
	addiw a4, a4, -786
	sw a4, 604(a3)
	lui a4, 0
	addiw a4, a4, 1
	sw a4, 192(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 196(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 200(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 204(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 208(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 212(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 216(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 220(a3)
	addi a0, a3, 0
	addi a1, zero, 224
	addi a2, zero, 96
	addi a3, zero, 96
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	ld t3, 224(a3)
	ld a7, 192(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 232(a3)
	ld a7, 200(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 240(a3)
	ld a7, 208(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 248(a3)
	ld a7, 216(a3)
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
	sd t3, 256(a3)
	sd t4, 264(a3)
	sd t5, 272(a3)
	sd t6, 280(a3)
	addi a0, a3, 0
	addi a1, zero, 288
	addi a2, zero, 576
	addi a3, zero, 96
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi a0, a3, 0
	addi a1, zero, 288
	addi a2, zero, 288
	addi a3, zero, 96
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	ld t3, 288(a3)
	ld a7, 192(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 296(a3)
	ld a7, 200(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	ld t5, 304(a3)
	ld a7, 208(a3)
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 312(a3)
	ld a7, 216(a3)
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
	sd t3, 288(a3)
	sd t4, 296(a3)
	sd t5, 304(a3)
	sd t6, 312(a3)
	addi a0, a3, 0
	addi a1, zero, 320
	addi a2, zero, 288
	addi a3, zero, 288
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi a0, a3, 0
	addi a1, zero, 352
	addi a2, zero, 320
	addi a3, zero, 288
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi a0, a3, 0
	addi a1, zero, 384
	addi a2, zero, 352
	addi a3, zero, 352
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi a0, a3, 0
	addi a1, zero, 384
	addi a2, zero, 384
	addi a3, zero, 288
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi a0, a3, 0
	addi a1, zero, 128
	addi a2, zero, 256
	addi a3, zero, 384
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi a0, a3, 0
	call {vg_gf25519_r32_pow250}
	addi a3, a0, 0
	addi t1, zero, 2
26:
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
	bnez t1, 26b
	addi a0, a3, 0
	addi a1, zero, 544
	addi a2, zero, 544
	addi a3, zero, 128
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 224(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 228(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 232(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 236(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 240(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 244(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 248(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 252(a3)
	ld t3, 224(a3)
	ld a7, 256(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 232(a3)
	ld a7, 264(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 240(a3)
	ld a7, 272(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 248(a3)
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
	sd t3, 448(a3)
	sd t4, 456(a3)
	sd t5, 464(a3)
	sd t6, 472(a3)
	addi a0, a3, 0
	addi a1, zero, 64
	addi a2, zero, 256
	addi a3, zero, 352
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi a0, a3, 0
	addi a1, zero, 64
	addi a2, zero, 64
	addi a3, zero, 544
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi a0, a3, 0
	addi a1, zero, 416
	addi a2, zero, 288
	addi a3, zero, 64
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi a0, a3, 0
	addi a1, zero, 416
	addi a2, zero, 416
	addi a3, zero, 64
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	ld t3, 416(a3)
	ld a7, 256(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 424(a3)
	ld a7, 264(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 432(a3)
	ld a7, 272(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 440(a3)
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
	sd t3, 736(a3)
	sd t4, 744(a3)
	sd t5, 752(a3)
	sd t6, 760(a3)
	lwu a4, 736(a3)
	sw a4, 864(a3)
	lwu a4, 740(a3)
	sw a4, 868(a3)
	lwu a4, 744(a3)
	sw a4, 872(a3)
	lwu a4, 748(a3)
	sw a4, 876(a3)
	lwu a4, 752(a3)
	sw a4, 880(a3)
	lwu a4, 756(a3)
	sw a4, 884(a3)
	lwu a4, 760(a3)
	sw a4, 888(a3)
	lwu a4, 764(a3)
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
	addi a2, zero, 0
	lwu a4, 864(a3)
	add a2, a2, a4
	lwu a4, 868(a3)
	add a2, a2, a4
	lwu a4, 872(a3)
	add a2, a2, a4
	lwu a4, 876(a3)
	add a2, a2, a4
	lwu a4, 880(a3)
	add a2, a2, a4
	lwu a4, 884(a3)
	add a2, a2, a4
	lwu a4, 888(a3)
	add a2, a2, a4
	lwu a4, 892(a3)
	add a2, a2, a4
	beqz a2, 27f
	ld t3, 416(a3)
	ld a7, 448(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 424(a3)
	ld a7, 456(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 432(a3)
	ld a7, 464(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 440(a3)
	ld a7, 472(a3)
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
	sd t3, 736(a3)
	sd t4, 744(a3)
	sd t5, 752(a3)
	sd t6, 760(a3)
	lwu a4, 736(a3)
	sw a4, 864(a3)
	lwu a4, 740(a3)
	sw a4, 868(a3)
	lwu a4, 744(a3)
	sw a4, 872(a3)
	lwu a4, 748(a3)
	sw a4, 876(a3)
	lwu a4, 752(a3)
	sw a4, 880(a3)
	lwu a4, 756(a3)
	sw a4, 884(a3)
	lwu a4, 760(a3)
	sw a4, 888(a3)
	lwu a4, 764(a3)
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
	addi a2, zero, 0
	lwu a4, 864(a3)
	add a2, a2, a4
	lwu a4, 868(a3)
	add a2, a2, a4
	lwu a4, 872(a3)
	add a2, a2, a4
	lwu a4, 876(a3)
	add a2, a2, a4
	lwu a4, 880(a3)
	add a2, a2, a4
	lwu a4, 884(a3)
	add a2, a2, a4
	lwu a4, 888(a3)
	add a2, a2, a4
	lwu a4, 892(a3)
	add a2, a2, a4
	beqz a2, 29f
	addi s3, zero, 0
	j 210f
29:
	lui a4, 303338
	addiw a4, a4, 176
	sw a4, 640(a3)
	lui a4, 806626
	addiw a4, a4, -1241
	sw a4, 644(a3)
	lui a4, 709374
	addiw a4, a4, 1144
	sw a4, 648(a3)
	lui a4, 193586
	addiw a4, a4, -2042
	sw a4, 652(a3)
	lui a4, 253885
	addiw a4, a4, 1959
	sw a4, 656(a3)
	lui a4, 177360
	addiw a4, a4, 153
	sw a4, 660(a3)
	lui a4, 326686
	addiw a4, a4, -245
	sw a4, 664(a3)
	lui a4, 178226
	addiw a4, a4, 1152
	sw a4, 668(a3)
	addi a0, a3, 0
	addi a1, zero, 64
	addi a2, zero, 64
	addi a3, zero, 640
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
	addi a2, zero, 0
	lwu a4, 864(a3)
	add a2, a2, a4
	lwu a4, 868(a3)
	add a2, a2, a4
	lwu a4, 872(a3)
	add a2, a2, a4
	lwu a4, 876(a3)
	add a2, a2, a4
	lwu a4, 880(a3)
	add a2, a2, a4
	lwu a4, 884(a3)
	add a2, a2, a4
	lwu a4, 888(a3)
	add a2, a2, a4
	lwu a4, 892(a3)
	add a2, a2, a4
	beqz a2, 211f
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
	lwu a4, 864(a3)
	slli a4, a4, 63
	srli a4, a4, 63
	lwu a5, 24(a3)
	xor a2, a4, a5
	beqz a2, 213f
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 224(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 228(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 232(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 236(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 240(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 244(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 248(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 252(a3)
	ld t3, 224(a3)
	ld a7, 64(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 232(a3)
	ld a7, 72(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 240(a3)
	ld a7, 80(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 248(a3)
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
	sd t3, 64(a3)
	sd t4, 72(a3)
	sd t5, 80(a3)
	sd t6, 88(a3)
213:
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
	addi a0, a3, 0
	addi a1, zero, 160
	addi a2, zero, 64
	addi a3, zero, 96
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi s3, zero, 1
	j 212f
211:
	lwu a2, 24(a3)
	bnez a2, 214f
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
	lwu a4, 864(a3)
	slli a4, a4, 63
	srli a4, a4, 63
	lwu a5, 24(a3)
	xor a2, a4, a5
	beqz a2, 216f
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 224(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 228(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 232(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 236(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 240(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 244(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 248(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 252(a3)
	ld t3, 224(a3)
	ld a7, 64(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 232(a3)
	ld a7, 72(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 240(a3)
	ld a7, 80(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 248(a3)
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
	sd t3, 64(a3)
	sd t4, 72(a3)
	sd t5, 80(a3)
	sd t6, 88(a3)
216:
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
	addi a0, a3, 0
	addi a1, zero, 160
	addi a2, zero, 64
	addi a3, zero, 96
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi s3, zero, 1
	j 215f
214:
	addi s3, zero, 0
215:
212:
210:
	j 28f
27:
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
	addi a2, zero, 0
	lwu a4, 864(a3)
	add a2, a2, a4
	lwu a4, 868(a3)
	add a2, a2, a4
	lwu a4, 872(a3)
	add a2, a2, a4
	lwu a4, 876(a3)
	add a2, a2, a4
	lwu a4, 880(a3)
	add a2, a2, a4
	lwu a4, 884(a3)
	add a2, a2, a4
	lwu a4, 888(a3)
	add a2, a2, a4
	lwu a4, 892(a3)
	add a2, a2, a4
	beqz a2, 217f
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
	lwu a4, 864(a3)
	slli a4, a4, 63
	srli a4, a4, 63
	lwu a5, 24(a3)
	xor a2, a4, a5
	beqz a2, 219f
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 224(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 228(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 232(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 236(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 240(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 244(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 248(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 252(a3)
	ld t3, 224(a3)
	ld a7, 64(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 232(a3)
	ld a7, 72(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 240(a3)
	ld a7, 80(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 248(a3)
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
	sd t3, 64(a3)
	sd t4, 72(a3)
	sd t5, 80(a3)
	sd t6, 88(a3)
219:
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
	addi a0, a3, 0
	addi a1, zero, 160
	addi a2, zero, 64
	addi a3, zero, 96
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi s3, zero, 1
	j 218f
217:
	lwu a2, 24(a3)
	bnez a2, 220f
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
	lwu a4, 864(a3)
	slli a4, a4, 63
	srli a4, a4, 63
	lwu a5, 24(a3)
	xor a2, a4, a5
	beqz a2, 222f
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 224(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 228(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 232(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 236(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 240(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 244(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 248(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 252(a3)
	ld t3, 224(a3)
	ld a7, 64(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 232(a3)
	ld a7, 72(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 240(a3)
	ld a7, 80(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 248(a3)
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
	sd t3, 64(a3)
	sd t4, 72(a3)
	sd t5, 80(a3)
	sd t6, 88(a3)
222:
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
	addi a0, a3, 0
	addi a1, zero, 160
	addi a2, zero, 64
	addi a3, zero, 96
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi s3, zero, 1
	j 221f
220:
	addi s3, zero, 0
221:
218:
28:
25:
	and s4, s4, s3
	add s0, a3, s8
	lwu a4, 64(a3)
	sb a4, 0(s0)
	srli a5, a4, 8
	sb a5, 1(s0)
	srli a5, a4, 16
	sb a5, 2(s0)
	srli a5, a4, 24
	sb a5, 3(s0)
	lwu a4, 68(a3)
	sb a4, 4(s0)
	srli a5, a4, 8
	sb a5, 5(s0)
	srli a5, a4, 16
	sb a5, 6(s0)
	srli a5, a4, 24
	sb a5, 7(s0)
	lwu a4, 72(a3)
	sb a4, 8(s0)
	srli a5, a4, 8
	sb a5, 9(s0)
	srli a5, a4, 16
	sb a5, 10(s0)
	srli a5, a4, 24
	sb a5, 11(s0)
	lwu a4, 76(a3)
	sb a4, 12(s0)
	srli a5, a4, 8
	sb a5, 13(s0)
	srli a5, a4, 16
	sb a5, 14(s0)
	srli a5, a4, 24
	sb a5, 15(s0)
	lwu a4, 80(a3)
	sb a4, 16(s0)
	srli a5, a4, 8
	sb a5, 17(s0)
	srli a5, a4, 16
	sb a5, 18(s0)
	srli a5, a4, 24
	sb a5, 19(s0)
	lwu a4, 84(a3)
	sb a4, 20(s0)
	srli a5, a4, 8
	sb a5, 21(s0)
	srli a5, a4, 16
	sb a5, 22(s0)
	srli a5, a4, 24
	sb a5, 23(s0)
	lwu a4, 88(a3)
	sb a4, 24(s0)
	srli a5, a4, 8
	sb a5, 25(s0)
	srli a5, a4, 16
	sb a5, 26(s0)
	srli a5, a4, 24
	sb a5, 27(s0)
	lwu a4, 92(a3)
	sb a4, 28(s0)
	srli a5, a4, 8
	sb a5, 29(s0)
	srli a5, a4, 16
	sb a5, 30(s0)
	srli a5, a4, 24
	sb a5, 31(s0)
	lwu a4, 96(a3)
	sb a4, 32(s0)
	srli a5, a4, 8
	sb a5, 33(s0)
	srli a5, a4, 16
	sb a5, 34(s0)
	srli a5, a4, 24
	sb a5, 35(s0)
	lwu a4, 100(a3)
	sb a4, 36(s0)
	srli a5, a4, 8
	sb a5, 37(s0)
	srli a5, a4, 16
	sb a5, 38(s0)
	srli a5, a4, 24
	sb a5, 39(s0)
	lwu a4, 104(a3)
	sb a4, 40(s0)
	srli a5, a4, 8
	sb a5, 41(s0)
	srli a5, a4, 16
	sb a5, 42(s0)
	srli a5, a4, 24
	sb a5, 43(s0)
	lwu a4, 108(a3)
	sb a4, 44(s0)
	srli a5, a4, 8
	sb a5, 45(s0)
	srli a5, a4, 16
	sb a5, 46(s0)
	srli a5, a4, 24
	sb a5, 47(s0)
	lwu a4, 112(a3)
	sb a4, 48(s0)
	srli a5, a4, 8
	sb a5, 49(s0)
	srli a5, a4, 16
	sb a5, 50(s0)
	srli a5, a4, 24
	sb a5, 51(s0)
	lwu a4, 116(a3)
	sb a4, 52(s0)
	srli a5, a4, 8
	sb a5, 53(s0)
	srli a5, a4, 16
	sb a5, 54(s0)
	srli a5, a4, 24
	sb a5, 55(s0)
	lwu a4, 120(a3)
	sb a4, 56(s0)
	srli a5, a4, 8
	sb a5, 57(s0)
	srli a5, a4, 16
	sb a5, 58(s0)
	srli a5, a4, 24
	sb a5, 59(s0)
	lwu a4, 124(a3)
	sb a4, 60(s0)
	srli a5, a4, 8
	sb a5, 61(s0)
	srli a5, a4, 16
	sb a5, 62(s0)
	srli a5, a4, 24
	sb a5, 63(s0)
	lwu a4, 128(a3)
	sb a4, 64(s0)
	srli a5, a4, 8
	sb a5, 65(s0)
	srli a5, a4, 16
	sb a5, 66(s0)
	srli a5, a4, 24
	sb a5, 67(s0)
	lwu a4, 132(a3)
	sb a4, 68(s0)
	srli a5, a4, 8
	sb a5, 69(s0)
	srli a5, a4, 16
	sb a5, 70(s0)
	srli a5, a4, 24
	sb a5, 71(s0)
	lwu a4, 136(a3)
	sb a4, 72(s0)
	srli a5, a4, 8
	sb a5, 73(s0)
	srli a5, a4, 16
	sb a5, 74(s0)
	srli a5, a4, 24
	sb a5, 75(s0)
	lwu a4, 140(a3)
	sb a4, 76(s0)
	srli a5, a4, 8
	sb a5, 77(s0)
	srli a5, a4, 16
	sb a5, 78(s0)
	srli a5, a4, 24
	sb a5, 79(s0)
	lwu a4, 144(a3)
	sb a4, 80(s0)
	srli a5, a4, 8
	sb a5, 81(s0)
	srli a5, a4, 16
	sb a5, 82(s0)
	srli a5, a4, 24
	sb a5, 83(s0)
	lwu a4, 148(a3)
	sb a4, 84(s0)
	srli a5, a4, 8
	sb a5, 85(s0)
	srli a5, a4, 16
	sb a5, 86(s0)
	srli a5, a4, 24
	sb a5, 87(s0)
	lwu a4, 152(a3)
	sb a4, 88(s0)
	srli a5, a4, 8
	sb a5, 89(s0)
	srli a5, a4, 16
	sb a5, 90(s0)
	srli a5, a4, 24
	sb a5, 91(s0)
	lwu a4, 156(a3)
	sb a4, 92(s0)
	srli a5, a4, 8
	sb a5, 93(s0)
	srli a5, a4, 16
	sb a5, 94(s0)
	srli a5, a4, 24
	sb a5, 95(s0)
	lwu a4, 160(a3)
	sb a4, 96(s0)
	srli a5, a4, 8
	sb a5, 97(s0)
	srli a5, a4, 16
	sb a5, 98(s0)
	srli a5, a4, 24
	sb a5, 99(s0)
	lwu a4, 164(a3)
	sb a4, 100(s0)
	srli a5, a4, 8
	sb a5, 101(s0)
	srli a5, a4, 16
	sb a5, 102(s0)
	srli a5, a4, 24
	sb a5, 103(s0)
	lwu a4, 168(a3)
	sb a4, 104(s0)
	srli a5, a4, 8
	sb a5, 105(s0)
	srli a5, a4, 16
	sb a5, 106(s0)
	srli a5, a4, 24
	sb a5, 107(s0)
	lwu a4, 172(a3)
	sb a4, 108(s0)
	srli a5, a4, 8
	sb a5, 109(s0)
	srli a5, a4, 16
	sb a5, 110(s0)
	srli a5, a4, 24
	sb a5, 111(s0)
	lwu a4, 176(a3)
	sb a4, 112(s0)
	srli a5, a4, 8
	sb a5, 113(s0)
	srli a5, a4, 16
	sb a5, 114(s0)
	srli a5, a4, 24
	sb a5, 115(s0)
	lwu a4, 180(a3)
	sb a4, 116(s0)
	srli a5, a4, 8
	sb a5, 117(s0)
	srli a5, a4, 16
	sb a5, 118(s0)
	srli a5, a4, 24
	sb a5, 119(s0)
	lwu a4, 184(a3)
	sb a4, 120(s0)
	srli a5, a4, 8
	sb a5, 121(s0)
	srli a5, a4, 16
	sb a5, 122(s0)
	srli a5, a4, 24
	sb a5, 123(s0)
	lwu a4, 188(a3)
	sb a4, 124(s0)
	srli a5, a4, 8
	sb a5, 125(s0)
	srli a5, a4, 16
	sb a5, 126(s0)
	srli a5, a4, 24
	sb a5, 127(s0)
	addi s7, s10, 0
	addi s8, s8, 128
	lui a4, 2
	addiw a4, a4, -160
	sub a4, s8, a4
	bnez a4, 23b
	bnez s4, 223f
	addi s3, zero, 0
	j 224f
223:
	lui s0, 2
	addiw s0, s0, -416
	add s0, a3, s0
	lbu a4, 0(s0)
	lbu a5, 1(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 2(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 3(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 64(a3)
	lbu a4, 4(s0)
	lbu a5, 5(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 6(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 7(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 68(a3)
	lbu a4, 8(s0)
	lbu a5, 9(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 10(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 11(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 72(a3)
	lbu a4, 12(s0)
	lbu a5, 13(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 14(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 15(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 76(a3)
	lbu a4, 16(s0)
	lbu a5, 17(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 18(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 19(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 80(a3)
	lbu a4, 20(s0)
	lbu a5, 21(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 22(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 23(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 84(a3)
	lbu a4, 24(s0)
	lbu a5, 25(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 26(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 27(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 88(a3)
	lbu a4, 28(s0)
	lbu a5, 29(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 30(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 31(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 92(a3)
	lbu a4, 32(s0)
	lbu a5, 33(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 34(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 35(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 96(a3)
	lbu a4, 36(s0)
	lbu a5, 37(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 38(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 39(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 100(a3)
	lbu a4, 40(s0)
	lbu a5, 41(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 42(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 43(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 104(a3)
	lbu a4, 44(s0)
	lbu a5, 45(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 46(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 47(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 108(a3)
	lbu a4, 48(s0)
	lbu a5, 49(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 50(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 51(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 112(a3)
	lbu a4, 52(s0)
	lbu a5, 53(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 54(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 55(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 116(a3)
	lbu a4, 56(s0)
	lbu a5, 57(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 58(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 59(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 120(a3)
	lbu a4, 60(s0)
	lbu a5, 61(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 62(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 63(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 124(a3)
	lbu a4, 64(s0)
	lbu a5, 65(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 66(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 67(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 128(a3)
	lbu a4, 68(s0)
	lbu a5, 69(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 70(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 71(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 132(a3)
	lbu a4, 72(s0)
	lbu a5, 73(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 74(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 75(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 136(a3)
	lbu a4, 76(s0)
	lbu a5, 77(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 78(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 79(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 140(a3)
	lbu a4, 80(s0)
	lbu a5, 81(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 82(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 83(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 144(a3)
	lbu a4, 84(s0)
	lbu a5, 85(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 86(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 87(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 148(a3)
	lbu a4, 88(s0)
	lbu a5, 89(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 90(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 91(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 152(a3)
	lbu a4, 92(s0)
	lbu a5, 93(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 94(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 95(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 156(a3)
	lbu a4, 96(s0)
	lbu a5, 97(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 98(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 99(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 160(a3)
	lbu a4, 100(s0)
	lbu a5, 101(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 102(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 103(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 164(a3)
	lbu a4, 104(s0)
	lbu a5, 105(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 106(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 107(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 168(a3)
	lbu a4, 108(s0)
	lbu a5, 109(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 110(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 111(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 172(a3)
	lbu a4, 112(s0)
	lbu a5, 113(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 114(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 115(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 176(a3)
	lbu a4, 116(s0)
	lbu a5, 117(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 118(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 119(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 180(a3)
	lbu a4, 120(s0)
	lbu a5, 121(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 122(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 123(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 184(a3)
	lbu a4, 124(s0)
	lbu a5, 125(s0)
	slli a5, a5, 8
	or a4, a4, a5
	lbu a5, 126(s0)
	slli a5, a5, 16
	or a4, a4, a5
	lbu a5, 127(s0)
	slli a5, a5, 24
	or a4, a4, a5
	sw a4, 188(a3)
	lui a4, 79256
	addiw a4, a4, -1885
	sw a4, 576(a3)
	lui a4, 482997
	addiw a4, a4, -566
	sw a4, 580(a3)
	lui a4, 267294
	addiw a4, a4, -1877
	sw a4, 584(a3)
	lui a4, 1793
	addiw a4, a4, -1459
	sw a4, 588(a3)
	lui a4, 489375
	addiw a4, a4, -1896
	sw a4, 592(a3)
	lui a4, 576628
	addiw a4, a4, 121
	sw a4, 596(a3)
	lui a4, 177920
	addiw a4, a4, -397
	sw a4, 600(a3)
	lui a4, 335927
	addiw a4, a4, -786
	sw a4, 604(a3)
	addi s2, zero, 0
	lwu a4, 64(a3)
	sw a4, 608(a3)
	lwu a4, 68(a3)
	sw a4, 612(a3)
	lwu a4, 72(a3)
	sw a4, 616(a3)
	lwu a4, 76(a3)
	sw a4, 620(a3)
	lwu a4, 80(a3)
	sw a4, 624(a3)
	lwu a4, 84(a3)
	sw a4, 628(a3)
	lwu a4, 88(a3)
	sw a4, 632(a3)
	lwu a4, 92(a3)
	sw a4, 636(a3)
	lwu a4, 96(a3)
	sw a4, 640(a3)
	lwu a4, 100(a3)
	sw a4, 644(a3)
	lwu a4, 104(a3)
	sw a4, 648(a3)
	lwu a4, 108(a3)
	sw a4, 652(a3)
	lwu a4, 112(a3)
	sw a4, 656(a3)
	lwu a4, 116(a3)
	sw a4, 660(a3)
	lwu a4, 120(a3)
	sw a4, 664(a3)
	lwu a4, 124(a3)
	sw a4, 668(a3)
	lwu a4, 128(a3)
	sw a4, 672(a3)
	lwu a4, 132(a3)
	sw a4, 676(a3)
	lwu a4, 136(a3)
	sw a4, 680(a3)
	lwu a4, 140(a3)
	sw a4, 684(a3)
	lwu a4, 144(a3)
	sw a4, 688(a3)
	lwu a4, 148(a3)
	sw a4, 692(a3)
	lwu a4, 152(a3)
	sw a4, 696(a3)
	lwu a4, 156(a3)
	sw a4, 700(a3)
	lwu a4, 160(a3)
	sw a4, 704(a3)
	lwu a4, 164(a3)
	sw a4, 708(a3)
	lwu a4, 168(a3)
	sw a4, 712(a3)
	lwu a4, 172(a3)
	sw a4, 716(a3)
	lwu a4, 176(a3)
	sw a4, 720(a3)
	lwu a4, 180(a3)
	sw a4, 724(a3)
	lwu a4, 184(a3)
	sw a4, 728(a3)
	lwu a4, 188(a3)
	sw a4, 732(a3)
	ld t3, 640(a3)
	ld a7, 608(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 648(a3)
	ld a7, 616(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 656(a3)
	ld a7, 624(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 664(a3)
	ld a7, 632(a3)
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
	sd t3, 64(a3)
	sd t4, 72(a3)
	sd t5, 80(a3)
	sd t6, 88(a3)
	ld t3, 640(a3)
	ld a7, 608(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 648(a3)
	ld a7, 616(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	ld t5, 656(a3)
	ld a7, 624(a3)
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 664(a3)
	ld a7, 632(a3)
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
	sd t3, 96(a3)
	sd t4, 104(a3)
	sd t5, 112(a3)
	sd t6, 120(a3)
	ld t3, 704(a3)
	ld a7, 704(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 712(a3)
	ld a7, 712(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	ld t5, 720(a3)
	ld a7, 720(a3)
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 728(a3)
	ld a7, 728(a3)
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
	sd t3, 128(a3)
	sd t4, 136(a3)
	sd t5, 144(a3)
	sd t6, 152(a3)
	ld t3, 576(a3)
	ld t4, 584(a3)
	ld t5, 592(a3)
	ld t6, 600(a3)
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	ld t0, 128(a3)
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
	ld t0, 136(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 128(a3)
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
	ld t0, 144(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 136(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 128(a3)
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
	ld t0, 152(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 144(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 136(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 128(a3)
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
	ld t0, 152(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 144(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 136(a3)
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
	ld t0, 152(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 144(a3)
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
	ld t0, 152(a3)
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
	ld t3, 672(a3)
	ld a7, 672(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 680(a3)
	ld a7, 680(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	ld t5, 688(a3)
	ld a7, 688(a3)
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 696(a3)
	ld a7, 696(a3)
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
	sd t3, 160(a3)
	sd t4, 168(a3)
	sd t5, 176(a3)
	sd t6, 184(a3)
	lui s0, 0
	addiw s0, s0, 1632
	add s0, a3, s0
	slli a4, s2, 7
	add s0, s0, a4
	lwu a4, 64(a3)
	sb a4, 0(s0)
	srli a5, a4, 8
	sb a5, 1(s0)
	srli a5, a4, 16
	sb a5, 2(s0)
	srli a5, a4, 24
	sb a5, 3(s0)
	lwu a4, 68(a3)
	sb a4, 4(s0)
	srli a5, a4, 8
	sb a5, 5(s0)
	srli a5, a4, 16
	sb a5, 6(s0)
	srli a5, a4, 24
	sb a5, 7(s0)
	lwu a4, 72(a3)
	sb a4, 8(s0)
	srli a5, a4, 8
	sb a5, 9(s0)
	srli a5, a4, 16
	sb a5, 10(s0)
	srli a5, a4, 24
	sb a5, 11(s0)
	lwu a4, 76(a3)
	sb a4, 12(s0)
	srli a5, a4, 8
	sb a5, 13(s0)
	srli a5, a4, 16
	sb a5, 14(s0)
	srli a5, a4, 24
	sb a5, 15(s0)
	lwu a4, 80(a3)
	sb a4, 16(s0)
	srli a5, a4, 8
	sb a5, 17(s0)
	srli a5, a4, 16
	sb a5, 18(s0)
	srli a5, a4, 24
	sb a5, 19(s0)
	lwu a4, 84(a3)
	sb a4, 20(s0)
	srli a5, a4, 8
	sb a5, 21(s0)
	srli a5, a4, 16
	sb a5, 22(s0)
	srli a5, a4, 24
	sb a5, 23(s0)
	lwu a4, 88(a3)
	sb a4, 24(s0)
	srli a5, a4, 8
	sb a5, 25(s0)
	srli a5, a4, 16
	sb a5, 26(s0)
	srli a5, a4, 24
	sb a5, 27(s0)
	lwu a4, 92(a3)
	sb a4, 28(s0)
	srli a5, a4, 8
	sb a5, 29(s0)
	srli a5, a4, 16
	sb a5, 30(s0)
	srli a5, a4, 24
	sb a5, 31(s0)
	lwu a4, 96(a3)
	sb a4, 32(s0)
	srli a5, a4, 8
	sb a5, 33(s0)
	srli a5, a4, 16
	sb a5, 34(s0)
	srli a5, a4, 24
	sb a5, 35(s0)
	lwu a4, 100(a3)
	sb a4, 36(s0)
	srli a5, a4, 8
	sb a5, 37(s0)
	srli a5, a4, 16
	sb a5, 38(s0)
	srli a5, a4, 24
	sb a5, 39(s0)
	lwu a4, 104(a3)
	sb a4, 40(s0)
	srli a5, a4, 8
	sb a5, 41(s0)
	srli a5, a4, 16
	sb a5, 42(s0)
	srli a5, a4, 24
	sb a5, 43(s0)
	lwu a4, 108(a3)
	sb a4, 44(s0)
	srli a5, a4, 8
	sb a5, 45(s0)
	srli a5, a4, 16
	sb a5, 46(s0)
	srli a5, a4, 24
	sb a5, 47(s0)
	lwu a4, 112(a3)
	sb a4, 48(s0)
	srli a5, a4, 8
	sb a5, 49(s0)
	srli a5, a4, 16
	sb a5, 50(s0)
	srli a5, a4, 24
	sb a5, 51(s0)
	lwu a4, 116(a3)
	sb a4, 52(s0)
	srli a5, a4, 8
	sb a5, 53(s0)
	srli a5, a4, 16
	sb a5, 54(s0)
	srli a5, a4, 24
	sb a5, 55(s0)
	lwu a4, 120(a3)
	sb a4, 56(s0)
	srli a5, a4, 8
	sb a5, 57(s0)
	srli a5, a4, 16
	sb a5, 58(s0)
	srli a5, a4, 24
	sb a5, 59(s0)
	lwu a4, 124(a3)
	sb a4, 60(s0)
	srli a5, a4, 8
	sb a5, 61(s0)
	srli a5, a4, 16
	sb a5, 62(s0)
	srli a5, a4, 24
	sb a5, 63(s0)
	lwu a4, 128(a3)
	sb a4, 64(s0)
	srli a5, a4, 8
	sb a5, 65(s0)
	srli a5, a4, 16
	sb a5, 66(s0)
	srli a5, a4, 24
	sb a5, 67(s0)
	lwu a4, 132(a3)
	sb a4, 68(s0)
	srli a5, a4, 8
	sb a5, 69(s0)
	srli a5, a4, 16
	sb a5, 70(s0)
	srli a5, a4, 24
	sb a5, 71(s0)
	lwu a4, 136(a3)
	sb a4, 72(s0)
	srli a5, a4, 8
	sb a5, 73(s0)
	srli a5, a4, 16
	sb a5, 74(s0)
	srli a5, a4, 24
	sb a5, 75(s0)
	lwu a4, 140(a3)
	sb a4, 76(s0)
	srli a5, a4, 8
	sb a5, 77(s0)
	srli a5, a4, 16
	sb a5, 78(s0)
	srli a5, a4, 24
	sb a5, 79(s0)
	lwu a4, 144(a3)
	sb a4, 80(s0)
	srli a5, a4, 8
	sb a5, 81(s0)
	srli a5, a4, 16
	sb a5, 82(s0)
	srli a5, a4, 24
	sb a5, 83(s0)
	lwu a4, 148(a3)
	sb a4, 84(s0)
	srli a5, a4, 8
	sb a5, 85(s0)
	srli a5, a4, 16
	sb a5, 86(s0)
	srli a5, a4, 24
	sb a5, 87(s0)
	lwu a4, 152(a3)
	sb a4, 88(s0)
	srli a5, a4, 8
	sb a5, 89(s0)
	srli a5, a4, 16
	sb a5, 90(s0)
	srli a5, a4, 24
	sb a5, 91(s0)
	lwu a4, 156(a3)
	sb a4, 92(s0)
	srli a5, a4, 8
	sb a5, 93(s0)
	srli a5, a4, 16
	sb a5, 94(s0)
	srli a5, a4, 24
	sb a5, 95(s0)
	lwu a4, 160(a3)
	sb a4, 96(s0)
	srli a5, a4, 8
	sb a5, 97(s0)
	srli a5, a4, 16
	sb a5, 98(s0)
	srli a5, a4, 24
	sb a5, 99(s0)
	lwu a4, 164(a3)
	sb a4, 100(s0)
	srli a5, a4, 8
	sb a5, 101(s0)
	srli a5, a4, 16
	sb a5, 102(s0)
	srli a5, a4, 24
	sb a5, 103(s0)
	lwu a4, 168(a3)
	sb a4, 104(s0)
	srli a5, a4, 8
	sb a5, 105(s0)
	srli a5, a4, 16
	sb a5, 106(s0)
	srli a5, a4, 24
	sb a5, 107(s0)
	lwu a4, 172(a3)
	sb a4, 108(s0)
	srli a5, a4, 8
	sb a5, 109(s0)
	srli a5, a4, 16
	sb a5, 110(s0)
	srli a5, a4, 24
	sb a5, 111(s0)
	lwu a4, 176(a3)
	sb a4, 112(s0)
	srli a5, a4, 8
	sb a5, 113(s0)
	srli a5, a4, 16
	sb a5, 114(s0)
	srli a5, a4, 24
	sb a5, 115(s0)
	lwu a4, 180(a3)
	sb a4, 116(s0)
	srli a5, a4, 8
	sb a5, 117(s0)
	srli a5, a4, 16
	sb a5, 118(s0)
	srli a5, a4, 24
	sb a5, 119(s0)
	lwu a4, 184(a3)
	sb a4, 120(s0)
	srli a5, a4, 8
	sb a5, 121(s0)
	srli a5, a4, 16
	sb a5, 122(s0)
	srli a5, a4, 24
	sb a5, 123(s0)
	lwu a4, 188(a3)
	sb a4, 124(s0)
	srli a5, a4, 8
	sb a5, 125(s0)
	srli a5, a4, 16
	sb a5, 126(s0)
	srli a5, a4, 24
	sb a5, 127(s0)
	lwu a4, 608(a3)
	sw a4, 64(a3)
	lwu a4, 612(a3)
	sw a4, 68(a3)
	lwu a4, 616(a3)
	sw a4, 72(a3)
	lwu a4, 620(a3)
	sw a4, 76(a3)
	lwu a4, 624(a3)
	sw a4, 80(a3)
	lwu a4, 628(a3)
	sw a4, 84(a3)
	lwu a4, 632(a3)
	sw a4, 88(a3)
	lwu a4, 636(a3)
	sw a4, 92(a3)
	lwu a4, 640(a3)
	sw a4, 96(a3)
	lwu a4, 644(a3)
	sw a4, 100(a3)
	lwu a4, 648(a3)
	sw a4, 104(a3)
	lwu a4, 652(a3)
	sw a4, 108(a3)
	lwu a4, 656(a3)
	sw a4, 112(a3)
	lwu a4, 660(a3)
	sw a4, 116(a3)
	lwu a4, 664(a3)
	sw a4, 120(a3)
	lwu a4, 668(a3)
	sw a4, 124(a3)
	lwu a4, 672(a3)
	sw a4, 128(a3)
	lwu a4, 676(a3)
	sw a4, 132(a3)
	lwu a4, 680(a3)
	sw a4, 136(a3)
	lwu a4, 684(a3)
	sw a4, 140(a3)
	lwu a4, 688(a3)
	sw a4, 144(a3)
	lwu a4, 692(a3)
	sw a4, 148(a3)
	lwu a4, 696(a3)
	sw a4, 152(a3)
	lwu a4, 700(a3)
	sw a4, 156(a3)
	lwu a4, 704(a3)
	sw a4, 160(a3)
	lwu a4, 708(a3)
	sw a4, 164(a3)
	lwu a4, 712(a3)
	sw a4, 168(a3)
	lwu a4, 716(a3)
	sw a4, 172(a3)
	lwu a4, 720(a3)
	sw a4, 176(a3)
	lwu a4, 724(a3)
	sw a4, 180(a3)
	lwu a4, 728(a3)
	sw a4, 184(a3)
	lwu a4, 732(a3)
	sw a4, 188(a3)
	lui s0, 0
	addiw s0, s0, 1632
	add s0, a3, s0
	slli a4, s2, 7
	add s0, s0, a4
	ld a4, 0(s0)
	sd a4, 192(a3)
	ld a4, 8(s0)
	sd a4, 200(a3)
	ld a4, 16(s0)
	sd a4, 208(a3)
	ld a4, 24(s0)
	sd a4, 216(a3)
	ld a4, 32(s0)
	sd a4, 224(a3)
	ld a4, 40(s0)
	sd a4, 232(a3)
	ld a4, 48(s0)
	sd a4, 240(a3)
	ld a4, 56(s0)
	sd a4, 248(a3)
	ld a4, 64(s0)
	sd a4, 256(a3)
	ld a4, 72(s0)
	sd a4, 264(a3)
	ld a4, 80(s0)
	sd a4, 272(a3)
	ld a4, 88(s0)
	sd a4, 280(a3)
	ld a4, 96(s0)
	sd a4, 288(a3)
	ld a4, 104(s0)
	sd a4, 296(a3)
	ld a4, 112(s0)
	sd a4, 304(a3)
	ld a4, 120(s0)
	sd a4, 312(a3)
	addi s2, zero, 1
225:
	call {vg_ed25519_verify_add_cached}
	lwu a4, 64(a3)
	sw a4, 608(a3)
	lwu a4, 68(a3)
	sw a4, 612(a3)
	lwu a4, 72(a3)
	sw a4, 616(a3)
	lwu a4, 76(a3)
	sw a4, 620(a3)
	lwu a4, 80(a3)
	sw a4, 624(a3)
	lwu a4, 84(a3)
	sw a4, 628(a3)
	lwu a4, 88(a3)
	sw a4, 632(a3)
	lwu a4, 92(a3)
	sw a4, 636(a3)
	lwu a4, 96(a3)
	sw a4, 640(a3)
	lwu a4, 100(a3)
	sw a4, 644(a3)
	lwu a4, 104(a3)
	sw a4, 648(a3)
	lwu a4, 108(a3)
	sw a4, 652(a3)
	lwu a4, 112(a3)
	sw a4, 656(a3)
	lwu a4, 116(a3)
	sw a4, 660(a3)
	lwu a4, 120(a3)
	sw a4, 664(a3)
	lwu a4, 124(a3)
	sw a4, 668(a3)
	lwu a4, 128(a3)
	sw a4, 672(a3)
	lwu a4, 132(a3)
	sw a4, 676(a3)
	lwu a4, 136(a3)
	sw a4, 680(a3)
	lwu a4, 140(a3)
	sw a4, 684(a3)
	lwu a4, 144(a3)
	sw a4, 688(a3)
	lwu a4, 148(a3)
	sw a4, 692(a3)
	lwu a4, 152(a3)
	sw a4, 696(a3)
	lwu a4, 156(a3)
	sw a4, 700(a3)
	lwu a4, 160(a3)
	sw a4, 704(a3)
	lwu a4, 164(a3)
	sw a4, 708(a3)
	lwu a4, 168(a3)
	sw a4, 712(a3)
	lwu a4, 172(a3)
	sw a4, 716(a3)
	lwu a4, 176(a3)
	sw a4, 720(a3)
	lwu a4, 180(a3)
	sw a4, 724(a3)
	lwu a4, 184(a3)
	sw a4, 728(a3)
	lwu a4, 188(a3)
	sw a4, 732(a3)
	ld t3, 640(a3)
	ld a7, 608(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 648(a3)
	ld a7, 616(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 656(a3)
	ld a7, 624(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 664(a3)
	ld a7, 632(a3)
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
	sd t3, 64(a3)
	sd t4, 72(a3)
	sd t5, 80(a3)
	sd t6, 88(a3)
	ld t3, 640(a3)
	ld a7, 608(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 648(a3)
	ld a7, 616(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	ld t5, 656(a3)
	ld a7, 624(a3)
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 664(a3)
	ld a7, 632(a3)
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
	sd t3, 96(a3)
	sd t4, 104(a3)
	sd t5, 112(a3)
	sd t6, 120(a3)
	ld t3, 704(a3)
	ld a7, 704(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 712(a3)
	ld a7, 712(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	ld t5, 720(a3)
	ld a7, 720(a3)
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 728(a3)
	ld a7, 728(a3)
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
	sd t3, 128(a3)
	sd t4, 136(a3)
	sd t5, 144(a3)
	sd t6, 152(a3)
	ld t3, 576(a3)
	ld t4, 584(a3)
	ld t5, 592(a3)
	ld t6, 600(a3)
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	ld t0, 128(a3)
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
	ld t0, 136(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 128(a3)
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
	ld t0, 144(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 136(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 128(a3)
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
	ld t0, 152(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 144(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 136(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 128(a3)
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
	ld t0, 152(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 144(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 136(a3)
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
	ld t0, 152(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 144(a3)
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
	ld t0, 152(a3)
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
	ld t3, 672(a3)
	ld a7, 672(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 680(a3)
	ld a7, 680(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	ld t5, 688(a3)
	ld a7, 688(a3)
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 696(a3)
	ld a7, 696(a3)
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
	sd t3, 160(a3)
	sd t4, 168(a3)
	sd t5, 176(a3)
	sd t6, 184(a3)
	lui s0, 0
	addiw s0, s0, 1632
	add s0, a3, s0
	slli a4, s2, 7
	add s0, s0, a4
	lwu a4, 64(a3)
	sb a4, 0(s0)
	srli a5, a4, 8
	sb a5, 1(s0)
	srli a5, a4, 16
	sb a5, 2(s0)
	srli a5, a4, 24
	sb a5, 3(s0)
	lwu a4, 68(a3)
	sb a4, 4(s0)
	srli a5, a4, 8
	sb a5, 5(s0)
	srli a5, a4, 16
	sb a5, 6(s0)
	srli a5, a4, 24
	sb a5, 7(s0)
	lwu a4, 72(a3)
	sb a4, 8(s0)
	srli a5, a4, 8
	sb a5, 9(s0)
	srli a5, a4, 16
	sb a5, 10(s0)
	srli a5, a4, 24
	sb a5, 11(s0)
	lwu a4, 76(a3)
	sb a4, 12(s0)
	srli a5, a4, 8
	sb a5, 13(s0)
	srli a5, a4, 16
	sb a5, 14(s0)
	srli a5, a4, 24
	sb a5, 15(s0)
	lwu a4, 80(a3)
	sb a4, 16(s0)
	srli a5, a4, 8
	sb a5, 17(s0)
	srli a5, a4, 16
	sb a5, 18(s0)
	srli a5, a4, 24
	sb a5, 19(s0)
	lwu a4, 84(a3)
	sb a4, 20(s0)
	srli a5, a4, 8
	sb a5, 21(s0)
	srli a5, a4, 16
	sb a5, 22(s0)
	srli a5, a4, 24
	sb a5, 23(s0)
	lwu a4, 88(a3)
	sb a4, 24(s0)
	srli a5, a4, 8
	sb a5, 25(s0)
	srli a5, a4, 16
	sb a5, 26(s0)
	srli a5, a4, 24
	sb a5, 27(s0)
	lwu a4, 92(a3)
	sb a4, 28(s0)
	srli a5, a4, 8
	sb a5, 29(s0)
	srli a5, a4, 16
	sb a5, 30(s0)
	srli a5, a4, 24
	sb a5, 31(s0)
	lwu a4, 96(a3)
	sb a4, 32(s0)
	srli a5, a4, 8
	sb a5, 33(s0)
	srli a5, a4, 16
	sb a5, 34(s0)
	srli a5, a4, 24
	sb a5, 35(s0)
	lwu a4, 100(a3)
	sb a4, 36(s0)
	srli a5, a4, 8
	sb a5, 37(s0)
	srli a5, a4, 16
	sb a5, 38(s0)
	srli a5, a4, 24
	sb a5, 39(s0)
	lwu a4, 104(a3)
	sb a4, 40(s0)
	srli a5, a4, 8
	sb a5, 41(s0)
	srli a5, a4, 16
	sb a5, 42(s0)
	srli a5, a4, 24
	sb a5, 43(s0)
	lwu a4, 108(a3)
	sb a4, 44(s0)
	srli a5, a4, 8
	sb a5, 45(s0)
	srli a5, a4, 16
	sb a5, 46(s0)
	srli a5, a4, 24
	sb a5, 47(s0)
	lwu a4, 112(a3)
	sb a4, 48(s0)
	srli a5, a4, 8
	sb a5, 49(s0)
	srli a5, a4, 16
	sb a5, 50(s0)
	srli a5, a4, 24
	sb a5, 51(s0)
	lwu a4, 116(a3)
	sb a4, 52(s0)
	srli a5, a4, 8
	sb a5, 53(s0)
	srli a5, a4, 16
	sb a5, 54(s0)
	srli a5, a4, 24
	sb a5, 55(s0)
	lwu a4, 120(a3)
	sb a4, 56(s0)
	srli a5, a4, 8
	sb a5, 57(s0)
	srli a5, a4, 16
	sb a5, 58(s0)
	srli a5, a4, 24
	sb a5, 59(s0)
	lwu a4, 124(a3)
	sb a4, 60(s0)
	srli a5, a4, 8
	sb a5, 61(s0)
	srli a5, a4, 16
	sb a5, 62(s0)
	srli a5, a4, 24
	sb a5, 63(s0)
	lwu a4, 128(a3)
	sb a4, 64(s0)
	srli a5, a4, 8
	sb a5, 65(s0)
	srli a5, a4, 16
	sb a5, 66(s0)
	srli a5, a4, 24
	sb a5, 67(s0)
	lwu a4, 132(a3)
	sb a4, 68(s0)
	srli a5, a4, 8
	sb a5, 69(s0)
	srli a5, a4, 16
	sb a5, 70(s0)
	srli a5, a4, 24
	sb a5, 71(s0)
	lwu a4, 136(a3)
	sb a4, 72(s0)
	srli a5, a4, 8
	sb a5, 73(s0)
	srli a5, a4, 16
	sb a5, 74(s0)
	srli a5, a4, 24
	sb a5, 75(s0)
	lwu a4, 140(a3)
	sb a4, 76(s0)
	srli a5, a4, 8
	sb a5, 77(s0)
	srli a5, a4, 16
	sb a5, 78(s0)
	srli a5, a4, 24
	sb a5, 79(s0)
	lwu a4, 144(a3)
	sb a4, 80(s0)
	srli a5, a4, 8
	sb a5, 81(s0)
	srli a5, a4, 16
	sb a5, 82(s0)
	srli a5, a4, 24
	sb a5, 83(s0)
	lwu a4, 148(a3)
	sb a4, 84(s0)
	srli a5, a4, 8
	sb a5, 85(s0)
	srli a5, a4, 16
	sb a5, 86(s0)
	srli a5, a4, 24
	sb a5, 87(s0)
	lwu a4, 152(a3)
	sb a4, 88(s0)
	srli a5, a4, 8
	sb a5, 89(s0)
	srli a5, a4, 16
	sb a5, 90(s0)
	srli a5, a4, 24
	sb a5, 91(s0)
	lwu a4, 156(a3)
	sb a4, 92(s0)
	srli a5, a4, 8
	sb a5, 93(s0)
	srli a5, a4, 16
	sb a5, 94(s0)
	srli a5, a4, 24
	sb a5, 95(s0)
	lwu a4, 160(a3)
	sb a4, 96(s0)
	srli a5, a4, 8
	sb a5, 97(s0)
	srli a5, a4, 16
	sb a5, 98(s0)
	srli a5, a4, 24
	sb a5, 99(s0)
	lwu a4, 164(a3)
	sb a4, 100(s0)
	srli a5, a4, 8
	sb a5, 101(s0)
	srli a5, a4, 16
	sb a5, 102(s0)
	srli a5, a4, 24
	sb a5, 103(s0)
	lwu a4, 168(a3)
	sb a4, 104(s0)
	srli a5, a4, 8
	sb a5, 105(s0)
	srli a5, a4, 16
	sb a5, 106(s0)
	srli a5, a4, 24
	sb a5, 107(s0)
	lwu a4, 172(a3)
	sb a4, 108(s0)
	srli a5, a4, 8
	sb a5, 109(s0)
	srli a5, a4, 16
	sb a5, 110(s0)
	srli a5, a4, 24
	sb a5, 111(s0)
	lwu a4, 176(a3)
	sb a4, 112(s0)
	srli a5, a4, 8
	sb a5, 113(s0)
	srli a5, a4, 16
	sb a5, 114(s0)
	srli a5, a4, 24
	sb a5, 115(s0)
	lwu a4, 180(a3)
	sb a4, 116(s0)
	srli a5, a4, 8
	sb a5, 117(s0)
	srli a5, a4, 16
	sb a5, 118(s0)
	srli a5, a4, 24
	sb a5, 119(s0)
	lwu a4, 184(a3)
	sb a4, 120(s0)
	srli a5, a4, 8
	sb a5, 121(s0)
	srli a5, a4, 16
	sb a5, 122(s0)
	srli a5, a4, 24
	sb a5, 123(s0)
	lwu a4, 188(a3)
	sb a4, 124(s0)
	srli a5, a4, 8
	sb a5, 125(s0)
	srli a5, a4, 16
	sb a5, 126(s0)
	srli a5, a4, 24
	sb a5, 127(s0)
	lwu a4, 608(a3)
	sw a4, 64(a3)
	lwu a4, 612(a3)
	sw a4, 68(a3)
	lwu a4, 616(a3)
	sw a4, 72(a3)
	lwu a4, 620(a3)
	sw a4, 76(a3)
	lwu a4, 624(a3)
	sw a4, 80(a3)
	lwu a4, 628(a3)
	sw a4, 84(a3)
	lwu a4, 632(a3)
	sw a4, 88(a3)
	lwu a4, 636(a3)
	sw a4, 92(a3)
	lwu a4, 640(a3)
	sw a4, 96(a3)
	lwu a4, 644(a3)
	sw a4, 100(a3)
	lwu a4, 648(a3)
	sw a4, 104(a3)
	lwu a4, 652(a3)
	sw a4, 108(a3)
	lwu a4, 656(a3)
	sw a4, 112(a3)
	lwu a4, 660(a3)
	sw a4, 116(a3)
	lwu a4, 664(a3)
	sw a4, 120(a3)
	lwu a4, 668(a3)
	sw a4, 124(a3)
	lwu a4, 672(a3)
	sw a4, 128(a3)
	lwu a4, 676(a3)
	sw a4, 132(a3)
	lwu a4, 680(a3)
	sw a4, 136(a3)
	lwu a4, 684(a3)
	sw a4, 140(a3)
	lwu a4, 688(a3)
	sw a4, 144(a3)
	lwu a4, 692(a3)
	sw a4, 148(a3)
	lwu a4, 696(a3)
	sw a4, 152(a3)
	lwu a4, 700(a3)
	sw a4, 156(a3)
	lwu a4, 704(a3)
	sw a4, 160(a3)
	lwu a4, 708(a3)
	sw a4, 164(a3)
	lwu a4, 712(a3)
	sw a4, 168(a3)
	lwu a4, 716(a3)
	sw a4, 172(a3)
	lwu a4, 720(a3)
	sw a4, 176(a3)
	lwu a4, 724(a3)
	sw a4, 180(a3)
	lwu a4, 728(a3)
	sw a4, 184(a3)
	lwu a4, 732(a3)
	sw a4, 188(a3)
	addi s2, s2, 1
	addi a4, s2, -15
	bnez a4, 225b
	lla s5, {VG_ED25519_VERIFY_NEG_BASE}
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 64(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 68(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 72(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 76(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 80(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 84(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 88(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 92(a3)
	lui a4, 0
	addiw a4, a4, 1
	sw a4, 96(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 100(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 104(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 108(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 112(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 116(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 120(a3)
	lui a4, 0
	addiw a4, a4, 0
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
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 160(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 164(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 168(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 172(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 176(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 180(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 184(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 188(a3)
	addi a4, zero, 0
	lbu a5, 32(s11)
	or a4, a4, a5
	lbu a5, 33(s11)
	or a4, a4, a5
	lbu a5, 34(s11)
	or a4, a4, a5
	lbu a5, 35(s11)
	or a4, a4, a5
	lbu a5, 36(s11)
	or a4, a4, a5
	lbu a5, 37(s11)
	or a4, a4, a5
	lbu a5, 38(s11)
	or a4, a4, a5
	lbu a5, 39(s11)
	or a4, a4, a5
	lbu a5, 40(s11)
	or a4, a4, a5
	lbu a5, 41(s11)
	or a4, a4, a5
	lbu a5, 42(s11)
	or a4, a4, a5
	lbu a5, 43(s11)
	or a4, a4, a5
	lbu a5, 44(s11)
	or a4, a4, a5
	lbu a5, 45(s11)
	or a4, a4, a5
	lbu a5, 46(s11)
	or a4, a4, a5
	lbu a5, 47(s11)
	or a4, a4, a5
	lbu a5, 48(s11)
	or a4, a4, a5
	lbu a5, 49(s11)
	or a4, a4, a5
	lbu a5, 50(s11)
	or a4, a4, a5
	lbu a5, 51(s11)
	or a4, a4, a5
	lbu a5, 52(s11)
	or a4, a4, a5
	lbu a5, 53(s11)
	or a4, a4, a5
	lbu a5, 54(s11)
	or a4, a4, a5
	lbu a5, 55(s11)
	or a4, a4, a5
	lbu a5, 56(s11)
	or a4, a4, a5
	lbu a5, 57(s11)
	or a4, a4, a5
	lbu a5, 58(s11)
	or a4, a4, a5
	lbu a5, 59(s11)
	or a4, a4, a5
	lbu a5, 60(s11)
	or a4, a4, a5
	lbu a5, 61(s11)
	or a4, a4, a5
	lbu a5, 62(s11)
	or a4, a4, a5
	lbu a5, 63(s11)
	or a4, a4, a5
	beqz a4, 226f
	addi s1, zero, 128
	j 227f
226:
	addi s1, zero, 64
227:
228:
	addi s1, s1, -1
	call {vg_ed25519_verify_double_xyz}
	call {vg_ed25519_verify_double_xyz}
	call {vg_ed25519_verify_double_xyz}
	call {vg_ed25519_verify_double_xyz}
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
	srli a1, s1, 1
	add a1, s11, a1
	lbu a2, 0(a1)
	andi t0, s1, 1
	slli t0, t0, 2
	srl a2, a2, t0
	andi a2, a2, 15
	bnez a2, 229f
	j 230f
229:
	addi s2, a2, -1
	lui s0, 0
	addiw s0, s0, 1632
	add s0, a3, s0
	slli a4, s2, 7
	add s0, s0, a4
	ld a4, 0(s0)
	sd a4, 192(a3)
	ld a4, 8(s0)
	sd a4, 200(a3)
	ld a4, 16(s0)
	sd a4, 208(a3)
	ld a4, 24(s0)
	sd a4, 216(a3)
	ld a4, 32(s0)
	sd a4, 224(a3)
	ld a4, 40(s0)
	sd a4, 232(a3)
	ld a4, 48(s0)
	sd a4, 240(a3)
	ld a4, 56(s0)
	sd a4, 248(a3)
	ld a4, 64(s0)
	sd a4, 256(a3)
	ld a4, 72(s0)
	sd a4, 264(a3)
	ld a4, 80(s0)
	sd a4, 272(a3)
	ld a4, 88(s0)
	sd a4, 280(a3)
	ld a4, 96(s0)
	sd a4, 288(a3)
	ld a4, 104(s0)
	sd a4, 296(a3)
	ld a4, 112(s0)
	sd a4, 304(a3)
	ld a4, 120(s0)
	sd a4, 312(a3)
	call {vg_ed25519_verify_add_cached}
230:
	addi a4, zero, 64
	sltu a4, s1, a4
	bnez a4, 231f
	j 232f
231:
	srli a1, s1, 1
	add a1, s10, a1
	lbu a2, 32(a1)
	andi t0, s1, 1
	slli t0, t0, 2
	srl a2, a2, t0
	andi a2, a2, 15
	bnez a2, 233f
	j 234f
233:
	addi a4, a2, -1
	slli a4, a4, 7
	add s0, s5, a4
	ld a4, 0(s0)
	sd a4, 192(a3)
	ld a4, 8(s0)
	sd a4, 200(a3)
	ld a4, 16(s0)
	sd a4, 208(a3)
	ld a4, 24(s0)
	sd a4, 216(a3)
	ld a4, 32(s0)
	sd a4, 224(a3)
	ld a4, 40(s0)
	sd a4, 232(a3)
	ld a4, 48(s0)
	sd a4, 240(a3)
	ld a4, 56(s0)
	sd a4, 248(a3)
	ld a4, 64(s0)
	sd a4, 256(a3)
	ld a4, 72(s0)
	sd a4, 264(a3)
	ld a4, 80(s0)
	sd a4, 272(a3)
	ld a4, 88(s0)
	sd a4, 280(a3)
	ld a4, 96(s0)
	sd a4, 288(a3)
	ld a4, 104(s0)
	sd a4, 296(a3)
	ld a4, 112(s0)
	sd a4, 304(a3)
	ld a4, 120(s0)
	sd a4, 312(a3)
	call {vg_ed25519_verify_add_cached}
234:
232:
	bnez s1, 228b
	lui s0, 2
	addiw s0, s0, -288
	add s0, a3, s0
	ld a4, 0(s0)
	sd a4, 192(a3)
	ld a4, 8(s0)
	sd a4, 200(a3)
	ld a4, 16(s0)
	sd a4, 208(a3)
	ld a4, 24(s0)
	sd a4, 216(a3)
	ld a4, 32(s0)
	sd a4, 224(a3)
	ld a4, 40(s0)
	sd a4, 232(a3)
	ld a4, 48(s0)
	sd a4, 240(a3)
	ld a4, 56(s0)
	sd a4, 248(a3)
	ld a4, 64(s0)
	sd a4, 256(a3)
	ld a4, 72(s0)
	sd a4, 264(a3)
	ld a4, 80(s0)
	sd a4, 272(a3)
	ld a4, 88(s0)
	sd a4, 280(a3)
	ld a4, 96(s0)
	sd a4, 288(a3)
	ld a4, 104(s0)
	sd a4, 296(a3)
	ld a4, 112(s0)
	sd a4, 304(a3)
	ld a4, 120(s0)
	sd a4, 312(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 320(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 324(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 328(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 332(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 336(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 340(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 344(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 348(a3)
	ld t3, 320(a3)
	ld a7, 192(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 328(a3)
	ld a7, 200(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 336(a3)
	ld a7, 208(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 344(a3)
	ld a7, 216(a3)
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
	sd t3, 192(a3)
	sd t4, 200(a3)
	sd t5, 208(a3)
	sd t6, 216(a3)
	ld t3, 320(a3)
	ld a7, 288(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 328(a3)
	ld a7, 296(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 336(a3)
	ld a7, 304(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 344(a3)
	ld a7, 312(a3)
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
	addi a0, a3, 0
	addi a1, zero, 320
	addi a2, zero, 64
	addi a3, zero, 256
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi a0, a3, 0
	addi a1, zero, 352
	addi a2, zero, 192
	addi a3, zero, 128
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi a0, a3, 0
	addi a1, zero, 384
	addi a2, zero, 96
	addi a3, zero, 256
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	addi a0, a3, 0
	addi a1, zero, 416
	addi a2, zero, 224
	addi a3, zero, 128
	call {vg_gf25519_r32_mul}
	addi a3, a0, 0
	ld t3, 320(a3)
	ld a7, 352(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 328(a3)
	ld a7, 360(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 336(a3)
	ld a7, 368(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 344(a3)
	ld a7, 376(a3)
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
	sd t3, 736(a3)
	sd t4, 744(a3)
	sd t5, 752(a3)
	sd t6, 760(a3)
	lwu a4, 736(a3)
	sw a4, 864(a3)
	lwu a4, 740(a3)
	sw a4, 868(a3)
	lwu a4, 744(a3)
	sw a4, 872(a3)
	lwu a4, 748(a3)
	sw a4, 876(a3)
	lwu a4, 752(a3)
	sw a4, 880(a3)
	lwu a4, 756(a3)
	sw a4, 884(a3)
	lwu a4, 760(a3)
	sw a4, 888(a3)
	lwu a4, 764(a3)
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
	addi a2, zero, 0
	lwu a4, 864(a3)
	add a2, a2, a4
	lwu a4, 868(a3)
	add a2, a2, a4
	lwu a4, 872(a3)
	add a2, a2, a4
	lwu a4, 876(a3)
	add a2, a2, a4
	lwu a4, 880(a3)
	add a2, a2, a4
	lwu a4, 884(a3)
	add a2, a2, a4
	lwu a4, 888(a3)
	add a2, a2, a4
	lwu a4, 892(a3)
	add a2, a2, a4
	beqz a2, 235f
	addi s3, zero, 0
	j 236f
235:
	ld t3, 384(a3)
	ld a7, 416(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 392(a3)
	ld a7, 424(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 400(a3)
	ld a7, 432(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 408(a3)
	ld a7, 440(a3)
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
	sd t3, 736(a3)
	sd t4, 744(a3)
	sd t5, 752(a3)
	sd t6, 760(a3)
	lwu a4, 736(a3)
	sw a4, 864(a3)
	lwu a4, 740(a3)
	sw a4, 868(a3)
	lwu a4, 744(a3)
	sw a4, 872(a3)
	lwu a4, 748(a3)
	sw a4, 876(a3)
	lwu a4, 752(a3)
	sw a4, 880(a3)
	lwu a4, 756(a3)
	sw a4, 884(a3)
	lwu a4, 760(a3)
	sw a4, 888(a3)
	lwu a4, 764(a3)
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
	addi a2, zero, 0
	lwu a4, 864(a3)
	add a2, a2, a4
	lwu a4, 868(a3)
	add a2, a2, a4
	lwu a4, 872(a3)
	add a2, a2, a4
	lwu a4, 876(a3)
	add a2, a2, a4
	lwu a4, 880(a3)
	add a2, a2, a4
	lwu a4, 884(a3)
	add a2, a2, a4
	lwu a4, 888(a3)
	add a2, a2, a4
	lwu a4, 892(a3)
	add a2, a2, a4
	beqz a2, 237f
	addi s3, zero, 0
	j 238f
237:
	addi s3, zero, 1
238:
236:
224:
21:
	addi a0, s3, 0
	ld s0, 1024(a3)
	ld s1, 1032(a3)
	ld s2, 1040(a3)
	ld s3, 1048(a3)
	ld s4, 1056(a3)
	ld s5, 1064(a3)
	ld s6, 1072(a3)
	ld s7, 1080(a3)
	ld s8, 1088(a3)
	ld s9, 1096(a3)
	ld s10, 1104(a3)
	ld s11, 1112(a3)
	ld ra, 1120(a3)
	ret
	.p2align 6
	.option pop
