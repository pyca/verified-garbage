// The functions of `src/internal/vg_ed25519_verify_store_cached.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_verify_store_cached:
	.option push
	.option arch, +m, +c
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
	ret
	.p2align 6
	.option pop
