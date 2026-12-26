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
	lui t2, 0
	addiw t2, t2, 1632
	add t2, a3, t2
	slli a4, s2, 7
	add t2, t2, a4
	lwu a4, 64(a3)
	sb a4, 0(t2)
	srli a5, a4, 8
	sb a5, 1(t2)
	srli a5, a4, 16
	sb a5, 2(t2)
	srli a5, a4, 24
	sb a5, 3(t2)
	lwu a4, 68(a3)
	sb a4, 4(t2)
	srli a5, a4, 8
	sb a5, 5(t2)
	srli a5, a4, 16
	sb a5, 6(t2)
	srli a5, a4, 24
	sb a5, 7(t2)
	lwu a4, 72(a3)
	sb a4, 8(t2)
	srli a5, a4, 8
	sb a5, 9(t2)
	srli a5, a4, 16
	sb a5, 10(t2)
	srli a5, a4, 24
	sb a5, 11(t2)
	lwu a4, 76(a3)
	sb a4, 12(t2)
	srli a5, a4, 8
	sb a5, 13(t2)
	srli a5, a4, 16
	sb a5, 14(t2)
	srli a5, a4, 24
	sb a5, 15(t2)
	lwu a4, 80(a3)
	sb a4, 16(t2)
	srli a5, a4, 8
	sb a5, 17(t2)
	srli a5, a4, 16
	sb a5, 18(t2)
	srli a5, a4, 24
	sb a5, 19(t2)
	lwu a4, 84(a3)
	sb a4, 20(t2)
	srli a5, a4, 8
	sb a5, 21(t2)
	srli a5, a4, 16
	sb a5, 22(t2)
	srli a5, a4, 24
	sb a5, 23(t2)
	lwu a4, 88(a3)
	sb a4, 24(t2)
	srli a5, a4, 8
	sb a5, 25(t2)
	srli a5, a4, 16
	sb a5, 26(t2)
	srli a5, a4, 24
	sb a5, 27(t2)
	lwu a4, 92(a3)
	sb a4, 28(t2)
	srli a5, a4, 8
	sb a5, 29(t2)
	srli a5, a4, 16
	sb a5, 30(t2)
	srli a5, a4, 24
	sb a5, 31(t2)
	lwu a4, 96(a3)
	sb a4, 32(t2)
	srli a5, a4, 8
	sb a5, 33(t2)
	srli a5, a4, 16
	sb a5, 34(t2)
	srli a5, a4, 24
	sb a5, 35(t2)
	lwu a4, 100(a3)
	sb a4, 36(t2)
	srli a5, a4, 8
	sb a5, 37(t2)
	srli a5, a4, 16
	sb a5, 38(t2)
	srli a5, a4, 24
	sb a5, 39(t2)
	lwu a4, 104(a3)
	sb a4, 40(t2)
	srli a5, a4, 8
	sb a5, 41(t2)
	srli a5, a4, 16
	sb a5, 42(t2)
	srli a5, a4, 24
	sb a5, 43(t2)
	lwu a4, 108(a3)
	sb a4, 44(t2)
	srli a5, a4, 8
	sb a5, 45(t2)
	srli a5, a4, 16
	sb a5, 46(t2)
	srli a5, a4, 24
	sb a5, 47(t2)
	lwu a4, 112(a3)
	sb a4, 48(t2)
	srli a5, a4, 8
	sb a5, 49(t2)
	srli a5, a4, 16
	sb a5, 50(t2)
	srli a5, a4, 24
	sb a5, 51(t2)
	lwu a4, 116(a3)
	sb a4, 52(t2)
	srli a5, a4, 8
	sb a5, 53(t2)
	srli a5, a4, 16
	sb a5, 54(t2)
	srli a5, a4, 24
	sb a5, 55(t2)
	lwu a4, 120(a3)
	sb a4, 56(t2)
	srli a5, a4, 8
	sb a5, 57(t2)
	srli a5, a4, 16
	sb a5, 58(t2)
	srli a5, a4, 24
	sb a5, 59(t2)
	lwu a4, 124(a3)
	sb a4, 60(t2)
	srli a5, a4, 8
	sb a5, 61(t2)
	srli a5, a4, 16
	sb a5, 62(t2)
	srli a5, a4, 24
	sb a5, 63(t2)
	lwu a4, 128(a3)
	sb a4, 64(t2)
	srli a5, a4, 8
	sb a5, 65(t2)
	srli a5, a4, 16
	sb a5, 66(t2)
	srli a5, a4, 24
	sb a5, 67(t2)
	lwu a4, 132(a3)
	sb a4, 68(t2)
	srli a5, a4, 8
	sb a5, 69(t2)
	srli a5, a4, 16
	sb a5, 70(t2)
	srli a5, a4, 24
	sb a5, 71(t2)
	lwu a4, 136(a3)
	sb a4, 72(t2)
	srli a5, a4, 8
	sb a5, 73(t2)
	srli a5, a4, 16
	sb a5, 74(t2)
	srli a5, a4, 24
	sb a5, 75(t2)
	lwu a4, 140(a3)
	sb a4, 76(t2)
	srli a5, a4, 8
	sb a5, 77(t2)
	srli a5, a4, 16
	sb a5, 78(t2)
	srli a5, a4, 24
	sb a5, 79(t2)
	lwu a4, 144(a3)
	sb a4, 80(t2)
	srli a5, a4, 8
	sb a5, 81(t2)
	srli a5, a4, 16
	sb a5, 82(t2)
	srli a5, a4, 24
	sb a5, 83(t2)
	lwu a4, 148(a3)
	sb a4, 84(t2)
	srli a5, a4, 8
	sb a5, 85(t2)
	srli a5, a4, 16
	sb a5, 86(t2)
	srli a5, a4, 24
	sb a5, 87(t2)
	lwu a4, 152(a3)
	sb a4, 88(t2)
	srli a5, a4, 8
	sb a5, 89(t2)
	srli a5, a4, 16
	sb a5, 90(t2)
	srli a5, a4, 24
	sb a5, 91(t2)
	lwu a4, 156(a3)
	sb a4, 92(t2)
	srli a5, a4, 8
	sb a5, 93(t2)
	srli a5, a4, 16
	sb a5, 94(t2)
	srli a5, a4, 24
	sb a5, 95(t2)
	lwu a4, 160(a3)
	sb a4, 96(t2)
	srli a5, a4, 8
	sb a5, 97(t2)
	srli a5, a4, 16
	sb a5, 98(t2)
	srli a5, a4, 24
	sb a5, 99(t2)
	lwu a4, 164(a3)
	sb a4, 100(t2)
	srli a5, a4, 8
	sb a5, 101(t2)
	srli a5, a4, 16
	sb a5, 102(t2)
	srli a5, a4, 24
	sb a5, 103(t2)
	lwu a4, 168(a3)
	sb a4, 104(t2)
	srli a5, a4, 8
	sb a5, 105(t2)
	srli a5, a4, 16
	sb a5, 106(t2)
	srli a5, a4, 24
	sb a5, 107(t2)
	lwu a4, 172(a3)
	sb a4, 108(t2)
	srli a5, a4, 8
	sb a5, 109(t2)
	srli a5, a4, 16
	sb a5, 110(t2)
	srli a5, a4, 24
	sb a5, 111(t2)
	lwu a4, 176(a3)
	sb a4, 112(t2)
	srli a5, a4, 8
	sb a5, 113(t2)
	srli a5, a4, 16
	sb a5, 114(t2)
	srli a5, a4, 24
	sb a5, 115(t2)
	lwu a4, 180(a3)
	sb a4, 116(t2)
	srli a5, a4, 8
	sb a5, 117(t2)
	srli a5, a4, 16
	sb a5, 118(t2)
	srli a5, a4, 24
	sb a5, 119(t2)
	lwu a4, 184(a3)
	sb a4, 120(t2)
	srli a5, a4, 8
	sb a5, 121(t2)
	srli a5, a4, 16
	sb a5, 122(t2)
	srli a5, a4, 24
	sb a5, 123(t2)
	lwu a4, 188(a3)
	sb a4, 124(t2)
	srli a5, a4, 8
	sb a5, 125(t2)
	srli a5, a4, 16
	sb a5, 126(t2)
	srli a5, a4, 24
	sb a5, 127(t2)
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
