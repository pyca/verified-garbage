// The functions of `src/pbkdf2_sha512.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_pbkdf2_hmac_sha512:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -400
	ld zero, 0(sp)
	addi sp, sp, -784
	ld zero, 0(sp)
	addi t0, sp, 0
	sd ra, 0(t0)
	sd s1, 8(t0)
	sd s2, 16(t0)
	sd s3, 24(t0)
	sd s4, 32(t0)
	sd s5, 40(t0)
	sd s6, 48(t0)
	sd s7, 56(t0)
	addi s1, t0, 0
	addi s2, a3, 0
	addi s3, a4, 0
	addi s4, a5, 0
	addi s5, a6, 0
	addi s6, a2, 0
	addi a2, a0, 0
	addi a3, a1, 0
	addi a0, s1, 64
	addi a1, s1, 256
	call {vg_hmac_sha512_init_core}
	addi s7, zero, 1
	beqz s5, 20f
21:
	lwu t1, 64(s1)
	sw t1, 448(s1)
	lwu t1, 68(s1)
	sw t1, 452(s1)
	lwu t1, 72(s1)
	sw t1, 456(s1)
	lwu t1, 76(s1)
	sw t1, 460(s1)
	lwu t1, 80(s1)
	sw t1, 464(s1)
	lwu t1, 84(s1)
	sw t1, 468(s1)
	lwu t1, 88(s1)
	sw t1, 472(s1)
	lwu t1, 92(s1)
	sw t1, 476(s1)
	lwu t1, 96(s1)
	sw t1, 480(s1)
	lwu t1, 100(s1)
	sw t1, 484(s1)
	lwu t1, 104(s1)
	sw t1, 488(s1)
	lwu t1, 108(s1)
	sw t1, 492(s1)
	lwu t1, 112(s1)
	sw t1, 496(s1)
	lwu t1, 116(s1)
	sw t1, 500(s1)
	lwu t1, 120(s1)
	sw t1, 504(s1)
	lwu t1, 124(s1)
	sw t1, 508(s1)
	lwu t1, 128(s1)
	sw t1, 512(s1)
	lwu t1, 132(s1)
	sw t1, 516(s1)
	lwu t1, 136(s1)
	sw t1, 520(s1)
	lwu t1, 140(s1)
	sw t1, 524(s1)
	lwu t1, 144(s1)
	sw t1, 528(s1)
	lwu t1, 148(s1)
	sw t1, 532(s1)
	lwu t1, 152(s1)
	sw t1, 536(s1)
	lwu t1, 156(s1)
	sw t1, 540(s1)
	lwu t1, 160(s1)
	sw t1, 544(s1)
	lwu t1, 164(s1)
	sw t1, 548(s1)
	lwu t1, 168(s1)
	sw t1, 552(s1)
	lwu t1, 172(s1)
	sw t1, 556(s1)
	lwu t1, 176(s1)
	sw t1, 560(s1)
	lwu t1, 180(s1)
	sw t1, 564(s1)
	lwu t1, 184(s1)
	sw t1, 568(s1)
	lwu t1, 188(s1)
	sw t1, 572(s1)
	lwu t1, 192(s1)
	sw t1, 576(s1)
	lwu t1, 196(s1)
	sw t1, 580(s1)
	lwu t1, 200(s1)
	sw t1, 584(s1)
	lwu t1, 204(s1)
	sw t1, 588(s1)
	lwu t1, 208(s1)
	sw t1, 592(s1)
	lwu t1, 212(s1)
	sw t1, 596(s1)
	lwu t1, 216(s1)
	sw t1, 600(s1)
	lwu t1, 220(s1)
	sw t1, 604(s1)
	lwu t1, 224(s1)
	sw t1, 608(s1)
	lwu t1, 228(s1)
	sw t1, 612(s1)
	lwu t1, 232(s1)
	sw t1, 616(s1)
	lwu t1, 236(s1)
	sw t1, 620(s1)
	lwu t1, 240(s1)
	sw t1, 624(s1)
	lwu t1, 244(s1)
	sw t1, 628(s1)
	lwu t1, 248(s1)
	sw t1, 632(s1)
	lwu t1, 252(s1)
	sw t1, 636(s1)
	addi a0, s1, 448
	addi a1, zero, 128
	addi a2, s6, 0
	addi a3, s2, 0
	call {vg_sha512_update_core}
	srli t1, s7, 24
	sb t1, 768(s1)
	srli t1, s7, 16
	sb t1, 769(s1)
	srli t1, s7, 8
	sb t1, 770(s1)
	sb s7, 771(s1)
	addi a0, s1, 448
	addi a1, s2, 128
	addi a2, s1, 768
	addi a3, zero, 4
	call {vg_sha512_update_core}
	addi a0, s1, 448
	addi a1, s1, 256
	addi a2, s2, 132
	addi a3, s1, 640
	call {vg_hmac_sha512_finalize_core}
	lwu t1, 640(s1)
	sw t1, 704(s1)
	lwu t1, 644(s1)
	sw t1, 708(s1)
	lwu t1, 648(s1)
	sw t1, 712(s1)
	lwu t1, 652(s1)
	sw t1, 716(s1)
	lwu t1, 656(s1)
	sw t1, 720(s1)
	lwu t1, 660(s1)
	sw t1, 724(s1)
	lwu t1, 664(s1)
	sw t1, 728(s1)
	lwu t1, 668(s1)
	sw t1, 732(s1)
	lwu t1, 672(s1)
	sw t1, 736(s1)
	lwu t1, 676(s1)
	sw t1, 740(s1)
	lwu t1, 680(s1)
	sw t1, 744(s1)
	lwu t1, 684(s1)
	sw t1, 748(s1)
	lwu t1, 688(s1)
	sw t1, 752(s1)
	lwu t1, 692(s1)
	sw t1, 756(s1)
	lwu t1, 696(s1)
	sw t1, 760(s1)
	lwu t1, 700(s1)
	sw t1, 764(s1)
	addi a0, s1, 64
	addi a1, s1, 640
	addi a2, s3, -1
	addi a3, s1, 704
	addi a4, s1, 784
	call {vg_pbkdf2_hmac_sha512_iterate}
	addi t1, s5, -64
	srli t1, t1, 63
	addi t2, s5, 0
	bnez t1, 22f
	addi t2, zero, 64
22:
	addi t3, zero, 0
23:
	add t4, s1, t3
	lbu t1, 704(t4)
	add t4, s4, t3
	sb t1, 0(t4)
	addi t3, t3, 1
	addi t2, t2, -1
	bnez t2, 23b
	add s4, s4, t3
	sub s5, s5, t3
	addi s7, s7, 1
	bnez s5, 21b
20:
	ld ra, 0(s1)
	ld s2, 16(s1)
	ld s3, 24(s1)
	ld s4, 32(s1)
	ld s5, 40(s1)
	ld s6, 48(s1)
	ld s7, 56(s1)
	ld s1, 8(s1)
	addi sp, sp, 784
	addi sp, sp, 400
	addi t0, zero, 0
	addi sp, sp, -1696
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 26
24:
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
	bnez t2, 24b
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	addi sp, sp, 1696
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
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop
