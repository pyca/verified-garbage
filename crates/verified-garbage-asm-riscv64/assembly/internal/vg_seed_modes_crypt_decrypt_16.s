// The functions of `src/internal/vg_seed_modes_crypt_decrypt_16.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_modes_crypt_decrypt_16:
	.option push
	.option arch, +m, +c
	addi t0, s4, 48
	addi a5, t0, 0
	sd ra, 936(a5)
	sd s1, 944(a5)
	sd s2, 952(a5)
	sd s3, 960(a5)
	sd s4, 968(a5)
	sd s5, 976(a5)
	sd s6, 984(a5)
	sd s7, 992(a5)
	sd s8, 1000(a5)
	sd s9, 1008(a5)
	sd s10, 1016(a5)
	sd s11, 1024(a5)
	lui t0, 349525
	addiw t0, t0, 1365
	slli t0, t0, 32
	lui t1, 349525
	addiw t1, t1, 1365
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 832(a5)
	lui t0, 209715
	addiw t0, t0, 819
	slli t0, t0, 32
	lui t1, 209715
	addiw t1, t1, 819
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 840(a5)
	lui t0, 61681
	addiw t0, t0, -241
	slli t0, t0, 32
	lui t1, 61681
	addiw t1, t1, -241
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 848(a5)
	lui t0, 4080
	addiw t0, t0, 255
	slli t0, t0, 32
	lui t1, 4080
	addiw t1, t1, 255
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 856(a5)
	lui t0, 1044496
	addiw t0, t0, -256
	slli t0, t0, 32
	lui t1, 1044496
	addiw t1, t1, -256
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 864(a5)
	lui t0, 851917
	addiw t0, t0, -4
	slli t0, t0, 32
	lui t1, 851917
	addiw t1, t1, -4
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 872(a5)
	lui t0, 3892
	addiw t0, t0, -13
	slli t0, t0, 32
	lui t1, 3892
	addiw t1, t1, -13
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 880(a5)
	lui t0, 258048
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 258048
	addiw t1, t1, 0
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 888(a5)
	lui t0, 16
	addiw t0, t0, -817
	slli t0, t0, 32
	lui t1, 16
	addiw t1, t1, -817
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 896(a5)
	lui t0, 1035504
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 1035504
	addiw t1, t1, 0
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 904(a5)
	lui t0, 0
	addiw t0, t0, 63
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 63
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 912(a5)
	lui t0, 996351
	addiw t0, t0, 768
	slli t0, t0, 32
	lui t1, 996351
	addiw t1, t1, 768
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 920(a5)
	lui t0, 946878
	addiw t0, t0, 1835
	slli t0, t0, 32
	lui t1, 946878
	addiw t1, t1, 1835
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 928(a5)
	addi a1, s1, 0
	addi a2, s2, 0
	addi a3, s3, 0
	addi a0, a0, 120
	addi t2, zero, 16
	addi t3, a5, 1032
	addi t4, a5, 0
20:
	lbu t0, 0(t3)
	slli t0, t0, 24
	lbu t1, 1(t3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 2(t3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 3(t3)
	or t0, t0, t1
	sw t0, 576(t4)
	lbu t0, 4(t3)
	slli t0, t0, 24
	lbu t1, 5(t3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 6(t3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 7(t3)
	or t0, t0, t1
	sw t0, 640(t4)
	lbu t0, 8(t3)
	slli t0, t0, 24
	lbu t1, 9(t3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 10(t3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 11(t3)
	or t0, t0, t1
	sw t0, 704(t4)
	lbu t0, 12(t3)
	slli t0, t0, 24
	lbu t1, 13(t3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 14(t3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 15(t3)
	or t0, t0, t1
	sw t0, 768(t4)
	addi t3, t3, 16
	addi t4, t4, 4
	addi t2, t2, -1
	bnez t2, 20b
	addi a4, zero, 16
21:
	lbu t5, 0(a0)
	lbu t0, 1(a0)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(a0)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(a0)
	slli t0, t0, 24
	or t5, t5, t0
	lbu t6, 4(a0)
	lbu t0, 5(a0)
	slli t0, t0, 8
	or t6, t6, t0
	lbu t0, 6(a0)
	slli t0, t0, 16
	or t6, t6, t0
	lbu t0, 7(a0)
	slli t0, t0, 24
	or t6, t6, t0
	lwu t0, 704(a5)
	xor t0, t0, t5
	sw t0, 384(a5)
	lwu t1, 768(a5)
	xor t0, t0, t1
	xor t0, t0, t6
	sw t0, 320(a5)
	lwu t0, 708(a5)
	xor t0, t0, t5
	sw t0, 388(a5)
	lwu t1, 772(a5)
	xor t0, t0, t1
	xor t0, t0, t6
	sw t0, 324(a5)
	lwu t0, 712(a5)
	xor t0, t0, t5
	sw t0, 392(a5)
	lwu t1, 776(a5)
	xor t0, t0, t1
	xor t0, t0, t6
	sw t0, 328(a5)
	lwu t0, 716(a5)
	xor t0, t0, t5
	sw t0, 396(a5)
	lwu t1, 780(a5)
	xor t0, t0, t1
	xor t0, t0, t6
	sw t0, 332(a5)
	lwu t0, 720(a5)
	xor t0, t0, t5
	sw t0, 400(a5)
	lwu t1, 784(a5)
	xor t0, t0, t1
	xor t0, t0, t6
	sw t0, 336(a5)
	lwu t0, 724(a5)
	xor t0, t0, t5
	sw t0, 404(a5)
	lwu t1, 788(a5)
	xor t0, t0, t1
	xor t0, t0, t6
	sw t0, 340(a5)
	lwu t0, 728(a5)
	xor t0, t0, t5
	sw t0, 408(a5)
	lwu t1, 792(a5)
	xor t0, t0, t1
	xor t0, t0, t6
	sw t0, 344(a5)
	lwu t0, 732(a5)
	xor t0, t0, t5
	sw t0, 412(a5)
	lwu t1, 796(a5)
	xor t0, t0, t1
	xor t0, t0, t6
	sw t0, 348(a5)
	lwu t0, 736(a5)
	xor t0, t0, t5
	sw t0, 416(a5)
	lwu t1, 800(a5)
	xor t0, t0, t1
	xor t0, t0, t6
	sw t0, 352(a5)
	lwu t0, 740(a5)
	xor t0, t0, t5
	sw t0, 420(a5)
	lwu t1, 804(a5)
	xor t0, t0, t1
	xor t0, t0, t6
	sw t0, 356(a5)
	lwu t0, 744(a5)
	xor t0, t0, t5
	sw t0, 424(a5)
	lwu t1, 808(a5)
	xor t0, t0, t1
	xor t0, t0, t6
	sw t0, 360(a5)
	lwu t0, 748(a5)
	xor t0, t0, t5
	sw t0, 428(a5)
	lwu t1, 812(a5)
	xor t0, t0, t1
	xor t0, t0, t6
	sw t0, 364(a5)
	lwu t0, 752(a5)
	xor t0, t0, t5
	sw t0, 432(a5)
	lwu t1, 816(a5)
	xor t0, t0, t1
	xor t0, t0, t6
	sw t0, 368(a5)
	lwu t0, 756(a5)
	xor t0, t0, t5
	sw t0, 436(a5)
	lwu t1, 820(a5)
	xor t0, t0, t1
	xor t0, t0, t6
	sw t0, 372(a5)
	lwu t0, 760(a5)
	xor t0, t0, t5
	sw t0, 440(a5)
	lwu t1, 824(a5)
	xor t0, t0, t1
	xor t0, t0, t6
	sw t0, 376(a5)
	lwu t0, 764(a5)
	xor t0, t0, t5
	sw t0, 444(a5)
	lwu t1, 828(a5)
	xor t0, t0, t1
	xor t0, t0, t6
	sw t0, 380(a5)
	call {vg_seed_g16}
	lwu t0, 320(a5)
	sw t0, 448(a5)
	lwu t1, 384(a5)
	add t0, t0, t1
	sw t0, 320(a5)
	lwu t0, 324(a5)
	sw t0, 452(a5)
	lwu t1, 388(a5)
	add t0, t0, t1
	sw t0, 324(a5)
	lwu t0, 328(a5)
	sw t0, 456(a5)
	lwu t1, 392(a5)
	add t0, t0, t1
	sw t0, 328(a5)
	lwu t0, 332(a5)
	sw t0, 460(a5)
	lwu t1, 396(a5)
	add t0, t0, t1
	sw t0, 332(a5)
	lwu t0, 336(a5)
	sw t0, 464(a5)
	lwu t1, 400(a5)
	add t0, t0, t1
	sw t0, 336(a5)
	lwu t0, 340(a5)
	sw t0, 468(a5)
	lwu t1, 404(a5)
	add t0, t0, t1
	sw t0, 340(a5)
	lwu t0, 344(a5)
	sw t0, 472(a5)
	lwu t1, 408(a5)
	add t0, t0, t1
	sw t0, 344(a5)
	lwu t0, 348(a5)
	sw t0, 476(a5)
	lwu t1, 412(a5)
	add t0, t0, t1
	sw t0, 348(a5)
	lwu t0, 352(a5)
	sw t0, 480(a5)
	lwu t1, 416(a5)
	add t0, t0, t1
	sw t0, 352(a5)
	lwu t0, 356(a5)
	sw t0, 484(a5)
	lwu t1, 420(a5)
	add t0, t0, t1
	sw t0, 356(a5)
	lwu t0, 360(a5)
	sw t0, 488(a5)
	lwu t1, 424(a5)
	add t0, t0, t1
	sw t0, 360(a5)
	lwu t0, 364(a5)
	sw t0, 492(a5)
	lwu t1, 428(a5)
	add t0, t0, t1
	sw t0, 364(a5)
	lwu t0, 368(a5)
	sw t0, 496(a5)
	lwu t1, 432(a5)
	add t0, t0, t1
	sw t0, 368(a5)
	lwu t0, 372(a5)
	sw t0, 500(a5)
	lwu t1, 436(a5)
	add t0, t0, t1
	sw t0, 372(a5)
	lwu t0, 376(a5)
	sw t0, 504(a5)
	lwu t1, 440(a5)
	add t0, t0, t1
	sw t0, 376(a5)
	lwu t0, 380(a5)
	sw t0, 508(a5)
	lwu t1, 444(a5)
	add t0, t0, t1
	sw t0, 380(a5)
	call {vg_seed_g16}
	lwu t0, 320(a5)
	sw t0, 512(a5)
	lwu t1, 448(a5)
	add t0, t0, t1
	sw t0, 320(a5)
	lwu t0, 324(a5)
	sw t0, 516(a5)
	lwu t1, 452(a5)
	add t0, t0, t1
	sw t0, 324(a5)
	lwu t0, 328(a5)
	sw t0, 520(a5)
	lwu t1, 456(a5)
	add t0, t0, t1
	sw t0, 328(a5)
	lwu t0, 332(a5)
	sw t0, 524(a5)
	lwu t1, 460(a5)
	add t0, t0, t1
	sw t0, 332(a5)
	lwu t0, 336(a5)
	sw t0, 528(a5)
	lwu t1, 464(a5)
	add t0, t0, t1
	sw t0, 336(a5)
	lwu t0, 340(a5)
	sw t0, 532(a5)
	lwu t1, 468(a5)
	add t0, t0, t1
	sw t0, 340(a5)
	lwu t0, 344(a5)
	sw t0, 536(a5)
	lwu t1, 472(a5)
	add t0, t0, t1
	sw t0, 344(a5)
	lwu t0, 348(a5)
	sw t0, 540(a5)
	lwu t1, 476(a5)
	add t0, t0, t1
	sw t0, 348(a5)
	lwu t0, 352(a5)
	sw t0, 544(a5)
	lwu t1, 480(a5)
	add t0, t0, t1
	sw t0, 352(a5)
	lwu t0, 356(a5)
	sw t0, 548(a5)
	lwu t1, 484(a5)
	add t0, t0, t1
	sw t0, 356(a5)
	lwu t0, 360(a5)
	sw t0, 552(a5)
	lwu t1, 488(a5)
	add t0, t0, t1
	sw t0, 360(a5)
	lwu t0, 364(a5)
	sw t0, 556(a5)
	lwu t1, 492(a5)
	add t0, t0, t1
	sw t0, 364(a5)
	lwu t0, 368(a5)
	sw t0, 560(a5)
	lwu t1, 496(a5)
	add t0, t0, t1
	sw t0, 368(a5)
	lwu t0, 372(a5)
	sw t0, 564(a5)
	lwu t1, 500(a5)
	add t0, t0, t1
	sw t0, 372(a5)
	lwu t0, 376(a5)
	sw t0, 568(a5)
	lwu t1, 504(a5)
	add t0, t0, t1
	sw t0, 376(a5)
	lwu t0, 380(a5)
	sw t0, 572(a5)
	lwu t1, 508(a5)
	add t0, t0, t1
	sw t0, 380(a5)
	call {vg_seed_g16}
	lwu t0, 320(a5)
	lwu t1, 640(a5)
	xor t1, t1, t0
	sw t1, 640(a5)
	lwu t1, 512(a5)
	add t0, t0, t1
	lwu t1, 576(a5)
	xor t0, t0, t1
	sw t0, 576(a5)
	lwu t0, 324(a5)
	lwu t1, 644(a5)
	xor t1, t1, t0
	sw t1, 644(a5)
	lwu t1, 516(a5)
	add t0, t0, t1
	lwu t1, 580(a5)
	xor t0, t0, t1
	sw t0, 580(a5)
	lwu t0, 328(a5)
	lwu t1, 648(a5)
	xor t1, t1, t0
	sw t1, 648(a5)
	lwu t1, 520(a5)
	add t0, t0, t1
	lwu t1, 584(a5)
	xor t0, t0, t1
	sw t0, 584(a5)
	lwu t0, 332(a5)
	lwu t1, 652(a5)
	xor t1, t1, t0
	sw t1, 652(a5)
	lwu t1, 524(a5)
	add t0, t0, t1
	lwu t1, 588(a5)
	xor t0, t0, t1
	sw t0, 588(a5)
	lwu t0, 336(a5)
	lwu t1, 656(a5)
	xor t1, t1, t0
	sw t1, 656(a5)
	lwu t1, 528(a5)
	add t0, t0, t1
	lwu t1, 592(a5)
	xor t0, t0, t1
	sw t0, 592(a5)
	lwu t0, 340(a5)
	lwu t1, 660(a5)
	xor t1, t1, t0
	sw t1, 660(a5)
	lwu t1, 532(a5)
	add t0, t0, t1
	lwu t1, 596(a5)
	xor t0, t0, t1
	sw t0, 596(a5)
	lwu t0, 344(a5)
	lwu t1, 664(a5)
	xor t1, t1, t0
	sw t1, 664(a5)
	lwu t1, 536(a5)
	add t0, t0, t1
	lwu t1, 600(a5)
	xor t0, t0, t1
	sw t0, 600(a5)
	lwu t0, 348(a5)
	lwu t1, 668(a5)
	xor t1, t1, t0
	sw t1, 668(a5)
	lwu t1, 540(a5)
	add t0, t0, t1
	lwu t1, 604(a5)
	xor t0, t0, t1
	sw t0, 604(a5)
	lwu t0, 352(a5)
	lwu t1, 672(a5)
	xor t1, t1, t0
	sw t1, 672(a5)
	lwu t1, 544(a5)
	add t0, t0, t1
	lwu t1, 608(a5)
	xor t0, t0, t1
	sw t0, 608(a5)
	lwu t0, 356(a5)
	lwu t1, 676(a5)
	xor t1, t1, t0
	sw t1, 676(a5)
	lwu t1, 548(a5)
	add t0, t0, t1
	lwu t1, 612(a5)
	xor t0, t0, t1
	sw t0, 612(a5)
	lwu t0, 360(a5)
	lwu t1, 680(a5)
	xor t1, t1, t0
	sw t1, 680(a5)
	lwu t1, 552(a5)
	add t0, t0, t1
	lwu t1, 616(a5)
	xor t0, t0, t1
	sw t0, 616(a5)
	lwu t0, 364(a5)
	lwu t1, 684(a5)
	xor t1, t1, t0
	sw t1, 684(a5)
	lwu t1, 556(a5)
	add t0, t0, t1
	lwu t1, 620(a5)
	xor t0, t0, t1
	sw t0, 620(a5)
	lwu t0, 368(a5)
	lwu t1, 688(a5)
	xor t1, t1, t0
	sw t1, 688(a5)
	lwu t1, 560(a5)
	add t0, t0, t1
	lwu t1, 624(a5)
	xor t0, t0, t1
	sw t0, 624(a5)
	lwu t0, 372(a5)
	lwu t1, 692(a5)
	xor t1, t1, t0
	sw t1, 692(a5)
	lwu t1, 564(a5)
	add t0, t0, t1
	lwu t1, 628(a5)
	xor t0, t0, t1
	sw t0, 628(a5)
	lwu t0, 376(a5)
	lwu t1, 696(a5)
	xor t1, t1, t0
	sw t1, 696(a5)
	lwu t1, 568(a5)
	add t0, t0, t1
	lwu t1, 632(a5)
	xor t0, t0, t1
	sw t0, 632(a5)
	lwu t0, 380(a5)
	lwu t1, 700(a5)
	xor t1, t1, t0
	sw t1, 700(a5)
	lwu t1, 572(a5)
	add t0, t0, t1
	lwu t1, 636(a5)
	xor t0, t0, t1
	sw t0, 636(a5)
	ld t0, 576(a5)
	ld t1, 704(a5)
	sd t1, 576(a5)
	sd t0, 704(a5)
	ld t0, 584(a5)
	ld t1, 712(a5)
	sd t1, 584(a5)
	sd t0, 712(a5)
	ld t0, 592(a5)
	ld t1, 720(a5)
	sd t1, 592(a5)
	sd t0, 720(a5)
	ld t0, 600(a5)
	ld t1, 728(a5)
	sd t1, 600(a5)
	sd t0, 728(a5)
	ld t0, 608(a5)
	ld t1, 736(a5)
	sd t1, 608(a5)
	sd t0, 736(a5)
	ld t0, 616(a5)
	ld t1, 744(a5)
	sd t1, 616(a5)
	sd t0, 744(a5)
	ld t0, 624(a5)
	ld t1, 752(a5)
	sd t1, 624(a5)
	sd t0, 752(a5)
	ld t0, 632(a5)
	ld t1, 760(a5)
	sd t1, 632(a5)
	sd t0, 760(a5)
	ld t0, 640(a5)
	ld t1, 768(a5)
	sd t1, 640(a5)
	sd t0, 768(a5)
	ld t0, 648(a5)
	ld t1, 776(a5)
	sd t1, 648(a5)
	sd t0, 776(a5)
	ld t0, 656(a5)
	ld t1, 784(a5)
	sd t1, 656(a5)
	sd t0, 784(a5)
	ld t0, 664(a5)
	ld t1, 792(a5)
	sd t1, 664(a5)
	sd t0, 792(a5)
	ld t0, 672(a5)
	ld t1, 800(a5)
	sd t1, 672(a5)
	sd t0, 800(a5)
	ld t0, 680(a5)
	ld t1, 808(a5)
	sd t1, 680(a5)
	sd t0, 808(a5)
	ld t0, 688(a5)
	ld t1, 816(a5)
	sd t1, 688(a5)
	sd t0, 816(a5)
	ld t0, 696(a5)
	ld t1, 824(a5)
	sd t1, 696(a5)
	sd t0, 824(a5)
	addi a0, a0, -8
	addi a4, a4, -1
	bnez a4, 21b
	addi a0, a0, 128
	addi t2, zero, 16
	addi t3, a5, 1032
	addi t4, a5, 0
22:
	lwu t0, 704(t4)
	srli t1, t0, 24
	sb t1, 0(t3)
	srli t1, t0, 16
	sb t1, 1(t3)
	srli t1, t0, 8
	sb t1, 2(t3)
	srli t1, t0, 0
	sb t1, 3(t3)
	lwu t0, 768(t4)
	srli t1, t0, 24
	sb t1, 4(t3)
	srli t1, t0, 16
	sb t1, 5(t3)
	srli t1, t0, 8
	sb t1, 6(t3)
	srli t1, t0, 0
	sb t1, 7(t3)
	lwu t0, 576(t4)
	srli t1, t0, 24
	sb t1, 8(t3)
	srli t1, t0, 16
	sb t1, 9(t3)
	srli t1, t0, 8
	sb t1, 10(t3)
	srli t1, t0, 0
	sb t1, 11(t3)
	lwu t0, 640(t4)
	srli t1, t0, 24
	sb t1, 12(t3)
	srli t1, t0, 16
	sb t1, 13(t3)
	srli t1, t0, 8
	sb t1, 14(t3)
	srli t1, t0, 0
	sb t1, 15(t3)
	addi t3, t3, 16
	addi t4, t4, 4
	addi t2, t2, -1
	bnez t2, 22b
	addi a0, a0, -120
	ld ra, 936(a5)
	ld s1, 944(a5)
	ld s2, 952(a5)
	ld s3, 960(a5)
	ld s4, 968(a5)
	ld s5, 976(a5)
	ld s6, 984(a5)
	ld s7, 992(a5)
	ld s8, 1000(a5)
	ld s9, 1008(a5)
	ld s10, 1016(a5)
	ld s11, 1024(a5)
	addi s1, a1, 0
	addi s2, a2, 0
	addi s3, a3, 0
	addi s4, a5, -48
	ret
	.p2align 6
	.option pop
