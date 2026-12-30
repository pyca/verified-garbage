// The functions of `src/internal/vg_brainpoolp256r1_mul.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_mul:
	.option push
	.option arch, +m, +c
	sd s5, 1504(a0)
	sd s1, 1512(a0)
	sd ra, 1520(a0)
	addi s5, a0, 0
	addi a6, s5, 2047
	addi a6, a6, 1
	ld t0, 160(s5)
	sd t0, 0(a6)
	ld t0, 168(s5)
	sd t0, 8(a6)
	ld t0, 176(s5)
	sd t0, 16(a6)
	ld t0, 184(s5)
	sd t0, 24(a6)
	ld t0, 224(s5)
	sd t0, 32(a6)
	ld t0, 232(s5)
	sd t0, 40(a6)
	ld t0, 240(s5)
	sd t0, 48(a6)
	ld t0, 248(s5)
	sd t0, 56(a6)
	ld t0, 160(s5)
	sd t0, 64(a6)
	ld t0, 168(s5)
	sd t0, 72(a6)
	ld t0, 176(s5)
	sd t0, 80(a6)
	ld t0, 184(s5)
	sd t0, 88(a6)
	addi a6, s5, 2047
	addi a6, a6, 1
	ld t0, 512(s5)
	sd t0, 96(a6)
	ld t0, 520(s5)
	sd t0, 104(a6)
	ld t0, 528(s5)
	sd t0, 112(a6)
	ld t0, 536(s5)
	sd t0, 120(a6)
	ld t0, 544(s5)
	sd t0, 128(a6)
	ld t0, 552(s5)
	sd t0, 136(a6)
	ld t0, 560(s5)
	sd t0, 144(a6)
	ld t0, 568(s5)
	sd t0, 152(a6)
	ld t0, 224(s5)
	sd t0, 160(a6)
	ld t0, 232(s5)
	sd t0, 168(a6)
	ld t0, 240(s5)
	sd t0, 176(a6)
	ld t0, 248(s5)
	sd t0, 184(a6)
	ld t0, 512(s5)
	sd t0, 608(s5)
	ld t0, 520(s5)
	sd t0, 616(s5)
	ld t0, 528(s5)
	sd t0, 624(s5)
	ld t0, 536(s5)
	sd t0, 632(s5)
	ld t0, 544(s5)
	sd t0, 640(s5)
	ld t0, 552(s5)
	sd t0, 648(s5)
	ld t0, 560(s5)
	sd t0, 656(s5)
	ld t0, 568(s5)
	sd t0, 664(s5)
	ld t0, 224(s5)
	sd t0, 672(s5)
	ld t0, 232(s5)
	sd t0, 680(s5)
	ld t0, 240(s5)
	sd t0, 688(s5)
	ld t0, 248(s5)
	sd t0, 696(s5)
	addi s1, zero, 14
20:
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 512
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 544
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 672
	addi a3, zero, 224
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 640
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 608
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 512
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 544
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi s1, s1, -1
	addi t1, zero, 15
	sub t1, t1, s1
	addi t0, zero, 96
	mul t0, t0, t1
	addi a6, s5, 2047
	addi a6, a6, 1
	add a6, a6, t0
	ld t0, 704(s5)
	sd t0, 0(a6)
	ld t0, 712(s5)
	sd t0, 8(a6)
	ld t0, 720(s5)
	sd t0, 16(a6)
	ld t0, 728(s5)
	sd t0, 24(a6)
	ld t0, 736(s5)
	sd t0, 32(a6)
	ld t0, 744(s5)
	sd t0, 40(a6)
	ld t0, 752(s5)
	sd t0, 48(a6)
	ld t0, 760(s5)
	sd t0, 56(a6)
	ld t0, 768(s5)
	sd t0, 64(a6)
	ld t0, 776(s5)
	sd t0, 72(a6)
	ld t0, 784(s5)
	sd t0, 80(a6)
	ld t0, 792(s5)
	sd t0, 88(a6)
	ld t0, 704(s5)
	sd t0, 608(s5)
	ld t0, 712(s5)
	sd t0, 616(s5)
	ld t0, 720(s5)
	sd t0, 624(s5)
	ld t0, 728(s5)
	sd t0, 632(s5)
	ld t0, 736(s5)
	sd t0, 640(s5)
	ld t0, 744(s5)
	sd t0, 648(s5)
	ld t0, 752(s5)
	sd t0, 656(s5)
	ld t0, 760(s5)
	sd t0, 664(s5)
	ld t0, 768(s5)
	sd t0, 672(s5)
	ld t0, 776(s5)
	sd t0, 680(s5)
	ld t0, 784(s5)
	sd t0, 688(s5)
	ld t0, 792(s5)
	sd t0, 696(s5)
	bnez s1, 20b
	ld t0, 160(s5)
	sd t0, 512(s5)
	ld t0, 168(s5)
	sd t0, 520(s5)
	ld t0, 176(s5)
	sd t0, 528(s5)
	ld t0, 184(s5)
	sd t0, 536(s5)
	ld t0, 224(s5)
	sd t0, 544(s5)
	ld t0, 232(s5)
	sd t0, 552(s5)
	ld t0, 240(s5)
	sd t0, 560(s5)
	ld t0, 248(s5)
	sd t0, 568(s5)
	ld t0, 160(s5)
	sd t0, 576(s5)
	ld t0, 168(s5)
	sd t0, 584(s5)
	ld t0, 176(s5)
	sd t0, 592(s5)
	ld t0, 184(s5)
	sd t0, 600(s5)
	addi s1, zero, 64
	.p2align 6
21:
	addi s1, s1, -1
	srli t0, s1, 4
	slli t0, t0, 3
	add t0, t0, s5
	ld t2, 1056(t0)
	slli t1, s1, 2
	srl t2, t2, t1
	andi t2, t2, 15
	slli a1, t2, 63
	srai a1, a1, 63
	slli a2, t2, 62
	srai a2, a2, 63
	slli a3, t2, 61
	srai a3, a3, 63
	slli a4, t2, 60
	srai a4, a4, 63
	addi a0, s5, 2047
	addi a0, a0, 1
	addi a7, s5, 1920
	addi a6, zero, 12
22:
	ld t0, 0(a0)
	ld t1, 96(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 192(a0)
	ld t2, 288(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 384(a0)
	ld t2, 480(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 576(a0)
	ld t3, 672(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 768(a0)
	ld t2, 864(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 960(a0)
	ld t3, 1056(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1152(a0)
	ld t3, 1248(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1344(a0)
	ld t4, 1440(a0)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a4
	xor t0, t0, t1
	sd t0, 0(a7)
	addi a0, a0, 8
	addi a7, a7, 8
	addi a6, a6, -1
	bnez a6, 22b
	addi a0, s5, 0
	addi a1, zero, 608
	addi a2, zero, 512
	addi a3, zero, 576
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 576
	addi a3, zero, 576
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 640
	addi a2, zero, 544
	addi a3, zero, 800
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 672
	addi a2, zero, 576
	addi a3, zero, 160
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 608
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 640
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 832
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 896
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 896
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 672
	addi a3, zero, 672
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 896
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 896
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 928
	addi a3, zero, 736
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 704
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 736
	addi a3, zero, 736
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 832
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 704
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 896
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 896
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 768
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 672
	addi a2, zero, 736
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 672
	addi a2, zero, 672
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 608
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 608
	addi a2, zero, 608
	addi a3, zero, 896
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 608
	addi a2, zero, 608
	addi a3, zero, 896
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 640
	addi a2, zero, 896
	addi a3, zero, 608
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 640
	addi a2, zero, 928
	addi a3, zero, 640
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 640
	addi a2, zero, 640
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 608
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 640
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 832
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 896
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 896
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 672
	addi a3, zero, 672
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 896
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 896
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 928
	addi a3, zero, 736
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 704
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 736
	addi a3, zero, 736
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 832
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 704
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 896
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 896
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 768
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 672
	addi a2, zero, 736
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 672
	addi a2, zero, 672
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 608
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 608
	addi a2, zero, 608
	addi a3, zero, 896
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 608
	addi a2, zero, 608
	addi a3, zero, 896
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 640
	addi a2, zero, 896
	addi a3, zero, 608
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 640
	addi a2, zero, 928
	addi a3, zero, 640
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 640
	addi a2, zero, 640
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 512
	addi a2, zero, 608
	addi a3, zero, 672
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 672
	addi a3, zero, 672
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 576
	addi a2, zero, 800
	addi a3, zero, 672
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 544
	addi a2, zero, 640
	addi a3, zero, 160
	call {vg_brainpoolp256r1_add_mod_p}
	addi t3, zero, 0
	ld t4, 576(s5)
	or t3, t3, t4
	ld t4, 584(s5)
	or t3, t3, t4
	ld t4, 592(s5)
	or t3, t3, t4
	ld t4, 600(s5)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	ld t0, 544(s5)
	ld t1, 224(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 544(s5)
	ld t0, 552(s5)
	ld t1, 232(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 552(s5)
	ld t0, 560(s5)
	ld t1, 240(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 560(s5)
	ld t0, 568(s5)
	ld t1, 248(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 568(s5)
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 512
	addi a3, zero, 1920
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 544
	addi a3, zero, 1952
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 576
	addi a3, zero, 1984
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 1920
	addi a3, zero, 1952
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 576
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 1920
	addi a3, zero, 1984
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 544
	addi a3, zero, 576
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 1952
	addi a3, zero, 1984
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	ld t0, 704(s5)
	sd t0, 512(s5)
	ld t0, 712(s5)
	sd t0, 520(s5)
	ld t0, 720(s5)
	sd t0, 528(s5)
	ld t0, 728(s5)
	sd t0, 536(s5)
	ld t0, 736(s5)
	sd t0, 544(s5)
	ld t0, 744(s5)
	sd t0, 552(s5)
	ld t0, 752(s5)
	sd t0, 560(s5)
	ld t0, 760(s5)
	sd t0, 568(s5)
	ld t0, 768(s5)
	sd t0, 576(s5)
	ld t0, 776(s5)
	sd t0, 584(s5)
	ld t0, 784(s5)
	sd t0, 592(s5)
	ld t0, 792(s5)
	sd t0, 600(s5)
	bnez s1, 21b
	ld ra, 1520(s5)
	ld s1, 1512(s5)
	ld s5, 1504(s5)
	ret
	.p2align 6
	.option pop
