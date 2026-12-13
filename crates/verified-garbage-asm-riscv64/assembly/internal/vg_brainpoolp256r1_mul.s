// The functions of `src/internal/vg_brainpoolp256r1_mul.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_mul:
	.option push
	.option arch, +m, +c
	sd s0, 1504(a0)
	sd s1, 1512(a0)
	sd ra, 1520(a0)
	addi s0, a0, 0
	addi a6, s0, 2047
	addi a6, a6, 1
	ld t0, 160(s0)
	sd t0, 0(a6)
	ld t0, 168(s0)
	sd t0, 8(a6)
	ld t0, 176(s0)
	sd t0, 16(a6)
	ld t0, 184(s0)
	sd t0, 24(a6)
	ld t0, 224(s0)
	sd t0, 32(a6)
	ld t0, 232(s0)
	sd t0, 40(a6)
	ld t0, 240(s0)
	sd t0, 48(a6)
	ld t0, 248(s0)
	sd t0, 56(a6)
	ld t0, 160(s0)
	sd t0, 64(a6)
	ld t0, 168(s0)
	sd t0, 72(a6)
	ld t0, 176(s0)
	sd t0, 80(a6)
	ld t0, 184(s0)
	sd t0, 88(a6)
	addi a6, s0, 2047
	addi a6, a6, 1
	ld t0, 512(s0)
	sd t0, 96(a6)
	ld t0, 520(s0)
	sd t0, 104(a6)
	ld t0, 528(s0)
	sd t0, 112(a6)
	ld t0, 536(s0)
	sd t0, 120(a6)
	ld t0, 544(s0)
	sd t0, 128(a6)
	ld t0, 552(s0)
	sd t0, 136(a6)
	ld t0, 560(s0)
	sd t0, 144(a6)
	ld t0, 568(s0)
	sd t0, 152(a6)
	ld t0, 224(s0)
	sd t0, 160(a6)
	ld t0, 232(s0)
	sd t0, 168(a6)
	ld t0, 240(s0)
	sd t0, 176(a6)
	ld t0, 248(s0)
	sd t0, 184(a6)
	ld t0, 512(s0)
	sd t0, 608(s0)
	ld t0, 520(s0)
	sd t0, 616(s0)
	ld t0, 528(s0)
	sd t0, 624(s0)
	ld t0, 536(s0)
	sd t0, 632(s0)
	ld t0, 544(s0)
	sd t0, 640(s0)
	ld t0, 552(s0)
	sd t0, 648(s0)
	ld t0, 560(s0)
	sd t0, 656(s0)
	ld t0, 568(s0)
	sd t0, 664(s0)
	ld t0, 224(s0)
	sd t0, 672(s0)
	ld t0, 232(s0)
	sd t0, 680(s0)
	ld t0, 240(s0)
	sd t0, 688(s0)
	ld t0, 248(s0)
	sd t0, 696(s0)
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 512
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 544
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 672
	addi a3, zero, 224
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 640
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 608
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 512
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 544
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a6, s0, 2047
	addi a6, a6, 1
	ld t0, 704(s0)
	sd t0, 192(a6)
	ld t0, 712(s0)
	sd t0, 200(a6)
	ld t0, 720(s0)
	sd t0, 208(a6)
	ld t0, 728(s0)
	sd t0, 216(a6)
	ld t0, 736(s0)
	sd t0, 224(a6)
	ld t0, 744(s0)
	sd t0, 232(a6)
	ld t0, 752(s0)
	sd t0, 240(a6)
	ld t0, 760(s0)
	sd t0, 248(a6)
	ld t0, 768(s0)
	sd t0, 256(a6)
	ld t0, 776(s0)
	sd t0, 264(a6)
	ld t0, 784(s0)
	sd t0, 272(a6)
	ld t0, 792(s0)
	sd t0, 280(a6)
	ld t0, 704(s0)
	sd t0, 608(s0)
	ld t0, 712(s0)
	sd t0, 616(s0)
	ld t0, 720(s0)
	sd t0, 624(s0)
	ld t0, 728(s0)
	sd t0, 632(s0)
	ld t0, 736(s0)
	sd t0, 640(s0)
	ld t0, 744(s0)
	sd t0, 648(s0)
	ld t0, 752(s0)
	sd t0, 656(s0)
	ld t0, 760(s0)
	sd t0, 664(s0)
	ld t0, 768(s0)
	sd t0, 672(s0)
	ld t0, 776(s0)
	sd t0, 680(s0)
	ld t0, 784(s0)
	sd t0, 688(s0)
	ld t0, 792(s0)
	sd t0, 696(s0)
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 512
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 544
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 672
	addi a3, zero, 224
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 640
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 608
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 512
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 544
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a6, s0, 2047
	addi a6, a6, 1
	ld t0, 704(s0)
	sd t0, 288(a6)
	ld t0, 712(s0)
	sd t0, 296(a6)
	ld t0, 720(s0)
	sd t0, 304(a6)
	ld t0, 728(s0)
	sd t0, 312(a6)
	ld t0, 736(s0)
	sd t0, 320(a6)
	ld t0, 744(s0)
	sd t0, 328(a6)
	ld t0, 752(s0)
	sd t0, 336(a6)
	ld t0, 760(s0)
	sd t0, 344(a6)
	ld t0, 768(s0)
	sd t0, 352(a6)
	ld t0, 776(s0)
	sd t0, 360(a6)
	ld t0, 784(s0)
	sd t0, 368(a6)
	ld t0, 792(s0)
	sd t0, 376(a6)
	ld t0, 704(s0)
	sd t0, 608(s0)
	ld t0, 712(s0)
	sd t0, 616(s0)
	ld t0, 720(s0)
	sd t0, 624(s0)
	ld t0, 728(s0)
	sd t0, 632(s0)
	ld t0, 736(s0)
	sd t0, 640(s0)
	ld t0, 744(s0)
	sd t0, 648(s0)
	ld t0, 752(s0)
	sd t0, 656(s0)
	ld t0, 760(s0)
	sd t0, 664(s0)
	ld t0, 768(s0)
	sd t0, 672(s0)
	ld t0, 776(s0)
	sd t0, 680(s0)
	ld t0, 784(s0)
	sd t0, 688(s0)
	ld t0, 792(s0)
	sd t0, 696(s0)
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 512
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 544
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 672
	addi a3, zero, 224
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 640
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 608
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 512
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 544
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a6, s0, 2047
	addi a6, a6, 1
	ld t0, 704(s0)
	sd t0, 384(a6)
	ld t0, 712(s0)
	sd t0, 392(a6)
	ld t0, 720(s0)
	sd t0, 400(a6)
	ld t0, 728(s0)
	sd t0, 408(a6)
	ld t0, 736(s0)
	sd t0, 416(a6)
	ld t0, 744(s0)
	sd t0, 424(a6)
	ld t0, 752(s0)
	sd t0, 432(a6)
	ld t0, 760(s0)
	sd t0, 440(a6)
	ld t0, 768(s0)
	sd t0, 448(a6)
	ld t0, 776(s0)
	sd t0, 456(a6)
	ld t0, 784(s0)
	sd t0, 464(a6)
	ld t0, 792(s0)
	sd t0, 472(a6)
	ld t0, 704(s0)
	sd t0, 608(s0)
	ld t0, 712(s0)
	sd t0, 616(s0)
	ld t0, 720(s0)
	sd t0, 624(s0)
	ld t0, 728(s0)
	sd t0, 632(s0)
	ld t0, 736(s0)
	sd t0, 640(s0)
	ld t0, 744(s0)
	sd t0, 648(s0)
	ld t0, 752(s0)
	sd t0, 656(s0)
	ld t0, 760(s0)
	sd t0, 664(s0)
	ld t0, 768(s0)
	sd t0, 672(s0)
	ld t0, 776(s0)
	sd t0, 680(s0)
	ld t0, 784(s0)
	sd t0, 688(s0)
	ld t0, 792(s0)
	sd t0, 696(s0)
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 512
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 544
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 672
	addi a3, zero, 224
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 640
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 608
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 512
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 544
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a6, s0, 2047
	addi a6, a6, 1
	ld t0, 704(s0)
	sd t0, 480(a6)
	ld t0, 712(s0)
	sd t0, 488(a6)
	ld t0, 720(s0)
	sd t0, 496(a6)
	ld t0, 728(s0)
	sd t0, 504(a6)
	ld t0, 736(s0)
	sd t0, 512(a6)
	ld t0, 744(s0)
	sd t0, 520(a6)
	ld t0, 752(s0)
	sd t0, 528(a6)
	ld t0, 760(s0)
	sd t0, 536(a6)
	ld t0, 768(s0)
	sd t0, 544(a6)
	ld t0, 776(s0)
	sd t0, 552(a6)
	ld t0, 784(s0)
	sd t0, 560(a6)
	ld t0, 792(s0)
	sd t0, 568(a6)
	ld t0, 704(s0)
	sd t0, 608(s0)
	ld t0, 712(s0)
	sd t0, 616(s0)
	ld t0, 720(s0)
	sd t0, 624(s0)
	ld t0, 728(s0)
	sd t0, 632(s0)
	ld t0, 736(s0)
	sd t0, 640(s0)
	ld t0, 744(s0)
	sd t0, 648(s0)
	ld t0, 752(s0)
	sd t0, 656(s0)
	ld t0, 760(s0)
	sd t0, 664(s0)
	ld t0, 768(s0)
	sd t0, 672(s0)
	ld t0, 776(s0)
	sd t0, 680(s0)
	ld t0, 784(s0)
	sd t0, 688(s0)
	ld t0, 792(s0)
	sd t0, 696(s0)
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 512
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 544
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 672
	addi a3, zero, 224
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 640
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 608
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 512
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 544
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a6, s0, 2047
	addi a6, a6, 1
	ld t0, 704(s0)
	sd t0, 576(a6)
	ld t0, 712(s0)
	sd t0, 584(a6)
	ld t0, 720(s0)
	sd t0, 592(a6)
	ld t0, 728(s0)
	sd t0, 600(a6)
	ld t0, 736(s0)
	sd t0, 608(a6)
	ld t0, 744(s0)
	sd t0, 616(a6)
	ld t0, 752(s0)
	sd t0, 624(a6)
	ld t0, 760(s0)
	sd t0, 632(a6)
	ld t0, 768(s0)
	sd t0, 640(a6)
	ld t0, 776(s0)
	sd t0, 648(a6)
	ld t0, 784(s0)
	sd t0, 656(a6)
	ld t0, 792(s0)
	sd t0, 664(a6)
	ld t0, 704(s0)
	sd t0, 608(s0)
	ld t0, 712(s0)
	sd t0, 616(s0)
	ld t0, 720(s0)
	sd t0, 624(s0)
	ld t0, 728(s0)
	sd t0, 632(s0)
	ld t0, 736(s0)
	sd t0, 640(s0)
	ld t0, 744(s0)
	sd t0, 648(s0)
	ld t0, 752(s0)
	sd t0, 656(s0)
	ld t0, 760(s0)
	sd t0, 664(s0)
	ld t0, 768(s0)
	sd t0, 672(s0)
	ld t0, 776(s0)
	sd t0, 680(s0)
	ld t0, 784(s0)
	sd t0, 688(s0)
	ld t0, 792(s0)
	sd t0, 696(s0)
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 512
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 544
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 672
	addi a3, zero, 224
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 640
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 608
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 512
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 544
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a6, s0, 2047
	addi a6, a6, 1
	ld t0, 704(s0)
	sd t0, 672(a6)
	ld t0, 712(s0)
	sd t0, 680(a6)
	ld t0, 720(s0)
	sd t0, 688(a6)
	ld t0, 728(s0)
	sd t0, 696(a6)
	ld t0, 736(s0)
	sd t0, 704(a6)
	ld t0, 744(s0)
	sd t0, 712(a6)
	ld t0, 752(s0)
	sd t0, 720(a6)
	ld t0, 760(s0)
	sd t0, 728(a6)
	ld t0, 768(s0)
	sd t0, 736(a6)
	ld t0, 776(s0)
	sd t0, 744(a6)
	ld t0, 784(s0)
	sd t0, 752(a6)
	ld t0, 792(s0)
	sd t0, 760(a6)
	ld t0, 704(s0)
	sd t0, 608(s0)
	ld t0, 712(s0)
	sd t0, 616(s0)
	ld t0, 720(s0)
	sd t0, 624(s0)
	ld t0, 728(s0)
	sd t0, 632(s0)
	ld t0, 736(s0)
	sd t0, 640(s0)
	ld t0, 744(s0)
	sd t0, 648(s0)
	ld t0, 752(s0)
	sd t0, 656(s0)
	ld t0, 760(s0)
	sd t0, 664(s0)
	ld t0, 768(s0)
	sd t0, 672(s0)
	ld t0, 776(s0)
	sd t0, 680(s0)
	ld t0, 784(s0)
	sd t0, 688(s0)
	ld t0, 792(s0)
	sd t0, 696(s0)
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 512
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 544
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 672
	addi a3, zero, 224
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 640
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 608
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 512
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 544
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a6, s0, 2047
	addi a6, a6, 1
	ld t0, 704(s0)
	sd t0, 768(a6)
	ld t0, 712(s0)
	sd t0, 776(a6)
	ld t0, 720(s0)
	sd t0, 784(a6)
	ld t0, 728(s0)
	sd t0, 792(a6)
	ld t0, 736(s0)
	sd t0, 800(a6)
	ld t0, 744(s0)
	sd t0, 808(a6)
	ld t0, 752(s0)
	sd t0, 816(a6)
	ld t0, 760(s0)
	sd t0, 824(a6)
	ld t0, 768(s0)
	sd t0, 832(a6)
	ld t0, 776(s0)
	sd t0, 840(a6)
	ld t0, 784(s0)
	sd t0, 848(a6)
	ld t0, 792(s0)
	sd t0, 856(a6)
	ld t0, 704(s0)
	sd t0, 608(s0)
	ld t0, 712(s0)
	sd t0, 616(s0)
	ld t0, 720(s0)
	sd t0, 624(s0)
	ld t0, 728(s0)
	sd t0, 632(s0)
	ld t0, 736(s0)
	sd t0, 640(s0)
	ld t0, 744(s0)
	sd t0, 648(s0)
	ld t0, 752(s0)
	sd t0, 656(s0)
	ld t0, 760(s0)
	sd t0, 664(s0)
	ld t0, 768(s0)
	sd t0, 672(s0)
	ld t0, 776(s0)
	sd t0, 680(s0)
	ld t0, 784(s0)
	sd t0, 688(s0)
	ld t0, 792(s0)
	sd t0, 696(s0)
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 512
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 544
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 672
	addi a3, zero, 224
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 640
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 608
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 512
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 544
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a6, s0, 2047
	addi a6, a6, 1
	ld t0, 704(s0)
	sd t0, 864(a6)
	ld t0, 712(s0)
	sd t0, 872(a6)
	ld t0, 720(s0)
	sd t0, 880(a6)
	ld t0, 728(s0)
	sd t0, 888(a6)
	ld t0, 736(s0)
	sd t0, 896(a6)
	ld t0, 744(s0)
	sd t0, 904(a6)
	ld t0, 752(s0)
	sd t0, 912(a6)
	ld t0, 760(s0)
	sd t0, 920(a6)
	ld t0, 768(s0)
	sd t0, 928(a6)
	ld t0, 776(s0)
	sd t0, 936(a6)
	ld t0, 784(s0)
	sd t0, 944(a6)
	ld t0, 792(s0)
	sd t0, 952(a6)
	ld t0, 704(s0)
	sd t0, 608(s0)
	ld t0, 712(s0)
	sd t0, 616(s0)
	ld t0, 720(s0)
	sd t0, 624(s0)
	ld t0, 728(s0)
	sd t0, 632(s0)
	ld t0, 736(s0)
	sd t0, 640(s0)
	ld t0, 744(s0)
	sd t0, 648(s0)
	ld t0, 752(s0)
	sd t0, 656(s0)
	ld t0, 760(s0)
	sd t0, 664(s0)
	ld t0, 768(s0)
	sd t0, 672(s0)
	ld t0, 776(s0)
	sd t0, 680(s0)
	ld t0, 784(s0)
	sd t0, 688(s0)
	ld t0, 792(s0)
	sd t0, 696(s0)
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 512
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 544
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 672
	addi a3, zero, 224
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 640
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 608
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 512
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 544
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a6, s0, 2047
	addi a6, a6, 1
	ld t0, 704(s0)
	sd t0, 960(a6)
	ld t0, 712(s0)
	sd t0, 968(a6)
	ld t0, 720(s0)
	sd t0, 976(a6)
	ld t0, 728(s0)
	sd t0, 984(a6)
	ld t0, 736(s0)
	sd t0, 992(a6)
	ld t0, 744(s0)
	sd t0, 1000(a6)
	ld t0, 752(s0)
	sd t0, 1008(a6)
	ld t0, 760(s0)
	sd t0, 1016(a6)
	ld t0, 768(s0)
	sd t0, 1024(a6)
	ld t0, 776(s0)
	sd t0, 1032(a6)
	ld t0, 784(s0)
	sd t0, 1040(a6)
	ld t0, 792(s0)
	sd t0, 1048(a6)
	ld t0, 704(s0)
	sd t0, 608(s0)
	ld t0, 712(s0)
	sd t0, 616(s0)
	ld t0, 720(s0)
	sd t0, 624(s0)
	ld t0, 728(s0)
	sd t0, 632(s0)
	ld t0, 736(s0)
	sd t0, 640(s0)
	ld t0, 744(s0)
	sd t0, 648(s0)
	ld t0, 752(s0)
	sd t0, 656(s0)
	ld t0, 760(s0)
	sd t0, 664(s0)
	ld t0, 768(s0)
	sd t0, 672(s0)
	ld t0, 776(s0)
	sd t0, 680(s0)
	ld t0, 784(s0)
	sd t0, 688(s0)
	ld t0, 792(s0)
	sd t0, 696(s0)
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 512
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 544
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 672
	addi a3, zero, 224
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 640
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 608
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 512
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 544
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a6, s0, 2047
	addi a6, a6, 1
	ld t0, 704(s0)
	sd t0, 1056(a6)
	ld t0, 712(s0)
	sd t0, 1064(a6)
	ld t0, 720(s0)
	sd t0, 1072(a6)
	ld t0, 728(s0)
	sd t0, 1080(a6)
	ld t0, 736(s0)
	sd t0, 1088(a6)
	ld t0, 744(s0)
	sd t0, 1096(a6)
	ld t0, 752(s0)
	sd t0, 1104(a6)
	ld t0, 760(s0)
	sd t0, 1112(a6)
	ld t0, 768(s0)
	sd t0, 1120(a6)
	ld t0, 776(s0)
	sd t0, 1128(a6)
	ld t0, 784(s0)
	sd t0, 1136(a6)
	ld t0, 792(s0)
	sd t0, 1144(a6)
	ld t0, 704(s0)
	sd t0, 608(s0)
	ld t0, 712(s0)
	sd t0, 616(s0)
	ld t0, 720(s0)
	sd t0, 624(s0)
	ld t0, 728(s0)
	sd t0, 632(s0)
	ld t0, 736(s0)
	sd t0, 640(s0)
	ld t0, 744(s0)
	sd t0, 648(s0)
	ld t0, 752(s0)
	sd t0, 656(s0)
	ld t0, 760(s0)
	sd t0, 664(s0)
	ld t0, 768(s0)
	sd t0, 672(s0)
	ld t0, 776(s0)
	sd t0, 680(s0)
	ld t0, 784(s0)
	sd t0, 688(s0)
	ld t0, 792(s0)
	sd t0, 696(s0)
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 512
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 544
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 672
	addi a3, zero, 224
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 640
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 608
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 512
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 544
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a6, s0, 2047
	addi a6, a6, 1
	ld t0, 704(s0)
	sd t0, 1152(a6)
	ld t0, 712(s0)
	sd t0, 1160(a6)
	ld t0, 720(s0)
	sd t0, 1168(a6)
	ld t0, 728(s0)
	sd t0, 1176(a6)
	ld t0, 736(s0)
	sd t0, 1184(a6)
	ld t0, 744(s0)
	sd t0, 1192(a6)
	ld t0, 752(s0)
	sd t0, 1200(a6)
	ld t0, 760(s0)
	sd t0, 1208(a6)
	ld t0, 768(s0)
	sd t0, 1216(a6)
	ld t0, 776(s0)
	sd t0, 1224(a6)
	ld t0, 784(s0)
	sd t0, 1232(a6)
	ld t0, 792(s0)
	sd t0, 1240(a6)
	ld t0, 704(s0)
	sd t0, 608(s0)
	ld t0, 712(s0)
	sd t0, 616(s0)
	ld t0, 720(s0)
	sd t0, 624(s0)
	ld t0, 728(s0)
	sd t0, 632(s0)
	ld t0, 736(s0)
	sd t0, 640(s0)
	ld t0, 744(s0)
	sd t0, 648(s0)
	ld t0, 752(s0)
	sd t0, 656(s0)
	ld t0, 760(s0)
	sd t0, 664(s0)
	ld t0, 768(s0)
	sd t0, 672(s0)
	ld t0, 776(s0)
	sd t0, 680(s0)
	ld t0, 784(s0)
	sd t0, 688(s0)
	ld t0, 792(s0)
	sd t0, 696(s0)
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 512
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 544
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 672
	addi a3, zero, 224
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 640
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 608
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 512
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 544
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a6, s0, 2047
	addi a6, a6, 1
	ld t0, 704(s0)
	sd t0, 1248(a6)
	ld t0, 712(s0)
	sd t0, 1256(a6)
	ld t0, 720(s0)
	sd t0, 1264(a6)
	ld t0, 728(s0)
	sd t0, 1272(a6)
	ld t0, 736(s0)
	sd t0, 1280(a6)
	ld t0, 744(s0)
	sd t0, 1288(a6)
	ld t0, 752(s0)
	sd t0, 1296(a6)
	ld t0, 760(s0)
	sd t0, 1304(a6)
	ld t0, 768(s0)
	sd t0, 1312(a6)
	ld t0, 776(s0)
	sd t0, 1320(a6)
	ld t0, 784(s0)
	sd t0, 1328(a6)
	ld t0, 792(s0)
	sd t0, 1336(a6)
	ld t0, 704(s0)
	sd t0, 608(s0)
	ld t0, 712(s0)
	sd t0, 616(s0)
	ld t0, 720(s0)
	sd t0, 624(s0)
	ld t0, 728(s0)
	sd t0, 632(s0)
	ld t0, 736(s0)
	sd t0, 640(s0)
	ld t0, 744(s0)
	sd t0, 648(s0)
	ld t0, 752(s0)
	sd t0, 656(s0)
	ld t0, 760(s0)
	sd t0, 664(s0)
	ld t0, 768(s0)
	sd t0, 672(s0)
	ld t0, 776(s0)
	sd t0, 680(s0)
	ld t0, 784(s0)
	sd t0, 688(s0)
	ld t0, 792(s0)
	sd t0, 696(s0)
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 512
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 544
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 672
	addi a3, zero, 224
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 640
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 608
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 512
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 544
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a6, s0, 2047
	addi a6, a6, 1
	ld t0, 704(s0)
	sd t0, 1344(a6)
	ld t0, 712(s0)
	sd t0, 1352(a6)
	ld t0, 720(s0)
	sd t0, 1360(a6)
	ld t0, 728(s0)
	sd t0, 1368(a6)
	ld t0, 736(s0)
	sd t0, 1376(a6)
	ld t0, 744(s0)
	sd t0, 1384(a6)
	ld t0, 752(s0)
	sd t0, 1392(a6)
	ld t0, 760(s0)
	sd t0, 1400(a6)
	ld t0, 768(s0)
	sd t0, 1408(a6)
	ld t0, 776(s0)
	sd t0, 1416(a6)
	ld t0, 784(s0)
	sd t0, 1424(a6)
	ld t0, 792(s0)
	sd t0, 1432(a6)
	ld t0, 704(s0)
	sd t0, 608(s0)
	ld t0, 712(s0)
	sd t0, 616(s0)
	ld t0, 720(s0)
	sd t0, 624(s0)
	ld t0, 728(s0)
	sd t0, 632(s0)
	ld t0, 736(s0)
	sd t0, 640(s0)
	ld t0, 744(s0)
	sd t0, 648(s0)
	ld t0, 752(s0)
	sd t0, 656(s0)
	ld t0, 760(s0)
	sd t0, 664(s0)
	ld t0, 768(s0)
	sd t0, 672(s0)
	ld t0, 776(s0)
	sd t0, 680(s0)
	ld t0, 784(s0)
	sd t0, 688(s0)
	ld t0, 792(s0)
	sd t0, 696(s0)
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 512
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 544
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 672
	addi a3, zero, 224
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 640
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 608
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 512
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 544
	addi a3, zero, 224
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a6, s0, 2047
	addi a6, a6, 1
	ld t0, 704(s0)
	sd t0, 1440(a6)
	ld t0, 712(s0)
	sd t0, 1448(a6)
	ld t0, 720(s0)
	sd t0, 1456(a6)
	ld t0, 728(s0)
	sd t0, 1464(a6)
	ld t0, 736(s0)
	sd t0, 1472(a6)
	ld t0, 744(s0)
	sd t0, 1480(a6)
	ld t0, 752(s0)
	sd t0, 1488(a6)
	ld t0, 760(s0)
	sd t0, 1496(a6)
	ld t0, 768(s0)
	sd t0, 1504(a6)
	ld t0, 776(s0)
	sd t0, 1512(a6)
	ld t0, 784(s0)
	sd t0, 1520(a6)
	ld t0, 792(s0)
	sd t0, 1528(a6)
	ld t0, 704(s0)
	sd t0, 608(s0)
	ld t0, 712(s0)
	sd t0, 616(s0)
	ld t0, 720(s0)
	sd t0, 624(s0)
	ld t0, 728(s0)
	sd t0, 632(s0)
	ld t0, 736(s0)
	sd t0, 640(s0)
	ld t0, 744(s0)
	sd t0, 648(s0)
	ld t0, 752(s0)
	sd t0, 656(s0)
	ld t0, 760(s0)
	sd t0, 664(s0)
	ld t0, 768(s0)
	sd t0, 672(s0)
	ld t0, 776(s0)
	sd t0, 680(s0)
	ld t0, 784(s0)
	sd t0, 688(s0)
	ld t0, 792(s0)
	sd t0, 696(s0)
	ld t0, 160(s0)
	sd t0, 512(s0)
	ld t0, 168(s0)
	sd t0, 520(s0)
	ld t0, 176(s0)
	sd t0, 528(s0)
	ld t0, 184(s0)
	sd t0, 536(s0)
	ld t0, 224(s0)
	sd t0, 544(s0)
	ld t0, 232(s0)
	sd t0, 552(s0)
	ld t0, 240(s0)
	sd t0, 560(s0)
	ld t0, 248(s0)
	sd t0, 568(s0)
	ld t0, 160(s0)
	sd t0, 576(s0)
	ld t0, 168(s0)
	sd t0, 584(s0)
	ld t0, 176(s0)
	sd t0, 592(s0)
	ld t0, 184(s0)
	sd t0, 600(s0)
	addi s1, zero, 64
20:
	addi s1, s1, -1
	srli t0, s1, 4
	slli t0, t0, 3
	add t0, t0, s0
	ld t2, 1056(t0)
	slli t1, s1, 2
	srl t2, t2, t1
	andi t2, t2, 15
	addi a1, t2, 0
	call {vg_window_select_4}
	addi a0, s0, 0
	addi a1, zero, 608
	addi a2, zero, 512
	addi a3, zero, 576
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 576
	addi a3, zero, 576
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 640
	addi a2, zero, 544
	addi a3, zero, 800
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 672
	addi a2, zero, 576
	addi a3, zero, 160
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 608
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 640
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 832
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 896
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 896
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 672
	addi a3, zero, 672
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 896
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 896
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 928
	addi a3, zero, 736
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 704
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 736
	addi a3, zero, 736
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 832
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 704
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 896
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 896
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 768
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 672
	addi a2, zero, 736
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 672
	addi a2, zero, 672
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 608
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 608
	addi a2, zero, 608
	addi a3, zero, 896
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 608
	addi a2, zero, 608
	addi a3, zero, 896
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 640
	addi a2, zero, 896
	addi a3, zero, 608
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 640
	addi a2, zero, 928
	addi a3, zero, 640
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 640
	addi a2, zero, 640
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 608
	addi a3, zero, 608
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 640
	addi a3, zero, 640
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 832
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 608
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 896
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 896
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 672
	addi a3, zero, 672
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 640
	addi a3, zero, 672
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 896
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 896
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 928
	addi a3, zero, 736
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 704
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 736
	addi a3, zero, 736
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 832
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 704
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 896
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 896
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 768
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 672
	addi a2, zero, 736
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 672
	addi a2, zero, 672
	addi a3, zero, 672
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 608
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 608
	addi a2, zero, 608
	addi a3, zero, 896
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 608
	addi a2, zero, 608
	addi a3, zero, 896
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 640
	addi a2, zero, 896
	addi a3, zero, 608
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 640
	addi a2, zero, 928
	addi a3, zero, 640
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 640
	addi a2, zero, 640
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 512
	addi a2, zero, 608
	addi a3, zero, 672
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 672
	addi a3, zero, 672
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 576
	addi a2, zero, 800
	addi a3, zero, 672
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 544
	addi a2, zero, 640
	addi a3, zero, 160
	call {vg_brainpoolp256r1_add_mod_p}
	addi t3, zero, 0
	ld t4, 576(s0)
	or t3, t3, t4
	ld t4, 584(s0)
	or t3, t3, t4
	ld t4, 592(s0)
	or t3, t3, t4
	ld t4, 600(s0)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	ld t0, 544(s0)
	ld t1, 224(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 544(s0)
	ld t0, 552(s0)
	ld t1, 232(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 552(s0)
	ld t0, 560(s0)
	ld t1, 240(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 560(s0)
	ld t0, 568(s0)
	ld t1, 248(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 568(s0)
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 512
	addi a3, zero, 1920
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 544
	addi a3, zero, 1952
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 576
	addi a3, zero, 1984
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 512
	addi a3, zero, 544
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 1920
	addi a3, zero, 1952
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 800
	addi a3, zero, 832
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 896
	addi a2, zero, 896
	addi a3, zero, 928
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 512
	addi a3, zero, 576
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 1920
	addi a3, zero, 1984
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 960
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 544
	addi a3, zero, 576
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 1952
	addi a3, zero, 1984
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 960
	addi a2, zero, 960
	addi a3, zero, 704
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 256
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 288
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 832
	addi a3, zero, 768
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 704
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 800
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 288
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 800
	addi a3, zero, 864
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 256
	addi a3, zero, 864
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 864
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 832
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 960
	addi a3, zero, 928
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 896
	addi a3, zero, 704
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 704
	addi a2, zero, 704
	addi a3, zero, 800
	call {vg_brainpoolp256r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 800
	addi a2, zero, 896
	addi a3, zero, 832
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 960
	addi a3, zero, 768
	call {vg_brainpoolp256r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 768
	addi a2, zero, 768
	addi a3, zero, 800
	call {vg_brainpoolp256r1_add_mod_p}
	ld t0, 704(s0)
	sd t0, 512(s0)
	ld t0, 712(s0)
	sd t0, 520(s0)
	ld t0, 720(s0)
	sd t0, 528(s0)
	ld t0, 728(s0)
	sd t0, 536(s0)
	ld t0, 736(s0)
	sd t0, 544(s0)
	ld t0, 744(s0)
	sd t0, 552(s0)
	ld t0, 752(s0)
	sd t0, 560(s0)
	ld t0, 760(s0)
	sd t0, 568(s0)
	ld t0, 768(s0)
	sd t0, 576(s0)
	ld t0, 776(s0)
	sd t0, 584(s0)
	ld t0, 784(s0)
	sd t0, 592(s0)
	ld t0, 792(s0)
	sd t0, 600(s0)
	bnez s1, 20b
	ld ra, 1520(s0)
	ld s1, 1512(s0)
	ld s0, 1504(s0)
	ret
	.p2align 6
	.option pop
