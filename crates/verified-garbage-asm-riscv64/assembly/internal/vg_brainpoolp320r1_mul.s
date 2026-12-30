// The functions of `src/internal/vg_brainpoolp320r1_mul.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_mul:
	.option push
	.option arch, +m, +c
	sd s5, 1864(a0)
	sd s1, 1872(a0)
	sd ra, 1880(a0)
	addi s5, a0, 0
	addi a6, s5, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
	ld t0, 184(s5)
	sd t0, 0(a6)
	ld t0, 192(s5)
	sd t0, 8(a6)
	ld t0, 200(s5)
	sd t0, 16(a6)
	ld t0, 208(s5)
	sd t0, 24(a6)
	ld t0, 216(s5)
	sd t0, 32(a6)
	ld t0, 264(s5)
	sd t0, 40(a6)
	ld t0, 272(s5)
	sd t0, 48(a6)
	ld t0, 280(s5)
	sd t0, 56(a6)
	ld t0, 288(s5)
	sd t0, 64(a6)
	ld t0, 296(s5)
	sd t0, 72(a6)
	ld t0, 184(s5)
	sd t0, 80(a6)
	ld t0, 192(s5)
	sd t0, 88(a6)
	ld t0, 200(s5)
	sd t0, 96(a6)
	ld t0, 208(s5)
	sd t0, 104(a6)
	ld t0, 216(s5)
	sd t0, 112(a6)
	addi a6, s5, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
	ld t0, 624(s5)
	sd t0, 120(a6)
	ld t0, 632(s5)
	sd t0, 128(a6)
	ld t0, 640(s5)
	sd t0, 136(a6)
	ld t0, 648(s5)
	sd t0, 144(a6)
	ld t0, 656(s5)
	sd t0, 152(a6)
	ld t0, 664(s5)
	sd t0, 160(a6)
	ld t0, 672(s5)
	sd t0, 168(a6)
	ld t0, 680(s5)
	sd t0, 176(a6)
	ld t0, 688(s5)
	sd t0, 184(a6)
	ld t0, 696(s5)
	sd t0, 192(a6)
	ld t0, 264(s5)
	sd t0, 200(a6)
	ld t0, 272(s5)
	sd t0, 208(a6)
	ld t0, 280(s5)
	sd t0, 216(a6)
	ld t0, 288(s5)
	sd t0, 224(a6)
	ld t0, 296(s5)
	sd t0, 232(a6)
	ld t0, 624(s5)
	sd t0, 744(s5)
	ld t0, 632(s5)
	sd t0, 752(s5)
	ld t0, 640(s5)
	sd t0, 760(s5)
	ld t0, 648(s5)
	sd t0, 768(s5)
	ld t0, 656(s5)
	sd t0, 776(s5)
	ld t0, 664(s5)
	sd t0, 784(s5)
	ld t0, 672(s5)
	sd t0, 792(s5)
	ld t0, 680(s5)
	sd t0, 800(s5)
	ld t0, 688(s5)
	sd t0, 808(s5)
	ld t0, 696(s5)
	sd t0, 816(s5)
	ld t0, 264(s5)
	sd t0, 824(s5)
	ld t0, 272(s5)
	sd t0, 832(s5)
	ld t0, 280(s5)
	sd t0, 840(s5)
	ld t0, 288(s5)
	sd t0, 848(s5)
	ld t0, 296(s5)
	sd t0, 856(s5)
	addi s1, zero, 14
20:
	addi a0, s5, 0
	addi a1, zero, 984
	addi a2, zero, 744
	addi a3, zero, 624
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 784
	addi a3, zero, 664
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 824
	addi a3, zero, 264
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 744
	addi a3, zero, 784
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 624
	addi a3, zero, 664
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 984
	addi a3, zero, 1024
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 744
	addi a3, zero, 824
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 624
	addi a3, zero, 264
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1184
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 984
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1184
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 784
	addi a3, zero, 824
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 664
	addi a3, zero, 264
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 1184
	addi a3, zero, 864
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 1024
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 1184
	addi a3, zero, 864
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 944
	addi a2, zero, 304
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 344
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 944
	addi a2, zero, 864
	addi a3, zero, 944
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 1024
	addi a3, zero, 944
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 944
	addi a2, zero, 1024
	addi a3, zero, 944
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 904
	addi a2, zero, 864
	addi a3, zero, 944
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 984
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 304
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 344
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 984
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 304
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 984
	addi a2, zero, 1024
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 904
	addi a2, zero, 904
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 984
	addi a2, zero, 1184
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 1104
	addi a3, zero, 864
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 984
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 984
	addi a2, zero, 1104
	addi a3, zero, 1024
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 944
	addi a2, zero, 1184
	addi a3, zero, 944
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 944
	addi a2, zero, 944
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi s1, s1, -1
	addi t1, zero, 15
	sub t1, t1, s1
	addi t0, zero, 120
	mul t0, t0, t1
	addi a6, s5, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
	add a6, a6, t0
	ld t0, 864(s5)
	sd t0, 0(a6)
	ld t0, 872(s5)
	sd t0, 8(a6)
	ld t0, 880(s5)
	sd t0, 16(a6)
	ld t0, 888(s5)
	sd t0, 24(a6)
	ld t0, 896(s5)
	sd t0, 32(a6)
	ld t0, 904(s5)
	sd t0, 40(a6)
	ld t0, 912(s5)
	sd t0, 48(a6)
	ld t0, 920(s5)
	sd t0, 56(a6)
	ld t0, 928(s5)
	sd t0, 64(a6)
	ld t0, 936(s5)
	sd t0, 72(a6)
	ld t0, 944(s5)
	sd t0, 80(a6)
	ld t0, 952(s5)
	sd t0, 88(a6)
	ld t0, 960(s5)
	sd t0, 96(a6)
	ld t0, 968(s5)
	sd t0, 104(a6)
	ld t0, 976(s5)
	sd t0, 112(a6)
	ld t0, 864(s5)
	sd t0, 744(s5)
	ld t0, 872(s5)
	sd t0, 752(s5)
	ld t0, 880(s5)
	sd t0, 760(s5)
	ld t0, 888(s5)
	sd t0, 768(s5)
	ld t0, 896(s5)
	sd t0, 776(s5)
	ld t0, 904(s5)
	sd t0, 784(s5)
	ld t0, 912(s5)
	sd t0, 792(s5)
	ld t0, 920(s5)
	sd t0, 800(s5)
	ld t0, 928(s5)
	sd t0, 808(s5)
	ld t0, 936(s5)
	sd t0, 816(s5)
	ld t0, 944(s5)
	sd t0, 824(s5)
	ld t0, 952(s5)
	sd t0, 832(s5)
	ld t0, 960(s5)
	sd t0, 840(s5)
	ld t0, 968(s5)
	sd t0, 848(s5)
	ld t0, 976(s5)
	sd t0, 856(s5)
	bnez s1, 20b
	ld t0, 184(s5)
	sd t0, 624(s5)
	ld t0, 192(s5)
	sd t0, 632(s5)
	ld t0, 200(s5)
	sd t0, 640(s5)
	ld t0, 208(s5)
	sd t0, 648(s5)
	ld t0, 216(s5)
	sd t0, 656(s5)
	ld t0, 264(s5)
	sd t0, 664(s5)
	ld t0, 272(s5)
	sd t0, 672(s5)
	ld t0, 280(s5)
	sd t0, 680(s5)
	ld t0, 288(s5)
	sd t0, 688(s5)
	ld t0, 296(s5)
	sd t0, 696(s5)
	ld t0, 184(s5)
	sd t0, 704(s5)
	ld t0, 192(s5)
	sd t0, 712(s5)
	ld t0, 200(s5)
	sd t0, 720(s5)
	ld t0, 208(s5)
	sd t0, 728(s5)
	ld t0, 216(s5)
	sd t0, 736(s5)
	addi s1, zero, 80
21:
	addi s1, s1, -1
	srli t0, s1, 4
	slli t0, t0, 3
	add t0, t0, s5
	ld t2, 1304(t0)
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
	addi a0, a0, 2047
	addi a0, a0, 2
	addi a7, s5, 2047
	addi a7, a7, 337
	addi a6, zero, 15
22:
	ld t0, 0(a0)
	ld t1, 120(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 240(a0)
	ld t2, 360(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 480(a0)
	ld t2, 600(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 720(a0)
	ld t3, 840(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 960(a0)
	ld t2, 1080(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1200(a0)
	ld t3, 1320(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1440(a0)
	ld t3, 1560(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1680(a0)
	ld t4, 1800(a0)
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
	addi a1, zero, 744
	addi a2, zero, 624
	addi a3, zero, 704
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 984
	addi a2, zero, 704
	addi a3, zero, 704
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 784
	addi a2, zero, 664
	addi a3, zero, 984
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 824
	addi a2, zero, 704
	addi a3, zero, 184
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 984
	addi a2, zero, 744
	addi a3, zero, 744
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 784
	addi a3, zero, 784
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 1024
	addi a3, zero, 1024
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 744
	addi a3, zero, 1024
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1104
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 984
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1104
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 824
	addi a3, zero, 824
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 304
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 984
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 1184
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1184
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 944
	addi a2, zero, 784
	addi a3, zero, 824
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 944
	addi a2, zero, 944
	addi a3, zero, 944
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 1144
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 1104
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 1104
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 904
	addi a2, zero, 1104
	addi a3, zero, 864
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 904
	addi a2, zero, 1144
	addi a3, zero, 904
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 1064
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 1064
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 1064
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 904
	addi a2, zero, 904
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 984
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 904
	addi a3, zero, 904
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 1024
	addi a3, zero, 1024
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 864
	addi a3, zero, 1024
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1104
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 984
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1104
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 944
	addi a3, zero, 944
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 304
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 984
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 1184
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1184
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 824
	addi a2, zero, 904
	addi a3, zero, 944
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 824
	addi a2, zero, 824
	addi a3, zero, 824
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 744
	addi a2, zero, 1144
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 744
	addi a2, zero, 744
	addi a3, zero, 1104
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 744
	addi a2, zero, 744
	addi a3, zero, 1104
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 784
	addi a2, zero, 1104
	addi a3, zero, 744
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 784
	addi a2, zero, 1144
	addi a3, zero, 784
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 1064
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 1064
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 1064
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 784
	addi a2, zero, 784
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 984
	addi a2, zero, 744
	addi a3, zero, 744
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 784
	addi a3, zero, 784
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 1024
	addi a3, zero, 1024
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 744
	addi a3, zero, 1024
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1104
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 984
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1104
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 824
	addi a3, zero, 824
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 304
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 984
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 1184
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1184
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 944
	addi a2, zero, 784
	addi a3, zero, 824
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 944
	addi a2, zero, 944
	addi a3, zero, 944
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 1144
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 1104
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 1104
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 904
	addi a2, zero, 1104
	addi a3, zero, 864
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 904
	addi a2, zero, 1144
	addi a3, zero, 904
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 1064
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 1064
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 1064
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 904
	addi a2, zero, 904
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 984
	addi a2, zero, 864
	addi a3, zero, 864
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 904
	addi a3, zero, 904
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 1024
	addi a3, zero, 1024
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 864
	addi a3, zero, 1024
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1104
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 984
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1104
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 944
	addi a3, zero, 944
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 304
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 984
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 1184
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1184
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 824
	addi a2, zero, 904
	addi a3, zero, 944
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 824
	addi a2, zero, 824
	addi a3, zero, 824
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 744
	addi a2, zero, 1144
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 744
	addi a2, zero, 744
	addi a3, zero, 1104
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 744
	addi a2, zero, 744
	addi a3, zero, 1104
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 784
	addi a2, zero, 1104
	addi a3, zero, 744
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 784
	addi a2, zero, 1144
	addi a3, zero, 784
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 1064
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 1064
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 1064
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 784
	addi a2, zero, 784
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 624
	addi a2, zero, 744
	addi a3, zero, 824
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 984
	addi a2, zero, 824
	addi a3, zero, 824
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 704
	addi a2, zero, 984
	addi a3, zero, 824
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 664
	addi a2, zero, 784
	addi a3, zero, 184
	call {vg_brainpoolp320r1_add_mod_p}
	addi t3, zero, 0
	ld t4, 704(s5)
	or t3, t3, t4
	ld t4, 712(s5)
	or t3, t3, t4
	ld t4, 720(s5)
	or t3, t3, t4
	ld t4, 728(s5)
	or t3, t3, t4
	ld t4, 736(s5)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	ld t0, 664(s5)
	ld t1, 264(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 664(s5)
	ld t0, 672(s5)
	ld t1, 272(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 672(s5)
	ld t0, 680(s5)
	ld t1, 280(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 680(s5)
	ld t0, 688(s5)
	ld t1, 288(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 688(s5)
	ld t0, 696(s5)
	ld t1, 296(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 696(s5)
	addi a0, s5, 0
	addi a1, zero, 984
	addi a2, zero, 624
	addi a3, zero, 2047
	addi a3, a3, 337
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 664
	addi a3, zero, 2047
	addi a3, a3, 377
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 704
	addi a3, zero, 2047
	addi a3, a3, 417
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 624
	addi a3, zero, 664
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 2047
	addi a2, a2, 337
	addi a3, zero, 2047
	addi a3, a3, 377
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 984
	addi a3, zero, 1024
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 624
	addi a3, zero, 704
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 2047
	addi a2, a2, 337
	addi a3, zero, 2047
	addi a3, a3, 417
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1184
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 984
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1184
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 664
	addi a3, zero, 704
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 2047
	addi a2, a2, 377
	addi a3, zero, 2047
	addi a3, a3, 417
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 1184
	addi a3, zero, 864
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 1024
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1184
	addi a2, zero, 1184
	addi a3, zero, 864
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 944
	addi a2, zero, 304
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 344
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 944
	addi a2, zero, 864
	addi a3, zero, 944
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 1024
	addi a3, zero, 944
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 944
	addi a2, zero, 1024
	addi a3, zero, 944
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 904
	addi a2, zero, 864
	addi a3, zero, 944
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 984
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 304
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 344
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 984
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1064
	addi a2, zero, 304
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 984
	addi a2, zero, 1024
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 904
	addi a2, zero, 904
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 984
	addi a2, zero, 1184
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 1104
	addi a3, zero, 864
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 984
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 984
	addi a2, zero, 1104
	addi a3, zero, 1024
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 944
	addi a2, zero, 1184
	addi a3, zero, 944
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 944
	addi a2, zero, 944
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	ld t0, 864(s5)
	sd t0, 624(s5)
	ld t0, 872(s5)
	sd t0, 632(s5)
	ld t0, 880(s5)
	sd t0, 640(s5)
	ld t0, 888(s5)
	sd t0, 648(s5)
	ld t0, 896(s5)
	sd t0, 656(s5)
	ld t0, 904(s5)
	sd t0, 664(s5)
	ld t0, 912(s5)
	sd t0, 672(s5)
	ld t0, 920(s5)
	sd t0, 680(s5)
	ld t0, 928(s5)
	sd t0, 688(s5)
	ld t0, 936(s5)
	sd t0, 696(s5)
	ld t0, 944(s5)
	sd t0, 704(s5)
	ld t0, 952(s5)
	sd t0, 712(s5)
	ld t0, 960(s5)
	sd t0, 720(s5)
	ld t0, 968(s5)
	sd t0, 728(s5)
	ld t0, 976(s5)
	sd t0, 736(s5)
	bnez s1, 21b
	ld ra, 1880(s5)
	ld s1, 1872(s5)
	ld s5, 1864(s5)
	ret
	.p2align 6
	.option pop
