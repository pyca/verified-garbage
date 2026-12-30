// The functions of `src/internal/vg_brainpoolp384r1_mul.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_mul:
	.option push
	.option arch, +m, +c
	addi a0, a0, 2047
	sd s5, 177(a0)
	addi a0, a0, -2047
	addi a0, a0, 2047
	sd s1, 185(a0)
	addi a0, a0, -2047
	addi a0, a0, 2047
	sd ra, 193(a0)
	addi a0, a0, -2047
	addi s5, a0, 0
	addi a6, s5, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
	ld t0, 208(s5)
	sd t0, 0(a6)
	ld t0, 216(s5)
	sd t0, 8(a6)
	ld t0, 224(s5)
	sd t0, 16(a6)
	ld t0, 232(s5)
	sd t0, 24(a6)
	ld t0, 240(s5)
	sd t0, 32(a6)
	ld t0, 248(s5)
	sd t0, 40(a6)
	ld t0, 304(s5)
	sd t0, 48(a6)
	ld t0, 312(s5)
	sd t0, 56(a6)
	ld t0, 320(s5)
	sd t0, 64(a6)
	ld t0, 328(s5)
	sd t0, 72(a6)
	ld t0, 336(s5)
	sd t0, 80(a6)
	ld t0, 344(s5)
	sd t0, 88(a6)
	ld t0, 208(s5)
	sd t0, 96(a6)
	ld t0, 216(s5)
	sd t0, 104(a6)
	ld t0, 224(s5)
	sd t0, 112(a6)
	ld t0, 232(s5)
	sd t0, 120(a6)
	ld t0, 240(s5)
	sd t0, 128(a6)
	ld t0, 248(s5)
	sd t0, 136(a6)
	addi a6, s5, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
	ld t0, 736(s5)
	sd t0, 144(a6)
	ld t0, 744(s5)
	sd t0, 152(a6)
	ld t0, 752(s5)
	sd t0, 160(a6)
	ld t0, 760(s5)
	sd t0, 168(a6)
	ld t0, 768(s5)
	sd t0, 176(a6)
	ld t0, 776(s5)
	sd t0, 184(a6)
	ld t0, 784(s5)
	sd t0, 192(a6)
	ld t0, 792(s5)
	sd t0, 200(a6)
	ld t0, 800(s5)
	sd t0, 208(a6)
	ld t0, 808(s5)
	sd t0, 216(a6)
	ld t0, 816(s5)
	sd t0, 224(a6)
	ld t0, 824(s5)
	sd t0, 232(a6)
	ld t0, 304(s5)
	sd t0, 240(a6)
	ld t0, 312(s5)
	sd t0, 248(a6)
	ld t0, 320(s5)
	sd t0, 256(a6)
	ld t0, 328(s5)
	sd t0, 264(a6)
	ld t0, 336(s5)
	sd t0, 272(a6)
	ld t0, 344(s5)
	sd t0, 280(a6)
	ld t0, 736(s5)
	sd t0, 880(s5)
	ld t0, 744(s5)
	sd t0, 888(s5)
	ld t0, 752(s5)
	sd t0, 896(s5)
	ld t0, 760(s5)
	sd t0, 904(s5)
	ld t0, 768(s5)
	sd t0, 912(s5)
	ld t0, 776(s5)
	sd t0, 920(s5)
	ld t0, 784(s5)
	sd t0, 928(s5)
	ld t0, 792(s5)
	sd t0, 936(s5)
	ld t0, 800(s5)
	sd t0, 944(s5)
	ld t0, 808(s5)
	sd t0, 952(s5)
	ld t0, 816(s5)
	sd t0, 960(s5)
	ld t0, 824(s5)
	sd t0, 968(s5)
	ld t0, 304(s5)
	sd t0, 976(s5)
	ld t0, 312(s5)
	sd t0, 984(s5)
	ld t0, 320(s5)
	sd t0, 992(s5)
	ld t0, 328(s5)
	sd t0, 1000(s5)
	ld t0, 336(s5)
	sd t0, 1008(s5)
	ld t0, 344(s5)
	sd t0, 1016(s5)
	addi s1, zero, 14
20:
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 880
	addi a3, zero, 736
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 928
	addi a3, zero, 784
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 976
	addi a3, zero, 304
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 880
	addi a3, zero, 928
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 736
	addi a3, zero, 784
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1168
	addi a3, zero, 1216
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 880
	addi a3, zero, 976
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 736
	addi a3, zero, 304
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1408
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1168
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1408
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 928
	addi a3, zero, 976
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 784
	addi a3, zero, 304
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1408
	addi a3, zero, 1024
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1216
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1408
	addi a3, zero, 1024
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 352
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 400
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 1024
	addi a3, zero, 1120
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1216
	addi a3, zero, 1120
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 1216
	addi a3, zero, 1120
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1024
	addi a3, zero, 1120
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1168
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1216
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 352
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 400
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1216
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1168
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 352
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 1216
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1072
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 1408
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1312
	addi a3, zero, 1024
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 1312
	addi a3, zero, 1216
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 1408
	addi a3, zero, 1120
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 1120
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_add_mod_p}
	addi s1, s1, -1
	addi t1, zero, 15
	sub t1, t1, s1
	addi t0, zero, 144
	mul t0, t0, t1
	addi a6, s5, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
	add a6, a6, t0
	ld t0, 1024(s5)
	sd t0, 0(a6)
	ld t0, 1032(s5)
	sd t0, 8(a6)
	ld t0, 1040(s5)
	sd t0, 16(a6)
	ld t0, 1048(s5)
	sd t0, 24(a6)
	ld t0, 1056(s5)
	sd t0, 32(a6)
	ld t0, 1064(s5)
	sd t0, 40(a6)
	ld t0, 1072(s5)
	sd t0, 48(a6)
	ld t0, 1080(s5)
	sd t0, 56(a6)
	ld t0, 1088(s5)
	sd t0, 64(a6)
	ld t0, 1096(s5)
	sd t0, 72(a6)
	ld t0, 1104(s5)
	sd t0, 80(a6)
	ld t0, 1112(s5)
	sd t0, 88(a6)
	ld t0, 1120(s5)
	sd t0, 96(a6)
	ld t0, 1128(s5)
	sd t0, 104(a6)
	ld t0, 1136(s5)
	sd t0, 112(a6)
	ld t0, 1144(s5)
	sd t0, 120(a6)
	ld t0, 1152(s5)
	sd t0, 128(a6)
	ld t0, 1160(s5)
	sd t0, 136(a6)
	ld t0, 1024(s5)
	sd t0, 880(s5)
	ld t0, 1032(s5)
	sd t0, 888(s5)
	ld t0, 1040(s5)
	sd t0, 896(s5)
	ld t0, 1048(s5)
	sd t0, 904(s5)
	ld t0, 1056(s5)
	sd t0, 912(s5)
	ld t0, 1064(s5)
	sd t0, 920(s5)
	ld t0, 1072(s5)
	sd t0, 928(s5)
	ld t0, 1080(s5)
	sd t0, 936(s5)
	ld t0, 1088(s5)
	sd t0, 944(s5)
	ld t0, 1096(s5)
	sd t0, 952(s5)
	ld t0, 1104(s5)
	sd t0, 960(s5)
	ld t0, 1112(s5)
	sd t0, 968(s5)
	ld t0, 1120(s5)
	sd t0, 976(s5)
	ld t0, 1128(s5)
	sd t0, 984(s5)
	ld t0, 1136(s5)
	sd t0, 992(s5)
	ld t0, 1144(s5)
	sd t0, 1000(s5)
	ld t0, 1152(s5)
	sd t0, 1008(s5)
	ld t0, 1160(s5)
	sd t0, 1016(s5)
	bnez s1, 20b
	ld t0, 208(s5)
	sd t0, 736(s5)
	ld t0, 216(s5)
	sd t0, 744(s5)
	ld t0, 224(s5)
	sd t0, 752(s5)
	ld t0, 232(s5)
	sd t0, 760(s5)
	ld t0, 240(s5)
	sd t0, 768(s5)
	ld t0, 248(s5)
	sd t0, 776(s5)
	ld t0, 304(s5)
	sd t0, 784(s5)
	ld t0, 312(s5)
	sd t0, 792(s5)
	ld t0, 320(s5)
	sd t0, 800(s5)
	ld t0, 328(s5)
	sd t0, 808(s5)
	ld t0, 336(s5)
	sd t0, 816(s5)
	ld t0, 344(s5)
	sd t0, 824(s5)
	ld t0, 208(s5)
	sd t0, 832(s5)
	ld t0, 216(s5)
	sd t0, 840(s5)
	ld t0, 224(s5)
	sd t0, 848(s5)
	ld t0, 232(s5)
	sd t0, 856(s5)
	ld t0, 240(s5)
	sd t0, 864(s5)
	ld t0, 248(s5)
	sd t0, 872(s5)
	addi s1, zero, 96
	.p2align 6
21:
	addi s1, s1, -1
	srli t0, s1, 4
	slli t0, t0, 3
	add t0, t0, s5
	ld t2, 1552(t0)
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
	addi a7, a7, 801
	addi a6, zero, 18
22:
	ld t0, 0(a0)
	ld t1, 144(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 288(a0)
	ld t2, 432(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 576(a0)
	ld t2, 720(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 864(a0)
	ld t3, 1008(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 1152(a0)
	ld t2, 1296(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1440(a0)
	ld t3, 1584(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1728(a0)
	ld t3, 1872(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 2016(a0)
	addi t4, a0, 2047
	ld t4, 113(t4)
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
	addi a1, zero, 880
	addi a2, zero, 736
	addi a3, zero, 832
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 832
	addi a3, zero, 832
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 784
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 976
	addi a2, zero, 832
	addi a3, zero, 208
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 880
	addi a3, zero, 880
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1216
	addi a3, zero, 1216
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 880
	addi a3, zero, 1216
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1312
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1312
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 976
	addi a3, zero, 976
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 352
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1168
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1408
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1408
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 928
	addi a3, zero, 976
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 1120
	addi a3, zero, 1120
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1360
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 1312
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 1312
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1312
	addi a3, zero, 1024
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1360
	addi a3, zero, 1072
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1264
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1264
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1264
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1072
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 1024
	addi a3, zero, 1024
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1072
	addi a3, zero, 1072
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1216
	addi a3, zero, 1216
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1024
	addi a3, zero, 1216
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1312
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1312
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1120
	addi a3, zero, 1120
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 352
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1168
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1408
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1408
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 976
	addi a2, zero, 1072
	addi a3, zero, 1120
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 976
	addi a2, zero, 976
	addi a3, zero, 976
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 880
	addi a2, zero, 1360
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 880
	addi a2, zero, 880
	addi a3, zero, 1312
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 880
	addi a2, zero, 880
	addi a3, zero, 1312
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 1312
	addi a3, zero, 880
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 1360
	addi a3, zero, 928
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1264
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1264
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1264
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 880
	addi a3, zero, 880
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 928
	addi a3, zero, 928
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1216
	addi a3, zero, 1216
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 880
	addi a3, zero, 1216
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1312
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1312
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 976
	addi a3, zero, 976
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 352
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1168
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1408
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1408
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 928
	addi a3, zero, 976
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 1120
	addi a3, zero, 1120
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1360
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 1312
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 1312
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1312
	addi a3, zero, 1024
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1360
	addi a3, zero, 1072
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1264
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1264
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1264
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1072
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 1024
	addi a3, zero, 1024
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1072
	addi a3, zero, 1072
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1216
	addi a3, zero, 1216
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1024
	addi a3, zero, 1216
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1312
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1312
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1120
	addi a3, zero, 1120
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 352
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1168
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1408
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1408
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 976
	addi a2, zero, 1072
	addi a3, zero, 1120
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 976
	addi a2, zero, 976
	addi a3, zero, 976
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 880
	addi a2, zero, 1360
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 880
	addi a2, zero, 880
	addi a3, zero, 1312
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 880
	addi a2, zero, 880
	addi a3, zero, 1312
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 1312
	addi a3, zero, 880
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 1360
	addi a3, zero, 928
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1264
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1264
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1264
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 928
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 880
	addi a3, zero, 976
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 976
	addi a3, zero, 976
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 1168
	addi a3, zero, 976
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 784
	addi a2, zero, 928
	addi a3, zero, 208
	call {vg_brainpoolp384r1_add_mod_p}
	addi t3, zero, 0
	ld t4, 832(s5)
	or t3, t3, t4
	ld t4, 840(s5)
	or t3, t3, t4
	ld t4, 848(s5)
	or t3, t3, t4
	ld t4, 856(s5)
	or t3, t3, t4
	ld t4, 864(s5)
	or t3, t3, t4
	ld t4, 872(s5)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	ld t0, 784(s5)
	ld t1, 304(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 784(s5)
	ld t0, 792(s5)
	ld t1, 312(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 792(s5)
	ld t0, 800(s5)
	ld t1, 320(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 800(s5)
	ld t0, 808(s5)
	ld t1, 328(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 808(s5)
	ld t0, 816(s5)
	ld t1, 336(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 816(s5)
	ld t0, 824(s5)
	ld t1, 344(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 824(s5)
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 736
	addi a3, zero, 2047
	addi a3, a3, 801
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 784
	addi a3, zero, 2047
	addi a3, a3, 849
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 832
	addi a3, zero, 2047
	addi a3, a3, 897
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 736
	addi a3, zero, 784
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 2047
	addi a2, a2, 801
	addi a3, zero, 2047
	addi a3, a3, 849
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1168
	addi a3, zero, 1216
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 736
	addi a3, zero, 832
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 2047
	addi a2, a2, 801
	addi a3, zero, 2047
	addi a3, a3, 897
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1408
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1168
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1408
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 784
	addi a3, zero, 832
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 2047
	addi a2, a2, 849
	addi a3, zero, 2047
	addi a3, a3, 897
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1408
	addi a3, zero, 1024
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1216
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1408
	addi a3, zero, 1024
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 352
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 400
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 1024
	addi a3, zero, 1120
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1216
	addi a3, zero, 1120
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 1216
	addi a3, zero, 1120
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1024
	addi a3, zero, 1120
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1168
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1216
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 352
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 400
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1216
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1168
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 352
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1264
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 1216
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1072
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 1408
	addi a3, zero, 1360
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1312
	addi a3, zero, 1024
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 1312
	addi a3, zero, 1216
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 1408
	addi a3, zero, 1120
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 1120
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_add_mod_p}
	ld t0, 1024(s5)
	sd t0, 736(s5)
	ld t0, 1032(s5)
	sd t0, 744(s5)
	ld t0, 1040(s5)
	sd t0, 752(s5)
	ld t0, 1048(s5)
	sd t0, 760(s5)
	ld t0, 1056(s5)
	sd t0, 768(s5)
	ld t0, 1064(s5)
	sd t0, 776(s5)
	ld t0, 1072(s5)
	sd t0, 784(s5)
	ld t0, 1080(s5)
	sd t0, 792(s5)
	ld t0, 1088(s5)
	sd t0, 800(s5)
	ld t0, 1096(s5)
	sd t0, 808(s5)
	ld t0, 1104(s5)
	sd t0, 816(s5)
	ld t0, 1112(s5)
	sd t0, 824(s5)
	ld t0, 1120(s5)
	sd t0, 832(s5)
	ld t0, 1128(s5)
	sd t0, 840(s5)
	ld t0, 1136(s5)
	sd t0, 848(s5)
	ld t0, 1144(s5)
	sd t0, 856(s5)
	ld t0, 1152(s5)
	sd t0, 864(s5)
	ld t0, 1160(s5)
	sd t0, 872(s5)
	bnez s1, 21b
	addi ra, s5, 2047
	ld ra, 193(ra)
	addi s1, s5, 2047
	ld s1, 185(s1)
	addi s5, s5, 2047
	ld s5, 177(s5)
	ret
	.p2align 6
	.option pop
