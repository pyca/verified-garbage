// The functions of `src/internal/vg_brainpoolp512r1_mul.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_mul:
	.option push
	.option arch, +m, +c
	addi a0, a0, 2047
	sd s5, 897(a0)
	addi a0, a0, -2047
	addi a0, a0, 2047
	sd s1, 905(a0)
	addi a0, a0, -2047
	addi a0, a0, 2047
	sd ra, 913(a0)
	addi a0, a0, -2047
	addi s5, a0, 0
	addi a6, s5, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
	ld t0, 256(s5)
	sd t0, 0(a6)
	ld t0, 264(s5)
	sd t0, 8(a6)
	ld t0, 272(s5)
	sd t0, 16(a6)
	ld t0, 280(s5)
	sd t0, 24(a6)
	ld t0, 288(s5)
	sd t0, 32(a6)
	ld t0, 296(s5)
	sd t0, 40(a6)
	ld t0, 304(s5)
	sd t0, 48(a6)
	ld t0, 312(s5)
	sd t0, 56(a6)
	ld t0, 384(s5)
	sd t0, 64(a6)
	ld t0, 392(s5)
	sd t0, 72(a6)
	ld t0, 400(s5)
	sd t0, 80(a6)
	ld t0, 408(s5)
	sd t0, 88(a6)
	ld t0, 416(s5)
	sd t0, 96(a6)
	ld t0, 424(s5)
	sd t0, 104(a6)
	ld t0, 432(s5)
	sd t0, 112(a6)
	ld t0, 440(s5)
	sd t0, 120(a6)
	ld t0, 256(s5)
	sd t0, 128(a6)
	ld t0, 264(s5)
	sd t0, 136(a6)
	ld t0, 272(s5)
	sd t0, 144(a6)
	ld t0, 280(s5)
	sd t0, 152(a6)
	ld t0, 288(s5)
	sd t0, 160(a6)
	ld t0, 296(s5)
	sd t0, 168(a6)
	ld t0, 304(s5)
	sd t0, 176(a6)
	ld t0, 312(s5)
	sd t0, 184(a6)
	addi a6, s5, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
	ld t0, 960(s5)
	sd t0, 192(a6)
	ld t0, 968(s5)
	sd t0, 200(a6)
	ld t0, 976(s5)
	sd t0, 208(a6)
	ld t0, 984(s5)
	sd t0, 216(a6)
	ld t0, 992(s5)
	sd t0, 224(a6)
	ld t0, 1000(s5)
	sd t0, 232(a6)
	ld t0, 1008(s5)
	sd t0, 240(a6)
	ld t0, 1016(s5)
	sd t0, 248(a6)
	ld t0, 1024(s5)
	sd t0, 256(a6)
	ld t0, 1032(s5)
	sd t0, 264(a6)
	ld t0, 1040(s5)
	sd t0, 272(a6)
	ld t0, 1048(s5)
	sd t0, 280(a6)
	ld t0, 1056(s5)
	sd t0, 288(a6)
	ld t0, 1064(s5)
	sd t0, 296(a6)
	ld t0, 1072(s5)
	sd t0, 304(a6)
	ld t0, 1080(s5)
	sd t0, 312(a6)
	ld t0, 384(s5)
	sd t0, 320(a6)
	ld t0, 392(s5)
	sd t0, 328(a6)
	ld t0, 400(s5)
	sd t0, 336(a6)
	ld t0, 408(s5)
	sd t0, 344(a6)
	ld t0, 416(s5)
	sd t0, 352(a6)
	ld t0, 424(s5)
	sd t0, 360(a6)
	ld t0, 432(s5)
	sd t0, 368(a6)
	ld t0, 440(s5)
	sd t0, 376(a6)
	ld t0, 960(s5)
	sd t0, 1152(s5)
	ld t0, 968(s5)
	sd t0, 1160(s5)
	ld t0, 976(s5)
	sd t0, 1168(s5)
	ld t0, 984(s5)
	sd t0, 1176(s5)
	ld t0, 992(s5)
	sd t0, 1184(s5)
	ld t0, 1000(s5)
	sd t0, 1192(s5)
	ld t0, 1008(s5)
	sd t0, 1200(s5)
	ld t0, 1016(s5)
	sd t0, 1208(s5)
	ld t0, 1024(s5)
	sd t0, 1216(s5)
	ld t0, 1032(s5)
	sd t0, 1224(s5)
	ld t0, 1040(s5)
	sd t0, 1232(s5)
	ld t0, 1048(s5)
	sd t0, 1240(s5)
	ld t0, 1056(s5)
	sd t0, 1248(s5)
	ld t0, 1064(s5)
	sd t0, 1256(s5)
	ld t0, 1072(s5)
	sd t0, 1264(s5)
	ld t0, 1080(s5)
	sd t0, 1272(s5)
	ld t0, 384(s5)
	sd t0, 1280(s5)
	ld t0, 392(s5)
	sd t0, 1288(s5)
	ld t0, 400(s5)
	sd t0, 1296(s5)
	ld t0, 408(s5)
	sd t0, 1304(s5)
	ld t0, 416(s5)
	sd t0, 1312(s5)
	ld t0, 424(s5)
	sd t0, 1320(s5)
	ld t0, 432(s5)
	sd t0, 1328(s5)
	ld t0, 440(s5)
	sd t0, 1336(s5)
	addi s1, zero, 14
20:
	addi a0, s5, 0
	addi a1, zero, 1536
	addi a2, zero, 1152
	addi a3, zero, 960
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1600
	addi a2, zero, 1216
	addi a3, zero, 1024
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1280
	addi a3, zero, 384
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1152
	addi a3, zero, 1216
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 960
	addi a3, zero, 1024
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1536
	addi a3, zero, 1600
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1152
	addi a3, zero, 1280
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 960
	addi a3, zero, 384
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1856
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 1536
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1856
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 1216
	addi a3, zero, 1280
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 1024
	addi a3, zero, 384
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 1856
	addi a3, zero, 1344
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 1600
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 1856
	addi a3, zero, 1344
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1472
	addi a2, zero, 448
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 512
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1472
	addi a2, zero, 1344
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 1600
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1472
	addi a2, zero, 1600
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1344
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1600
	addi a2, zero, 1536
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1600
	addi a2, zero, 1600
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 448
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 512
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1600
	addi a2, zero, 1600
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1536
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 448
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1536
	addi a2, zero, 1600
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1408
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1536
	addi a2, zero, 1856
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 1728
	addi a3, zero, 1344
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 1344
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1536
	addi a2, zero, 1728
	addi a3, zero, 1600
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1472
	addi a2, zero, 1856
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1472
	addi a2, zero, 1472
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi s1, s1, -1
	addi t1, zero, 15
	sub t1, t1, s1
	addi t0, zero, 192
	mul t0, t0, t1
	addi a6, s5, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
	add a6, a6, t0
	ld t0, 1344(s5)
	sd t0, 0(a6)
	ld t0, 1352(s5)
	sd t0, 8(a6)
	ld t0, 1360(s5)
	sd t0, 16(a6)
	ld t0, 1368(s5)
	sd t0, 24(a6)
	ld t0, 1376(s5)
	sd t0, 32(a6)
	ld t0, 1384(s5)
	sd t0, 40(a6)
	ld t0, 1392(s5)
	sd t0, 48(a6)
	ld t0, 1400(s5)
	sd t0, 56(a6)
	ld t0, 1408(s5)
	sd t0, 64(a6)
	ld t0, 1416(s5)
	sd t0, 72(a6)
	ld t0, 1424(s5)
	sd t0, 80(a6)
	ld t0, 1432(s5)
	sd t0, 88(a6)
	ld t0, 1440(s5)
	sd t0, 96(a6)
	ld t0, 1448(s5)
	sd t0, 104(a6)
	ld t0, 1456(s5)
	sd t0, 112(a6)
	ld t0, 1464(s5)
	sd t0, 120(a6)
	ld t0, 1472(s5)
	sd t0, 128(a6)
	ld t0, 1480(s5)
	sd t0, 136(a6)
	ld t0, 1488(s5)
	sd t0, 144(a6)
	ld t0, 1496(s5)
	sd t0, 152(a6)
	ld t0, 1504(s5)
	sd t0, 160(a6)
	ld t0, 1512(s5)
	sd t0, 168(a6)
	ld t0, 1520(s5)
	sd t0, 176(a6)
	ld t0, 1528(s5)
	sd t0, 184(a6)
	ld t0, 1344(s5)
	sd t0, 1152(s5)
	ld t0, 1352(s5)
	sd t0, 1160(s5)
	ld t0, 1360(s5)
	sd t0, 1168(s5)
	ld t0, 1368(s5)
	sd t0, 1176(s5)
	ld t0, 1376(s5)
	sd t0, 1184(s5)
	ld t0, 1384(s5)
	sd t0, 1192(s5)
	ld t0, 1392(s5)
	sd t0, 1200(s5)
	ld t0, 1400(s5)
	sd t0, 1208(s5)
	ld t0, 1408(s5)
	sd t0, 1216(s5)
	ld t0, 1416(s5)
	sd t0, 1224(s5)
	ld t0, 1424(s5)
	sd t0, 1232(s5)
	ld t0, 1432(s5)
	sd t0, 1240(s5)
	ld t0, 1440(s5)
	sd t0, 1248(s5)
	ld t0, 1448(s5)
	sd t0, 1256(s5)
	ld t0, 1456(s5)
	sd t0, 1264(s5)
	ld t0, 1464(s5)
	sd t0, 1272(s5)
	ld t0, 1472(s5)
	sd t0, 1280(s5)
	ld t0, 1480(s5)
	sd t0, 1288(s5)
	ld t0, 1488(s5)
	sd t0, 1296(s5)
	ld t0, 1496(s5)
	sd t0, 1304(s5)
	ld t0, 1504(s5)
	sd t0, 1312(s5)
	ld t0, 1512(s5)
	sd t0, 1320(s5)
	ld t0, 1520(s5)
	sd t0, 1328(s5)
	ld t0, 1528(s5)
	sd t0, 1336(s5)
	bnez s1, 20b
	ld t0, 256(s5)
	sd t0, 960(s5)
	ld t0, 264(s5)
	sd t0, 968(s5)
	ld t0, 272(s5)
	sd t0, 976(s5)
	ld t0, 280(s5)
	sd t0, 984(s5)
	ld t0, 288(s5)
	sd t0, 992(s5)
	ld t0, 296(s5)
	sd t0, 1000(s5)
	ld t0, 304(s5)
	sd t0, 1008(s5)
	ld t0, 312(s5)
	sd t0, 1016(s5)
	ld t0, 384(s5)
	sd t0, 1024(s5)
	ld t0, 392(s5)
	sd t0, 1032(s5)
	ld t0, 400(s5)
	sd t0, 1040(s5)
	ld t0, 408(s5)
	sd t0, 1048(s5)
	ld t0, 416(s5)
	sd t0, 1056(s5)
	ld t0, 424(s5)
	sd t0, 1064(s5)
	ld t0, 432(s5)
	sd t0, 1072(s5)
	ld t0, 440(s5)
	sd t0, 1080(s5)
	ld t0, 256(s5)
	sd t0, 1088(s5)
	ld t0, 264(s5)
	sd t0, 1096(s5)
	ld t0, 272(s5)
	sd t0, 1104(s5)
	ld t0, 280(s5)
	sd t0, 1112(s5)
	ld t0, 288(s5)
	sd t0, 1120(s5)
	ld t0, 296(s5)
	sd t0, 1128(s5)
	ld t0, 304(s5)
	sd t0, 1136(s5)
	ld t0, 312(s5)
	sd t0, 1144(s5)
	addi s1, zero, 128
21:
	addi s1, s1, -1
	srli t0, s1, 4
	slli t0, t0, 3
	add t0, t0, s5
	addi t2, t0, 2047
	ld t2, 1(t2)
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
	addi a7, a7, 1729
	addi a6, zero, 24
22:
	ld t0, 0(a0)
	ld t1, 192(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 384(a0)
	ld t2, 576(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 768(a0)
	ld t2, 960(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1152(a0)
	ld t3, 1344(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 1536(a0)
	ld t2, 1728(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1920(a0)
	addi t3, a0, 2047
	ld t3, 65(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 257(t2)
	addi t3, a0, 2047
	ld t3, 449(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 641(t3)
	addi t4, a0, 2047
	ld t4, 833(t4)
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
	addi a1, zero, 1152
	addi a2, zero, 960
	addi a3, zero, 1088
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1536
	addi a2, zero, 1088
	addi a3, zero, 1088
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1024
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1280
	addi a2, zero, 1088
	addi a3, zero, 256
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1536
	addi a2, zero, 1152
	addi a3, zero, 1152
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1600
	addi a2, zero, 1216
	addi a3, zero, 1216
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1600
	addi a3, zero, 1600
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1152
	addi a3, zero, 1600
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1728
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1728
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1280
	addi a3, zero, 1280
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 448
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 1536
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 1856
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1856
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1472
	addi a2, zero, 1216
	addi a3, zero, 1280
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1472
	addi a2, zero, 1472
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 1344
	addi a3, zero, 1728
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 1344
	addi a3, zero, 1728
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1728
	addi a3, zero, 1344
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1792
	addi a3, zero, 1408
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1664
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1664
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1664
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1408
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1536
	addi a2, zero, 1344
	addi a3, zero, 1344
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1600
	addi a2, zero, 1408
	addi a3, zero, 1408
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1600
	addi a3, zero, 1600
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1344
	addi a3, zero, 1600
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1728
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1728
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1472
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 448
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 1536
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 1856
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1856
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1280
	addi a2, zero, 1408
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1280
	addi a2, zero, 1280
	addi a3, zero, 1280
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1152
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1152
	addi a2, zero, 1152
	addi a3, zero, 1728
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1152
	addi a2, zero, 1152
	addi a3, zero, 1728
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1728
	addi a3, zero, 1152
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1792
	addi a3, zero, 1216
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1664
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1664
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1664
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1216
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1536
	addi a2, zero, 1152
	addi a3, zero, 1152
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1600
	addi a2, zero, 1216
	addi a3, zero, 1216
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1600
	addi a3, zero, 1600
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1152
	addi a3, zero, 1600
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1728
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1728
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1280
	addi a3, zero, 1280
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 448
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 1536
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 1856
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1856
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1472
	addi a2, zero, 1216
	addi a3, zero, 1280
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1472
	addi a2, zero, 1472
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 1344
	addi a3, zero, 1728
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 1344
	addi a3, zero, 1728
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1728
	addi a3, zero, 1344
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1792
	addi a3, zero, 1408
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1664
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1664
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1664
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1408
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1536
	addi a2, zero, 1344
	addi a3, zero, 1344
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1600
	addi a2, zero, 1408
	addi a3, zero, 1408
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1600
	addi a3, zero, 1600
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1344
	addi a3, zero, 1600
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1728
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1728
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1472
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 448
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 1536
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 1856
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1856
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1280
	addi a2, zero, 1408
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1280
	addi a2, zero, 1280
	addi a3, zero, 1280
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1152
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1152
	addi a2, zero, 1152
	addi a3, zero, 1728
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1152
	addi a2, zero, 1152
	addi a3, zero, 1728
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1728
	addi a3, zero, 1152
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1792
	addi a3, zero, 1216
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1664
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1664
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1664
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1216
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 960
	addi a2, zero, 1152
	addi a3, zero, 1280
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1536
	addi a2, zero, 1280
	addi a3, zero, 1280
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1088
	addi a2, zero, 1536
	addi a3, zero, 1280
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1216
	addi a3, zero, 256
	call {vg_brainpoolp512r1_add_mod_p}
	addi t3, zero, 0
	ld t4, 1088(s5)
	or t3, t3, t4
	ld t4, 1096(s5)
	or t3, t3, t4
	ld t4, 1104(s5)
	or t3, t3, t4
	ld t4, 1112(s5)
	or t3, t3, t4
	ld t4, 1120(s5)
	or t3, t3, t4
	ld t4, 1128(s5)
	or t3, t3, t4
	ld t4, 1136(s5)
	or t3, t3, t4
	ld t4, 1144(s5)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	ld t0, 1024(s5)
	ld t1, 384(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1024(s5)
	ld t0, 1032(s5)
	ld t1, 392(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1032(s5)
	ld t0, 1040(s5)
	ld t1, 400(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1040(s5)
	ld t0, 1048(s5)
	ld t1, 408(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1048(s5)
	ld t0, 1056(s5)
	ld t1, 416(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1056(s5)
	ld t0, 1064(s5)
	ld t1, 424(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1064(s5)
	ld t0, 1072(s5)
	ld t1, 432(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1072(s5)
	ld t0, 1080(s5)
	ld t1, 440(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1080(s5)
	addi a0, s5, 0
	addi a1, zero, 1536
	addi a2, zero, 960
	addi a3, zero, 2047
	addi a3, a3, 1729
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1600
	addi a2, zero, 1024
	addi a3, zero, 2047
	addi a3, a3, 1793
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1088
	addi a3, zero, 2047
	addi a3, a3, 1857
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 960
	addi a3, zero, 1024
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 2047
	addi a2, a2, 1729
	addi a3, zero, 2047
	addi a3, a3, 1793
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1536
	addi a3, zero, 1600
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 960
	addi a3, zero, 1088
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 2047
	addi a2, a2, 1729
	addi a3, zero, 2047
	addi a3, a3, 1857
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1856
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 1536
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1856
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 1024
	addi a3, zero, 1088
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 2047
	addi a2, a2, 1793
	addi a3, zero, 2047
	addi a3, a3, 1857
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 1856
	addi a3, zero, 1344
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 1600
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1856
	addi a2, zero, 1856
	addi a3, zero, 1344
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1472
	addi a2, zero, 448
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 512
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1472
	addi a2, zero, 1344
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 1600
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1472
	addi a2, zero, 1600
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1344
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1600
	addi a2, zero, 1536
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1600
	addi a2, zero, 1600
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 448
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 512
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1600
	addi a2, zero, 1600
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 1536
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1664
	addi a2, zero, 448
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1536
	addi a2, zero, 1600
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1408
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1536
	addi a2, zero, 1856
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 1728
	addi a3, zero, 1344
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1344
	addi a2, zero, 1344
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1536
	addi a2, zero, 1728
	addi a3, zero, 1600
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1472
	addi a2, zero, 1856
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1472
	addi a2, zero, 1472
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	ld t0, 1344(s5)
	sd t0, 960(s5)
	ld t0, 1352(s5)
	sd t0, 968(s5)
	ld t0, 1360(s5)
	sd t0, 976(s5)
	ld t0, 1368(s5)
	sd t0, 984(s5)
	ld t0, 1376(s5)
	sd t0, 992(s5)
	ld t0, 1384(s5)
	sd t0, 1000(s5)
	ld t0, 1392(s5)
	sd t0, 1008(s5)
	ld t0, 1400(s5)
	sd t0, 1016(s5)
	ld t0, 1408(s5)
	sd t0, 1024(s5)
	ld t0, 1416(s5)
	sd t0, 1032(s5)
	ld t0, 1424(s5)
	sd t0, 1040(s5)
	ld t0, 1432(s5)
	sd t0, 1048(s5)
	ld t0, 1440(s5)
	sd t0, 1056(s5)
	ld t0, 1448(s5)
	sd t0, 1064(s5)
	ld t0, 1456(s5)
	sd t0, 1072(s5)
	ld t0, 1464(s5)
	sd t0, 1080(s5)
	ld t0, 1472(s5)
	sd t0, 1088(s5)
	ld t0, 1480(s5)
	sd t0, 1096(s5)
	ld t0, 1488(s5)
	sd t0, 1104(s5)
	ld t0, 1496(s5)
	sd t0, 1112(s5)
	ld t0, 1504(s5)
	sd t0, 1120(s5)
	ld t0, 1512(s5)
	sd t0, 1128(s5)
	ld t0, 1520(s5)
	sd t0, 1136(s5)
	ld t0, 1528(s5)
	sd t0, 1144(s5)
	bnez s1, 21b
	addi ra, s5, 2047
	ld ra, 913(ra)
	addi s1, s5, 2047
	ld s1, 905(s1)
	addi s5, s5, 2047
	ld s5, 897(s5)
	ret
	.p2align 6
	.option pop
