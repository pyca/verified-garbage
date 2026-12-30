// The functions of `src/internal/vg_p521_mul.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul:
	.option push
	.option arch, +m, +c
	addi a0, a0, 2047
	sd s5, 1257(a0)
	addi a0, a0, -2047
	addi a0, a0, 2047
	sd s1, 1265(a0)
	addi a0, a0, -2047
	addi a0, a0, 2047
	sd ra, 1273(a0)
	addi a0, a0, -2047
	addi s5, a0, 0
	ld t0, 280(s5)
	addi s5, s5, 2047
	sd t0, 1761(s5)
	addi s5, s5, -2047
	ld t0, 288(s5)
	addi s5, s5, 2047
	sd t0, 1769(s5)
	addi s5, s5, -2047
	ld t0, 296(s5)
	addi s5, s5, 2047
	sd t0, 1777(s5)
	addi s5, s5, -2047
	ld t0, 304(s5)
	addi s5, s5, 2047
	sd t0, 1785(s5)
	addi s5, s5, -2047
	ld t0, 312(s5)
	addi s5, s5, 2047
	sd t0, 1793(s5)
	addi s5, s5, -2047
	ld t0, 320(s5)
	addi s5, s5, 2047
	sd t0, 1801(s5)
	addi s5, s5, -2047
	ld t0, 328(s5)
	addi s5, s5, 2047
	sd t0, 1809(s5)
	addi s5, s5, -2047
	ld t0, 336(s5)
	addi s5, s5, 2047
	sd t0, 1817(s5)
	addi s5, s5, -2047
	ld t0, 344(s5)
	addi s5, s5, 2047
	sd t0, 1825(s5)
	addi s5, s5, -2047
	addi t0, zero, 4
	addi s5, s5, 2047
	sd t0, 1825(s5)
	addi s5, s5, -2047
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1072
	addi a3, zero, 0
	call {vg_p521u_unpack_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1072
	addi a3, zero, 2047
	addi a3, a3, 1761
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 0
	call {vg_p521u_unpack_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 2047
	addi a3, a3, 1761
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1689
	addi a2, zero, 424
	addi a3, zero, 0
	call {vg_p521u_unpack_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1689
	addi a2, zero, 2047
	addi a2, a2, 1689
	addi a3, zero, 2047
	addi a3, a3, 1761
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1545
	addi a2, zero, 496
	addi a3, zero, 0
	call {vg_p521u_unpack_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1545
	addi a2, zero, 2047
	addi a2, a2, 1545
	addi a3, zero, 2047
	addi a3, a3, 1761
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1617
	addi a2, zero, 568
	addi a3, zero, 0
	call {vg_p521u_unpack_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1617
	addi a2, zero, 2047
	addi a2, a2, 1617
	addi a3, zero, 2047
	addi a3, a3, 1761
	call {vg_p521u_mul_mod_p}
	addi a6, s5, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
	ld t0, 280(s5)
	sd t0, 0(a6)
	ld t0, 288(s5)
	sd t0, 8(a6)
	ld t0, 296(s5)
	sd t0, 16(a6)
	ld t0, 304(s5)
	sd t0, 24(a6)
	ld t0, 312(s5)
	sd t0, 32(a6)
	ld t0, 320(s5)
	sd t0, 40(a6)
	ld t0, 328(s5)
	sd t0, 48(a6)
	ld t0, 336(s5)
	sd t0, 56(a6)
	ld t0, 344(s5)
	sd t0, 64(a6)
	addi t0, s5, 2047
	ld t0, 1689(t0)
	sd t0, 72(a6)
	addi t0, s5, 2047
	ld t0, 1697(t0)
	sd t0, 80(a6)
	addi t0, s5, 2047
	ld t0, 1705(t0)
	sd t0, 88(a6)
	addi t0, s5, 2047
	ld t0, 1713(t0)
	sd t0, 96(a6)
	addi t0, s5, 2047
	ld t0, 1721(t0)
	sd t0, 104(a6)
	addi t0, s5, 2047
	ld t0, 1729(t0)
	sd t0, 112(a6)
	addi t0, s5, 2047
	ld t0, 1737(t0)
	sd t0, 120(a6)
	addi t0, s5, 2047
	ld t0, 1745(t0)
	sd t0, 128(a6)
	addi t0, s5, 2047
	ld t0, 1753(t0)
	sd t0, 136(a6)
	ld t0, 280(s5)
	sd t0, 144(a6)
	ld t0, 288(s5)
	sd t0, 152(a6)
	ld t0, 296(s5)
	sd t0, 160(a6)
	ld t0, 304(s5)
	sd t0, 168(a6)
	ld t0, 312(s5)
	sd t0, 176(a6)
	ld t0, 320(s5)
	sd t0, 184(a6)
	ld t0, 328(s5)
	sd t0, 192(a6)
	ld t0, 336(s5)
	sd t0, 200(a6)
	ld t0, 344(s5)
	sd t0, 208(a6)
	addi a6, s5, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
	ld t0, 1072(s5)
	sd t0, 216(a6)
	ld t0, 1080(s5)
	sd t0, 224(a6)
	ld t0, 1088(s5)
	sd t0, 232(a6)
	ld t0, 1096(s5)
	sd t0, 240(a6)
	ld t0, 1104(s5)
	sd t0, 248(a6)
	ld t0, 1112(s5)
	sd t0, 256(a6)
	ld t0, 1120(s5)
	sd t0, 264(a6)
	ld t0, 1128(s5)
	sd t0, 272(a6)
	ld t0, 1136(s5)
	sd t0, 280(a6)
	ld t0, 1144(s5)
	sd t0, 288(a6)
	ld t0, 1152(s5)
	sd t0, 296(a6)
	ld t0, 1160(s5)
	sd t0, 304(a6)
	ld t0, 1168(s5)
	sd t0, 312(a6)
	ld t0, 1176(s5)
	sd t0, 320(a6)
	ld t0, 1184(s5)
	sd t0, 328(a6)
	ld t0, 1192(s5)
	sd t0, 336(a6)
	ld t0, 1200(s5)
	sd t0, 344(a6)
	ld t0, 1208(s5)
	sd t0, 352(a6)
	addi t0, s5, 2047
	ld t0, 1689(t0)
	sd t0, 360(a6)
	addi t0, s5, 2047
	ld t0, 1697(t0)
	sd t0, 368(a6)
	addi t0, s5, 2047
	ld t0, 1705(t0)
	sd t0, 376(a6)
	addi t0, s5, 2047
	ld t0, 1713(t0)
	sd t0, 384(a6)
	addi t0, s5, 2047
	ld t0, 1721(t0)
	sd t0, 392(a6)
	addi t0, s5, 2047
	ld t0, 1729(t0)
	sd t0, 400(a6)
	addi t0, s5, 2047
	ld t0, 1737(t0)
	sd t0, 408(a6)
	addi t0, s5, 2047
	ld t0, 1745(t0)
	sd t0, 416(a6)
	addi t0, s5, 2047
	ld t0, 1753(t0)
	sd t0, 424(a6)
	ld t0, 1072(s5)
	sd t0, 1288(s5)
	ld t0, 1080(s5)
	sd t0, 1296(s5)
	ld t0, 1088(s5)
	sd t0, 1304(s5)
	ld t0, 1096(s5)
	sd t0, 1312(s5)
	ld t0, 1104(s5)
	sd t0, 1320(s5)
	ld t0, 1112(s5)
	sd t0, 1328(s5)
	ld t0, 1120(s5)
	sd t0, 1336(s5)
	ld t0, 1128(s5)
	sd t0, 1344(s5)
	ld t0, 1136(s5)
	sd t0, 1352(s5)
	ld t0, 1144(s5)
	sd t0, 1360(s5)
	ld t0, 1152(s5)
	sd t0, 1368(s5)
	ld t0, 1160(s5)
	sd t0, 1376(s5)
	ld t0, 1168(s5)
	sd t0, 1384(s5)
	ld t0, 1176(s5)
	sd t0, 1392(s5)
	ld t0, 1184(s5)
	sd t0, 1400(s5)
	ld t0, 1192(s5)
	sd t0, 1408(s5)
	ld t0, 1200(s5)
	sd t0, 1416(s5)
	ld t0, 1208(s5)
	sd t0, 1424(s5)
	addi t0, s5, 2047
	ld t0, 1689(t0)
	sd t0, 1432(s5)
	addi t0, s5, 2047
	ld t0, 1697(t0)
	sd t0, 1440(s5)
	addi t0, s5, 2047
	ld t0, 1705(t0)
	sd t0, 1448(s5)
	addi t0, s5, 2047
	ld t0, 1713(t0)
	sd t0, 1456(s5)
	addi t0, s5, 2047
	ld t0, 1721(t0)
	sd t0, 1464(s5)
	addi t0, s5, 2047
	ld t0, 1729(t0)
	sd t0, 1472(s5)
	addi t0, s5, 2047
	ld t0, 1737(t0)
	sd t0, 1480(s5)
	addi t0, s5, 2047
	ld t0, 1745(t0)
	sd t0, 1488(s5)
	addi t0, s5, 2047
	ld t0, 1753(t0)
	sd t0, 1496(s5)
	addi s1, zero, 14
20:
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 1288
	addi a3, zero, 1072
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1360
	addi a3, zero, 1144
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1432
	addi a3, zero, 2047
	addi a3, a3, 1689
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1288
	addi a3, zero, 1360
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 1072
	addi a3, zero, 1144
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1936
	addi a3, zero, 2008
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 1720
	addi a3, zero, 1792
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1936
	addi a3, zero, 2008
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 1288
	addi a3, zero, 1432
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 33
	addi a2, zero, 1072
	addi a3, zero, 2047
	addi a3, a3, 1689
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 2008
	addi a3, zero, 2047
	addi a3, a3, 33
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 33
	addi a2, zero, 1720
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 2008
	addi a3, zero, 2047
	addi a3, a3, 33
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 33
	addi a2, zero, 1360
	addi a3, zero, 1432
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1144
	addi a3, zero, 2047
	addi a3, a3, 1689
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 33
	addi a2, zero, 2047
	addi a2, a2, 33
	addi a3, zero, 1504
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1792
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 33
	addi a2, zero, 2047
	addi a2, a2, 33
	addi a3, zero, 1504
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 2047
	addi a2, a2, 1545
	addi a3, zero, 2008
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 2047
	addi a2, a2, 1617
	addi a3, zero, 1864
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 1504
	addi a3, zero, 1648
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1792
	addi a3, zero, 1648
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 1792
	addi a3, zero, 1648
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1576
	addi a2, zero, 1504
	addi a3, zero, 1648
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1720
	addi a3, zero, 1720
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1720
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 2047
	addi a2, a2, 1545
	addi a3, zero, 1864
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 2047
	addi a2, a2, 1617
	addi a3, zero, 2008
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1720
	addi a3, zero, 1864
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 2047
	addi a2, a2, 1545
	addi a3, zero, 1864
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 2008
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 1792
	addi a3, zero, 2008
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1576
	addi a2, zero, 1576
	addi a3, zero, 1720
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 2047
	addi a2, a2, 33
	addi a3, zero, 2008
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1936
	addi a3, zero, 1504
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1504
	addi a3, zero, 1720
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 1936
	addi a3, zero, 1792
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 2047
	addi a2, a2, 33
	addi a3, zero, 1648
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 1648
	addi a3, zero, 1720
	call {vg_p521u_add_mod_p}
	addi s1, s1, -1
	addi t1, zero, 15
	sub t1, t1, s1
	addi t0, zero, 216
	mul t0, t0, t1
	addi a6, s5, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
	add a6, a6, t0
	ld t0, 1504(s5)
	sd t0, 0(a6)
	ld t0, 1512(s5)
	sd t0, 8(a6)
	ld t0, 1520(s5)
	sd t0, 16(a6)
	ld t0, 1528(s5)
	sd t0, 24(a6)
	ld t0, 1536(s5)
	sd t0, 32(a6)
	ld t0, 1544(s5)
	sd t0, 40(a6)
	ld t0, 1552(s5)
	sd t0, 48(a6)
	ld t0, 1560(s5)
	sd t0, 56(a6)
	ld t0, 1568(s5)
	sd t0, 64(a6)
	ld t0, 1576(s5)
	sd t0, 72(a6)
	ld t0, 1584(s5)
	sd t0, 80(a6)
	ld t0, 1592(s5)
	sd t0, 88(a6)
	ld t0, 1600(s5)
	sd t0, 96(a6)
	ld t0, 1608(s5)
	sd t0, 104(a6)
	ld t0, 1616(s5)
	sd t0, 112(a6)
	ld t0, 1624(s5)
	sd t0, 120(a6)
	ld t0, 1632(s5)
	sd t0, 128(a6)
	ld t0, 1640(s5)
	sd t0, 136(a6)
	ld t0, 1648(s5)
	sd t0, 144(a6)
	ld t0, 1656(s5)
	sd t0, 152(a6)
	ld t0, 1664(s5)
	sd t0, 160(a6)
	ld t0, 1672(s5)
	sd t0, 168(a6)
	ld t0, 1680(s5)
	sd t0, 176(a6)
	ld t0, 1688(s5)
	sd t0, 184(a6)
	ld t0, 1696(s5)
	sd t0, 192(a6)
	ld t0, 1704(s5)
	sd t0, 200(a6)
	ld t0, 1712(s5)
	sd t0, 208(a6)
	ld t0, 1504(s5)
	sd t0, 1288(s5)
	ld t0, 1512(s5)
	sd t0, 1296(s5)
	ld t0, 1520(s5)
	sd t0, 1304(s5)
	ld t0, 1528(s5)
	sd t0, 1312(s5)
	ld t0, 1536(s5)
	sd t0, 1320(s5)
	ld t0, 1544(s5)
	sd t0, 1328(s5)
	ld t0, 1552(s5)
	sd t0, 1336(s5)
	ld t0, 1560(s5)
	sd t0, 1344(s5)
	ld t0, 1568(s5)
	sd t0, 1352(s5)
	ld t0, 1576(s5)
	sd t0, 1360(s5)
	ld t0, 1584(s5)
	sd t0, 1368(s5)
	ld t0, 1592(s5)
	sd t0, 1376(s5)
	ld t0, 1600(s5)
	sd t0, 1384(s5)
	ld t0, 1608(s5)
	sd t0, 1392(s5)
	ld t0, 1616(s5)
	sd t0, 1400(s5)
	ld t0, 1624(s5)
	sd t0, 1408(s5)
	ld t0, 1632(s5)
	sd t0, 1416(s5)
	ld t0, 1640(s5)
	sd t0, 1424(s5)
	ld t0, 1648(s5)
	sd t0, 1432(s5)
	ld t0, 1656(s5)
	sd t0, 1440(s5)
	ld t0, 1664(s5)
	sd t0, 1448(s5)
	ld t0, 1672(s5)
	sd t0, 1456(s5)
	ld t0, 1680(s5)
	sd t0, 1464(s5)
	ld t0, 1688(s5)
	sd t0, 1472(s5)
	ld t0, 1696(s5)
	sd t0, 1480(s5)
	ld t0, 1704(s5)
	sd t0, 1488(s5)
	ld t0, 1712(s5)
	sd t0, 1496(s5)
	bnez s1, 20b
	ld t0, 280(s5)
	sd t0, 1072(s5)
	ld t0, 288(s5)
	sd t0, 1080(s5)
	ld t0, 296(s5)
	sd t0, 1088(s5)
	ld t0, 304(s5)
	sd t0, 1096(s5)
	ld t0, 312(s5)
	sd t0, 1104(s5)
	ld t0, 320(s5)
	sd t0, 1112(s5)
	ld t0, 328(s5)
	sd t0, 1120(s5)
	ld t0, 336(s5)
	sd t0, 1128(s5)
	ld t0, 344(s5)
	sd t0, 1136(s5)
	addi t0, s5, 2047
	ld t0, 1689(t0)
	sd t0, 1144(s5)
	addi t0, s5, 2047
	ld t0, 1697(t0)
	sd t0, 1152(s5)
	addi t0, s5, 2047
	ld t0, 1705(t0)
	sd t0, 1160(s5)
	addi t0, s5, 2047
	ld t0, 1713(t0)
	sd t0, 1168(s5)
	addi t0, s5, 2047
	ld t0, 1721(t0)
	sd t0, 1176(s5)
	addi t0, s5, 2047
	ld t0, 1729(t0)
	sd t0, 1184(s5)
	addi t0, s5, 2047
	ld t0, 1737(t0)
	sd t0, 1192(s5)
	addi t0, s5, 2047
	ld t0, 1745(t0)
	sd t0, 1200(s5)
	addi t0, s5, 2047
	ld t0, 1753(t0)
	sd t0, 1208(s5)
	ld t0, 280(s5)
	sd t0, 1216(s5)
	ld t0, 288(s5)
	sd t0, 1224(s5)
	ld t0, 296(s5)
	sd t0, 1232(s5)
	ld t0, 304(s5)
	sd t0, 1240(s5)
	ld t0, 312(s5)
	sd t0, 1248(s5)
	ld t0, 320(s5)
	sd t0, 1256(s5)
	ld t0, 328(s5)
	sd t0, 1264(s5)
	ld t0, 336(s5)
	sd t0, 1272(s5)
	ld t0, 344(s5)
	sd t0, 1280(s5)
	addi s1, zero, 144
	.p2align 6
21:
	addi s1, s1, -1
	srli t0, s1, 4
	slli t0, t0, 3
	add t0, t0, s5
	addi t2, t0, 2047
	ld t2, 249(t2)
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
	addi a7, a7, 1329
	addi a6, zero, 27
22:
	ld t0, 0(a0)
	ld t1, 216(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 432(a0)
	ld t2, 648(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 864(a0)
	ld t2, 1080(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1296(a0)
	ld t3, 1512(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 1728(a0)
	ld t2, 1944(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 113(t2)
	addi t3, a0, 2047
	ld t3, 329(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 545(t2)
	addi t3, a0, 2047
	ld t3, 761(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 977(t3)
	addi t4, a0, 2047
	ld t4, 1193(t4)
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
	addi a1, zero, 1288
	addi a2, zero, 1072
	addi a3, zero, 1216
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 1216
	addi a3, zero, 1216
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1144
	addi a3, zero, 1720
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1432
	addi a2, zero, 1216
	addi a3, zero, 280
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 1432
	addi a3, zero, 1432
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1360
	addi a3, zero, 1360
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1288
	addi a3, zero, 1792
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1288
	addi a3, zero, 1720
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1288
	addi a3, zero, 1720
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1936
	addi a3, zero, 1504
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1936
	addi a3, zero, 1936
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1504
	addi a3, zero, 1936
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1864
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1864
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 1360
	addi a3, zero, 1432
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 1648
	addi a3, zero, 1648
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 1648
	addi a3, zero, 1792
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 1648
	addi a3, zero, 1720
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1936
	addi a3, zero, 1936
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1504
	addi a3, zero, 1864
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1504
	addi a3, zero, 1864
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1576
	addi a2, zero, 1864
	addi a3, zero, 1504
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1576
	addi a2, zero, 1936
	addi a3, zero, 1576
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1576
	addi a2, zero, 1576
	addi a3, zero, 1792
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 1648
	addi a3, zero, 1648
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1576
	addi a3, zero, 1576
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1504
	addi a3, zero, 1792
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1504
	addi a3, zero, 1720
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1288
	addi a2, zero, 1504
	addi a3, zero, 1720
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1936
	addi a3, zero, 1288
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1288
	addi a2, zero, 1936
	addi a3, zero, 1936
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1288
	addi a3, zero, 1936
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1864
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1864
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1432
	addi a2, zero, 1576
	addi a3, zero, 1648
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1432
	addi a2, zero, 1432
	addi a3, zero, 1432
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1432
	addi a2, zero, 1432
	addi a3, zero, 1792
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1432
	addi a2, zero, 1432
	addi a3, zero, 1720
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1288
	addi a2, zero, 1936
	addi a3, zero, 1936
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1288
	addi a2, zero, 1288
	addi a3, zero, 1864
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1288
	addi a2, zero, 1288
	addi a3, zero, 1864
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1864
	addi a3, zero, 1288
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1936
	addi a3, zero, 1360
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1792
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 1432
	addi a3, zero, 1432
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1360
	addi a3, zero, 1360
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1288
	addi a3, zero, 1792
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1288
	addi a3, zero, 1720
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1288
	addi a3, zero, 1720
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1936
	addi a3, zero, 1504
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1936
	addi a3, zero, 1936
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1504
	addi a3, zero, 1936
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1864
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1864
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 1360
	addi a3, zero, 1432
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 1648
	addi a3, zero, 1648
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 1648
	addi a3, zero, 1792
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 1648
	addi a3, zero, 1720
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1936
	addi a3, zero, 1936
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1504
	addi a3, zero, 1864
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1504
	addi a3, zero, 1864
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1576
	addi a2, zero, 1864
	addi a3, zero, 1504
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1576
	addi a2, zero, 1936
	addi a3, zero, 1576
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1576
	addi a2, zero, 1576
	addi a3, zero, 1792
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 1648
	addi a3, zero, 1648
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1576
	addi a3, zero, 1576
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1504
	addi a3, zero, 1792
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1504
	addi a3, zero, 1720
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1288
	addi a2, zero, 1504
	addi a3, zero, 1720
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1936
	addi a3, zero, 1288
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1288
	addi a2, zero, 1936
	addi a3, zero, 1936
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1288
	addi a3, zero, 1936
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1864
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1864
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1432
	addi a2, zero, 1576
	addi a3, zero, 1648
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1432
	addi a2, zero, 1432
	addi a3, zero, 1432
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1432
	addi a2, zero, 1432
	addi a3, zero, 1792
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1432
	addi a2, zero, 1432
	addi a3, zero, 1720
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1288
	addi a2, zero, 1936
	addi a3, zero, 1936
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1288
	addi a2, zero, 1288
	addi a3, zero, 1864
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1288
	addi a2, zero, 1288
	addi a3, zero, 1864
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1864
	addi a3, zero, 1288
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1936
	addi a3, zero, 1360
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1792
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1288
	addi a3, zero, 1432
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 1432
	addi a3, zero, 1432
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1720
	addi a3, zero, 1432
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1360
	addi a3, zero, 280
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 1216
	addi a3, zero, 0
	call {vg_p521u_pack_mod_p}
	addi t3, zero, 0
	ld t4, 1720(s5)
	or t3, t3, t4
	ld t4, 1728(s5)
	or t3, t3, t4
	ld t4, 1736(s5)
	or t3, t3, t4
	ld t4, 1744(s5)
	or t3, t3, t4
	ld t4, 1752(s5)
	or t3, t3, t4
	ld t4, 1760(s5)
	or t3, t3, t4
	ld t4, 1768(s5)
	or t3, t3, t4
	ld t4, 1776(s5)
	or t3, t3, t4
	ld t4, 1784(s5)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	ld t0, 1144(s5)
	addi t1, s5, 2047
	ld t1, 1689(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1144(s5)
	ld t0, 1152(s5)
	addi t1, s5, 2047
	ld t1, 1697(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1152(s5)
	ld t0, 1160(s5)
	addi t1, s5, 2047
	ld t1, 1705(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1160(s5)
	ld t0, 1168(s5)
	addi t1, s5, 2047
	ld t1, 1713(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1168(s5)
	ld t0, 1176(s5)
	addi t1, s5, 2047
	ld t1, 1721(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1176(s5)
	ld t0, 1184(s5)
	addi t1, s5, 2047
	ld t1, 1729(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1184(s5)
	ld t0, 1192(s5)
	addi t1, s5, 2047
	ld t1, 1737(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1192(s5)
	ld t0, 1200(s5)
	addi t1, s5, 2047
	ld t1, 1745(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1200(s5)
	ld t0, 1208(s5)
	addi t1, s5, 2047
	ld t1, 1753(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1208(s5)
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 1072
	addi a3, zero, 2047
	addi a3, a3, 1329
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1144
	addi a3, zero, 2047
	addi a3, a3, 1401
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1216
	addi a3, zero, 2047
	addi a3, a3, 1473
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1072
	addi a3, zero, 1144
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 2047
	addi a2, a2, 1329
	addi a3, zero, 2047
	addi a3, a3, 1401
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1936
	addi a3, zero, 2008
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 1720
	addi a3, zero, 1792
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1936
	addi a3, zero, 2008
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 1072
	addi a3, zero, 1216
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 33
	addi a2, zero, 2047
	addi a2, a2, 1329
	addi a3, zero, 2047
	addi a3, a3, 1473
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 2008
	addi a3, zero, 2047
	addi a3, a3, 33
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 33
	addi a2, zero, 1720
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 2008
	addi a3, zero, 2047
	addi a3, a3, 33
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 33
	addi a2, zero, 1144
	addi a3, zero, 1216
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 2047
	addi a2, a2, 1401
	addi a3, zero, 2047
	addi a3, a3, 1473
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 33
	addi a2, zero, 2047
	addi a2, a2, 33
	addi a3, zero, 1504
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1792
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 33
	addi a2, zero, 2047
	addi a2, a2, 33
	addi a3, zero, 1504
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 2047
	addi a2, a2, 1545
	addi a3, zero, 2008
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 2047
	addi a2, a2, 1617
	addi a3, zero, 1864
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 1504
	addi a3, zero, 1648
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1792
	addi a3, zero, 1648
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 1792
	addi a3, zero, 1648
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1576
	addi a2, zero, 1504
	addi a3, zero, 1648
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1720
	addi a3, zero, 1720
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1720
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 2047
	addi a2, a2, 1545
	addi a3, zero, 1864
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 2047
	addi a2, a2, 1617
	addi a3, zero, 2008
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1720
	addi a3, zero, 1864
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 2047
	addi a2, a2, 1545
	addi a3, zero, 1864
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 2008
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 1792
	addi a3, zero, 2008
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1576
	addi a2, zero, 1576
	addi a3, zero, 1720
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 2047
	addi a2, a2, 33
	addi a3, zero, 2008
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1936
	addi a3, zero, 1504
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1504
	addi a3, zero, 1720
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 1936
	addi a3, zero, 1792
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 2047
	addi a2, a2, 33
	addi a3, zero, 1648
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 1648
	addi a3, zero, 1720
	call {vg_p521u_add_mod_p}
	ld t0, 1504(s5)
	sd t0, 1072(s5)
	ld t0, 1512(s5)
	sd t0, 1080(s5)
	ld t0, 1520(s5)
	sd t0, 1088(s5)
	ld t0, 1528(s5)
	sd t0, 1096(s5)
	ld t0, 1536(s5)
	sd t0, 1104(s5)
	ld t0, 1544(s5)
	sd t0, 1112(s5)
	ld t0, 1552(s5)
	sd t0, 1120(s5)
	ld t0, 1560(s5)
	sd t0, 1128(s5)
	ld t0, 1568(s5)
	sd t0, 1136(s5)
	ld t0, 1576(s5)
	sd t0, 1144(s5)
	ld t0, 1584(s5)
	sd t0, 1152(s5)
	ld t0, 1592(s5)
	sd t0, 1160(s5)
	ld t0, 1600(s5)
	sd t0, 1168(s5)
	ld t0, 1608(s5)
	sd t0, 1176(s5)
	ld t0, 1616(s5)
	sd t0, 1184(s5)
	ld t0, 1624(s5)
	sd t0, 1192(s5)
	ld t0, 1632(s5)
	sd t0, 1200(s5)
	ld t0, 1640(s5)
	sd t0, 1208(s5)
	ld t0, 1648(s5)
	sd t0, 1216(s5)
	ld t0, 1656(s5)
	sd t0, 1224(s5)
	ld t0, 1664(s5)
	sd t0, 1232(s5)
	ld t0, 1672(s5)
	sd t0, 1240(s5)
	ld t0, 1680(s5)
	sd t0, 1248(s5)
	ld t0, 1688(s5)
	sd t0, 1256(s5)
	ld t0, 1696(s5)
	sd t0, 1264(s5)
	ld t0, 1704(s5)
	sd t0, 1272(s5)
	ld t0, 1712(s5)
	sd t0, 1280(s5)
	bnez s1, 21b
	ld t0, 280(s5)
	addi s5, s5, 2047
	sd t0, 1761(s5)
	addi s5, s5, -2047
	ld t0, 288(s5)
	addi s5, s5, 2047
	sd t0, 1769(s5)
	addi s5, s5, -2047
	ld t0, 296(s5)
	addi s5, s5, 2047
	sd t0, 1777(s5)
	addi s5, s5, -2047
	ld t0, 304(s5)
	addi s5, s5, 2047
	sd t0, 1785(s5)
	addi s5, s5, -2047
	ld t0, 312(s5)
	addi s5, s5, 2047
	sd t0, 1793(s5)
	addi s5, s5, -2047
	ld t0, 320(s5)
	addi s5, s5, 2047
	sd t0, 1801(s5)
	addi s5, s5, -2047
	ld t0, 328(s5)
	addi s5, s5, 2047
	sd t0, 1809(s5)
	addi s5, s5, -2047
	ld t0, 336(s5)
	addi s5, s5, 2047
	sd t0, 1817(s5)
	addi s5, s5, -2047
	ld t0, 344(s5)
	addi s5, s5, 2047
	sd t0, 1825(s5)
	addi s5, s5, -2047
	addi t0, zero, 1
	slli t0, t0, 55
	addi s5, s5, 2047
	sd t0, 1761(s5)
	addi s5, s5, -2047
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1072
	addi a3, zero, 2047
	addi a3, a3, 1761
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1072
	addi a3, zero, 0
	call {vg_p521u_pack_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 2047
	addi a3, a3, 1761
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 0
	call {vg_p521u_pack_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1216
	addi a3, zero, 2047
	addi a3, a3, 1761
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1216
	addi a3, zero, 0
	call {vg_p521u_pack_mod_p}
	addi ra, s5, 2047
	ld ra, 1273(ra)
	addi s1, s5, 2047
	ld s1, 1265(s1)
	addi s5, s5, 2047
	ld s5, 1257(s5)
	ret
	.p2align 6
	.option pop
