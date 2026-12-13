// The functions of `src/internal/vg_p384_mul_g.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_g:
	.option push
	.option arch, +m, +c
	lla t0, {VG_P384_HCOMB6}
	addi a0, a0, 2047
	sd s0, 177(a0)
	addi a0, a0, -2047
	addi a0, a0, 2047
	sd s1, 185(a0)
	addi a0, a0, -2047
	addi a0, a0, 2047
	sd ra, 193(a0)
	addi a0, a0, -2047
	addi a0, a0, 2047
	sd s4, 201(a0)
	addi a0, a0, -2047
	addi s0, a0, 0
	addi s4, t0, 0
	lui t0, 563359
	addiw t0, t0, 843
	slli t0, t0, 32
	lui t1, 629207
	addiw t1, t1, -1210
	add t0, t0, t1
	sd t0, 880(s0)
	lui t0, 343856
	addiw t0, t0, -1753
	slli t0, t0, 32
	lui t1, 899707
	addiw t1, t1, -958
	add t0, t0, t1
	sd t0, 888(s0)
	lui t0, 115942
	addiw t0, t0, -1729
	slli t0, t0, 32
	lui t1, 24135
	addiw t1, t1, -1776
	add t0, t0, t1
	sd t0, 896(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 904(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 912(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 920(s0)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 928(s0)
	addi t3, zero, 0
	ld t0, 1552(s0)
	ld t1, 880(s0)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s0, s0, 2047
	sd t0, 225(s0)
	addi s0, s0, -2047
	ld t0, 1560(s0)
	ld t1, 888(s0)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s0, s0, 2047
	sd t0, 233(s0)
	addi s0, s0, -2047
	ld t0, 1568(s0)
	ld t1, 896(s0)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s0, s0, 2047
	sd t0, 241(s0)
	addi s0, s0, -2047
	ld t0, 1576(s0)
	ld t1, 904(s0)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s0, s0, 2047
	sd t0, 249(s0)
	addi s0, s0, -2047
	ld t0, 1584(s0)
	ld t1, 912(s0)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s0, s0, 2047
	sd t0, 257(s0)
	addi s0, s0, -2047
	ld t0, 1592(s0)
	ld t1, 920(s0)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s0, s0, 2047
	sd t0, 265(s0)
	addi s0, s0, -2047
	addi t0, zero, 0
	ld t1, 928(s0)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s0, s0, 2047
	sd t0, 273(s0)
	addi s0, s0, -2047
	addi t0, zero, 373
	srli t1, t0, 6
	slli t1, t1, 3
	add t1, t1, s0
	addi t2, t1, 2047
	ld t2, 225(t2)
	addi t3, t1, 2047
	ld t3, 233(t3)
	srl t2, t2, t0
	xori t4, t0, 63
	slli t3, t3, 1
	sll t3, t3, t4
	or t6, t2, t3
	addi t2, zero, 0
	srli t1, t6, 8
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 6
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 4
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 2
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 0
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t3, t6, 10
	andi t3, t3, 1
	addi t3, t3, -1
	sd t3, 1504(s0)
	srli t4, t3, 59
	xor t2, t2, t4
	slli a1, t2, 63
	srai a1, a1, 63
	slli a2, t2, 62
	srai a2, a2, 63
	slli a3, t2, 61
	srai a3, a3, 63
	slli a4, t2, 60
	srai a4, a4, 63
	slli a5, t2, 59
	srai a5, a5, 63
	addi t1, zero, 31
	addi t5, zero, 2047
	addi t5, t5, 1025
	mul t5, t1, t5
	add a0, s4, t5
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
	ld t1, 1536(a0)
	ld t2, 1632(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1728(a0)
	ld t3, 1824(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1920(a0)
	ld t3, 2016(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 65(t3)
	addi t4, a0, 2047
	ld t4, 161(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 257(t2)
	addi t3, a0, 2047
	ld t3, 353(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 449(t3)
	addi t4, a0, 2047
	ld t4, 545(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 641(t3)
	addi t4, a0, 2047
	ld t4, 737(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 833(t4)
	addi t5, a0, 2047
	ld t5, 929(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 880(s0)
	ld t0, 8(a0)
	ld t1, 104(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 200(a0)
	ld t2, 296(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 392(a0)
	ld t2, 488(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 584(a0)
	ld t3, 680(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 776(a0)
	ld t2, 872(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 968(a0)
	ld t3, 1064(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1160(a0)
	ld t3, 1256(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1352(a0)
	ld t4, 1448(a0)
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
	ld t1, 1544(a0)
	ld t2, 1640(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1736(a0)
	ld t3, 1832(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1928(a0)
	ld t3, 2024(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 73(t3)
	addi t4, a0, 2047
	ld t4, 169(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 265(t2)
	addi t3, a0, 2047
	ld t3, 361(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 457(t3)
	addi t4, a0, 2047
	ld t4, 553(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 649(t3)
	addi t4, a0, 2047
	ld t4, 745(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 841(t4)
	addi t5, a0, 2047
	ld t5, 937(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 888(s0)
	ld t0, 16(a0)
	ld t1, 112(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 208(a0)
	ld t2, 304(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 400(a0)
	ld t2, 496(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 592(a0)
	ld t3, 688(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 784(a0)
	ld t2, 880(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 976(a0)
	ld t3, 1072(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1168(a0)
	ld t3, 1264(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1360(a0)
	ld t4, 1456(a0)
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
	ld t1, 1552(a0)
	ld t2, 1648(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1744(a0)
	ld t3, 1840(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1936(a0)
	ld t3, 2032(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 81(t3)
	addi t4, a0, 2047
	ld t4, 177(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 273(t2)
	addi t3, a0, 2047
	ld t3, 369(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 465(t3)
	addi t4, a0, 2047
	ld t4, 561(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 657(t3)
	addi t4, a0, 2047
	ld t4, 753(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 849(t4)
	addi t5, a0, 2047
	ld t5, 945(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 896(s0)
	ld t0, 24(a0)
	ld t1, 120(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 216(a0)
	ld t2, 312(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 408(a0)
	ld t2, 504(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 600(a0)
	ld t3, 696(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 792(a0)
	ld t2, 888(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 984(a0)
	ld t3, 1080(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1176(a0)
	ld t3, 1272(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1368(a0)
	ld t4, 1464(a0)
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
	ld t1, 1560(a0)
	ld t2, 1656(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1752(a0)
	ld t3, 1848(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1944(a0)
	ld t3, 2040(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 89(t3)
	addi t4, a0, 2047
	ld t4, 185(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 281(t2)
	addi t3, a0, 2047
	ld t3, 377(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 473(t3)
	addi t4, a0, 2047
	ld t4, 569(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 665(t3)
	addi t4, a0, 2047
	ld t4, 761(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 857(t4)
	addi t5, a0, 2047
	ld t5, 953(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 904(s0)
	ld t0, 32(a0)
	ld t1, 128(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 224(a0)
	ld t2, 320(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 416(a0)
	ld t2, 512(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 608(a0)
	ld t3, 704(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 800(a0)
	ld t2, 896(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 992(a0)
	ld t3, 1088(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1184(a0)
	ld t3, 1280(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1376(a0)
	ld t4, 1472(a0)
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
	ld t1, 1568(a0)
	ld t2, 1664(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1760(a0)
	ld t3, 1856(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1952(a0)
	addi t3, a0, 2047
	ld t3, 1(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 97(t3)
	addi t4, a0, 2047
	ld t4, 193(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 289(t2)
	addi t3, a0, 2047
	ld t3, 385(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 481(t3)
	addi t4, a0, 2047
	ld t4, 577(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 673(t3)
	addi t4, a0, 2047
	ld t4, 769(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 865(t4)
	addi t5, a0, 2047
	ld t5, 961(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 912(s0)
	ld t0, 40(a0)
	ld t1, 136(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 232(a0)
	ld t2, 328(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 424(a0)
	ld t2, 520(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 616(a0)
	ld t3, 712(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 808(a0)
	ld t2, 904(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1000(a0)
	ld t3, 1096(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1192(a0)
	ld t3, 1288(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1384(a0)
	ld t4, 1480(a0)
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
	ld t1, 1576(a0)
	ld t2, 1672(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1768(a0)
	ld t3, 1864(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1960(a0)
	addi t3, a0, 2047
	ld t3, 9(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 105(t3)
	addi t4, a0, 2047
	ld t4, 201(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 297(t2)
	addi t3, a0, 2047
	ld t3, 393(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 489(t3)
	addi t4, a0, 2047
	ld t4, 585(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 681(t3)
	addi t4, a0, 2047
	ld t4, 777(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 873(t4)
	addi t5, a0, 2047
	ld t5, 969(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 920(s0)
	ld t0, 48(a0)
	ld t1, 144(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 240(a0)
	ld t2, 336(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 432(a0)
	ld t2, 528(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 624(a0)
	ld t3, 720(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 816(a0)
	ld t2, 912(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1008(a0)
	ld t3, 1104(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1200(a0)
	ld t3, 1296(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1392(a0)
	ld t4, 1488(a0)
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
	ld t1, 1584(a0)
	ld t2, 1680(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1776(a0)
	ld t3, 1872(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1968(a0)
	addi t3, a0, 2047
	ld t3, 17(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 113(t3)
	addi t4, a0, 2047
	ld t4, 209(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 305(t2)
	addi t3, a0, 2047
	ld t3, 401(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 497(t3)
	addi t4, a0, 2047
	ld t4, 593(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 689(t3)
	addi t4, a0, 2047
	ld t4, 785(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 881(t4)
	addi t5, a0, 2047
	ld t5, 977(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 928(s0)
	ld t0, 56(a0)
	ld t1, 152(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 248(a0)
	ld t2, 344(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 440(a0)
	ld t2, 536(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 632(a0)
	ld t3, 728(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 824(a0)
	ld t2, 920(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1016(a0)
	ld t3, 1112(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1208(a0)
	ld t3, 1304(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1400(a0)
	ld t4, 1496(a0)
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
	ld t1, 1592(a0)
	ld t2, 1688(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1784(a0)
	ld t3, 1880(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1976(a0)
	addi t3, a0, 2047
	ld t3, 25(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 121(t3)
	addi t4, a0, 2047
	ld t4, 217(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 313(t2)
	addi t3, a0, 2047
	ld t3, 409(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 505(t3)
	addi t4, a0, 2047
	ld t4, 601(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 697(t3)
	addi t4, a0, 2047
	ld t4, 793(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 889(t4)
	addi t5, a0, 2047
	ld t5, 985(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 936(s0)
	ld t0, 64(a0)
	ld t1, 160(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 256(a0)
	ld t2, 352(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 448(a0)
	ld t2, 544(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 640(a0)
	ld t3, 736(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 832(a0)
	ld t2, 928(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1024(a0)
	ld t3, 1120(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1216(a0)
	ld t3, 1312(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1408(a0)
	ld t4, 1504(a0)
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
	ld t1, 1600(a0)
	ld t2, 1696(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1792(a0)
	ld t3, 1888(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1984(a0)
	addi t3, a0, 2047
	ld t3, 33(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 129(t3)
	addi t4, a0, 2047
	ld t4, 225(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 321(t2)
	addi t3, a0, 2047
	ld t3, 417(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 513(t3)
	addi t4, a0, 2047
	ld t4, 609(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 705(t3)
	addi t4, a0, 2047
	ld t4, 801(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 897(t4)
	addi t5, a0, 2047
	ld t5, 993(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 944(s0)
	ld t0, 72(a0)
	ld t1, 168(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 264(a0)
	ld t2, 360(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 456(a0)
	ld t2, 552(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 648(a0)
	ld t3, 744(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 840(a0)
	ld t2, 936(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1032(a0)
	ld t3, 1128(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1224(a0)
	ld t3, 1320(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1416(a0)
	ld t4, 1512(a0)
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
	ld t1, 1608(a0)
	ld t2, 1704(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1800(a0)
	ld t3, 1896(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1992(a0)
	addi t3, a0, 2047
	ld t3, 41(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 137(t3)
	addi t4, a0, 2047
	ld t4, 233(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 329(t2)
	addi t3, a0, 2047
	ld t3, 425(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 521(t3)
	addi t4, a0, 2047
	ld t4, 617(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 713(t3)
	addi t4, a0, 2047
	ld t4, 809(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 905(t4)
	addi t5, a0, 2047
	ld t5, 1001(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 952(s0)
	ld t0, 80(a0)
	ld t1, 176(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 272(a0)
	ld t2, 368(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 464(a0)
	ld t2, 560(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 656(a0)
	ld t3, 752(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 848(a0)
	ld t2, 944(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1040(a0)
	ld t3, 1136(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1232(a0)
	ld t3, 1328(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1424(a0)
	ld t4, 1520(a0)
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
	ld t1, 1616(a0)
	ld t2, 1712(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1808(a0)
	ld t3, 1904(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 2000(a0)
	addi t3, a0, 2047
	ld t3, 49(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 145(t3)
	addi t4, a0, 2047
	ld t4, 241(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 337(t2)
	addi t3, a0, 2047
	ld t3, 433(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 529(t3)
	addi t4, a0, 2047
	ld t4, 625(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 721(t3)
	addi t4, a0, 2047
	ld t4, 817(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 913(t4)
	addi t5, a0, 2047
	ld t5, 1009(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 960(s0)
	ld t0, 88(a0)
	ld t1, 184(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 280(a0)
	ld t2, 376(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 472(a0)
	ld t2, 568(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 664(a0)
	ld t3, 760(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 856(a0)
	ld t2, 952(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1048(a0)
	ld t3, 1144(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1240(a0)
	ld t3, 1336(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1432(a0)
	ld t4, 1528(a0)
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
	ld t1, 1624(a0)
	ld t2, 1720(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1816(a0)
	ld t3, 1912(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 2008(a0)
	addi t3, a0, 2047
	ld t3, 57(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 153(t3)
	addi t4, a0, 2047
	ld t4, 249(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 345(t2)
	addi t3, a0, 2047
	ld t3, 441(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 537(t3)
	addi t4, a0, 2047
	ld t4, 633(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 729(t3)
	addi t4, a0, 2047
	ld t4, 825(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 921(t4)
	addi t5, a0, 2047
	ld t5, 1017(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 968(s0)
	addi a0, s0, 0
	addi a1, zero, 1456
	addi a2, zero, 208
	addi a3, zero, 928
	call {vg_p384_sub_mod_p}
	ld a7, 1504(s0)
	ld t0, 928(s0)
	ld t1, 1456(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 928(s0)
	ld t0, 936(s0)
	ld t1, 1464(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 936(s0)
	ld t0, 944(s0)
	ld t1, 1472(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 944(s0)
	ld t0, 952(s0)
	ld t1, 1480(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 952(s0)
	ld t0, 960(s0)
	ld t1, 1488(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 960(s0)
	ld t0, 968(s0)
	ld t1, 1496(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 968(s0)
	ld t0, 880(s0)
	sd t0, 736(s0)
	ld t0, 888(s0)
	sd t0, 744(s0)
	ld t0, 896(s0)
	sd t0, 752(s0)
	ld t0, 904(s0)
	sd t0, 760(s0)
	ld t0, 912(s0)
	sd t0, 768(s0)
	ld t0, 920(s0)
	sd t0, 776(s0)
	ld t0, 928(s0)
	sd t0, 784(s0)
	ld t0, 936(s0)
	sd t0, 792(s0)
	ld t0, 944(s0)
	sd t0, 800(s0)
	ld t0, 952(s0)
	sd t0, 808(s0)
	ld t0, 960(s0)
	sd t0, 816(s0)
	ld t0, 968(s0)
	sd t0, 824(s0)
	ld t0, 304(s0)
	sd t0, 832(s0)
	ld t0, 312(s0)
	sd t0, 840(s0)
	ld t0, 320(s0)
	sd t0, 848(s0)
	ld t0, 328(s0)
	sd t0, 856(s0)
	ld t0, 336(s0)
	sd t0, 864(s0)
	ld t0, 344(s0)
	sd t0, 872(s0)
	ld t0, 304(s0)
	sd t0, 1024(s0)
	ld t0, 312(s0)
	sd t0, 1032(s0)
	ld t0, 320(s0)
	sd t0, 1040(s0)
	ld t0, 328(s0)
	sd t0, 1048(s0)
	ld t0, 336(s0)
	sd t0, 1056(s0)
	ld t0, 344(s0)
	sd t0, 1064(s0)
	addi s1, zero, 31
20:
	addi s1, s1, -1
	addi t1, zero, 12
	mul t0, s1, t1
	addi t0, t0, 1
	srli t1, t0, 6
	slli t1, t1, 3
	add t1, t1, s0
	addi t2, t1, 2047
	ld t2, 225(t2)
	addi t3, t1, 2047
	ld t3, 233(t3)
	srl t2, t2, t0
	xori t4, t0, 63
	slli t3, t3, 1
	sll t3, t3, t4
	or t6, t2, t3
	addi t2, zero, 0
	srli t1, t6, 8
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 6
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 4
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 2
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 0
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t3, t6, 10
	andi t3, t3, 1
	addi t3, t3, -1
	sd t3, 1504(s0)
	srli t4, t3, 59
	xor t2, t2, t4
	slli a1, t2, 63
	srai a1, a1, 63
	slli a2, t2, 62
	srai a2, a2, 63
	slli a3, t2, 61
	srai a3, a3, 63
	slli a4, t2, 60
	srai a4, a4, 63
	slli a5, t2, 59
	srai a5, a5, 63
	addi t1, zero, 2047
	addi t1, t1, 1025
	mul t5, s1, t1
	add a0, s4, t5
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
	ld t1, 1536(a0)
	ld t2, 1632(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1728(a0)
	ld t3, 1824(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1920(a0)
	ld t3, 2016(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 65(t3)
	addi t4, a0, 2047
	ld t4, 161(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 257(t2)
	addi t3, a0, 2047
	ld t3, 353(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 449(t3)
	addi t4, a0, 2047
	ld t4, 545(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 641(t3)
	addi t4, a0, 2047
	ld t4, 737(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 833(t4)
	addi t5, a0, 2047
	ld t5, 929(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 880(s0)
	ld t0, 8(a0)
	ld t1, 104(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 200(a0)
	ld t2, 296(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 392(a0)
	ld t2, 488(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 584(a0)
	ld t3, 680(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 776(a0)
	ld t2, 872(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 968(a0)
	ld t3, 1064(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1160(a0)
	ld t3, 1256(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1352(a0)
	ld t4, 1448(a0)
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
	ld t1, 1544(a0)
	ld t2, 1640(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1736(a0)
	ld t3, 1832(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1928(a0)
	ld t3, 2024(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 73(t3)
	addi t4, a0, 2047
	ld t4, 169(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 265(t2)
	addi t3, a0, 2047
	ld t3, 361(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 457(t3)
	addi t4, a0, 2047
	ld t4, 553(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 649(t3)
	addi t4, a0, 2047
	ld t4, 745(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 841(t4)
	addi t5, a0, 2047
	ld t5, 937(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 888(s0)
	ld t0, 16(a0)
	ld t1, 112(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 208(a0)
	ld t2, 304(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 400(a0)
	ld t2, 496(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 592(a0)
	ld t3, 688(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 784(a0)
	ld t2, 880(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 976(a0)
	ld t3, 1072(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1168(a0)
	ld t3, 1264(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1360(a0)
	ld t4, 1456(a0)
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
	ld t1, 1552(a0)
	ld t2, 1648(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1744(a0)
	ld t3, 1840(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1936(a0)
	ld t3, 2032(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 81(t3)
	addi t4, a0, 2047
	ld t4, 177(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 273(t2)
	addi t3, a0, 2047
	ld t3, 369(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 465(t3)
	addi t4, a0, 2047
	ld t4, 561(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 657(t3)
	addi t4, a0, 2047
	ld t4, 753(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 849(t4)
	addi t5, a0, 2047
	ld t5, 945(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 896(s0)
	ld t0, 24(a0)
	ld t1, 120(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 216(a0)
	ld t2, 312(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 408(a0)
	ld t2, 504(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 600(a0)
	ld t3, 696(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 792(a0)
	ld t2, 888(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 984(a0)
	ld t3, 1080(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1176(a0)
	ld t3, 1272(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1368(a0)
	ld t4, 1464(a0)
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
	ld t1, 1560(a0)
	ld t2, 1656(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1752(a0)
	ld t3, 1848(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1944(a0)
	ld t3, 2040(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 89(t3)
	addi t4, a0, 2047
	ld t4, 185(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 281(t2)
	addi t3, a0, 2047
	ld t3, 377(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 473(t3)
	addi t4, a0, 2047
	ld t4, 569(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 665(t3)
	addi t4, a0, 2047
	ld t4, 761(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 857(t4)
	addi t5, a0, 2047
	ld t5, 953(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 904(s0)
	ld t0, 32(a0)
	ld t1, 128(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 224(a0)
	ld t2, 320(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 416(a0)
	ld t2, 512(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 608(a0)
	ld t3, 704(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 800(a0)
	ld t2, 896(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 992(a0)
	ld t3, 1088(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1184(a0)
	ld t3, 1280(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1376(a0)
	ld t4, 1472(a0)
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
	ld t1, 1568(a0)
	ld t2, 1664(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1760(a0)
	ld t3, 1856(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1952(a0)
	addi t3, a0, 2047
	ld t3, 1(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 97(t3)
	addi t4, a0, 2047
	ld t4, 193(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 289(t2)
	addi t3, a0, 2047
	ld t3, 385(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 481(t3)
	addi t4, a0, 2047
	ld t4, 577(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 673(t3)
	addi t4, a0, 2047
	ld t4, 769(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 865(t4)
	addi t5, a0, 2047
	ld t5, 961(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 912(s0)
	ld t0, 40(a0)
	ld t1, 136(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 232(a0)
	ld t2, 328(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 424(a0)
	ld t2, 520(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 616(a0)
	ld t3, 712(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 808(a0)
	ld t2, 904(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1000(a0)
	ld t3, 1096(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1192(a0)
	ld t3, 1288(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1384(a0)
	ld t4, 1480(a0)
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
	ld t1, 1576(a0)
	ld t2, 1672(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1768(a0)
	ld t3, 1864(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1960(a0)
	addi t3, a0, 2047
	ld t3, 9(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 105(t3)
	addi t4, a0, 2047
	ld t4, 201(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 297(t2)
	addi t3, a0, 2047
	ld t3, 393(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 489(t3)
	addi t4, a0, 2047
	ld t4, 585(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 681(t3)
	addi t4, a0, 2047
	ld t4, 777(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 873(t4)
	addi t5, a0, 2047
	ld t5, 969(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 920(s0)
	ld t0, 48(a0)
	ld t1, 144(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 240(a0)
	ld t2, 336(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 432(a0)
	ld t2, 528(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 624(a0)
	ld t3, 720(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 816(a0)
	ld t2, 912(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1008(a0)
	ld t3, 1104(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1200(a0)
	ld t3, 1296(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1392(a0)
	ld t4, 1488(a0)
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
	ld t1, 1584(a0)
	ld t2, 1680(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1776(a0)
	ld t3, 1872(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1968(a0)
	addi t3, a0, 2047
	ld t3, 17(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 113(t3)
	addi t4, a0, 2047
	ld t4, 209(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 305(t2)
	addi t3, a0, 2047
	ld t3, 401(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 497(t3)
	addi t4, a0, 2047
	ld t4, 593(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 689(t3)
	addi t4, a0, 2047
	ld t4, 785(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 881(t4)
	addi t5, a0, 2047
	ld t5, 977(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 928(s0)
	ld t0, 56(a0)
	ld t1, 152(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 248(a0)
	ld t2, 344(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 440(a0)
	ld t2, 536(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 632(a0)
	ld t3, 728(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 824(a0)
	ld t2, 920(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1016(a0)
	ld t3, 1112(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1208(a0)
	ld t3, 1304(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1400(a0)
	ld t4, 1496(a0)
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
	ld t1, 1592(a0)
	ld t2, 1688(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1784(a0)
	ld t3, 1880(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1976(a0)
	addi t3, a0, 2047
	ld t3, 25(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 121(t3)
	addi t4, a0, 2047
	ld t4, 217(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 313(t2)
	addi t3, a0, 2047
	ld t3, 409(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 505(t3)
	addi t4, a0, 2047
	ld t4, 601(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 697(t3)
	addi t4, a0, 2047
	ld t4, 793(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 889(t4)
	addi t5, a0, 2047
	ld t5, 985(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 936(s0)
	ld t0, 64(a0)
	ld t1, 160(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 256(a0)
	ld t2, 352(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 448(a0)
	ld t2, 544(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 640(a0)
	ld t3, 736(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 832(a0)
	ld t2, 928(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1024(a0)
	ld t3, 1120(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1216(a0)
	ld t3, 1312(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1408(a0)
	ld t4, 1504(a0)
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
	ld t1, 1600(a0)
	ld t2, 1696(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1792(a0)
	ld t3, 1888(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1984(a0)
	addi t3, a0, 2047
	ld t3, 33(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 129(t3)
	addi t4, a0, 2047
	ld t4, 225(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 321(t2)
	addi t3, a0, 2047
	ld t3, 417(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 513(t3)
	addi t4, a0, 2047
	ld t4, 609(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 705(t3)
	addi t4, a0, 2047
	ld t4, 801(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 897(t4)
	addi t5, a0, 2047
	ld t5, 993(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 944(s0)
	ld t0, 72(a0)
	ld t1, 168(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 264(a0)
	ld t2, 360(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 456(a0)
	ld t2, 552(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 648(a0)
	ld t3, 744(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 840(a0)
	ld t2, 936(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1032(a0)
	ld t3, 1128(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1224(a0)
	ld t3, 1320(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1416(a0)
	ld t4, 1512(a0)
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
	ld t1, 1608(a0)
	ld t2, 1704(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1800(a0)
	ld t3, 1896(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1992(a0)
	addi t3, a0, 2047
	ld t3, 41(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 137(t3)
	addi t4, a0, 2047
	ld t4, 233(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 329(t2)
	addi t3, a0, 2047
	ld t3, 425(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 521(t3)
	addi t4, a0, 2047
	ld t4, 617(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 713(t3)
	addi t4, a0, 2047
	ld t4, 809(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 905(t4)
	addi t5, a0, 2047
	ld t5, 1001(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 952(s0)
	ld t0, 80(a0)
	ld t1, 176(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 272(a0)
	ld t2, 368(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 464(a0)
	ld t2, 560(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 656(a0)
	ld t3, 752(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 848(a0)
	ld t2, 944(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1040(a0)
	ld t3, 1136(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1232(a0)
	ld t3, 1328(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1424(a0)
	ld t4, 1520(a0)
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
	ld t1, 1616(a0)
	ld t2, 1712(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1808(a0)
	ld t3, 1904(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 2000(a0)
	addi t3, a0, 2047
	ld t3, 49(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 145(t3)
	addi t4, a0, 2047
	ld t4, 241(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 337(t2)
	addi t3, a0, 2047
	ld t3, 433(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 529(t3)
	addi t4, a0, 2047
	ld t4, 625(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 721(t3)
	addi t4, a0, 2047
	ld t4, 817(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 913(t4)
	addi t5, a0, 2047
	ld t5, 1009(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 960(s0)
	ld t0, 88(a0)
	ld t1, 184(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 280(a0)
	ld t2, 376(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 472(a0)
	ld t2, 568(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 664(a0)
	ld t3, 760(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 856(a0)
	ld t2, 952(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1048(a0)
	ld t3, 1144(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1240(a0)
	ld t3, 1336(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1432(a0)
	ld t4, 1528(a0)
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
	ld t1, 1624(a0)
	ld t2, 1720(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1816(a0)
	ld t3, 1912(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 2008(a0)
	addi t3, a0, 2047
	ld t3, 57(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 153(t3)
	addi t4, a0, 2047
	ld t4, 249(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 345(t2)
	addi t3, a0, 2047
	ld t3, 441(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 537(t3)
	addi t4, a0, 2047
	ld t4, 633(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 729(t3)
	addi t4, a0, 2047
	ld t4, 825(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 921(t4)
	addi t5, a0, 2047
	ld t5, 1017(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 968(s0)
	addi a0, s0, 0
	addi a1, zero, 1456
	addi a2, zero, 208
	addi a3, zero, 928
	call {vg_p384_sub_mod_p}
	ld a7, 1504(s0)
	ld t0, 928(s0)
	ld t1, 1456(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 928(s0)
	ld t0, 936(s0)
	ld t1, 1464(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 936(s0)
	ld t0, 944(s0)
	ld t1, 1472(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 944(s0)
	ld t0, 952(s0)
	ld t1, 1480(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 952(s0)
	ld t0, 960(s0)
	ld t1, 1488(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 960(s0)
	ld t0, 968(s0)
	ld t1, 1496(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 968(s0)
	addi a0, s0, 0
	addi a1, zero, 1168
	addi a2, zero, 880
	addi a3, zero, 832
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1216
	addi a2, zero, 928
	addi a3, zero, 1024
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1168
	addi a2, zero, 1168
	addi a3, zero, 736
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1216
	addi a2, zero, 1216
	addi a3, zero, 784
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1264
	addi a2, zero, 1168
	addi a3, zero, 1168
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1312
	addi a2, zero, 1168
	addi a3, zero, 1264
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1360
	addi a2, zero, 736
	addi a3, zero, 1264
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 1264
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 1312
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 1216
	addi a3, zero, 1216
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1312
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1360
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1360
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 736
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1360
	addi a2, zero, 1216
	addi a3, zero, 1360
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1312
	addi a2, zero, 784
	addi a3, zero, 1312
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 784
	addi a2, zero, 1360
	addi a3, zero, 1312
	call {vg_p384_sub_mod_p}
	bnez s1, 20b
	addi a0, s0, 0
	addi a1, zero, 1168
	addi a2, zero, 784
	addi a3, zero, 784
	call {vg_p384_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1216
	addi a2, zero, 1168
	addi a3, zero, 1168
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1408
	addi a2, zero, 1168
	addi a3, zero, 1216
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1264
	addi a2, zero, 1408
	addi a3, zero, 784
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1024
	addi a2, zero, 1408
	addi a3, zero, 1024
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1312
	addi a2, zero, 736
	addi a3, zero, 1216
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1360
	addi a2, zero, 736
	addi a3, zero, 736
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1168
	addi a2, zero, 1360
	addi a3, zero, 1360
	call {vg_p384_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1360
	addi a2, zero, 1168
	addi a3, zero, 1360
	call {vg_p384_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1168
	addi a2, zero, 832
	addi a3, zero, 832
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1168
	addi a2, zero, 352
	addi a3, zero, 1168
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1168
	call {vg_p384_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 1216
	addi a3, zero, 832
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 1360
	addi a3, zero, 1360
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1312
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1312
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 736
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1312
	addi a2, zero, 1360
	addi a3, zero, 1312
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 784
	addi a2, zero, 1312
	addi a3, zero, 1264
	call {vg_p384_sub_mod_p}
	addi t0, zero, 372
	srli t1, t0, 6
	slli t1, t1, 3
	add t1, t1, s0
	addi t2, t1, 2047
	ld t2, 225(t2)
	addi t3, t1, 2047
	ld t3, 233(t3)
	srl t2, t2, t0
	xori t4, t0, 63
	slli t3, t3, 1
	sll t3, t3, t4
	or t6, t2, t3
	addi t2, zero, 0
	srli t1, t6, 8
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 6
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 4
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 2
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 0
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t3, t6, 10
	andi t3, t3, 1
	addi t3, t3, -1
	sd t3, 1504(s0)
	srli t4, t3, 59
	xor t2, t2, t4
	slli a1, t2, 63
	srai a1, a1, 63
	slli a2, t2, 62
	srai a2, a2, 63
	slli a3, t2, 61
	srai a3, a3, 63
	slli a4, t2, 60
	srai a4, a4, 63
	slli a5, t2, 59
	srai a5, a5, 63
	addi t1, zero, 31
	addi t5, zero, 2047
	addi t5, t5, 1025
	mul t5, t1, t5
	add a0, s4, t5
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
	ld t1, 1536(a0)
	ld t2, 1632(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1728(a0)
	ld t3, 1824(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1920(a0)
	ld t3, 2016(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 65(t3)
	addi t4, a0, 2047
	ld t4, 161(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 257(t2)
	addi t3, a0, 2047
	ld t3, 353(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 449(t3)
	addi t4, a0, 2047
	ld t4, 545(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 641(t3)
	addi t4, a0, 2047
	ld t4, 737(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 833(t4)
	addi t5, a0, 2047
	ld t5, 929(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 880(s0)
	ld t0, 8(a0)
	ld t1, 104(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 200(a0)
	ld t2, 296(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 392(a0)
	ld t2, 488(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 584(a0)
	ld t3, 680(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 776(a0)
	ld t2, 872(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 968(a0)
	ld t3, 1064(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1160(a0)
	ld t3, 1256(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1352(a0)
	ld t4, 1448(a0)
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
	ld t1, 1544(a0)
	ld t2, 1640(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1736(a0)
	ld t3, 1832(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1928(a0)
	ld t3, 2024(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 73(t3)
	addi t4, a0, 2047
	ld t4, 169(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 265(t2)
	addi t3, a0, 2047
	ld t3, 361(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 457(t3)
	addi t4, a0, 2047
	ld t4, 553(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 649(t3)
	addi t4, a0, 2047
	ld t4, 745(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 841(t4)
	addi t5, a0, 2047
	ld t5, 937(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 888(s0)
	ld t0, 16(a0)
	ld t1, 112(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 208(a0)
	ld t2, 304(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 400(a0)
	ld t2, 496(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 592(a0)
	ld t3, 688(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 784(a0)
	ld t2, 880(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 976(a0)
	ld t3, 1072(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1168(a0)
	ld t3, 1264(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1360(a0)
	ld t4, 1456(a0)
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
	ld t1, 1552(a0)
	ld t2, 1648(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1744(a0)
	ld t3, 1840(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1936(a0)
	ld t3, 2032(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 81(t3)
	addi t4, a0, 2047
	ld t4, 177(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 273(t2)
	addi t3, a0, 2047
	ld t3, 369(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 465(t3)
	addi t4, a0, 2047
	ld t4, 561(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 657(t3)
	addi t4, a0, 2047
	ld t4, 753(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 849(t4)
	addi t5, a0, 2047
	ld t5, 945(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 896(s0)
	ld t0, 24(a0)
	ld t1, 120(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 216(a0)
	ld t2, 312(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 408(a0)
	ld t2, 504(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 600(a0)
	ld t3, 696(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 792(a0)
	ld t2, 888(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 984(a0)
	ld t3, 1080(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1176(a0)
	ld t3, 1272(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1368(a0)
	ld t4, 1464(a0)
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
	ld t1, 1560(a0)
	ld t2, 1656(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1752(a0)
	ld t3, 1848(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1944(a0)
	ld t3, 2040(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 89(t3)
	addi t4, a0, 2047
	ld t4, 185(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 281(t2)
	addi t3, a0, 2047
	ld t3, 377(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 473(t3)
	addi t4, a0, 2047
	ld t4, 569(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 665(t3)
	addi t4, a0, 2047
	ld t4, 761(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 857(t4)
	addi t5, a0, 2047
	ld t5, 953(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 904(s0)
	ld t0, 32(a0)
	ld t1, 128(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 224(a0)
	ld t2, 320(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 416(a0)
	ld t2, 512(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 608(a0)
	ld t3, 704(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 800(a0)
	ld t2, 896(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 992(a0)
	ld t3, 1088(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1184(a0)
	ld t3, 1280(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1376(a0)
	ld t4, 1472(a0)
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
	ld t1, 1568(a0)
	ld t2, 1664(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1760(a0)
	ld t3, 1856(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1952(a0)
	addi t3, a0, 2047
	ld t3, 1(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 97(t3)
	addi t4, a0, 2047
	ld t4, 193(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 289(t2)
	addi t3, a0, 2047
	ld t3, 385(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 481(t3)
	addi t4, a0, 2047
	ld t4, 577(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 673(t3)
	addi t4, a0, 2047
	ld t4, 769(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 865(t4)
	addi t5, a0, 2047
	ld t5, 961(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 912(s0)
	ld t0, 40(a0)
	ld t1, 136(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 232(a0)
	ld t2, 328(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 424(a0)
	ld t2, 520(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 616(a0)
	ld t3, 712(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 808(a0)
	ld t2, 904(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1000(a0)
	ld t3, 1096(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1192(a0)
	ld t3, 1288(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1384(a0)
	ld t4, 1480(a0)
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
	ld t1, 1576(a0)
	ld t2, 1672(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1768(a0)
	ld t3, 1864(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1960(a0)
	addi t3, a0, 2047
	ld t3, 9(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 105(t3)
	addi t4, a0, 2047
	ld t4, 201(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 297(t2)
	addi t3, a0, 2047
	ld t3, 393(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 489(t3)
	addi t4, a0, 2047
	ld t4, 585(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 681(t3)
	addi t4, a0, 2047
	ld t4, 777(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 873(t4)
	addi t5, a0, 2047
	ld t5, 969(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 920(s0)
	ld t0, 48(a0)
	ld t1, 144(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 240(a0)
	ld t2, 336(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 432(a0)
	ld t2, 528(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 624(a0)
	ld t3, 720(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 816(a0)
	ld t2, 912(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1008(a0)
	ld t3, 1104(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1200(a0)
	ld t3, 1296(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1392(a0)
	ld t4, 1488(a0)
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
	ld t1, 1584(a0)
	ld t2, 1680(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1776(a0)
	ld t3, 1872(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1968(a0)
	addi t3, a0, 2047
	ld t3, 17(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 113(t3)
	addi t4, a0, 2047
	ld t4, 209(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 305(t2)
	addi t3, a0, 2047
	ld t3, 401(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 497(t3)
	addi t4, a0, 2047
	ld t4, 593(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 689(t3)
	addi t4, a0, 2047
	ld t4, 785(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 881(t4)
	addi t5, a0, 2047
	ld t5, 977(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 928(s0)
	ld t0, 56(a0)
	ld t1, 152(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 248(a0)
	ld t2, 344(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 440(a0)
	ld t2, 536(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 632(a0)
	ld t3, 728(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 824(a0)
	ld t2, 920(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1016(a0)
	ld t3, 1112(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1208(a0)
	ld t3, 1304(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1400(a0)
	ld t4, 1496(a0)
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
	ld t1, 1592(a0)
	ld t2, 1688(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1784(a0)
	ld t3, 1880(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1976(a0)
	addi t3, a0, 2047
	ld t3, 25(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 121(t3)
	addi t4, a0, 2047
	ld t4, 217(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 313(t2)
	addi t3, a0, 2047
	ld t3, 409(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 505(t3)
	addi t4, a0, 2047
	ld t4, 601(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 697(t3)
	addi t4, a0, 2047
	ld t4, 793(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 889(t4)
	addi t5, a0, 2047
	ld t5, 985(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 936(s0)
	ld t0, 64(a0)
	ld t1, 160(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 256(a0)
	ld t2, 352(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 448(a0)
	ld t2, 544(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 640(a0)
	ld t3, 736(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 832(a0)
	ld t2, 928(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1024(a0)
	ld t3, 1120(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1216(a0)
	ld t3, 1312(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1408(a0)
	ld t4, 1504(a0)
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
	ld t1, 1600(a0)
	ld t2, 1696(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1792(a0)
	ld t3, 1888(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1984(a0)
	addi t3, a0, 2047
	ld t3, 33(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 129(t3)
	addi t4, a0, 2047
	ld t4, 225(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 321(t2)
	addi t3, a0, 2047
	ld t3, 417(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 513(t3)
	addi t4, a0, 2047
	ld t4, 609(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 705(t3)
	addi t4, a0, 2047
	ld t4, 801(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 897(t4)
	addi t5, a0, 2047
	ld t5, 993(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 944(s0)
	ld t0, 72(a0)
	ld t1, 168(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 264(a0)
	ld t2, 360(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 456(a0)
	ld t2, 552(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 648(a0)
	ld t3, 744(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 840(a0)
	ld t2, 936(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1032(a0)
	ld t3, 1128(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1224(a0)
	ld t3, 1320(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1416(a0)
	ld t4, 1512(a0)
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
	ld t1, 1608(a0)
	ld t2, 1704(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1800(a0)
	ld t3, 1896(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1992(a0)
	addi t3, a0, 2047
	ld t3, 41(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 137(t3)
	addi t4, a0, 2047
	ld t4, 233(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 329(t2)
	addi t3, a0, 2047
	ld t3, 425(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 521(t3)
	addi t4, a0, 2047
	ld t4, 617(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 713(t3)
	addi t4, a0, 2047
	ld t4, 809(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 905(t4)
	addi t5, a0, 2047
	ld t5, 1001(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 952(s0)
	ld t0, 80(a0)
	ld t1, 176(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 272(a0)
	ld t2, 368(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 464(a0)
	ld t2, 560(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 656(a0)
	ld t3, 752(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 848(a0)
	ld t2, 944(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1040(a0)
	ld t3, 1136(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1232(a0)
	ld t3, 1328(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1424(a0)
	ld t4, 1520(a0)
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
	ld t1, 1616(a0)
	ld t2, 1712(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1808(a0)
	ld t3, 1904(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 2000(a0)
	addi t3, a0, 2047
	ld t3, 49(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 145(t3)
	addi t4, a0, 2047
	ld t4, 241(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 337(t2)
	addi t3, a0, 2047
	ld t3, 433(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 529(t3)
	addi t4, a0, 2047
	ld t4, 625(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 721(t3)
	addi t4, a0, 2047
	ld t4, 817(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 913(t4)
	addi t5, a0, 2047
	ld t5, 1009(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 960(s0)
	ld t0, 88(a0)
	ld t1, 184(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 280(a0)
	ld t2, 376(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 472(a0)
	ld t2, 568(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 664(a0)
	ld t3, 760(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 856(a0)
	ld t2, 952(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1048(a0)
	ld t3, 1144(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1240(a0)
	ld t3, 1336(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1432(a0)
	ld t4, 1528(a0)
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
	ld t1, 1624(a0)
	ld t2, 1720(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1816(a0)
	ld t3, 1912(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 2008(a0)
	addi t3, a0, 2047
	ld t3, 57(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 153(t3)
	addi t4, a0, 2047
	ld t4, 249(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 345(t2)
	addi t3, a0, 2047
	ld t3, 441(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 537(t3)
	addi t4, a0, 2047
	ld t4, 633(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 729(t3)
	addi t4, a0, 2047
	ld t4, 825(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 921(t4)
	addi t5, a0, 2047
	ld t5, 1017(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 968(s0)
	addi a0, s0, 0
	addi a1, zero, 1456
	addi a2, zero, 208
	addi a3, zero, 928
	call {vg_p384_sub_mod_p}
	ld a7, 1504(s0)
	ld t0, 928(s0)
	ld t1, 1456(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 928(s0)
	ld t0, 936(s0)
	ld t1, 1464(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 936(s0)
	ld t0, 944(s0)
	ld t1, 1472(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 944(s0)
	ld t0, 952(s0)
	ld t1, 1480(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 952(s0)
	ld t0, 960(s0)
	ld t1, 1488(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 960(s0)
	ld t0, 968(s0)
	ld t1, 1496(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 968(s0)
	addi a0, s0, 0
	addi a1, zero, 1168
	addi a2, zero, 880
	addi a3, zero, 832
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1216
	addi a2, zero, 928
	addi a3, zero, 1024
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1168
	addi a2, zero, 1168
	addi a3, zero, 736
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1216
	addi a2, zero, 1216
	addi a3, zero, 784
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1264
	addi a2, zero, 1168
	addi a3, zero, 1168
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1312
	addi a2, zero, 1168
	addi a3, zero, 1264
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1360
	addi a2, zero, 736
	addi a3, zero, 1264
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 1264
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 1312
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 1216
	addi a3, zero, 1216
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1312
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1360
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1360
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 736
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1360
	addi a2, zero, 1216
	addi a3, zero, 1360
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1312
	addi a2, zero, 784
	addi a3, zero, 1312
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 784
	addi a2, zero, 1360
	addi a3, zero, 1312
	call {vg_p384_sub_mod_p}
	addi s1, zero, 31
21:
	addi s1, s1, -1
	addi t1, zero, 12
	mul t0, s1, t1
	addi t0, t0, 0
	srli t1, t0, 6
	slli t1, t1, 3
	add t1, t1, s0
	addi t2, t1, 2047
	ld t2, 225(t2)
	addi t3, t1, 2047
	ld t3, 233(t3)
	srl t2, t2, t0
	xori t4, t0, 63
	slli t3, t3, 1
	sll t3, t3, t4
	or t6, t2, t3
	addi t2, zero, 0
	srli t1, t6, 8
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 6
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 4
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 2
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 0
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t3, t6, 10
	andi t3, t3, 1
	addi t3, t3, -1
	sd t3, 1504(s0)
	srli t4, t3, 59
	xor t2, t2, t4
	slli a1, t2, 63
	srai a1, a1, 63
	slli a2, t2, 62
	srai a2, a2, 63
	slli a3, t2, 61
	srai a3, a3, 63
	slli a4, t2, 60
	srai a4, a4, 63
	slli a5, t2, 59
	srai a5, a5, 63
	addi t1, zero, 2047
	addi t1, t1, 1025
	mul t5, s1, t1
	add a0, s4, t5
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
	ld t1, 1536(a0)
	ld t2, 1632(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1728(a0)
	ld t3, 1824(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1920(a0)
	ld t3, 2016(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 65(t3)
	addi t4, a0, 2047
	ld t4, 161(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 257(t2)
	addi t3, a0, 2047
	ld t3, 353(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 449(t3)
	addi t4, a0, 2047
	ld t4, 545(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 641(t3)
	addi t4, a0, 2047
	ld t4, 737(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 833(t4)
	addi t5, a0, 2047
	ld t5, 929(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 880(s0)
	ld t0, 8(a0)
	ld t1, 104(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 200(a0)
	ld t2, 296(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 392(a0)
	ld t2, 488(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 584(a0)
	ld t3, 680(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 776(a0)
	ld t2, 872(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 968(a0)
	ld t3, 1064(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1160(a0)
	ld t3, 1256(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1352(a0)
	ld t4, 1448(a0)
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
	ld t1, 1544(a0)
	ld t2, 1640(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1736(a0)
	ld t3, 1832(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1928(a0)
	ld t3, 2024(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 73(t3)
	addi t4, a0, 2047
	ld t4, 169(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 265(t2)
	addi t3, a0, 2047
	ld t3, 361(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 457(t3)
	addi t4, a0, 2047
	ld t4, 553(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 649(t3)
	addi t4, a0, 2047
	ld t4, 745(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 841(t4)
	addi t5, a0, 2047
	ld t5, 937(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 888(s0)
	ld t0, 16(a0)
	ld t1, 112(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 208(a0)
	ld t2, 304(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 400(a0)
	ld t2, 496(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 592(a0)
	ld t3, 688(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 784(a0)
	ld t2, 880(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 976(a0)
	ld t3, 1072(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1168(a0)
	ld t3, 1264(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1360(a0)
	ld t4, 1456(a0)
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
	ld t1, 1552(a0)
	ld t2, 1648(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1744(a0)
	ld t3, 1840(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1936(a0)
	ld t3, 2032(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 81(t3)
	addi t4, a0, 2047
	ld t4, 177(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 273(t2)
	addi t3, a0, 2047
	ld t3, 369(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 465(t3)
	addi t4, a0, 2047
	ld t4, 561(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 657(t3)
	addi t4, a0, 2047
	ld t4, 753(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 849(t4)
	addi t5, a0, 2047
	ld t5, 945(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 896(s0)
	ld t0, 24(a0)
	ld t1, 120(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 216(a0)
	ld t2, 312(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 408(a0)
	ld t2, 504(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 600(a0)
	ld t3, 696(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 792(a0)
	ld t2, 888(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 984(a0)
	ld t3, 1080(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1176(a0)
	ld t3, 1272(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1368(a0)
	ld t4, 1464(a0)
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
	ld t1, 1560(a0)
	ld t2, 1656(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1752(a0)
	ld t3, 1848(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1944(a0)
	ld t3, 2040(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 89(t3)
	addi t4, a0, 2047
	ld t4, 185(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 281(t2)
	addi t3, a0, 2047
	ld t3, 377(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 473(t3)
	addi t4, a0, 2047
	ld t4, 569(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 665(t3)
	addi t4, a0, 2047
	ld t4, 761(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 857(t4)
	addi t5, a0, 2047
	ld t5, 953(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 904(s0)
	ld t0, 32(a0)
	ld t1, 128(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 224(a0)
	ld t2, 320(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 416(a0)
	ld t2, 512(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 608(a0)
	ld t3, 704(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 800(a0)
	ld t2, 896(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 992(a0)
	ld t3, 1088(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1184(a0)
	ld t3, 1280(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1376(a0)
	ld t4, 1472(a0)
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
	ld t1, 1568(a0)
	ld t2, 1664(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1760(a0)
	ld t3, 1856(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1952(a0)
	addi t3, a0, 2047
	ld t3, 1(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 97(t3)
	addi t4, a0, 2047
	ld t4, 193(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 289(t2)
	addi t3, a0, 2047
	ld t3, 385(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 481(t3)
	addi t4, a0, 2047
	ld t4, 577(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 673(t3)
	addi t4, a0, 2047
	ld t4, 769(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 865(t4)
	addi t5, a0, 2047
	ld t5, 961(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 912(s0)
	ld t0, 40(a0)
	ld t1, 136(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 232(a0)
	ld t2, 328(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 424(a0)
	ld t2, 520(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 616(a0)
	ld t3, 712(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 808(a0)
	ld t2, 904(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1000(a0)
	ld t3, 1096(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1192(a0)
	ld t3, 1288(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1384(a0)
	ld t4, 1480(a0)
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
	ld t1, 1576(a0)
	ld t2, 1672(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1768(a0)
	ld t3, 1864(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1960(a0)
	addi t3, a0, 2047
	ld t3, 9(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 105(t3)
	addi t4, a0, 2047
	ld t4, 201(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 297(t2)
	addi t3, a0, 2047
	ld t3, 393(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 489(t3)
	addi t4, a0, 2047
	ld t4, 585(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 681(t3)
	addi t4, a0, 2047
	ld t4, 777(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 873(t4)
	addi t5, a0, 2047
	ld t5, 969(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 920(s0)
	ld t0, 48(a0)
	ld t1, 144(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 240(a0)
	ld t2, 336(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 432(a0)
	ld t2, 528(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 624(a0)
	ld t3, 720(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 816(a0)
	ld t2, 912(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1008(a0)
	ld t3, 1104(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1200(a0)
	ld t3, 1296(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1392(a0)
	ld t4, 1488(a0)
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
	ld t1, 1584(a0)
	ld t2, 1680(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1776(a0)
	ld t3, 1872(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1968(a0)
	addi t3, a0, 2047
	ld t3, 17(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 113(t3)
	addi t4, a0, 2047
	ld t4, 209(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 305(t2)
	addi t3, a0, 2047
	ld t3, 401(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 497(t3)
	addi t4, a0, 2047
	ld t4, 593(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 689(t3)
	addi t4, a0, 2047
	ld t4, 785(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 881(t4)
	addi t5, a0, 2047
	ld t5, 977(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 928(s0)
	ld t0, 56(a0)
	ld t1, 152(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 248(a0)
	ld t2, 344(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 440(a0)
	ld t2, 536(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 632(a0)
	ld t3, 728(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 824(a0)
	ld t2, 920(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1016(a0)
	ld t3, 1112(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1208(a0)
	ld t3, 1304(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1400(a0)
	ld t4, 1496(a0)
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
	ld t1, 1592(a0)
	ld t2, 1688(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1784(a0)
	ld t3, 1880(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1976(a0)
	addi t3, a0, 2047
	ld t3, 25(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 121(t3)
	addi t4, a0, 2047
	ld t4, 217(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 313(t2)
	addi t3, a0, 2047
	ld t3, 409(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 505(t3)
	addi t4, a0, 2047
	ld t4, 601(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 697(t3)
	addi t4, a0, 2047
	ld t4, 793(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 889(t4)
	addi t5, a0, 2047
	ld t5, 985(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 936(s0)
	ld t0, 64(a0)
	ld t1, 160(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 256(a0)
	ld t2, 352(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 448(a0)
	ld t2, 544(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 640(a0)
	ld t3, 736(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 832(a0)
	ld t2, 928(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1024(a0)
	ld t3, 1120(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1216(a0)
	ld t3, 1312(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1408(a0)
	ld t4, 1504(a0)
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
	ld t1, 1600(a0)
	ld t2, 1696(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1792(a0)
	ld t3, 1888(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1984(a0)
	addi t3, a0, 2047
	ld t3, 33(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 129(t3)
	addi t4, a0, 2047
	ld t4, 225(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 321(t2)
	addi t3, a0, 2047
	ld t3, 417(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 513(t3)
	addi t4, a0, 2047
	ld t4, 609(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 705(t3)
	addi t4, a0, 2047
	ld t4, 801(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 897(t4)
	addi t5, a0, 2047
	ld t5, 993(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 944(s0)
	ld t0, 72(a0)
	ld t1, 168(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 264(a0)
	ld t2, 360(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 456(a0)
	ld t2, 552(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 648(a0)
	ld t3, 744(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 840(a0)
	ld t2, 936(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1032(a0)
	ld t3, 1128(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1224(a0)
	ld t3, 1320(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1416(a0)
	ld t4, 1512(a0)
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
	ld t1, 1608(a0)
	ld t2, 1704(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1800(a0)
	ld t3, 1896(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1992(a0)
	addi t3, a0, 2047
	ld t3, 41(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 137(t3)
	addi t4, a0, 2047
	ld t4, 233(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 329(t2)
	addi t3, a0, 2047
	ld t3, 425(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 521(t3)
	addi t4, a0, 2047
	ld t4, 617(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 713(t3)
	addi t4, a0, 2047
	ld t4, 809(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 905(t4)
	addi t5, a0, 2047
	ld t5, 1001(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 952(s0)
	ld t0, 80(a0)
	ld t1, 176(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 272(a0)
	ld t2, 368(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 464(a0)
	ld t2, 560(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 656(a0)
	ld t3, 752(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 848(a0)
	ld t2, 944(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1040(a0)
	ld t3, 1136(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1232(a0)
	ld t3, 1328(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1424(a0)
	ld t4, 1520(a0)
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
	ld t1, 1616(a0)
	ld t2, 1712(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1808(a0)
	ld t3, 1904(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 2000(a0)
	addi t3, a0, 2047
	ld t3, 49(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 145(t3)
	addi t4, a0, 2047
	ld t4, 241(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 337(t2)
	addi t3, a0, 2047
	ld t3, 433(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 529(t3)
	addi t4, a0, 2047
	ld t4, 625(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 721(t3)
	addi t4, a0, 2047
	ld t4, 817(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 913(t4)
	addi t5, a0, 2047
	ld t5, 1009(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 960(s0)
	ld t0, 88(a0)
	ld t1, 184(a0)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 280(a0)
	ld t2, 376(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 472(a0)
	ld t2, 568(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 664(a0)
	ld t3, 760(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	ld t1, 856(a0)
	ld t2, 952(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1048(a0)
	ld t3, 1144(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 1240(a0)
	ld t3, 1336(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 1432(a0)
	ld t4, 1528(a0)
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
	ld t1, 1624(a0)
	ld t2, 1720(a0)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 1816(a0)
	ld t3, 1912(a0)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 2008(a0)
	addi t3, a0, 2047
	ld t3, 57(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 153(t3)
	addi t4, a0, 2047
	ld t4, 249(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi t2, a0, 2047
	ld t2, 345(t2)
	addi t3, a0, 2047
	ld t3, 441(t3)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 537(t3)
	addi t4, a0, 2047
	ld t4, 633(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	addi t3, a0, 2047
	ld t3, 729(t3)
	addi t4, a0, 2047
	ld t4, 825(t4)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	addi t4, a0, 2047
	ld t4, 921(t4)
	addi t5, a0, 2047
	ld t5, 1017(t5)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	sd t0, 968(s0)
	addi a0, s0, 0
	addi a1, zero, 1456
	addi a2, zero, 208
	addi a3, zero, 928
	call {vg_p384_sub_mod_p}
	ld a7, 1504(s0)
	ld t0, 928(s0)
	ld t1, 1456(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 928(s0)
	ld t0, 936(s0)
	ld t1, 1464(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 936(s0)
	ld t0, 944(s0)
	ld t1, 1472(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 944(s0)
	ld t0, 952(s0)
	ld t1, 1480(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 952(s0)
	ld t0, 960(s0)
	ld t1, 1488(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 960(s0)
	ld t0, 968(s0)
	ld t1, 1496(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 968(s0)
	addi a0, s0, 0
	addi a1, zero, 1168
	addi a2, zero, 880
	addi a3, zero, 832
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1216
	addi a2, zero, 928
	addi a3, zero, 1024
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1168
	addi a2, zero, 1168
	addi a3, zero, 736
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1216
	addi a2, zero, 1216
	addi a3, zero, 784
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1264
	addi a2, zero, 1168
	addi a3, zero, 1168
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1312
	addi a2, zero, 1168
	addi a3, zero, 1264
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1360
	addi a2, zero, 736
	addi a3, zero, 1264
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 1264
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 1312
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 1216
	addi a3, zero, 1216
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1312
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1360
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1360
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 736
	call {vg_p384_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1360
	addi a2, zero, 1216
	addi a3, zero, 1360
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1312
	addi a2, zero, 784
	addi a3, zero, 1312
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 784
	addi a2, zero, 1360
	addi a3, zero, 1312
	call {vg_p384_sub_mod_p}
	bnez s1, 21b
	addi a0, s0, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1024
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 784
	addi a2, zero, 784
	addi a3, zero, 832
	call {vg_p384_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 1024
	call {vg_p384_mul_mod_p}
	addi t0, zero, 0
	ld t1, 832(s0)
	or t0, t0, t1
	ld t1, 840(s0)
	or t0, t0, t1
	ld t1, 848(s0)
	or t0, t0, t1
	ld t1, 856(s0)
	or t0, t0, t1
	ld t1, 864(s0)
	or t0, t0, t1
	ld t1, 872(s0)
	or t0, t0, t1
	addi t1, zero, 0
	sltu t0, t1, t0
	addi a7, t0, -1
	ld t0, 736(s0)
	ld t1, 208(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 736(s0)
	ld t0, 744(s0)
	ld t1, 216(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 744(s0)
	ld t0, 752(s0)
	ld t1, 224(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 752(s0)
	ld t0, 760(s0)
	ld t1, 232(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 760(s0)
	ld t0, 768(s0)
	ld t1, 240(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 768(s0)
	ld t0, 776(s0)
	ld t1, 248(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 776(s0)
	ld t0, 784(s0)
	ld t1, 304(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 784(s0)
	ld t0, 792(s0)
	ld t1, 312(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 792(s0)
	ld t0, 800(s0)
	ld t1, 320(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 800(s0)
	ld t0, 808(s0)
	ld t1, 328(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 808(s0)
	ld t0, 816(s0)
	ld t1, 336(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 816(s0)
	ld t0, 824(s0)
	ld t1, 344(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 824(s0)
	addi t0, zero, 0
	ld t1, 1552(s0)
	addi t2, zero, 717
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1560(s0)
	addi t2, zero, 0
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1568(s0)
	addi t2, zero, 0
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1576(s0)
	addi t2, zero, 0
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1584(s0)
	addi t2, zero, 0
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1592(s0)
	addi t2, zero, 0
	xor t1, t1, t2
	or t0, t0, t1
	addi t1, zero, 0
	sltu t0, t1, t0
	addi a5, t0, -1
	addi t0, zero, 0
	ld t1, 1552(s0)
	lui t2, 970434
	addiw t2, t2, -1685
	slli t2, t2, 32
	lui t3, 838738
	addiw t3, t3, 1702
	add t2, t2, t3
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1560(s0)
	lui t2, 360865
	addiw t2, t2, -590
	slli t2, t2, 32
	lui t3, 297738
	addiw t3, t3, 1914
	add t2, t2, t3
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1568(s0)
	lui t2, 816693
	addiw t2, t2, -638
	slli t2, t2, 32
	lui t3, 1000307
	addiw t3, t3, -545
	add t2, t2, t3
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1576(s0)
	addi t2, zero, -1
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1584(s0)
	addi t2, zero, -1
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1592(s0)
	addi t2, zero, -1
	xor t1, t1, t2
	or t0, t0, t1
	addi t1, zero, 0
	sltu t0, t1, t0
	addi a6, t0, -1
	lui t0, 668955
	addiw t0, t0, -972
	slli t0, t0, 32
	lui t1, 229732
	addiw t1, t1, 689
	add t0, t0, t1
	sd t0, 880(s0)
	lui t0, 538422
	addiw t0, t0, 1482
	slli t0, t0, 32
	lui t1, 283659
	addiw t1, t1, 697
	add t0, t0, t1
	sd t0, 888(s0)
	lui t0, 489232
	addiw t0, t0, -22
	slli t0, t0, 32
	lui t1, 801093
	addiw t1, t1, -495
	add t0, t0, t1
	sd t0, 896(s0)
	lui t0, 746786
	addiw t0, t0, 571
	slli t0, t0, 32
	lui t1, 908793
	addiw t1, t1, 236
	add t0, t0, t1
	sd t0, 904(s0)
	lui t0, 834877
	addiw t0, t0, -185
	slli t0, t0, 32
	lui t1, 1036628
	addiw t1, t1, -1479
	add t0, t0, t1
	sd t0, 912(s0)
	lui t0, 908358
	addiw t0, t0, 487
	slli t0, t0, 32
	lui t1, 439894
	addiw t1, t1, -1586
	add t0, t0, t1
	sd t0, 920(s0)
	lui t0, 960821
	addiw t0, t0, -1093
	slli t0, t0, 32
	lui t1, 990293
	addiw t1, t1, -337
	add t0, t0, t1
	sd t0, 928(s0)
	lui t0, 992510
	addiw t0, t0, 1281
	slli t0, t0, 32
	lui t1, 359039
	addiw t1, t1, -44
	add t0, t0, t1
	sd t0, 936(s0)
	lui t0, 73110
	addiw t0, t0, 1944
	slli t0, t0, 32
	lui t1, 533556
	addiw t1, t1, -447
	add t0, t0, t1
	sd t0, 944(s0)
	lui t0, 268851
	addiw t0, t0, -1358
	slli t0, t0, 32
	lui t1, 266160
	addiw t1, t1, 662
	add t0, t0, t1
	sd t0, 952(s0)
	lui t0, 264655
	addiw t0, t0, 963
	slli t0, t0, 32
	lui t1, 524821
	addiw t1, t1, -1404
	add t0, t0, t1
	sd t0, 960(s0)
	lui t0, 9641
	addiw t0, t0, 1712
	slli t0, t0, 32
	lui t1, 338185
	addiw t1, t1, 1995
	add t0, t0, t1
	sd t0, 968(s0)
	lui t0, 87755
	addiw t0, t0, 1094
	slli t0, t0, 32
	lui t1, 58283
	addiw t1, t1, 336
	add t0, t0, t1
	sd t0, 976(s0)
	lui t0, 56066
	addiw t0, t0, -1282
	slli t0, t0, 32
	lui t1, 689537
	addiw t1, t1, 43
	add t0, t0, t1
	sd t0, 984(s0)
	lui t0, 975466
	addiw t0, t0, -1944
	slli t0, t0, 32
	lui t1, 515020
	addiw t1, t1, 445
	add t0, t0, t1
	sd t0, 992(s0)
	lui t0, 779725
	addiw t0, t0, 1358
	slli t0, t0, 32
	lui t1, 782416
	addiw t1, t1, -663
	add t0, t0, t1
	sd t0, 1000(s0)
	lui t0, 783921
	addiw t0, t0, -963
	slli t0, t0, 32
	lui t1, 523755
	addiw t1, t1, 1403
	add t0, t0, t1
	sd t0, 1008(s0)
	lui t0, 1038935
	addiw t0, t0, -1712
	slli t0, t0, 32
	lui t1, 710391
	addiw t1, t1, -1996
	add t0, t0, t1
	sd t0, 1016(s0)
	addi a7, a6, 0
	ld t0, 928(s0)
	ld t1, 976(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 928(s0)
	ld t0, 936(s0)
	ld t1, 984(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 936(s0)
	ld t0, 944(s0)
	ld t1, 992(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 944(s0)
	ld t0, 952(s0)
	ld t1, 1000(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 952(s0)
	ld t0, 960(s0)
	ld t1, 1008(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 960(s0)
	ld t0, 968(s0)
	ld t1, 1016(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 968(s0)
	or a7, a5, a6
	ld t0, 736(s0)
	ld t1, 880(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 736(s0)
	ld t0, 744(s0)
	ld t1, 888(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 744(s0)
	ld t0, 752(s0)
	ld t1, 896(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 752(s0)
	ld t0, 760(s0)
	ld t1, 904(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 760(s0)
	ld t0, 768(s0)
	ld t1, 912(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 768(s0)
	ld t0, 776(s0)
	ld t1, 920(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 776(s0)
	ld t0, 784(s0)
	ld t1, 928(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 784(s0)
	ld t0, 792(s0)
	ld t1, 936(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 792(s0)
	ld t0, 800(s0)
	ld t1, 944(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 800(s0)
	ld t0, 808(s0)
	ld t1, 952(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 808(s0)
	ld t0, 816(s0)
	ld t1, 960(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 816(s0)
	ld t0, 824(s0)
	ld t1, 968(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 824(s0)
	ld t0, 832(s0)
	ld t1, 304(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 832(s0)
	ld t0, 840(s0)
	ld t1, 312(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 840(s0)
	ld t0, 848(s0)
	ld t1, 320(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 848(s0)
	ld t0, 856(s0)
	ld t1, 328(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 856(s0)
	ld t0, 864(s0)
	ld t1, 336(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 864(s0)
	ld t0, 872(s0)
	ld t1, 344(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 872(s0)
	addi ra, s0, 2047
	ld ra, 193(ra)
	addi s4, s0, 2047
	ld s4, 201(s4)
	addi s1, s0, 2047
	ld s1, 185(s1)
	addi s0, s0, 2047
	ld s0, 177(s0)
	ret
	.p2align 6
	.option pop
