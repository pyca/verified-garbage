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
	sd s5, 177(a0)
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
	addi s5, a0, 0
	addi s4, t0, 0
	lui t0, 563359
	addiw t0, t0, 843
	slli t0, t0, 32
	lui t1, 629207
	addiw t1, t1, -1210
	add t0, t0, t1
	sd t0, 880(s5)
	lui t0, 343856
	addiw t0, t0, -1753
	slli t0, t0, 32
	lui t1, 899707
	addiw t1, t1, -958
	add t0, t0, t1
	sd t0, 888(s5)
	lui t0, 115942
	addiw t0, t0, -1729
	slli t0, t0, 32
	lui t1, 24135
	addiw t1, t1, -1776
	add t0, t0, t1
	sd t0, 896(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 904(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 912(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 920(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 928(s5)
	addi t3, zero, 0
	ld t0, 1552(s5)
	ld t1, 880(s5)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s5, s5, 2047
	sd t0, 225(s5)
	addi s5, s5, -2047
	ld t0, 1560(s5)
	ld t1, 888(s5)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s5, s5, 2047
	sd t0, 233(s5)
	addi s5, s5, -2047
	ld t0, 1568(s5)
	ld t1, 896(s5)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s5, s5, 2047
	sd t0, 241(s5)
	addi s5, s5, -2047
	ld t0, 1576(s5)
	ld t1, 904(s5)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s5, s5, 2047
	sd t0, 249(s5)
	addi s5, s5, -2047
	ld t0, 1584(s5)
	ld t1, 912(s5)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s5, s5, 2047
	sd t0, 257(s5)
	addi s5, s5, -2047
	ld t0, 1592(s5)
	ld t1, 920(s5)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s5, s5, 2047
	sd t0, 265(s5)
	addi s5, s5, -2047
	addi t0, zero, 0
	ld t1, 928(s5)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s5, s5, 2047
	sd t0, 273(s5)
	addi s5, s5, -2047
	addi s1, zero, 64
20:
	addi s1, s1, -1
	addi t3, zero, 31
	sltu t1, t3, s1
	addi t3, t3, 1
	mul t2, t1, t3
	sub t2, s1, t2
	addi t3, zero, 12
	mul t0, t2, t3
	add t0, t0, t1
	srli t1, t0, 6
	slli t1, t1, 3
	add t1, t1, s5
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
	sd t3, 1504(s5)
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
	sltu t5, t1, s1
	addi t1, t1, 1
	mul t5, t5, t1
	sub t5, s1, t5
	addi t1, zero, 2047
	addi t1, t1, 1025
	mul t5, t5, t1
	add a0, s4, t5
	addi a7, s5, 880
	addi a6, zero, 12
21:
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
	sd t0, 0(a7)
	addi a0, a0, 8
	addi a7, a7, 8
	addi a6, a6, -1
	bnez a6, 21b
	addi a0, s5, 0
	addi a1, zero, 1456
	addi a2, zero, 208
	addi a3, zero, 928
	call {vg_p384_sub_mod_p}
	ld a7, 1504(s5)
	ld t0, 928(s5)
	ld t1, 1456(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 928(s5)
	ld t0, 936(s5)
	ld t1, 1464(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 936(s5)
	ld t0, 944(s5)
	ld t1, 1472(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 944(s5)
	ld t0, 952(s5)
	ld t1, 1480(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 952(s5)
	ld t0, 960(s5)
	ld t1, 1488(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 960(s5)
	ld t0, 968(s5)
	ld t1, 1496(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 968(s5)
	addi t1, zero, 63
	beq s1, t1, 22f
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 880
	addi a3, zero, 832
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 928
	addi a3, zero, 1024
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 1168
	addi a3, zero, 736
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1216
	addi a3, zero, 784
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1168
	addi a3, zero, 1168
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1168
	addi a3, zero, 1264
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 736
	addi a3, zero, 1264
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 1264
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 1312
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 1216
	addi a3, zero, 1216
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1312
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1360
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1360
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 736
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1216
	addi a3, zero, 1360
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 784
	addi a3, zero, 1312
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 784
	addi a2, zero, 1360
	addi a3, zero, 1312
	call {vg_p384_sub_mod_p}
	j 23f
22:
	ld t0, 880(s5)
	sd t0, 736(s5)
	ld t0, 888(s5)
	sd t0, 744(s5)
	ld t0, 896(s5)
	sd t0, 752(s5)
	ld t0, 904(s5)
	sd t0, 760(s5)
	ld t0, 912(s5)
	sd t0, 768(s5)
	ld t0, 920(s5)
	sd t0, 776(s5)
	ld t0, 928(s5)
	sd t0, 784(s5)
	ld t0, 936(s5)
	sd t0, 792(s5)
	ld t0, 944(s5)
	sd t0, 800(s5)
	ld t0, 952(s5)
	sd t0, 808(s5)
	ld t0, 960(s5)
	sd t0, 816(s5)
	ld t0, 968(s5)
	sd t0, 824(s5)
	ld t0, 304(s5)
	sd t0, 832(s5)
	ld t0, 312(s5)
	sd t0, 840(s5)
	ld t0, 320(s5)
	sd t0, 848(s5)
	ld t0, 328(s5)
	sd t0, 856(s5)
	ld t0, 336(s5)
	sd t0, 864(s5)
	ld t0, 344(s5)
	sd t0, 872(s5)
	ld t0, 304(s5)
	sd t0, 1024(s5)
	ld t0, 312(s5)
	sd t0, 1032(s5)
	ld t0, 320(s5)
	sd t0, 1040(s5)
	ld t0, 328(s5)
	sd t0, 1048(s5)
	ld t0, 336(s5)
	sd t0, 1056(s5)
	ld t0, 344(s5)
	sd t0, 1064(s5)
23:
	addi t1, zero, 32
	beq s1, t1, 24f
	j 25f
24:
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 784
	addi a3, zero, 784
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1168
	addi a3, zero, 1168
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1408
	addi a2, zero, 1168
	addi a3, zero, 1216
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1408
	addi a3, zero, 784
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1408
	addi a3, zero, 1024
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 736
	addi a3, zero, 1216
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 736
	addi a3, zero, 736
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 1360
	addi a3, zero, 1360
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1168
	addi a3, zero, 1360
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 832
	addi a3, zero, 832
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 352
	addi a3, zero, 1168
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1168
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 1216
	addi a3, zero, 832
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 1360
	addi a3, zero, 1360
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1312
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1312
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 736
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1360
	addi a3, zero, 1312
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 784
	addi a2, zero, 1312
	addi a3, zero, 1264
	call {vg_p384_sub_mod_p}
25:
	bnez s1, 20b
	addi a0, s5, 0
	addi a1, zero, 736
	addi a2, zero, 736
	addi a3, zero, 1024
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 784
	addi a2, zero, 784
	addi a3, zero, 832
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 832
	addi a2, zero, 832
	addi a3, zero, 1024
	call {vg_p384_mul_mod_p}
	addi t0, zero, 0
	ld t1, 832(s5)
	or t0, t0, t1
	ld t1, 840(s5)
	or t0, t0, t1
	ld t1, 848(s5)
	or t0, t0, t1
	ld t1, 856(s5)
	or t0, t0, t1
	ld t1, 864(s5)
	or t0, t0, t1
	ld t1, 872(s5)
	or t0, t0, t1
	addi t1, zero, 0
	sltu t0, t1, t0
	addi a7, t0, -1
	ld t0, 736(s5)
	ld t1, 208(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 736(s5)
	ld t0, 744(s5)
	ld t1, 216(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 744(s5)
	ld t0, 752(s5)
	ld t1, 224(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 752(s5)
	ld t0, 760(s5)
	ld t1, 232(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 760(s5)
	ld t0, 768(s5)
	ld t1, 240(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 768(s5)
	ld t0, 776(s5)
	ld t1, 248(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 776(s5)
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
	addi t0, zero, 0
	ld t1, 1552(s5)
	addi t2, zero, 717
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1560(s5)
	addi t2, zero, 0
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1568(s5)
	addi t2, zero, 0
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1576(s5)
	addi t2, zero, 0
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1584(s5)
	addi t2, zero, 0
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1592(s5)
	addi t2, zero, 0
	xor t1, t1, t2
	or t0, t0, t1
	addi t1, zero, 0
	sltu t0, t1, t0
	addi a5, t0, -1
	addi t0, zero, 0
	ld t1, 1552(s5)
	lui t2, 970434
	addiw t2, t2, -1685
	slli t2, t2, 32
	lui t3, 838738
	addiw t3, t3, 1702
	add t2, t2, t3
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1560(s5)
	lui t2, 360865
	addiw t2, t2, -590
	slli t2, t2, 32
	lui t3, 297738
	addiw t3, t3, 1914
	add t2, t2, t3
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1568(s5)
	lui t2, 816693
	addiw t2, t2, -638
	slli t2, t2, 32
	lui t3, 1000307
	addiw t3, t3, -545
	add t2, t2, t3
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1576(s5)
	addi t2, zero, -1
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1584(s5)
	addi t2, zero, -1
	xor t1, t1, t2
	or t0, t0, t1
	ld t1, 1592(s5)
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
	sd t0, 880(s5)
	lui t0, 538422
	addiw t0, t0, 1482
	slli t0, t0, 32
	lui t1, 283659
	addiw t1, t1, 697
	add t0, t0, t1
	sd t0, 888(s5)
	lui t0, 489232
	addiw t0, t0, -22
	slli t0, t0, 32
	lui t1, 801093
	addiw t1, t1, -495
	add t0, t0, t1
	sd t0, 896(s5)
	lui t0, 746786
	addiw t0, t0, 571
	slli t0, t0, 32
	lui t1, 908793
	addiw t1, t1, 236
	add t0, t0, t1
	sd t0, 904(s5)
	lui t0, 834877
	addiw t0, t0, -185
	slli t0, t0, 32
	lui t1, 1036628
	addiw t1, t1, -1479
	add t0, t0, t1
	sd t0, 912(s5)
	lui t0, 908358
	addiw t0, t0, 487
	slli t0, t0, 32
	lui t1, 439894
	addiw t1, t1, -1586
	add t0, t0, t1
	sd t0, 920(s5)
	lui t0, 960821
	addiw t0, t0, -1093
	slli t0, t0, 32
	lui t1, 990293
	addiw t1, t1, -337
	add t0, t0, t1
	sd t0, 928(s5)
	lui t0, 992510
	addiw t0, t0, 1281
	slli t0, t0, 32
	lui t1, 359039
	addiw t1, t1, -44
	add t0, t0, t1
	sd t0, 936(s5)
	lui t0, 73110
	addiw t0, t0, 1944
	slli t0, t0, 32
	lui t1, 533556
	addiw t1, t1, -447
	add t0, t0, t1
	sd t0, 944(s5)
	lui t0, 268851
	addiw t0, t0, -1358
	slli t0, t0, 32
	lui t1, 266160
	addiw t1, t1, 662
	add t0, t0, t1
	sd t0, 952(s5)
	lui t0, 264655
	addiw t0, t0, 963
	slli t0, t0, 32
	lui t1, 524821
	addiw t1, t1, -1404
	add t0, t0, t1
	sd t0, 960(s5)
	lui t0, 9641
	addiw t0, t0, 1712
	slli t0, t0, 32
	lui t1, 338185
	addiw t1, t1, 1995
	add t0, t0, t1
	sd t0, 968(s5)
	lui t0, 87755
	addiw t0, t0, 1094
	slli t0, t0, 32
	lui t1, 58283
	addiw t1, t1, 336
	add t0, t0, t1
	sd t0, 976(s5)
	lui t0, 56066
	addiw t0, t0, -1282
	slli t0, t0, 32
	lui t1, 689537
	addiw t1, t1, 43
	add t0, t0, t1
	sd t0, 984(s5)
	lui t0, 975466
	addiw t0, t0, -1944
	slli t0, t0, 32
	lui t1, 515020
	addiw t1, t1, 445
	add t0, t0, t1
	sd t0, 992(s5)
	lui t0, 779725
	addiw t0, t0, 1358
	slli t0, t0, 32
	lui t1, 782416
	addiw t1, t1, -663
	add t0, t0, t1
	sd t0, 1000(s5)
	lui t0, 783921
	addiw t0, t0, -963
	slli t0, t0, 32
	lui t1, 523755
	addiw t1, t1, 1403
	add t0, t0, t1
	sd t0, 1008(s5)
	lui t0, 1038935
	addiw t0, t0, -1712
	slli t0, t0, 32
	lui t1, 710391
	addiw t1, t1, -1996
	add t0, t0, t1
	sd t0, 1016(s5)
	addi a7, a6, 0
	ld t0, 928(s5)
	ld t1, 976(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 928(s5)
	ld t0, 936(s5)
	ld t1, 984(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 936(s5)
	ld t0, 944(s5)
	ld t1, 992(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 944(s5)
	ld t0, 952(s5)
	ld t1, 1000(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 952(s5)
	ld t0, 960(s5)
	ld t1, 1008(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 960(s5)
	ld t0, 968(s5)
	ld t1, 1016(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 968(s5)
	or a7, a5, a6
	ld t0, 736(s5)
	ld t1, 880(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 736(s5)
	ld t0, 744(s5)
	ld t1, 888(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 744(s5)
	ld t0, 752(s5)
	ld t1, 896(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 752(s5)
	ld t0, 760(s5)
	ld t1, 904(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 760(s5)
	ld t0, 768(s5)
	ld t1, 912(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 768(s5)
	ld t0, 776(s5)
	ld t1, 920(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 776(s5)
	ld t0, 784(s5)
	ld t1, 928(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 784(s5)
	ld t0, 792(s5)
	ld t1, 936(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 792(s5)
	ld t0, 800(s5)
	ld t1, 944(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 800(s5)
	ld t0, 808(s5)
	ld t1, 952(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 808(s5)
	ld t0, 816(s5)
	ld t1, 960(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 816(s5)
	ld t0, 824(s5)
	ld t1, 968(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 824(s5)
	ld t0, 832(s5)
	ld t1, 304(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 832(s5)
	ld t0, 840(s5)
	ld t1, 312(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 840(s5)
	ld t0, 848(s5)
	ld t1, 320(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 848(s5)
	ld t0, 856(s5)
	ld t1, 328(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 856(s5)
	ld t0, 864(s5)
	ld t1, 336(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 864(s5)
	ld t0, 872(s5)
	ld t1, 344(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 872(s5)
	addi ra, s5, 2047
	ld ra, 193(ra)
	addi s4, s5, 2047
	ld s4, 201(s4)
	addi s1, s5, 2047
	ld s1, 185(s1)
	addi s5, s5, 2047
	ld s5, 177(s5)
	ret
	.p2align 6
	.option pop
