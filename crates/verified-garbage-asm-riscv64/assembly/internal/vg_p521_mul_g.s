// The functions of `src/internal/vg_p521_mul_g.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul_g:
	.option push
	.option arch, +m, +c
	lla t0, {VG_P521_HCOMB}
	addi a0, a0, 2047
	sd s5, 1257(a0)
	addi a0, a0, -2047
	addi a0, a0, 2047
	sd s1, 1265(a0)
	addi a0, a0, -2047
	addi a0, a0, 2047
	sd ra, 1273(a0)
	addi a0, a0, -2047
	addi a0, a0, 2047
	sd s4, 1281(a0)
	addi a0, a0, -2047
	addi s5, a0, 0
	addi s4, t0, 0
	lui t0, 664706
	addiw t0, t0, 1137
	slli t0, t0, 32
	lui t1, 751165
	addiw t1, t1, -517
	add t0, t0, t1
	sd t0, 1288(s5)
	lui t0, 926290
	addiw t0, t0, -1244
	slli t0, t0, 32
	lui t1, 766750
	addiw t1, t1, -984
	add t0, t0, t1
	sd t0, 1296(s5)
	lui t0, 262560
	addiw t0, t0, -164
	slli t0, t0, 32
	lui t1, 542643
	addiw t1, t1, -745
	add t0, t0, t1
	sd t0, 1304(s5)
	lui t0, 881612
	addiw t0, t0, -962
	slli t0, t0, 32
	lui t1, 132739
	addiw t1, t1, 1226
	add t0, t0, t1
	sd t0, 1312(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 2
	add t0, t0, t1
	sd t0, 1320(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 1328(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 1336(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 1344(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 128
	addiw t1, t1, -256
	add t0, t0, t1
	sd t0, 1352(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 1360(s5)
	addi t3, zero, 0
	addi t0, s5, 2047
	ld t0, 249(t0)
	ld t1, 1288(s5)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s5, s5, 2047
	sd t0, 1329(s5)
	addi s5, s5, -2047
	addi t0, s5, 2047
	ld t0, 257(t0)
	ld t1, 1296(s5)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s5, s5, 2047
	sd t0, 1337(s5)
	addi s5, s5, -2047
	addi t0, s5, 2047
	ld t0, 265(t0)
	ld t1, 1304(s5)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s5, s5, 2047
	sd t0, 1345(s5)
	addi s5, s5, -2047
	addi t0, s5, 2047
	ld t0, 273(t0)
	ld t1, 1312(s5)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s5, s5, 2047
	sd t0, 1353(s5)
	addi s5, s5, -2047
	addi t0, s5, 2047
	ld t0, 281(t0)
	ld t1, 1320(s5)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s5, s5, 2047
	sd t0, 1361(s5)
	addi s5, s5, -2047
	addi t0, s5, 2047
	ld t0, 289(t0)
	ld t1, 1328(s5)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s5, s5, 2047
	sd t0, 1369(s5)
	addi s5, s5, -2047
	addi t0, s5, 2047
	ld t0, 297(t0)
	ld t1, 1336(s5)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s5, s5, 2047
	sd t0, 1377(s5)
	addi s5, s5, -2047
	addi t0, s5, 2047
	ld t0, 305(t0)
	ld t1, 1344(s5)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s5, s5, 2047
	sd t0, 1385(s5)
	addi s5, s5, -2047
	addi t0, s5, 2047
	ld t0, 313(t0)
	ld t1, 1352(s5)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s5, s5, 2047
	sd t0, 1393(s5)
	addi s5, s5, -2047
	addi t0, zero, 0
	ld t1, 1360(s5)
	add t0, t0, t1
	sltu t2, t0, t1
	add t0, t0, t3
	sltu t4, t0, t3
	or t3, t2, t4
	addi s5, s5, 2047
	sd t0, 1401(s5)
	addi s5, s5, -2047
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
	addi a2, zero, 2047
	addi a2, a2, 897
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
	addi s1, zero, 76
20:
	addi s1, s1, -1
	addi t1, zero, 0
	addi t0, zero, 19
	sltu t2, s1, t0
	xori t2, t2, 1
	add t1, t1, t2
	addi t0, zero, 38
	sltu t2, s1, t0
	xori t2, t2, 1
	add t1, t1, t2
	addi t0, zero, 57
	sltu t2, s1, t0
	xori t2, t2, 1
	add t1, t1, t2
	addi t0, zero, 19
	mul t2, t1, t0
	sub t5, s1, t2
	addi t2, zero, 18
	sub t5, t2, t5
	addi t2, zero, 28
	mul t0, t5, t2
	add t0, t0, t1
	srli t1, t0, 6
	slli t1, t1, 3
	add t1, t1, s5
	addi t2, t1, 2047
	ld t2, 1329(t2)
	addi t3, t1, 2047
	ld t3, 1337(t3)
	srl t2, t2, t0
	xori t4, t0, 63
	slli t3, t3, 1
	sll t3, t3, t4
	or t6, t2, t3
	addi t2, zero, 0
	srli t1, t6, 20
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 16
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 12
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 8
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 4
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t1, t6, 0
	andi t1, t1, 1
	add t2, t2, t2
	add t2, t2, t1
	srli t3, t6, 24
	andi t3, t3, 1
	addi t3, t3, -1
	addi s5, s5, 2047
	sd t3, 1409(s5)
	addi s5, s5, -2047
	srli t4, t3, 58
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
	slli a6, t2, 58
	srai a6, a6, 63
	addi t1, zero, 0
	addi t0, zero, 19
	sltu t2, s1, t0
	xori t2, t2, 1
	add t1, t1, t2
	addi t0, zero, 38
	sltu t2, s1, t0
	xori t2, t2, 1
	add t1, t1, t2
	addi t0, zero, 57
	sltu t2, s1, t0
	xori t2, t2, 1
	add t1, t1, t2
	addi t0, zero, 19
	mul t2, t1, t0
	sub t5, s1, t2
	addi t2, zero, 18
	sub t5, t2, t5
	addi t2, zero, 28
	mul t0, t5, t2
	add t0, t0, t1
	addi t2, zero, 18
	xor t2, t5, t2
	addi t3, zero, 1
	sltu t2, t2, t3
	mul t2, t2, t1
	add t5, t5, t2
	slli t0, t5, 13
	slli t1, t5, 10
	add t0, t0, t1
	add a0, s4, t0
	addi a7, a0, 0
	addi a0, s5, 1288
21:
	ld t0, 0(a7)
	ld t1, 144(a7)
	xor t1, t1, t0
	and t1, t1, a1
	xor t0, t0, t1
	ld t1, 288(a7)
	ld t2, 432(a7)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a2
	xor t0, t0, t1
	ld t1, 576(a7)
	ld t2, 720(a7)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 864(a7)
	ld t3, 1008(a7)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a3
	xor t0, t0, t1
	addi a7, a7, 1152
	ld t1, 0(a7)
	ld t2, 144(a7)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 288(a7)
	ld t3, 432(a7)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 576(a7)
	ld t3, 720(a7)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 864(a7)
	ld t4, 1008(a7)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi a7, a7, 1152
	xor t1, t1, t0
	and t1, t1, a4
	xor t0, t0, t1
	ld t1, 0(a7)
	ld t2, 144(a7)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 288(a7)
	ld t3, 432(a7)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 576(a7)
	ld t3, 720(a7)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 864(a7)
	ld t4, 1008(a7)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi a7, a7, 1152
	ld t2, 0(a7)
	ld t3, 144(a7)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 288(a7)
	ld t4, 432(a7)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	ld t3, 576(a7)
	ld t4, 720(a7)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	ld t4, 864(a7)
	ld t5, 1008(a7)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	addi a7, a7, 1152
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a5
	xor t0, t0, t1
	ld t1, 0(a7)
	ld t2, 144(a7)
	xor t2, t2, t1
	and t2, t2, a1
	xor t1, t1, t2
	ld t2, 288(a7)
	ld t3, 432(a7)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a2
	xor t1, t1, t2
	ld t2, 576(a7)
	ld t3, 720(a7)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 864(a7)
	ld t4, 1008(a7)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	addi a7, a7, 1152
	ld t2, 0(a7)
	ld t3, 144(a7)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 288(a7)
	ld t4, 432(a7)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	ld t3, 576(a7)
	ld t4, 720(a7)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	ld t4, 864(a7)
	ld t5, 1008(a7)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	addi a7, a7, 1152
	xor t2, t2, t1
	and t2, t2, a4
	xor t1, t1, t2
	ld t2, 0(a7)
	ld t3, 144(a7)
	xor t3, t3, t2
	and t3, t3, a1
	xor t2, t2, t3
	ld t3, 288(a7)
	ld t4, 432(a7)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a2
	xor t2, t2, t3
	ld t3, 576(a7)
	ld t4, 720(a7)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	ld t4, 864(a7)
	ld t5, 1008(a7)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	xor t3, t3, t2
	and t3, t3, a3
	xor t2, t2, t3
	addi a7, a7, 1152
	ld t3, 0(a7)
	ld t4, 144(a7)
	xor t4, t4, t3
	and t4, t4, a1
	xor t3, t3, t4
	ld t4, 288(a7)
	ld t5, 432(a7)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a2
	xor t3, t3, t4
	ld t4, 576(a7)
	ld t5, 720(a7)
	xor t5, t5, t4
	and t5, t5, a1
	xor t4, t4, t5
	ld t5, 864(a7)
	ld t6, 1008(a7)
	xor t6, t6, t5
	and t6, t6, a1
	xor t5, t5, t6
	xor t5, t5, t4
	and t5, t5, a2
	xor t4, t4, t5
	xor t4, t4, t3
	and t4, t4, a3
	xor t3, t3, t4
	addi a7, a7, 1152
	xor t3, t3, t2
	and t3, t3, a4
	xor t2, t2, t3
	xor t2, t2, t1
	and t2, t2, a5
	xor t1, t1, t2
	xor t1, t1, t0
	and t1, t1, a6
	xor t0, t0, t1
	sd t0, 0(a0)
	addi a0, a0, 8
	addi t2, zero, -1151
	slli t2, t2, 3
	add a7, a7, t2
	addi t1, s5, 1432
	bne a0, t1, 21b
	addi a0, s5, 0
	addi a1, zero, 1288
	addi a2, zero, 1288
	addi a3, zero, 0
	call {vg_p521u_unpack_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1288
	addi a2, zero, 1288
	addi a3, zero, 2047
	addi a3, a3, 1761
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 0
	call {vg_p521u_unpack_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 2047
	addi a3, a3, 1761
	call {vg_p521u_mul_mod_p}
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
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 105
	addi a2, zero, 280
	addi a3, zero, 1360
	call {vg_p521u_sub_mod_p}
	addi a7, s5, 2047
	ld a7, 1409(a7)
	ld t0, 1360(s5)
	addi t1, s5, 2047
	ld t1, 105(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1360(s5)
	ld t0, 1368(s5)
	addi t1, s5, 2047
	ld t1, 113(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1368(s5)
	ld t0, 1376(s5)
	addi t1, s5, 2047
	ld t1, 121(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1376(s5)
	ld t0, 1384(s5)
	addi t1, s5, 2047
	ld t1, 129(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1384(s5)
	ld t0, 1392(s5)
	addi t1, s5, 2047
	ld t1, 137(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1392(s5)
	ld t0, 1400(s5)
	addi t1, s5, 2047
	ld t1, 145(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1400(s5)
	ld t0, 1408(s5)
	addi t1, s5, 2047
	ld t1, 153(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1408(s5)
	ld t0, 1416(s5)
	addi t1, s5, 2047
	ld t1, 161(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1416(s5)
	ld t0, 1424(s5)
	addi t1, s5, 2047
	ld t1, 169(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1424(s5)
	addi t1, zero, 0
	addi t0, zero, 19
	sltu t2, s1, t0
	xori t2, t2, 1
	add t1, t1, t2
	addi t0, zero, 38
	sltu t2, s1, t0
	xori t2, t2, 1
	add t1, t1, t2
	addi t0, zero, 57
	sltu t2, s1, t0
	xori t2, t2, 1
	add t1, t1, t2
	addi t0, zero, 19
	mul t2, t1, t0
	sub t5, s1, t2
	addi t2, zero, 18
	sub t5, t2, t5
	addi t2, zero, 28
	mul t0, t5, t2
	add t0, t0, t1
	addi t0, zero, 18
	beq t5, t0, 22f
	addi t0, zero, 75
	beq s1, t0, 24f
	addi t0, zero, 0
	beq t5, t0, 26f
	j 27f
26:
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 2047
	addi a2, a2, 1977
	addi a3, zero, 2047
	addi a3, a3, 1977
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 2047
	addi a2, a2, 1905
	addi a3, zero, 2047
	addi a3, a3, 1905
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 2047
	addi a2, a2, 1833
	addi a3, zero, 1792
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 2047
	addi a2, a2, 1833
	addi a3, zero, 1720
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1833
	addi a2, zero, 2047
	addi a2, a2, 1833
	addi a3, zero, 1720
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1936
	addi a3, zero, 2047
	addi a3, a3, 1833
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1833
	addi a2, zero, 1936
	addi a3, zero, 1936
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 2047
	addi a2, a2, 1833
	addi a3, zero, 1936
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1864
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1977
	addi a2, zero, 2047
	addi a2, a2, 1905
	addi a3, zero, 2047
	addi a3, a3, 1977
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1977
	addi a2, zero, 2047
	addi a2, a2, 1977
	addi a3, zero, 2047
	addi a3, a3, 1977
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1833
	addi a2, zero, 1936
	addi a3, zero, 1936
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1833
	addi a2, zero, 2047
	addi a2, a2, 1833
	addi a3, zero, 1864
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1833
	addi a2, zero, 2047
	addi a2, a2, 1833
	addi a3, zero, 1864
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1905
	addi a2, zero, 1864
	addi a3, zero, 2047
	addi a3, a3, 1833
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1905
	addi a2, zero, 1936
	addi a3, zero, 2047
	addi a3, a3, 1905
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
	addi a1, zero, 2047
	addi a1, a1, 1905
	addi a2, zero, 2047
	addi a2, a2, 1905
	addi a3, zero, 1792
	call {vg_p521u_sub_mod_p}
27:
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 2047
	addi a2, a2, 1977
	addi a3, zero, 2047
	addi a3, a3, 1977
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1288
	addi a3, zero, 1720
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 2047
	addi a2, a2, 1977
	addi a3, zero, 1720
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1360
	addi a3, zero, 1864
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 2047
	addi a3, a3, 1833
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1864
	addi a3, zero, 2047
	addi a3, a3, 1905
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 1792
	addi a3, zero, 1936
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 2047
	addi a2, a2, 1833
	addi a3, zero, 1936
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1833
	addi a2, zero, 1864
	addi a3, zero, 1864
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1833
	addi a2, zero, 2047
	addi a2, a2, 1833
	addi a3, zero, 2008
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 33
	addi a2, zero, 1936
	addi a3, zero, 1936
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1833
	addi a2, zero, 2047
	addi a2, a2, 1833
	addi a3, zero, 2047
	addi a3, a3, 33
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1936
	addi a3, zero, 2047
	addi a3, a3, 1833
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1864
	addi a3, zero, 1936
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 2047
	addi a2, a2, 1905
	addi a3, zero, 2008
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1905
	addi a2, zero, 1936
	addi a3, zero, 2008
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1977
	addi a2, zero, 2047
	addi a2, a2, 1977
	addi a3, zero, 1792
	call {vg_p521u_mul_mod_p}
	j 25f
24:
	ld t0, 1288(s5)
	addi s5, s5, 2047
	sd t0, 1833(s5)
	addi s5, s5, -2047
	ld t0, 1296(s5)
	addi s5, s5, 2047
	sd t0, 1841(s5)
	addi s5, s5, -2047
	ld t0, 1304(s5)
	addi s5, s5, 2047
	sd t0, 1849(s5)
	addi s5, s5, -2047
	ld t0, 1312(s5)
	addi s5, s5, 2047
	sd t0, 1857(s5)
	addi s5, s5, -2047
	ld t0, 1320(s5)
	addi s5, s5, 2047
	sd t0, 1865(s5)
	addi s5, s5, -2047
	ld t0, 1328(s5)
	addi s5, s5, 2047
	sd t0, 1873(s5)
	addi s5, s5, -2047
	ld t0, 1336(s5)
	addi s5, s5, 2047
	sd t0, 1881(s5)
	addi s5, s5, -2047
	ld t0, 1344(s5)
	addi s5, s5, 2047
	sd t0, 1889(s5)
	addi s5, s5, -2047
	ld t0, 1352(s5)
	addi s5, s5, 2047
	sd t0, 1897(s5)
	addi s5, s5, -2047
	ld t0, 1360(s5)
	addi s5, s5, 2047
	sd t0, 1905(s5)
	addi s5, s5, -2047
	ld t0, 1368(s5)
	addi s5, s5, 2047
	sd t0, 1913(s5)
	addi s5, s5, -2047
	ld t0, 1376(s5)
	addi s5, s5, 2047
	sd t0, 1921(s5)
	addi s5, s5, -2047
	ld t0, 1384(s5)
	addi s5, s5, 2047
	sd t0, 1929(s5)
	addi s5, s5, -2047
	ld t0, 1392(s5)
	addi s5, s5, 2047
	sd t0, 1937(s5)
	addi s5, s5, -2047
	ld t0, 1400(s5)
	addi s5, s5, 2047
	sd t0, 1945(s5)
	addi s5, s5, -2047
	ld t0, 1408(s5)
	addi s5, s5, 2047
	sd t0, 1953(s5)
	addi s5, s5, -2047
	ld t0, 1416(s5)
	addi s5, s5, 2047
	sd t0, 1961(s5)
	addi s5, s5, -2047
	ld t0, 1424(s5)
	addi s5, s5, 2047
	sd t0, 1969(s5)
	addi s5, s5, -2047
	ld t0, 1432(s5)
	addi s5, s5, 2047
	sd t0, 1977(s5)
	addi s5, s5, -2047
	ld t0, 1440(s5)
	addi s5, s5, 2047
	sd t0, 1985(s5)
	addi s5, s5, -2047
	ld t0, 1448(s5)
	addi s5, s5, 2047
	sd t0, 1993(s5)
	addi s5, s5, -2047
	ld t0, 1456(s5)
	addi s5, s5, 2047
	sd t0, 2001(s5)
	addi s5, s5, -2047
	ld t0, 1464(s5)
	addi s5, s5, 2047
	sd t0, 2009(s5)
	addi s5, s5, -2047
	ld t0, 1472(s5)
	addi s5, s5, 2047
	sd t0, 2017(s5)
	addi s5, s5, -2047
	ld t0, 1480(s5)
	addi s5, s5, 2047
	sd t0, 2025(s5)
	addi s5, s5, -2047
	ld t0, 1488(s5)
	addi s5, s5, 2047
	sd t0, 2033(s5)
	addi s5, s5, -2047
	ld t0, 1496(s5)
	addi s5, s5, 2047
	sd t0, 2041(s5)
	addi s5, s5, -2047
25:
	j 23f
22:
	addi t0, zero, 57
	beq s1, t0, 28f
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 1648
	addi a3, zero, 1648
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1288
	addi a3, zero, 1720
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1648
	addi a3, zero, 1720
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1360
	addi a3, zero, 1864
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1504
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1864
	addi a3, zero, 1576
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1792
	addi a3, zero, 1792
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 1792
	addi a3, zero, 1936
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1504
	addi a3, zero, 1936
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1864
	addi a3, zero, 1864
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1504
	addi a3, zero, 2008
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 33
	addi a2, zero, 1936
	addi a3, zero, 1936
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1504
	addi a3, zero, 2047
	addi a3, a3, 33
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1936
	addi a3, zero, 1504
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 1864
	addi a3, zero, 1936
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 1576
	addi a3, zero, 2008
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1576
	addi a2, zero, 1936
	addi a3, zero, 2008
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 1648
	addi a3, zero, 1792
	call {vg_p521u_mul_mod_p}
	j 29f
28:
	ld t0, 1288(s5)
	sd t0, 1504(s5)
	ld t0, 1296(s5)
	sd t0, 1512(s5)
	ld t0, 1304(s5)
	sd t0, 1520(s5)
	ld t0, 1312(s5)
	sd t0, 1528(s5)
	ld t0, 1320(s5)
	sd t0, 1536(s5)
	ld t0, 1328(s5)
	sd t0, 1544(s5)
	ld t0, 1336(s5)
	sd t0, 1552(s5)
	ld t0, 1344(s5)
	sd t0, 1560(s5)
	ld t0, 1352(s5)
	sd t0, 1568(s5)
	ld t0, 1360(s5)
	sd t0, 1576(s5)
	ld t0, 1368(s5)
	sd t0, 1584(s5)
	ld t0, 1376(s5)
	sd t0, 1592(s5)
	ld t0, 1384(s5)
	sd t0, 1600(s5)
	ld t0, 1392(s5)
	sd t0, 1608(s5)
	ld t0, 1400(s5)
	sd t0, 1616(s5)
	ld t0, 1408(s5)
	sd t0, 1624(s5)
	ld t0, 1416(s5)
	sd t0, 1632(s5)
	ld t0, 1424(s5)
	sd t0, 1640(s5)
	ld t0, 1432(s5)
	sd t0, 1648(s5)
	ld t0, 1440(s5)
	sd t0, 1656(s5)
	ld t0, 1448(s5)
	sd t0, 1664(s5)
	ld t0, 1456(s5)
	sd t0, 1672(s5)
	ld t0, 1464(s5)
	sd t0, 1680(s5)
	ld t0, 1472(s5)
	sd t0, 1688(s5)
	ld t0, 1480(s5)
	sd t0, 1696(s5)
	ld t0, 1488(s5)
	sd t0, 1704(s5)
	ld t0, 1496(s5)
	sd t0, 1712(s5)
29:
23:
	bnez s1, 20b
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1833
	addi a2, zero, 2047
	addi a2, a2, 1833
	addi a3, zero, 2047
	addi a3, a3, 1977
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 2047
	addi a2, a2, 1977
	addi a3, zero, 2047
	addi a3, a3, 1977
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1977
	addi a2, zero, 1720
	addi a3, zero, 2047
	addi a3, a3, 1977
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 1905
	addi a2, zero, 2047
	addi a2, a2, 1905
	addi a3, zero, 280
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1504
	addi a2, zero, 1504
	addi a3, zero, 1648
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 1648
	addi a3, zero, 1648
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 1720
	addi a3, zero, 1648
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1576
	addi a2, zero, 1576
	addi a3, zero, 280
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 2047
	addi a2, a2, 1833
	addi a3, zero, 1504
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 2047
	addi a2, a2, 1905
	addi a3, zero, 1576
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 2047
	addi a2, a2, 1977
	addi a3, zero, 1648
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1936
	addi a2, zero, 2047
	addi a2, a2, 1833
	addi a3, zero, 2047
	addi a3, a3, 1905
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 1504
	addi a3, zero, 1576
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
	addi a2, zero, 2047
	addi a2, a2, 1905
	addi a3, zero, 2047
	addi a3, a3, 1977
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1576
	addi a3, zero, 1648
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 2008
	addi a3, zero, 1072
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1792
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 2008
	addi a2, zero, 2008
	addi a3, zero, 1072
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 2047
	addi a2, a2, 1833
	addi a3, zero, 2047
	addi a3, a3, 1977
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1504
	addi a3, zero, 1648
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1072
	addi a3, zero, 1144
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1720
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1072
	addi a3, zero, 1144
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 2047
	addi a2, a2, 1617
	addi a3, zero, 1864
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1144
	addi a3, zero, 1216
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1072
	addi a3, zero, 1072
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1072
	addi a3, zero, 1216
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1792
	addi a3, zero, 1072
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1792
	addi a3, zero, 1072
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 2047
	addi a2, a2, 1617
	addi a3, zero, 1144
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1864
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1792
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1864
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1720
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1144
	addi a3, zero, 1144
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1792
	addi a3, zero, 1144
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1720
	addi a3, zero, 1720
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 1792
	addi a3, zero, 1720
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1720
	addi a2, zero, 1720
	addi a3, zero, 1864
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 2008
	addi a3, zero, 1144
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1864
	addi a2, zero, 1720
	addi a3, zero, 1144
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1072
	addi a3, zero, 1216
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1864
	call {vg_p521u_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1936
	addi a3, zero, 1072
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1072
	addi a3, zero, 1792
	call {vg_p521u_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 2008
	addi a3, zero, 1216
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1936
	addi a3, zero, 1720
	call {vg_p521u_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1216
	addi a3, zero, 1792
	call {vg_p521u_add_mod_p}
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
	addi s4, s5, 2047
	ld s4, 1281(s4)
	addi s1, s5, 2047
	ld s1, 1265(s1)
	addi s5, s5, 2047
	ld s5, 1257(s5)
	ret
	.p2align 6
	.option pop
