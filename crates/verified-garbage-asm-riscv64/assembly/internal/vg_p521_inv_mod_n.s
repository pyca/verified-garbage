// The functions of `src/internal/vg_p521_inv_mod_n.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_inv_mod_n:
	.option push
	.option arch, +m, +c
	addi s0, s0, 2047
	sd ra, 1257(s0)
	addi s0, s0, -2047
	lui t0, 1030144
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1353(s0)
	addi s0, s0, -2047
	lui t0, 166437
	addiw t0, t0, -2012
	slli t0, t0, 32
	lui t1, 461686
	addiw t1, t1, 973
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1361(s0)
	addi s0, s0, -2047
	lui t0, 97826
	addiw t0, t0, 1307
	slli t0, t0, 32
	lui t1, 146355
	addiw t1, t1, 476
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1369(s0)
	addi s0, s0, -2047
	lui t0, 828418
	addiw t0, t0, -1537
	slli t0, t0, 32
	lui t1, 374856
	addiw t1, t1, -1235
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1377(s0)
	addi s0, s0, -2047
	lui t0, 11636
	addiw t0, t0, -836
	slli t0, t0, 32
	lui t1, 254471
	addiw t1, t1, -1996
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1385(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1393(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1401(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1409(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1417(s0)
	addi s0, s0, -2047
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1265
	addi a2, zero, 1504
	addi a3, zero, 2047
	addi a3, a3, 1353
	call {vg_p521_mul_mod_n}
	addi ra, s0, 2047
	ld ra, 1257(ra)
	addi a0, s7, 0
	addi a1, s8, 0
	addi a2, s9, 0
	addi a3, s10, 0
	addi a6, s11, 0
	lui t0, 767739
	addiw t0, t0, 1823
	slli t0, t0, 32
	lui t1, 594822
	addiw t1, t1, 1033
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1969(s0)
	addi s0, s0, -2047
	lui t0, 244573
	addiw t0, t0, -1607
	slli t0, t0, 32
	lui t1, 563652
	addiw t1, t1, 1966
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1977(s0)
	addi s0, s0, -2047
	lui t0, 523456
	addiw t0, t0, 329
	slli t0, t0, 32
	lui t1, 1011866
	addiw t1, t1, 1488
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1985(s0)
	addi s0, s0, -2047
	lui t0, 333928
	addiw t0, t0, 1924
	slli t0, t0, 32
	lui t1, 783097
	addiw t1, t1, 1643
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1993(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -6
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 2001(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 2009(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 2017(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 2025(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 511
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 2033(s0)
	addi s0, s0, -2047
	addi s11, s0, 2047
	addi s11, s11, 1009
	addi s9, zero, 9
	addi s10, zero, 88
	addi s8, zero, 18
	sd ra, 248(s11)
	call {vg_rsa_inverse_divsteps}
	ld ra, 248(s11)
	addi s0, s11, -2048
	addi s0, s0, -1008
	addi s7, a0, 0
	addi s8, a1, 0
	addi s9, a2, 0
	addi s10, a3, 0
	addi s11, a6, 0
	lui t0, 448110
	addiw t0, t0, -1288
	slli t0, t0, 32
	lui t1, 193418
	addiw t1, t1, -471
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1353(s0)
	addi s0, s0, -2047
	lui t0, 523396
	addiw t0, t0, -1945
	slli t0, t0, 32
	lui t1, 157324
	addiw t1, t1, 313
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1361(s0)
	addi s0, s0, -2047
	lui t0, 852954
	addiw t0, t0, 1392
	slli t0, t0, 32
	lui t1, 329921
	addiw t1, t1, -435
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1369(s0)
	addi s0, s0, -2047
	lui t0, 268759
	addiw t0, t0, 1893
	slli t0, t0, 32
	lui t1, 980400
	addiw t1, t1, -1942
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1377(s0)
	addi s0, s0, -2047
	lui t0, 475277
	addiw t0, t0, 891
	slli t0, t0, 32
	lui t1, 988451
	addiw t1, t1, -1588
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1385(s0)
	addi s0, s0, -2047
	lui t0, 611536
	addiw t0, t0, 862
	slli t0, t0, 32
	lui t1, 468377
	addiw t1, t1, 10
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1393(s0)
	addi s0, s0, -2047
	lui t0, 973170
	addiw t0, t0, -809
	slli t0, t0, 32
	lui t1, 155006
	addiw t1, t1, -702
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1401(s0)
	addi s0, s0, -2047
	lui t0, 843565
	addiw t0, t0, -558
	slli t0, t0, 32
	lui t1, 193550
	addiw t1, t1, -1387
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1409(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 30
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1417(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1441(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1449(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1457(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1465(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1473(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1481(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1489(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1497(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1505(s0)
	addi s0, s0, -2047
	addi t3, zero, 0
	addi t4, s0, 2047
	ld t4, 1265(t4)
	or t3, t3, t4
	addi t4, s0, 2047
	ld t4, 1273(t4)
	or t3, t3, t4
	addi t4, s0, 2047
	ld t4, 1281(t4)
	or t3, t3, t4
	addi t4, s0, 2047
	ld t4, 1289(t4)
	or t3, t3, t4
	addi t4, s0, 2047
	ld t4, 1297(t4)
	or t3, t3, t4
	addi t4, s0, 2047
	ld t4, 1305(t4)
	or t3, t3, t4
	addi t4, s0, 2047
	ld t4, 1313(t4)
	or t3, t3, t4
	addi t4, s0, 2047
	ld t4, 1321(t4)
	or t3, t3, t4
	addi t4, s0, 2047
	ld t4, 1329(t4)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	addi t0, s0, 2047
	ld t0, 1353(t0)
	addi t1, s0, 2047
	ld t1, 1441(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1353(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 1361(t0)
	addi t1, s0, 2047
	ld t1, 1449(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1361(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 1369(t0)
	addi t1, s0, 2047
	ld t1, 1457(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1369(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 1377(t0)
	addi t1, s0, 2047
	ld t1, 1465(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1377(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 1385(t0)
	addi t1, s0, 2047
	ld t1, 1473(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1385(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 1393(t0)
	addi t1, s0, 2047
	ld t1, 1481(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1393(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 1401(t0)
	addi t1, s0, 2047
	ld t1, 1489(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1401(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 1409(t0)
	addi t1, s0, 2047
	ld t1, 1497(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1409(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 1417(t0)
	addi t1, s0, 2047
	ld t1, 1505(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1417(s0)
	addi s0, s0, -2047
	addi s0, s0, 2047
	sd ra, 1257(s0)
	addi s0, s0, -2047
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 105
	addi a2, zero, 2047
	addi a2, a2, 1793
	addi a3, zero, 2047
	addi a3, a3, 1353
	call {vg_p521_mul_mod_n}
	addi ra, s0, 2047
	ld ra, 1257(ra)
	ret
	.p2align 6
	.option pop
