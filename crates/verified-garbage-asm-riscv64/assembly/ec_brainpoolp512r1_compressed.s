// The functions of `src/ec_brainpoolp512r1_compressed.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp512r1_compress_public_key:
	.option push
	.option arch, +m, +c
	sd s0, 0(a2)
	sd s1, 8(a2)
	sd s2, 16(a2)
	sd ra, 24(a2)
	sd s3, 32(a2)
	addi s0, a2, 0
	addi s3, a2, 0
	addi s2, a0, 0
	addi a4, a1, 1
	addi a3, s0, 2047
	addi a3, a3, 129
	call {vg_ec_load_be64}
	addi a4, a1, 65
	addi a3, s0, 2047
	addi a3, a3, 321
	call {vg_ec_load_be64}
	lbu t0, 0(a1)
	xori t0, t0, 4
	addi t0, t0, -1
	srli t0, t0, 63
	addi t1, zero, 0
	sub a7, t1, t0
	addi s0, s0, 2047
	sd a7, 833(s0)
	addi s0, s0, -2047
	call {vg_brainpoolp512r1_consts}
	addi a0, s0, 0
	call {vg_brainpoolp512r1_check_point}
	addi s0, s3, 0
	addi a7, s0, 2047
	ld a7, 833(a7)
	addi t0, s0, 2047
	ld t0, 321(t0)
	andi t0, t0, 1
	addi t0, t0, 2
	and t0, t0, a7
	sb t0, 0(s2)
	addi a4, s2, 1
	addi a3, s0, 2047
	addi a3, a3, 129
	call {vg_ec_store_be64}
	addi a0, s0, 2047
	ld a0, 833(a0)
	andi a0, a0, 1
	ld ra, 24(s0)
	ld s2, 16(s0)
	ld s1, 8(s0)
	ld s3, 32(s0)
	ld s0, 0(s0)
	addi t0, zero, 0
	addiw a0, a0, 0
	addi a1, zero, 0
	addi a2, zero, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	addi a7, zero, 0
	addi t0, zero, 0
	addi t1, zero, 0
	addi t2, zero, 0
	addi t3, zero, 0
	addi t4, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	ret
	.p2align 6
	.option pop

vg_ec_brainpoolp512r1_decompress_public_key:
	.option push
	.option arch, +m, +c
	sd s0, 0(a2)
	sd s1, 8(a2)
	sd s2, 16(a2)
	sd ra, 24(a2)
	sd s3, 32(a2)
	addi s0, a2, 0
	addi s3, a2, 0
	addi s2, a0, 0
	addi a4, a1, 1
	addi a3, s0, 2047
	addi a3, a3, 129
	call {vg_ec_load_be64}
	lbu t0, 0(a1)
	andi t0, t0, 1
	sd t0, 704(s0)
	lbu t0, 0(a1)
	xori t0, t0, 2
	srli t0, t0, 1
	addi t0, t0, -1
	srli t0, t0, 63
	addi t1, zero, 0
	sub a7, t1, t0
	addi s0, s0, 2047
	sd a7, 833(s0)
	addi s0, s0, -2047
	call {vg_brainpoolp512r1_consts}
	lui t0, 303786
	addiw t0, t0, -2026
	slli t0, t0, 32
	lui t1, 614633
	addiw t1, t1, 573
	add t0, t0, t1
	sd t0, 768(s0)
	lui t0, 565768
	addiw t0, t0, -52
	slli t0, t0, 32
	lui t1, 833035
	addiw t1, t1, 417
	add t0, t0, t1
	sd t0, 776(s0)
	lui t0, 703287
	addiw t0, t0, -1973
	slli t0, t0, 32
	lui t1, 760462
	addiw t1, t1, 57
	add t0, t0, t1
	sd t0, 784(s0)
	lui t0, 390454
	addiw t0, t0, 1728
	slli t0, t0, 32
	lui t1, 159514
	addiw t1, t1, -1520
	add t0, t0, t1
	sd t0, 792(s0)
	lui t0, 743822
	addiw t0, t0, 1843
	slli t0, t0, 32
	lui t1, 639180
	addiw t1, t1, 540
	add t0, t0, t1
	sd t0, 800(s0)
	lui t0, 994498
	addiw t0, t0, 877
	slli t0, t0, 32
	lui t1, 970535
	addiw t1, t1, 1155
	add t0, t0, t1
	sd t0, 808(s0)
	lui t0, 851796
	addiw t0, t0, -1620
	slli t0, t0, 32
	lui t1, 577320
	addiw t1, t1, -255
	add t0, t0, t1
	sd t0, 816(s0)
	lui t0, 174966
	addiw t0, t0, 1902
	slli t0, t0, 32
	lui t1, 225191
	addiw t1, t1, 290
	add t0, t0, t1
	sd t0, 824(s0)
	addi t5, zero, 0
	addi t3, s0, 2047
	ld t3, 129(t3)
	ld t4, 64(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t3, s0, 2047
	ld t3, 137(t3)
	ld t4, 72(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t3, s0, 2047
	ld t3, 145(t3)
	ld t4, 80(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t3, s0, 2047
	ld t3, 153(t3)
	ld t4, 88(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t3, s0, 2047
	ld t3, 161(t3)
	ld t4, 96(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t3, s0, 2047
	ld t3, 169(t3)
	ld t4, 104(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t3, s0, 2047
	ld t3, 177(t3)
	ld t4, 112(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t3, s0, 2047
	ld t3, 185(t3)
	ld t4, 120(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t6, zero, 0
	sub a7, t6, t5
	addi t0, s0, 2047
	ld t0, 833(t0)
	and t0, t0, a7
	addi s0, s0, 2047
	sd t0, 833(s0)
	addi s0, s0, -2047
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 193
	addi a2, zero, 2047
	addi a2, a2, 129
	addi a3, zero, 2047
	addi a3, a3, 513
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1536
	addi a2, zero, 2047
	addi a2, a2, 193
	addi a3, zero, 2047
	addi a3, a3, 193
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1536
	addi a2, zero, 1536
	addi a3, zero, 2047
	addi a3, a3, 193
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1600
	addi a2, zero, 448
	addi a3, zero, 2047
	addi a3, a3, 193
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1536
	addi a2, zero, 1536
	addi a3, zero, 1600
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1536
	addi a2, zero, 1536
	addi a3, zero, 2047
	addi a3, a3, 577
	call {vg_brainpoolp512r1_add_mod_p}
	ld t0, 384(s0)
	sd t0, 1920(s0)
	ld t0, 392(s0)
	sd t0, 1928(s0)
	ld t0, 400(s0)
	sd t0, 1936(s0)
	ld t0, 408(s0)
	sd t0, 1944(s0)
	ld t0, 416(s0)
	sd t0, 1952(s0)
	ld t0, 424(s0)
	sd t0, 1960(s0)
	ld t0, 432(s0)
	sd t0, 1968(s0)
	ld t0, 440(s0)
	sd t0, 1976(s0)
	addi s1, zero, 512
20:
	addi s1, s1, -1
	addi a0, s0, 0
	addi a1, zero, 1920
	addi a2, zero, 1920
	addi a3, zero, 1920
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1984
	addi a2, zero, 1536
	addi a3, zero, 1920
	call {vg_brainpoolp512r1_mul_mod_p}
	srli t0, s1, 6
	slli t0, t0, 3
	add t0, t0, s0
	ld t1, 768(t0)
	srl t1, t1, s1
	andi t1, t1, 1
	addi t2, zero, 0
	sub a7, t2, t1
	ld t0, 1920(s0)
	ld t1, 1984(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1920(s0)
	ld t0, 1928(s0)
	ld t1, 1992(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1928(s0)
	ld t0, 1936(s0)
	ld t1, 2000(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1936(s0)
	ld t0, 1944(s0)
	ld t1, 2008(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1944(s0)
	ld t0, 1952(s0)
	ld t1, 2016(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1952(s0)
	ld t0, 1960(s0)
	ld t1, 2024(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1960(s0)
	ld t0, 1968(s0)
	ld t1, 2032(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1968(s0)
	ld t0, 1976(s0)
	ld t1, 2040(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1976(s0)
	bnez s1, 20b
	addi a0, s0, 0
	addi a1, zero, 1664
	addi a2, zero, 1920
	addi a3, zero, 1920
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1728
	addi a2, zero, 1664
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1280
	addi a2, zero, 1920
	addi a3, zero, 320
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1344
	addi a2, zero, 256
	addi a3, zero, 1280
	call {vg_brainpoolp512r1_sub_mod_p}
	addi t3, zero, 0
	ld t4, 1728(s0)
	or t3, t3, t4
	ld t4, 1736(s0)
	or t3, t3, t4
	ld t4, 1744(s0)
	or t3, t3, t4
	ld t4, 1752(s0)
	or t3, t3, t4
	ld t4, 1760(s0)
	or t3, t3, t4
	ld t4, 1768(s0)
	or t3, t3, t4
	ld t4, 1776(s0)
	or t3, t3, t4
	ld t4, 1784(s0)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	addi t0, s0, 2047
	ld t0, 833(t0)
	and t0, t0, a7
	addi s0, s0, 2047
	sd t0, 833(s0)
	addi s0, s0, -2047
	ld t0, 1280(s0)
	ld t1, 704(s0)
	xor t0, t0, t1
	andi t0, t0, 1
	addi t1, zero, 0
	sub a7, t1, t0
	ld t0, 1280(s0)
	ld t1, 1344(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1408(s0)
	ld t0, 1288(s0)
	ld t1, 1352(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1416(s0)
	ld t0, 1296(s0)
	ld t1, 1360(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1424(s0)
	ld t0, 1304(s0)
	ld t1, 1368(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1432(s0)
	ld t0, 1312(s0)
	ld t1, 1376(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1440(s0)
	ld t0, 1320(s0)
	ld t1, 1384(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1448(s0)
	ld t0, 1328(s0)
	ld t1, 1392(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1456(s0)
	ld t0, 1336(s0)
	ld t1, 1400(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1464(s0)
	ld t0, 1408(s0)
	ld t1, 704(s0)
	xor t0, t0, t1
	andi t0, t0, 1
	addi a7, t0, -1
	addi t0, s0, 2047
	ld t0, 833(t0)
	and t0, t0, a7
	addi s0, s0, 2047
	sd t0, 833(s0)
	addi s0, s0, -2047
	addi a7, s0, 2047
	ld a7, 833(a7)
	addi t0, zero, 4
	and t0, t0, a7
	sb t0, 0(s2)
	addi a4, s2, 1
	addi a3, s0, 2047
	addi a3, a3, 129
	call {vg_ec_store_be64}
	addi a4, s2, 65
	addi a3, s0, 1408
	call {vg_ec_store_be64}
	addi a0, s0, 2047
	ld a0, 833(a0)
	andi a0, a0, 1
	ld ra, 24(s0)
	ld s2, 16(s0)
	ld s1, 8(s0)
	ld s3, 32(s0)
	ld s0, 0(s0)
	addi t0, zero, 0
	addiw a0, a0, 0
	addi a1, zero, 0
	addi a2, zero, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	addi a7, zero, 0
	addi t0, zero, 0
	addi t1, zero, 0
	addi t2, zero, 0
	addi t3, zero, 0
	addi t4, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	ret
	.p2align 6
	.option pop
