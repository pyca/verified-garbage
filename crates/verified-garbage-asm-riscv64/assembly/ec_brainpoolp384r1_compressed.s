// The functions of `src/ec_brainpoolp384r1_compressed.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp384r1_compress_public_key:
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
	addi a3, s0, 1648
	call {vg_ec_load_be48}
	addi a4, a1, 49
	addi a3, s0, 1792
	call {vg_ec_load_be48}
	lbu t0, 0(a1)
	xori t0, t0, 4
	addi t0, t0, -1
	srli t0, t0, 63
	addi t1, zero, 0
	sub a7, t1, t0
	addi s0, s0, 2047
	sd a7, 129(s0)
	addi s0, s0, -2047
	call {vg_brainpoolp384r1_consts}
	addi a0, s0, 0
	call {vg_brainpoolp384r1_check_point}
	addi s0, s3, 0
	addi a7, s0, 2047
	ld a7, 129(a7)
	ld t0, 1792(s0)
	andi t0, t0, 1
	addi t0, t0, 2
	and t0, t0, a7
	sb t0, 0(s2)
	addi a4, s2, 1
	addi a3, s0, 1648
	call {vg_ec_store_be48}
	addi a0, s0, 2047
	ld a0, 129(a0)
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

vg_ec_brainpoolp384r1_decompress_public_key:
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
	addi a3, s0, 1648
	call {vg_ec_load_be48}
	lbu t0, 0(a1)
	andi t0, t0, 1
	sd t0, 544(s0)
	lbu t0, 0(a1)
	xori t0, t0, 2
	srli t0, t0, 1
	addi t0, t0, -1
	srli t0, t0, 63
	addi t1, zero, 0
	sub a7, t1, t0
	addi s0, s0, 2047
	sd a7, 129(s0)
	addi s0, s0, -2047
	call {vg_brainpoolp384r1_consts}
	lui t0, 400668
	addiw t0, t0, 5
	slli t0, t0, 32
	lui t1, 836640
	addiw t1, t1, -1259
	add t0, t0, t1
	sd t0, 592(s0)
	lui t0, 963407
	addiw t0, t0, -1590
	slli t0, t0, 32
	lui t1, 409716
	addiw t1, t1, 1692
	add t0, t0, t1
	sd t0, 600(s0)
	lui t0, 19143
	addiw t0, t0, 1670
	slli t0, t0, 32
	lui t1, 392924
	addiw t1, t1, 1096
	add t0, t0, t1
	sd t0, 608(s0)
	lui t0, 808126
	addiw t0, t0, -958
	slli t0, t0, 32
	lui t1, 505169
	addiw t1, t1, 1453
	add t0, t0, t1
	sd t0, 616(s0)
	lui t0, 15734
	addiw t0, t0, -1056
	slli t0, t0, 32
	lui t1, 607129
	addiw t1, t1, 119
	add t0, t0, t1
	sd t0, 624(s0)
	lui t0, 144100
	addiw t0, t0, 1953
	slli t0, t0, 32
	lui t1, 691426
	addiw t1, t1, -1206
	add t0, t0, t1
	sd t0, 632(s0)
	addi t5, zero, 0
	ld t3, 1648(s0)
	ld t4, 64(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1656(s0)
	ld t4, 72(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1664(s0)
	ld t4, 80(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1672(s0)
	ld t4, 88(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1680(s0)
	ld t4, 96(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1688(s0)
	ld t4, 104(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t6, zero, 0
	sub a7, t6, t5
	addi t0, s0, 2047
	ld t0, 129(t0)
	and t0, t0, a7
	addi s0, s0, 2047
	sd t0, 129(s0)
	addi s0, s0, -2047
	addi a0, s0, 0
	addi a1, zero, 1696
	addi a2, zero, 1648
	addi a3, zero, 1936
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1168
	addi a2, zero, 1696
	addi a3, zero, 1696
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1168
	addi a2, zero, 1168
	addi a3, zero, 1696
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1216
	addi a2, zero, 352
	addi a3, zero, 1696
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1168
	addi a2, zero, 1168
	addi a3, zero, 1216
	call {vg_brainpoolp384r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1168
	addi a2, zero, 1168
	addi a3, zero, 1984
	call {vg_brainpoolp384r1_add_mod_p}
	ld t0, 304(s0)
	sd t0, 1456(s0)
	ld t0, 312(s0)
	sd t0, 1464(s0)
	ld t0, 320(s0)
	sd t0, 1472(s0)
	ld t0, 328(s0)
	sd t0, 1480(s0)
	ld t0, 336(s0)
	sd t0, 1488(s0)
	ld t0, 344(s0)
	sd t0, 1496(s0)
	addi s1, zero, 384
20:
	addi s1, s1, -1
	addi a0, s0, 0
	addi a1, zero, 1456
	addi a2, zero, 1456
	addi a3, zero, 1456
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1504
	addi a2, zero, 1168
	addi a3, zero, 1456
	call {vg_brainpoolp384r1_mul_mod_p}
	srli t0, s1, 6
	slli t0, t0, 3
	add t0, t0, s0
	ld t1, 592(t0)
	srl t1, t1, s1
	andi t1, t1, 1
	addi t2, zero, 0
	sub a7, t2, t1
	ld t0, 1456(s0)
	ld t1, 1504(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1456(s0)
	ld t0, 1464(s0)
	ld t1, 1512(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1464(s0)
	ld t0, 1472(s0)
	ld t1, 1520(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1472(s0)
	ld t0, 1480(s0)
	ld t1, 1528(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1480(s0)
	ld t0, 1488(s0)
	ld t1, 1536(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1488(s0)
	ld t0, 1496(s0)
	ld t1, 1544(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1496(s0)
	bnez s1, 20b
	addi a0, s0, 0
	addi a1, zero, 1264
	addi a2, zero, 1456
	addi a3, zero, 1456
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1312
	addi a2, zero, 1264
	addi a3, zero, 1168
	call {vg_brainpoolp384r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 976
	addi a2, zero, 1456
	addi a3, zero, 256
	call {vg_brainpoolp384r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1024
	addi a2, zero, 208
	addi a3, zero, 976
	call {vg_brainpoolp384r1_sub_mod_p}
	addi t3, zero, 0
	ld t4, 1312(s0)
	or t3, t3, t4
	ld t4, 1320(s0)
	or t3, t3, t4
	ld t4, 1328(s0)
	or t3, t3, t4
	ld t4, 1336(s0)
	or t3, t3, t4
	ld t4, 1344(s0)
	or t3, t3, t4
	ld t4, 1352(s0)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	addi t0, s0, 2047
	ld t0, 129(t0)
	and t0, t0, a7
	addi s0, s0, 2047
	sd t0, 129(s0)
	addi s0, s0, -2047
	ld t0, 976(s0)
	ld t1, 544(s0)
	xor t0, t0, t1
	andi t0, t0, 1
	addi t1, zero, 0
	sub a7, t1, t0
	ld t0, 976(s0)
	ld t1, 1024(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1072(s0)
	ld t0, 984(s0)
	ld t1, 1032(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1080(s0)
	ld t0, 992(s0)
	ld t1, 1040(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1088(s0)
	ld t0, 1000(s0)
	ld t1, 1048(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1096(s0)
	ld t0, 1008(s0)
	ld t1, 1056(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1104(s0)
	ld t0, 1016(s0)
	ld t1, 1064(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1112(s0)
	ld t0, 1072(s0)
	ld t1, 544(s0)
	xor t0, t0, t1
	andi t0, t0, 1
	addi a7, t0, -1
	addi t0, s0, 2047
	ld t0, 129(t0)
	and t0, t0, a7
	addi s0, s0, 2047
	sd t0, 129(s0)
	addi s0, s0, -2047
	addi a7, s0, 2047
	ld a7, 129(a7)
	addi t0, zero, 4
	and t0, t0, a7
	sb t0, 0(s2)
	addi a4, s2, 1
	addi a3, s0, 1648
	call {vg_ec_store_be48}
	addi a4, s2, 49
	addi a3, s0, 1072
	call {vg_ec_store_be48}
	addi a0, s0, 2047
	ld a0, 129(a0)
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
