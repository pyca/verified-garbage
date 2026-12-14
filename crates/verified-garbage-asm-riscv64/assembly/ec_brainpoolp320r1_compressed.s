// The functions of `src/ec_brainpoolp320r1_compressed.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp320r1_compress_public_key:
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
	addi a3, s0, 1384
	call {vg_ec_load_be40}
	addi a4, a1, 41
	addi a3, s0, 1504
	call {vg_ec_load_be40}
	lbu t0, 0(a1)
	xori t0, t0, 4
	addi t0, t0, -1
	srli t0, t0, 63
	addi t1, zero, 0
	sub a7, t1, t0
	sd a7, 1824(s0)
	call {vg_brainpoolp320r1_consts}
	addi a0, s0, 0
	call {vg_brainpoolp320r1_check_point}
	addi s0, s3, 0
	ld a7, 1824(s0)
	ld t0, 1504(s0)
	andi t0, t0, 1
	addi t0, t0, 2
	and t0, t0, a7
	sb t0, 0(s2)
	addi a4, s2, 1
	addi a3, s0, 1384
	call {vg_ec_store_be40}
	ld a0, 1824(s0)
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

vg_ec_brainpoolp320r1_decompress_public_key:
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
	addi a3, s0, 1384
	call {vg_ec_load_be40}
	lbu t0, 0(a1)
	andi t0, t0, 1
	sd t0, 464(s0)
	lbu t0, 0(a1)
	xori t0, t0, 2
	srli t0, t0, 1
	addi t0, t0, -1
	srli t0, t0, 63
	addi t1, zero, 0
	sub a7, t1, t0
	sd a7, 1824(s0)
	call {vg_brainpoolp320r1_consts}
	lui t0, 258896
	addiw t0, t0, 1196
	slli t0, t0, 32
	lui t1, 509645
	addiw t1, t1, -1142
	add t0, t0, t1
	sd t0, 504(s0)
	lui t0, 867915
	addiw t0, t0, -389
	slli t0, t0, 32
	lui t1, 123472
	addiw t1, t1, -1270
	add t0, t0, t1
	sd t0, 512(s0)
	lui t0, 517695
	addiw t0, t0, 1002
	slli t0, t0, 32
	lui t1, 777168
	addiw t1, t1, 891
	add t0, t0, t1
	sd t0, 520(s0)
	lui t0, 1017074
	addiw t0, t0, -488
	slli t0, t0, 32
	lui t1, 739336
	addiw t1, t1, -2023
	add t0, t0, t1
	sd t0, 528(s0)
	lui t0, 216441
	addiw t0, t0, 456
	slli t0, t0, 32
	lui t1, 56049
	addiw t1, t1, 1005
	add t0, t0, t1
	sd t0, 536(s0)
	addi t5, zero, 0
	ld t3, 1384(s0)
	ld t4, 64(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1392(s0)
	ld t4, 72(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1400(s0)
	ld t4, 80(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1408(s0)
	ld t4, 88(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 1416(s0)
	ld t4, 96(s0)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t6, zero, 0
	sub a7, t6, t5
	ld t0, 1824(s0)
	and t0, t0, a7
	sd t0, 1824(s0)
	addi a0, s0, 0
	addi a1, zero, 1424
	addi a2, zero, 1384
	addi a3, zero, 1624
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 984
	addi a2, zero, 1424
	addi a3, zero, 1424
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 984
	addi a2, zero, 984
	addi a3, zero, 1424
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1024
	addi a2, zero, 304
	addi a3, zero, 1424
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 984
	addi a2, zero, 984
	addi a3, zero, 1024
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 984
	addi a2, zero, 984
	addi a3, zero, 1664
	call {vg_brainpoolp320r1_add_mod_p}
	ld t0, 264(s0)
	sd t0, 1224(s0)
	ld t0, 272(s0)
	sd t0, 1232(s0)
	ld t0, 280(s0)
	sd t0, 1240(s0)
	ld t0, 288(s0)
	sd t0, 1248(s0)
	ld t0, 296(s0)
	sd t0, 1256(s0)
	addi s1, zero, 320
20:
	addi s1, s1, -1
	addi a0, s0, 0
	addi a1, zero, 1224
	addi a2, zero, 1224
	addi a3, zero, 1224
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1264
	addi a2, zero, 984
	addi a3, zero, 1224
	call {vg_brainpoolp320r1_mul_mod_p}
	srli t0, s1, 6
	slli t0, t0, 3
	add t0, t0, s0
	ld t1, 504(t0)
	srl t1, t1, s1
	andi t1, t1, 1
	addi t2, zero, 0
	sub a7, t2, t1
	ld t0, 1224(s0)
	ld t1, 1264(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1224(s0)
	ld t0, 1232(s0)
	ld t1, 1272(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1232(s0)
	ld t0, 1240(s0)
	ld t1, 1280(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1240(s0)
	ld t0, 1248(s0)
	ld t1, 1288(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1248(s0)
	ld t0, 1256(s0)
	ld t1, 1296(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 1256(s0)
	bnez s1, 20b
	addi a0, s0, 0
	addi a1, zero, 1064
	addi a2, zero, 1224
	addi a3, zero, 1224
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1104
	addi a2, zero, 1064
	addi a3, zero, 984
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 824
	addi a2, zero, 1224
	addi a3, zero, 224
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 184
	addi a3, zero, 824
	call {vg_brainpoolp320r1_sub_mod_p}
	addi t3, zero, 0
	ld t4, 1104(s0)
	or t3, t3, t4
	ld t4, 1112(s0)
	or t3, t3, t4
	ld t4, 1120(s0)
	or t3, t3, t4
	ld t4, 1128(s0)
	or t3, t3, t4
	ld t4, 1136(s0)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	ld t0, 1824(s0)
	and t0, t0, a7
	sd t0, 1824(s0)
	ld t0, 824(s0)
	ld t1, 464(s0)
	xor t0, t0, t1
	andi t0, t0, 1
	addi t1, zero, 0
	sub a7, t1, t0
	ld t0, 824(s0)
	ld t1, 864(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 904(s0)
	ld t0, 832(s0)
	ld t1, 872(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 912(s0)
	ld t0, 840(s0)
	ld t1, 880(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 920(s0)
	ld t0, 848(s0)
	ld t1, 888(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 928(s0)
	ld t0, 856(s0)
	ld t1, 896(s0)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 936(s0)
	ld t0, 904(s0)
	ld t1, 464(s0)
	xor t0, t0, t1
	andi t0, t0, 1
	addi a7, t0, -1
	ld t0, 1824(s0)
	and t0, t0, a7
	sd t0, 1824(s0)
	ld a7, 1824(s0)
	addi t0, zero, 4
	and t0, t0, a7
	sb t0, 0(s2)
	addi a4, s2, 1
	addi a3, s0, 1384
	call {vg_ec_store_be40}
	addi a4, s2, 41
	addi a3, s0, 904
	call {vg_ec_store_be40}
	ld a0, 1824(s0)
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
