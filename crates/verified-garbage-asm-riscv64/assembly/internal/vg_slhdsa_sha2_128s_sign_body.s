// The functions of `src/internal/vg_slhdsa_sha2_128s_sign_body.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_128s_sign_body:
	.option push
	.option arch, +m, +c
	srli t0, a4, 8
	bnez t0, 20f
	sd s2, 512(a7)
	sd s3, 520(a7)
	sd s4, 528(a7)
	sd s5, 536(a7)
	sd s6, 544(a7)
	sd s7, 552(a7)
	sd s8, 560(a7)
	sd ra, 568(a7)
	addi s2, a7, 0
	addi s3, a1, 0
	addi s4, a2, 0
	addi s5, a3, 0
	addi s6, a4, 0
	addi s7, a5, 0
	addi s8, a6, 0
	addi t0, zero, 0
	sb t0, 608(s2)
	sb s6, 609(s2)
	addi a6, s2, 640
	addi a7, a6, 16
22:
	lbu a5, 0(a0)
	sb a5, 0(a6)
	addi a0, a0, 1
	addi a6, a6, 1
	bne a6, a7, 22b
	addi a6, s2, 672
	addi a7, a6, 16
23:
	lbu a5, 0(a0)
	sb a5, 0(a6)
	addi a0, a0, 1
	addi a6, a6, 1
	bne a6, a7, 23b
	addi a6, s2, 704
	addi a7, a6, 16
24:
	lbu a5, 0(a0)
	sb a5, 0(a6)
	addi a0, a0, 1
	addi a6, a6, 1
	bne a6, a7, 24b
	addi a6, s2, 736
	addi a7, a6, 16
25:
	lbu a5, 0(a0)
	sb a5, 0(a6)
	addi a0, a0, 1
	addi a6, a6, 1
	bne a6, a7, 25b
	lui t5, 222051
	addiw t5, t5, 1590
	slli t5, t5, 32
	lui t6, 222051
	addiw t6, t6, 1590
	slli t6, t6, 32
	srli t6, t6, 32
	or t5, t5, t6
	lui t3, 8
	addiw t3, t3, -352
	add t3, s2, t3
	ld t2, 672(s2)
	xor t2, t2, t5
	sd t2, 0(t3)
	ld t2, 680(s2)
	xor t2, t2, t5
	sd t2, 8(t3)
	sd t5, 16(t3)
	sd t5, 24(t3)
	sd t5, 32(t3)
	sd t5, 40(t3)
	sd t5, 48(t3)
	sd t5, 56(t3)
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	call {vg_sha256_init_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 0
	lui a2, 8
	addiw a2, a2, -352
	add a2, s2, a2
	addi a3, zero, 64
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 64
	addi a2, s7, 0
	addi a3, zero, 16
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 80
	addi a2, s2, 608
	addi a3, zero, 2
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 82
	addi a2, s5, 0
	addi a3, s6, 0
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, s6, 82
	addi a2, s3, 0
	addi a3, s4, 0
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, s6, 82
	add a1, a1, s4
	lui a2, 8
	addiw a2, a2, -288
	add a2, s2, a2
	call {vg_sha256_finalize_core}
	lui t5, 378310
	addiw t5, t5, -932
	slli t5, t5, 32
	lui t6, 378310
	addiw t6, t6, -932
	slli t6, t6, 32
	srli t6, t6, 32
	or t5, t5, t6
	lui t3, 8
	addiw t3, t3, -352
	add t3, s2, t3
	ld t2, 672(s2)
	xor t2, t2, t5
	sd t2, 0(t3)
	ld t2, 680(s2)
	xor t2, t2, t5
	sd t2, 8(t3)
	sd t5, 16(t3)
	sd t5, 24(t3)
	sd t5, 32(t3)
	sd t5, 40(t3)
	sd t5, 48(t3)
	sd t5, 56(t3)
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	call {vg_sha256_init_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 0
	lui a2, 8
	addiw a2, a2, -352
	add a2, s2, a2
	addi a3, zero, 64
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 64
	lui a2, 8
	addiw a2, a2, -288
	add a2, s2, a2
	addi a3, zero, 32
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 96
	addi a2, s8, 0
	call {vg_sha256_finalize_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	call {vg_sha256_init_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 0
	addi a2, s8, 0
	addi a3, zero, 16
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 16
	addi a2, s2, 704
	addi a3, zero, 16
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 32
	addi a2, s2, 736
	addi a3, zero, 16
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 48
	addi a2, s2, 608
	addi a3, zero, 2
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 50
	addi a2, s5, 0
	addi a3, s6, 0
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, s6, 50
	addi a2, s3, 0
	addi a3, s4, 0
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, s6, 50
	add a1, a1, s4
	lui a2, 8
	addiw a2, a2, -224
	add a2, s2, a2
	call {vg_sha256_finalize_core}
	lui t3, 8
	addiw t3, t3, -256
	add t3, s2, t3
	lbu a5, 0(s8)
	lbu a6, 1(s8)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 2(s8)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 3(s8)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 4(s8)
	lbu a6, 5(s8)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 6(s8)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 7(s8)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 0(t3)
	lbu a5, 8(s8)
	lbu a6, 9(s8)
	slli a6, a6, 8
	or a5, a5, a6
	lbu a6, 10(s8)
	slli a6, a6, 16
	or a5, a5, a6
	lbu a6, 11(s8)
	slli a6, a6, 24
	or a5, a5, a6
	lbu a7, 12(s8)
	lbu a6, 13(s8)
	slli a6, a6, 8
	or a7, a7, a6
	lbu a6, 14(s8)
	slli a6, a6, 16
	or a7, a7, a6
	lbu a6, 15(s8)
	slli a6, a6, 24
	or a7, a7, a6
	slli a7, a7, 32
	or a5, a5, a7
	sd a5, 8(t3)
	ld t6, 704(s2)
	sd t6, 16(t3)
	ld t6, 712(s2)
	sd t6, 24(t3)
	addi t2, zero, 0
	sw t2, 64(t3)
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	call {vg_sha256_init_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 0
	lui a2, 8
	addiw a2, a2, -256
	add a2, s2, a2
	addi a3, zero, 68
	call {vg_sha256_update_core}
	lui a0, 8
	addiw a0, a0, -184
	add a0, s2, a0
	addi a1, zero, 68
	addi a2, s2, 768
	call {vg_sha256_finalize_core}
	lui t3, 1
	addiw t3, t3, -2048
	add t3, s2, t3
	addi t4, s2, 704
	ld t0, 0(t4)
	sd t0, 640(t3)
	ld t0, 8(t4)
	sd t0, 648(t3)
	addi t0, zero, 0
	sd t0, 656(t3)
	sd t0, 664(t3)
	sd t0, 672(t3)
	sd t0, 680(t3)
	sd t0, 688(t3)
	sd t0, 696(t3)
	lui t0, 434334
	addiw t0, t0, 1639
	sw t0, 1408(t3)
	lui t0, 767611
	addiw t0, t0, -379
	sw t0, 1412(t3)
	lui t0, 247535
	addiw t0, t0, 882
	sw t0, 1416(t3)
	lui t0, 677119
	addiw t0, t0, 1338
	sw t0, 1420(t3)
	lui t0, 332005
	addiw t0, t0, 639
	sw t0, 1424(t3)
	lui t0, 634967
	addiw t0, t0, -1908
	sw t0, 1428(t3)
	lui t0, 129086
	addiw t0, t0, -1621
	sw t0, 1432(t3)
	lui t0, 376333
	addiw t0, t0, -743
	sw t0, 1436(t3)
	addi a0, t3, 1408
	addi a1, t3, 640
	addi a2, zero, 1
	addi a3, t3, 768
	call {vg_sha256_compress}
	ld t6, 704(s2)
	sd t6, 1024(s2)
	ld t6, 712(s2)
	sd t6, 1032(s2)
	lui t2, 1
	addiw t2, t2, -608
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 704(s2)
	sd t6, 1152(s2)
	ld t6, 712(s2)
	sd t6, 1160(s2)
	lui t2, 1
	addiw t2, t2, 1600
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 704(s2)
	sd t6, 1280(s2)
	ld t6, 712(s2)
	sd t6, 1288(s2)
	lui t2, 2
	addiw t2, t2, -288
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 704(s2)
	sd t6, 1408(s2)
	ld t6, 712(s2)
	sd t6, 1416(s2)
	lui t2, 2
	addiw t2, t2, 1920
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	addi t2, zero, 0
	slli t2, t2, 8
	lbu t0, 789(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 790(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 791(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 792(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 793(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 794(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 795(s2)
	or t2, t2, t0
	slli t2, t2, 10
	srli t2, t2, 10
	addi s5, t2, 0
	addi t2, zero, 0
	slli t2, t2, 8
	lbu t0, 796(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 797(s2)
	or t2, t2, t0
	addi t3, zero, 511
	and s6, t2, t3
	addi t3, zero, 0
	addi t1, zero, 0
	srli t0, t3, 24
	sb t0, 1040(s2)
	srli t0, t3, 16
	sb t0, 1041(s2)
	srli t0, t3, 8
	sb t0, 1042(s2)
	srli t0, t3, 0
	sb t0, 1043(s2)
	sw t1, 1044(s2)
	srli t0, s5, 56
	sb t0, 1048(s2)
	srli t0, s5, 48
	sb t0, 1049(s2)
	srli t0, s5, 40
	sb t0, 1050(s2)
	srli t0, s5, 32
	sb t0, 1051(s2)
	srli t0, s5, 24
	sb t0, 1052(s2)
	srli t0, s5, 16
	sb t0, 1053(s2)
	srli t0, s5, 8
	sb t0, 1054(s2)
	srli t0, s5, 0
	sb t0, 1055(s2)
	ld t0, 1040(s2)
	ld t1, 1048(s2)
	sd t0, 1168(s2)
	sd t1, 1176(s2)
	sd t0, 1296(s2)
	sd t1, 1304(s2)
	sd t0, 1424(s2)
	sd t1, 1432(s2)
	lui t2, 1
	addiw t2, t2, -592
	add t2, s2, t2
	sd t0, 0(t2)
	sd t1, 8(t2)
	lui t2, 1
	addiw t2, t2, 1616
	add t2, s2, t2
	sd t0, 0(t2)
	sd t1, 8(t2)
	lui t2, 2
	addiw t2, t2, -272
	add t2, s2, t2
	sd t0, 0(t2)
	sd t1, 8(t2)
	lui t2, 2
	addiw t2, t2, 1936
	add t2, s2, t2
	sd t0, 0(t2)
	sd t1, 8(t2)
	addi a0, s2, 0
	addi a1, s8, 16
	addi a2, s6, 0
	call {vg_slhdsa_sha2_fors_128s}
	addi s4, zero, 0
	lui s3, 1
	addiw s3, s3, -1168
	add s3, s8, s3
26:
	addi t1, zero, 0
	srli t0, s4, 24
	sb t0, 1040(s2)
	srli t0, s4, 16
	sb t0, 1041(s2)
	srli t0, s4, 8
	sb t0, 1042(s2)
	srli t0, s4, 0
	sb t0, 1043(s2)
	sw t1, 1044(s2)
	srli t0, s5, 56
	sb t0, 1048(s2)
	srli t0, s5, 48
	sb t0, 1049(s2)
	srli t0, s5, 40
	sb t0, 1050(s2)
	srli t0, s5, 32
	sb t0, 1051(s2)
	srli t0, s5, 24
	sb t0, 1052(s2)
	srli t0, s5, 16
	sb t0, 1053(s2)
	srli t0, s5, 8
	sb t0, 1054(s2)
	srli t0, s5, 0
	sb t0, 1055(s2)
	ld t0, 1040(s2)
	ld t1, 1048(s2)
	sd t0, 1168(s2)
	sd t1, 1176(s2)
	sd t0, 1296(s2)
	sd t1, 1304(s2)
	sd t0, 1424(s2)
	sd t1, 1432(s2)
	lui t2, 1
	addiw t2, t2, -592
	add t2, s2, t2
	sd t0, 0(t2)
	sd t1, 8(t2)
	lui t2, 1
	addiw t2, t2, 1616
	add t2, s2, t2
	sd t0, 0(t2)
	sd t1, 8(t2)
	lui t2, 2
	addiw t2, t2, -272
	add t2, s2, t2
	sd t0, 0(t2)
	sd t1, 8(t2)
	lui t2, 2
	addiw t2, t2, 1936
	add t2, s2, t2
	sd t0, 0(t2)
	sd t1, 8(t2)
	addi a0, s2, 0
	addi a1, s6, 0
	addi a2, s3, 0
	call {vg_slhdsa_sha2_xmss_128s}
	addi t2, zero, 704
	add s3, s3, t2
	addi t3, zero, 511
	and s6, s5, t3
	srli s5, s5, 9
	addi s4, s4, 1
	addi t0, s4, -7
	bnez t0, 26b
	ld s3, 520(s2)
	ld s4, 528(s2)
	ld s5, 536(s2)
	ld s6, 544(s2)
	ld s7, 552(s2)
	ld s8, 560(s2)
	ld ra, 568(s2)
	ld s2, 512(s2)
	addi a0, zero, 1
	j 21f
20:
	addi a0, zero, 2
21:
	ret
	.p2align 6
	.option pop
