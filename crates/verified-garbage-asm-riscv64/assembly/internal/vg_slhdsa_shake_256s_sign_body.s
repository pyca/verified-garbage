// The functions of `src/internal/vg_slhdsa_shake_256s_sign_body.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_256s_sign_body:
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
	addi a7, a6, 32
22:
	lbu a5, 0(a0)
	sb a5, 0(a6)
	addi a0, a0, 1
	addi a6, a6, 1
	bne a6, a7, 22b
	addi a6, s2, 672
	addi a7, a6, 32
23:
	lbu a5, 0(a0)
	sb a5, 0(a6)
	addi a0, a0, 1
	addi a6, a6, 1
	bne a6, a7, 23b
	addi a6, s2, 704
	addi a7, a6, 32
24:
	lbu a5, 0(a0)
	sb a5, 0(a6)
	addi a0, a0, 1
	addi a6, a6, 1
	bne a6, a7, 24b
	addi a6, s2, 736
	addi a7, a6, 32
25:
	lbu a5, 0(a0)
	sb a5, 0(a6)
	addi a0, a0, 1
	addi a6, a6, 1
	bne a6, a7, 25b
	addi t1, s2, 1824
	addi t2, s2, 2024
26:
	addi t6, zero, 0
	sd t6, 0(t1)
	sd t6, 8(t1)
	sd t6, 16(t1)
	sd t6, 24(t1)
	sd t6, 32(t1)
	addi t1, t1, 40
	bne t1, t2, 26b
	addi a2, zero, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s2, 672
	addi a4, zero, 32
	call {vg_keccak_absorb}
	addi a2, zero, 32
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s7, 0
	addi a4, zero, 32
	call {vg_keccak_absorb}
	addi a2, zero, 64
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s2, 608
	addi a4, zero, 2
	call {vg_keccak_absorb}
	addi a2, a0, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s5, 0
	addi a4, s6, 0
	call {vg_keccak_absorb}
	addi a2, a0, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s3, 0
	addi a4, s4, 0
	call {vg_keccak_absorb}
	addi a2, a0, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, zero, 31
	call {vg_keccak_pad}
	addi a2, zero, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s8, 0
	addi a4, zero, 32
	call {vg_keccak_squeeze}
	addi t1, s2, 1824
	addi t2, s2, 2024
27:
	addi t6, zero, 0
	sd t6, 0(t1)
	sd t6, 8(t1)
	sd t6, 16(t1)
	sd t6, 24(t1)
	sd t6, 32(t1)
	addi t1, t1, 40
	bne t1, t2, 27b
	addi a2, zero, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s8, 0
	addi a4, zero, 32
	call {vg_keccak_absorb}
	addi a2, zero, 32
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s2, 704
	addi a4, zero, 32
	call {vg_keccak_absorb}
	addi a2, zero, 64
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s2, 736
	addi a4, zero, 32
	call {vg_keccak_absorb}
	addi a2, zero, 96
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s2, 608
	addi a4, zero, 2
	call {vg_keccak_absorb}
	addi a2, a0, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s5, 0
	addi a4, s6, 0
	call {vg_keccak_absorb}
	addi a2, a0, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s3, 0
	addi a4, s4, 0
	call {vg_keccak_absorb}
	addi a2, a0, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, zero, 31
	call {vg_keccak_pad}
	addi a2, zero, 0
	addi a0, s2, 1824
	addi a1, zero, 136
	addi a3, s2, 768
	addi a4, zero, 47
	call {vg_keccak_squeeze}
	lui t3, 1
	addiw t3, t3, -2048
	add t3, s2, t3
	addi t4, s2, 704
	ld t6, 704(s2)
	sd t6, 1024(s2)
	ld t6, 712(s2)
	sd t6, 1032(s2)
	ld t6, 720(s2)
	sd t6, 1040(s2)
	ld t6, 728(s2)
	sd t6, 1048(s2)
	lui t2, 1
	addiw t2, t2, -608
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 720(s2)
	sd t6, 16(t2)
	ld t6, 728(s2)
	sd t6, 24(t2)
	ld t6, 704(s2)
	sd t6, 1152(s2)
	ld t6, 712(s2)
	sd t6, 1160(s2)
	ld t6, 720(s2)
	sd t6, 1168(s2)
	ld t6, 728(s2)
	sd t6, 1176(s2)
	lui t2, 1
	addiw t2, t2, 1600
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 720(s2)
	sd t6, 16(t2)
	ld t6, 728(s2)
	sd t6, 24(t2)
	ld t6, 704(s2)
	sd t6, 1280(s2)
	ld t6, 712(s2)
	sd t6, 1288(s2)
	ld t6, 720(s2)
	sd t6, 1296(s2)
	ld t6, 728(s2)
	sd t6, 1304(s2)
	lui t2, 2
	addiw t2, t2, -288
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 720(s2)
	sd t6, 16(t2)
	ld t6, 728(s2)
	sd t6, 24(t2)
	ld t6, 704(s2)
	sd t6, 1408(s2)
	ld t6, 712(s2)
	sd t6, 1416(s2)
	ld t6, 720(s2)
	sd t6, 1424(s2)
	ld t6, 728(s2)
	sd t6, 1432(s2)
	lui t2, 2
	addiw t2, t2, 1920
	add t2, s2, t2
	ld t6, 704(s2)
	sd t6, 0(t2)
	ld t6, 712(s2)
	sd t6, 8(t2)
	ld t6, 720(s2)
	sd t6, 16(t2)
	ld t6, 728(s2)
	sd t6, 24(t2)
	addi t2, zero, 0
	slli t2, t2, 8
	lbu t0, 807(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 808(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 809(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 810(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 811(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 812(s2)
	or t2, t2, t0
	slli t2, t2, 8
	lbu t0, 813(s2)
	or t2, t2, t0
	slli t2, t2, 8
	srli t2, t2, 8
	addi s5, t2, 0
	addi t2, zero, 0
	slli t2, t2, 8
	lbu t0, 814(s2)
	or t2, t2, t0
	addi t3, zero, 255
	and s6, t2, t3
	addi t3, zero, 0
	addi t1, zero, 0
	srli t0, t3, 24
	sb t0, 1056(s2)
	srli t0, t3, 16
	sb t0, 1057(s2)
	srli t0, t3, 8
	sb t0, 1058(s2)
	srli t0, t3, 0
	sb t0, 1059(s2)
	sw t1, 1060(s2)
	srli t0, s5, 56
	sb t0, 1064(s2)
	srli t0, s5, 48
	sb t0, 1065(s2)
	srli t0, s5, 40
	sb t0, 1066(s2)
	srli t0, s5, 32
	sb t0, 1067(s2)
	srli t0, s5, 24
	sb t0, 1068(s2)
	srli t0, s5, 16
	sb t0, 1069(s2)
	srli t0, s5, 8
	sb t0, 1070(s2)
	srli t0, s5, 0
	sb t0, 1071(s2)
	ld t0, 1056(s2)
	ld t1, 1064(s2)
	sd t0, 1184(s2)
	sd t1, 1192(s2)
	sd t0, 1312(s2)
	sd t1, 1320(s2)
	sd t0, 1440(s2)
	sd t1, 1448(s2)
	lui t2, 1
	addiw t2, t2, -576
	add t2, s2, t2
	sd t0, 0(t2)
	sd t1, 8(t2)
	lui t2, 1
	addiw t2, t2, 1632
	add t2, s2, t2
	sd t0, 0(t2)
	sd t1, 8(t2)
	lui t2, 2
	addiw t2, t2, -256
	add t2, s2, t2
	sd t0, 0(t2)
	sd t1, 8(t2)
	lui t2, 2
	addiw t2, t2, 1952
	add t2, s2, t2
	sd t0, 0(t2)
	sd t1, 8(t2)
	addi a0, s2, 0
	addi a1, s8, 32
	addi a2, s6, 0
	call {vg_slhdsa_shake_fors_256s}
	addi s4, zero, 0
	lui s3, 3
	addiw s3, s3, -1696
	add s3, s8, s3
28:
	addi t1, zero, 0
	srli t0, s4, 24
	sb t0, 1056(s2)
	srli t0, s4, 16
	sb t0, 1057(s2)
	srli t0, s4, 8
	sb t0, 1058(s2)
	srli t0, s4, 0
	sb t0, 1059(s2)
	sw t1, 1060(s2)
	srli t0, s5, 56
	sb t0, 1064(s2)
	srli t0, s5, 48
	sb t0, 1065(s2)
	srli t0, s5, 40
	sb t0, 1066(s2)
	srli t0, s5, 32
	sb t0, 1067(s2)
	srli t0, s5, 24
	sb t0, 1068(s2)
	srli t0, s5, 16
	sb t0, 1069(s2)
	srli t0, s5, 8
	sb t0, 1070(s2)
	srli t0, s5, 0
	sb t0, 1071(s2)
	ld t0, 1056(s2)
	ld t1, 1064(s2)
	sd t0, 1184(s2)
	sd t1, 1192(s2)
	sd t0, 1312(s2)
	sd t1, 1320(s2)
	sd t0, 1440(s2)
	sd t1, 1448(s2)
	lui t2, 1
	addiw t2, t2, -576
	add t2, s2, t2
	sd t0, 0(t2)
	sd t1, 8(t2)
	lui t2, 1
	addiw t2, t2, 1632
	add t2, s2, t2
	sd t0, 0(t2)
	sd t1, 8(t2)
	lui t2, 2
	addiw t2, t2, -256
	add t2, s2, t2
	sd t0, 0(t2)
	sd t1, 8(t2)
	lui t2, 2
	addiw t2, t2, 1952
	add t2, s2, t2
	sd t0, 0(t2)
	sd t1, 8(t2)
	addi a0, s2, 0
	addi a1, s6, 0
	addi a2, s3, 0
	call {vg_slhdsa_shake_xmss_256s}
	lui t2, 1
	addiw t2, t2, -1696
	add s3, s3, t2
	addi t3, zero, 255
	and s6, s5, t3
	srli s5, s5, 8
	addi s4, s4, 1
	addi t0, s4, -8
	bnez t0, 28b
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
