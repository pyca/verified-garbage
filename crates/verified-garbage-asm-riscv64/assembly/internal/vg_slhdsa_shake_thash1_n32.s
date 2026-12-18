// The functions of `src/internal/vg_slhdsa_shake_thash1_n32.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_thash1_n32:
	.option push
	.option arch, +m, +c
	sd s2, 1312(a4)
	sd s3, 1320(a4)
	sd s4, 1328(a4)
	sd s5, 1336(a4)
	sd s6, 1344(a4)
	sd s7, 1352(a4)
	sd s8, 1360(a4)
	sd s9, 1368(a4)
	sd s10, 1376(a4)
	sd ra, 1384(a4)
	addi s2, a4, 0
	addi s3, a0, 0
	addi s7, zero, 0
	addi s8, a2, 0
	addi s9, s2, 0
	addi s10, zero, 17
	addi t0, zero, 0
	sd t0, 0(s2)
	sd t0, 8(s2)
	sd t0, 16(s2)
	sd t0, 24(s2)
	sd t0, 32(s2)
	sd t0, 40(s2)
	sd t0, 48(s2)
	sd t0, 56(s2)
	sd t0, 64(s2)
	sd t0, 72(s2)
	sd t0, 80(s2)
	sd t0, 88(s2)
	sd t0, 96(s2)
	sd t0, 104(s2)
	sd t0, 112(s2)
	sd t0, 120(s2)
	sd t0, 128(s2)
	sd t0, 136(s2)
	sd t0, 144(s2)
	sd t0, 152(s2)
	sd t0, 160(s2)
	sd t0, 168(s2)
	sd t0, 176(s2)
	sd t0, 184(s2)
	sd t0, 192(s2)
20:
	add t0, s3, s7
	ld t0, 0(t0)
	ld t1, 0(s9)
	xor t1, t1, t0
	sd t1, 0(s9)
	addi s7, s7, 8
	addi s9, s9, 8
	addi s8, s8, -8
	addi s10, s10, -1
	beqz s10, 21f
	j 22f
21:
	addi a0, s2, 0
	addi a1, s2, 800
	call {vg_keccak_f1600}
	addi s9, s2, 0
	addi s10, zero, 17
22:
	bnez s8, 20b
	addi t1, zero, 31
	ld t0, 0(s9)
	xor t0, t0, t1
	sd t0, 0(s9)
	addi t1, zero, 1
	slli t1, t1, 63
	ld t0, 128(s2)
	xor t0, t0, t1
	sd t0, 128(s2)
	addi a0, s2, 0
	addi a1, s2, 800
	call {vg_keccak_f1600}
	ld t0, 0(s2)
	sd t0, 64(s3)
	ld t0, 8(s2)
	sd t0, 72(s3)
	ld t0, 16(s2)
	sd t0, 80(s3)
	ld t0, 24(s2)
	sd t0, 88(s3)
	ld s3, 1320(s2)
	ld s4, 1328(s2)
	ld s5, 1336(s2)
	ld s6, 1344(s2)
	ld s7, 1352(s2)
	ld s8, 1360(s2)
	ld s9, 1368(s2)
	ld s10, 1376(s2)
	ld ra, 1384(s2)
	ld s2, 1312(s2)
	ret
	.p2align 6
	.option pop
