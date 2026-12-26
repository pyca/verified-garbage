// The functions of `src/internal/vg_blowfish_modes_crypt2.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blowfish_modes_crypt2:
	.option push
	.option arch, +m, +c
	addi a7, s4, 64
	addi a1, s4, 48
	addi t0, a7, 2047
	addi t0, t0, 2047
	addi t0, t0, 74
	sd s0, 0(t0)
	sd s5, 8(t0)
	sd s6, 16(t0)
	sd s7, 24(t0)
	sd s8, 32(t0)
	sd s9, 40(t0)
	sd s10, 48(t0)
	sd s11, 56(t0)
	sd ra, 64(t0)
	addi t5, s1, 0
	addi s11, s2, 0
	addi a2, s3, 0
	lbu a3, 0(a1)
	slli a3, a3, 24
	lbu t4, 1(a1)
	slli t4, t4, 16
	or a3, a3, t4
	lbu t4, 2(a1)
	slli t4, t4, 8
	or a3, a3, t4
	lbu t4, 3(a1)
	or a3, a3, t4
	lbu a4, 4(a1)
	slli a4, a4, 24
	lbu t4, 5(a1)
	slli t4, t4, 16
	or a4, a4, t4
	lbu t4, 6(a1)
	slli t4, t4, 8
	or a4, a4, t4
	lbu t4, 7(a1)
	or a4, a4, t4
	lbu s1, 8(a1)
	slli s1, s1, 24
	lbu t4, 9(a1)
	slli t4, t4, 16
	or s1, s1, t4
	lbu t4, 10(a1)
	slli t4, t4, 8
	or s1, s1, t4
	lbu t4, 11(a1)
	or s1, s1, t4
	lbu s2, 12(a1)
	slli s2, s2, 24
	lbu t4, 13(a1)
	slli t4, t4, 16
	or s2, s2, t4
	lbu t4, 14(a1)
	slli t4, t4, 8
	or s2, s2, t4
	lbu t4, 15(a1)
	or s2, s2, t4
	addi a1, t5, 0
	call {vg_blowfish_cipher2}
	addi s3, a2, 0
	addi t5, a1, 0
	addi a1, a7, -16
	srli t4, a3, 24
	sb t4, 0(a1)
	srli t4, a3, 16
	sb t4, 1(a1)
	srli t4, a3, 8
	sb t4, 2(a1)
	srli t4, a3, 0
	sb t4, 3(a1)
	srli t4, a4, 24
	sb t4, 4(a1)
	srli t4, a4, 16
	sb t4, 5(a1)
	srli t4, a4, 8
	sb t4, 6(a1)
	srli t4, a4, 0
	sb t4, 7(a1)
	srli t4, s1, 24
	sb t4, 8(a1)
	srli t4, s1, 16
	sb t4, 9(a1)
	srli t4, s1, 8
	sb t4, 10(a1)
	srli t4, s1, 0
	sb t4, 11(a1)
	srli t4, s2, 24
	sb t4, 12(a1)
	srli t4, s2, 16
	sb t4, 13(a1)
	srli t4, s2, 8
	sb t4, 14(a1)
	srli t4, s2, 0
	sb t4, 15(a1)
	addi a1, a1, 16
	addi a2, a2, -2
	addi s1, t5, 0
	addi s2, s11, 0
	addi s4, a7, -64
	addi t0, a7, 2047
	addi t0, t0, 2047
	addi t0, t0, 74
	ld s0, 0(t0)
	ld s5, 8(t0)
	ld s6, 16(t0)
	ld s7, 24(t0)
	ld s8, 32(t0)
	ld s9, 40(t0)
	ld s10, 48(t0)
	ld s11, 56(t0)
	ld ra, 64(t0)
	ret
	.p2align 6
	.option pop
