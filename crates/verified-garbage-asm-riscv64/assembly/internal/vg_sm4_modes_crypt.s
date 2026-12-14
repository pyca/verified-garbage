// The functions of `src/internal/vg_sm4_modes_crypt.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_modes_crypt:
	.option push
	.option arch, +m, +c
	addi a5, s4, 56
	addi t0, a5, 2040
	addi t0, t0, 1032
	sd s0, 0(t0)
	sd s1, 8(t0)
	sd s2, 16(t0)
	sd s3, 24(t0)
	sd s4, 32(t0)
	sd s5, 40(t0)
	sd s6, 48(t0)
	sd s7, 56(t0)
	sd s8, 64(t0)
	sd s9, 72(t0)
	sd s10, 80(t0)
	sd s11, 88(t0)
	addi a1, s1, 0
	addi a2, s2, 0
	addi a4, s3, 0
	addi a0, a5, 2040
	addi a0, a0, 1032
	addi t6, a5, 2032
	addi t6, t6, 1136
	sd ra, 0(t6)
	call {vg_sm4_crypt16}
	addi t6, a5, 2032
	addi t6, t6, 1136
	ld ra, 0(t6)
	addi t0, a5, 2040
	addi t0, t0, 1032
	ld s0, 0(t0)
	ld s1, 8(t0)
	ld s2, 16(t0)
	ld s3, 24(t0)
	ld s4, 32(t0)
	ld s5, 40(t0)
	ld s6, 48(t0)
	ld s7, 56(t0)
	ld s8, 64(t0)
	ld s9, 72(t0)
	ld s10, 80(t0)
	ld s11, 88(t0)
	addi s1, a1, 0
	addi s2, a2, 0
	addi s3, a4, 0
	addi s4, a5, -56
	ld a0, 48(s4)
	ret
	.p2align 6
	.option pop
