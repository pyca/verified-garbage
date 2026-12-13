// The functions of `src/internal/vg_dsa_probable_prime_3072.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_probable_prime_3072:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	addi a5, zero, 48
	addi a6, zero, 384
	addi a7, zero, 1152
	call {vg_dsa_probable_prime}
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop
