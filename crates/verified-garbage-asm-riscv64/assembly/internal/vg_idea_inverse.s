// The functions of `src/internal/vg_idea_inverse.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_idea_inverse:
	.option push
	.option arch, +m, +c
	lui t2, 16
	addi t2, t2, -1
	addi a4, a3, 0
	addi a2, zero, 15
20:
	addi t1, a4, 0
	addi t0, a4, -1
	and t0, t0, t2
	addi t0, t0, 1
	addi t1, t1, -1
	and t1, t1, t2
	addi t1, t1, 1
	mul t0, t0, t1
	and t1, t0, t2
	srli t0, t0, 16
	sub t1, t1, t0
	srli t0, t1, 63
	add t1, t1, t0
	slli t0, t0, 16
	add t1, t1, t0
	and a4, t1, t2
	addi t1, a3, 0
	addi t0, a4, -1
	and t0, t0, t2
	addi t0, t0, 1
	addi t1, t1, -1
	and t1, t1, t2
	addi t1, t1, 1
	mul t0, t0, t1
	and t1, t0, t2
	srli t0, t0, 16
	sub t1, t1, t0
	srli t0, t1, 63
	add t1, t1, t0
	slli t0, t0, 16
	add t1, t1, t0
	and a4, t1, t2
	addi a2, a2, -1
	bnez a2, 20b
	addi t1, a4, 0
	ret
	.p2align 6
	.option pop
