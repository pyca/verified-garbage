// The functions of `src/internal/vg_idea_crypt_block.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_idea_crypt_block:
	.option push
	.option arch, +m, +c
	lui t2, 16
	addi t2, t2, -1
	lbu a3, 0(a1)
	slli a3, a3, 8
	lbu t3, 1(a1)
	or a3, a3, t3
	lbu a4, 2(a1)
	slli a4, a4, 8
	lbu t3, 3(a1)
	or a4, a4, t3
	lbu a5, 4(a1)
	slli a5, a5, 8
	lbu t3, 5(a1)
	or a5, a5, t3
	lbu a6, 6(a1)
	slli a6, a6, 8
	lbu t3, 7(a1)
	or a6, a6, t3
	addi t4, zero, 8
20:
	lbu t1, 0(a0)
	lbu t3, 1(a0)
	slli t3, t3, 8
	or t1, t1, t3
	addi t0, a3, -1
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
	and a3, t1, t2
	lbu t1, 6(a0)
	lbu t3, 7(a0)
	slli t3, t3, 8
	or t1, t1, t3
	addi t0, a6, -1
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
	and a6, t1, t2
	lbu t1, 2(a0)
	lbu t3, 3(a0)
	slli t3, t3, 8
	or t1, t1, t3
	add a4, a4, t1
	and a4, a4, t2
	lbu t1, 4(a0)
	lbu t3, 5(a0)
	slli t3, t3, 8
	or t1, t1, t3
	add a5, a5, t1
	and a5, a5, t2
	xor t0, a3, a5
	lbu t1, 8(a0)
	lbu t3, 9(a0)
	slli t3, t3, 8
	or t1, t1, t3
	addi t0, t0, -1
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
	and t5, t1, t2
	xor t0, a4, a6
	add t0, t0, t5
	lbu t1, 10(a0)
	lbu t3, 11(a0)
	slli t3, t3, 8
	or t1, t1, t3
	addi t0, t0, -1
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
	and t1, t1, t2
	add t5, t5, t1
	and t5, t5, t2
	xor a3, a3, t1
	xor t0, a4, t5
	xor a4, a5, t1
	addi a5, t0, 0
	xor a6, a6, t5
	addi a0, a0, 12
	addi t4, t4, -1
	bnez t4, 20b
	lbu t1, 0(a0)
	lbu t3, 1(a0)
	slli t3, t3, 8
	or t1, t1, t3
	addi t0, a3, -1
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
	and a3, t1, t2
	lbu t1, 6(a0)
	lbu t3, 7(a0)
	slli t3, t3, 8
	or t1, t1, t3
	addi t0, a6, -1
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
	and a6, t1, t2
	lbu t1, 2(a0)
	lbu t3, 3(a0)
	slli t3, t3, 8
	or t1, t1, t3
	add a5, a5, t1
	and a5, a5, t2
	lbu t1, 4(a0)
	lbu t3, 5(a0)
	slli t3, t3, 8
	or t1, t1, t3
	add a4, a4, t1
	and a4, a4, t2
	sb a3, 1(a1)
	srli t3, a3, 8
	sb t3, 0(a1)
	sb a5, 3(a1)
	srli t3, a5, 8
	sb t3, 2(a1)
	sb a4, 5(a1)
	srli t3, a4, 8
	sb t3, 4(a1)
	sb a6, 7(a1)
	srli t3, a6, 8
	sb t3, 6(a1)
	addi a0, a0, -96
	ret
	.p2align 6
	.option pop
