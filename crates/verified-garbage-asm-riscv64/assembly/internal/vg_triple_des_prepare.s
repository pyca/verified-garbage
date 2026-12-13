// The functions of `src/internal/vg_triple_des_prepare.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_prepare:
	.option push
	.option arch, +m, +c
	addi t2, a0, 0
	addi t0, s4, 560
	addi t4, zero, 16
20:
	lbu t1, 0(t2)
	lbu t3, 1(t2)
	slli t3, t3, 8
	or t1, t1, t3
	lbu t3, 2(t2)
	slli t3, t3, 16
	or t1, t1, t3
	lbu t3, 3(t2)
	slli t3, t3, 24
	or t1, t1, t3
	lbu t5, 4(t2)
	lbu t3, 5(t2)
	slli t3, t3, 8
	or t5, t5, t3
	lbu t3, 6(t2)
	slli t3, t3, 16
	or t5, t5, t3
	lbu t3, 7(t2)
	slli t3, t3, 24
	or t5, t5, t3
	slli t5, t5, 32
	or t1, t1, t5
	sd t1, 0(t0)
	addi t2, t2, 8
	addi t0, t0, 8
	addi t4, t4, -1
	bnez t4, 20b
	addi t0, s4, 808
	addi t4, zero, 16
21:
	lbu t1, 0(t2)
	lbu t3, 1(t2)
	slli t3, t3, 8
	or t1, t1, t3
	lbu t3, 2(t2)
	slli t3, t3, 16
	or t1, t1, t3
	lbu t3, 3(t2)
	slli t3, t3, 24
	or t1, t1, t3
	lbu t5, 4(t2)
	lbu t3, 5(t2)
	slli t3, t3, 8
	or t5, t5, t3
	lbu t3, 6(t2)
	slli t3, t3, 16
	or t5, t5, t3
	lbu t3, 7(t2)
	slli t3, t3, 24
	or t5, t5, t3
	slli t5, t5, 32
	or t1, t1, t5
	sd t1, 0(t0)
	addi t2, t2, 8
	addi t0, t0, -8
	addi t4, t4, -1
	bnez t4, 21b
	addi t0, s4, 816
	addi t4, zero, 16
22:
	lbu t1, 0(t2)
	lbu t3, 1(t2)
	slli t3, t3, 8
	or t1, t1, t3
	lbu t3, 2(t2)
	slli t3, t3, 16
	or t1, t1, t3
	lbu t3, 3(t2)
	slli t3, t3, 24
	or t1, t1, t3
	lbu t5, 4(t2)
	lbu t3, 5(t2)
	slli t3, t3, 8
	or t5, t5, t3
	lbu t3, 6(t2)
	slli t3, t3, 16
	or t5, t5, t3
	lbu t3, 7(t2)
	slli t3, t3, 24
	or t5, t5, t3
	slli t5, t5, 32
	or t1, t1, t5
	sd t1, 0(t0)
	addi t2, t2, 8
	addi t0, t0, 8
	addi t4, t4, -1
	bnez t4, 22b
	ret
	.p2align 6
	.option pop
