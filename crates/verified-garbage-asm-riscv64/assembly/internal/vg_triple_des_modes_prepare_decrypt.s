// The functions of `src/internal/vg_triple_des_modes_prepare_decrypt.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_modes_prepare_decrypt:
	.option push
	.option arch, +m, +c
	addi t2, a0, 0
	addi t0, s4, 936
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
	addi t0, t0, -8
	addi t4, t4, -1
	bnez t4, 20b
	addi t0, s4, 688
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
	addi t0, t0, 8
	addi t4, t4, -1
	bnez t4, 21b
	addi t0, s4, 680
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
	addi t0, t0, -8
	addi t4, t4, -1
	bnez t4, 22b
	addi t5, a4, 0
	addi a4, s4, 48
	lui t0, 0
	addiw t0, t0, 1
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 896(a4)
	lui t0, 16
	addiw t0, t0, -1
	slli t0, t0, 32
	lui t1, 16
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 904(a4)
	lui t0, 4080
	addiw t0, t0, 255
	slli t0, t0, 32
	lui t1, 4080
	addiw t1, t1, 255
	add t0, t0, t1
	sd t0, 912(a4)
	lui t0, 61681
	addiw t0, t0, -241
	slli t0, t0, 32
	lui t1, 61681
	addiw t1, t1, -241
	add t0, t0, t1
	sd t0, 920(a4)
	lui t0, 209715
	addiw t0, t0, 819
	slli t0, t0, 32
	lui t1, 209715
	addiw t1, t1, 819
	add t0, t0, t1
	sd t0, 928(a4)
	lui t0, 349525
	addiw t0, t0, 1365
	slli t0, t0, 32
	lui t1, 349525
	addiw t1, t1, 1365
	add t0, t0, t1
	sd t0, 936(a4)
	addi a4, t5, 0
	ret
	.p2align 6
	.option pop
