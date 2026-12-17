// The functions of `src/internal/vg_sm4_expand_key_core.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_expand_key_core:
	.option push
	.option arch, +m, +c
	addi sp, sp, -2032
	addi sp, sp, -1136
	ld zero, 0(sp)
	addi a2, sp, 0
	addi a5, a2, 0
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
	lbu t0, 0(a0)
	lbu t2, 1(a0)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(a0)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(a0)
	slli t2, t2, 24
	or t0, t0, t2
	lbu t3, 4(a0)
	lbu t2, 5(a0)
	slli t2, t2, 8
	or t3, t3, t2
	lbu t2, 6(a0)
	slli t2, t2, 16
	or t3, t3, t2
	lbu t2, 7(a0)
	slli t2, t2, 24
	or t3, t3, t2
	slli t3, t3, 32
	or t0, t0, t3
	lui t1, 328507
	addiw t1, t1, -1449
	slli t1, t1, 32
	lui t2, 813995
	addiw t2, t2, 419
	add t1, t1, t2
	xor t0, t0, t1
	sd t0, 768(a5)
	sd t0, 784(a5)
	sd t0, 800(a5)
	sd t0, 816(a5)
	sd t0, 832(a5)
	sd t0, 848(a5)
	sd t0, 864(a5)
	sd t0, 880(a5)
	sd t0, 896(a5)
	sd t0, 912(a5)
	sd t0, 928(a5)
	sd t0, 944(a5)
	sd t0, 960(a5)
	sd t0, 976(a5)
	sd t0, 992(a5)
	sd t0, 1008(a5)
	lbu t0, 8(a0)
	lbu t2, 9(a0)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 10(a0)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 11(a0)
	slli t2, t2, 24
	or t0, t0, t2
	lbu t3, 12(a0)
	lbu t2, 13(a0)
	slli t2, t2, 8
	or t3, t3, t2
	lbu t2, 14(a0)
	slli t2, t2, 16
	or t3, t3, t2
	lbu t2, 15(a0)
	slli t2, t2, 24
	or t3, t3, t2
	slli t3, t3, 32
	or t0, t0, t3
	lui t1, 901671
	addiw t1, t1, 179
	slli t1, t1, 32
	lui t2, 620824
	addiw t2, t2, -665
	add t1, t1, t2
	xor t0, t0, t1
	sd t0, 776(a5)
	sd t0, 792(a5)
	sd t0, 808(a5)
	sd t0, 824(a5)
	sd t0, 840(a5)
	sd t0, 856(a5)
	sd t0, 872(a5)
	sd t0, 888(a5)
	sd t0, 904(a5)
	sd t0, 920(a5)
	sd t0, 936(a5)
	sd t0, 952(a5)
	sd t0, 968(a5)
	sd t0, 984(a5)
	sd t0, 1000(a5)
	sd t0, 1016(a5)
	addi a0, ra, 0
	call {vg_sm4_expand_key_shared}
	addi ra, a0, 0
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
	addi t5, sp, 0
	addi t6, zero, 0
	addi t4, t5, 2032
	addi t4, t4, 1104
20:
	sd t6, 0(t5)
	sd t6, 8(t5)
	sd t6, 16(t5)
	sd t6, 24(t5)
	sd t6, 32(t5)
	sd t6, 40(t5)
	sd t6, 48(t5)
	sd t6, 56(t5)
	addi t5, t5, 64
	bne t5, t4, 20b
	sd t6, 0(t5)
	sd t6, 8(t5)
	sd t6, 16(t5)
	sd t6, 24(t5)
	addi sp, sp, 1136
	addi sp, sp, 2032
	ret
	.p2align 6
	.option pop
