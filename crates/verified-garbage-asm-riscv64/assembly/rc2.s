// The functions of `src/rc2.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rc2_cbc_init:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -608
	ld zero, 0(sp)
	addi a6, sp, 0
	addi t0, a1, -1
	srli t0, t0, 7
	bnez t0, 20f
	addi t0, a2, -1
	srli t0, t0, 10
	bnez t0, 22f
	addi t0, a4, -8
	bnez t0, 24f
	j 25f
24:
	addi a0, zero, 3
25:
	j 23f
22:
	addi a0, zero, 2
23:
	j 21f
20:
	addi a0, zero, 1
21:
	bnez t0, 26f
	sd ra, 512(a6)
	sd s7, 520(a6)
	addi s7, a6, 0
	lbu t0, 0(a3)
	lbu a7, 1(a3)
	slli a7, a7, 8
	or t0, t0, a7
	lbu a7, 2(a3)
	slli a7, a7, 16
	or t0, t0, a7
	lbu a7, 3(a3)
	slli a7, a7, 24
	or t0, t0, a7
	lbu t1, 4(a3)
	lbu a7, 5(a3)
	slli a7, a7, 8
	or t1, t1, a7
	lbu a7, 6(a3)
	slli a7, a7, 16
	or t1, t1, a7
	lbu a7, 7(a3)
	slli a7, a7, 24
	or t1, t1, a7
	slli t1, t1, 32
	or t0, t0, t1
	addi t2, a5, 128
	sb t0, 0(t2)
	srli a7, t0, 8
	sb a7, 1(t2)
	srli a7, t0, 16
	sb a7, 2(t2)
	srli a7, t0, 24
	sb a7, 3(t2)
	srli t1, t0, 32
	sb t1, 4(t2)
	srli a7, t1, 8
	sb a7, 5(t2)
	srli a7, t1, 16
	sb a7, 6(t2)
	srli a7, t1, 24
	sb a7, 7(t2)
	addi a3, a5, 0
	addi a4, a6, 0
	call {vg_rc2_expand_key}
	addi a0, zero, 0
	ld ra, 512(s7)
	ld s7, 520(s7)
26:
	addi t5, sp, 0
	addi t6, zero, 0
	addi t4, t5, 576
27:
	sd t6, 0(t5)
	sd t6, 8(t5)
	sd t6, 16(t5)
	sd t6, 24(t5)
	sd t6, 32(t5)
	sd t6, 40(t5)
	sd t6, 48(t5)
	sd t6, 56(t5)
	addi t5, t5, 64
	bne t5, t4, 27b
	addi sp, sp, 608
	addi t0, zero, 0
	addi sp, sp, -608
	ld zero, 0(sp)
	addi t1, sp, 0
	sd t0, 576(t1)
	sd t0, 584(t1)
	sd t0, 592(t1)
	sd t0, 600(t1)
	addi sp, sp, 608
	addi a1, zero, 0
	addi a2, zero, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	addi a7, zero, 0
	addi t0, zero, 0
	addi t1, zero, 0
	addi t2, zero, 0
	addi t3, zero, 0
	addi t4, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addiw a0, a0, 0
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop
