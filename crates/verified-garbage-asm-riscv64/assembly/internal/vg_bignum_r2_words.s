// The functions of `src/internal/vg_bignum_r2_words.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_bignum_r2_words:
	.option push
	.option arch, +m, +c
	addi t0, a0, 0
	addi t1, a1, 0
	slli t3, t0, 3
	add t3, t3, a7
	addi t3, t3, -8
	ld s0, 0(t3)
	addi a1, zero, 0
	addi t5, zero, 63
20:
	srli s1, s0, 63
	xori s1, s1, 1
	sll s0, s0, s1
	add a1, a1, s1
	addi t5, t5, -1
	bnez t5, 20b
	addi s0, zero, 1
	sll s0, s0, a1
	slli t3, t0, 3
	add t3, t3, a7
	addi t3, t3, -24
	ld s2, 16(t3)
	ld s3, 8(t3)
	sll s2, s2, a1
	mulhu s4, s3, s0
	add s2, s2, s4
	mul s3, s3, s0
	ld s1, 0(t3)
	mulhu s1, s1, s0
	add s3, s3, s1
	sd s0, 0(a6)
	sd s2, 8(a6)
	sd s3, 24(a6)
	addi a4, zero, 0
	addi s3, zero, -1
	sub s3, s3, s2
	addi s4, zero, 0
	addi t5, zero, 64
21:
	srli s1, s3, 63
	slli s3, s3, 1
	ori s3, s3, 1
	sltu s0, s3, s2
	xori s0, s0, 1
	or s0, s0, s1
	sub s1, a4, s0
	and s1, s1, s2
	sub s3, s3, s1
	slli s4, s4, 1
	or s4, s4, s0
	addi t5, t5, -1
	bnez t5, 21b
	sd s4, 16(a6)
	addi t3, a2, 0
	addi t5, t0, 0
	addi s0, zero, 0
22:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 22b
	sd a4, 0(t3)
	addi s0, zero, 62
	sltu s0, s0, t0
	addi s1, zero, 125
	sltu s1, s1, t0
	add s0, s0, s1
	addi s0, s0, 1
	add a1, t0, s0
	addi a1, a1, 1
	slli s1, t0, 6
	add s1, s1, t0
	slli s2, s0, 6
	sub s2, s2, s0
	sub s1, s1, s2
	srli s2, s1, 6
	slli s2, s2, 3
	add s2, s2, a2
	andi s1, s1, 63
	addi s3, zero, 1
	sll s3, s3, s1
	sd s3, 0(s2)
23:
	slli t3, t0, 3
	add t3, t3, a2
	addi t3, t3, -16
	ld t4, 16(t3)
	ld t5, 8(t3)
	ld t6, 0(t3)
	ld s0, 0(a6)
	ld s2, 8(a6)
	ld s3, 16(a6)
	mul t4, t4, s0
	mulhu s1, t5, s0
	add t4, t4, s1
	mul t5, t5, s0
	mulhu s1, t6, s0
	add t5, t5, s1
	sub a3, s2, t4
	mul s0, s3, t4
	mulhu s1, s3, t4
	add s0, s0, t5
	sltu t6, s0, t5
	add s1, s1, t4
	add s1, s1, t6
	addi s1, s1, 1
	mul t6, s1, s2
	sub t6, t5, t6
	sltu s4, s0, t6
	sub s1, s1, s4
	sub s4, a4, s4
	and s4, s4, s2
	add t6, t6, s4
	sltu s4, t6, s2
	xori s4, s4, 1
	add s1, s1, s4
	sltu s4, a4, a3
	addi s4, s4, -1
	or s1, s1, s4
	ld s0, 0(a6)
	ld t6, 0(t3)
	addi a0, t3, -8
	ld a0, 0(a0)
	mul t6, t6, s0
	mulhu a0, a0, s0
	add t6, t6, a0
	ld a0, 24(a6)
	mul s0, s1, a0
	mulhu a3, s1, a0
	mul s3, s1, s2
	mulhu s4, s1, s2
	add s3, s3, a3
	sltu a3, s3, a3
	add s4, s4, a3
	sltu a3, t6, s0
	sub t6, t6, s0
	sltu s0, t5, s3
	sub t5, t5, s3
	sltu s3, t5, a3
	sub t5, t5, a3
	or a3, s0, s3
	sub t4, t4, s4
	sub t4, t4, a3
	srli a3, t4, 63
	sub s1, s1, a3
	sub a3, a4, a3
	and s0, a0, a3
	and s3, s2, a3
	add t6, t6, s0
	sltu s0, t6, s0
	add t5, t5, s3
	sltu s3, t5, s3
	add t5, t5, s0
	sltu s0, t5, s0
	or s3, s3, s0
	add t4, t4, s3
	srli a3, t4, 63
	sub s1, s1, a3
	sltu s4, a4, s1
	sub s1, s1, s4
	addi t6, zero, 0
	addi t3, a2, 0
	addi t4, a7, 0
	addi t5, t0, 0
	addi s0, zero, 0
	addi s4, zero, 0
24:
	ld s2, 0(t4)
	mul s3, s2, s1
	mulhu s2, s2, s1
	add s3, s3, s0
	sltu s0, s3, s0
	add s0, s2, s0
	ld a0, 0(t3)
	sltu s2, a0, s3
	sub s3, a0, s3
	sltu a3, s3, s4
	sub s3, s3, s4
	or s4, s2, a3
	srli a0, t6, 1
	slli a3, s3, 63
	or a0, a0, a3
	sd a0, 0(t3)
	addi t6, s3, 0
	addi t3, t3, 8
	addi t4, t4, 8
	addi t5, t5, -1
	bnez t5, 24b
	ld a0, 0(t3)
	sub s3, a0, s0
	sub s3, s3, s4
	srli a0, t6, 1
	slli a3, s3, 63
	or a0, a0, a3
	sd a0, 0(t3)
	addi a1, a1, -1
	bnez a1, 23b
	addi t3, a2, 0
	addi t4, a7, 0
	addi t5, t0, 0
	addi s4, zero, 0
	ld s2, 0(a2)
25:
	ld s3, 8(t3)
	srli s2, s2, 63
	slli a0, s3, 1
	or s2, s2, a0
	sd s2, 0(t3)
	ld a0, 0(t4)
	sltu s0, s2, a0
	sub s2, s2, a0
	sltu a3, s2, s4
	or s4, s0, a3
	addi s2, s3, 0
	addi t3, t3, 8
	addi t4, t4, 8
	addi t5, t5, -1
	bnez t5, 25b
	srli s2, s2, 63
	sd s2, 0(t3)
	sltu s4, s2, s4
	xori s4, s4, 1
	sub s1, a4, s4
	addi t3, a2, 0
	addi t4, a7, 0
	addi t5, t0, 0
	addi s4, zero, 0
26:
	ld s2, 0(t3)
	ld s3, 0(t4)
	and s3, s3, s1
	sltu s0, s2, s3
	sub s2, s2, s3
	sltu a3, s2, s4
	sub s2, s2, s4
	or s4, s0, a3
	sd s2, 0(t3)
	addi t3, t3, 8
	addi t4, t4, 8
	addi t5, t5, -1
	bnez t5, 26b
	ld s2, 0(t3)
	sub s2, s2, s4
	sd s2, 0(t3)
	ret
	.p2align 6
	.option pop
