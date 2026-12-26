// The functions of `src/internal/vg_bignum_mont_tail.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_bignum_mont_tail:
	.option push
	.option arch, +m, +c
	addi t0, a0, 0
	addi t1, a1, 0
	addi a1, t0, 0
	addi t3, a5, 0
	addi t5, t0, 1
	addi t6, zero, 0
	addi a0, a7, 0
	addi t4, a4, 0
20:
	sd t6, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 20b
21:
	ld t6, 0(a3)
	addi a3, a3, 8
	ld s3, 0(t4)
	ld s2, 0(a5)
	ld a6, 8(t4)
	ld a7, 8(a0)
	mul a4, t6, s3
	mulhu s3, t6, s3
	add s2, s2, a4
	sltu s4, s2, a4
	add a4, s3, s4
	mul t2, s2, t1
	ld s3, 0(a0)
	mul s1, t2, s3
	mulhu s3, t2, s3
	add s1, s1, s2
	sltu s4, s1, s2
	add s1, s3, s4
	addi t3, a5, 0
	addi t5, t0, -1
	andi t5, t5, 3
	beqz t5, 22f
23:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add a4, a4, a6
	sltu a6, a4, a6
	add s2, s2, a4
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu a4, s2, a4
	add s4, s4, s1
	add s3, s3, a6
	add a4, s3, a4
	ld a6, 16(t4)
	sltu s2, s1, s2
	add s2, a7, s2
	ld a7, 16(a0)
	sltu s3, s4, s1
	add s1, s2, s3
	sd s4, 0(t3)
	addi t3, t3, 8
	addi t4, t4, 8
	addi a0, a0, 8
	addi t5, t5, -1
	bnez t5, 23b
22:
	addi t5, t0, -1
	srli t5, t5, 2
	beqz t5, 24f
25:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add a4, a4, a6
	sltu a6, a4, a6
	add s2, s2, a4
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu a4, s2, a4
	add s4, s4, s1
	add s3, s3, a6
	add a4, s3, a4
	ld a6, 16(t4)
	sltu s2, s1, s2
	add s2, a7, s2
	ld a7, 16(a0)
	sltu s3, s4, s1
	add s1, s2, s3
	sd s4, 0(t3)
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 16(t3)
	add a4, a4, a6
	sltu a6, a4, a6
	add s2, s2, a4
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu a4, s2, a4
	add s4, s4, s1
	add s3, s3, a6
	add a4, s3, a4
	ld a6, 24(t4)
	sltu s2, s1, s2
	add s2, a7, s2
	ld a7, 24(a0)
	sltu s3, s4, s1
	add s1, s2, s3
	sd s4, 8(t3)
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 24(t3)
	add a4, a4, a6
	sltu a6, a4, a6
	add s2, s2, a4
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu a4, s2, a4
	add s4, s4, s1
	add s3, s3, a6
	add a4, s3, a4
	ld a6, 32(t4)
	sltu s2, s1, s2
	add s2, a7, s2
	ld a7, 32(a0)
	sltu s3, s4, s1
	add s1, s2, s3
	sd s4, 16(t3)
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 32(t3)
	add a4, a4, a6
	sltu a6, a4, a6
	add s2, s2, a4
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu a4, s2, a4
	add s4, s4, s1
	add s3, s3, a6
	add a4, s3, a4
	ld a6, 40(t4)
	sltu s2, s1, s2
	add s2, a7, s2
	ld a7, 40(a0)
	sltu s3, s4, s1
	add s1, s2, s3
	sd s4, 24(t3)
	addi t3, t3, 32
	addi t4, t4, 32
	addi a0, a0, 32
	addi t5, t5, -1
	bnez t5, 25b
24:
	ld s2, 8(t3)
	add a4, a4, s2
	sltu s4, a4, s2
	add a4, a4, s1
	sltu s3, a4, s1
	add s4, s4, s3
	sd a4, 0(t3)
	sd s4, 8(t3)
	slli s2, t0, 3
	addi s2, s2, -8
	sub a0, a0, s2
	sub t4, t4, s2
	addi a1, a1, -1
	bnez a1, 21b
	addi a4, t4, 0
	slli s2, t0, 3
	addi s2, s2, 16
	add a6, a5, s2
	slli s3, s2, 1
	sub a7, a5, s3
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a7, 0
	addi t5, t0, 0
	addi s4, zero, 0
26:
	ld s2, 0(t3)
	ld s3, 0(a0)
	sltu t6, s2, s3
	sub s2, s2, s3
	sltu s1, s2, s4
	sub s2, s2, s4
	or s4, t6, s1
	sd s2, 0(t4)
	addi t3, t3, 8
	addi t4, t4, 8
	addi a0, a0, 8
	addi t5, t5, -1
	bnez t5, 26b
	ld s2, 0(t3)
	sltu t6, s2, s4
	addi s1, zero, 0
	sub s4, s1, t6
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
27:
	ld s2, 0(t4)
	ld s3, 0(t3)
	xor s3, s3, s2
	and s3, s3, s4
	xor s3, s3, s2
	sd s3, 0(a0)
	addi t3, t3, 8
	addi t4, t4, 8
	addi a0, a0, 8
	addi t5, t5, -1
	bnez t5, 27b
	ret
	.p2align 6
	.option pop
