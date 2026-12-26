// The functions of `src/internal/vg_bignum_pow_win.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_bignum_pow_win:
	.option push
	.option arch, +m, +c
	addi s8, ra, 0
	srli t0, s5, 3
	addi t0, t0, -2
	ld s3, 0(a7)
	addi a0, s3, 0
	mul s1, s3, a0
	addi s2, zero, 2
	sub s1, s2, s1
	mul a0, a0, s1
	mul s1, s3, a0
	addi s2, zero, 2
	sub s1, s2, s1
	mul a0, a0, s1
	mul s1, s3, a0
	addi s2, zero, 2
	sub s1, s2, s1
	mul a0, a0, s1
	mul s1, s3, a0
	addi s2, zero, 2
	sub s1, s2, s1
	mul a0, a0, s1
	mul s1, s3, a0
	addi s2, zero, 2
	sub s1, s2, s1
	mul a0, a0, s1
	addi s1, zero, 0
	sub t1, s1, a0
	andi t2, t0, 7
	addi t3, t0, -16
	addi t4, zero, 33
	sltu t3, t3, t4
	xori t3, t3, 1
	or t2, t2, t3
	srli t3, s10, 32
	or t2, t2, t3
	beqz t2, 20f
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	addi t5, t0, 0
	addi t6, zero, 0
22:
	sd t6, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 22b
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	addi a3, zero, 1
	sd a3, 0(t3)
	addi a2, a7, 0
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	addi a3, a7, 0
	add a3, a3, s5
	addi a4, a7, 0
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi a0, t0, 0
	addi a1, t1, 0
	call {vg_bignum_mont_tail}
	addi a2, a7, 0
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	addi a3, a7, 0
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	addi a4, a7, 0
	add a4, a4, s5
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi a0, t0, 0
	addi a1, t1, 0
	call {vg_bignum_mont_tail}
	addi s4, zero, -1
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi a2, a7, 0
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
23:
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
	bnez t5, 23b
	addi s7, zero, 2
24:
	addi a2, a7, 0
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	addi a3, a7, 0
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	addi a4, a7, 0
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi a0, t0, 0
	addi a1, t1, 0
	call {vg_bignum_mont_tail}
	addi s4, zero, -1
	addi t2, s7, 8
	mul t2, t2, s5
	add a2, t2, a7
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
25:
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
	bnez t5, 25b
	addi s7, s7, 1
	addi t2, s7, -16
	bnez t2, 24b
	addi s4, zero, -1
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi a2, a7, 0
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
26:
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
	bnez t5, 26b
	slli s10, s10, 3
27:
28:
	addi a2, a7, 0
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	addi a3, a7, 0
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi a0, t0, 0
	addi a1, t1, 0
	call {vg_bignum_mont_sqr}
	addi s10, s10, -1
	andi t2, s10, 3
	bnez t2, 28b
	lbu t6, 0(s9)
	srli t2, s10, 2
	andi t2, t2, 1
	slli a0, t2, 2
	srl t6, t6, a0
	andi t6, t6, 15
	xori t2, t2, 1
	add s9, s9, t2
	slli s4, t6, 60
	srai s4, s4, 63
	andi t5, t6, 7
	addi t4, zero, 1
	sll t4, t4, t5
	slli a0, t4, 63
	srai a0, a0, 63
	slli a1, t4, 62
	srai a1, a1, 63
	slli a2, t4, 61
	srai a2, a2, 63
	slli a3, t4, 60
	srai a3, a3, 63
	slli a4, t4, 59
	srai a4, a4, 63
	slli a5, t4, 58
	srai a5, a5, 63
	slli a6, t4, 57
	srai a6, a6, 63
	slli t2, t4, 56
	srai t2, t2, 63
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	addi t4, a7, 0
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	addi t5, t0, 1
	srli t5, t5, 1
29:
	ld ra, 0(t3)
	and ra, ra, a0
	ld s1, 8(t3)
	and s1, s1, a0
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a1
	or ra, ra, t6
	ld t6, 8(t3)
	and t6, t6, a1
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a2
	or ra, ra, t6
	ld t6, 8(t3)
	and t6, t6, a2
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a3
	or ra, ra, t6
	ld t6, 8(t3)
	and t6, t6, a3
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a4
	or ra, ra, t6
	ld t6, 8(t3)
	and t6, t6, a4
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a5
	or ra, ra, t6
	ld t6, 8(t3)
	and t6, t6, a5
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a6
	or ra, ra, t6
	ld t6, 8(t3)
	and t6, t6, a6
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, t2
	or ra, ra, t6
	ld t6, 8(t3)
	and t6, t6, t2
	or s1, s1, t6
	add t3, t3, s5
	ld s2, 0(t3)
	and s2, s2, a0
	ld s3, 8(t3)
	and s3, s3, a0
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a1
	or s2, s2, t6
	ld t6, 8(t3)
	and t6, t6, a1
	or s3, s3, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a2
	or s2, s2, t6
	ld t6, 8(t3)
	and t6, t6, a2
	or s3, s3, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a3
	or s2, s2, t6
	ld t6, 8(t3)
	and t6, t6, a3
	or s3, s3, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a4
	or s2, s2, t6
	ld t6, 8(t3)
	and t6, t6, a4
	or s3, s3, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a5
	or s2, s2, t6
	ld t6, 8(t3)
	and t6, t6, a5
	or s3, s3, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a6
	or s2, s2, t6
	ld t6, 8(t3)
	and t6, t6, a6
	or s3, s3, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, t2
	or s2, s2, t6
	ld t6, 8(t3)
	and t6, t6, t2
	or s3, s3, t6
	add t3, t3, s5
	xor s2, s2, ra
	and s2, s2, s4
	xor ra, ra, s2
	xor s3, s3, s1
	and s3, s3, s4
	xor s1, s1, s3
	sd ra, 0(t4)
	sd s1, 8(t4)
	addi t4, t4, 16
	slli t6, s5, 4
	sub t3, t3, t6
	addi t3, t3, 16
	addi t5, t5, -1
	bnez t5, 29b
	addi a2, a7, 0
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	addi a3, a7, 0
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	addi a4, a7, 0
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi a0, t0, 0
	addi a1, t1, 0
	call {vg_bignum_mont_tail}
	bnez s10, 27b
	addi a2, a7, 0
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	addi a3, a7, 0
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	addi a4, a7, 0
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi a0, t0, 0
	addi a1, t1, 0
	call {vg_bignum_mont_tail}
	j 21f
20:
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	addi t5, t0, 0
	addi t6, zero, 0
210:
	sd t6, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 210b
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	addi a3, zero, 1
	sd a3, 0(t3)
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	srli t2, t0, 3
	addi a0, zero, 1
	sll a0, a0, t2
	sd a0, 0(t3)
	addi a2, a7, 0
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	addi a3, a7, 0
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	addi a4, a7, 0
	add a4, a4, s5
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi a0, t0, 0
	addi a1, t1, 0
	call {vg_bignum_mont_tail}
	addi a2, a7, 0
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	addi a3, a7, 0
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	addi a4, a7, 0
	add a4, a4, s5
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi a0, t0, 0
	addi a1, t1, 0
	call {vg_bignum_mont_tail}
	addi s4, zero, -1
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi a2, a7, 0
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
211:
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
	bnez t5, 211b
	addi s7, zero, 1
212:
	addi a2, a7, 0
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	addi a3, a7, 0
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	addi a4, a7, 0
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi a0, t0, 0
	addi a1, t1, 0
	call {vg_bignum_mont_tail}
	addi s4, zero, -1
	addi t2, s7, 8
	mul t2, t2, s5
	add a2, t2, a7
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
213:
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
	bnez t5, 213b
	addi s7, s7, 1
	addi t2, s7, -16
	bnez t2, 212b
	add t4, a7, s5
	add t4, t4, s5
	srli t2, s5, 3
	add t2, t2, s5
	addi t2, t2, -18
	addi a0, zero, 0
	add t4, t4, t2
	sd a0, 0(t4)
	sd a0, 8(t4)
	sd a0, 16(t4)
	add t4, t4, t2
	sd a0, 24(t4)
	sd a0, 32(t4)
	sd a0, 40(t4)
	addi s4, zero, -1
	addi a5, a7, 0
	addi a6, a7, 0
	addi a2, a7, 0
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
214:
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
	bnez t5, 214b
	slli t3, s5, 2
	add t3, t3, s5
	add t3, t3, a7
	add t5, t3, s5
	addi t5, t5, -16
	addi a0, zero, 0
	sd a0, 0(t5)
	srli t2, s5, 3
	add t2, t2, s5
	addi t2, t2, -18
	srli t5, t2, 3
	add t4, a7, s5
	add t4, t4, s5
	addi s4, zero, -1
	srli s4, s4, 7
	addi t2, zero, 0
215:
	srli a0, t2, 6
	slli a0, a0, 3
	add a0, a0, t3
	ld s1, 0(a0)
	ld s2, 8(a0)
	srl s1, s1, t2
	xori s3, t2, -1
	slli s2, s2, 1
	sll s2, s2, s3
	add s1, s1, s2
	and s1, s1, s4
	sd s1, 0(t4)
	addi t4, t4, 8
	addi t2, t2, 57
	addi t5, t5, -1
	bnez t5, 215b
	addi s4, zero, -1
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi a2, a7, 0
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
216:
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
	bnez t5, 216b
	slli t3, s5, 2
	add t3, t3, s5
	add t3, t3, a7
	add t5, t3, s5
	addi t5, t5, -16
	addi a0, zero, 0
	sd a0, 0(t5)
	srli t2, s5, 3
	add t2, t2, s5
	addi t2, t2, -18
	srli t5, t2, 3
	add t4, a7, s5
	add t4, t4, s5
	add t4, t4, t2
	addi t4, t4, 24
	addi s4, zero, -1
	srli s4, s4, 7
	addi t2, zero, 0
217:
	srli a0, t2, 6
	slli a0, a0, 3
	add a0, a0, t3
	ld s1, 0(a0)
	ld s2, 8(a0)
	srl s1, s1, t2
	xori s3, t2, -1
	slli s2, s2, 1
	sll s2, s2, s3
	add s1, s1, s2
	and s1, s1, s4
	sd s1, 0(t4)
	addi t4, t4, 8
	addi t2, t2, 57
	addi t5, t5, -1
	bnez t5, 217b
	slli s10, s10, 3
218:
219:
	srli t2, s5, 3
	add t2, t2, s5
	addi t2, t2, -18
	add t3, a7, s5
	add t3, t3, s5
	add a7, t3, t2
	addi a7, a7, 24
	add s5, a7, t2
	addi s5, s5, 24
	sub t2, s5, a7
	addi t2, t2, -24
	slli t2, t2, 1
	add t4, s5, t2
	addi t3, s5, 0
	addi a0, zero, 0
220:
	sd a0, 0(t3)
	sd a0, 8(t3)
	sd a0, 16(t3)
	addi t3, t3, 24
	bne t3, t4, 220b
	addi t4, zero, 0
221:
	add a2, a7, t4
	add a0, s5, t4
	add a0, a0, t4
	ld s2, 0(a2)
	ld s3, 8(a2)
	ld s4, 16(a2)
	addi a1, a2, 24
	slli t2, s2, 7
	slli t3, s3, 7
	slli t4, s4, 7
	mulhu s1, t2, s3
	mul ra, s2, s3
	slli t0, s1, 57
	sub ra, ra, t0
	mulhu a3, t2, s4
	mul a2, s2, s4
	slli t0, a3, 57
	sub a2, a2, t0
	mulhu a5, t3, s4
	mul a4, s3, s4
	slli t0, a5, 57
	sub a4, a4, t0
	ld t0, 8(a0)
	ld t5, 16(a0)
	ld t6, 32(a0)
	add t0, t0, ra
	add t5, t5, s1
	add t5, t5, a2
	add s7, a3, a4
	add t6, t6, a5
	sd t0, 8(a0)
	sd t5, 16(a0)
	sd t6, 32(a0)
	addi t5, zero, 0
	addi t6, zero, 0
	addi a0, a0, 24
222:
	mul ra, s4, t6
	mul s1, s3, t5
	mulhu a2, t3, t5
	ld a3, 0(a1)
	ld a4, 0(a0)
	mul a5, s2, a3
	mulhu a6, t4, t6
	add a2, a6, a2
	add ra, ra, s1
	mulhu s1, t2, a3
	add s1, a2, s1
	ld a2, 8(a0)
	mul a6, s4, t5
	slli t0, s1, 57
	add ra, ra, a5
	mul a5, s3, a3
	sub ra, ra, t0
	mulhu t0, t4, t5
	add a4, a4, s7
	add a5, a6, a5
	ld t6, 8(a1)
	add ra, a4, ra
	sd ra, 0(a0)
	mulhu ra, t3, a3
	mulhu a4, t2, t6
	mul a6, s2, t6
	add a5, a5, a6
	add ra, t0, ra
	mul a6, s4, a3
	add ra, ra, a4
	mulhu a3, t4, a3
	ld a4, 16(a0)
	slli t0, ra, 57
	sub a5, a5, t0
	mulhu t0, t3, t6
	add s1, a2, s1
	mul a2, s3, t6
	add s1, s1, a5
	sd s1, 8(a0)
	ld t5, 16(a1)
	mulhu s1, t2, t5
	add a2, a6, a2
	add a3, a3, t0
	mul a5, s2, t5
	add a2, a2, a5
	add s7, a3, s1
	add ra, a4, ra
	slli s1, s7, 57
	sub s1, a2, s1
	add ra, ra, s1
	sd ra, 16(a0)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a1, s5, 222b
	sub t2, s5, a7
	addi t2, t2, -24
	sub t4, a0, s5
	sub t4, t4, t2
	bne t4, t2, 221b
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
	addi a0, s5, 0
	sub t2, s5, a7
	addi t2, t2, -24
	addi a1, a7, 0
	add t3, a7, t2
223:
	ld s2, 0(a1)
	slli t2, s2, 7
	mulhu s1, t2, s2
	mul a5, s2, s2
	slli a2, s1, 57
	sub a5, a5, a2
	ld a3, 0(a0)
	ld a4, 8(a0)
	slli a3, a3, 1
	slli a4, a4, 1
	add a3, a3, t5
	add a3, a3, a5
	and a5, a3, t6
	srli t5, a3, 57
	sd a5, 0(a0)
	add a4, a4, s1
	add a4, a4, t5
	and a5, a4, t6
	srli t5, a4, 57
	sd a5, 8(a0)
	addi a0, a0, 16
	addi a1, a1, 8
	bne a1, t3, 223b
	addi a0, s5, 0
224:
	sub t2, s5, a7
	addi t2, t2, -24
	sub t2, a7, t2
	addi a1, t2, -24
	ld a4, 0(a1)
	ld a5, 8(a1)
	ld a6, 16(a1)
	addi t6, zero, -1
	srli t6, t6, 7
	ld ra, 0(a0)
	mul s2, ra, t1
	add ra, ra, t6
	slli t2, s2, 7
	and s2, s2, t6
	srli ra, ra, 57
	mulhu a3, t2, a4
	ld s1, 8(a0)
	add ra, ra, a3
	add ra, ra, s1
	mulhu a3, t2, a5
	mul a2, s2, a5
	slli t0, a3, 57
	sub a2, a2, t0
	add ra, ra, a2
	mul s3, ra, t1
	add ra, ra, t6
	slli t3, s3, 7
	and s3, s3, t6
	srli ra, ra, 57
	mulhu s1, t3, a4
	ld t5, 16(a0)
	add ra, ra, a3
	add ra, ra, t5
	add ra, ra, s1
	mulhu s7, t2, a6
	mul a2, s2, a6
	slli t0, s7, 57
	sub a2, a2, t0
	add ra, ra, a2
	mulhu a3, t3, a5
	mul a2, s3, a5
	slli t0, a3, 57
	sub a2, a2, t0
	add ra, ra, a2
	add s7, s7, a3
	mul s4, ra, t1
	add ra, ra, t6
	slli t4, s4, 7
	and s4, s4, t6
	srli ra, ra, 57
	mulhu a3, t4, a4
	add s7, s7, ra
	add s7, s7, a3
	addi t5, a6, 0
	addi t6, a5, 0
	addi a0, a0, 24
	addi a1, a1, 24
225:
	mul ra, s4, t6
	mul s1, s3, t5
	mulhu a2, t3, t5
	ld a3, 0(a1)
	ld a4, 0(a0)
	mul a5, s2, a3
	mulhu a6, t4, t6
	add a2, a6, a2
	add ra, ra, s1
	mulhu s1, t2, a3
	add s1, a2, s1
	ld a2, 8(a0)
	mul a6, s4, t5
	slli t0, s1, 57
	add ra, ra, a5
	mul a5, s3, a3
	sub ra, ra, t0
	mulhu t0, t4, t5
	add a4, a4, s7
	add a5, a6, a5
	ld t6, 8(a1)
	add ra, a4, ra
	sd ra, 0(a0)
	mulhu ra, t3, a3
	mulhu a4, t2, t6
	mul a6, s2, t6
	add a5, a5, a6
	add ra, t0, ra
	mul a6, s4, a3
	add ra, ra, a4
	mulhu a3, t4, a3
	ld a4, 16(a0)
	slli t0, ra, 57
	sub a5, a5, t0
	mulhu t0, t3, t6
	add s1, a2, s1
	mul a2, s3, t6
	add s1, s1, a5
	sd s1, 8(a0)
	ld t5, 16(a1)
	mulhu s1, t2, t5
	add a2, a6, a2
	add a3, a3, t0
	mul a5, s2, t5
	add a2, a2, a5
	add s7, a3, s1
	add ra, a4, ra
	slli s1, s7, 57
	sub s1, a2, s1
	add ra, ra, s1
	sd ra, 16(a0)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a1, a7, 225b
	sub t2, s5, a7
	addi t2, t2, -24
	sub a0, a0, t2
	add t3, s5, t2
	bne a0, t3, 224b
	sub t2, s5, a7
	addi t2, t2, -24
	add a0, s5, t2
	addi a1, a7, 0
	add t3, a0, t2
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
226:
	ld a2, 0(a0)
	add a2, a2, t5
	and s1, a2, t6
	srli t5, a2, 57
	sd s1, 0(a1)
	ld a2, 8(a0)
	add a2, a2, t5
	and s1, a2, t6
	srli t5, a2, 57
	sd s1, 8(a1)
	ld a2, 16(a0)
	add a2, a2, t5
	and s1, a2, t6
	srli t5, a2, 57
	sd s1, 16(a1)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a0, t3, 226b
	sub t2, s5, a7
	addi t2, t2, -24
	sub t3, a7, t2
	addi t3, t3, -24
	addi t4, zero, 57
	mul t2, t2, t4
	srli t2, t2, 6
	addi s5, t2, 16
	sub a7, t3, s5
	sub a7, a7, s5
	srli t0, s5, 3
	addi t0, t0, -2
	addi s10, s10, -1
	andi t2, s10, 3
	bnez t2, 219b
	lbu t6, 0(s9)
	srli t2, s10, 2
	andi t2, t2, 1
	slli a0, t2, 2
	srl t6, t6, a0
	andi t6, t6, 15
	xori t2, t2, 1
	add s9, s9, t2
	slli s4, t6, 60
	srai s4, s4, 63
	andi t5, t6, 7
	addi t4, zero, 1
	sll t4, t4, t5
	slli a0, t4, 63
	srai a0, a0, 63
	slli a1, t4, 62
	srai a1, a1, 63
	slli a2, t4, 61
	srai a2, a2, 63
	slli a3, t4, 60
	srai a3, a3, 63
	slli a4, t4, 59
	srai a4, a4, 63
	slli a5, t4, 58
	srai a5, a5, 63
	slli a6, t4, 57
	srai a6, a6, 63
	slli t2, t4, 56
	srai t2, t2, 63
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	addi t4, a7, 0
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	addi t5, t0, 1
	srli t5, t5, 1
227:
	ld ra, 0(t3)
	and ra, ra, a0
	ld s1, 8(t3)
	and s1, s1, a0
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a1
	or ra, ra, t6
	ld t6, 8(t3)
	and t6, t6, a1
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a2
	or ra, ra, t6
	ld t6, 8(t3)
	and t6, t6, a2
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a3
	or ra, ra, t6
	ld t6, 8(t3)
	and t6, t6, a3
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a4
	or ra, ra, t6
	ld t6, 8(t3)
	and t6, t6, a4
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a5
	or ra, ra, t6
	ld t6, 8(t3)
	and t6, t6, a5
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a6
	or ra, ra, t6
	ld t6, 8(t3)
	and t6, t6, a6
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, t2
	or ra, ra, t6
	ld t6, 8(t3)
	and t6, t6, t2
	or s1, s1, t6
	add t3, t3, s5
	ld s2, 0(t3)
	and s2, s2, a0
	ld s3, 8(t3)
	and s3, s3, a0
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a1
	or s2, s2, t6
	ld t6, 8(t3)
	and t6, t6, a1
	or s3, s3, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a2
	or s2, s2, t6
	ld t6, 8(t3)
	and t6, t6, a2
	or s3, s3, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a3
	or s2, s2, t6
	ld t6, 8(t3)
	and t6, t6, a3
	or s3, s3, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a4
	or s2, s2, t6
	ld t6, 8(t3)
	and t6, t6, a4
	or s3, s3, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a5
	or s2, s2, t6
	ld t6, 8(t3)
	and t6, t6, a5
	or s3, s3, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a6
	or s2, s2, t6
	ld t6, 8(t3)
	and t6, t6, a6
	or s3, s3, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, t2
	or s2, s2, t6
	ld t6, 8(t3)
	and t6, t6, t2
	or s3, s3, t6
	add t3, t3, s5
	xor s2, s2, ra
	and s2, s2, s4
	xor ra, ra, s2
	xor s3, s3, s1
	and s3, s3, s4
	xor s1, s1, s3
	sd ra, 0(t4)
	sd s1, 8(t4)
	addi t4, t4, 16
	slli t6, s5, 4
	sub t3, t3, t6
	addi t3, t3, 16
	addi t5, t5, -1
	bnez t5, 227b
	slli t3, s5, 2
	add t3, t3, s5
	add t3, t3, a7
	add t5, t3, s5
	addi t5, t5, -16
	addi a0, zero, 0
	sd a0, 0(t5)
	srli t2, s5, 3
	add t2, t2, s5
	addi t2, t2, -18
	srli t5, t2, 3
	add t4, a7, s5
	add t4, t4, s5
	add t4, t4, t2
	addi t4, t4, 24
	add t4, t4, t2
	addi t4, t4, 24
	add t4, t4, t2
	add t4, t4, t2
	addi s4, zero, -1
	srli s4, s4, 7
	addi t2, zero, 0
228:
	srli a0, t2, 6
	slli a0, a0, 3
	add a0, a0, t3
	ld s1, 0(a0)
	ld s2, 8(a0)
	srl s1, s1, t2
	xori s3, t2, -1
	slli s2, s2, 1
	sll s2, s2, s3
	add s1, s1, s2
	and s1, s1, s4
	sd s1, 0(t4)
	addi t4, t4, 8
	addi t2, t2, 57
	addi t5, t5, -1
	bnez t5, 228b
	srli t2, s5, 3
	add t2, t2, s5
	addi t2, t2, -18
	add t3, a7, s5
	add t3, t3, s5
	add a7, t3, t2
	addi a7, a7, 24
	add s5, a7, t2
	addi s5, s5, 24
	sub t2, s5, a7
	addi t2, t2, -24
	slli t2, t2, 1
	add t4, s5, t2
	addi t3, s5, 0
	addi a0, zero, 0
229:
	sd a0, 0(t3)
	sd a0, 8(t3)
	sd a0, 16(t3)
	addi t3, t3, 24
	bne t3, t4, 229b
	addi a0, s5, 0
230:
	sub t2, s5, a7
	addi t2, t2, -24
	slli t2, t2, 1
	add a2, a0, t2
	ld s2, 0(a2)
	ld s3, 8(a2)
	ld s4, 16(a2)
	slli t2, s2, 7
	slli t3, s3, 7
	slli t4, s4, 7
	addi t5, zero, 0
	addi t6, zero, 0
	addi s7, zero, 0
	addi a1, a7, 0
231:
	mul ra, s4, t6
	mul s1, s3, t5
	mulhu a2, t3, t5
	ld a3, 0(a1)
	ld a4, 0(a0)
	mul a5, s2, a3
	mulhu a6, t4, t6
	add a2, a6, a2
	add ra, ra, s1
	mulhu s1, t2, a3
	add s1, a2, s1
	ld a2, 8(a0)
	mul a6, s4, t5
	slli t0, s1, 57
	add ra, ra, a5
	mul a5, s3, a3
	sub ra, ra, t0
	mulhu t0, t4, t5
	add a4, a4, s7
	add a5, a6, a5
	ld t6, 8(a1)
	add ra, a4, ra
	sd ra, 0(a0)
	mulhu ra, t3, a3
	mulhu a4, t2, t6
	mul a6, s2, t6
	add a5, a5, a6
	add ra, t0, ra
	mul a6, s4, a3
	add ra, ra, a4
	mulhu a3, t4, a3
	ld a4, 16(a0)
	slli t0, ra, 57
	sub a5, a5, t0
	mulhu t0, t3, t6
	add s1, a2, s1
	mul a2, s3, t6
	add s1, s1, a5
	sd s1, 8(a0)
	ld t5, 16(a1)
	mulhu s1, t2, t5
	add a2, a6, a2
	add a3, a3, t0
	mul a5, s2, t5
	add a2, a2, a5
	add s7, a3, s1
	add ra, a4, ra
	slli s1, s7, 57
	sub s1, a2, s1
	add ra, ra, s1
	sd ra, 16(a0)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a1, s5, 231b
	sub t2, s5, a7
	addi t2, t2, -24
	sub a0, a0, t2
	add t3, s5, t2
	bne a0, t3, 230b
	sub t2, s5, a7
	addi t2, t2, -24
	addi a0, s5, 0
	addi a1, s5, 0
	slli t2, t2, 1
	add t3, a0, t2
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
232:
	ld a2, 0(a0)
	add a2, a2, t5
	and s1, a2, t6
	srli t5, a2, 57
	sd s1, 0(a1)
	ld a2, 8(a0)
	add a2, a2, t5
	and s1, a2, t6
	srli t5, a2, 57
	sd s1, 8(a1)
	ld a2, 16(a0)
	add a2, a2, t5
	and s1, a2, t6
	srli t5, a2, 57
	sd s1, 16(a1)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a0, t3, 232b
	addi a0, s5, 0
233:
	sub t2, s5, a7
	addi t2, t2, -24
	sub t2, a7, t2
	addi a1, t2, -24
	ld a4, 0(a1)
	ld a5, 8(a1)
	ld a6, 16(a1)
	addi t6, zero, -1
	srli t6, t6, 7
	ld ra, 0(a0)
	mul s2, ra, t1
	add ra, ra, t6
	slli t2, s2, 7
	and s2, s2, t6
	srli ra, ra, 57
	mulhu a3, t2, a4
	ld s1, 8(a0)
	add ra, ra, a3
	add ra, ra, s1
	mulhu a3, t2, a5
	mul a2, s2, a5
	slli t0, a3, 57
	sub a2, a2, t0
	add ra, ra, a2
	mul s3, ra, t1
	add ra, ra, t6
	slli t3, s3, 7
	and s3, s3, t6
	srli ra, ra, 57
	mulhu s1, t3, a4
	ld t5, 16(a0)
	add ra, ra, a3
	add ra, ra, t5
	add ra, ra, s1
	mulhu s7, t2, a6
	mul a2, s2, a6
	slli t0, s7, 57
	sub a2, a2, t0
	add ra, ra, a2
	mulhu a3, t3, a5
	mul a2, s3, a5
	slli t0, a3, 57
	sub a2, a2, t0
	add ra, ra, a2
	add s7, s7, a3
	mul s4, ra, t1
	add ra, ra, t6
	slli t4, s4, 7
	and s4, s4, t6
	srli ra, ra, 57
	mulhu a3, t4, a4
	add s7, s7, ra
	add s7, s7, a3
	addi t5, a6, 0
	addi t6, a5, 0
	addi a0, a0, 24
	addi a1, a1, 24
234:
	mul ra, s4, t6
	mul s1, s3, t5
	mulhu a2, t3, t5
	ld a3, 0(a1)
	ld a4, 0(a0)
	mul a5, s2, a3
	mulhu a6, t4, t6
	add a2, a6, a2
	add ra, ra, s1
	mulhu s1, t2, a3
	add s1, a2, s1
	ld a2, 8(a0)
	mul a6, s4, t5
	slli t0, s1, 57
	add ra, ra, a5
	mul a5, s3, a3
	sub ra, ra, t0
	mulhu t0, t4, t5
	add a4, a4, s7
	add a5, a6, a5
	ld t6, 8(a1)
	add ra, a4, ra
	sd ra, 0(a0)
	mulhu ra, t3, a3
	mulhu a4, t2, t6
	mul a6, s2, t6
	add a5, a5, a6
	add ra, t0, ra
	mul a6, s4, a3
	add ra, ra, a4
	mulhu a3, t4, a3
	ld a4, 16(a0)
	slli t0, ra, 57
	sub a5, a5, t0
	mulhu t0, t3, t6
	add s1, a2, s1
	mul a2, s3, t6
	add s1, s1, a5
	sd s1, 8(a0)
	ld t5, 16(a1)
	mulhu s1, t2, t5
	add a2, a6, a2
	add a3, a3, t0
	mul a5, s2, t5
	add a2, a2, a5
	add s7, a3, s1
	add ra, a4, ra
	slli s1, s7, 57
	sub s1, a2, s1
	add ra, ra, s1
	sd ra, 16(a0)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a1, a7, 234b
	sub t2, s5, a7
	addi t2, t2, -24
	sub a0, a0, t2
	add t3, s5, t2
	bne a0, t3, 233b
	sub t2, s5, a7
	addi t2, t2, -24
	add a0, s5, t2
	addi a1, a7, 0
	add t3, a0, t2
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
235:
	ld a2, 0(a0)
	add a2, a2, t5
	and s1, a2, t6
	srli t5, a2, 57
	sd s1, 0(a1)
	ld a2, 8(a0)
	add a2, a2, t5
	and s1, a2, t6
	srli t5, a2, 57
	sd s1, 8(a1)
	ld a2, 16(a0)
	add a2, a2, t5
	and s1, a2, t6
	srli t5, a2, 57
	sd s1, 16(a1)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a0, t3, 235b
	sub t2, s5, a7
	addi t2, t2, -24
	sub t3, a7, t2
	addi t3, t3, -24
	addi t4, zero, 57
	mul t2, t2, t4
	srli t2, t2, 6
	addi s5, t2, 16
	sub a7, t3, s5
	sub a7, a7, s5
	srli t0, s5, 3
	addi t0, t0, -2
	bnez s10, 218b
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	addi t5, t0, 0
	addi t6, zero, 0
236:
	sd t6, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 236b
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	addi a3, zero, 1
	sd a3, 0(t3)
	addi s4, zero, -1
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi a2, a7, 0
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
237:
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
	bnez t5, 237b
	slli t3, s5, 2
	add t3, t3, s5
	add t3, t3, a7
	add t5, t3, s5
	addi t5, t5, -16
	addi a0, zero, 0
	sd a0, 0(t5)
	srli t2, s5, 3
	add t2, t2, s5
	addi t2, t2, -18
	srli t5, t2, 3
	add t4, a7, s5
	add t4, t4, s5
	add t4, t4, t2
	addi t4, t4, 24
	add t4, t4, t2
	addi t4, t4, 24
	add t4, t4, t2
	add t4, t4, t2
	addi s4, zero, -1
	srli s4, s4, 7
	addi t2, zero, 0
238:
	srli a0, t2, 6
	slli a0, a0, 3
	add a0, a0, t3
	ld s1, 0(a0)
	ld s2, 8(a0)
	srl s1, s1, t2
	xori s3, t2, -1
	slli s2, s2, 1
	sll s2, s2, s3
	add s1, s1, s2
	and s1, s1, s4
	sd s1, 0(t4)
	addi t4, t4, 8
	addi t2, t2, 57
	addi t5, t5, -1
	bnez t5, 238b
	srli t2, s5, 3
	add t2, t2, s5
	addi t2, t2, -18
	add t3, a7, s5
	add t3, t3, s5
	add a7, t3, t2
	addi a7, a7, 24
	add s5, a7, t2
	addi s5, s5, 24
	sub t2, s5, a7
	addi t2, t2, -24
	slli t2, t2, 1
	add t4, s5, t2
	addi t3, s5, 0
	addi a0, zero, 0
239:
	sd a0, 0(t3)
	sd a0, 8(t3)
	sd a0, 16(t3)
	addi t3, t3, 24
	bne t3, t4, 239b
	addi a0, s5, 0
240:
	sub t2, s5, a7
	addi t2, t2, -24
	slli t2, t2, 1
	add a2, a0, t2
	ld s2, 0(a2)
	ld s3, 8(a2)
	ld s4, 16(a2)
	slli t2, s2, 7
	slli t3, s3, 7
	slli t4, s4, 7
	addi t5, zero, 0
	addi t6, zero, 0
	addi s7, zero, 0
	addi a1, a7, 0
241:
	mul ra, s4, t6
	mul s1, s3, t5
	mulhu a2, t3, t5
	ld a3, 0(a1)
	ld a4, 0(a0)
	mul a5, s2, a3
	mulhu a6, t4, t6
	add a2, a6, a2
	add ra, ra, s1
	mulhu s1, t2, a3
	add s1, a2, s1
	ld a2, 8(a0)
	mul a6, s4, t5
	slli t0, s1, 57
	add ra, ra, a5
	mul a5, s3, a3
	sub ra, ra, t0
	mulhu t0, t4, t5
	add a4, a4, s7
	add a5, a6, a5
	ld t6, 8(a1)
	add ra, a4, ra
	sd ra, 0(a0)
	mulhu ra, t3, a3
	mulhu a4, t2, t6
	mul a6, s2, t6
	add a5, a5, a6
	add ra, t0, ra
	mul a6, s4, a3
	add ra, ra, a4
	mulhu a3, t4, a3
	ld a4, 16(a0)
	slli t0, ra, 57
	sub a5, a5, t0
	mulhu t0, t3, t6
	add s1, a2, s1
	mul a2, s3, t6
	add s1, s1, a5
	sd s1, 8(a0)
	ld t5, 16(a1)
	mulhu s1, t2, t5
	add a2, a6, a2
	add a3, a3, t0
	mul a5, s2, t5
	add a2, a2, a5
	add s7, a3, s1
	add ra, a4, ra
	slli s1, s7, 57
	sub s1, a2, s1
	add ra, ra, s1
	sd ra, 16(a0)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a1, s5, 241b
	sub t2, s5, a7
	addi t2, t2, -24
	sub a0, a0, t2
	add t3, s5, t2
	bne a0, t3, 240b
	sub t2, s5, a7
	addi t2, t2, -24
	addi a0, s5, 0
	addi a1, s5, 0
	slli t2, t2, 1
	add t3, a0, t2
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
242:
	ld a2, 0(a0)
	add a2, a2, t5
	and s1, a2, t6
	srli t5, a2, 57
	sd s1, 0(a1)
	ld a2, 8(a0)
	add a2, a2, t5
	and s1, a2, t6
	srli t5, a2, 57
	sd s1, 8(a1)
	ld a2, 16(a0)
	add a2, a2, t5
	and s1, a2, t6
	srli t5, a2, 57
	sd s1, 16(a1)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a0, t3, 242b
	addi a0, s5, 0
243:
	sub t2, s5, a7
	addi t2, t2, -24
	sub t2, a7, t2
	addi a1, t2, -24
	ld a4, 0(a1)
	ld a5, 8(a1)
	ld a6, 16(a1)
	addi t6, zero, -1
	srli t6, t6, 7
	ld ra, 0(a0)
	mul s2, ra, t1
	add ra, ra, t6
	slli t2, s2, 7
	and s2, s2, t6
	srli ra, ra, 57
	mulhu a3, t2, a4
	ld s1, 8(a0)
	add ra, ra, a3
	add ra, ra, s1
	mulhu a3, t2, a5
	mul a2, s2, a5
	slli t0, a3, 57
	sub a2, a2, t0
	add ra, ra, a2
	mul s3, ra, t1
	add ra, ra, t6
	slli t3, s3, 7
	and s3, s3, t6
	srli ra, ra, 57
	mulhu s1, t3, a4
	ld t5, 16(a0)
	add ra, ra, a3
	add ra, ra, t5
	add ra, ra, s1
	mulhu s7, t2, a6
	mul a2, s2, a6
	slli t0, s7, 57
	sub a2, a2, t0
	add ra, ra, a2
	mulhu a3, t3, a5
	mul a2, s3, a5
	slli t0, a3, 57
	sub a2, a2, t0
	add ra, ra, a2
	add s7, s7, a3
	mul s4, ra, t1
	add ra, ra, t6
	slli t4, s4, 7
	and s4, s4, t6
	srli ra, ra, 57
	mulhu a3, t4, a4
	add s7, s7, ra
	add s7, s7, a3
	addi t5, a6, 0
	addi t6, a5, 0
	addi a0, a0, 24
	addi a1, a1, 24
244:
	mul ra, s4, t6
	mul s1, s3, t5
	mulhu a2, t3, t5
	ld a3, 0(a1)
	ld a4, 0(a0)
	mul a5, s2, a3
	mulhu a6, t4, t6
	add a2, a6, a2
	add ra, ra, s1
	mulhu s1, t2, a3
	add s1, a2, s1
	ld a2, 8(a0)
	mul a6, s4, t5
	slli t0, s1, 57
	add ra, ra, a5
	mul a5, s3, a3
	sub ra, ra, t0
	mulhu t0, t4, t5
	add a4, a4, s7
	add a5, a6, a5
	ld t6, 8(a1)
	add ra, a4, ra
	sd ra, 0(a0)
	mulhu ra, t3, a3
	mulhu a4, t2, t6
	mul a6, s2, t6
	add a5, a5, a6
	add ra, t0, ra
	mul a6, s4, a3
	add ra, ra, a4
	mulhu a3, t4, a3
	ld a4, 16(a0)
	slli t0, ra, 57
	sub a5, a5, t0
	mulhu t0, t3, t6
	add s1, a2, s1
	mul a2, s3, t6
	add s1, s1, a5
	sd s1, 8(a0)
	ld t5, 16(a1)
	mulhu s1, t2, t5
	add a2, a6, a2
	add a3, a3, t0
	mul a5, s2, t5
	add a2, a2, a5
	add s7, a3, s1
	add ra, a4, ra
	slli s1, s7, 57
	sub s1, a2, s1
	add ra, ra, s1
	sd ra, 16(a0)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a1, a7, 244b
	sub t2, s5, a7
	addi t2, t2, -24
	sub a0, a0, t2
	add t3, s5, t2
	bne a0, t3, 243b
	sub t2, s5, a7
	addi t2, t2, -24
	add a0, s5, t2
	addi a1, a7, 0
	add t3, a0, t2
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
245:
	ld a2, 0(a0)
	add a2, a2, t5
	and s1, a2, t6
	srli t5, a2, 57
	sd s1, 0(a1)
	ld a2, 8(a0)
	add a2, a2, t5
	and s1, a2, t6
	srli t5, a2, 57
	sd s1, 8(a1)
	ld a2, 16(a0)
	add a2, a2, t5
	and s1, a2, t6
	srli t5, a2, 57
	sd s1, 16(a1)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a0, t3, 245b
	sub t2, s5, a7
	addi t2, t2, -24
	sub t3, a7, t2
	addi t3, t3, -24
	addi t4, zero, 57
	mul t2, t2, t4
	srli t2, t2, 6
	addi s5, t2, 16
	sub a7, t3, s5
	sub a7, a7, s5
	srli t0, s5, 3
	addi t0, t0, -2
	srli t2, s5, 3
	add t2, t2, s5
	addi t2, t2, -18
	add t4, a7, s5
	add t4, t4, s5
	add t4, t4, t2
	addi t4, t4, 24
	slli t3, s5, 2
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, a7
	addi t6, zero, 0
	addi s4, zero, 57
	addi a2, zero, 1150
	addi t5, t0, 0
246:
	mul a3, t6, a2
	srli a3, a3, 16
	mul a4, a3, s4
	sub a4, t6, a4
	sub a5, s4, a4
	slli a3, a3, 3
	add a3, a3, t4
	ld s1, 0(a3)
	ld s2, 8(a3)
	ld s3, 16(a3)
	srl s1, s1, a4
	sll s2, s2, a5
	slli s3, s3, 57
	sll s3, s3, a5
	add s1, s1, s2
	add s1, s1, s3
	sd s1, 0(t3)
	addi t3, t3, 8
	addi t6, t6, 64
	addi t5, t5, -1
	bnez t5, 246b
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	addi t5, t0, 0
	addi t6, zero, 0
247:
	sd t6, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 247b
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	addi a3, zero, 1
	sd a3, 0(t3)
	addi a2, a7, 0
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	addi a3, a7, 0
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	addi a4, a7, 0
	add a4, a4, s5
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi a0, t0, 0
	addi a1, t1, 0
	call {vg_bignum_mont_tail}
	addi a2, a7, 0
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	add a2, a2, s5
	addi a3, a7, 0
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	add a3, a3, s5
	addi a4, a7, 0
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	add a4, a4, s5
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	addi a0, t0, 0
	addi a1, t1, 0
	call {vg_bignum_mont_tail}
21:
	addi ra, s8, 0
	ret
	.p2align 6
	.option pop
