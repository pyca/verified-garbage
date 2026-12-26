// The functions of `src/internal/vg_miller_rabin_round.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_miller_rabin_round:
	.option push
	.option arch, +m, +c
	addi sp, sp, -96
	ld zero, 0(sp)
	addi t2, sp, 0
	sd s0, 0(t2)
	sd s1, 8(t2)
	sd s2, 16(t2)
	sd s3, 24(t2)
	sd s4, 32(t2)
	sd s5, 40(t2)
	sd s6, 48(t2)
	sd s7, 56(t2)
	sd s8, 64(t2)
	sd s9, 72(t2)
	sd s10, 80(t2)
	sd s11, 88(t2)
	addi a7, a0, 256
	ld t0, 48(a0)
	slli s5, t0, 3
	addi s5, s5, 16
	ld t1, 56(a0)
	addi t2, a7, -256
	sd ra, 184(t2)
	addi s11, zero, 0
	addi s4, zero, -1
	addi t2, s11, 11
	mul t2, t2, s5
	add a2, t2, a7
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
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
20:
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
	bnez t5, 20b
	addi s11, zero, 1
	addi s4, zero, -1
	addi t2, s11, 11
	mul t2, t2, s5
	add a2, t2, a7
	addi a5, a7, 0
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
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
21:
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
	bnez t5, 21b
	addi s4, zero, -1
	addi a5, a7, 0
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
22:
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
	bnez t5, 22b
	addi s11, zero, 2
23:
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
	addi s4, zero, -1
	addi t2, s11, 11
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
24:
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
	bnez t5, 24b
	addi s11, s11, 1
	addi t2, s11, -16
	bnez t2, 23b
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
	addi s6, zero, 0
	addi s9, t0, 0
	addi s8, a7, 0
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	add s8, s8, s5
	slli t2, t0, 3
	add s8, s8, t2
26:
	addi s8, s8, -8
	ld s7, 0(s8)
	addi s10, zero, 16
27:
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
	addi t3, a7, 0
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
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	addi t5, t0, 3
	srli t5, t5, 2
	addi s3, t0, -1
	andi s3, s3, 3
	addi s3, s3, 1
	slli s3, s3, 3
	addi a5, zero, 0
28:
	ld s1, 0(t3)
	ld s2, 0(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 8(t3)
	ld s2, 8(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 16(t3)
	ld s2, 16(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 24(t3)
	ld s2, 24(t4)
	xor s1, s1, s2
	or a5, a5, s1
	add t3, t3, s3
	add t4, t4, s3
	addi s3, zero, 32
	addi t5, t5, -1
	bnez t5, 28b
	addi s1, zero, 0
	sltu s1, s1, a5
	addi a3, s1, -1
	or s6, s6, a3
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
	addi t3, a7, 0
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
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	addi t5, t0, 3
	srli t5, t5, 2
	addi s3, t0, -1
	andi s3, s3, 3
	addi s3, s3, 1
	slli s3, s3, 3
	addi a5, zero, 0
29:
	ld s1, 0(t3)
	ld s2, 0(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 8(t3)
	ld s2, 8(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 16(t3)
	ld s2, 16(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 24(t3)
	ld s2, 24(t4)
	xor s1, s1, s2
	or a5, a5, s1
	add t3, t3, s3
	add t4, t4, s3
	addi s3, zero, 32
	addi t5, t5, -1
	bnez t5, 29b
	addi s1, zero, 0
	sltu s1, s1, a5
	addi a3, s1, -1
	or s6, s6, a3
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
	addi t3, a7, 0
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
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	addi t5, t0, 3
	srli t5, t5, 2
	addi s3, t0, -1
	andi s3, s3, 3
	addi s3, s3, 1
	slli s3, s3, 3
	addi a5, zero, 0
210:
	ld s1, 0(t3)
	ld s2, 0(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 8(t3)
	ld s2, 8(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 16(t3)
	ld s2, 16(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 24(t3)
	ld s2, 24(t4)
	xor s1, s1, s2
	or a5, a5, s1
	add t3, t3, s3
	add t4, t4, s3
	addi s3, zero, 32
	addi t5, t5, -1
	bnez t5, 210b
	addi s1, zero, 0
	sltu s1, s1, a5
	addi a3, s1, -1
	or s6, s6, a3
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
	addi t3, a7, 0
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
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	addi t5, t0, 3
	srli t5, t5, 2
	addi s3, t0, -1
	andi s3, s3, 3
	addi s3, s3, 1
	slli s3, s3, 3
	addi a5, zero, 0
211:
	ld s1, 0(t3)
	ld s2, 0(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 8(t3)
	ld s2, 8(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 16(t3)
	ld s2, 16(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 24(t3)
	ld s2, 24(t4)
	xor s1, s1, s2
	or a5, a5, s1
	add t3, t3, s3
	add t4, t4, s3
	addi s3, zero, 32
	addi t5, t5, -1
	bnez t5, 211b
	addi s1, zero, 0
	sltu s1, s1, a5
	addi a3, s1, -1
	or s6, s6, a3
	srli s11, s7, 60
	addi t6, s11, 0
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
212:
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
	bnez t5, 212b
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
	addi t3, a7, 0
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
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	addi t5, t0, 3
	srli t5, t5, 2
	addi s3, t0, -1
	andi s3, s3, 3
	addi s3, s3, 1
	slli s3, s3, 3
	addi a5, zero, 0
213:
	ld s1, 0(t3)
	ld s2, 0(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 8(t3)
	ld s2, 8(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 16(t3)
	ld s2, 16(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 24(t3)
	ld s2, 24(t4)
	xor s1, s1, s2
	or a5, a5, s1
	add t3, t3, s3
	add t4, t4, s3
	addi s3, zero, 32
	addi t5, t5, -1
	bnez t5, 213b
	addi s1, zero, 0
	sltu s1, s1, a5
	addi a3, s1, -1
	addi t3, a7, 0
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
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	addi t5, t0, 3
	srli t5, t5, 2
	addi s3, t0, -1
	andi s3, s3, 3
	addi s3, s3, 1
	slli s3, s3, 3
	addi a5, zero, 0
214:
	ld s1, 0(t3)
	ld s2, 0(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 8(t3)
	ld s2, 8(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 16(t3)
	ld s2, 16(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 24(t3)
	ld s2, 24(t4)
	xor s1, s1, s2
	or a5, a5, s1
	add t3, t3, s3
	add t4, t4, s3
	addi s3, zero, 32
	addi t5, t5, -1
	bnez t5, 214b
	addi s1, zero, 0
	sltu s1, s1, a5
	addi a4, s1, -1
	or a3, a3, a4
	addi t2, zero, 0
	sltu t3, t2, s11
	sub t3, t2, t3
	xor a3, a3, s6
	and a3, a3, t3
	xor s6, s6, a3
	slli s7, s7, 4
	addi s10, s10, -1
	bnez s10, 27b
	addi s9, s9, -1
	bnez s9, 26b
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
	addi t3, a7, 0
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
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	addi t5, t0, 3
	srli t5, t5, 2
	addi s3, t0, -1
	andi s3, s3, 3
	addi s3, s3, 1
	slli s3, s3, 3
	addi a5, zero, 0
215:
	ld s1, 0(t3)
	ld s2, 0(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 8(t3)
	ld s2, 8(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 16(t3)
	ld s2, 16(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 24(t3)
	ld s2, 24(t4)
	xor s1, s1, s2
	or a5, a5, s1
	add t3, t3, s3
	add t4, t4, s3
	addi s3, zero, 32
	addi t5, t5, -1
	bnez t5, 215b
	addi s1, zero, 0
	sltu s1, s1, a5
	addi a3, s1, -1
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	slli t2, t0, 3
	add t3, t3, t2
	ld t3, 0(t3)
	lui t4, 14
	addi t4, t4, -547
	slli t5, t4, 16
	or t4, t4, t5
	slli t5, t4, 32
	or t4, t4, t5
	and t3, t3, t4
	addi t2, zero, 0
	sltu t3, t2, t3
	sub t3, t2, t3
	and a3, a3, t3
	or s6, s6, a3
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
	addi t3, a7, 0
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
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	addi t5, t0, 3
	srli t5, t5, 2
	addi s3, t0, -1
	andi s3, s3, 3
	addi s3, s3, 1
	slli s3, s3, 3
	addi a5, zero, 0
216:
	ld s1, 0(t3)
	ld s2, 0(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 8(t3)
	ld s2, 8(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 16(t3)
	ld s2, 16(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 24(t3)
	ld s2, 24(t4)
	xor s1, s1, s2
	or a5, a5, s1
	add t3, t3, s3
	add t4, t4, s3
	addi s3, zero, 32
	addi t5, t5, -1
	bnez t5, 216b
	addi s1, zero, 0
	sltu s1, s1, a5
	addi a3, s1, -1
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	slli t2, t0, 3
	add t3, t3, t2
	ld t3, 0(t3)
	lui t4, 10
	addi t4, t4, -1639
	slli t5, t4, 16
	or t4, t4, t5
	slli t5, t4, 32
	or t4, t4, t5
	and t3, t3, t4
	addi t2, zero, 0
	sltu t3, t2, t3
	sub t3, t2, t3
	and a3, a3, t3
	or s6, s6, a3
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
	addi t3, a7, 0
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
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	add t4, t4, s5
	addi t5, t0, 3
	srli t5, t5, 2
	addi s3, t0, -1
	andi s3, s3, 3
	addi s3, s3, 1
	slli s3, s3, 3
	addi a5, zero, 0
217:
	ld s1, 0(t3)
	ld s2, 0(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 8(t3)
	ld s2, 8(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 16(t3)
	ld s2, 16(t4)
	xor s1, s1, s2
	or a5, a5, s1
	ld s1, 24(t3)
	ld s2, 24(t4)
	xor s1, s1, s2
	or a5, a5, s1
	add t3, t3, s3
	add t4, t4, s3
	addi s3, zero, 32
	addi t5, t5, -1
	bnez t5, 217b
	addi s1, zero, 0
	sltu s1, s1, a5
	addi a3, s1, -1
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	slli t2, t0, 3
	add t3, t3, t2
	ld t3, 0(t3)
	lui t4, 1
	addi t4, t4, 273
	slli t5, t4, 16
	or t4, t4, t5
	slli t5, t4, 32
	or t4, t4, t5
	and t3, t3, t4
	addi t2, zero, 0
	sltu t3, t2, t3
	sub t3, t2, t3
	and a3, a3, t3
	or s6, s6, a3
	addi t2, a7, -256
	ld ra, 184(t2)
	addi a0, zero, 1
	and a0, a0, s6
	addi t2, sp, 0
	ld s0, 0(t2)
	ld s1, 8(t2)
	ld s2, 16(t2)
	ld s3, 24(t2)
	ld s4, 32(t2)
	ld s5, 40(t2)
	ld s6, 48(t2)
	ld s7, 56(t2)
	ld s8, 64(t2)
	ld s9, 72(t2)
	ld s10, 80(t2)
	ld s11, 88(t2)
	addi sp, sp, 96
	ret
	.p2align 6
	.option pop
