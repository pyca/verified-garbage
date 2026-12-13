// The functions of `src/internal/vg_rsa_inverse_divsteps.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_inverse_divsteps:
	.option push
	.option arch, +m, +c
	addi t0, zero, 2
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	addi t1, zero, 8
	mul t1, t1, s10
	add t1, t1, s11
	addi t1, t1, 256
	addi t3, s8, 1
	srli t3, t3, 1
20:
	ld t5, 0(t1)
	sd t5, 0(t0)
	addi t0, t0, 8
	addi t1, t1, 8
	addi t3, t3, -1
	bnez t3, 20b
	addi t1, zero, 2
	mul t1, t1, s10
	add t1, t1, s11
	addi t1, t1, 256
	addi t3, s8, 1
	srli t3, t3, 1
	slli t3, t3, 3
	add t1, t1, t3
	addi t5, zero, 0
	sd t5, 0(t1)
	addi a4, zero, 2
	mul a4, a4, s10
	add a4, a4, s11
	addi a4, a4, 256
	ld t5, 0(a4)
	addi t6, t5, 0
	mul a5, t5, t6
	addi t4, zero, 2
	sub a5, t4, a5
	mul t6, t6, a5
	mul a5, t5, t6
	addi t4, zero, 2
	sub a5, t4, a5
	mul t6, t6, a5
	mul a5, t5, t6
	addi t4, zero, 2
	sub a5, t4, a5
	mul t6, t6, a5
	mul a5, t5, t6
	addi t4, zero, 2
	sub a5, t4, a5
	mul t6, t6, a5
	mul a5, t5, t6
	addi t4, zero, 2
	sub a5, t4, a5
	mul t6, t6, a5
	addi a5, zero, 0
	sub t1, a5, t6
	addi a4, zero, 9
	mul a4, a4, s10
	add a4, a4, s11
	addi a4, a4, 256
	sd t1, 40(a4)
	addi t0, zero, 4
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	addi t1, zero, 2
	mul t1, t1, s10
	add t1, t1, s11
	addi t1, t1, 256
	addi t3, s8, 1
	srli t3, t3, 1
	addi t3, t3, 1
21:
	ld t5, 0(t1)
	sd t5, 0(t0)
	addi t0, t0, 8
	addi t1, t1, 8
	addi t3, t3, -1
	bnez t3, 21b
	addi t0, zero, 0
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	ld a5, 0(t0)
	andi a5, a5, 1
	xori a5, a5, 1
	addi t0, zero, 5
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	addi t1, zero, 0
	mul t1, t1, s10
	add t1, t1, s11
	addi t1, t1, 256
	addi t2, zero, 2
	mul t2, t2, s10
	add t2, t2, s11
	addi t2, t2, 256
	addi t3, s8, 1
	srli t3, t3, 1
	addi t4, zero, 0
22:
	ld t5, 0(t2)
	mul t6, a5, t5
	mulhu t5, a5, t5
	ld a4, 0(t1)
	add t6, t6, a4
	sltu a4, t6, a4
	add t5, t5, a4
	add t6, t6, t4
	sltu a4, t6, t4
	add t4, t5, a4
	sd t6, 0(t0)
	addi t0, t0, 8
	addi t1, t1, 8
	addi t2, t2, 8
	addi t3, t3, -1
	bnez t3, 22b
	sd t4, 0(t0)
	addi t0, zero, 6
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	addi t3, s8, 1
	srli t3, t3, 1
	addi t3, t3, 1
	addi t5, zero, 0
23:
	sd t5, 0(t0)
	addi t0, t0, 8
	addi t3, t3, -1
	bnez t3, 23b
	addi t0, zero, 7
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	addi t3, s8, 1
	srli t3, t3, 1
	addi t3, t3, 1
	addi t5, zero, 0
24:
	sd t5, 0(t0)
	addi t0, t0, 8
	addi t3, t3, -1
	bnez t3, 24b
	addi t0, zero, 7
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	addi t5, zero, 1
	sd t5, 0(t0)
	addi t0, zero, 9
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	sd t5, 0(t0)
	addi t3, s8, 1
	srli t3, t3, 1
	add s7, t3, t3
	add s7, s7, t3
	addi s7, s7, 2
25:
	addi a4, zero, 9
	mul a4, a4, s10
	add a4, a4, s11
	addi a4, a4, 256
	sd ra, 8(a4)
	call {vg_rsa_divsteps59}
	addi a4, zero, 9
	mul a4, a4, s10
	add a4, a4, s11
	addi a4, a4, 256
	ld ra, 8(a4)
	addi a4, zero, 9
	mul a4, a4, s10
	add a4, a4, s11
	addi a4, a4, 256
	sd t6, 0(a4)
	sd t1, 8(a4)
	sd t2, 16(a4)
	sd t3, 24(a4)
	sd t4, 32(a4)
	addi t0, zero, 11
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	sd s0, 0(t0)
	sd s1, 8(t0)
	sd s2, 16(t0)
	sd s3, 24(t0)
	sd s4, 32(t0)
	sd s5, 40(t0)
	addi t0, zero, 12
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	sd s6, 0(t0)
	sd a0, 8(t0)
	sd a1, 16(t0)
	sd a2, 24(t0)
	sd a3, 32(t0)
	sd a6, 40(t0)
	addi a5, zero, 9
	mul a5, a5, s10
	add a5, a5, s11
	addi a5, a5, 256
	ld a5, 8(a5)
	addi a7, zero, 9
	mul a7, a7, s10
	add a7, a7, s11
	addi a7, a7, 256
	ld a7, 16(a7)
	addi s1, zero, 9
	mul s1, s1, s10
	add s1, s1, s11
	addi s1, s1, 256
	ld s1, 24(s1)
	addi s2, zero, 9
	mul s2, s2, s10
	add s2, s2, s11
	addi s2, s2, 256
	ld s2, 32(s2)
	srai s3, a5, 63
	srai s4, a7, 63
	srai s5, s1, 63
	addi t0, zero, 4
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	addi t1, zero, 5
	mul t1, t1, s10
	add t1, t1, s11
	addi t1, t1, 256
	addi t4, zero, 0
	addi a4, zero, 0
	addi a0, zero, 0
	addi a1, zero, 0
	srai s6, s2, 63
	ld t5, 0(t0)
	ld t6, 0(t1)
	mul t2, a5, t5
	add t4, t4, t2
	sltu t2, t4, t2
	add a4, a4, t2
	mulhu t2, a5, t5
	add a4, a4, t2
	and t2, s3, t5
	sub a4, a4, t2
	mul t2, a7, t6
	add t4, t4, t2
	sltu t2, t4, t2
	add a4, a4, t2
	mulhu t2, a7, t6
	add a4, a4, t2
	and t2, s4, t6
	sub a4, a4, t2
	mul t2, s1, t5
	add a0, a0, t2
	sltu t2, a0, t2
	add a1, a1, t2
	mulhu t2, s1, t5
	add a1, a1, t2
	and t2, s5, t5
	sub a1, a1, t2
	mul t2, s2, t6
	add a0, a0, t2
	sltu t2, a0, t2
	add a1, a1, t2
	mulhu t2, s2, t6
	add a1, a1, t2
	and t2, s6, t6
	sub a1, a1, t2
	srli a2, t4, 59
	addi t4, a4, 0
	srai a4, a4, 63
	srli a3, a0, 59
	addi a0, a1, 0
	srai a1, a1, 63
	addi t3, s8, 1
	srli t3, t3, 1
26:
	ld t5, 8(t0)
	ld t6, 8(t1)
	mul t2, a5, t5
	add t4, t4, t2
	sltu t2, t4, t2
	add a4, a4, t2
	mulhu t2, a5, t5
	add a4, a4, t2
	and t2, s3, t5
	sub a4, a4, t2
	mul t2, a7, t6
	add t4, t4, t2
	sltu t2, t4, t2
	add a4, a4, t2
	mulhu t2, a7, t6
	add a4, a4, t2
	and t2, s4, t6
	sub a4, a4, t2
	mul t2, s1, t5
	add a0, a0, t2
	sltu t2, a0, t2
	add a1, a1, t2
	mulhu t2, s1, t5
	add a1, a1, t2
	and t2, s5, t5
	sub a1, a1, t2
	mul t2, s2, t6
	add a0, a0, t2
	sltu t2, a0, t2
	add a1, a1, t2
	mulhu t2, s2, t6
	add a1, a1, t2
	and t2, s6, t6
	sub a1, a1, t2
	slli t2, t4, 5
	add t2, a2, t2
	sd t2, 0(t0)
	slli t2, a0, 5
	add t2, a3, t2
	sd t2, 0(t1)
	srli a2, t4, 59
	addi t4, a4, 0
	srai a4, a4, 63
	srli a3, a0, 59
	addi a0, a1, 0
	srai a1, a1, 63
	addi t0, t0, 8
	addi t1, t1, 8
	addi t3, t3, -1
	bnez t3, 26b
	slli t2, a2, 59
	srai t2, t2, 59
	sd t2, 0(t0)
	slli t2, a3, 59
	srai t2, t2, 59
	sd t2, 0(t1)
	addi t0, zero, 11
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	ld s0, 0(t0)
	ld s1, 8(t0)
	ld s2, 16(t0)
	ld s3, 24(t0)
	ld s4, 32(t0)
	ld s5, 40(t0)
	addi t0, zero, 12
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	ld s6, 0(t0)
	ld a0, 8(t0)
	ld a1, 16(t0)
	ld a2, 24(t0)
	ld a3, 32(t0)
	ld a6, 40(t0)
	addi t0, zero, 11
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	sd s0, 0(t0)
	sd s1, 8(t0)
	sd s2, 16(t0)
	sd s3, 24(t0)
	sd s4, 32(t0)
	sd s5, 40(t0)
	addi t0, zero, 12
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	sd s6, 0(t0)
	sd a0, 8(t0)
	sd a1, 16(t0)
	sd a2, 24(t0)
	sd a3, 32(t0)
	sd a6, 40(t0)
	addi a5, zero, 9
	mul a5, a5, s10
	add a5, a5, s11
	addi a5, a5, 256
	ld a5, 8(a5)
	addi a7, zero, 9
	mul a7, a7, s10
	add a7, a7, s11
	addi a7, a7, 256
	ld a7, 16(a7)
	addi s1, zero, 9
	mul s1, s1, s10
	add s1, s1, s11
	addi s1, s1, 256
	ld s1, 24(s1)
	addi s2, zero, 9
	mul s2, s2, s10
	add s2, s2, s11
	addi s2, s2, 256
	ld s2, 32(s2)
	srai s3, a5, 63
	srai s4, a7, 63
	srai s5, s1, 63
	addi t0, zero, 6
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	addi t1, zero, 7
	mul t1, t1, s10
	add t1, t1, s11
	addi t1, t1, 256
	addi t4, zero, 0
	addi a4, zero, 0
	addi a0, zero, 0
	addi a1, zero, 0
	addi t2, zero, 2
	mul t2, t2, s10
	add t2, t2, s11
	addi t2, t2, 256
	addi a6, zero, 0
	addi s0, zero, 0
	ld t5, 0(t0)
	ld t6, 0(t1)
	mul s6, a5, t5
	add t4, t4, s6
	sltu s6, t4, s6
	add a4, a4, s6
	mulhu s6, a5, t5
	add a4, a4, s6
	and s6, s3, t5
	sub a4, a4, s6
	mul s6, a7, t6
	add t4, t4, s6
	sltu s6, t4, s6
	add a4, a4, s6
	mulhu s6, a7, t6
	add a4, a4, s6
	and s6, s4, t6
	sub a4, a4, s6
	mul s6, s1, t5
	add a0, a0, s6
	sltu s6, a0, s6
	add a1, a1, s6
	mulhu s6, s1, t5
	add a1, a1, s6
	and s6, s5, t5
	sub a1, a1, s6
	mul s6, s2, t6
	add a0, a0, s6
	sltu s6, a0, s6
	add a1, a1, s6
	mulhu s6, s2, t6
	add a1, a1, s6
	srai s6, s2, 63
	and s6, s6, t6
	sub a1, a1, s6
	addi t5, zero, 9
	mul t5, t5, s10
	add t5, t5, s11
	addi t5, t5, 256
	ld t5, 40(t5)
	mul a2, t4, t5
	mul a3, a0, t5
	ld t5, 0(t2)
	mul s6, a2, t5
	add s6, s6, t4
	sltu t4, s6, t4
	mulhu t6, a2, t5
	add t6, t6, t4
	add t4, s6, a6
	sltu s6, t4, a6
	add a6, t6, s6
	mul s6, a3, t5
	add s6, s6, a0
	sltu a0, s6, a0
	mulhu t6, a3, t5
	add t6, t6, a0
	add a0, s6, s0
	sltu s6, a0, s0
	add s0, t6, s6
	addi t4, a4, 0
	srai a4, a4, 63
	addi a0, a1, 0
	srai a1, a1, 63
	addi t3, s8, 1
	srli t3, t3, 1
	addi t3, t3, -1
	beqz t3, 27f
28:
	ld t5, 8(t0)
	ld t6, 8(t1)
	mul s6, a5, t5
	add t4, t4, s6
	sltu s6, t4, s6
	add a4, a4, s6
	mulhu s6, a5, t5
	add a4, a4, s6
	and s6, s3, t5
	sub a4, a4, s6
	mul s6, a7, t6
	add t4, t4, s6
	sltu s6, t4, s6
	add a4, a4, s6
	mulhu s6, a7, t6
	add a4, a4, s6
	and s6, s4, t6
	sub a4, a4, s6
	mul s6, s1, t5
	add a0, a0, s6
	sltu s6, a0, s6
	add a1, a1, s6
	mulhu s6, s1, t5
	add a1, a1, s6
	and s6, s5, t5
	sub a1, a1, s6
	mul s6, s2, t6
	add a0, a0, s6
	sltu s6, a0, s6
	add a1, a1, s6
	mulhu s6, s2, t6
	add a1, a1, s6
	srai s6, s2, 63
	and s6, s6, t6
	sub a1, a1, s6
	ld t5, 8(t2)
	mul s6, a2, t5
	add s6, s6, t4
	sltu t4, s6, t4
	mulhu t6, a2, t5
	add t6, t6, t4
	add t4, s6, a6
	sltu s6, t4, a6
	add a6, t6, s6
	sd t4, 0(t0)
	mul s6, a3, t5
	add s6, s6, a0
	sltu a0, s6, a0
	mulhu t6, a3, t5
	add t6, t6, a0
	add a0, s6, s0
	sltu s6, a0, s0
	add s0, t6, s6
	sd a0, 0(t1)
	addi t4, a4, 0
	srai a4, a4, 63
	addi a0, a1, 0
	srai a1, a1, 63
	addi t0, t0, 8
	addi t1, t1, 8
	addi t2, t2, 8
	addi t3, t3, -1
	bnez t3, 28b
27:
	ld t5, 8(t0)
	ld t6, 8(t1)
	mul s6, a5, t5
	add t4, t4, s6
	sltu s6, t4, s6
	add a4, a4, s6
	mulhu s6, a5, t5
	add a4, a4, s6
	and s6, s3, t5
	sub a4, a4, s6
	mul s6, a7, t6
	add t4, t4, s6
	sltu s6, t4, s6
	add a4, a4, s6
	mulhu s6, a7, t6
	add a4, a4, s6
	and s6, s4, t6
	sub a4, a4, s6
	mul s6, s1, t5
	add a0, a0, s6
	sltu s6, a0, s6
	add a1, a1, s6
	mulhu s6, s1, t5
	add a1, a1, s6
	and s6, s5, t5
	sub a1, a1, s6
	mul s6, s2, t6
	add a0, a0, s6
	sltu s6, a0, s6
	add a1, a1, s6
	mulhu s6, s2, t6
	add a1, a1, s6
	srai s6, s2, 63
	and s6, s6, t6
	sub a1, a1, s6
	srai t5, t4, 63
	add t4, t4, a6
	sltu t6, t4, a6
	sd t4, 0(t0)
	add t5, t5, t6
	sd t5, 8(t0)
	srai t5, a0, 63
	add a0, a0, s0
	sltu t6, a0, s0
	sd a0, 0(t1)
	add t5, t5, t6
	sd t5, 8(t1)
	addi t0, zero, 11
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	ld s0, 0(t0)
	ld s1, 8(t0)
	ld s2, 16(t0)
	ld s3, 24(t0)
	ld s4, 32(t0)
	ld s5, 40(t0)
	addi t0, zero, 12
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	ld s6, 0(t0)
	ld a0, 8(t0)
	ld a1, 16(t0)
	ld a2, 24(t0)
	ld a3, 32(t0)
	ld a6, 40(t0)
	addi s7, s7, -1
	bnez s7, 25b
	addi a5, zero, 1
	addi t0, zero, 13
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	addi t1, zero, 6
	mul t1, t1, s10
	add t1, t1, s11
	addi t1, t1, 256
	addi t2, zero, 2
	mul t2, t2, s10
	add t2, t2, s11
	addi t2, t2, 256
	addi t3, s8, 1
	srli t3, t3, 1
	addi t3, t3, 1
	addi t4, zero, 0
29:
	ld t5, 0(t2)
	mul t6, a5, t5
	mulhu t5, a5, t5
	ld a4, 0(t1)
	add t6, t6, a4
	sltu a4, t6, a4
	add t5, t5, a4
	add t6, t6, t4
	sltu a4, t6, t4
	add t4, t5, a4
	sd t6, 0(t0)
	addi t0, t0, 8
	addi t1, t1, 8
	addi t2, t2, 8
	addi t3, t3, -1
	bnez t3, 29b
	addi t1, zero, 6
	mul t1, t1, s10
	add t1, t1, s11
	addi t1, t1, 256
	addi t3, s8, 1
	srli t3, t3, 1
	slli t3, t3, 3
	add t1, t1, t3
	ld t4, 0(t1)
	srai t4, t4, 63
	addi t0, zero, 6
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	addi t1, zero, 6
	mul t1, t1, s10
	add t1, t1, s11
	addi t1, t1, 256
	addi t2, zero, 13
	mul t2, t2, s10
	add t2, t2, s11
	addi t2, t2, 256
	addi t3, s8, 1
	srli t3, t3, 1
	addi t3, t3, 1
210:
	ld t5, 0(t1)
	ld t6, 0(t2)
	xor t6, t6, t5
	and t6, t6, t4
	xor t6, t6, t5
	sd t6, 0(t0)
	addi t0, t0, 8
	addi t1, t1, 8
	addi t2, t2, 8
	addi t3, t3, -1
	bnez t3, 210b
	addi t0, zero, 11
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	addi t1, zero, 6
	mul t1, t1, s10
	add t1, t1, s11
	addi t1, t1, 256
	addi t2, zero, 2
	mul t2, t2, s10
	add t2, t2, s11
	addi t2, t2, 256
	addi t3, s8, 1
	srli t3, t3, 1
	addi t3, t3, 1
	addi t4, zero, 0
211:
	ld t5, 0(t1)
	ld t6, 0(t2)
	sltu a4, t5, t6
	sub t5, t5, t6
	sltu t6, t5, t4
	sub t5, t5, t4
	or t4, a4, t6
	sd t5, 0(t0)
	addi t0, t0, 8
	addi t1, t1, 8
	addi t2, t2, 8
	addi t3, t3, -1
	bnez t3, 211b
	addi t0, zero, 6
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	addi t1, zero, 11
	mul t1, t1, s10
	add t1, t1, s11
	addi t1, t1, 256
	addi t2, zero, 6
	mul t2, t2, s10
	add t2, t2, s11
	addi t2, t2, 256
	addi t3, s8, 1
	srli t3, t3, 1
	addi t3, t3, 1
	addi t5, zero, 0
	sub t4, t5, t4
212:
	ld t5, 0(t1)
	ld t6, 0(t2)
	xor t6, t6, t5
	and t6, t6, t4
	xor t6, t6, t5
	sd t6, 0(t0)
	addi t0, t0, 8
	addi t1, t1, 8
	addi t2, t2, 8
	addi t3, t3, -1
	bnez t3, 212b
	addi t0, zero, 13
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	addi t1, zero, 2
	mul t1, t1, s10
	add t1, t1, s11
	addi t1, t1, 256
	addi t2, zero, 6
	mul t2, t2, s10
	add t2, t2, s11
	addi t2, t2, 256
	addi t3, s8, 1
	srli t3, t3, 1
	addi t3, t3, 1
	addi t4, zero, 0
213:
	ld t5, 0(t1)
	ld t6, 0(t2)
	sltu a4, t5, t6
	sub t5, t5, t6
	sltu t6, t5, t4
	sub t5, t5, t4
	or t4, a4, t6
	sd t5, 0(t0)
	addi t0, t0, 8
	addi t1, t1, 8
	addi t2, t2, 8
	addi t3, t3, -1
	bnez t3, 213b
	addi t1, zero, 4
	mul t1, t1, s10
	add t1, t1, s11
	addi t1, t1, 256
	addi t3, s8, 1
	srli t3, t3, 1
	slli t3, t3, 3
	add t1, t1, t3
	ld t4, 0(t1)
	srai t4, t4, 63
	addi t0, zero, 6
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	addi t1, zero, 6
	mul t1, t1, s10
	add t1, t1, s11
	addi t1, t1, 256
	addi t2, zero, 13
	mul t2, t2, s10
	add t2, t2, s11
	addi t2, t2, 256
	addi t3, s8, 1
	srli t3, t3, 1
	addi t3, t3, 1
214:
	ld t5, 0(t1)
	ld t6, 0(t2)
	xor t6, t6, t5
	and t6, t6, t4
	xor t6, t6, t5
	sd t6, 0(t0)
	addi t0, t0, 8
	addi t1, t1, 8
	addi t2, t2, 8
	addi t3, t3, -1
	bnez t3, 214b
	addi t0, zero, 11
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	addi t1, zero, 6
	mul t1, t1, s10
	add t1, t1, s11
	addi t1, t1, 256
	addi t2, zero, 2
	mul t2, t2, s10
	add t2, t2, s11
	addi t2, t2, 256
	addi t3, s8, 1
	srli t3, t3, 1
	addi t3, t3, 1
	addi t4, zero, 0
215:
	ld t5, 0(t1)
	ld t6, 0(t2)
	sltu a4, t5, t6
	sub t5, t5, t6
	sltu t6, t5, t4
	sub t5, t5, t4
	or t4, a4, t6
	sd t5, 0(t0)
	addi t0, t0, 8
	addi t1, t1, 8
	addi t2, t2, 8
	addi t3, t3, -1
	bnez t3, 215b
	addi t0, zero, 6
	mul t0, t0, s10
	add t0, t0, s11
	addi t0, t0, 256
	addi t1, zero, 11
	mul t1, t1, s10
	add t1, t1, s11
	addi t1, t1, 256
	addi t2, zero, 6
	mul t2, t2, s10
	add t2, t2, s11
	addi t2, t2, 256
	addi t3, s8, 1
	srli t3, t3, 1
	addi t3, t3, 1
	addi t5, zero, 0
	sub t4, t5, t4
216:
	ld t5, 0(t1)
	ld t6, 0(t2)
	xor t6, t6, t5
	and t6, t6, t4
	xor t6, t6, t5
	sd t6, 0(t0)
	addi t0, t0, 8
	addi t1, t1, 8
	addi t2, t2, 8
	addi t3, t3, -1
	bnez t3, 216b
	ret
	.p2align 6
	.option pop
