// The functions of `src/internal/vg_dsa_setup_p.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_setup_p:
	.option push
	.option arch, +m, +c
	addi a7, s6, 256
	ld t0, 16(s6)
	slli t0, t0, 48
	srli t0, t0, 48
	srli t0, t0, 3
	slli s5, t0, 3
	addi s5, s5, 16
	addi s7, s11, 0
	ld s8, 16(s6)
	slli s8, s8, 48
	srli s8, s8, 48
	add t3, a7, s5
	addi t3, t3, -16
	addi a5, zero, 0
	sd a5, 0(t3)
	addi t3, a7, 0
	addi t5, t0, 0
	addi t6, zero, 0
20:
	sd t6, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 20b
	add t4, a7, s8
	addi t4, t4, -1
	addi a0, s7, 0
	addi t5, s8, 0
21:
	lbu t6, 0(a0)
	sb t6, 0(t4)
	addi a0, a0, 1
	addi t4, t4, -1
	addi t5, t5, -1
	bnez t5, 21b
	addi s8, ra, 0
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
	addi a2, a7, 0
	add a2, a2, s5
	addi a5, a7, 0
	add a5, a5, s5
	add a5, a5, s5
	addi a6, a7, 0
	add a6, a6, s5
	add a6, a6, s5
	add a6, a6, s5
	slli t3, t0, 3
	add t3, t3, a7
	addi t3, t3, -8
	ld s0, 0(t3)
	beqz s0, 22f
	addi t3, zero, 4
	bltu t0, t3, 24f
	slli t3, t0, 3
	add t3, t3, a7
	addi t3, t3, -8
	ld a0, 0(t3)
	addi a1, zero, 0
	addi t5, zero, 63
26:
	srli s1, a0, 63
	xori s1, s1, 1
	sll a0, a0, s1
	add a1, a1, s1
	addi t5, t5, -1
	bnez t5, 26b
	addi a0, zero, 1
	sll a0, a0, a1
	slli t3, t0, 3
	add t3, t3, a7
	addi t3, t3, -24
	ld s2, 16(t3)
	ld s3, 8(t3)
	sll s2, s2, a1
	mulhu s4, s3, a0
	add s2, s2, s4
	mul s3, s3, a0
	ld s1, 0(t3)
	mulhu s1, s1, a0
	add s3, s3, s1
	sd a0, 0(a6)
	sd s2, 8(a6)
	sd s3, 24(a6)
	addi a4, zero, 0
	addi s3, zero, -1
	sub s3, s3, s2
	addi s4, zero, 0
	addi t5, zero, 64
27:
	srli s1, s3, 63
	slli s3, s3, 1
	ori s3, s3, 1
	sltu a0, s3, s2
	xori a0, a0, 1
	or a0, a0, s1
	sub s1, a4, a0
	and s1, s1, s2
	sub s3, s3, s1
	slli s4, s4, 1
	or s4, s4, a0
	addi t5, t5, -1
	bnez t5, 27b
	sd s4, 16(a6)
	addi t3, a2, 0
	addi t5, t0, 0
	addi t6, zero, 0
28:
	sd t6, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 28b
	sd a4, 0(t3)
	addi a0, zero, 62
	sltu a0, a0, t0
	addi s1, zero, 125
	sltu s1, s1, t0
	add a0, a0, s1
	addi a0, a0, 1
	add a1, t0, a0
	addi a1, a1, 1
	slli s1, t0, 6
	add s1, s1, t0
	slli s2, a0, 6
	sub s2, s2, a0
	sub s1, s1, s2
	srli s2, s1, 6
	slli s2, s2, 3
	add s2, s2, a2
	andi s1, s1, 63
	addi s3, zero, 1
	sll s3, s3, s1
	sd s3, 0(s2)
29:
	slli t3, t0, 3
	add t3, t3, a2
	addi t3, t3, -16
	ld t4, 16(t3)
	ld t5, 8(t3)
	ld t6, 0(t3)
	ld a0, 0(a6)
	ld s2, 8(a6)
	ld s3, 16(a6)
	mul t4, t4, a0
	mulhu s1, t5, a0
	add t4, t4, s1
	mul t5, t5, a0
	mulhu s1, t6, a0
	add t5, t5, s1
	sub a3, s2, t4
	mul a0, s3, t4
	mulhu s1, s3, t4
	add a0, a0, t5
	sltu t6, a0, t5
	add s1, s1, t4
	add s1, s1, t6
	addi s1, s1, 1
	mul t6, s1, s2
	sub t6, t5, t6
	sltu s4, a0, t6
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
	ld a3, 0(a6)
	ld t6, 0(t3)
	addi a0, t3, -8
	ld a0, 0(a0)
	mul t6, t6, a3
	mulhu a0, a0, a3
	add t6, t6, a0
	ld a0, 24(a6)
	mul t3, s1, a0
	mulhu a3, s1, a0
	mul s3, s1, s2
	mulhu s4, s1, s2
	add s3, s3, a3
	sltu a3, s3, a3
	add s4, s4, a3
	sltu a3, t6, t3
	sub t6, t6, t3
	sltu t3, t5, s3
	sub t5, t5, s3
	sltu s3, t5, a3
	sub t5, t5, a3
	or a3, t3, s3
	sub t4, t4, s4
	sub t4, t4, a3
	srli a3, t4, 63
	sub s1, s1, a3
	sub a3, a4, a3
	and t3, a0, a3
	and s3, s2, a3
	add t6, t6, t3
	sltu t3, t6, t3
	add t5, t5, s3
	sltu s3, t5, s3
	add t5, t5, t3
	sltu t3, t5, t3
	or s3, s3, t3
	add t4, t4, s3
	srli a3, t4, 63
	sub s1, s1, a3
	sltu s4, a4, s1
	sub s1, s1, s4
	addi t6, zero, 0
	addi t3, a2, 0
	addi t4, a7, 0
	addi t5, t0, 0
	addi t2, zero, 0
	addi s4, zero, 0
210:
	ld s2, 0(t4)
	mul s3, s2, s1
	mulhu s2, s2, s1
	add s3, s3, t2
	sltu t2, s3, t2
	add t2, s2, t2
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
	bnez t5, 210b
	ld a0, 0(t3)
	sub s3, a0, t2
	sub s3, s3, s4
	srli a0, t6, 1
	slli a3, s3, 63
	or a0, a0, a3
	sd a0, 0(t3)
	addi a1, a1, -1
	bnez a1, 29b
	addi t3, a2, 0
	addi t4, a7, 0
	addi t5, t0, 0
	addi s4, zero, 0
	ld s2, 0(a2)
211:
	ld s3, 8(t3)
	srli s2, s2, 63
	slli a0, s3, 1
	or s2, s2, a0
	sd s2, 0(t3)
	ld a0, 0(t4)
	sltu a5, s2, a0
	sub s2, s2, a0
	sltu a3, s2, s4
	or s4, a5, a3
	addi s2, s3, 0
	addi t3, t3, 8
	addi t4, t4, 8
	addi t5, t5, -1
	bnez t5, 211b
	srli s2, s2, 63
	sd s2, 0(t3)
	sltu s4, s2, s4
	xori s4, s4, 1
	sub s1, a4, s4
	addi t3, a2, 0
	addi t4, a7, 0
	addi t5, t0, 0
	addi s4, zero, 0
212:
	ld s2, 0(t3)
	ld s3, 0(t4)
	and s3, s3, s1
	sltu a5, s2, s3
	sub s2, s2, s3
	sltu a3, s2, s4
	sub s2, s2, s4
	or s4, a5, a3
	sd s2, 0(t3)
	addi t3, t3, 8
	addi t4, t4, 8
	addi t5, t5, -1
	bnez t5, 212b
	ld s2, 0(t3)
	sub s2, s2, s4
	sd s2, 0(t3)
	j 25f
24:
	addi t3, a2, 0
	addi t5, t0, 0
	addi t6, zero, 0
213:
	sd t6, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 213b
	slli t3, t0, 3
	add t3, t3, a2
	addi t3, t3, -8
	addi a0, zero, 1
	sd a0, 0(t3)
	addi a1, t0, 64
214:
	addi t3, a5, 0
	addi t4, a2, 0
	addi t5, t0, 0
	addi s4, zero, 0
215:
	ld s2, 0(t4)
	slli s3, s2, 1
	add s3, s3, s4
	srli s4, s2, 63
	sd s3, 0(t3)
	addi t3, t3, 8
	addi t4, t4, 8
	addi t5, t5, -1
	bnez t5, 215b
	sd s4, 0(t3)
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a7, 0
	addi t5, t0, 0
	addi s4, zero, 0
216:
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
	bnez t5, 216b
	ld s2, 0(t3)
	sltu t6, s2, s4
	addi s1, zero, 0
	sub s4, s1, t6
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
217:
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
	bnez t5, 217b
	addi a1, a1, -1
	bnez a1, 214b
	addi s7, zero, 6
218:
	addi a3, a2, 0
	addi a4, a2, 0
	addi a0, t0, 0
	addi a1, t1, 0
	call {vg_bignum_mont_tail}
	addi s7, s7, -1
	bnez s7, 218b
25:
	j 23f
22:
	addi t3, a2, 0
	addi t5, t0, 0
	addi t6, zero, 0
219:
	sd t6, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 219b
	addi s0, zero, 1
	sd s0, 0(a2)
	slli a1, t0, 7
220:
	addi t3, a5, 0
	addi t4, a2, 0
	addi t5, t0, 0
	addi s4, zero, 0
221:
	ld s2, 0(t4)
	slli s3, s2, 1
	add s3, s3, s4
	srli s4, s2, 63
	sd s3, 0(t3)
	addi t3, t3, 8
	addi t4, t4, 8
	addi t5, t5, -1
	bnez t5, 221b
	sd s4, 0(t3)
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a7, 0
	addi t5, t0, 0
	addi s4, zero, 0
222:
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
	bnez t5, 222b
	ld s2, 0(t3)
	sltu t6, s2, s4
	addi s1, zero, 0
	sub s4, s1, t6
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
223:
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
	bnez t5, 223b
	addi a1, a1, -1
	bnez a1, 220b
23:
	addi ra, s8, 0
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
	addi t4, a7, 0
	add t4, t4, s5
	addi t5, t0, 2
224:
	ld s0, 0(t4)
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t4, t4, 8
	addi t5, t5, -1
	bnez t5, 224b
	ret
	.p2align 6
	.option pop
