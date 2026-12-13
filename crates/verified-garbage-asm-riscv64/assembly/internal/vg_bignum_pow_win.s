// The functions of `src/internal/vg_bignum_pow_win.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_bignum_pow_win:
	.option push
	.option arch, +m, +c
	srli t0, s5, 3
	addi t0, t0, -2
	ld s3, 0(a7)
	addi s0, s3, 0
	mul s1, s3, s0
	addi s2, zero, 2
	sub s1, s2, s1
	mul s0, s0, s1
	mul s1, s3, s0
	addi s2, zero, 2
	sub s1, s2, s1
	mul s0, s0, s1
	mul s1, s3, s0
	addi s2, zero, 2
	sub s1, s2, s1
	mul s0, s0, s1
	mul s1, s3, s0
	addi s2, zero, 2
	sub s1, s2, s1
	mul s0, s0, s1
	mul s1, s3, s0
	addi s2, zero, 2
	sub s1, s2, s1
	mul s0, s0, s1
	addi s1, zero, 0
	sub t1, s1, s0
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
	addi s0, zero, 0
22:
	sd s0, 0(t3)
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
	addi s0, zero, 1
	sd s0, 0(t3)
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
	addi sp, sp, -16
	sd ra, 8(sp)
	call {vg_bignum_mont_tail}
	ld ra, 8(sp)
	addi sp, sp, 16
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
	addi sp, sp, -16
	sd ra, 8(sp)
	call {vg_bignum_mont_tail}
	ld ra, 8(sp)
	addi sp, sp, 16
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
	addi sp, sp, -16
	sd ra, 8(sp)
	call {vg_bignum_mont_tail}
	ld ra, 8(sp)
	addi sp, sp, 16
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
	addi t3, a5, 0
	add t5, t0, t0
	addi t5, t5, 2
	addi s0, zero, 0
29:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 29b
	addi t3, a3, 0
	addi a1, t0, -1
	addi t2, a5, 8
210:
	ld s0, 0(t3)
	addi s1, zero, 0
	addi a0, t3, 8
	addi t4, t2, 0
	addi t5, a1, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 211f
212:
	ld s2, 0(t4)
	mul s3, s0, a7
	mulhu s4, s0, a7
	add s3, s3, s2
	add a4, s3, s1
	ld a7, 8(a0)
	sltu s1, a4, s1
	sd a4, 0(t4)
	mul a4, s0, a7
	sltu s2, s3, s2
	add s2, s4, s2
	add s2, s2, s1
	ld s3, 8(t4)
	add s4, a4, s3
	mulhu a4, s0, a7
	sltu s3, s4, s3
	add s4, s4, s2
	ld a7, 16(a0)
	add s3, a4, s3
	sd s4, 8(t4)
	sltu s2, s4, s2
	add s1, s3, s2
	ld s2, 16(t4)
	mul s3, s0, a7
	mulhu s4, s0, a7
	add s3, s3, s2
	add a4, s3, s1
	ld a7, 24(a0)
	sltu s1, a4, s1
	sd a4, 16(t4)
	mul a4, s0, a7
	sltu s2, s3, s2
	add s2, s4, s2
	add s2, s2, s1
	ld s3, 24(t4)
	add s4, a4, s3
	mulhu a4, s0, a7
	sltu s3, s4, s3
	add s4, s4, s2
	ld a7, 32(a0)
	add s3, a4, s3
	sd s4, 24(t4)
	sltu s2, s4, s2
	add s1, s3, s2
	ld s2, 32(t4)
	mul s3, s0, a7
	mulhu s4, s0, a7
	add s3, s3, s2
	add a4, s3, s1
	ld a7, 40(a0)
	sltu s1, a4, s1
	sd a4, 32(t4)
	mul a4, s0, a7
	sltu s2, s3, s2
	add s2, s4, s2
	add s2, s2, s1
	ld s3, 40(t4)
	add s4, a4, s3
	mulhu a4, s0, a7
	sltu s3, s4, s3
	add s4, s4, s2
	ld a7, 48(a0)
	add s3, a4, s3
	sd s4, 40(t4)
	sltu s2, s4, s2
	add s1, s3, s2
	ld s2, 48(t4)
	mul s3, s0, a7
	mulhu s4, s0, a7
	add s3, s3, s2
	add a4, s3, s1
	ld a7, 56(a0)
	sltu s1, a4, s1
	sd a4, 48(t4)
	mul a4, s0, a7
	sltu s2, s3, s2
	add s2, s4, s2
	add s2, s2, s1
	ld s3, 56(t4)
	add s4, a4, s3
	mulhu a4, s0, a7
	sltu s3, s4, s3
	add s4, s4, s2
	ld a7, 64(a0)
	add s3, a4, s3
	sd s4, 56(t4)
	sltu s2, s4, s2
	add s1, s3, s2
	addi t4, t4, 64
	addi a0, a0, 64
	addi t5, t5, -1
	bnez t5, 212b
211:
	beqz t6, 213f
214:
	ld s4, 0(t4)
	mul s3, s0, a7
	mulhu s2, s0, a7
	ld a7, 8(a0)
	add s3, s3, s4
	sltu s4, s3, s4
	add s2, s2, s4
	add s3, s3, s1
	sltu s4, s3, s1
	add s1, s2, s4
	sd s3, 0(t4)
	addi t4, t4, 8
	addi a0, a0, 8
	addi t6, t6, -1
	bnez t6, 214b
213:
	sd s1, 0(t4)
	addi t3, t3, 8
	addi t2, t2, 16
	addi a1, a1, -1
	bnez a1, 210b
	addi t3, a5, 0
	addi a0, a3, 0
	addi t5, t0, 0
	addi t2, zero, 0
	addi s1, zero, 0
215:
	ld s2, 0(t3)
	ld s3, 8(t3)
	srli s4, s2, 63
	slli s2, s2, 1
	add s2, s2, t2
	srli t2, s3, 63
	slli s3, s3, 1
	add s3, s3, s4
	ld s4, 0(a0)
	add s1, s1, s2
	sltu s2, s1, s2
	mul s0, s4, s4
	mulhu s4, s4, s4
	add s4, s4, s2
	add s0, s0, s1
	sltu s2, s0, s1
	add s4, s4, s2
	add s3, s3, s4
	sltu s1, s3, s4
	sd s0, 0(t3)
	sd s3, 8(t3)
	addi t3, t3, 16
	addi a0, a0, 8
	addi t5, t5, -1
	bnez t5, 215b
	addi t3, a5, 0
	addi t2, t0, 0
	addi a1, zero, 0
	slli s2, t0, 3
	addi s2, s2, 16
	slli s2, s2, 1
	sub a0, a5, s2
216:
	ld s0, 0(t3)
	mul s0, s0, t1
	addi s1, zero, 0
	addi t4, t3, 0
	addi t5, t0, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 217f
218:
	ld s2, 0(t4)
	mul s3, s0, a7
	mulhu s4, s0, a7
	add s3, s3, s2
	add a4, s3, s1
	ld a7, 8(a0)
	sltu s1, a4, s1
	sd a4, 0(t4)
	mul a4, s0, a7
	sltu s2, s3, s2
	add s2, s4, s2
	add s2, s2, s1
	ld s3, 8(t4)
	add s4, a4, s3
	mulhu a4, s0, a7
	sltu s3, s4, s3
	add s4, s4, s2
	ld a7, 16(a0)
	add s3, a4, s3
	sd s4, 8(t4)
	sltu s2, s4, s2
	add s1, s3, s2
	ld s2, 16(t4)
	mul s3, s0, a7
	mulhu s4, s0, a7
	add s3, s3, s2
	add a4, s3, s1
	ld a7, 24(a0)
	sltu s1, a4, s1
	sd a4, 16(t4)
	mul a4, s0, a7
	sltu s2, s3, s2
	add s2, s4, s2
	add s2, s2, s1
	ld s3, 24(t4)
	add s4, a4, s3
	mulhu a4, s0, a7
	sltu s3, s4, s3
	add s4, s4, s2
	ld a7, 32(a0)
	add s3, a4, s3
	sd s4, 24(t4)
	sltu s2, s4, s2
	add s1, s3, s2
	ld s2, 32(t4)
	mul s3, s0, a7
	mulhu s4, s0, a7
	add s3, s3, s2
	add a4, s3, s1
	ld a7, 40(a0)
	sltu s1, a4, s1
	sd a4, 32(t4)
	mul a4, s0, a7
	sltu s2, s3, s2
	add s2, s4, s2
	add s2, s2, s1
	ld s3, 40(t4)
	add s4, a4, s3
	mulhu a4, s0, a7
	sltu s3, s4, s3
	add s4, s4, s2
	ld a7, 48(a0)
	add s3, a4, s3
	sd s4, 40(t4)
	sltu s2, s4, s2
	add s1, s3, s2
	ld s2, 48(t4)
	mul s3, s0, a7
	mulhu s4, s0, a7
	add s3, s3, s2
	add a4, s3, s1
	ld a7, 56(a0)
	sltu s1, a4, s1
	sd a4, 48(t4)
	mul a4, s0, a7
	sltu s2, s3, s2
	add s2, s4, s2
	add s2, s2, s1
	ld s3, 56(t4)
	add s4, a4, s3
	mulhu a4, s0, a7
	sltu s3, s4, s3
	add s4, s4, s2
	ld a7, 64(a0)
	add s3, a4, s3
	sd s4, 56(t4)
	sltu s2, s4, s2
	add s1, s3, s2
	addi t4, t4, 64
	addi a0, a0, 64
	addi t5, t5, -1
	bnez t5, 218b
217:
	beqz t6, 219f
220:
	ld s4, 0(t4)
	mul s3, s0, a7
	mulhu s2, s0, a7
	ld a7, 8(a0)
	add s3, s3, s4
	sltu s4, s3, s4
	add s2, s2, s4
	add s3, s3, s1
	sltu s4, s3, s1
	add s1, s2, s4
	sd s3, 0(t4)
	addi t4, t4, 8
	addi a0, a0, 8
	addi t6, t6, -1
	bnez t6, 220b
219:
	ld s2, 0(t4)
	add s1, s1, s2
	sltu s3, s1, s2
	add s1, s1, a1
	sltu s2, s1, a1
	add a1, s3, s2
	sd s1, 0(t4)
	addi t3, t3, 8
	addi t2, t2, -1
	slli s2, t0, 3
	sub a0, a0, s2
	bnez t2, 216b
	slli s2, t0, 3
	addi s2, s2, 16
	slli s2, s2, 1
	sub a7, a5, s2
	slli t3, t0, 3
	add a5, a5, t3
	add t4, a5, t3
	sd a1, 0(t4)
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a7, 0
	addi t5, t0, 0
	addi s4, zero, 0
221:
	ld s2, 0(t3)
	ld s3, 0(a0)
	sltu s0, s2, s3
	sub s2, s2, s3
	sltu s1, s2, s4
	sub s2, s2, s4
	or s4, s0, s1
	sd s2, 0(t4)
	addi t3, t3, 8
	addi t4, t4, 8
	addi a0, a0, 8
	addi t5, t5, -1
	bnez t5, 221b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
222:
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
	bnez t5, 222b
	slli t3, t0, 3
	sub a5, a5, t3
	addi s10, s10, -1
	andi t2, s10, 3
	bnez t2, 28b
	lbu t6, 0(s9)
	srli t2, s10, 2
	andi t2, t2, 1
	slli s0, t2, 2
	srl t6, t6, s0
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
223:
	ld s0, 0(t3)
	and s0, s0, a0
	ld s1, 8(t3)
	and s1, s1, a0
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a1
	or s0, s0, t6
	ld t6, 8(t3)
	and t6, t6, a1
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a2
	or s0, s0, t6
	ld t6, 8(t3)
	and t6, t6, a2
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a3
	or s0, s0, t6
	ld t6, 8(t3)
	and t6, t6, a3
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a4
	or s0, s0, t6
	ld t6, 8(t3)
	and t6, t6, a4
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a5
	or s0, s0, t6
	ld t6, 8(t3)
	and t6, t6, a5
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a6
	or s0, s0, t6
	ld t6, 8(t3)
	and t6, t6, a6
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, t2
	or s0, s0, t6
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
	xor s2, s2, s0
	and s2, s2, s4
	xor s0, s0, s2
	xor s3, s3, s1
	and s3, s3, s4
	xor s1, s1, s3
	sd s0, 0(t4)
	sd s1, 8(t4)
	addi t4, t4, 16
	slli t6, s5, 4
	sub t3, t3, t6
	addi t3, t3, 16
	addi t5, t5, -1
	bnez t5, 223b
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
	addi sp, sp, -16
	sd ra, 8(sp)
	call {vg_bignum_mont_tail}
	ld ra, 8(sp)
	addi sp, sp, 16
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
	addi sp, sp, -16
	sd ra, 8(sp)
	call {vg_bignum_mont_tail}
	ld ra, 8(sp)
	addi sp, sp, 16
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
	addi s0, zero, 0
224:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 224b
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	addi s0, zero, 1
	sd s0, 0(t3)
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	srli t2, t0, 3
	addi s0, zero, 1
	sll s0, s0, t2
	sd s0, 0(t3)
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
	addi sp, sp, -16
	sd ra, 8(sp)
	call {vg_bignum_mont_tail}
	ld ra, 8(sp)
	addi sp, sp, 16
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
	addi sp, sp, -16
	sd ra, 8(sp)
	call {vg_bignum_mont_tail}
	ld ra, 8(sp)
	addi sp, sp, 16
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
225:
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
	bnez t5, 225b
	addi s7, zero, 1
226:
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
	addi sp, sp, -16
	sd ra, 8(sp)
	call {vg_bignum_mont_tail}
	ld ra, 8(sp)
	addi sp, sp, 16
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
227:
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
	bnez t5, 227b
	addi s7, s7, 1
	addi t2, s7, -16
	bnez t2, 226b
	add t4, a7, s5
	add t4, t4, s5
	srli t2, s5, 3
	add t2, t2, s5
	addi t2, t2, -18
	addi s0, zero, 0
	add t4, t4, t2
	sd s0, 0(t4)
	sd s0, 8(t4)
	sd s0, 16(t4)
	add t4, t4, t2
	sd s0, 24(t4)
	sd s0, 32(t4)
	sd s0, 40(t4)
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
228:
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
	bnez t5, 228b
	slli t3, s5, 2
	add t3, t3, s5
	add t3, t3, a7
	add t5, t3, s5
	addi t5, t5, -16
	addi s0, zero, 0
	sd s0, 0(t5)
	srli t2, s5, 3
	add t2, t2, s5
	addi t2, t2, -18
	srli t5, t2, 3
	add t4, a7, s5
	add t4, t4, s5
	addi s4, zero, -1
	srli s4, s4, 7
	addi t2, zero, 0
229:
	srli s0, t2, 6
	slli s0, s0, 3
	add s0, s0, t3
	ld s1, 0(s0)
	ld s2, 8(s0)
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
	bnez t5, 229b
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
230:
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
	bnez t5, 230b
	slli t3, s5, 2
	add t3, t3, s5
	add t3, t3, a7
	add t5, t3, s5
	addi t5, t5, -16
	addi s0, zero, 0
	sd s0, 0(t5)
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
231:
	srli s0, t2, 6
	slli s0, s0, 3
	add s0, s0, t3
	ld s1, 0(s0)
	ld s2, 8(s0)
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
	bnez t5, 231b
	slli s10, s10, 3
232:
233:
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
	addi s0, zero, 0
234:
	sd s0, 0(t3)
	sd s0, 8(t3)
	sd s0, 16(t3)
	addi t3, t3, 24
	bne t3, t4, 234b
	addi t4, zero, 0
235:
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
	mul s0, s2, s3
	slli t0, s1, 57
	sub s0, s0, t0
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
	add t0, t0, s0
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
236:
	mul s0, s4, t6
	mul s1, s3, t5
	mulhu a2, t3, t5
	ld a3, 0(a1)
	ld a4, 0(a0)
	mul a5, s2, a3
	mulhu a6, t4, t6
	add a2, a6, a2
	add s0, s0, s1
	mulhu s1, t2, a3
	add s1, a2, s1
	ld a2, 8(a0)
	mul a6, s4, t5
	slli t0, s1, 57
	add s0, s0, a5
	mul a5, s3, a3
	sub s0, s0, t0
	mulhu t0, t4, t5
	add a4, a4, s7
	add a5, a6, a5
	ld t6, 8(a1)
	add s0, a4, s0
	sd s0, 0(a0)
	mulhu s0, t3, a3
	mulhu a4, t2, t6
	mul a6, s2, t6
	add a5, a5, a6
	add s0, t0, s0
	mul a6, s4, a3
	add s0, s0, a4
	mulhu a3, t4, a3
	ld a4, 16(a0)
	slli t0, s0, 57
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
	add s0, a4, s0
	slli s1, s7, 57
	sub s1, a2, s1
	add s0, s0, s1
	sd s0, 16(a0)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a1, s5, 236b
	sub t2, s5, a7
	addi t2, t2, -24
	sub t4, a0, s5
	sub t4, t4, t2
	bne t4, t2, 235b
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
	addi a0, s5, 0
	sub t2, s5, a7
	addi t2, t2, -24
	addi a1, a7, 0
	add t3, a7, t2
237:
	ld s2, 0(a1)
	slli t2, s2, 7
	mulhu s1, t2, s2
	mul s0, s2, s2
	slli a2, s1, 57
	sub s0, s0, a2
	ld a3, 0(a0)
	ld a4, 8(a0)
	slli a3, a3, 1
	slli a4, a4, 1
	add a3, a3, t5
	add a3, a3, s0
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
	bne a1, t3, 237b
	addi a0, s5, 0
238:
	sub t2, s5, a7
	addi t2, t2, -24
	sub t2, a7, t2
	addi a1, t2, -24
	ld a4, 0(a1)
	ld a5, 8(a1)
	ld a6, 16(a1)
	addi t6, zero, -1
	srli t6, t6, 7
	ld s0, 0(a0)
	mul s2, s0, t1
	add s0, s0, t6
	slli t2, s2, 7
	and s2, s2, t6
	srli s0, s0, 57
	mulhu a3, t2, a4
	ld s1, 8(a0)
	add s0, s0, a3
	add s0, s0, s1
	mulhu a3, t2, a5
	mul a2, s2, a5
	slli t0, a3, 57
	sub a2, a2, t0
	add s0, s0, a2
	mul s3, s0, t1
	add s0, s0, t6
	slli t3, s3, 7
	and s3, s3, t6
	srli s0, s0, 57
	mulhu s1, t3, a4
	ld t5, 16(a0)
	add s0, s0, a3
	add s0, s0, t5
	add s0, s0, s1
	mulhu s7, t2, a6
	mul a2, s2, a6
	slli t0, s7, 57
	sub a2, a2, t0
	add s0, s0, a2
	mulhu a3, t3, a5
	mul a2, s3, a5
	slli t0, a3, 57
	sub a2, a2, t0
	add s0, s0, a2
	add s7, s7, a3
	mul s4, s0, t1
	add s0, s0, t6
	slli t4, s4, 7
	and s4, s4, t6
	srli s0, s0, 57
	mulhu a3, t4, a4
	add s7, s7, s0
	add s7, s7, a3
	addi t5, a6, 0
	addi t6, a5, 0
	addi a0, a0, 24
	addi a1, a1, 24
239:
	mul s0, s4, t6
	mul s1, s3, t5
	mulhu a2, t3, t5
	ld a3, 0(a1)
	ld a4, 0(a0)
	mul a5, s2, a3
	mulhu a6, t4, t6
	add a2, a6, a2
	add s0, s0, s1
	mulhu s1, t2, a3
	add s1, a2, s1
	ld a2, 8(a0)
	mul a6, s4, t5
	slli t0, s1, 57
	add s0, s0, a5
	mul a5, s3, a3
	sub s0, s0, t0
	mulhu t0, t4, t5
	add a4, a4, s7
	add a5, a6, a5
	ld t6, 8(a1)
	add s0, a4, s0
	sd s0, 0(a0)
	mulhu s0, t3, a3
	mulhu a4, t2, t6
	mul a6, s2, t6
	add a5, a5, a6
	add s0, t0, s0
	mul a6, s4, a3
	add s0, s0, a4
	mulhu a3, t4, a3
	ld a4, 16(a0)
	slli t0, s0, 57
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
	add s0, a4, s0
	slli s1, s7, 57
	sub s1, a2, s1
	add s0, s0, s1
	sd s0, 16(a0)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a1, a7, 239b
	sub t2, s5, a7
	addi t2, t2, -24
	sub a0, a0, t2
	add t3, s5, t2
	bne a0, t3, 238b
	sub t2, s5, a7
	addi t2, t2, -24
	add a0, s5, t2
	addi a1, a7, 0
	add t3, a0, t2
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
240:
	ld s0, 0(a0)
	add s0, s0, t5
	and s1, s0, t6
	srli t5, s0, 57
	sd s1, 0(a1)
	ld s0, 8(a0)
	add s0, s0, t5
	and s1, s0, t6
	srli t5, s0, 57
	sd s1, 8(a1)
	ld s0, 16(a0)
	add s0, s0, t5
	and s1, s0, t6
	srli t5, s0, 57
	sd s1, 16(a1)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a0, t3, 240b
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
	bnez t2, 233b
	lbu t6, 0(s9)
	srli t2, s10, 2
	andi t2, t2, 1
	slli s0, t2, 2
	srl t6, t6, s0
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
241:
	ld s0, 0(t3)
	and s0, s0, a0
	ld s1, 8(t3)
	and s1, s1, a0
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a1
	or s0, s0, t6
	ld t6, 8(t3)
	and t6, t6, a1
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a2
	or s0, s0, t6
	ld t6, 8(t3)
	and t6, t6, a2
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a3
	or s0, s0, t6
	ld t6, 8(t3)
	and t6, t6, a3
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a4
	or s0, s0, t6
	ld t6, 8(t3)
	and t6, t6, a4
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a5
	or s0, s0, t6
	ld t6, 8(t3)
	and t6, t6, a5
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, a6
	or s0, s0, t6
	ld t6, 8(t3)
	and t6, t6, a6
	or s1, s1, t6
	add t3, t3, s5
	ld t6, 0(t3)
	and t6, t6, t2
	or s0, s0, t6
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
	xor s2, s2, s0
	and s2, s2, s4
	xor s0, s0, s2
	xor s3, s3, s1
	and s3, s3, s4
	xor s1, s1, s3
	sd s0, 0(t4)
	sd s1, 8(t4)
	addi t4, t4, 16
	slli t6, s5, 4
	sub t3, t3, t6
	addi t3, t3, 16
	addi t5, t5, -1
	bnez t5, 241b
	slli t3, s5, 2
	add t3, t3, s5
	add t3, t3, a7
	add t5, t3, s5
	addi t5, t5, -16
	addi s0, zero, 0
	sd s0, 0(t5)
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
242:
	srli s0, t2, 6
	slli s0, s0, 3
	add s0, s0, t3
	ld s1, 0(s0)
	ld s2, 8(s0)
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
	bnez t5, 242b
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
	addi s0, zero, 0
243:
	sd s0, 0(t3)
	sd s0, 8(t3)
	sd s0, 16(t3)
	addi t3, t3, 24
	bne t3, t4, 243b
	addi a0, s5, 0
244:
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
245:
	mul s0, s4, t6
	mul s1, s3, t5
	mulhu a2, t3, t5
	ld a3, 0(a1)
	ld a4, 0(a0)
	mul a5, s2, a3
	mulhu a6, t4, t6
	add a2, a6, a2
	add s0, s0, s1
	mulhu s1, t2, a3
	add s1, a2, s1
	ld a2, 8(a0)
	mul a6, s4, t5
	slli t0, s1, 57
	add s0, s0, a5
	mul a5, s3, a3
	sub s0, s0, t0
	mulhu t0, t4, t5
	add a4, a4, s7
	add a5, a6, a5
	ld t6, 8(a1)
	add s0, a4, s0
	sd s0, 0(a0)
	mulhu s0, t3, a3
	mulhu a4, t2, t6
	mul a6, s2, t6
	add a5, a5, a6
	add s0, t0, s0
	mul a6, s4, a3
	add s0, s0, a4
	mulhu a3, t4, a3
	ld a4, 16(a0)
	slli t0, s0, 57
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
	add s0, a4, s0
	slli s1, s7, 57
	sub s1, a2, s1
	add s0, s0, s1
	sd s0, 16(a0)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a1, s5, 245b
	sub t2, s5, a7
	addi t2, t2, -24
	sub a0, a0, t2
	add t3, s5, t2
	bne a0, t3, 244b
	sub t2, s5, a7
	addi t2, t2, -24
	addi a0, s5, 0
	addi a1, s5, 0
	slli t2, t2, 1
	add t3, a0, t2
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
246:
	ld s0, 0(a0)
	add s0, s0, t5
	and s1, s0, t6
	srli t5, s0, 57
	sd s1, 0(a1)
	ld s0, 8(a0)
	add s0, s0, t5
	and s1, s0, t6
	srli t5, s0, 57
	sd s1, 8(a1)
	ld s0, 16(a0)
	add s0, s0, t5
	and s1, s0, t6
	srli t5, s0, 57
	sd s1, 16(a1)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a0, t3, 246b
	addi a0, s5, 0
247:
	sub t2, s5, a7
	addi t2, t2, -24
	sub t2, a7, t2
	addi a1, t2, -24
	ld a4, 0(a1)
	ld a5, 8(a1)
	ld a6, 16(a1)
	addi t6, zero, -1
	srli t6, t6, 7
	ld s0, 0(a0)
	mul s2, s0, t1
	add s0, s0, t6
	slli t2, s2, 7
	and s2, s2, t6
	srli s0, s0, 57
	mulhu a3, t2, a4
	ld s1, 8(a0)
	add s0, s0, a3
	add s0, s0, s1
	mulhu a3, t2, a5
	mul a2, s2, a5
	slli t0, a3, 57
	sub a2, a2, t0
	add s0, s0, a2
	mul s3, s0, t1
	add s0, s0, t6
	slli t3, s3, 7
	and s3, s3, t6
	srli s0, s0, 57
	mulhu s1, t3, a4
	ld t5, 16(a0)
	add s0, s0, a3
	add s0, s0, t5
	add s0, s0, s1
	mulhu s7, t2, a6
	mul a2, s2, a6
	slli t0, s7, 57
	sub a2, a2, t0
	add s0, s0, a2
	mulhu a3, t3, a5
	mul a2, s3, a5
	slli t0, a3, 57
	sub a2, a2, t0
	add s0, s0, a2
	add s7, s7, a3
	mul s4, s0, t1
	add s0, s0, t6
	slli t4, s4, 7
	and s4, s4, t6
	srli s0, s0, 57
	mulhu a3, t4, a4
	add s7, s7, s0
	add s7, s7, a3
	addi t5, a6, 0
	addi t6, a5, 0
	addi a0, a0, 24
	addi a1, a1, 24
248:
	mul s0, s4, t6
	mul s1, s3, t5
	mulhu a2, t3, t5
	ld a3, 0(a1)
	ld a4, 0(a0)
	mul a5, s2, a3
	mulhu a6, t4, t6
	add a2, a6, a2
	add s0, s0, s1
	mulhu s1, t2, a3
	add s1, a2, s1
	ld a2, 8(a0)
	mul a6, s4, t5
	slli t0, s1, 57
	add s0, s0, a5
	mul a5, s3, a3
	sub s0, s0, t0
	mulhu t0, t4, t5
	add a4, a4, s7
	add a5, a6, a5
	ld t6, 8(a1)
	add s0, a4, s0
	sd s0, 0(a0)
	mulhu s0, t3, a3
	mulhu a4, t2, t6
	mul a6, s2, t6
	add a5, a5, a6
	add s0, t0, s0
	mul a6, s4, a3
	add s0, s0, a4
	mulhu a3, t4, a3
	ld a4, 16(a0)
	slli t0, s0, 57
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
	add s0, a4, s0
	slli s1, s7, 57
	sub s1, a2, s1
	add s0, s0, s1
	sd s0, 16(a0)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a1, a7, 248b
	sub t2, s5, a7
	addi t2, t2, -24
	sub a0, a0, t2
	add t3, s5, t2
	bne a0, t3, 247b
	sub t2, s5, a7
	addi t2, t2, -24
	add a0, s5, t2
	addi a1, a7, 0
	add t3, a0, t2
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
249:
	ld s0, 0(a0)
	add s0, s0, t5
	and s1, s0, t6
	srli t5, s0, 57
	sd s1, 0(a1)
	ld s0, 8(a0)
	add s0, s0, t5
	and s1, s0, t6
	srli t5, s0, 57
	sd s1, 8(a1)
	ld s0, 16(a0)
	add s0, s0, t5
	and s1, s0, t6
	srli t5, s0, 57
	sd s1, 16(a1)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a0, t3, 249b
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
	bnez s10, 232b
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	addi t5, t0, 0
	addi s0, zero, 0
250:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 250b
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	addi s0, zero, 1
	sd s0, 0(t3)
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
251:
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
	bnez t5, 251b
	slli t3, s5, 2
	add t3, t3, s5
	add t3, t3, a7
	add t5, t3, s5
	addi t5, t5, -16
	addi s0, zero, 0
	sd s0, 0(t5)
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
252:
	srli s0, t2, 6
	slli s0, s0, 3
	add s0, s0, t3
	ld s1, 0(s0)
	ld s2, 8(s0)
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
	bnez t5, 252b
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
	addi s0, zero, 0
253:
	sd s0, 0(t3)
	sd s0, 8(t3)
	sd s0, 16(t3)
	addi t3, t3, 24
	bne t3, t4, 253b
	addi a0, s5, 0
254:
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
255:
	mul s0, s4, t6
	mul s1, s3, t5
	mulhu a2, t3, t5
	ld a3, 0(a1)
	ld a4, 0(a0)
	mul a5, s2, a3
	mulhu a6, t4, t6
	add a2, a6, a2
	add s0, s0, s1
	mulhu s1, t2, a3
	add s1, a2, s1
	ld a2, 8(a0)
	mul a6, s4, t5
	slli t0, s1, 57
	add s0, s0, a5
	mul a5, s3, a3
	sub s0, s0, t0
	mulhu t0, t4, t5
	add a4, a4, s7
	add a5, a6, a5
	ld t6, 8(a1)
	add s0, a4, s0
	sd s0, 0(a0)
	mulhu s0, t3, a3
	mulhu a4, t2, t6
	mul a6, s2, t6
	add a5, a5, a6
	add s0, t0, s0
	mul a6, s4, a3
	add s0, s0, a4
	mulhu a3, t4, a3
	ld a4, 16(a0)
	slli t0, s0, 57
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
	add s0, a4, s0
	slli s1, s7, 57
	sub s1, a2, s1
	add s0, s0, s1
	sd s0, 16(a0)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a1, s5, 255b
	sub t2, s5, a7
	addi t2, t2, -24
	sub a0, a0, t2
	add t3, s5, t2
	bne a0, t3, 254b
	sub t2, s5, a7
	addi t2, t2, -24
	addi a0, s5, 0
	addi a1, s5, 0
	slli t2, t2, 1
	add t3, a0, t2
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
256:
	ld s0, 0(a0)
	add s0, s0, t5
	and s1, s0, t6
	srli t5, s0, 57
	sd s1, 0(a1)
	ld s0, 8(a0)
	add s0, s0, t5
	and s1, s0, t6
	srli t5, s0, 57
	sd s1, 8(a1)
	ld s0, 16(a0)
	add s0, s0, t5
	and s1, s0, t6
	srli t5, s0, 57
	sd s1, 16(a1)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a0, t3, 256b
	addi a0, s5, 0
257:
	sub t2, s5, a7
	addi t2, t2, -24
	sub t2, a7, t2
	addi a1, t2, -24
	ld a4, 0(a1)
	ld a5, 8(a1)
	ld a6, 16(a1)
	addi t6, zero, -1
	srli t6, t6, 7
	ld s0, 0(a0)
	mul s2, s0, t1
	add s0, s0, t6
	slli t2, s2, 7
	and s2, s2, t6
	srli s0, s0, 57
	mulhu a3, t2, a4
	ld s1, 8(a0)
	add s0, s0, a3
	add s0, s0, s1
	mulhu a3, t2, a5
	mul a2, s2, a5
	slli t0, a3, 57
	sub a2, a2, t0
	add s0, s0, a2
	mul s3, s0, t1
	add s0, s0, t6
	slli t3, s3, 7
	and s3, s3, t6
	srli s0, s0, 57
	mulhu s1, t3, a4
	ld t5, 16(a0)
	add s0, s0, a3
	add s0, s0, t5
	add s0, s0, s1
	mulhu s7, t2, a6
	mul a2, s2, a6
	slli t0, s7, 57
	sub a2, a2, t0
	add s0, s0, a2
	mulhu a3, t3, a5
	mul a2, s3, a5
	slli t0, a3, 57
	sub a2, a2, t0
	add s0, s0, a2
	add s7, s7, a3
	mul s4, s0, t1
	add s0, s0, t6
	slli t4, s4, 7
	and s4, s4, t6
	srli s0, s0, 57
	mulhu a3, t4, a4
	add s7, s7, s0
	add s7, s7, a3
	addi t5, a6, 0
	addi t6, a5, 0
	addi a0, a0, 24
	addi a1, a1, 24
258:
	mul s0, s4, t6
	mul s1, s3, t5
	mulhu a2, t3, t5
	ld a3, 0(a1)
	ld a4, 0(a0)
	mul a5, s2, a3
	mulhu a6, t4, t6
	add a2, a6, a2
	add s0, s0, s1
	mulhu s1, t2, a3
	add s1, a2, s1
	ld a2, 8(a0)
	mul a6, s4, t5
	slli t0, s1, 57
	add s0, s0, a5
	mul a5, s3, a3
	sub s0, s0, t0
	mulhu t0, t4, t5
	add a4, a4, s7
	add a5, a6, a5
	ld t6, 8(a1)
	add s0, a4, s0
	sd s0, 0(a0)
	mulhu s0, t3, a3
	mulhu a4, t2, t6
	mul a6, s2, t6
	add a5, a5, a6
	add s0, t0, s0
	mul a6, s4, a3
	add s0, s0, a4
	mulhu a3, t4, a3
	ld a4, 16(a0)
	slli t0, s0, 57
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
	add s0, a4, s0
	slli s1, s7, 57
	sub s1, a2, s1
	add s0, s0, s1
	sd s0, 16(a0)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a1, a7, 258b
	sub t2, s5, a7
	addi t2, t2, -24
	sub a0, a0, t2
	add t3, s5, t2
	bne a0, t3, 257b
	sub t2, s5, a7
	addi t2, t2, -24
	add a0, s5, t2
	addi a1, a7, 0
	add t3, a0, t2
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
259:
	ld s0, 0(a0)
	add s0, s0, t5
	and s1, s0, t6
	srli t5, s0, 57
	sd s1, 0(a1)
	ld s0, 8(a0)
	add s0, s0, t5
	and s1, s0, t6
	srli t5, s0, 57
	sd s1, 8(a1)
	ld s0, 16(a0)
	add s0, s0, t5
	and s1, s0, t6
	srli t5, s0, 57
	sd s1, 16(a1)
	addi a0, a0, 24
	addi a1, a1, 24
	bne a0, t3, 259b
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
260:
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
	bnez t5, 260b
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	addi t5, t0, 0
	addi s0, zero, 0
261:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 261b
	addi t3, a7, 0
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	add t3, t3, s5
	addi s0, zero, 1
	sd s0, 0(t3)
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
	addi sp, sp, -16
	sd ra, 8(sp)
	call {vg_bignum_mont_tail}
	ld ra, 8(sp)
	addi sp, sp, 16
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
	addi sp, sp, -16
	sd ra, 8(sp)
	call {vg_bignum_mont_tail}
	ld ra, 8(sp)
	addi sp, sp, 16
21:
	ret
	.option pop
