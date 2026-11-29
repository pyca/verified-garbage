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
	addi a1, t0, 0
	addi t3, a5, 0
	addi t5, t0, 1
	addi s0, zero, 0
	addi a0, a7, 0
23:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 23b
24:
	ld t6, 0(a3)
	addi a3, a3, 8
	ld s3, 0(a4)
	ld s2, 0(a5)
	ld a6, 8(a4)
	ld a7, 8(a0)
	mul s0, t6, s3
	mulhu s3, t6, s3
	add s2, s2, s0
	sltu s4, s2, s0
	add s0, s3, s4
	mul t2, s2, t1
	ld s3, 0(a0)
	mul s1, t2, s3
	mulhu s3, t2, s3
	add s1, s1, s2
	sltu s4, s1, s2
	add s1, s3, s4
	addi t3, a5, 0
	addi t4, a4, 0
	addi t5, t0, -1
	andi t5, t5, 3
	beqz t5, 25f
26:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 26b
25:
	addi t5, t0, -1
	srli t5, t5, 2
	beqz t5, 27f
28:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 28b
27:
	ld s2, 8(t3)
	add s0, s0, s2
	sltu s4, s0, s2
	add s0, s0, s1
	sltu s3, s0, s1
	add s4, s4, s3
	sd s0, 0(t3)
	sd s4, 8(t3)
	slli s2, t0, 3
	sub a0, a0, s2
	addi a0, a0, 8
	addi a1, a1, -1
	bnez a1, 24b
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
29:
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
	bnez t5, 29b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
210:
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
	bnez t5, 210b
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
	addi a1, t0, 0
	addi t3, a5, 0
	addi t5, t0, 1
	addi s0, zero, 0
	addi a0, a7, 0
211:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 211b
212:
	ld t6, 0(a3)
	addi a3, a3, 8
	ld s3, 0(a4)
	ld s2, 0(a5)
	ld a6, 8(a4)
	ld a7, 8(a0)
	mul s0, t6, s3
	mulhu s3, t6, s3
	add s2, s2, s0
	sltu s4, s2, s0
	add s0, s3, s4
	mul t2, s2, t1
	ld s3, 0(a0)
	mul s1, t2, s3
	mulhu s3, t2, s3
	add s1, s1, s2
	sltu s4, s1, s2
	add s1, s3, s4
	addi t3, a5, 0
	addi t4, a4, 0
	addi t5, t0, -1
	andi t5, t5, 3
	beqz t5, 213f
214:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 214b
213:
	addi t5, t0, -1
	srli t5, t5, 2
	beqz t5, 215f
216:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 216b
215:
	ld s2, 8(t3)
	add s0, s0, s2
	sltu s4, s0, s2
	add s0, s0, s1
	sltu s3, s0, s1
	add s4, s4, s3
	sd s0, 0(t3)
	sd s4, 8(t3)
	slli s2, t0, 3
	sub a0, a0, s2
	addi a0, a0, 8
	addi a1, a1, -1
	bnez a1, 212b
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
217:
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
	bnez t5, 217b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
218:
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
	bnez t5, 218b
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
219:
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
	bnez t5, 219b
	addi s7, zero, 2
220:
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
	addi a1, t0, 0
	addi t3, a5, 0
	addi t5, t0, 1
	addi s0, zero, 0
	addi a0, a7, 0
221:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 221b
222:
	ld t6, 0(a3)
	addi a3, a3, 8
	ld s3, 0(a4)
	ld s2, 0(a5)
	ld a6, 8(a4)
	ld a7, 8(a0)
	mul s0, t6, s3
	mulhu s3, t6, s3
	add s2, s2, s0
	sltu s4, s2, s0
	add s0, s3, s4
	mul t2, s2, t1
	ld s3, 0(a0)
	mul s1, t2, s3
	mulhu s3, t2, s3
	add s1, s1, s2
	sltu s4, s1, s2
	add s1, s3, s4
	addi t3, a5, 0
	addi t4, a4, 0
	addi t5, t0, -1
	andi t5, t5, 3
	beqz t5, 223f
224:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 224b
223:
	addi t5, t0, -1
	srli t5, t5, 2
	beqz t5, 225f
226:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 226b
225:
	ld s2, 8(t3)
	add s0, s0, s2
	sltu s4, s0, s2
	add s0, s0, s1
	sltu s3, s0, s1
	add s4, s4, s3
	sd s0, 0(t3)
	sd s4, 8(t3)
	slli s2, t0, 3
	sub a0, a0, s2
	addi a0, a0, 8
	addi a1, a1, -1
	bnez a1, 222b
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
227:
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
	bnez t5, 227b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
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
229:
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
	bnez t5, 229b
	addi s7, s7, 1
	addi t2, s7, -16
	bnez t2, 220b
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
231:
	lbu s7, 0(s9)
	slli s7, s7, 56
	addi s9, s9, 1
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
232:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 232b
	addi t3, a3, 0
	addi a1, t0, -1
	addi t2, a5, 8
233:
	ld s0, 0(t3)
	addi s1, zero, 0
	addi a0, t3, 8
	addi t4, t2, 0
	addi t5, a1, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 234f
235:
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
	bnez t5, 235b
234:
	beqz t6, 236f
237:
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
	bnez t6, 237b
236:
	sd s1, 0(t4)
	addi t3, t3, 8
	addi t2, t2, 16
	addi a1, a1, -1
	bnez a1, 233b
	addi t3, a5, 0
	addi a0, a3, 0
	addi t5, t0, 0
	addi t2, zero, 0
	addi s1, zero, 0
238:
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
	bnez t5, 238b
	addi t3, a5, 0
	addi t2, t0, 0
	addi a1, zero, 0
	slli s2, t0, 3
	addi s2, s2, 16
	slli s2, s2, 1
	sub a0, a5, s2
239:
	ld s0, 0(t3)
	mul s0, s0, t1
	addi s1, zero, 0
	addi t4, t3, 0
	addi t5, t0, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 240f
241:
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
	bnez t5, 241b
240:
	beqz t6, 242f
243:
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
	bnez t6, 243b
242:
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
	bnez t2, 239b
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
244:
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
	bnez t5, 244b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
245:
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
	bnez t5, 245b
	slli t3, t0, 3
	sub a5, a5, t3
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
246:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 246b
	addi t3, a3, 0
	addi a1, t0, -1
	addi t2, a5, 8
247:
	ld s0, 0(t3)
	addi s1, zero, 0
	addi a0, t3, 8
	addi t4, t2, 0
	addi t5, a1, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 248f
249:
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
	bnez t5, 249b
248:
	beqz t6, 250f
251:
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
	bnez t6, 251b
250:
	sd s1, 0(t4)
	addi t3, t3, 8
	addi t2, t2, 16
	addi a1, a1, -1
	bnez a1, 247b
	addi t3, a5, 0
	addi a0, a3, 0
	addi t5, t0, 0
	addi t2, zero, 0
	addi s1, zero, 0
252:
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
	bnez t5, 252b
	addi t3, a5, 0
	addi t2, t0, 0
	addi a1, zero, 0
	slli s2, t0, 3
	addi s2, s2, 16
	slli s2, s2, 1
	sub a0, a5, s2
253:
	ld s0, 0(t3)
	mul s0, s0, t1
	addi s1, zero, 0
	addi t4, t3, 0
	addi t5, t0, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 254f
255:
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
	bnez t5, 255b
254:
	beqz t6, 256f
257:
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
	bnez t6, 257b
256:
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
	bnez t2, 253b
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
258:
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
	bnez t5, 258b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
259:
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
	bnez t5, 259b
	slli t3, t0, 3
	sub a5, a5, t3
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
260:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 260b
	addi t3, a3, 0
	addi a1, t0, -1
	addi t2, a5, 8
261:
	ld s0, 0(t3)
	addi s1, zero, 0
	addi a0, t3, 8
	addi t4, t2, 0
	addi t5, a1, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 262f
263:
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
	bnez t5, 263b
262:
	beqz t6, 264f
265:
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
	bnez t6, 265b
264:
	sd s1, 0(t4)
	addi t3, t3, 8
	addi t2, t2, 16
	addi a1, a1, -1
	bnez a1, 261b
	addi t3, a5, 0
	addi a0, a3, 0
	addi t5, t0, 0
	addi t2, zero, 0
	addi s1, zero, 0
266:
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
	bnez t5, 266b
	addi t3, a5, 0
	addi t2, t0, 0
	addi a1, zero, 0
	slli s2, t0, 3
	addi s2, s2, 16
	slli s2, s2, 1
	sub a0, a5, s2
267:
	ld s0, 0(t3)
	mul s0, s0, t1
	addi s1, zero, 0
	addi t4, t3, 0
	addi t5, t0, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 268f
269:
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
	bnez t5, 269b
268:
	beqz t6, 270f
271:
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
	bnez t6, 271b
270:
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
	bnez t2, 267b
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
272:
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
	bnez t5, 272b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
273:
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
	bnez t5, 273b
	slli t3, t0, 3
	sub a5, a5, t3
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
274:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 274b
	addi t3, a3, 0
	addi a1, t0, -1
	addi t2, a5, 8
275:
	ld s0, 0(t3)
	addi s1, zero, 0
	addi a0, t3, 8
	addi t4, t2, 0
	addi t5, a1, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 276f
277:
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
	bnez t5, 277b
276:
	beqz t6, 278f
279:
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
	bnez t6, 279b
278:
	sd s1, 0(t4)
	addi t3, t3, 8
	addi t2, t2, 16
	addi a1, a1, -1
	bnez a1, 275b
	addi t3, a5, 0
	addi a0, a3, 0
	addi t5, t0, 0
	addi t2, zero, 0
	addi s1, zero, 0
280:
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
	bnez t5, 280b
	addi t3, a5, 0
	addi t2, t0, 0
	addi a1, zero, 0
	slli s2, t0, 3
	addi s2, s2, 16
	slli s2, s2, 1
	sub a0, a5, s2
281:
	ld s0, 0(t3)
	mul s0, s0, t1
	addi s1, zero, 0
	addi t4, t3, 0
	addi t5, t0, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 282f
283:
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
	bnez t5, 283b
282:
	beqz t6, 284f
285:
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
	bnez t6, 285b
284:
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
	bnez t2, 281b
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
286:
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
	bnez t5, 286b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
287:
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
	bnez t5, 287b
	slli t3, t0, 3
	sub a5, a5, t3
	srli a1, s7, 60
	addi t6, a1, 0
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
288:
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
	bnez t5, 288b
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
	addi a1, t0, 0
	addi t3, a5, 0
	addi t5, t0, 1
	addi s0, zero, 0
	addi a0, a7, 0
289:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 289b
290:
	ld t6, 0(a3)
	addi a3, a3, 8
	ld s3, 0(a4)
	ld s2, 0(a5)
	ld a6, 8(a4)
	ld a7, 8(a0)
	mul s0, t6, s3
	mulhu s3, t6, s3
	add s2, s2, s0
	sltu s4, s2, s0
	add s0, s3, s4
	mul t2, s2, t1
	ld s3, 0(a0)
	mul s1, t2, s3
	mulhu s3, t2, s3
	add s1, s1, s2
	sltu s4, s1, s2
	add s1, s3, s4
	addi t3, a5, 0
	addi t4, a4, 0
	addi t5, t0, -1
	andi t5, t5, 3
	beqz t5, 291f
292:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 292b
291:
	addi t5, t0, -1
	srli t5, t5, 2
	beqz t5, 293f
294:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 294b
293:
	ld s2, 8(t3)
	add s0, s0, s2
	sltu s4, s0, s2
	add s0, s0, s1
	sltu s3, s0, s1
	add s4, s4, s3
	sd s0, 0(t3)
	sd s4, 8(t3)
	slli s2, t0, 3
	sub a0, a0, s2
	addi a0, a0, 8
	addi a1, a1, -1
	bnez a1, 290b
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
295:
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
	bnez t5, 295b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
296:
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
	bnez t5, 296b
	slli s7, s7, 4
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
297:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 297b
	addi t3, a3, 0
	addi a1, t0, -1
	addi t2, a5, 8
298:
	ld s0, 0(t3)
	addi s1, zero, 0
	addi a0, t3, 8
	addi t4, t2, 0
	addi t5, a1, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 299f
2100:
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
	bnez t5, 2100b
299:
	beqz t6, 2101f
2102:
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
	bnez t6, 2102b
2101:
	sd s1, 0(t4)
	addi t3, t3, 8
	addi t2, t2, 16
	addi a1, a1, -1
	bnez a1, 298b
	addi t3, a5, 0
	addi a0, a3, 0
	addi t5, t0, 0
	addi t2, zero, 0
	addi s1, zero, 0
2103:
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
	bnez t5, 2103b
	addi t3, a5, 0
	addi t2, t0, 0
	addi a1, zero, 0
	slli s2, t0, 3
	addi s2, s2, 16
	slli s2, s2, 1
	sub a0, a5, s2
2104:
	ld s0, 0(t3)
	mul s0, s0, t1
	addi s1, zero, 0
	addi t4, t3, 0
	addi t5, t0, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 2105f
2106:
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
	bnez t5, 2106b
2105:
	beqz t6, 2107f
2108:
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
	bnez t6, 2108b
2107:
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
	bnez t2, 2104b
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
2109:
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
	bnez t5, 2109b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
2110:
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
	bnez t5, 2110b
	slli t3, t0, 3
	sub a5, a5, t3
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
2111:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 2111b
	addi t3, a3, 0
	addi a1, t0, -1
	addi t2, a5, 8
2112:
	ld s0, 0(t3)
	addi s1, zero, 0
	addi a0, t3, 8
	addi t4, t2, 0
	addi t5, a1, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 2113f
2114:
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
	bnez t5, 2114b
2113:
	beqz t6, 2115f
2116:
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
	bnez t6, 2116b
2115:
	sd s1, 0(t4)
	addi t3, t3, 8
	addi t2, t2, 16
	addi a1, a1, -1
	bnez a1, 2112b
	addi t3, a5, 0
	addi a0, a3, 0
	addi t5, t0, 0
	addi t2, zero, 0
	addi s1, zero, 0
2117:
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
	bnez t5, 2117b
	addi t3, a5, 0
	addi t2, t0, 0
	addi a1, zero, 0
	slli s2, t0, 3
	addi s2, s2, 16
	slli s2, s2, 1
	sub a0, a5, s2
2118:
	ld s0, 0(t3)
	mul s0, s0, t1
	addi s1, zero, 0
	addi t4, t3, 0
	addi t5, t0, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 2119f
2120:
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
	bnez t5, 2120b
2119:
	beqz t6, 2121f
2122:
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
	bnez t6, 2122b
2121:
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
	bnez t2, 2118b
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
2123:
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
	bnez t5, 2123b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
2124:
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
	bnez t5, 2124b
	slli t3, t0, 3
	sub a5, a5, t3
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
2125:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 2125b
	addi t3, a3, 0
	addi a1, t0, -1
	addi t2, a5, 8
2126:
	ld s0, 0(t3)
	addi s1, zero, 0
	addi a0, t3, 8
	addi t4, t2, 0
	addi t5, a1, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 2127f
2128:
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
	bnez t5, 2128b
2127:
	beqz t6, 2129f
2130:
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
	bnez t6, 2130b
2129:
	sd s1, 0(t4)
	addi t3, t3, 8
	addi t2, t2, 16
	addi a1, a1, -1
	bnez a1, 2126b
	addi t3, a5, 0
	addi a0, a3, 0
	addi t5, t0, 0
	addi t2, zero, 0
	addi s1, zero, 0
2131:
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
	bnez t5, 2131b
	addi t3, a5, 0
	addi t2, t0, 0
	addi a1, zero, 0
	slli s2, t0, 3
	addi s2, s2, 16
	slli s2, s2, 1
	sub a0, a5, s2
2132:
	ld s0, 0(t3)
	mul s0, s0, t1
	addi s1, zero, 0
	addi t4, t3, 0
	addi t5, t0, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 2133f
2134:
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
	bnez t5, 2134b
2133:
	beqz t6, 2135f
2136:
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
	bnez t6, 2136b
2135:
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
	bnez t2, 2132b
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
2137:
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
	bnez t5, 2137b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
2138:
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
	bnez t5, 2138b
	slli t3, t0, 3
	sub a5, a5, t3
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
2139:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 2139b
	addi t3, a3, 0
	addi a1, t0, -1
	addi t2, a5, 8
2140:
	ld s0, 0(t3)
	addi s1, zero, 0
	addi a0, t3, 8
	addi t4, t2, 0
	addi t5, a1, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 2141f
2142:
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
	bnez t5, 2142b
2141:
	beqz t6, 2143f
2144:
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
	bnez t6, 2144b
2143:
	sd s1, 0(t4)
	addi t3, t3, 8
	addi t2, t2, 16
	addi a1, a1, -1
	bnez a1, 2140b
	addi t3, a5, 0
	addi a0, a3, 0
	addi t5, t0, 0
	addi t2, zero, 0
	addi s1, zero, 0
2145:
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
	bnez t5, 2145b
	addi t3, a5, 0
	addi t2, t0, 0
	addi a1, zero, 0
	slli s2, t0, 3
	addi s2, s2, 16
	slli s2, s2, 1
	sub a0, a5, s2
2146:
	ld s0, 0(t3)
	mul s0, s0, t1
	addi s1, zero, 0
	addi t4, t3, 0
	addi t5, t0, 0
	andi t6, t5, 7
	srli t5, t5, 3
	ld a7, 0(a0)
	beqz t5, 2147f
2148:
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
	bnez t5, 2148b
2147:
	beqz t6, 2149f
2150:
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
	bnez t6, 2150b
2149:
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
	bnez t2, 2146b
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
2151:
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
	bnez t5, 2151b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
2152:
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
	bnez t5, 2152b
	slli t3, t0, 3
	sub a5, a5, t3
	srli a1, s7, 60
	addi t6, a1, 0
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
2153:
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
	bnez t5, 2153b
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
	addi a1, t0, 0
	addi t3, a5, 0
	addi t5, t0, 1
	addi s0, zero, 0
	addi a0, a7, 0
2154:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 2154b
2155:
	ld t6, 0(a3)
	addi a3, a3, 8
	ld s3, 0(a4)
	ld s2, 0(a5)
	ld a6, 8(a4)
	ld a7, 8(a0)
	mul s0, t6, s3
	mulhu s3, t6, s3
	add s2, s2, s0
	sltu s4, s2, s0
	add s0, s3, s4
	mul t2, s2, t1
	ld s3, 0(a0)
	mul s1, t2, s3
	mulhu s3, t2, s3
	add s1, s1, s2
	sltu s4, s1, s2
	add s1, s3, s4
	addi t3, a5, 0
	addi t4, a4, 0
	addi t5, t0, -1
	andi t5, t5, 3
	beqz t5, 2156f
2157:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 2157b
2156:
	addi t5, t0, -1
	srli t5, t5, 2
	beqz t5, 2158f
2159:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 2159b
2158:
	ld s2, 8(t3)
	add s0, s0, s2
	sltu s4, s0, s2
	add s0, s0, s1
	sltu s3, s0, s1
	add s4, s4, s3
	sd s0, 0(t3)
	sd s4, 8(t3)
	slli s2, t0, 3
	sub a0, a0, s2
	addi a0, a0, 8
	addi a1, a1, -1
	bnez a1, 2155b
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
2160:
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
	bnez t5, 2160b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
2161:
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
	bnez t5, 2161b
	slli s7, s7, 4
	addi s10, s10, -1
	bnez s10, 231b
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
	addi a1, t0, 0
	addi t3, a5, 0
	addi t5, t0, 1
	addi s0, zero, 0
	addi a0, a7, 0
2162:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 2162b
2163:
	ld t6, 0(a3)
	addi a3, a3, 8
	ld s3, 0(a4)
	ld s2, 0(a5)
	ld a6, 8(a4)
	ld a7, 8(a0)
	mul s0, t6, s3
	mulhu s3, t6, s3
	add s2, s2, s0
	sltu s4, s2, s0
	add s0, s3, s4
	mul t2, s2, t1
	ld s3, 0(a0)
	mul s1, t2, s3
	mulhu s3, t2, s3
	add s1, s1, s2
	sltu s4, s1, s2
	add s1, s3, s4
	addi t3, a5, 0
	addi t4, a4, 0
	addi t5, t0, -1
	andi t5, t5, 3
	beqz t5, 2164f
2165:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 2165b
2164:
	addi t5, t0, -1
	srli t5, t5, 2
	beqz t5, 2166f
2167:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 2167b
2166:
	ld s2, 8(t3)
	add s0, s0, s2
	sltu s4, s0, s2
	add s0, s0, s1
	sltu s3, s0, s1
	add s4, s4, s3
	sd s0, 0(t3)
	sd s4, 8(t3)
	slli s2, t0, 3
	sub a0, a0, s2
	addi a0, a0, 8
	addi a1, a1, -1
	bnez a1, 2163b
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
2168:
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
	bnez t5, 2168b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
2169:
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
	bnez t5, 2169b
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
2170:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 2170b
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
	addi a1, t0, 0
	addi t3, a5, 0
	addi t5, t0, 1
	addi s0, zero, 0
	addi a0, a7, 0
2171:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 2171b
2172:
	ld t6, 0(a3)
	addi a3, a3, 8
	ld s3, 0(a4)
	ld s2, 0(a5)
	ld a6, 8(a4)
	ld a7, 8(a0)
	mul s0, t6, s3
	mulhu s3, t6, s3
	add s2, s2, s0
	sltu s4, s2, s0
	add s0, s3, s4
	mul t2, s2, t1
	ld s3, 0(a0)
	mul s1, t2, s3
	mulhu s3, t2, s3
	add s1, s1, s2
	sltu s4, s1, s2
	add s1, s3, s4
	addi t3, a5, 0
	addi t4, a4, 0
	addi t5, t0, -1
	andi t5, t5, 3
	beqz t5, 2173f
2174:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 2174b
2173:
	addi t5, t0, -1
	srli t5, t5, 2
	beqz t5, 2175f
2176:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 2176b
2175:
	ld s2, 8(t3)
	add s0, s0, s2
	sltu s4, s0, s2
	add s0, s0, s1
	sltu s3, s0, s1
	add s4, s4, s3
	sd s0, 0(t3)
	sd s4, 8(t3)
	slli s2, t0, 3
	sub a0, a0, s2
	addi a0, a0, 8
	addi a1, a1, -1
	bnez a1, 2172b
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
2177:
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
	bnez t5, 2177b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
2178:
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
	bnez t5, 2178b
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
	addi a1, t0, 0
	addi t3, a5, 0
	addi t5, t0, 1
	addi s0, zero, 0
	addi a0, a7, 0
2179:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 2179b
2180:
	ld t6, 0(a3)
	addi a3, a3, 8
	ld s3, 0(a4)
	ld s2, 0(a5)
	ld a6, 8(a4)
	ld a7, 8(a0)
	mul s0, t6, s3
	mulhu s3, t6, s3
	add s2, s2, s0
	sltu s4, s2, s0
	add s0, s3, s4
	mul t2, s2, t1
	ld s3, 0(a0)
	mul s1, t2, s3
	mulhu s3, t2, s3
	add s1, s1, s2
	sltu s4, s1, s2
	add s1, s3, s4
	addi t3, a5, 0
	addi t4, a4, 0
	addi t5, t0, -1
	andi t5, t5, 3
	beqz t5, 2181f
2182:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 2182b
2181:
	addi t5, t0, -1
	srli t5, t5, 2
	beqz t5, 2183f
2184:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 2184b
2183:
	ld s2, 8(t3)
	add s0, s0, s2
	sltu s4, s0, s2
	add s0, s0, s1
	sltu s3, s0, s1
	add s4, s4, s3
	sd s0, 0(t3)
	sd s4, 8(t3)
	slli s2, t0, 3
	sub a0, a0, s2
	addi a0, a0, 8
	addi a1, a1, -1
	bnez a1, 2180b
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
2185:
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
	bnez t5, 2185b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
2186:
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
	bnez t5, 2186b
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
2187:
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
	bnez t5, 2187b
	addi s7, zero, 1
2188:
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
	addi a1, t0, 0
	addi t3, a5, 0
	addi t5, t0, 1
	addi s0, zero, 0
	addi a0, a7, 0
2189:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 2189b
2190:
	ld t6, 0(a3)
	addi a3, a3, 8
	ld s3, 0(a4)
	ld s2, 0(a5)
	ld a6, 8(a4)
	ld a7, 8(a0)
	mul s0, t6, s3
	mulhu s3, t6, s3
	add s2, s2, s0
	sltu s4, s2, s0
	add s0, s3, s4
	mul t2, s2, t1
	ld s3, 0(a0)
	mul s1, t2, s3
	mulhu s3, t2, s3
	add s1, s1, s2
	sltu s4, s1, s2
	add s1, s3, s4
	addi t3, a5, 0
	addi t4, a4, 0
	addi t5, t0, -1
	andi t5, t5, 3
	beqz t5, 2191f
2192:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 2192b
2191:
	addi t5, t0, -1
	srli t5, t5, 2
	beqz t5, 2193f
2194:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 2194b
2193:
	ld s2, 8(t3)
	add s0, s0, s2
	sltu s4, s0, s2
	add s0, s0, s1
	sltu s3, s0, s1
	add s4, s4, s3
	sd s0, 0(t3)
	sd s4, 8(t3)
	slli s2, t0, 3
	sub a0, a0, s2
	addi a0, a0, 8
	addi a1, a1, -1
	bnez a1, 2190b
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
2195:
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
	bnez t5, 2195b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
2196:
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
	bnez t5, 2196b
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
2197:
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
	bnez t5, 2197b
	addi s7, s7, 1
	addi t2, s7, -16
	bnez t2, 2188b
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
2198:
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
	bnez t5, 2198b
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
2199:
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
	bnez t5, 2199b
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
2200:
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
	bnez t5, 2200b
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
2201:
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
	bnez t5, 2201b
	slli s10, s10, 3
2202:
2203:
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
2204:
	sd s0, 0(t3)
	sd s0, 8(t3)
	sd s0, 16(t3)
	addi t3, t3, 24
	bne t3, t4, 2204b
	addi t4, zero, 0
2205:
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
2206:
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
	bne a1, s5, 2206b
	sub t2, s5, a7
	addi t2, t2, -24
	sub t4, a0, s5
	sub t4, t4, t2
	bne t4, t2, 2205b
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
	addi a0, s5, 0
	sub t2, s5, a7
	addi t2, t2, -24
	addi a1, a7, 0
	add t3, a7, t2
2207:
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
	bne a1, t3, 2207b
	addi a0, s5, 0
2208:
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
2209:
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
	bne a1, a7, 2209b
	sub t2, s5, a7
	addi t2, t2, -24
	sub a0, a0, t2
	add t3, s5, t2
	bne a0, t3, 2208b
	sub t2, s5, a7
	addi t2, t2, -24
	add a0, s5, t2
	addi a1, a7, 0
	add t3, a0, t2
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
2210:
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
	bne a0, t3, 2210b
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
	bnez t2, 2203b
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
2211:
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
	bnez t5, 2211b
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
2212:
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
	bnez t5, 2212b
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
2213:
	sd s0, 0(t3)
	sd s0, 8(t3)
	sd s0, 16(t3)
	addi t3, t3, 24
	bne t3, t4, 2213b
	addi a0, s5, 0
2214:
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
2215:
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
	bne a1, s5, 2215b
	sub t2, s5, a7
	addi t2, t2, -24
	sub a0, a0, t2
	add t3, s5, t2
	bne a0, t3, 2214b
	sub t2, s5, a7
	addi t2, t2, -24
	addi a0, s5, 0
	addi a1, s5, 0
	slli t2, t2, 1
	add t3, a0, t2
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
2216:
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
	bne a0, t3, 2216b
	addi a0, s5, 0
2217:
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
2218:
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
	bne a1, a7, 2218b
	sub t2, s5, a7
	addi t2, t2, -24
	sub a0, a0, t2
	add t3, s5, t2
	bne a0, t3, 2217b
	sub t2, s5, a7
	addi t2, t2, -24
	add a0, s5, t2
	addi a1, a7, 0
	add t3, a0, t2
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
2219:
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
	bne a0, t3, 2219b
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
	bnez s10, 2202b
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
2220:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 2220b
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
2221:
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
	bnez t5, 2221b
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
2222:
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
	bnez t5, 2222b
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
2223:
	sd s0, 0(t3)
	sd s0, 8(t3)
	sd s0, 16(t3)
	addi t3, t3, 24
	bne t3, t4, 2223b
	addi a0, s5, 0
2224:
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
2225:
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
	bne a1, s5, 2225b
	sub t2, s5, a7
	addi t2, t2, -24
	sub a0, a0, t2
	add t3, s5, t2
	bne a0, t3, 2224b
	sub t2, s5, a7
	addi t2, t2, -24
	addi a0, s5, 0
	addi a1, s5, 0
	slli t2, t2, 1
	add t3, a0, t2
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
2226:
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
	bne a0, t3, 2226b
	addi a0, s5, 0
2227:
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
2228:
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
	bne a1, a7, 2228b
	sub t2, s5, a7
	addi t2, t2, -24
	sub a0, a0, t2
	add t3, s5, t2
	bne a0, t3, 2227b
	sub t2, s5, a7
	addi t2, t2, -24
	add a0, s5, t2
	addi a1, a7, 0
	add t3, a0, t2
	addi t6, zero, -1
	srli t6, t6, 7
	addi t5, zero, 0
2229:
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
	bne a0, t3, 2229b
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
2230:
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
	bnez t5, 2230b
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
2231:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 2231b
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
	addi a1, t0, 0
	addi t3, a5, 0
	addi t5, t0, 1
	addi s0, zero, 0
	addi a0, a7, 0
2232:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 2232b
2233:
	ld t6, 0(a3)
	addi a3, a3, 8
	ld s3, 0(a4)
	ld s2, 0(a5)
	ld a6, 8(a4)
	ld a7, 8(a0)
	mul s0, t6, s3
	mulhu s3, t6, s3
	add s2, s2, s0
	sltu s4, s2, s0
	add s0, s3, s4
	mul t2, s2, t1
	ld s3, 0(a0)
	mul s1, t2, s3
	mulhu s3, t2, s3
	add s1, s1, s2
	sltu s4, s1, s2
	add s1, s3, s4
	addi t3, a5, 0
	addi t4, a4, 0
	addi t5, t0, -1
	andi t5, t5, 3
	beqz t5, 2234f
2235:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 2235b
2234:
	addi t5, t0, -1
	srli t5, t5, 2
	beqz t5, 2236f
2237:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 2237b
2236:
	ld s2, 8(t3)
	add s0, s0, s2
	sltu s4, s0, s2
	add s0, s0, s1
	sltu s3, s0, s1
	add s4, s4, s3
	sd s0, 0(t3)
	sd s4, 8(t3)
	slli s2, t0, 3
	sub a0, a0, s2
	addi a0, a0, 8
	addi a1, a1, -1
	bnez a1, 2233b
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
2238:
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
	bnez t5, 2238b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
2239:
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
	bnez t5, 2239b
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
	addi a1, t0, 0
	addi t3, a5, 0
	addi t5, t0, 1
	addi s0, zero, 0
	addi a0, a7, 0
2240:
	sd s0, 0(t3)
	addi t3, t3, 8
	addi t5, t5, -1
	bnez t5, 2240b
2241:
	ld t6, 0(a3)
	addi a3, a3, 8
	ld s3, 0(a4)
	ld s2, 0(a5)
	ld a6, 8(a4)
	ld a7, 8(a0)
	mul s0, t6, s3
	mulhu s3, t6, s3
	add s2, s2, s0
	sltu s4, s2, s0
	add s0, s3, s4
	mul t2, s2, t1
	ld s3, 0(a0)
	mul s1, t2, s3
	mulhu s3, t2, s3
	add s1, s1, s2
	sltu s4, s1, s2
	add s1, s3, s4
	addi t3, a5, 0
	addi t4, a4, 0
	addi t5, t0, -1
	andi t5, t5, 3
	beqz t5, 2242f
2243:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 2243b
2242:
	addi t5, t0, -1
	srli t5, t5, 2
	beqz t5, 2244f
2245:
	mul s2, t6, a6
	mulhu s3, t6, a6
	mul s4, t2, a7
	ld a6, 8(t3)
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	add s0, s0, a6
	sltu a6, s0, a6
	add s2, s2, s0
	mulhu a7, t2, a7
	add s1, s1, s2
	sltu s0, s2, s0
	add s4, s4, s1
	add s3, s3, a6
	add s0, s3, s0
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
	bnez t5, 2245b
2244:
	ld s2, 8(t3)
	add s0, s0, s2
	sltu s4, s0, s2
	add s0, s0, s1
	sltu s3, s0, s1
	add s4, s4, s3
	sd s0, 0(t3)
	sd s4, 8(t3)
	slli s2, t0, 3
	sub a0, a0, s2
	addi a0, a0, 8
	addi a1, a1, -1
	bnez a1, 2241b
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
2246:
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
	bnez t5, 2246b
	ld s2, 0(t3)
	sltu s0, s2, s4
	addi s1, zero, 0
	sub s4, s1, s0
	addi t3, a5, 0
	addi t4, a6, 0
	addi a0, a2, 0
	addi t5, t0, 0
2247:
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
	bnez t5, 2247b
21:
	ret
	.option pop
