// The functions of `src/sm4.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_expand_key:
	.option push
	.option arch, +m, +c
	addi sp, sp, -2032
	addi sp, sp, -1136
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
	addi t0, zero, 0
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
	addi a0, zero, 0
	ret
	.p2align 6
	.option pop

vg_sm4_ecb_encrypt:
	.option push
	.option arch, +m, +c
	addi sp, sp, -2032
	addi sp, sp, -1136
	addi a3, sp, 0
	addi a5, a3, 0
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
	lui t0, 0
	addiw t0, t0, 255
	slli t0, t0, 32
	lui t1, 4080
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 320(a5)
	lui t0, 16
	addiw t0, t0, 1
	slli t0, t0, 32
	lui t1, 16
	addiw t1, t1, 1
	add t0, t0, t1
	sd t0, 328(a5)
	lui t0, 0
	addiw t0, t0, 1
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 360(a5)
	lui t0, 16
	addiw t0, t0, -1
	slli t0, t0, 32
	lui t1, 16
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 368(a5)
	lui t0, 4080
	addiw t0, t0, 255
	slli t0, t0, 32
	lui t1, 4080
	addiw t1, t1, 255
	add t0, t0, t1
	sd t0, 376(a5)
	lui t0, 349525
	addiw t0, t0, 1365
	slli t0, t0, 32
	lui t1, 349525
	addiw t1, t1, 1365
	add t0, t0, t1
	sd t0, 384(a5)
	lui t0, 209715
	addiw t0, t0, 819
	slli t0, t0, 32
	lui t1, 209715
	addiw t1, t1, 819
	add t0, t0, t1
	sd t0, 392(a5)
	lui t0, 61681
	addiw t0, t0, -241
	slli t0, t0, 32
	lui t1, 61681
	addiw t1, t1, -241
	add t0, t0, t1
	sd t0, 400(a5)
	addi t1, a0, 0
	addi t2, a5, 768
	addi t3, zero, 128
	or t4, t1, t2
	andi t4, t4, 7
	beqz t4, 20f
22:
	lbu t4, 0(t1)
	sb t4, 0(t2)
	addi t1, t1, 1
	addi t2, t2, 1
	addi t3, t3, -1
	bnez t3, 22b
	j 21f
20:
	srli t3, t3, 3
23:
	ld t4, 0(t1)
	sd t4, 0(t2)
	addi t1, t1, 8
	addi t2, t2, 8
	addi t3, t3, -1
	bnez t3, 23b
21:
	addi a0, a5, 768
	addi a3, a5, 1024
	addi s8, zero, 16
24:
	ld t1, 0(a0)
	ld t2, 360(a5)
	and t1, t1, t2
	ld t2, 320(a5)
	slli t0, t1, 24
	slli t3, t1, 48
	xor t0, t0, t1
	srli t4, t1, 24
	and t0, t0, t2
	xor t3, t3, t4
	xor t1, t0, t3
	ld t6, 328(a5)
	and s0, t1, t6
	srli s1, t1, 1
	and s1, s1, t6
	srli s2, t1, 2
	and s2, s2, t6
	srli s3, t1, 3
	and s3, s3, t6
	srli s4, t1, 4
	and s4, s4, t6
	srli s5, t1, 5
	and s5, s5, t6
	srli s6, t1, 6
	and s6, s6, t6
	srli s7, t1, 7
	and s7, s7, t6
	lui t0, 16
	addiw t0, t0, -1
	mul s0, s0, t0
	mul s1, s1, t0
	mul s2, s2, t0
	mul s3, s3, t0
	mul s4, s4, t0
	mul s5, s5, t0
	mul s6, s6, t0
	mul s7, s7, t0
	sd s0, 0(a3)
	sd s1, 8(a3)
	sd s2, 16(a3)
	sd s3, 24(a3)
	sd s4, 32(a3)
	sd s5, 40(a3)
	sd s6, 48(a3)
	sd s7, 56(a3)
	addi a3, a3, 64
	ld t1, 0(a0)
	srli t1, t1, 32
	ld t2, 320(a5)
	slli t0, t1, 24
	slli t3, t1, 48
	xor t0, t0, t1
	srli t4, t1, 24
	and t0, t0, t2
	xor t3, t3, t4
	xor t1, t0, t3
	ld t6, 328(a5)
	and s0, t1, t6
	srli s1, t1, 1
	and s1, s1, t6
	srli s2, t1, 2
	and s2, s2, t6
	srli s3, t1, 3
	and s3, s3, t6
	srli s4, t1, 4
	and s4, s4, t6
	srli s5, t1, 5
	and s5, s5, t6
	srli s6, t1, 6
	and s6, s6, t6
	srli s7, t1, 7
	and s7, s7, t6
	lui t0, 16
	addiw t0, t0, -1
	mul s0, s0, t0
	mul s1, s1, t0
	mul s2, s2, t0
	mul s3, s3, t0
	mul s4, s4, t0
	mul s5, s5, t0
	mul s6, s6, t0
	mul s7, s7, t0
	sd s0, 0(a3)
	sd s1, 8(a3)
	sd s2, 16(a3)
	sd s3, 24(a3)
	sd s4, 32(a3)
	sd s5, 40(a3)
	sd s6, 48(a3)
	sd s7, 56(a3)
	addi a3, a3, 64
	addi a0, a0, 8
	addi s8, s8, -1
	bnez s8, 24b
	addi a0, a5, 2040
	addi a0, a0, 1032
	beqz a2, 25f
26:
	srli t0, a2, 4
	bnez t0, 27f
	addi a4, a2, 0
	j 28f
27:
	addi a4, zero, 16
28:
	addi t1, a1, 0
	addi t2, a5, 768
	slli t3, a4, 4
	or t4, t1, t2
	andi t4, t4, 7
	beqz t4, 29f
211:
	lbu t4, 0(t1)
	sb t4, 0(t2)
	addi t1, t1, 1
	addi t2, t2, 1
	addi t3, t3, -1
	bnez t3, 211b
	j 210f
29:
	srli t3, t3, 3
212:
	ld t4, 0(t1)
	sd t4, 0(t2)
	addi t1, t1, 8
	addi t2, t2, 8
	addi t3, t3, -1
	bnez t3, 212b
210:
	addi a4, ra, 0
	call {vg_sm4_crypt16}
	addi ra, a4, 0
	srli t0, a2, 4
	bnez t0, 213f
	addi a4, a2, 0
	j 214f
213:
	addi a4, zero, 16
214:
	addi t1, a5, 768
	addi t2, a1, 0
	slli t3, a4, 4
	or t4, t1, t2
	andi t4, t4, 7
	beqz t4, 215f
217:
	lbu t4, 0(t1)
	sb t4, 0(t2)
	addi t1, t1, 1
	addi t2, t2, 1
	addi t3, t3, -1
	bnez t3, 217b
	j 216f
215:
	srli t3, t3, 3
218:
	ld t4, 0(t1)
	sd t4, 0(t2)
	addi t1, t1, 8
	addi t2, t2, 8
	addi t3, t3, -1
	bnez t3, 218b
216:
	sub a2, a2, a4
	addi a1, a1, 256
	bnez a2, 26b
25:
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
219:
	sd t6, 0(t5)
	sd t6, 8(t5)
	sd t6, 16(t5)
	sd t6, 24(t5)
	sd t6, 32(t5)
	sd t6, 40(t5)
	sd t6, 48(t5)
	sd t6, 56(t5)
	addi t5, t5, 64
	bne t5, t4, 219b
	sd t6, 0(t5)
	sd t6, 8(t5)
	sd t6, 16(t5)
	sd t6, 24(t5)
	addi sp, sp, 1136
	addi sp, sp, 2032
	addi t0, zero, 0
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
	addi a0, zero, 0
	ret
	.p2align 6
	.option pop

vg_sm4_ecb_decrypt:
	.option push
	.option arch, +m, +c
	addi sp, sp, -2032
	addi sp, sp, -1136
	addi a3, sp, 0
	addi a5, a3, 0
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
	lui t0, 0
	addiw t0, t0, 255
	slli t0, t0, 32
	lui t1, 4080
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 320(a5)
	lui t0, 16
	addiw t0, t0, 1
	slli t0, t0, 32
	lui t1, 16
	addiw t1, t1, 1
	add t0, t0, t1
	sd t0, 328(a5)
	lui t0, 0
	addiw t0, t0, 1
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 360(a5)
	lui t0, 16
	addiw t0, t0, -1
	slli t0, t0, 32
	lui t1, 16
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 368(a5)
	lui t0, 4080
	addiw t0, t0, 255
	slli t0, t0, 32
	lui t1, 4080
	addiw t1, t1, 255
	add t0, t0, t1
	sd t0, 376(a5)
	lui t0, 349525
	addiw t0, t0, 1365
	slli t0, t0, 32
	lui t1, 349525
	addiw t1, t1, 1365
	add t0, t0, t1
	sd t0, 384(a5)
	lui t0, 209715
	addiw t0, t0, 819
	slli t0, t0, 32
	lui t1, 209715
	addiw t1, t1, 819
	add t0, t0, t1
	sd t0, 392(a5)
	lui t0, 61681
	addiw t0, t0, -241
	slli t0, t0, 32
	lui t1, 61681
	addiw t1, t1, -241
	add t0, t0, t1
	sd t0, 400(a5)
	addi t1, a0, 0
	addi t2, a5, 768
	addi t3, zero, 128
	or t4, t1, t2
	andi t4, t4, 7
	beqz t4, 20f
22:
	lbu t4, 0(t1)
	sb t4, 0(t2)
	addi t1, t1, 1
	addi t2, t2, 1
	addi t3, t3, -1
	bnez t3, 22b
	j 21f
20:
	srli t3, t3, 3
23:
	ld t4, 0(t1)
	sd t4, 0(t2)
	addi t1, t1, 8
	addi t2, t2, 8
	addi t3, t3, -1
	bnez t3, 23b
21:
	addi a0, a5, 768
	addi a3, a5, 2040
	addi a3, a3, 968
	addi s8, zero, 16
24:
	ld t1, 0(a0)
	ld t2, 360(a5)
	and t1, t1, t2
	ld t2, 320(a5)
	slli t0, t1, 24
	slli t3, t1, 48
	xor t0, t0, t1
	srli t4, t1, 24
	and t0, t0, t2
	xor t3, t3, t4
	xor t1, t0, t3
	ld t6, 328(a5)
	and s0, t1, t6
	srli s1, t1, 1
	and s1, s1, t6
	srli s2, t1, 2
	and s2, s2, t6
	srli s3, t1, 3
	and s3, s3, t6
	srli s4, t1, 4
	and s4, s4, t6
	srli s5, t1, 5
	and s5, s5, t6
	srli s6, t1, 6
	and s6, s6, t6
	srli s7, t1, 7
	and s7, s7, t6
	lui t0, 16
	addiw t0, t0, -1
	mul s0, s0, t0
	mul s1, s1, t0
	mul s2, s2, t0
	mul s3, s3, t0
	mul s4, s4, t0
	mul s5, s5, t0
	mul s6, s6, t0
	mul s7, s7, t0
	sd s0, 0(a3)
	sd s1, 8(a3)
	sd s2, 16(a3)
	sd s3, 24(a3)
	sd s4, 32(a3)
	sd s5, 40(a3)
	sd s6, 48(a3)
	sd s7, 56(a3)
	addi a3, a3, -64
	ld t1, 0(a0)
	srli t1, t1, 32
	ld t2, 320(a5)
	slli t0, t1, 24
	slli t3, t1, 48
	xor t0, t0, t1
	srli t4, t1, 24
	and t0, t0, t2
	xor t3, t3, t4
	xor t1, t0, t3
	ld t6, 328(a5)
	and s0, t1, t6
	srli s1, t1, 1
	and s1, s1, t6
	srli s2, t1, 2
	and s2, s2, t6
	srli s3, t1, 3
	and s3, s3, t6
	srli s4, t1, 4
	and s4, s4, t6
	srli s5, t1, 5
	and s5, s5, t6
	srli s6, t1, 6
	and s6, s6, t6
	srli s7, t1, 7
	and s7, s7, t6
	lui t0, 16
	addiw t0, t0, -1
	mul s0, s0, t0
	mul s1, s1, t0
	mul s2, s2, t0
	mul s3, s3, t0
	mul s4, s4, t0
	mul s5, s5, t0
	mul s6, s6, t0
	mul s7, s7, t0
	sd s0, 0(a3)
	sd s1, 8(a3)
	sd s2, 16(a3)
	sd s3, 24(a3)
	sd s4, 32(a3)
	sd s5, 40(a3)
	sd s6, 48(a3)
	sd s7, 56(a3)
	addi a3, a3, -64
	addi a0, a0, 8
	addi s8, s8, -1
	bnez s8, 24b
	addi a0, a5, 2040
	addi a0, a0, 1032
	beqz a2, 25f
26:
	srli t0, a2, 4
	bnez t0, 27f
	addi a4, a2, 0
	j 28f
27:
	addi a4, zero, 16
28:
	addi t1, a1, 0
	addi t2, a5, 768
	slli t3, a4, 4
	or t4, t1, t2
	andi t4, t4, 7
	beqz t4, 29f
211:
	lbu t4, 0(t1)
	sb t4, 0(t2)
	addi t1, t1, 1
	addi t2, t2, 1
	addi t3, t3, -1
	bnez t3, 211b
	j 210f
29:
	srli t3, t3, 3
212:
	ld t4, 0(t1)
	sd t4, 0(t2)
	addi t1, t1, 8
	addi t2, t2, 8
	addi t3, t3, -1
	bnez t3, 212b
210:
	addi a4, ra, 0
	call {vg_sm4_crypt16}
	addi ra, a4, 0
	srli t0, a2, 4
	bnez t0, 213f
	addi a4, a2, 0
	j 214f
213:
	addi a4, zero, 16
214:
	addi t1, a5, 768
	addi t2, a1, 0
	slli t3, a4, 4
	or t4, t1, t2
	andi t4, t4, 7
	beqz t4, 215f
217:
	lbu t4, 0(t1)
	sb t4, 0(t2)
	addi t1, t1, 1
	addi t2, t2, 1
	addi t3, t3, -1
	bnez t3, 217b
	j 216f
215:
	srli t3, t3, 3
218:
	ld t4, 0(t1)
	sd t4, 0(t2)
	addi t1, t1, 8
	addi t2, t2, 8
	addi t3, t3, -1
	bnez t3, 218b
216:
	sub a2, a2, a4
	addi a1, a1, 256
	bnez a2, 26b
25:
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
219:
	sd t6, 0(t5)
	sd t6, 8(t5)
	sd t6, 16(t5)
	sd t6, 24(t5)
	sd t6, 32(t5)
	sd t6, 40(t5)
	sd t6, 48(t5)
	sd t6, 56(t5)
	addi t5, t5, 64
	bne t5, t4, 219b
	sd t6, 0(t5)
	sd t6, 8(t5)
	sd t6, 16(t5)
	sd t6, 24(t5)
	addi sp, sp, 1136
	addi sp, sp, 2032
	addi t0, zero, 0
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
	addi a0, zero, 0
	ret
	.p2align 6
	.option pop
