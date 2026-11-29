// The functions of `src/cast5_cfb.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cast5_cfb64_encrypt:
	.option push
	.option arch, +m, +c
	addi t0, a1, 0
	addi a1, a2, 0
	addi a2, a3, 0
	addi a3, a4, 0
	addi t0, t0, -12
	beqz t0, 20f
	addi sp, sp, -128
	addi t0, sp, 0
	sd s1, 0(t0)
	sd s2, 8(t0)
	sd s3, 16(t0)
	sd s4, 24(t0)
	addi s4, t0, 0
	addi s1, a1, 0
	addi s2, a1, 0
	addi s3, a3, 0
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	addi s2, a2, 0
	andi t0, s2, 3
	beqz t0, 22f
	beqz s3, 24f
25:
	lwu t0, 32(s4)
	sw t0, 48(s4)
	lwu t0, 36(s4)
	sw t0, 52(s4)
	sd s0, 56(s4)
	sd s5, 64(s4)
	sd s6, 72(s4)
	sd s7, 80(s4)
	sd s8, 88(s4)
	sd s9, 96(s4)
	sd s10, 104(s4)
	sd s11, 112(s4)
	sd ra, 120(s4)
	addi a2, s4, 48
	addi a3, s1, 0
	addi a4, s2, 0
	addi s11, s3, 0
	addi ra, s4, 0
	lla t4, {VG_CAST5_S1234}
	addi a1, zero, 16
	lbu a6, 0(a2)
	slli a6, a6, 24
	lbu t0, 1(a2)
	slli t0, t0, 16
	or a6, a6, t0
	lbu t0, 2(a2)
	slli t0, t0, 8
	or a6, a6, t0
	lbu t0, 3(a2)
	or a6, a6, t0
	lbu a7, 4(a2)
	slli a7, a7, 24
	lbu t0, 5(a2)
	slli t0, t0, 16
	or a7, a7, t0
	lbu t0, 6(a2)
	slli t0, t0, 8
	or a7, a7, t0
	lbu t0, 7(a2)
	or a7, a7, t0
	addi s8, a0, 0
	addi s9, a1, 0
	addi s10, zero, 1
26:
	beqz s10, 27f
	addi t0, s10, -1
	beqz t0, 29f
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	xor t5, t5, a7
	j 210f
29:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	add t5, t5, a7
210:
	j 28f
27:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	sub t5, t5, a7
28:
	lbu t6, 64(s8)
	addi t1, zero, 32
	sub t1, t1, t6
	srlw t1, t5, t1
	sllw t5, t5, t6
	or t5, t5, t1
	andi s0, t5, 255
	srliw s1, t5, 8
	andi s1, s1, 255
	srliw s2, t5, 16
	andi s2, s2, 255
	srliw s3, t5, 24
	slli t0, s0, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s1, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s0, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s1, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s0, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s1, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s0, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s1, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s0, s0, 4
	addi s0, s0, -17
	srli s1, s1, 4
	addi s1, s1, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
211:
	addi t3, t3, -256
	addi s0, s0, 1
	addi s1, s1, 1
	ld s5, 0(t3)
	ld s6, 16(t3)
	xor s6, s6, s5
	and s6, s6, t0
	xor s5, s5, s6
	ld s6, 32(t3)
	ld a5, 48(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t1
	xor s5, s5, s6
	ld s6, 64(t3)
	ld a5, 80(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 96(t3)
	ld t6, 112(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t2
	xor s5, s5, s6
	ld s6, 128(t3)
	ld a5, 144(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 160(t3)
	ld t6, 176(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	ld a5, 192(t3)
	ld t6, 208(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 224(t3)
	ld s7, 240(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t2
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t5
	xor s5, s5, s6
	srli s6, s0, 32
	srai a5, s1, 63
	slli a5, a5, 32
	or s6, s6, a5
	xor s5, s5, s4
	and s5, s5, s6
	xor s4, s4, s5
	bne t3, t4, 211b
	srli s5, s4, 32
	slli s4, s4, 32
	srli s4, s4, 32
	slli t0, s2, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s3, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s2, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s3, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s2, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s3, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s2, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s3, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s2, s2, 4
	addi s2, s2, -17
	srli s3, s3, 4
	addi s3, s3, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
212:
	addi t3, t3, -256
	addi s2, s2, 1
	addi s3, s3, 1
	ld s0, 8(t3)
	ld s1, 24(t3)
	xor s1, s1, s0
	and s1, s1, t0
	xor s0, s0, s1
	ld s1, 40(t3)
	ld a5, 56(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t1
	xor s0, s0, s1
	ld s1, 72(t3)
	ld a5, 88(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 104(t3)
	ld t6, 120(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t2
	xor s0, s0, s1
	ld s1, 136(t3)
	ld a5, 152(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 168(t3)
	ld t6, 184(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	ld a5, 200(t3)
	ld t6, 216(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 232(t3)
	ld s7, 248(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t2
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t5
	xor s0, s0, s1
	srli s1, s2, 32
	srai a5, s3, 63
	slli a5, a5, 32
	or s1, s1, a5
	xor s0, s0, s6
	and s0, s0, s1
	xor s6, s6, s0
	bne t3, t4, 212b
	srli s7, s6, 32
	slli s6, s6, 32
	srli s6, s6, 32
	beqz s10, 213f
	addi t0, s10, -1
	beqz t0, 215f
	sub t5, s7, s6
	add t5, t5, s5
	xor t5, t5, s4
	j 216f
215:
	xor t5, s7, s6
	sub t5, t5, s5
	add t5, t5, s4
216:
	j 214f
213:
	add t5, s7, s6
	xor t5, t5, s5
	sub t5, t5, s4
214:
	xor t5, t5, a6
	addi a6, a7, 0
	addi a7, t5, 0
	addi s8, s8, 4
	addi t0, s10, -2
	beqz t0, 217f
	addi s10, s10, 1
	j 218f
217:
	addi s10, zero, 0
218:
	addi s9, s9, -1
	bnez s9, 26b
	srli t0, a7, 24
	sb t0, 0(a2)
	srli t0, a7, 16
	sb t0, 1(a2)
	srli t0, a7, 8
	sb t0, 2(a2)
	srli t0, a7, 0
	sb t0, 3(a2)
	srli t0, a6, 24
	sb t0, 4(a2)
	srli t0, a6, 16
	sb t0, 5(a2)
	srli t0, a6, 8
	sb t0, 6(a2)
	srli t0, a6, 0
	sb t0, 7(a2)
	addi s1, a3, 0
	addi s2, a4, 0
	addi s3, s11, 0
	addi s4, ra, 0
	ld s0, 56(s4)
	ld s5, 64(s4)
	ld s6, 72(s4)
	ld s7, 80(s4)
	ld s8, 88(s4)
	ld s9, 96(s4)
	ld s10, 104(s4)
	ld s11, 112(s4)
	ld ra, 120(s4)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 48(s4)
	xor t0, t0, t1
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 52(s4)
	xor t0, t0, t1
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	addi s2, s2, 8
	addi s3, s3, -1
	bnez s3, 25b
24:
	j 23f
22:
	beqz s3, 219f
220:
	lwu t0, 32(s4)
	sw t0, 48(s4)
	lwu t0, 36(s4)
	sw t0, 52(s4)
	sd s0, 56(s4)
	sd s5, 64(s4)
	sd s6, 72(s4)
	sd s7, 80(s4)
	sd s8, 88(s4)
	sd s9, 96(s4)
	sd s10, 104(s4)
	sd s11, 112(s4)
	sd ra, 120(s4)
	addi a2, s4, 48
	addi a3, s1, 0
	addi a4, s2, 0
	addi s11, s3, 0
	addi ra, s4, 0
	lla t4, {VG_CAST5_S1234}
	addi a1, zero, 16
	lbu a6, 0(a2)
	slli a6, a6, 24
	lbu t0, 1(a2)
	slli t0, t0, 16
	or a6, a6, t0
	lbu t0, 2(a2)
	slli t0, t0, 8
	or a6, a6, t0
	lbu t0, 3(a2)
	or a6, a6, t0
	lbu a7, 4(a2)
	slli a7, a7, 24
	lbu t0, 5(a2)
	slli t0, t0, 16
	or a7, a7, t0
	lbu t0, 6(a2)
	slli t0, t0, 8
	or a7, a7, t0
	lbu t0, 7(a2)
	or a7, a7, t0
	addi s8, a0, 0
	addi s9, a1, 0
	addi s10, zero, 1
221:
	beqz s10, 222f
	addi t0, s10, -1
	beqz t0, 224f
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	xor t5, t5, a7
	j 225f
224:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	add t5, t5, a7
225:
	j 223f
222:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	sub t5, t5, a7
223:
	lbu t6, 64(s8)
	addi t1, zero, 32
	sub t1, t1, t6
	srlw t1, t5, t1
	sllw t5, t5, t6
	or t5, t5, t1
	andi s0, t5, 255
	srliw s1, t5, 8
	andi s1, s1, 255
	srliw s2, t5, 16
	andi s2, s2, 255
	srliw s3, t5, 24
	slli t0, s0, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s1, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s0, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s1, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s0, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s1, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s0, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s1, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s0, s0, 4
	addi s0, s0, -17
	srli s1, s1, 4
	addi s1, s1, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
226:
	addi t3, t3, -256
	addi s0, s0, 1
	addi s1, s1, 1
	ld s5, 0(t3)
	ld s6, 16(t3)
	xor s6, s6, s5
	and s6, s6, t0
	xor s5, s5, s6
	ld s6, 32(t3)
	ld a5, 48(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t1
	xor s5, s5, s6
	ld s6, 64(t3)
	ld a5, 80(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 96(t3)
	ld t6, 112(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t2
	xor s5, s5, s6
	ld s6, 128(t3)
	ld a5, 144(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 160(t3)
	ld t6, 176(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	ld a5, 192(t3)
	ld t6, 208(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 224(t3)
	ld s7, 240(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t2
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t5
	xor s5, s5, s6
	srli s6, s0, 32
	srai a5, s1, 63
	slli a5, a5, 32
	or s6, s6, a5
	xor s5, s5, s4
	and s5, s5, s6
	xor s4, s4, s5
	bne t3, t4, 226b
	srli s5, s4, 32
	slli s4, s4, 32
	srli s4, s4, 32
	slli t0, s2, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s3, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s2, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s3, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s2, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s3, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s2, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s3, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s2, s2, 4
	addi s2, s2, -17
	srli s3, s3, 4
	addi s3, s3, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
227:
	addi t3, t3, -256
	addi s2, s2, 1
	addi s3, s3, 1
	ld s0, 8(t3)
	ld s1, 24(t3)
	xor s1, s1, s0
	and s1, s1, t0
	xor s0, s0, s1
	ld s1, 40(t3)
	ld a5, 56(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t1
	xor s0, s0, s1
	ld s1, 72(t3)
	ld a5, 88(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 104(t3)
	ld t6, 120(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t2
	xor s0, s0, s1
	ld s1, 136(t3)
	ld a5, 152(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 168(t3)
	ld t6, 184(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	ld a5, 200(t3)
	ld t6, 216(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 232(t3)
	ld s7, 248(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t2
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t5
	xor s0, s0, s1
	srli s1, s2, 32
	srai a5, s3, 63
	slli a5, a5, 32
	or s1, s1, a5
	xor s0, s0, s6
	and s0, s0, s1
	xor s6, s6, s0
	bne t3, t4, 227b
	srli s7, s6, 32
	slli s6, s6, 32
	srli s6, s6, 32
	beqz s10, 228f
	addi t0, s10, -1
	beqz t0, 230f
	sub t5, s7, s6
	add t5, t5, s5
	xor t5, t5, s4
	j 231f
230:
	xor t5, s7, s6
	sub t5, t5, s5
	add t5, t5, s4
231:
	j 229f
228:
	add t5, s7, s6
	xor t5, t5, s5
	sub t5, t5, s4
229:
	xor t5, t5, a6
	addi a6, a7, 0
	addi a7, t5, 0
	addi s8, s8, 4
	addi t0, s10, -2
	beqz t0, 232f
	addi s10, s10, 1
	j 233f
232:
	addi s10, zero, 0
233:
	addi s9, s9, -1
	bnez s9, 221b
	srli t0, a7, 24
	sb t0, 0(a2)
	srli t0, a7, 16
	sb t0, 1(a2)
	srli t0, a7, 8
	sb t0, 2(a2)
	srli t0, a7, 0
	sb t0, 3(a2)
	srli t0, a6, 24
	sb t0, 4(a2)
	srli t0, a6, 16
	sb t0, 5(a2)
	srli t0, a6, 8
	sb t0, 6(a2)
	srli t0, a6, 0
	sb t0, 7(a2)
	addi s1, a3, 0
	addi s2, a4, 0
	addi s3, s11, 0
	addi s4, ra, 0
	ld s0, 56(s4)
	ld s5, 64(s4)
	ld s6, 72(s4)
	ld s7, 80(s4)
	ld s8, 88(s4)
	ld s9, 96(s4)
	ld s10, 104(s4)
	ld s11, 112(s4)
	ld ra, 120(s4)
	lwu t0, 0(s2)
	lwu t1, 48(s4)
	xor t0, t0, t1
	sw t0, 0(s2)
	lwu t0, 4(s2)
	lwu t1, 52(s4)
	xor t0, t0, t1
	sw t0, 4(s2)
	lwu t0, 0(s2)
	sw t0, 32(s4)
	lwu t0, 4(s2)
	sw t0, 36(s4)
	addi s2, s2, 8
	addi s3, s3, -1
	bnez s3, 220b
219:
23:
	addi s2, s1, 0
	lwu t0, 32(s4)
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lwu t0, 36(s4)
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	addi t3, s4, 0
	ld s1, 0(t3)
	ld s2, 8(t3)
	ld s3, 16(t3)
	ld s4, 24(t3)
	addi t0, zero, 0
	addi t1, t3, 0
	addi t2, zero, 16
234:
	sd t0, 0(t1)
	addi t1, t1, 8
	addi t2, t2, -1
	bnez t2, 234b
	addi sp, sp, 128
	j 21f
20:
	addi sp, sp, -128
	addi t0, sp, 0
	sd s1, 0(t0)
	sd s2, 8(t0)
	sd s3, 16(t0)
	sd s4, 24(t0)
	addi s4, t0, 0
	addi s1, a1, 0
	addi s2, a1, 0
	addi s3, a3, 0
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	addi s2, a2, 0
	andi t0, s2, 3
	beqz t0, 235f
	beqz s3, 237f
238:
	lwu t0, 32(s4)
	sw t0, 48(s4)
	lwu t0, 36(s4)
	sw t0, 52(s4)
	sd s0, 56(s4)
	sd s5, 64(s4)
	sd s6, 72(s4)
	sd s7, 80(s4)
	sd s8, 88(s4)
	sd s9, 96(s4)
	sd s10, 104(s4)
	sd s11, 112(s4)
	sd ra, 120(s4)
	addi a2, s4, 48
	addi a3, s1, 0
	addi a4, s2, 0
	addi s11, s3, 0
	addi ra, s4, 0
	lla t4, {VG_CAST5_S1234}
	addi a1, zero, 12
	lbu a6, 0(a2)
	slli a6, a6, 24
	lbu t0, 1(a2)
	slli t0, t0, 16
	or a6, a6, t0
	lbu t0, 2(a2)
	slli t0, t0, 8
	or a6, a6, t0
	lbu t0, 3(a2)
	or a6, a6, t0
	lbu a7, 4(a2)
	slli a7, a7, 24
	lbu t0, 5(a2)
	slli t0, t0, 16
	or a7, a7, t0
	lbu t0, 6(a2)
	slli t0, t0, 8
	or a7, a7, t0
	lbu t0, 7(a2)
	or a7, a7, t0
	addi s8, a0, 0
	addi s9, a1, 0
	addi s10, zero, 1
239:
	beqz s10, 240f
	addi t0, s10, -1
	beqz t0, 242f
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	xor t5, t5, a7
	j 243f
242:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	add t5, t5, a7
243:
	j 241f
240:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	sub t5, t5, a7
241:
	lbu t6, 64(s8)
	addi t1, zero, 32
	sub t1, t1, t6
	srlw t1, t5, t1
	sllw t5, t5, t6
	or t5, t5, t1
	andi s0, t5, 255
	srliw s1, t5, 8
	andi s1, s1, 255
	srliw s2, t5, 16
	andi s2, s2, 255
	srliw s3, t5, 24
	slli t0, s0, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s1, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s0, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s1, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s0, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s1, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s0, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s1, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s0, s0, 4
	addi s0, s0, -17
	srli s1, s1, 4
	addi s1, s1, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
244:
	addi t3, t3, -256
	addi s0, s0, 1
	addi s1, s1, 1
	ld s5, 0(t3)
	ld s6, 16(t3)
	xor s6, s6, s5
	and s6, s6, t0
	xor s5, s5, s6
	ld s6, 32(t3)
	ld a5, 48(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t1
	xor s5, s5, s6
	ld s6, 64(t3)
	ld a5, 80(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 96(t3)
	ld t6, 112(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t2
	xor s5, s5, s6
	ld s6, 128(t3)
	ld a5, 144(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 160(t3)
	ld t6, 176(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	ld a5, 192(t3)
	ld t6, 208(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 224(t3)
	ld s7, 240(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t2
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t5
	xor s5, s5, s6
	srli s6, s0, 32
	srai a5, s1, 63
	slli a5, a5, 32
	or s6, s6, a5
	xor s5, s5, s4
	and s5, s5, s6
	xor s4, s4, s5
	bne t3, t4, 244b
	srli s5, s4, 32
	slli s4, s4, 32
	srli s4, s4, 32
	slli t0, s2, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s3, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s2, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s3, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s2, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s3, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s2, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s3, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s2, s2, 4
	addi s2, s2, -17
	srli s3, s3, 4
	addi s3, s3, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
245:
	addi t3, t3, -256
	addi s2, s2, 1
	addi s3, s3, 1
	ld s0, 8(t3)
	ld s1, 24(t3)
	xor s1, s1, s0
	and s1, s1, t0
	xor s0, s0, s1
	ld s1, 40(t3)
	ld a5, 56(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t1
	xor s0, s0, s1
	ld s1, 72(t3)
	ld a5, 88(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 104(t3)
	ld t6, 120(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t2
	xor s0, s0, s1
	ld s1, 136(t3)
	ld a5, 152(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 168(t3)
	ld t6, 184(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	ld a5, 200(t3)
	ld t6, 216(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 232(t3)
	ld s7, 248(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t2
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t5
	xor s0, s0, s1
	srli s1, s2, 32
	srai a5, s3, 63
	slli a5, a5, 32
	or s1, s1, a5
	xor s0, s0, s6
	and s0, s0, s1
	xor s6, s6, s0
	bne t3, t4, 245b
	srli s7, s6, 32
	slli s6, s6, 32
	srli s6, s6, 32
	beqz s10, 246f
	addi t0, s10, -1
	beqz t0, 248f
	sub t5, s7, s6
	add t5, t5, s5
	xor t5, t5, s4
	j 249f
248:
	xor t5, s7, s6
	sub t5, t5, s5
	add t5, t5, s4
249:
	j 247f
246:
	add t5, s7, s6
	xor t5, t5, s5
	sub t5, t5, s4
247:
	xor t5, t5, a6
	addi a6, a7, 0
	addi a7, t5, 0
	addi s8, s8, 4
	addi t0, s10, -2
	beqz t0, 250f
	addi s10, s10, 1
	j 251f
250:
	addi s10, zero, 0
251:
	addi s9, s9, -1
	bnez s9, 239b
	srli t0, a7, 24
	sb t0, 0(a2)
	srli t0, a7, 16
	sb t0, 1(a2)
	srli t0, a7, 8
	sb t0, 2(a2)
	srli t0, a7, 0
	sb t0, 3(a2)
	srli t0, a6, 24
	sb t0, 4(a2)
	srli t0, a6, 16
	sb t0, 5(a2)
	srli t0, a6, 8
	sb t0, 6(a2)
	srli t0, a6, 0
	sb t0, 7(a2)
	addi s1, a3, 0
	addi s2, a4, 0
	addi s3, s11, 0
	addi s4, ra, 0
	ld s0, 56(s4)
	ld s5, 64(s4)
	ld s6, 72(s4)
	ld s7, 80(s4)
	ld s8, 88(s4)
	ld s9, 96(s4)
	ld s10, 104(s4)
	ld s11, 112(s4)
	ld ra, 120(s4)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 48(s4)
	xor t0, t0, t1
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 52(s4)
	xor t0, t0, t1
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	addi s2, s2, 8
	addi s3, s3, -1
	bnez s3, 238b
237:
	j 236f
235:
	beqz s3, 252f
253:
	lwu t0, 32(s4)
	sw t0, 48(s4)
	lwu t0, 36(s4)
	sw t0, 52(s4)
	sd s0, 56(s4)
	sd s5, 64(s4)
	sd s6, 72(s4)
	sd s7, 80(s4)
	sd s8, 88(s4)
	sd s9, 96(s4)
	sd s10, 104(s4)
	sd s11, 112(s4)
	sd ra, 120(s4)
	addi a2, s4, 48
	addi a3, s1, 0
	addi a4, s2, 0
	addi s11, s3, 0
	addi ra, s4, 0
	lla t4, {VG_CAST5_S1234}
	addi a1, zero, 12
	lbu a6, 0(a2)
	slli a6, a6, 24
	lbu t0, 1(a2)
	slli t0, t0, 16
	or a6, a6, t0
	lbu t0, 2(a2)
	slli t0, t0, 8
	or a6, a6, t0
	lbu t0, 3(a2)
	or a6, a6, t0
	lbu a7, 4(a2)
	slli a7, a7, 24
	lbu t0, 5(a2)
	slli t0, t0, 16
	or a7, a7, t0
	lbu t0, 6(a2)
	slli t0, t0, 8
	or a7, a7, t0
	lbu t0, 7(a2)
	or a7, a7, t0
	addi s8, a0, 0
	addi s9, a1, 0
	addi s10, zero, 1
254:
	beqz s10, 255f
	addi t0, s10, -1
	beqz t0, 257f
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	xor t5, t5, a7
	j 258f
257:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	add t5, t5, a7
258:
	j 256f
255:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	sub t5, t5, a7
256:
	lbu t6, 64(s8)
	addi t1, zero, 32
	sub t1, t1, t6
	srlw t1, t5, t1
	sllw t5, t5, t6
	or t5, t5, t1
	andi s0, t5, 255
	srliw s1, t5, 8
	andi s1, s1, 255
	srliw s2, t5, 16
	andi s2, s2, 255
	srliw s3, t5, 24
	slli t0, s0, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s1, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s0, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s1, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s0, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s1, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s0, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s1, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s0, s0, 4
	addi s0, s0, -17
	srli s1, s1, 4
	addi s1, s1, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
259:
	addi t3, t3, -256
	addi s0, s0, 1
	addi s1, s1, 1
	ld s5, 0(t3)
	ld s6, 16(t3)
	xor s6, s6, s5
	and s6, s6, t0
	xor s5, s5, s6
	ld s6, 32(t3)
	ld a5, 48(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t1
	xor s5, s5, s6
	ld s6, 64(t3)
	ld a5, 80(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 96(t3)
	ld t6, 112(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t2
	xor s5, s5, s6
	ld s6, 128(t3)
	ld a5, 144(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 160(t3)
	ld t6, 176(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	ld a5, 192(t3)
	ld t6, 208(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 224(t3)
	ld s7, 240(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t2
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t5
	xor s5, s5, s6
	srli s6, s0, 32
	srai a5, s1, 63
	slli a5, a5, 32
	or s6, s6, a5
	xor s5, s5, s4
	and s5, s5, s6
	xor s4, s4, s5
	bne t3, t4, 259b
	srli s5, s4, 32
	slli s4, s4, 32
	srli s4, s4, 32
	slli t0, s2, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s3, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s2, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s3, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s2, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s3, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s2, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s3, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s2, s2, 4
	addi s2, s2, -17
	srli s3, s3, 4
	addi s3, s3, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
260:
	addi t3, t3, -256
	addi s2, s2, 1
	addi s3, s3, 1
	ld s0, 8(t3)
	ld s1, 24(t3)
	xor s1, s1, s0
	and s1, s1, t0
	xor s0, s0, s1
	ld s1, 40(t3)
	ld a5, 56(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t1
	xor s0, s0, s1
	ld s1, 72(t3)
	ld a5, 88(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 104(t3)
	ld t6, 120(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t2
	xor s0, s0, s1
	ld s1, 136(t3)
	ld a5, 152(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 168(t3)
	ld t6, 184(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	ld a5, 200(t3)
	ld t6, 216(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 232(t3)
	ld s7, 248(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t2
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t5
	xor s0, s0, s1
	srli s1, s2, 32
	srai a5, s3, 63
	slli a5, a5, 32
	or s1, s1, a5
	xor s0, s0, s6
	and s0, s0, s1
	xor s6, s6, s0
	bne t3, t4, 260b
	srli s7, s6, 32
	slli s6, s6, 32
	srli s6, s6, 32
	beqz s10, 261f
	addi t0, s10, -1
	beqz t0, 263f
	sub t5, s7, s6
	add t5, t5, s5
	xor t5, t5, s4
	j 264f
263:
	xor t5, s7, s6
	sub t5, t5, s5
	add t5, t5, s4
264:
	j 262f
261:
	add t5, s7, s6
	xor t5, t5, s5
	sub t5, t5, s4
262:
	xor t5, t5, a6
	addi a6, a7, 0
	addi a7, t5, 0
	addi s8, s8, 4
	addi t0, s10, -2
	beqz t0, 265f
	addi s10, s10, 1
	j 266f
265:
	addi s10, zero, 0
266:
	addi s9, s9, -1
	bnez s9, 254b
	srli t0, a7, 24
	sb t0, 0(a2)
	srli t0, a7, 16
	sb t0, 1(a2)
	srli t0, a7, 8
	sb t0, 2(a2)
	srli t0, a7, 0
	sb t0, 3(a2)
	srli t0, a6, 24
	sb t0, 4(a2)
	srli t0, a6, 16
	sb t0, 5(a2)
	srli t0, a6, 8
	sb t0, 6(a2)
	srli t0, a6, 0
	sb t0, 7(a2)
	addi s1, a3, 0
	addi s2, a4, 0
	addi s3, s11, 0
	addi s4, ra, 0
	ld s0, 56(s4)
	ld s5, 64(s4)
	ld s6, 72(s4)
	ld s7, 80(s4)
	ld s8, 88(s4)
	ld s9, 96(s4)
	ld s10, 104(s4)
	ld s11, 112(s4)
	ld ra, 120(s4)
	lwu t0, 0(s2)
	lwu t1, 48(s4)
	xor t0, t0, t1
	sw t0, 0(s2)
	lwu t0, 4(s2)
	lwu t1, 52(s4)
	xor t0, t0, t1
	sw t0, 4(s2)
	lwu t0, 0(s2)
	sw t0, 32(s4)
	lwu t0, 4(s2)
	sw t0, 36(s4)
	addi s2, s2, 8
	addi s3, s3, -1
	bnez s3, 253b
252:
236:
	addi s2, s1, 0
	lwu t0, 32(s4)
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lwu t0, 36(s4)
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	addi t3, s4, 0
	ld s1, 0(t3)
	ld s2, 8(t3)
	ld s3, 16(t3)
	ld s4, 24(t3)
	addi t0, zero, 0
	addi t1, t3, 0
	addi t2, zero, 16
267:
	sd t0, 0(t1)
	addi t1, t1, 8
	addi t2, t2, -1
	bnez t2, 267b
	addi sp, sp, 128
21:
	addi t0, zero, 0
	addi sp, sp, -128
	addi t1, sp, 0
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	sd t0, 64(t1)
	sd t0, 72(t1)
	sd t0, 80(t1)
	sd t0, 88(t1)
	sd t0, 96(t1)
	sd t0, 104(t1)
	sd t0, 112(t1)
	sd t0, 120(t1)
	addi sp, sp, 128
	addi a0, zero, 0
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
	ret
	.option pop

vg_cast5_cfb64_decrypt:
	.option push
	.option arch, +m, +c
	addi t0, a1, 0
	addi a1, a2, 0
	addi a2, a3, 0
	addi a3, a4, 0
	addi t0, t0, -12
	beqz t0, 20f
	addi sp, sp, -128
	addi t0, sp, 0
	sd s1, 0(t0)
	sd s2, 8(t0)
	sd s3, 16(t0)
	sd s4, 24(t0)
	addi s4, t0, 0
	addi s1, a1, 0
	addi s2, a1, 0
	addi s3, a3, 0
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	addi s2, a2, 0
	andi t0, s2, 3
	beqz t0, 22f
	beqz s3, 24f
25:
	lwu t0, 32(s4)
	sw t0, 48(s4)
	lwu t0, 36(s4)
	sw t0, 52(s4)
	sd s0, 56(s4)
	sd s5, 64(s4)
	sd s6, 72(s4)
	sd s7, 80(s4)
	sd s8, 88(s4)
	sd s9, 96(s4)
	sd s10, 104(s4)
	sd s11, 112(s4)
	sd ra, 120(s4)
	addi a2, s4, 48
	addi a3, s1, 0
	addi a4, s2, 0
	addi s11, s3, 0
	addi ra, s4, 0
	lla t4, {VG_CAST5_S1234}
	addi a1, zero, 16
	lbu a6, 0(a2)
	slli a6, a6, 24
	lbu t0, 1(a2)
	slli t0, t0, 16
	or a6, a6, t0
	lbu t0, 2(a2)
	slli t0, t0, 8
	or a6, a6, t0
	lbu t0, 3(a2)
	or a6, a6, t0
	lbu a7, 4(a2)
	slli a7, a7, 24
	lbu t0, 5(a2)
	slli t0, t0, 16
	or a7, a7, t0
	lbu t0, 6(a2)
	slli t0, t0, 8
	or a7, a7, t0
	lbu t0, 7(a2)
	or a7, a7, t0
	addi s8, a0, 0
	addi s9, a1, 0
	addi s10, zero, 1
26:
	beqz s10, 27f
	addi t0, s10, -1
	beqz t0, 29f
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	xor t5, t5, a7
	j 210f
29:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	add t5, t5, a7
210:
	j 28f
27:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	sub t5, t5, a7
28:
	lbu t6, 64(s8)
	addi t1, zero, 32
	sub t1, t1, t6
	srlw t1, t5, t1
	sllw t5, t5, t6
	or t5, t5, t1
	andi s0, t5, 255
	srliw s1, t5, 8
	andi s1, s1, 255
	srliw s2, t5, 16
	andi s2, s2, 255
	srliw s3, t5, 24
	slli t0, s0, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s1, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s0, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s1, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s0, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s1, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s0, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s1, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s0, s0, 4
	addi s0, s0, -17
	srli s1, s1, 4
	addi s1, s1, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
211:
	addi t3, t3, -256
	addi s0, s0, 1
	addi s1, s1, 1
	ld s5, 0(t3)
	ld s6, 16(t3)
	xor s6, s6, s5
	and s6, s6, t0
	xor s5, s5, s6
	ld s6, 32(t3)
	ld a5, 48(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t1
	xor s5, s5, s6
	ld s6, 64(t3)
	ld a5, 80(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 96(t3)
	ld t6, 112(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t2
	xor s5, s5, s6
	ld s6, 128(t3)
	ld a5, 144(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 160(t3)
	ld t6, 176(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	ld a5, 192(t3)
	ld t6, 208(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 224(t3)
	ld s7, 240(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t2
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t5
	xor s5, s5, s6
	srli s6, s0, 32
	srai a5, s1, 63
	slli a5, a5, 32
	or s6, s6, a5
	xor s5, s5, s4
	and s5, s5, s6
	xor s4, s4, s5
	bne t3, t4, 211b
	srli s5, s4, 32
	slli s4, s4, 32
	srli s4, s4, 32
	slli t0, s2, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s3, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s2, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s3, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s2, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s3, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s2, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s3, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s2, s2, 4
	addi s2, s2, -17
	srli s3, s3, 4
	addi s3, s3, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
212:
	addi t3, t3, -256
	addi s2, s2, 1
	addi s3, s3, 1
	ld s0, 8(t3)
	ld s1, 24(t3)
	xor s1, s1, s0
	and s1, s1, t0
	xor s0, s0, s1
	ld s1, 40(t3)
	ld a5, 56(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t1
	xor s0, s0, s1
	ld s1, 72(t3)
	ld a5, 88(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 104(t3)
	ld t6, 120(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t2
	xor s0, s0, s1
	ld s1, 136(t3)
	ld a5, 152(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 168(t3)
	ld t6, 184(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	ld a5, 200(t3)
	ld t6, 216(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 232(t3)
	ld s7, 248(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t2
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t5
	xor s0, s0, s1
	srli s1, s2, 32
	srai a5, s3, 63
	slli a5, a5, 32
	or s1, s1, a5
	xor s0, s0, s6
	and s0, s0, s1
	xor s6, s6, s0
	bne t3, t4, 212b
	srli s7, s6, 32
	slli s6, s6, 32
	srli s6, s6, 32
	beqz s10, 213f
	addi t0, s10, -1
	beqz t0, 215f
	sub t5, s7, s6
	add t5, t5, s5
	xor t5, t5, s4
	j 216f
215:
	xor t5, s7, s6
	sub t5, t5, s5
	add t5, t5, s4
216:
	j 214f
213:
	add t5, s7, s6
	xor t5, t5, s5
	sub t5, t5, s4
214:
	xor t5, t5, a6
	addi a6, a7, 0
	addi a7, t5, 0
	addi s8, s8, 4
	addi t0, s10, -2
	beqz t0, 217f
	addi s10, s10, 1
	j 218f
217:
	addi s10, zero, 0
218:
	addi s9, s9, -1
	bnez s9, 26b
	srli t0, a7, 24
	sb t0, 0(a2)
	srli t0, a7, 16
	sb t0, 1(a2)
	srli t0, a7, 8
	sb t0, 2(a2)
	srli t0, a7, 0
	sb t0, 3(a2)
	srli t0, a6, 24
	sb t0, 4(a2)
	srli t0, a6, 16
	sb t0, 5(a2)
	srli t0, a6, 8
	sb t0, 6(a2)
	srli t0, a6, 0
	sb t0, 7(a2)
	addi s1, a3, 0
	addi s2, a4, 0
	addi s3, s11, 0
	addi s4, ra, 0
	ld s0, 56(s4)
	ld s5, 64(s4)
	ld s6, 72(s4)
	ld s7, 80(s4)
	ld s8, 88(s4)
	ld s9, 96(s4)
	ld s10, 104(s4)
	ld s11, 112(s4)
	ld ra, 120(s4)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 48(s4)
	xor t0, t0, t1
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 52(s4)
	xor t0, t0, t1
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	addi s2, s2, 8
	addi s3, s3, -1
	bnez s3, 25b
24:
	j 23f
22:
	beqz s3, 219f
220:
	lwu t0, 32(s4)
	sw t0, 48(s4)
	lwu t0, 36(s4)
	sw t0, 52(s4)
	sd s0, 56(s4)
	sd s5, 64(s4)
	sd s6, 72(s4)
	sd s7, 80(s4)
	sd s8, 88(s4)
	sd s9, 96(s4)
	sd s10, 104(s4)
	sd s11, 112(s4)
	sd ra, 120(s4)
	addi a2, s4, 48
	addi a3, s1, 0
	addi a4, s2, 0
	addi s11, s3, 0
	addi ra, s4, 0
	lla t4, {VG_CAST5_S1234}
	addi a1, zero, 16
	lbu a6, 0(a2)
	slli a6, a6, 24
	lbu t0, 1(a2)
	slli t0, t0, 16
	or a6, a6, t0
	lbu t0, 2(a2)
	slli t0, t0, 8
	or a6, a6, t0
	lbu t0, 3(a2)
	or a6, a6, t0
	lbu a7, 4(a2)
	slli a7, a7, 24
	lbu t0, 5(a2)
	slli t0, t0, 16
	or a7, a7, t0
	lbu t0, 6(a2)
	slli t0, t0, 8
	or a7, a7, t0
	lbu t0, 7(a2)
	or a7, a7, t0
	addi s8, a0, 0
	addi s9, a1, 0
	addi s10, zero, 1
221:
	beqz s10, 222f
	addi t0, s10, -1
	beqz t0, 224f
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	xor t5, t5, a7
	j 225f
224:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	add t5, t5, a7
225:
	j 223f
222:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	sub t5, t5, a7
223:
	lbu t6, 64(s8)
	addi t1, zero, 32
	sub t1, t1, t6
	srlw t1, t5, t1
	sllw t5, t5, t6
	or t5, t5, t1
	andi s0, t5, 255
	srliw s1, t5, 8
	andi s1, s1, 255
	srliw s2, t5, 16
	andi s2, s2, 255
	srliw s3, t5, 24
	slli t0, s0, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s1, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s0, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s1, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s0, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s1, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s0, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s1, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s0, s0, 4
	addi s0, s0, -17
	srli s1, s1, 4
	addi s1, s1, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
226:
	addi t3, t3, -256
	addi s0, s0, 1
	addi s1, s1, 1
	ld s5, 0(t3)
	ld s6, 16(t3)
	xor s6, s6, s5
	and s6, s6, t0
	xor s5, s5, s6
	ld s6, 32(t3)
	ld a5, 48(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t1
	xor s5, s5, s6
	ld s6, 64(t3)
	ld a5, 80(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 96(t3)
	ld t6, 112(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t2
	xor s5, s5, s6
	ld s6, 128(t3)
	ld a5, 144(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 160(t3)
	ld t6, 176(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	ld a5, 192(t3)
	ld t6, 208(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 224(t3)
	ld s7, 240(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t2
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t5
	xor s5, s5, s6
	srli s6, s0, 32
	srai a5, s1, 63
	slli a5, a5, 32
	or s6, s6, a5
	xor s5, s5, s4
	and s5, s5, s6
	xor s4, s4, s5
	bne t3, t4, 226b
	srli s5, s4, 32
	slli s4, s4, 32
	srli s4, s4, 32
	slli t0, s2, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s3, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s2, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s3, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s2, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s3, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s2, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s3, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s2, s2, 4
	addi s2, s2, -17
	srli s3, s3, 4
	addi s3, s3, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
227:
	addi t3, t3, -256
	addi s2, s2, 1
	addi s3, s3, 1
	ld s0, 8(t3)
	ld s1, 24(t3)
	xor s1, s1, s0
	and s1, s1, t0
	xor s0, s0, s1
	ld s1, 40(t3)
	ld a5, 56(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t1
	xor s0, s0, s1
	ld s1, 72(t3)
	ld a5, 88(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 104(t3)
	ld t6, 120(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t2
	xor s0, s0, s1
	ld s1, 136(t3)
	ld a5, 152(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 168(t3)
	ld t6, 184(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	ld a5, 200(t3)
	ld t6, 216(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 232(t3)
	ld s7, 248(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t2
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t5
	xor s0, s0, s1
	srli s1, s2, 32
	srai a5, s3, 63
	slli a5, a5, 32
	or s1, s1, a5
	xor s0, s0, s6
	and s0, s0, s1
	xor s6, s6, s0
	bne t3, t4, 227b
	srli s7, s6, 32
	slli s6, s6, 32
	srli s6, s6, 32
	beqz s10, 228f
	addi t0, s10, -1
	beqz t0, 230f
	sub t5, s7, s6
	add t5, t5, s5
	xor t5, t5, s4
	j 231f
230:
	xor t5, s7, s6
	sub t5, t5, s5
	add t5, t5, s4
231:
	j 229f
228:
	add t5, s7, s6
	xor t5, t5, s5
	sub t5, t5, s4
229:
	xor t5, t5, a6
	addi a6, a7, 0
	addi a7, t5, 0
	addi s8, s8, 4
	addi t0, s10, -2
	beqz t0, 232f
	addi s10, s10, 1
	j 233f
232:
	addi s10, zero, 0
233:
	addi s9, s9, -1
	bnez s9, 221b
	srli t0, a7, 24
	sb t0, 0(a2)
	srli t0, a7, 16
	sb t0, 1(a2)
	srli t0, a7, 8
	sb t0, 2(a2)
	srli t0, a7, 0
	sb t0, 3(a2)
	srli t0, a6, 24
	sb t0, 4(a2)
	srli t0, a6, 16
	sb t0, 5(a2)
	srli t0, a6, 8
	sb t0, 6(a2)
	srli t0, a6, 0
	sb t0, 7(a2)
	addi s1, a3, 0
	addi s2, a4, 0
	addi s3, s11, 0
	addi s4, ra, 0
	ld s0, 56(s4)
	ld s5, 64(s4)
	ld s6, 72(s4)
	ld s7, 80(s4)
	ld s8, 88(s4)
	ld s9, 96(s4)
	ld s10, 104(s4)
	ld s11, 112(s4)
	ld ra, 120(s4)
	lwu t0, 0(s2)
	sw t0, 32(s4)
	lwu t0, 4(s2)
	sw t0, 36(s4)
	lwu t0, 0(s2)
	lwu t1, 48(s4)
	xor t0, t0, t1
	sw t0, 0(s2)
	lwu t0, 4(s2)
	lwu t1, 52(s4)
	xor t0, t0, t1
	sw t0, 4(s2)
	addi s2, s2, 8
	addi s3, s3, -1
	bnez s3, 220b
219:
23:
	addi s2, s1, 0
	lwu t0, 32(s4)
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lwu t0, 36(s4)
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	addi t3, s4, 0
	ld s1, 0(t3)
	ld s2, 8(t3)
	ld s3, 16(t3)
	ld s4, 24(t3)
	addi t0, zero, 0
	addi t1, t3, 0
	addi t2, zero, 16
234:
	sd t0, 0(t1)
	addi t1, t1, 8
	addi t2, t2, -1
	bnez t2, 234b
	addi sp, sp, 128
	j 21f
20:
	addi sp, sp, -128
	addi t0, sp, 0
	sd s1, 0(t0)
	sd s2, 8(t0)
	sd s3, 16(t0)
	sd s4, 24(t0)
	addi s4, t0, 0
	addi s1, a1, 0
	addi s2, a1, 0
	addi s3, a3, 0
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	addi s2, a2, 0
	andi t0, s2, 3
	beqz t0, 235f
	beqz s3, 237f
238:
	lwu t0, 32(s4)
	sw t0, 48(s4)
	lwu t0, 36(s4)
	sw t0, 52(s4)
	sd s0, 56(s4)
	sd s5, 64(s4)
	sd s6, 72(s4)
	sd s7, 80(s4)
	sd s8, 88(s4)
	sd s9, 96(s4)
	sd s10, 104(s4)
	sd s11, 112(s4)
	sd ra, 120(s4)
	addi a2, s4, 48
	addi a3, s1, 0
	addi a4, s2, 0
	addi s11, s3, 0
	addi ra, s4, 0
	lla t4, {VG_CAST5_S1234}
	addi a1, zero, 12
	lbu a6, 0(a2)
	slli a6, a6, 24
	lbu t0, 1(a2)
	slli t0, t0, 16
	or a6, a6, t0
	lbu t0, 2(a2)
	slli t0, t0, 8
	or a6, a6, t0
	lbu t0, 3(a2)
	or a6, a6, t0
	lbu a7, 4(a2)
	slli a7, a7, 24
	lbu t0, 5(a2)
	slli t0, t0, 16
	or a7, a7, t0
	lbu t0, 6(a2)
	slli t0, t0, 8
	or a7, a7, t0
	lbu t0, 7(a2)
	or a7, a7, t0
	addi s8, a0, 0
	addi s9, a1, 0
	addi s10, zero, 1
239:
	beqz s10, 240f
	addi t0, s10, -1
	beqz t0, 242f
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	xor t5, t5, a7
	j 243f
242:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	add t5, t5, a7
243:
	j 241f
240:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	sub t5, t5, a7
241:
	lbu t6, 64(s8)
	addi t1, zero, 32
	sub t1, t1, t6
	srlw t1, t5, t1
	sllw t5, t5, t6
	or t5, t5, t1
	andi s0, t5, 255
	srliw s1, t5, 8
	andi s1, s1, 255
	srliw s2, t5, 16
	andi s2, s2, 255
	srliw s3, t5, 24
	slli t0, s0, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s1, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s0, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s1, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s0, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s1, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s0, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s1, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s0, s0, 4
	addi s0, s0, -17
	srli s1, s1, 4
	addi s1, s1, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
244:
	addi t3, t3, -256
	addi s0, s0, 1
	addi s1, s1, 1
	ld s5, 0(t3)
	ld s6, 16(t3)
	xor s6, s6, s5
	and s6, s6, t0
	xor s5, s5, s6
	ld s6, 32(t3)
	ld a5, 48(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t1
	xor s5, s5, s6
	ld s6, 64(t3)
	ld a5, 80(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 96(t3)
	ld t6, 112(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t2
	xor s5, s5, s6
	ld s6, 128(t3)
	ld a5, 144(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 160(t3)
	ld t6, 176(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	ld a5, 192(t3)
	ld t6, 208(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 224(t3)
	ld s7, 240(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t2
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t5
	xor s5, s5, s6
	srli s6, s0, 32
	srai a5, s1, 63
	slli a5, a5, 32
	or s6, s6, a5
	xor s5, s5, s4
	and s5, s5, s6
	xor s4, s4, s5
	bne t3, t4, 244b
	srli s5, s4, 32
	slli s4, s4, 32
	srli s4, s4, 32
	slli t0, s2, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s3, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s2, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s3, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s2, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s3, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s2, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s3, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s2, s2, 4
	addi s2, s2, -17
	srli s3, s3, 4
	addi s3, s3, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
245:
	addi t3, t3, -256
	addi s2, s2, 1
	addi s3, s3, 1
	ld s0, 8(t3)
	ld s1, 24(t3)
	xor s1, s1, s0
	and s1, s1, t0
	xor s0, s0, s1
	ld s1, 40(t3)
	ld a5, 56(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t1
	xor s0, s0, s1
	ld s1, 72(t3)
	ld a5, 88(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 104(t3)
	ld t6, 120(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t2
	xor s0, s0, s1
	ld s1, 136(t3)
	ld a5, 152(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 168(t3)
	ld t6, 184(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	ld a5, 200(t3)
	ld t6, 216(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 232(t3)
	ld s7, 248(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t2
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t5
	xor s0, s0, s1
	srli s1, s2, 32
	srai a5, s3, 63
	slli a5, a5, 32
	or s1, s1, a5
	xor s0, s0, s6
	and s0, s0, s1
	xor s6, s6, s0
	bne t3, t4, 245b
	srli s7, s6, 32
	slli s6, s6, 32
	srli s6, s6, 32
	beqz s10, 246f
	addi t0, s10, -1
	beqz t0, 248f
	sub t5, s7, s6
	add t5, t5, s5
	xor t5, t5, s4
	j 249f
248:
	xor t5, s7, s6
	sub t5, t5, s5
	add t5, t5, s4
249:
	j 247f
246:
	add t5, s7, s6
	xor t5, t5, s5
	sub t5, t5, s4
247:
	xor t5, t5, a6
	addi a6, a7, 0
	addi a7, t5, 0
	addi s8, s8, 4
	addi t0, s10, -2
	beqz t0, 250f
	addi s10, s10, 1
	j 251f
250:
	addi s10, zero, 0
251:
	addi s9, s9, -1
	bnez s9, 239b
	srli t0, a7, 24
	sb t0, 0(a2)
	srli t0, a7, 16
	sb t0, 1(a2)
	srli t0, a7, 8
	sb t0, 2(a2)
	srli t0, a7, 0
	sb t0, 3(a2)
	srli t0, a6, 24
	sb t0, 4(a2)
	srli t0, a6, 16
	sb t0, 5(a2)
	srli t0, a6, 8
	sb t0, 6(a2)
	srli t0, a6, 0
	sb t0, 7(a2)
	addi s1, a3, 0
	addi s2, a4, 0
	addi s3, s11, 0
	addi s4, ra, 0
	ld s0, 56(s4)
	ld s5, 64(s4)
	ld s6, 72(s4)
	ld s7, 80(s4)
	ld s8, 88(s4)
	ld s9, 96(s4)
	ld s10, 104(s4)
	ld s11, 112(s4)
	ld ra, 120(s4)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 48(s4)
	xor t0, t0, t1
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 52(s4)
	xor t0, t0, t1
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	addi s2, s2, 8
	addi s3, s3, -1
	bnez s3, 238b
237:
	j 236f
235:
	beqz s3, 252f
253:
	lwu t0, 32(s4)
	sw t0, 48(s4)
	lwu t0, 36(s4)
	sw t0, 52(s4)
	sd s0, 56(s4)
	sd s5, 64(s4)
	sd s6, 72(s4)
	sd s7, 80(s4)
	sd s8, 88(s4)
	sd s9, 96(s4)
	sd s10, 104(s4)
	sd s11, 112(s4)
	sd ra, 120(s4)
	addi a2, s4, 48
	addi a3, s1, 0
	addi a4, s2, 0
	addi s11, s3, 0
	addi ra, s4, 0
	lla t4, {VG_CAST5_S1234}
	addi a1, zero, 12
	lbu a6, 0(a2)
	slli a6, a6, 24
	lbu t0, 1(a2)
	slli t0, t0, 16
	or a6, a6, t0
	lbu t0, 2(a2)
	slli t0, t0, 8
	or a6, a6, t0
	lbu t0, 3(a2)
	or a6, a6, t0
	lbu a7, 4(a2)
	slli a7, a7, 24
	lbu t0, 5(a2)
	slli t0, t0, 16
	or a7, a7, t0
	lbu t0, 6(a2)
	slli t0, t0, 8
	or a7, a7, t0
	lbu t0, 7(a2)
	or a7, a7, t0
	addi s8, a0, 0
	addi s9, a1, 0
	addi s10, zero, 1
254:
	beqz s10, 255f
	addi t0, s10, -1
	beqz t0, 257f
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	xor t5, t5, a7
	j 258f
257:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	add t5, t5, a7
258:
	j 256f
255:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	sub t5, t5, a7
256:
	lbu t6, 64(s8)
	addi t1, zero, 32
	sub t1, t1, t6
	srlw t1, t5, t1
	sllw t5, t5, t6
	or t5, t5, t1
	andi s0, t5, 255
	srliw s1, t5, 8
	andi s1, s1, 255
	srliw s2, t5, 16
	andi s2, s2, 255
	srliw s3, t5, 24
	slli t0, s0, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s1, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s0, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s1, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s0, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s1, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s0, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s1, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s0, s0, 4
	addi s0, s0, -17
	srli s1, s1, 4
	addi s1, s1, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
259:
	addi t3, t3, -256
	addi s0, s0, 1
	addi s1, s1, 1
	ld s5, 0(t3)
	ld s6, 16(t3)
	xor s6, s6, s5
	and s6, s6, t0
	xor s5, s5, s6
	ld s6, 32(t3)
	ld a5, 48(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t1
	xor s5, s5, s6
	ld s6, 64(t3)
	ld a5, 80(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 96(t3)
	ld t6, 112(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t2
	xor s5, s5, s6
	ld s6, 128(t3)
	ld a5, 144(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 160(t3)
	ld t6, 176(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	ld a5, 192(t3)
	ld t6, 208(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 224(t3)
	ld s7, 240(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t2
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t5
	xor s5, s5, s6
	srli s6, s0, 32
	srai a5, s1, 63
	slli a5, a5, 32
	or s6, s6, a5
	xor s5, s5, s4
	and s5, s5, s6
	xor s4, s4, s5
	bne t3, t4, 259b
	srli s5, s4, 32
	slli s4, s4, 32
	srli s4, s4, 32
	slli t0, s2, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s3, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s2, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s3, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s2, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s3, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s2, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s3, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s2, s2, 4
	addi s2, s2, -17
	srli s3, s3, 4
	addi s3, s3, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
260:
	addi t3, t3, -256
	addi s2, s2, 1
	addi s3, s3, 1
	ld s0, 8(t3)
	ld s1, 24(t3)
	xor s1, s1, s0
	and s1, s1, t0
	xor s0, s0, s1
	ld s1, 40(t3)
	ld a5, 56(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t1
	xor s0, s0, s1
	ld s1, 72(t3)
	ld a5, 88(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 104(t3)
	ld t6, 120(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t2
	xor s0, s0, s1
	ld s1, 136(t3)
	ld a5, 152(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 168(t3)
	ld t6, 184(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	ld a5, 200(t3)
	ld t6, 216(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 232(t3)
	ld s7, 248(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t2
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t5
	xor s0, s0, s1
	srli s1, s2, 32
	srai a5, s3, 63
	slli a5, a5, 32
	or s1, s1, a5
	xor s0, s0, s6
	and s0, s0, s1
	xor s6, s6, s0
	bne t3, t4, 260b
	srli s7, s6, 32
	slli s6, s6, 32
	srli s6, s6, 32
	beqz s10, 261f
	addi t0, s10, -1
	beqz t0, 263f
	sub t5, s7, s6
	add t5, t5, s5
	xor t5, t5, s4
	j 264f
263:
	xor t5, s7, s6
	sub t5, t5, s5
	add t5, t5, s4
264:
	j 262f
261:
	add t5, s7, s6
	xor t5, t5, s5
	sub t5, t5, s4
262:
	xor t5, t5, a6
	addi a6, a7, 0
	addi a7, t5, 0
	addi s8, s8, 4
	addi t0, s10, -2
	beqz t0, 265f
	addi s10, s10, 1
	j 266f
265:
	addi s10, zero, 0
266:
	addi s9, s9, -1
	bnez s9, 254b
	srli t0, a7, 24
	sb t0, 0(a2)
	srli t0, a7, 16
	sb t0, 1(a2)
	srli t0, a7, 8
	sb t0, 2(a2)
	srli t0, a7, 0
	sb t0, 3(a2)
	srli t0, a6, 24
	sb t0, 4(a2)
	srli t0, a6, 16
	sb t0, 5(a2)
	srli t0, a6, 8
	sb t0, 6(a2)
	srli t0, a6, 0
	sb t0, 7(a2)
	addi s1, a3, 0
	addi s2, a4, 0
	addi s3, s11, 0
	addi s4, ra, 0
	ld s0, 56(s4)
	ld s5, 64(s4)
	ld s6, 72(s4)
	ld s7, 80(s4)
	ld s8, 88(s4)
	ld s9, 96(s4)
	ld s10, 104(s4)
	ld s11, 112(s4)
	ld ra, 120(s4)
	lwu t0, 0(s2)
	sw t0, 32(s4)
	lwu t0, 4(s2)
	sw t0, 36(s4)
	lwu t0, 0(s2)
	lwu t1, 48(s4)
	xor t0, t0, t1
	sw t0, 0(s2)
	lwu t0, 4(s2)
	lwu t1, 52(s4)
	xor t0, t0, t1
	sw t0, 4(s2)
	addi s2, s2, 8
	addi s3, s3, -1
	bnez s3, 253b
252:
236:
	addi s2, s1, 0
	lwu t0, 32(s4)
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lwu t0, 36(s4)
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	addi t3, s4, 0
	ld s1, 0(t3)
	ld s2, 8(t3)
	ld s3, 16(t3)
	ld s4, 24(t3)
	addi t0, zero, 0
	addi t1, t3, 0
	addi t2, zero, 16
267:
	sd t0, 0(t1)
	addi t1, t1, 8
	addi t2, t2, -1
	bnez t2, 267b
	addi sp, sp, 128
21:
	addi t0, zero, 0
	addi sp, sp, -128
	addi t1, sp, 0
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	sd t0, 64(t1)
	sd t0, 72(t1)
	sd t0, 80(t1)
	sd t0, 88(t1)
	sd t0, 96(t1)
	sd t0, 104(t1)
	sd t0, 112(t1)
	sd t0, 120(t1)
	addi sp, sp, 128
	addi a0, zero, 0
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
	ret
	.option pop

vg_cast5_cfb64_encrypt_final:
	.option push
	.option arch, +m, +c
	addi t0, a1, 0
	addi a1, a2, 0
	addi a2, a3, 0
	addi a3, a4, 0
	addi t0, t0, -12
	beqz t0, 20f
	addi sp, sp, -128
	addi t0, sp, 0
	sd s1, 0(t0)
	sd s2, 8(t0)
	sd s3, 16(t0)
	sd s4, 24(t0)
	addi s4, t0, 0
	addi s1, a1, 0
	addi s2, a1, 0
	addi s3, a3, 0
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	addi s2, a2, 0
	andi t0, s2, 3
	beqz t0, 22f
	beqz s3, 24f
25:
	lwu t0, 32(s4)
	sw t0, 48(s4)
	lwu t0, 36(s4)
	sw t0, 52(s4)
	sd s0, 56(s4)
	sd s5, 64(s4)
	sd s6, 72(s4)
	sd s7, 80(s4)
	sd s8, 88(s4)
	sd s9, 96(s4)
	sd s10, 104(s4)
	sd s11, 112(s4)
	sd ra, 120(s4)
	addi a2, s4, 48
	addi a3, s1, 0
	addi a4, s2, 0
	addi s11, s3, 0
	addi ra, s4, 0
	lla t4, {VG_CAST5_S1234}
	addi a1, zero, 16
	lbu a6, 0(a2)
	slli a6, a6, 24
	lbu t0, 1(a2)
	slli t0, t0, 16
	or a6, a6, t0
	lbu t0, 2(a2)
	slli t0, t0, 8
	or a6, a6, t0
	lbu t0, 3(a2)
	or a6, a6, t0
	lbu a7, 4(a2)
	slli a7, a7, 24
	lbu t0, 5(a2)
	slli t0, t0, 16
	or a7, a7, t0
	lbu t0, 6(a2)
	slli t0, t0, 8
	or a7, a7, t0
	lbu t0, 7(a2)
	or a7, a7, t0
	addi s8, a0, 0
	addi s9, a1, 0
	addi s10, zero, 1
26:
	beqz s10, 27f
	addi t0, s10, -1
	beqz t0, 29f
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	xor t5, t5, a7
	j 210f
29:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	add t5, t5, a7
210:
	j 28f
27:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	sub t5, t5, a7
28:
	lbu t6, 64(s8)
	addi t1, zero, 32
	sub t1, t1, t6
	srlw t1, t5, t1
	sllw t5, t5, t6
	or t5, t5, t1
	andi s0, t5, 255
	srliw s1, t5, 8
	andi s1, s1, 255
	srliw s2, t5, 16
	andi s2, s2, 255
	srliw s3, t5, 24
	slli t0, s0, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s1, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s0, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s1, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s0, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s1, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s0, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s1, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s0, s0, 4
	addi s0, s0, -17
	srli s1, s1, 4
	addi s1, s1, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
211:
	addi t3, t3, -256
	addi s0, s0, 1
	addi s1, s1, 1
	ld s5, 0(t3)
	ld s6, 16(t3)
	xor s6, s6, s5
	and s6, s6, t0
	xor s5, s5, s6
	ld s6, 32(t3)
	ld a5, 48(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t1
	xor s5, s5, s6
	ld s6, 64(t3)
	ld a5, 80(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 96(t3)
	ld t6, 112(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t2
	xor s5, s5, s6
	ld s6, 128(t3)
	ld a5, 144(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 160(t3)
	ld t6, 176(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	ld a5, 192(t3)
	ld t6, 208(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 224(t3)
	ld s7, 240(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t2
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t5
	xor s5, s5, s6
	srli s6, s0, 32
	srai a5, s1, 63
	slli a5, a5, 32
	or s6, s6, a5
	xor s5, s5, s4
	and s5, s5, s6
	xor s4, s4, s5
	bne t3, t4, 211b
	srli s5, s4, 32
	slli s4, s4, 32
	srli s4, s4, 32
	slli t0, s2, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s3, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s2, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s3, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s2, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s3, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s2, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s3, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s2, s2, 4
	addi s2, s2, -17
	srli s3, s3, 4
	addi s3, s3, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
212:
	addi t3, t3, -256
	addi s2, s2, 1
	addi s3, s3, 1
	ld s0, 8(t3)
	ld s1, 24(t3)
	xor s1, s1, s0
	and s1, s1, t0
	xor s0, s0, s1
	ld s1, 40(t3)
	ld a5, 56(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t1
	xor s0, s0, s1
	ld s1, 72(t3)
	ld a5, 88(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 104(t3)
	ld t6, 120(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t2
	xor s0, s0, s1
	ld s1, 136(t3)
	ld a5, 152(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 168(t3)
	ld t6, 184(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	ld a5, 200(t3)
	ld t6, 216(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 232(t3)
	ld s7, 248(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t2
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t5
	xor s0, s0, s1
	srli s1, s2, 32
	srai a5, s3, 63
	slli a5, a5, 32
	or s1, s1, a5
	xor s0, s0, s6
	and s0, s0, s1
	xor s6, s6, s0
	bne t3, t4, 212b
	srli s7, s6, 32
	slli s6, s6, 32
	srli s6, s6, 32
	beqz s10, 213f
	addi t0, s10, -1
	beqz t0, 215f
	sub t5, s7, s6
	add t5, t5, s5
	xor t5, t5, s4
	j 216f
215:
	xor t5, s7, s6
	sub t5, t5, s5
	add t5, t5, s4
216:
	j 214f
213:
	add t5, s7, s6
	xor t5, t5, s5
	sub t5, t5, s4
214:
	xor t5, t5, a6
	addi a6, a7, 0
	addi a7, t5, 0
	addi s8, s8, 4
	addi t0, s10, -2
	beqz t0, 217f
	addi s10, s10, 1
	j 218f
217:
	addi s10, zero, 0
218:
	addi s9, s9, -1
	bnez s9, 26b
	srli t0, a7, 24
	sb t0, 0(a2)
	srli t0, a7, 16
	sb t0, 1(a2)
	srli t0, a7, 8
	sb t0, 2(a2)
	srli t0, a7, 0
	sb t0, 3(a2)
	srli t0, a6, 24
	sb t0, 4(a2)
	srli t0, a6, 16
	sb t0, 5(a2)
	srli t0, a6, 8
	sb t0, 6(a2)
	srli t0, a6, 0
	sb t0, 7(a2)
	addi s1, a3, 0
	addi s2, a4, 0
	addi s3, s11, 0
	addi s4, ra, 0
	ld s0, 56(s4)
	ld s5, 64(s4)
	ld s6, 72(s4)
	ld s7, 80(s4)
	ld s8, 88(s4)
	ld s9, 96(s4)
	ld s10, 104(s4)
	ld s11, 112(s4)
	ld ra, 120(s4)
	addi t0, zero, 8
	bltu s3, t0, 219f
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 48(s4)
	xor t0, t0, t1
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 52(s4)
	xor t0, t0, t1
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	addi s2, s2, 8
	addi s3, s3, -8
	j 220f
219:
	lwu t0, 48(s4)
	sw t0, 32(s4)
	lwu t0, 52(s4)
	sw t0, 36(s4)
	addi t2, s4, 48
221:
	lbu t0, 0(s2)
	lbu t1, 0(t2)
	xor t0, t0, t1
	sb t0, 0(s2)
	addi s2, s2, 1
	addi t2, t2, 1
	addi s3, s3, -1
	bnez s3, 221b
220:
	bnez s3, 25b
24:
	j 23f
22:
	beqz s3, 222f
223:
	lwu t0, 32(s4)
	sw t0, 48(s4)
	lwu t0, 36(s4)
	sw t0, 52(s4)
	sd s0, 56(s4)
	sd s5, 64(s4)
	sd s6, 72(s4)
	sd s7, 80(s4)
	sd s8, 88(s4)
	sd s9, 96(s4)
	sd s10, 104(s4)
	sd s11, 112(s4)
	sd ra, 120(s4)
	addi a2, s4, 48
	addi a3, s1, 0
	addi a4, s2, 0
	addi s11, s3, 0
	addi ra, s4, 0
	lla t4, {VG_CAST5_S1234}
	addi a1, zero, 16
	lbu a6, 0(a2)
	slli a6, a6, 24
	lbu t0, 1(a2)
	slli t0, t0, 16
	or a6, a6, t0
	lbu t0, 2(a2)
	slli t0, t0, 8
	or a6, a6, t0
	lbu t0, 3(a2)
	or a6, a6, t0
	lbu a7, 4(a2)
	slli a7, a7, 24
	lbu t0, 5(a2)
	slli t0, t0, 16
	or a7, a7, t0
	lbu t0, 6(a2)
	slli t0, t0, 8
	or a7, a7, t0
	lbu t0, 7(a2)
	or a7, a7, t0
	addi s8, a0, 0
	addi s9, a1, 0
	addi s10, zero, 1
224:
	beqz s10, 225f
	addi t0, s10, -1
	beqz t0, 227f
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	xor t5, t5, a7
	j 228f
227:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	add t5, t5, a7
228:
	j 226f
225:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	sub t5, t5, a7
226:
	lbu t6, 64(s8)
	addi t1, zero, 32
	sub t1, t1, t6
	srlw t1, t5, t1
	sllw t5, t5, t6
	or t5, t5, t1
	andi s0, t5, 255
	srliw s1, t5, 8
	andi s1, s1, 255
	srliw s2, t5, 16
	andi s2, s2, 255
	srliw s3, t5, 24
	slli t0, s0, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s1, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s0, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s1, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s0, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s1, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s0, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s1, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s0, s0, 4
	addi s0, s0, -17
	srli s1, s1, 4
	addi s1, s1, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
229:
	addi t3, t3, -256
	addi s0, s0, 1
	addi s1, s1, 1
	ld s5, 0(t3)
	ld s6, 16(t3)
	xor s6, s6, s5
	and s6, s6, t0
	xor s5, s5, s6
	ld s6, 32(t3)
	ld a5, 48(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t1
	xor s5, s5, s6
	ld s6, 64(t3)
	ld a5, 80(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 96(t3)
	ld t6, 112(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t2
	xor s5, s5, s6
	ld s6, 128(t3)
	ld a5, 144(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 160(t3)
	ld t6, 176(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	ld a5, 192(t3)
	ld t6, 208(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 224(t3)
	ld s7, 240(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t2
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t5
	xor s5, s5, s6
	srli s6, s0, 32
	srai a5, s1, 63
	slli a5, a5, 32
	or s6, s6, a5
	xor s5, s5, s4
	and s5, s5, s6
	xor s4, s4, s5
	bne t3, t4, 229b
	srli s5, s4, 32
	slli s4, s4, 32
	srli s4, s4, 32
	slli t0, s2, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s3, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s2, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s3, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s2, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s3, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s2, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s3, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s2, s2, 4
	addi s2, s2, -17
	srli s3, s3, 4
	addi s3, s3, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
230:
	addi t3, t3, -256
	addi s2, s2, 1
	addi s3, s3, 1
	ld s0, 8(t3)
	ld s1, 24(t3)
	xor s1, s1, s0
	and s1, s1, t0
	xor s0, s0, s1
	ld s1, 40(t3)
	ld a5, 56(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t1
	xor s0, s0, s1
	ld s1, 72(t3)
	ld a5, 88(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 104(t3)
	ld t6, 120(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t2
	xor s0, s0, s1
	ld s1, 136(t3)
	ld a5, 152(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 168(t3)
	ld t6, 184(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	ld a5, 200(t3)
	ld t6, 216(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 232(t3)
	ld s7, 248(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t2
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t5
	xor s0, s0, s1
	srli s1, s2, 32
	srai a5, s3, 63
	slli a5, a5, 32
	or s1, s1, a5
	xor s0, s0, s6
	and s0, s0, s1
	xor s6, s6, s0
	bne t3, t4, 230b
	srli s7, s6, 32
	slli s6, s6, 32
	srli s6, s6, 32
	beqz s10, 231f
	addi t0, s10, -1
	beqz t0, 233f
	sub t5, s7, s6
	add t5, t5, s5
	xor t5, t5, s4
	j 234f
233:
	xor t5, s7, s6
	sub t5, t5, s5
	add t5, t5, s4
234:
	j 232f
231:
	add t5, s7, s6
	xor t5, t5, s5
	sub t5, t5, s4
232:
	xor t5, t5, a6
	addi a6, a7, 0
	addi a7, t5, 0
	addi s8, s8, 4
	addi t0, s10, -2
	beqz t0, 235f
	addi s10, s10, 1
	j 236f
235:
	addi s10, zero, 0
236:
	addi s9, s9, -1
	bnez s9, 224b
	srli t0, a7, 24
	sb t0, 0(a2)
	srli t0, a7, 16
	sb t0, 1(a2)
	srli t0, a7, 8
	sb t0, 2(a2)
	srli t0, a7, 0
	sb t0, 3(a2)
	srli t0, a6, 24
	sb t0, 4(a2)
	srli t0, a6, 16
	sb t0, 5(a2)
	srli t0, a6, 8
	sb t0, 6(a2)
	srli t0, a6, 0
	sb t0, 7(a2)
	addi s1, a3, 0
	addi s2, a4, 0
	addi s3, s11, 0
	addi s4, ra, 0
	ld s0, 56(s4)
	ld s5, 64(s4)
	ld s6, 72(s4)
	ld s7, 80(s4)
	ld s8, 88(s4)
	ld s9, 96(s4)
	ld s10, 104(s4)
	ld s11, 112(s4)
	ld ra, 120(s4)
	addi t0, zero, 8
	bltu s3, t0, 237f
	lwu t0, 0(s2)
	lwu t1, 48(s4)
	xor t0, t0, t1
	sw t0, 0(s2)
	lwu t0, 4(s2)
	lwu t1, 52(s4)
	xor t0, t0, t1
	sw t0, 4(s2)
	lwu t0, 0(s2)
	sw t0, 32(s4)
	lwu t0, 4(s2)
	sw t0, 36(s4)
	addi s2, s2, 8
	addi s3, s3, -8
	j 238f
237:
	lwu t0, 48(s4)
	sw t0, 32(s4)
	lwu t0, 52(s4)
	sw t0, 36(s4)
	addi t2, s4, 48
239:
	lbu t0, 0(s2)
	lbu t1, 0(t2)
	xor t0, t0, t1
	sb t0, 0(s2)
	addi s2, s2, 1
	addi t2, t2, 1
	addi s3, s3, -1
	bnez s3, 239b
238:
	bnez s3, 223b
222:
23:
	addi s2, s1, 0
	lwu t0, 32(s4)
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lwu t0, 36(s4)
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	addi t3, s4, 0
	ld s1, 0(t3)
	ld s2, 8(t3)
	ld s3, 16(t3)
	ld s4, 24(t3)
	addi t0, zero, 0
	addi t1, t3, 0
	addi t2, zero, 16
240:
	sd t0, 0(t1)
	addi t1, t1, 8
	addi t2, t2, -1
	bnez t2, 240b
	addi sp, sp, 128
	j 21f
20:
	addi sp, sp, -128
	addi t0, sp, 0
	sd s1, 0(t0)
	sd s2, 8(t0)
	sd s3, 16(t0)
	sd s4, 24(t0)
	addi s4, t0, 0
	addi s1, a1, 0
	addi s2, a1, 0
	addi s3, a3, 0
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	addi s2, a2, 0
	andi t0, s2, 3
	beqz t0, 241f
	beqz s3, 243f
244:
	lwu t0, 32(s4)
	sw t0, 48(s4)
	lwu t0, 36(s4)
	sw t0, 52(s4)
	sd s0, 56(s4)
	sd s5, 64(s4)
	sd s6, 72(s4)
	sd s7, 80(s4)
	sd s8, 88(s4)
	sd s9, 96(s4)
	sd s10, 104(s4)
	sd s11, 112(s4)
	sd ra, 120(s4)
	addi a2, s4, 48
	addi a3, s1, 0
	addi a4, s2, 0
	addi s11, s3, 0
	addi ra, s4, 0
	lla t4, {VG_CAST5_S1234}
	addi a1, zero, 12
	lbu a6, 0(a2)
	slli a6, a6, 24
	lbu t0, 1(a2)
	slli t0, t0, 16
	or a6, a6, t0
	lbu t0, 2(a2)
	slli t0, t0, 8
	or a6, a6, t0
	lbu t0, 3(a2)
	or a6, a6, t0
	lbu a7, 4(a2)
	slli a7, a7, 24
	lbu t0, 5(a2)
	slli t0, t0, 16
	or a7, a7, t0
	lbu t0, 6(a2)
	slli t0, t0, 8
	or a7, a7, t0
	lbu t0, 7(a2)
	or a7, a7, t0
	addi s8, a0, 0
	addi s9, a1, 0
	addi s10, zero, 1
245:
	beqz s10, 246f
	addi t0, s10, -1
	beqz t0, 248f
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	xor t5, t5, a7
	j 249f
248:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	add t5, t5, a7
249:
	j 247f
246:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	sub t5, t5, a7
247:
	lbu t6, 64(s8)
	addi t1, zero, 32
	sub t1, t1, t6
	srlw t1, t5, t1
	sllw t5, t5, t6
	or t5, t5, t1
	andi s0, t5, 255
	srliw s1, t5, 8
	andi s1, s1, 255
	srliw s2, t5, 16
	andi s2, s2, 255
	srliw s3, t5, 24
	slli t0, s0, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s1, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s0, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s1, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s0, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s1, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s0, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s1, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s0, s0, 4
	addi s0, s0, -17
	srli s1, s1, 4
	addi s1, s1, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
250:
	addi t3, t3, -256
	addi s0, s0, 1
	addi s1, s1, 1
	ld s5, 0(t3)
	ld s6, 16(t3)
	xor s6, s6, s5
	and s6, s6, t0
	xor s5, s5, s6
	ld s6, 32(t3)
	ld a5, 48(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t1
	xor s5, s5, s6
	ld s6, 64(t3)
	ld a5, 80(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 96(t3)
	ld t6, 112(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t2
	xor s5, s5, s6
	ld s6, 128(t3)
	ld a5, 144(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 160(t3)
	ld t6, 176(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	ld a5, 192(t3)
	ld t6, 208(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 224(t3)
	ld s7, 240(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t2
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t5
	xor s5, s5, s6
	srli s6, s0, 32
	srai a5, s1, 63
	slli a5, a5, 32
	or s6, s6, a5
	xor s5, s5, s4
	and s5, s5, s6
	xor s4, s4, s5
	bne t3, t4, 250b
	srli s5, s4, 32
	slli s4, s4, 32
	srli s4, s4, 32
	slli t0, s2, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s3, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s2, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s3, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s2, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s3, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s2, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s3, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s2, s2, 4
	addi s2, s2, -17
	srli s3, s3, 4
	addi s3, s3, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
251:
	addi t3, t3, -256
	addi s2, s2, 1
	addi s3, s3, 1
	ld s0, 8(t3)
	ld s1, 24(t3)
	xor s1, s1, s0
	and s1, s1, t0
	xor s0, s0, s1
	ld s1, 40(t3)
	ld a5, 56(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t1
	xor s0, s0, s1
	ld s1, 72(t3)
	ld a5, 88(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 104(t3)
	ld t6, 120(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t2
	xor s0, s0, s1
	ld s1, 136(t3)
	ld a5, 152(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 168(t3)
	ld t6, 184(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	ld a5, 200(t3)
	ld t6, 216(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 232(t3)
	ld s7, 248(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t2
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t5
	xor s0, s0, s1
	srli s1, s2, 32
	srai a5, s3, 63
	slli a5, a5, 32
	or s1, s1, a5
	xor s0, s0, s6
	and s0, s0, s1
	xor s6, s6, s0
	bne t3, t4, 251b
	srli s7, s6, 32
	slli s6, s6, 32
	srli s6, s6, 32
	beqz s10, 252f
	addi t0, s10, -1
	beqz t0, 254f
	sub t5, s7, s6
	add t5, t5, s5
	xor t5, t5, s4
	j 255f
254:
	xor t5, s7, s6
	sub t5, t5, s5
	add t5, t5, s4
255:
	j 253f
252:
	add t5, s7, s6
	xor t5, t5, s5
	sub t5, t5, s4
253:
	xor t5, t5, a6
	addi a6, a7, 0
	addi a7, t5, 0
	addi s8, s8, 4
	addi t0, s10, -2
	beqz t0, 256f
	addi s10, s10, 1
	j 257f
256:
	addi s10, zero, 0
257:
	addi s9, s9, -1
	bnez s9, 245b
	srli t0, a7, 24
	sb t0, 0(a2)
	srli t0, a7, 16
	sb t0, 1(a2)
	srli t0, a7, 8
	sb t0, 2(a2)
	srli t0, a7, 0
	sb t0, 3(a2)
	srli t0, a6, 24
	sb t0, 4(a2)
	srli t0, a6, 16
	sb t0, 5(a2)
	srli t0, a6, 8
	sb t0, 6(a2)
	srli t0, a6, 0
	sb t0, 7(a2)
	addi s1, a3, 0
	addi s2, a4, 0
	addi s3, s11, 0
	addi s4, ra, 0
	ld s0, 56(s4)
	ld s5, 64(s4)
	ld s6, 72(s4)
	ld s7, 80(s4)
	ld s8, 88(s4)
	ld s9, 96(s4)
	ld s10, 104(s4)
	ld s11, 112(s4)
	ld ra, 120(s4)
	addi t0, zero, 8
	bltu s3, t0, 258f
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 48(s4)
	xor t0, t0, t1
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 52(s4)
	xor t0, t0, t1
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	addi s2, s2, 8
	addi s3, s3, -8
	j 259f
258:
	lwu t0, 48(s4)
	sw t0, 32(s4)
	lwu t0, 52(s4)
	sw t0, 36(s4)
	addi t2, s4, 48
260:
	lbu t0, 0(s2)
	lbu t1, 0(t2)
	xor t0, t0, t1
	sb t0, 0(s2)
	addi s2, s2, 1
	addi t2, t2, 1
	addi s3, s3, -1
	bnez s3, 260b
259:
	bnez s3, 244b
243:
	j 242f
241:
	beqz s3, 261f
262:
	lwu t0, 32(s4)
	sw t0, 48(s4)
	lwu t0, 36(s4)
	sw t0, 52(s4)
	sd s0, 56(s4)
	sd s5, 64(s4)
	sd s6, 72(s4)
	sd s7, 80(s4)
	sd s8, 88(s4)
	sd s9, 96(s4)
	sd s10, 104(s4)
	sd s11, 112(s4)
	sd ra, 120(s4)
	addi a2, s4, 48
	addi a3, s1, 0
	addi a4, s2, 0
	addi s11, s3, 0
	addi ra, s4, 0
	lla t4, {VG_CAST5_S1234}
	addi a1, zero, 12
	lbu a6, 0(a2)
	slli a6, a6, 24
	lbu t0, 1(a2)
	slli t0, t0, 16
	or a6, a6, t0
	lbu t0, 2(a2)
	slli t0, t0, 8
	or a6, a6, t0
	lbu t0, 3(a2)
	or a6, a6, t0
	lbu a7, 4(a2)
	slli a7, a7, 24
	lbu t0, 5(a2)
	slli t0, t0, 16
	or a7, a7, t0
	lbu t0, 6(a2)
	slli t0, t0, 8
	or a7, a7, t0
	lbu t0, 7(a2)
	or a7, a7, t0
	addi s8, a0, 0
	addi s9, a1, 0
	addi s10, zero, 1
263:
	beqz s10, 264f
	addi t0, s10, -1
	beqz t0, 266f
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	xor t5, t5, a7
	j 267f
266:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	add t5, t5, a7
267:
	j 265f
264:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	sub t5, t5, a7
265:
	lbu t6, 64(s8)
	addi t1, zero, 32
	sub t1, t1, t6
	srlw t1, t5, t1
	sllw t5, t5, t6
	or t5, t5, t1
	andi s0, t5, 255
	srliw s1, t5, 8
	andi s1, s1, 255
	srliw s2, t5, 16
	andi s2, s2, 255
	srliw s3, t5, 24
	slli t0, s0, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s1, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s0, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s1, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s0, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s1, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s0, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s1, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s0, s0, 4
	addi s0, s0, -17
	srli s1, s1, 4
	addi s1, s1, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
268:
	addi t3, t3, -256
	addi s0, s0, 1
	addi s1, s1, 1
	ld s5, 0(t3)
	ld s6, 16(t3)
	xor s6, s6, s5
	and s6, s6, t0
	xor s5, s5, s6
	ld s6, 32(t3)
	ld a5, 48(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t1
	xor s5, s5, s6
	ld s6, 64(t3)
	ld a5, 80(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 96(t3)
	ld t6, 112(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t2
	xor s5, s5, s6
	ld s6, 128(t3)
	ld a5, 144(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 160(t3)
	ld t6, 176(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	ld a5, 192(t3)
	ld t6, 208(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 224(t3)
	ld s7, 240(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t2
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t5
	xor s5, s5, s6
	srli s6, s0, 32
	srai a5, s1, 63
	slli a5, a5, 32
	or s6, s6, a5
	xor s5, s5, s4
	and s5, s5, s6
	xor s4, s4, s5
	bne t3, t4, 268b
	srli s5, s4, 32
	slli s4, s4, 32
	srli s4, s4, 32
	slli t0, s2, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s3, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s2, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s3, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s2, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s3, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s2, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s3, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s2, s2, 4
	addi s2, s2, -17
	srli s3, s3, 4
	addi s3, s3, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
269:
	addi t3, t3, -256
	addi s2, s2, 1
	addi s3, s3, 1
	ld s0, 8(t3)
	ld s1, 24(t3)
	xor s1, s1, s0
	and s1, s1, t0
	xor s0, s0, s1
	ld s1, 40(t3)
	ld a5, 56(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t1
	xor s0, s0, s1
	ld s1, 72(t3)
	ld a5, 88(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 104(t3)
	ld t6, 120(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t2
	xor s0, s0, s1
	ld s1, 136(t3)
	ld a5, 152(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 168(t3)
	ld t6, 184(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	ld a5, 200(t3)
	ld t6, 216(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 232(t3)
	ld s7, 248(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t2
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t5
	xor s0, s0, s1
	srli s1, s2, 32
	srai a5, s3, 63
	slli a5, a5, 32
	or s1, s1, a5
	xor s0, s0, s6
	and s0, s0, s1
	xor s6, s6, s0
	bne t3, t4, 269b
	srli s7, s6, 32
	slli s6, s6, 32
	srli s6, s6, 32
	beqz s10, 270f
	addi t0, s10, -1
	beqz t0, 272f
	sub t5, s7, s6
	add t5, t5, s5
	xor t5, t5, s4
	j 273f
272:
	xor t5, s7, s6
	sub t5, t5, s5
	add t5, t5, s4
273:
	j 271f
270:
	add t5, s7, s6
	xor t5, t5, s5
	sub t5, t5, s4
271:
	xor t5, t5, a6
	addi a6, a7, 0
	addi a7, t5, 0
	addi s8, s8, 4
	addi t0, s10, -2
	beqz t0, 274f
	addi s10, s10, 1
	j 275f
274:
	addi s10, zero, 0
275:
	addi s9, s9, -1
	bnez s9, 263b
	srli t0, a7, 24
	sb t0, 0(a2)
	srli t0, a7, 16
	sb t0, 1(a2)
	srli t0, a7, 8
	sb t0, 2(a2)
	srli t0, a7, 0
	sb t0, 3(a2)
	srli t0, a6, 24
	sb t0, 4(a2)
	srli t0, a6, 16
	sb t0, 5(a2)
	srli t0, a6, 8
	sb t0, 6(a2)
	srli t0, a6, 0
	sb t0, 7(a2)
	addi s1, a3, 0
	addi s2, a4, 0
	addi s3, s11, 0
	addi s4, ra, 0
	ld s0, 56(s4)
	ld s5, 64(s4)
	ld s6, 72(s4)
	ld s7, 80(s4)
	ld s8, 88(s4)
	ld s9, 96(s4)
	ld s10, 104(s4)
	ld s11, 112(s4)
	ld ra, 120(s4)
	addi t0, zero, 8
	bltu s3, t0, 276f
	lwu t0, 0(s2)
	lwu t1, 48(s4)
	xor t0, t0, t1
	sw t0, 0(s2)
	lwu t0, 4(s2)
	lwu t1, 52(s4)
	xor t0, t0, t1
	sw t0, 4(s2)
	lwu t0, 0(s2)
	sw t0, 32(s4)
	lwu t0, 4(s2)
	sw t0, 36(s4)
	addi s2, s2, 8
	addi s3, s3, -8
	j 277f
276:
	lwu t0, 48(s4)
	sw t0, 32(s4)
	lwu t0, 52(s4)
	sw t0, 36(s4)
	addi t2, s4, 48
278:
	lbu t0, 0(s2)
	lbu t1, 0(t2)
	xor t0, t0, t1
	sb t0, 0(s2)
	addi s2, s2, 1
	addi t2, t2, 1
	addi s3, s3, -1
	bnez s3, 278b
277:
	bnez s3, 262b
261:
242:
	addi s2, s1, 0
	lwu t0, 32(s4)
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lwu t0, 36(s4)
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	addi t3, s4, 0
	ld s1, 0(t3)
	ld s2, 8(t3)
	ld s3, 16(t3)
	ld s4, 24(t3)
	addi t0, zero, 0
	addi t1, t3, 0
	addi t2, zero, 16
279:
	sd t0, 0(t1)
	addi t1, t1, 8
	addi t2, t2, -1
	bnez t2, 279b
	addi sp, sp, 128
21:
	addi t0, zero, 0
	addi sp, sp, -128
	addi t1, sp, 0
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	sd t0, 64(t1)
	sd t0, 72(t1)
	sd t0, 80(t1)
	sd t0, 88(t1)
	sd t0, 96(t1)
	sd t0, 104(t1)
	sd t0, 112(t1)
	sd t0, 120(t1)
	addi sp, sp, 128
	addi a0, zero, 0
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
	ret
	.option pop

vg_cast5_cfb64_decrypt_final:
	.option push
	.option arch, +m, +c
	addi t0, a1, 0
	addi a1, a2, 0
	addi a2, a3, 0
	addi a3, a4, 0
	addi t0, t0, -12
	beqz t0, 20f
	addi sp, sp, -128
	addi t0, sp, 0
	sd s1, 0(t0)
	sd s2, 8(t0)
	sd s3, 16(t0)
	sd s4, 24(t0)
	addi s4, t0, 0
	addi s1, a1, 0
	addi s2, a1, 0
	addi s3, a3, 0
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	addi s2, a2, 0
	andi t0, s2, 3
	beqz t0, 22f
	beqz s3, 24f
25:
	lwu t0, 32(s4)
	sw t0, 48(s4)
	lwu t0, 36(s4)
	sw t0, 52(s4)
	sd s0, 56(s4)
	sd s5, 64(s4)
	sd s6, 72(s4)
	sd s7, 80(s4)
	sd s8, 88(s4)
	sd s9, 96(s4)
	sd s10, 104(s4)
	sd s11, 112(s4)
	sd ra, 120(s4)
	addi a2, s4, 48
	addi a3, s1, 0
	addi a4, s2, 0
	addi s11, s3, 0
	addi ra, s4, 0
	lla t4, {VG_CAST5_S1234}
	addi a1, zero, 16
	lbu a6, 0(a2)
	slli a6, a6, 24
	lbu t0, 1(a2)
	slli t0, t0, 16
	or a6, a6, t0
	lbu t0, 2(a2)
	slli t0, t0, 8
	or a6, a6, t0
	lbu t0, 3(a2)
	or a6, a6, t0
	lbu a7, 4(a2)
	slli a7, a7, 24
	lbu t0, 5(a2)
	slli t0, t0, 16
	or a7, a7, t0
	lbu t0, 6(a2)
	slli t0, t0, 8
	or a7, a7, t0
	lbu t0, 7(a2)
	or a7, a7, t0
	addi s8, a0, 0
	addi s9, a1, 0
	addi s10, zero, 1
26:
	beqz s10, 27f
	addi t0, s10, -1
	beqz t0, 29f
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	xor t5, t5, a7
	j 210f
29:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	add t5, t5, a7
210:
	j 28f
27:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	sub t5, t5, a7
28:
	lbu t6, 64(s8)
	addi t1, zero, 32
	sub t1, t1, t6
	srlw t1, t5, t1
	sllw t5, t5, t6
	or t5, t5, t1
	andi s0, t5, 255
	srliw s1, t5, 8
	andi s1, s1, 255
	srliw s2, t5, 16
	andi s2, s2, 255
	srliw s3, t5, 24
	slli t0, s0, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s1, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s0, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s1, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s0, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s1, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s0, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s1, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s0, s0, 4
	addi s0, s0, -17
	srli s1, s1, 4
	addi s1, s1, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
211:
	addi t3, t3, -256
	addi s0, s0, 1
	addi s1, s1, 1
	ld s5, 0(t3)
	ld s6, 16(t3)
	xor s6, s6, s5
	and s6, s6, t0
	xor s5, s5, s6
	ld s6, 32(t3)
	ld a5, 48(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t1
	xor s5, s5, s6
	ld s6, 64(t3)
	ld a5, 80(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 96(t3)
	ld t6, 112(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t2
	xor s5, s5, s6
	ld s6, 128(t3)
	ld a5, 144(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 160(t3)
	ld t6, 176(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	ld a5, 192(t3)
	ld t6, 208(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 224(t3)
	ld s7, 240(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t2
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t5
	xor s5, s5, s6
	srli s6, s0, 32
	srai a5, s1, 63
	slli a5, a5, 32
	or s6, s6, a5
	xor s5, s5, s4
	and s5, s5, s6
	xor s4, s4, s5
	bne t3, t4, 211b
	srli s5, s4, 32
	slli s4, s4, 32
	srli s4, s4, 32
	slli t0, s2, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s3, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s2, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s3, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s2, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s3, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s2, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s3, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s2, s2, 4
	addi s2, s2, -17
	srli s3, s3, 4
	addi s3, s3, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
212:
	addi t3, t3, -256
	addi s2, s2, 1
	addi s3, s3, 1
	ld s0, 8(t3)
	ld s1, 24(t3)
	xor s1, s1, s0
	and s1, s1, t0
	xor s0, s0, s1
	ld s1, 40(t3)
	ld a5, 56(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t1
	xor s0, s0, s1
	ld s1, 72(t3)
	ld a5, 88(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 104(t3)
	ld t6, 120(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t2
	xor s0, s0, s1
	ld s1, 136(t3)
	ld a5, 152(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 168(t3)
	ld t6, 184(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	ld a5, 200(t3)
	ld t6, 216(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 232(t3)
	ld s7, 248(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t2
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t5
	xor s0, s0, s1
	srli s1, s2, 32
	srai a5, s3, 63
	slli a5, a5, 32
	or s1, s1, a5
	xor s0, s0, s6
	and s0, s0, s1
	xor s6, s6, s0
	bne t3, t4, 212b
	srli s7, s6, 32
	slli s6, s6, 32
	srli s6, s6, 32
	beqz s10, 213f
	addi t0, s10, -1
	beqz t0, 215f
	sub t5, s7, s6
	add t5, t5, s5
	xor t5, t5, s4
	j 216f
215:
	xor t5, s7, s6
	sub t5, t5, s5
	add t5, t5, s4
216:
	j 214f
213:
	add t5, s7, s6
	xor t5, t5, s5
	sub t5, t5, s4
214:
	xor t5, t5, a6
	addi a6, a7, 0
	addi a7, t5, 0
	addi s8, s8, 4
	addi t0, s10, -2
	beqz t0, 217f
	addi s10, s10, 1
	j 218f
217:
	addi s10, zero, 0
218:
	addi s9, s9, -1
	bnez s9, 26b
	srli t0, a7, 24
	sb t0, 0(a2)
	srli t0, a7, 16
	sb t0, 1(a2)
	srli t0, a7, 8
	sb t0, 2(a2)
	srli t0, a7, 0
	sb t0, 3(a2)
	srli t0, a6, 24
	sb t0, 4(a2)
	srli t0, a6, 16
	sb t0, 5(a2)
	srli t0, a6, 8
	sb t0, 6(a2)
	srli t0, a6, 0
	sb t0, 7(a2)
	addi s1, a3, 0
	addi s2, a4, 0
	addi s3, s11, 0
	addi s4, ra, 0
	ld s0, 56(s4)
	ld s5, 64(s4)
	ld s6, 72(s4)
	ld s7, 80(s4)
	ld s8, 88(s4)
	ld s9, 96(s4)
	ld s10, 104(s4)
	ld s11, 112(s4)
	ld ra, 120(s4)
	addi t0, zero, 8
	bltu s3, t0, 219f
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 48(s4)
	xor t0, t0, t1
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 52(s4)
	xor t0, t0, t1
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	addi s2, s2, 8
	addi s3, s3, -8
	j 220f
219:
	lwu t0, 48(s4)
	sw t0, 32(s4)
	lwu t0, 52(s4)
	sw t0, 36(s4)
	addi t2, s4, 48
221:
	lbu t0, 0(s2)
	lbu t1, 0(t2)
	xor t0, t0, t1
	sb t0, 0(s2)
	addi s2, s2, 1
	addi t2, t2, 1
	addi s3, s3, -1
	bnez s3, 221b
220:
	bnez s3, 25b
24:
	j 23f
22:
	beqz s3, 222f
223:
	lwu t0, 32(s4)
	sw t0, 48(s4)
	lwu t0, 36(s4)
	sw t0, 52(s4)
	sd s0, 56(s4)
	sd s5, 64(s4)
	sd s6, 72(s4)
	sd s7, 80(s4)
	sd s8, 88(s4)
	sd s9, 96(s4)
	sd s10, 104(s4)
	sd s11, 112(s4)
	sd ra, 120(s4)
	addi a2, s4, 48
	addi a3, s1, 0
	addi a4, s2, 0
	addi s11, s3, 0
	addi ra, s4, 0
	lla t4, {VG_CAST5_S1234}
	addi a1, zero, 16
	lbu a6, 0(a2)
	slli a6, a6, 24
	lbu t0, 1(a2)
	slli t0, t0, 16
	or a6, a6, t0
	lbu t0, 2(a2)
	slli t0, t0, 8
	or a6, a6, t0
	lbu t0, 3(a2)
	or a6, a6, t0
	lbu a7, 4(a2)
	slli a7, a7, 24
	lbu t0, 5(a2)
	slli t0, t0, 16
	or a7, a7, t0
	lbu t0, 6(a2)
	slli t0, t0, 8
	or a7, a7, t0
	lbu t0, 7(a2)
	or a7, a7, t0
	addi s8, a0, 0
	addi s9, a1, 0
	addi s10, zero, 1
224:
	beqz s10, 225f
	addi t0, s10, -1
	beqz t0, 227f
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	xor t5, t5, a7
	j 228f
227:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	add t5, t5, a7
228:
	j 226f
225:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	sub t5, t5, a7
226:
	lbu t6, 64(s8)
	addi t1, zero, 32
	sub t1, t1, t6
	srlw t1, t5, t1
	sllw t5, t5, t6
	or t5, t5, t1
	andi s0, t5, 255
	srliw s1, t5, 8
	andi s1, s1, 255
	srliw s2, t5, 16
	andi s2, s2, 255
	srliw s3, t5, 24
	slli t0, s0, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s1, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s0, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s1, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s0, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s1, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s0, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s1, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s0, s0, 4
	addi s0, s0, -17
	srli s1, s1, 4
	addi s1, s1, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
229:
	addi t3, t3, -256
	addi s0, s0, 1
	addi s1, s1, 1
	ld s5, 0(t3)
	ld s6, 16(t3)
	xor s6, s6, s5
	and s6, s6, t0
	xor s5, s5, s6
	ld s6, 32(t3)
	ld a5, 48(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t1
	xor s5, s5, s6
	ld s6, 64(t3)
	ld a5, 80(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 96(t3)
	ld t6, 112(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t2
	xor s5, s5, s6
	ld s6, 128(t3)
	ld a5, 144(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 160(t3)
	ld t6, 176(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	ld a5, 192(t3)
	ld t6, 208(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 224(t3)
	ld s7, 240(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t2
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t5
	xor s5, s5, s6
	srli s6, s0, 32
	srai a5, s1, 63
	slli a5, a5, 32
	or s6, s6, a5
	xor s5, s5, s4
	and s5, s5, s6
	xor s4, s4, s5
	bne t3, t4, 229b
	srli s5, s4, 32
	slli s4, s4, 32
	srli s4, s4, 32
	slli t0, s2, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s3, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s2, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s3, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s2, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s3, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s2, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s3, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s2, s2, 4
	addi s2, s2, -17
	srli s3, s3, 4
	addi s3, s3, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
230:
	addi t3, t3, -256
	addi s2, s2, 1
	addi s3, s3, 1
	ld s0, 8(t3)
	ld s1, 24(t3)
	xor s1, s1, s0
	and s1, s1, t0
	xor s0, s0, s1
	ld s1, 40(t3)
	ld a5, 56(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t1
	xor s0, s0, s1
	ld s1, 72(t3)
	ld a5, 88(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 104(t3)
	ld t6, 120(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t2
	xor s0, s0, s1
	ld s1, 136(t3)
	ld a5, 152(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 168(t3)
	ld t6, 184(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	ld a5, 200(t3)
	ld t6, 216(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 232(t3)
	ld s7, 248(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t2
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t5
	xor s0, s0, s1
	srli s1, s2, 32
	srai a5, s3, 63
	slli a5, a5, 32
	or s1, s1, a5
	xor s0, s0, s6
	and s0, s0, s1
	xor s6, s6, s0
	bne t3, t4, 230b
	srli s7, s6, 32
	slli s6, s6, 32
	srli s6, s6, 32
	beqz s10, 231f
	addi t0, s10, -1
	beqz t0, 233f
	sub t5, s7, s6
	add t5, t5, s5
	xor t5, t5, s4
	j 234f
233:
	xor t5, s7, s6
	sub t5, t5, s5
	add t5, t5, s4
234:
	j 232f
231:
	add t5, s7, s6
	xor t5, t5, s5
	sub t5, t5, s4
232:
	xor t5, t5, a6
	addi a6, a7, 0
	addi a7, t5, 0
	addi s8, s8, 4
	addi t0, s10, -2
	beqz t0, 235f
	addi s10, s10, 1
	j 236f
235:
	addi s10, zero, 0
236:
	addi s9, s9, -1
	bnez s9, 224b
	srli t0, a7, 24
	sb t0, 0(a2)
	srli t0, a7, 16
	sb t0, 1(a2)
	srli t0, a7, 8
	sb t0, 2(a2)
	srli t0, a7, 0
	sb t0, 3(a2)
	srli t0, a6, 24
	sb t0, 4(a2)
	srli t0, a6, 16
	sb t0, 5(a2)
	srli t0, a6, 8
	sb t0, 6(a2)
	srli t0, a6, 0
	sb t0, 7(a2)
	addi s1, a3, 0
	addi s2, a4, 0
	addi s3, s11, 0
	addi s4, ra, 0
	ld s0, 56(s4)
	ld s5, 64(s4)
	ld s6, 72(s4)
	ld s7, 80(s4)
	ld s8, 88(s4)
	ld s9, 96(s4)
	ld s10, 104(s4)
	ld s11, 112(s4)
	ld ra, 120(s4)
	addi t0, zero, 8
	bltu s3, t0, 237f
	lwu t0, 0(s2)
	sw t0, 32(s4)
	lwu t0, 4(s2)
	sw t0, 36(s4)
	lwu t0, 0(s2)
	lwu t1, 48(s4)
	xor t0, t0, t1
	sw t0, 0(s2)
	lwu t0, 4(s2)
	lwu t1, 52(s4)
	xor t0, t0, t1
	sw t0, 4(s2)
	addi s2, s2, 8
	addi s3, s3, -8
	j 238f
237:
	lwu t0, 48(s4)
	sw t0, 32(s4)
	lwu t0, 52(s4)
	sw t0, 36(s4)
	addi t2, s4, 48
239:
	lbu t0, 0(s2)
	lbu t1, 0(t2)
	xor t0, t0, t1
	sb t0, 0(s2)
	addi s2, s2, 1
	addi t2, t2, 1
	addi s3, s3, -1
	bnez s3, 239b
238:
	bnez s3, 223b
222:
23:
	addi s2, s1, 0
	lwu t0, 32(s4)
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lwu t0, 36(s4)
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	addi t3, s4, 0
	ld s1, 0(t3)
	ld s2, 8(t3)
	ld s3, 16(t3)
	ld s4, 24(t3)
	addi t0, zero, 0
	addi t1, t3, 0
	addi t2, zero, 16
240:
	sd t0, 0(t1)
	addi t1, t1, 8
	addi t2, t2, -1
	bnez t2, 240b
	addi sp, sp, 128
	j 21f
20:
	addi sp, sp, -128
	addi t0, sp, 0
	sd s1, 0(t0)
	sd s2, 8(t0)
	sd s3, 16(t0)
	sd s4, 24(t0)
	addi s4, t0, 0
	addi s1, a1, 0
	addi s2, a1, 0
	addi s3, a3, 0
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	addi s2, a2, 0
	andi t0, s2, 3
	beqz t0, 241f
	beqz s3, 243f
244:
	lwu t0, 32(s4)
	sw t0, 48(s4)
	lwu t0, 36(s4)
	sw t0, 52(s4)
	sd s0, 56(s4)
	sd s5, 64(s4)
	sd s6, 72(s4)
	sd s7, 80(s4)
	sd s8, 88(s4)
	sd s9, 96(s4)
	sd s10, 104(s4)
	sd s11, 112(s4)
	sd ra, 120(s4)
	addi a2, s4, 48
	addi a3, s1, 0
	addi a4, s2, 0
	addi s11, s3, 0
	addi ra, s4, 0
	lla t4, {VG_CAST5_S1234}
	addi a1, zero, 12
	lbu a6, 0(a2)
	slli a6, a6, 24
	lbu t0, 1(a2)
	slli t0, t0, 16
	or a6, a6, t0
	lbu t0, 2(a2)
	slli t0, t0, 8
	or a6, a6, t0
	lbu t0, 3(a2)
	or a6, a6, t0
	lbu a7, 4(a2)
	slli a7, a7, 24
	lbu t0, 5(a2)
	slli t0, t0, 16
	or a7, a7, t0
	lbu t0, 6(a2)
	slli t0, t0, 8
	or a7, a7, t0
	lbu t0, 7(a2)
	or a7, a7, t0
	addi s8, a0, 0
	addi s9, a1, 0
	addi s10, zero, 1
245:
	beqz s10, 246f
	addi t0, s10, -1
	beqz t0, 248f
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	xor t5, t5, a7
	j 249f
248:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	add t5, t5, a7
249:
	j 247f
246:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	sub t5, t5, a7
247:
	lbu t6, 64(s8)
	addi t1, zero, 32
	sub t1, t1, t6
	srlw t1, t5, t1
	sllw t5, t5, t6
	or t5, t5, t1
	andi s0, t5, 255
	srliw s1, t5, 8
	andi s1, s1, 255
	srliw s2, t5, 16
	andi s2, s2, 255
	srliw s3, t5, 24
	slli t0, s0, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s1, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s0, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s1, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s0, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s1, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s0, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s1, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s0, s0, 4
	addi s0, s0, -17
	srli s1, s1, 4
	addi s1, s1, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
250:
	addi t3, t3, -256
	addi s0, s0, 1
	addi s1, s1, 1
	ld s5, 0(t3)
	ld s6, 16(t3)
	xor s6, s6, s5
	and s6, s6, t0
	xor s5, s5, s6
	ld s6, 32(t3)
	ld a5, 48(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t1
	xor s5, s5, s6
	ld s6, 64(t3)
	ld a5, 80(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 96(t3)
	ld t6, 112(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t2
	xor s5, s5, s6
	ld s6, 128(t3)
	ld a5, 144(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 160(t3)
	ld t6, 176(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	ld a5, 192(t3)
	ld t6, 208(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 224(t3)
	ld s7, 240(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t2
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t5
	xor s5, s5, s6
	srli s6, s0, 32
	srai a5, s1, 63
	slli a5, a5, 32
	or s6, s6, a5
	xor s5, s5, s4
	and s5, s5, s6
	xor s4, s4, s5
	bne t3, t4, 250b
	srli s5, s4, 32
	slli s4, s4, 32
	srli s4, s4, 32
	slli t0, s2, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s3, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s2, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s3, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s2, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s3, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s2, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s3, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s2, s2, 4
	addi s2, s2, -17
	srli s3, s3, 4
	addi s3, s3, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
251:
	addi t3, t3, -256
	addi s2, s2, 1
	addi s3, s3, 1
	ld s0, 8(t3)
	ld s1, 24(t3)
	xor s1, s1, s0
	and s1, s1, t0
	xor s0, s0, s1
	ld s1, 40(t3)
	ld a5, 56(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t1
	xor s0, s0, s1
	ld s1, 72(t3)
	ld a5, 88(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 104(t3)
	ld t6, 120(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t2
	xor s0, s0, s1
	ld s1, 136(t3)
	ld a5, 152(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 168(t3)
	ld t6, 184(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	ld a5, 200(t3)
	ld t6, 216(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 232(t3)
	ld s7, 248(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t2
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t5
	xor s0, s0, s1
	srli s1, s2, 32
	srai a5, s3, 63
	slli a5, a5, 32
	or s1, s1, a5
	xor s0, s0, s6
	and s0, s0, s1
	xor s6, s6, s0
	bne t3, t4, 251b
	srli s7, s6, 32
	slli s6, s6, 32
	srli s6, s6, 32
	beqz s10, 252f
	addi t0, s10, -1
	beqz t0, 254f
	sub t5, s7, s6
	add t5, t5, s5
	xor t5, t5, s4
	j 255f
254:
	xor t5, s7, s6
	sub t5, t5, s5
	add t5, t5, s4
255:
	j 253f
252:
	add t5, s7, s6
	xor t5, t5, s5
	sub t5, t5, s4
253:
	xor t5, t5, a6
	addi a6, a7, 0
	addi a7, t5, 0
	addi s8, s8, 4
	addi t0, s10, -2
	beqz t0, 256f
	addi s10, s10, 1
	j 257f
256:
	addi s10, zero, 0
257:
	addi s9, s9, -1
	bnez s9, 245b
	srli t0, a7, 24
	sb t0, 0(a2)
	srli t0, a7, 16
	sb t0, 1(a2)
	srli t0, a7, 8
	sb t0, 2(a2)
	srli t0, a7, 0
	sb t0, 3(a2)
	srli t0, a6, 24
	sb t0, 4(a2)
	srli t0, a6, 16
	sb t0, 5(a2)
	srli t0, a6, 8
	sb t0, 6(a2)
	srli t0, a6, 0
	sb t0, 7(a2)
	addi s1, a3, 0
	addi s2, a4, 0
	addi s3, s11, 0
	addi s4, ra, 0
	ld s0, 56(s4)
	ld s5, 64(s4)
	ld s6, 72(s4)
	ld s7, 80(s4)
	ld s8, 88(s4)
	ld s9, 96(s4)
	ld s10, 104(s4)
	ld s11, 112(s4)
	ld ra, 120(s4)
	addi t0, zero, 8
	bltu s3, t0, 258f
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 32(s4)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	sw t0, 36(s4)
	lbu t0, 0(s2)
	lbu t2, 1(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 2(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 3(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 48(s4)
	xor t0, t0, t1
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lbu t0, 4(s2)
	lbu t2, 5(s2)
	slli t2, t2, 8
	or t0, t0, t2
	lbu t2, 6(s2)
	slli t2, t2, 16
	or t0, t0, t2
	lbu t2, 7(s2)
	slli t2, t2, 24
	or t0, t0, t2
	lwu t1, 52(s4)
	xor t0, t0, t1
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	addi s2, s2, 8
	addi s3, s3, -8
	j 259f
258:
	lwu t0, 48(s4)
	sw t0, 32(s4)
	lwu t0, 52(s4)
	sw t0, 36(s4)
	addi t2, s4, 48
260:
	lbu t0, 0(s2)
	lbu t1, 0(t2)
	xor t0, t0, t1
	sb t0, 0(s2)
	addi s2, s2, 1
	addi t2, t2, 1
	addi s3, s3, -1
	bnez s3, 260b
259:
	bnez s3, 244b
243:
	j 242f
241:
	beqz s3, 261f
262:
	lwu t0, 32(s4)
	sw t0, 48(s4)
	lwu t0, 36(s4)
	sw t0, 52(s4)
	sd s0, 56(s4)
	sd s5, 64(s4)
	sd s6, 72(s4)
	sd s7, 80(s4)
	sd s8, 88(s4)
	sd s9, 96(s4)
	sd s10, 104(s4)
	sd s11, 112(s4)
	sd ra, 120(s4)
	addi a2, s4, 48
	addi a3, s1, 0
	addi a4, s2, 0
	addi s11, s3, 0
	addi ra, s4, 0
	lla t4, {VG_CAST5_S1234}
	addi a1, zero, 12
	lbu a6, 0(a2)
	slli a6, a6, 24
	lbu t0, 1(a2)
	slli t0, t0, 16
	or a6, a6, t0
	lbu t0, 2(a2)
	slli t0, t0, 8
	or a6, a6, t0
	lbu t0, 3(a2)
	or a6, a6, t0
	lbu a7, 4(a2)
	slli a7, a7, 24
	lbu t0, 5(a2)
	slli t0, t0, 16
	or a7, a7, t0
	lbu t0, 6(a2)
	slli t0, t0, 8
	or a7, a7, t0
	lbu t0, 7(a2)
	or a7, a7, t0
	addi s8, a0, 0
	addi s9, a1, 0
	addi s10, zero, 1
263:
	beqz s10, 264f
	addi t0, s10, -1
	beqz t0, 266f
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	xor t5, t5, a7
	j 267f
266:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	add t5, t5, a7
267:
	j 265f
264:
	lbu t5, 0(s8)
	lbu t0, 1(s8)
	slli t0, t0, 8
	or t5, t5, t0
	lbu t0, 2(s8)
	slli t0, t0, 16
	or t5, t5, t0
	lbu t0, 3(s8)
	slli t0, t0, 24
	or t5, t5, t0
	sub t5, t5, a7
265:
	lbu t6, 64(s8)
	addi t1, zero, 32
	sub t1, t1, t6
	srlw t1, t5, t1
	sllw t5, t5, t6
	or t5, t5, t1
	andi s0, t5, 255
	srliw s1, t5, 8
	andi s1, s1, 255
	srliw s2, t5, 16
	andi s2, s2, 255
	srliw s3, t5, 24
	slli t0, s0, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s1, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s0, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s1, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s0, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s1, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s0, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s1, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s0, s0, 4
	addi s0, s0, -17
	srli s1, s1, 4
	addi s1, s1, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
268:
	addi t3, t3, -256
	addi s0, s0, 1
	addi s1, s1, 1
	ld s5, 0(t3)
	ld s6, 16(t3)
	xor s6, s6, s5
	and s6, s6, t0
	xor s5, s5, s6
	ld s6, 32(t3)
	ld a5, 48(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t1
	xor s5, s5, s6
	ld s6, 64(t3)
	ld a5, 80(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 96(t3)
	ld t6, 112(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t2
	xor s5, s5, s6
	ld s6, 128(t3)
	ld a5, 144(t3)
	xor a5, a5, s6
	and a5, a5, t0
	xor s6, s6, a5
	ld a5, 160(t3)
	ld t6, 176(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t1
	xor s6, s6, a5
	ld a5, 192(t3)
	ld t6, 208(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 224(t3)
	ld s7, 240(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s6
	and a5, a5, t2
	xor s6, s6, a5
	xor s6, s6, s5
	and s6, s6, t5
	xor s5, s5, s6
	srli s6, s0, 32
	srai a5, s1, 63
	slli a5, a5, 32
	or s6, s6, a5
	xor s5, s5, s4
	and s5, s5, s6
	xor s4, s4, s5
	bne t3, t4, 268b
	srli s5, s4, 32
	slli s4, s4, 32
	srli s4, s4, 32
	slli t0, s2, 63
	srai t0, t0, 63
	srli t0, t0, 32
	slli a5, s3, 63
	srai a5, a5, 63
	slli a5, a5, 32
	or t0, t0, a5
	slli t1, s2, 62
	srai t1, t1, 63
	srli t1, t1, 32
	slli a5, s3, 62
	srai a5, a5, 63
	slli a5, a5, 32
	or t1, t1, a5
	slli t2, s2, 61
	srai t2, t2, 63
	srli t2, t2, 32
	slli a5, s3, 61
	srai a5, a5, 63
	slli a5, a5, 32
	or t2, t2, a5
	slli t5, s2, 60
	srai t5, t5, 63
	srli t5, t5, 32
	slli a5, s3, 60
	srai a5, a5, 63
	slli a5, a5, 32
	or t5, t5, a5
	srli s2, s2, 4
	addi s2, s2, -17
	srli s3, s3, 4
	addi s3, s3, -17
	addi t3, t4, 2047
	addi t3, t3, 2047
	addi t3, t3, 2
269:
	addi t3, t3, -256
	addi s2, s2, 1
	addi s3, s3, 1
	ld s0, 8(t3)
	ld s1, 24(t3)
	xor s1, s1, s0
	and s1, s1, t0
	xor s0, s0, s1
	ld s1, 40(t3)
	ld a5, 56(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t1
	xor s0, s0, s1
	ld s1, 72(t3)
	ld a5, 88(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 104(t3)
	ld t6, 120(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t2
	xor s0, s0, s1
	ld s1, 136(t3)
	ld a5, 152(t3)
	xor a5, a5, s1
	and a5, a5, t0
	xor s1, s1, a5
	ld a5, 168(t3)
	ld t6, 184(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t1
	xor s1, s1, a5
	ld a5, 200(t3)
	ld t6, 216(t3)
	xor t6, t6, a5
	and t6, t6, t0
	xor a5, a5, t6
	ld t6, 232(t3)
	ld s7, 248(t3)
	xor s7, s7, t6
	and s7, s7, t0
	xor t6, t6, s7
	xor t6, t6, a5
	and t6, t6, t1
	xor a5, a5, t6
	xor a5, a5, s1
	and a5, a5, t2
	xor s1, s1, a5
	xor s1, s1, s0
	and s1, s1, t5
	xor s0, s0, s1
	srli s1, s2, 32
	srai a5, s3, 63
	slli a5, a5, 32
	or s1, s1, a5
	xor s0, s0, s6
	and s0, s0, s1
	xor s6, s6, s0
	bne t3, t4, 269b
	srli s7, s6, 32
	slli s6, s6, 32
	srli s6, s6, 32
	beqz s10, 270f
	addi t0, s10, -1
	beqz t0, 272f
	sub t5, s7, s6
	add t5, t5, s5
	xor t5, t5, s4
	j 273f
272:
	xor t5, s7, s6
	sub t5, t5, s5
	add t5, t5, s4
273:
	j 271f
270:
	add t5, s7, s6
	xor t5, t5, s5
	sub t5, t5, s4
271:
	xor t5, t5, a6
	addi a6, a7, 0
	addi a7, t5, 0
	addi s8, s8, 4
	addi t0, s10, -2
	beqz t0, 274f
	addi s10, s10, 1
	j 275f
274:
	addi s10, zero, 0
275:
	addi s9, s9, -1
	bnez s9, 263b
	srli t0, a7, 24
	sb t0, 0(a2)
	srli t0, a7, 16
	sb t0, 1(a2)
	srli t0, a7, 8
	sb t0, 2(a2)
	srli t0, a7, 0
	sb t0, 3(a2)
	srli t0, a6, 24
	sb t0, 4(a2)
	srli t0, a6, 16
	sb t0, 5(a2)
	srli t0, a6, 8
	sb t0, 6(a2)
	srli t0, a6, 0
	sb t0, 7(a2)
	addi s1, a3, 0
	addi s2, a4, 0
	addi s3, s11, 0
	addi s4, ra, 0
	ld s0, 56(s4)
	ld s5, 64(s4)
	ld s6, 72(s4)
	ld s7, 80(s4)
	ld s8, 88(s4)
	ld s9, 96(s4)
	ld s10, 104(s4)
	ld s11, 112(s4)
	ld ra, 120(s4)
	addi t0, zero, 8
	bltu s3, t0, 276f
	lwu t0, 0(s2)
	sw t0, 32(s4)
	lwu t0, 4(s2)
	sw t0, 36(s4)
	lwu t0, 0(s2)
	lwu t1, 48(s4)
	xor t0, t0, t1
	sw t0, 0(s2)
	lwu t0, 4(s2)
	lwu t1, 52(s4)
	xor t0, t0, t1
	sw t0, 4(s2)
	addi s2, s2, 8
	addi s3, s3, -8
	j 277f
276:
	lwu t0, 48(s4)
	sw t0, 32(s4)
	lwu t0, 52(s4)
	sw t0, 36(s4)
	addi t2, s4, 48
278:
	lbu t0, 0(s2)
	lbu t1, 0(t2)
	xor t0, t0, t1
	sb t0, 0(s2)
	addi s2, s2, 1
	addi t2, t2, 1
	addi s3, s3, -1
	bnez s3, 278b
277:
	bnez s3, 262b
261:
242:
	addi s2, s1, 0
	lwu t0, 32(s4)
	sb t0, 0(s2)
	srli t2, t0, 8
	sb t2, 1(s2)
	srli t2, t0, 16
	sb t2, 2(s2)
	srli t2, t0, 24
	sb t2, 3(s2)
	lwu t0, 36(s4)
	sb t0, 4(s2)
	srli t2, t0, 8
	sb t2, 5(s2)
	srli t2, t0, 16
	sb t2, 6(s2)
	srli t2, t0, 24
	sb t2, 7(s2)
	addi t3, s4, 0
	ld s1, 0(t3)
	ld s2, 8(t3)
	ld s3, 16(t3)
	ld s4, 24(t3)
	addi t0, zero, 0
	addi t1, t3, 0
	addi t2, zero, 16
279:
	sd t0, 0(t1)
	addi t1, t1, 8
	addi t2, t2, -1
	bnez t2, 279b
	addi sp, sp, 128
21:
	addi t0, zero, 0
	addi sp, sp, -128
	addi t1, sp, 0
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	sd t0, 64(t1)
	sd t0, 72(t1)
	sd t0, 80(t1)
	sd t0, 88(t1)
	sd t0, 96(t1)
	sd t0, 104(t1)
	sd t0, 112(t1)
	sd t0, 120(t1)
	addi sp, sp, 128
	addi a0, zero, 0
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
	ret
	.option pop
