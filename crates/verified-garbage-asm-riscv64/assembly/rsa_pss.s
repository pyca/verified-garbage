// The functions of `src/rsa_pss.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pss_verify_precomputed:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -64
	ld zero, 0(sp)
	addi t0, sp, 0
	ld t1, 80(t0)
	sd t1, 0(t0)
	ld t1, 88(t0)
	sd t1, 8(t0)
	ld t1, 96(t0)
	sd t1, 16(t0)
	ld t1, 104(t0)
	sd t1, 24(t0)
	ld t1, 112(t0)
	sd t1, 32(t0)
	ld t1, 120(t0)
	sd t1, 40(t0)
	ld t1, 128(t0)
	sd t1, 48(t0)
	ld t1, 136(t0)
	sd t1, 56(t0)
	addi sp, sp, -128
	ld zero, 0(sp)
	addi t0, sp, 0
	sd s1, 24(t0)
	sd s2, 32(t0)
	sd s3, 40(t0)
	sd s4, 48(t0)
	sd s5, 56(t0)
	sd s6, 64(t0)
	sd s7, 72(t0)
	sd s8, 80(t0)
	sd s9, 88(t0)
	sd s10, 96(t0)
	sd s11, 104(t0)
	sd ra, 112(t0)
	addi t6, sp, 128
	ld s7, 8(t6)
	slli s7, s7, 32
	srli s7, s7, 32
	ld s5, 16(t6)
	addi s1, a1, 0
	addi s2, a4, 0
	ld s6, 0(t6)
	addi s8, a2, 0
	addi s9, a3, 0
	addi s10, a6, 0
	lbu t1, 0(a0)
	srli t2, t1, 1
	srli t3, t2, 1
	or t2, t2, t3
	srli t3, t2, 2
	or t2, t2, t3
	srli t3, t2, 4
	or t2, t2, t3
	addi t3, t2, -1
	srli s3, t3, 63
	addi t3, zero, 0
	sub t3, t3, s3
	addi t4, zero, 255
	and t3, t3, t4
	or s11, t2, t3
	sub s4, s1, s3
	addi s4, s4, -1
	addi a0, sp, 176
	ld a0, 0(a0)
	ld a0, 48(a0)
	sub s4, s4, a0
	beqz t1, 20f
	addi a0, s4, -1
	srli a0, a0, 63
	bnez a0, 22f
	beqz s7, 24f
	addi a1, zero, 0
	j 25f
24:
	addi a1, s6, 0
25:
	addi a0, s4, -1
	sub a0, a0, a1
	srli a0, a0, 63
	srli a2, a1, 63
	or a0, a0, a2
	bnez a0, 26f
	addi t0, sp, 0
	addi t6, sp, 128
	addi t1, zero, 1024
	slli t1, t1, 3
	add t1, s5, t1
	sd t1, 0(t0)
	ld t1, 24(t6)
	addi t1, t1, -1024
	sd t1, 8(t0)
	addi a0, s5, 0
	addi a1, s1, 0
	ld a2, 32(t6)
	ld a3, 40(t6)
	addi a4, s8, 0
	addi a5, s9, 0
	addi a6, s10, 0
	addi a7, s1, 0
	call {vg_rsa_public_precomputed_checked}
	add a1, s5, s1
	addi a1, a1, -1
	lbu a2, 0(a1)
	addi a3, zero, 188
	xor a2, a2, a3
	add a4, s5, s3
	lbu a3, 0(a4)
	addi a5, zero, 255
	xor a5, a5, s11
	and a3, a3, a5
	or a2, a2, a3
	lbu a3, 0(s5)
	addi a5, zero, 0
	sub a5, a5, s3
	and a3, a3, a5
	or a2, a2, a3
	sb a2, 0(a1)
	sd s11, 1352(s5)
	sd s6, 1360(s5)
	sd s7, 1368(s5)
	add s8, s5, s3
	addi s9, s4, 0
	add s6, s8, s4
	sub s7, s1, s3
	sub s7, s7, s4
	addi s7, s7, -1
	addi s10, zero, 0
	addi s11, zero, 0
28:
	addi a0, s5, 1024
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, zero, 0
	addi a2, s6, 0
	addi a3, s7, 0
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a2, s5, 1344
	addi t1, s10, 0
	sb t1, 3(a2)
	srli t1, t1, 8
	sb t1, 2(a2)
	srli t1, t1, 8
	sb t1, 1(a2)
	srli t1, t1, 8
	sb t1, 0(a2)
	addi a0, s5, 1024
	addi a1, s7, 0
	addi a3, zero, 4
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, s7, 4
	addi a2, s5, 1280
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	addi a6, sp, 184
	ld a6, 0(a6)
	ld a6, 48(a6)
	addi a4, s5, 1280
	add a5, s8, s11
	sub t1, s9, s11
	sub t2, t1, a6
	srli t3, t2, 63
	addi t4, zero, 0
	sub t3, t4, t3
	and t2, t2, t3
	add a6, a6, t2
29:
	lbu t1, 0(a4)
	lbu t2, 0(a5)
	xor t2, t2, t1
	sb t2, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 29b
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s10, s10, 1
	add s11, s11, t1
	sub t1, s11, s9
	srli t1, t1, 63
	bnez t1, 28b
	ld s11, 1352(s5)
	ld s6, 1360(s5)
	ld s7, 1368(s5)
	add a1, s5, s3
	lbu a2, 0(a1)
	and a2, a2, s11
	sb a2, 0(a1)
	add a1, s5, s3
	addi a2, s4, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a4, a4, -1
	addi a5, zero, 0
	addi a6, zero, 0
210:
	lbu a7, 0(a1)
	addi t1, a7, -1
	srli t1, t1, 63
	addi t2, t1, -1
	and t2, t2, a4
	and t3, a3, t2
	or a5, a5, t3
	and t3, a7, t2
	or a6, a6, t3
	addi t3, zero, 0
	sub t3, t3, t1
	and a4, a4, t3
	addi a1, a1, 1
	addi a3, a3, 1
	addi a2, a2, -1
	bnez a2, 210b
	add t1, s5, s1
	addi t1, t1, -1
	lbu s10, 0(t1)
	addi t2, zero, 1
	xor a6, a6, t2
	or s10, s10, a6
	sub s11, s4, a5
	addi s11, s11, -1
	addi s8, a5, 0
	beqz s7, 211f
	j 212f
211:
	xor t1, s11, s6
	or s10, s10, t1
212:
	beqz s7, 213f
	addi a1, s5, 2047
	addi a1, a1, 1
	addi t5, zero, 1024
	slli t5, t5, 1
	addi t0, zero, 0
215:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 215b
	addi a4, s2, 0
	addi a1, s5, 2047
	addi a1, a1, 1
	addi a1, a1, 8
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
216:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 216b
	add a4, s5, s3
	addi a1, s5, 2047
	addi a1, a1, 1
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
	add a1, a1, a5
	addi a1, a1, 8
	addi a5, s4, 0
217:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 217b
	addi s8, s8, 1
	addi s9, zero, 1
	addi a6, zero, 10
218:
	addi a1, s5, 2047
	addi a1, a1, 1
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
	add a1, a1, a5
	addi a1, a1, 8
	add a2, a1, s9
	addi a3, zero, 1
	and a3, s8, a3
	addi a4, zero, 0
	sub a3, a4, a3
	addi a5, s4, 0
219:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	sb t1, 0(a1)
	addi a1, a1, 1
	addi a2, a2, 1
	addi a5, a5, -1
	bnez a5, 219b
	srli s8, s8, 1
	add s9, s9, s9
	addi a6, a6, -1
	bnez a6, 218b
	addi t5, sp, 176
	ld t5, 0(t5)
	ld t5, 40(t5)
	beqz t5, 220f
	addi t4, t5, -1
	beqz t4, 222f
	addi t4, t5, -4
	srli t4, t4, 63
	bnez t4, 224f
	addi a0, s5, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a1, zero, 0
	addi a2, s5, 2047
	addi a2, a2, 1
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
	addi a3, a3, 8
	addi a0, s5, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi s8, zero, 0
	addi s9, s4, 0
226:
	addi a4, s5, 1024
	addi a1, s5, 1376
	addi a5, zero, 192
227:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 227b
	sub a1, s1, s3
	sub a1, a1, s4
	addi a1, a1, -1
	add a1, a1, s8
	addi a1, a1, 8
	addi a0, s5, 1024
	addi a2, s5, 1280
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	xor t3, s8, s11
	addi t3, t3, -1
	srli t3, t3, 63
	addi t4, zero, 0
	sub t3, t4, t3
	addi a1, s5, 1280
	addi a2, s5, 1568
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
228:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t1, t1, t2
	and t1, t1, t3
	xor t2, t2, t1
	sb t2, 0(a2)
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 228b
	addi a4, s5, 1376
	addi a1, s5, 1024
	addi a5, zero, 192
229:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 229b
	sub a1, s1, s3
	sub a1, a1, s4
	addi a1, a1, -1
	add a1, a1, s8
	addi a1, a1, 8
	addi a2, s5, 2047
	addi a2, a2, 1
	add a2, a2, a1
	addi a3, zero, 1
	addi a0, s5, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi s8, s8, 1
	addi s9, s9, -1
	bnez s9, 226b
	j 225f
224:
	addi a0, s5, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a1, zero, 0
	addi a2, s5, 2047
	addi a2, a2, 1
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
	addi a3, a3, 8
	addi a0, s5, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi s8, zero, 0
	addi s9, s4, 0
230:
	addi a4, s5, 1024
	addi a1, s5, 1376
	addi a5, zero, 96
231:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 231b
	sub a1, s1, s3
	sub a1, a1, s4
	addi a1, a1, -1
	add a1, a1, s8
	addi a1, a1, 8
	addi a0, s5, 1024
	addi a2, s5, 1280
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	xor t3, s8, s11
	addi t3, t3, -1
	srli t3, t3, 63
	addi t4, zero, 0
	sub t3, t4, t3
	addi a1, s5, 1280
	addi a2, s5, 1568
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
232:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t1, t1, t2
	and t1, t1, t3
	xor t2, t2, t1
	sb t2, 0(a2)
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 232b
	addi a4, s5, 1376
	addi a1, s5, 1024
	addi a5, zero, 96
233:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 233b
	sub a1, s1, s3
	sub a1, a1, s4
	addi a1, a1, -1
	add a1, a1, s8
	addi a1, a1, 8
	addi a2, s5, 2047
	addi a2, a2, 1
	add a2, a2, a1
	addi a3, zero, 1
	addi a0, s5, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi s8, s8, 1
	addi s9, s9, -1
	bnez s9, 230b
225:
	j 223f
222:
	addi a0, s5, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a1, zero, 0
	addi a2, s5, 2047
	addi a2, a2, 1
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
	addi a3, a3, 8
	addi a0, s5, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi s8, zero, 0
	addi s9, s4, 0
234:
	addi a4, s5, 1024
	addi a1, s5, 1376
	addi a5, zero, 84
235:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 235b
	sub a1, s1, s3
	sub a1, a1, s4
	addi a1, a1, -1
	add a1, a1, s8
	addi a1, a1, 8
	addi a0, s5, 1024
	addi a2, s5, 1280
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	xor t3, s8, s11
	addi t3, t3, -1
	srli t3, t3, 63
	addi t4, zero, 0
	sub t3, t4, t3
	addi a1, s5, 1280
	addi a2, s5, 1568
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
236:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t1, t1, t2
	and t1, t1, t3
	xor t2, t2, t1
	sb t2, 0(a2)
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 236b
	addi a4, s5, 1376
	addi a1, s5, 1024
	addi a5, zero, 84
237:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 237b
	sub a1, s1, s3
	sub a1, a1, s4
	addi a1, a1, -1
	add a1, a1, s8
	addi a1, a1, 8
	addi a2, s5, 2047
	addi a2, a2, 1
	add a2, a2, a1
	addi a3, zero, 1
	addi a0, s5, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi s8, s8, 1
	addi s9, s9, -1
	bnez s9, 234b
223:
	j 221f
220:
	addi a0, s5, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a1, zero, 0
	addi a2, s5, 2047
	addi a2, a2, 1
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
	addi a3, a3, 8
	addi a0, s5, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi s8, zero, 0
	addi s9, s4, 0
238:
	addi a4, s5, 1024
	addi a1, s5, 1376
	addi a5, zero, 80
239:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 239b
	sub a1, s1, s3
	sub a1, a1, s4
	addi a1, a1, -1
	add a1, a1, s8
	addi a1, a1, 8
	addi a0, s5, 1024
	addi a2, s5, 1280
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	xor t3, s8, s11
	addi t3, t3, -1
	srli t3, t3, 63
	addi t4, zero, 0
	sub t3, t4, t3
	addi a1, s5, 1280
	addi a2, s5, 1568
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
240:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t1, t1, t2
	and t1, t1, t3
	xor t2, t2, t1
	sb t2, 0(a2)
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 240b
	addi a4, s5, 1376
	addi a1, s5, 1024
	addi a5, zero, 80
241:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 241b
	sub a1, s1, s3
	sub a1, a1, s4
	addi a1, a1, -1
	add a1, a1, s8
	addi a1, a1, 8
	addi a2, s5, 2047
	addi a2, a2, 1
	add a2, a2, a1
	addi a3, zero, 1
	addi a0, s5, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi s8, s8, 1
	addi s9, s9, -1
	bnez s9, 238b
221:
	add a1, s5, s3
	add a1, a1, s4
	addi a2, s5, 1568
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
242:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t1, t1, t2
	or s10, s10, t1
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 242b
	addi a0, s10, -1
	srli a0, a0, 63
	j 214f
213:
	addi a1, s5, 2047
	addi a1, a1, 1
	addi t5, zero, 8
	addi t0, zero, 0
243:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 243b
	addi a4, s2, 0
	addi a1, s5, 2047
	addi a1, a1, 1
	addi a1, a1, 8
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
244:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 244b
	add a4, s5, s3
	add a4, a4, s4
	sub a4, a4, s6
	addi a1, s5, 2047
	addi a1, a1, 1
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
	add a1, a1, a5
	addi a1, a1, 8
	addi a5, s6, 0
	bnez a5, 245f
	j 246f
245:
247:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 247b
246:
	addi t5, sp, 176
	ld t5, 0(t5)
	ld t5, 40(t5)
	beqz t5, 248f
	addi t4, t5, -1
	beqz t4, 250f
	addi t4, t5, -4
	srli t4, t4, 63
	bnez t4, 252f
	addi a0, s5, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	sub t1, s1, s3
	sub t1, t1, s4
	addi t1, t1, -1
	add t2, t1, s6
	addi t2, t2, 8
	addi t3, t2, 16
	srli t3, t3, 7
	addi t3, t3, 1
	slli t3, t3, 7
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t2
	sub t5, t3, t2
	addi t0, zero, 0
254:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 254b
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t2
	addi t1, zero, 128
	sb t1, 0(a1)
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t3
	addi a1, a1, -8
	slli t1, t2, 3
	srli t4, t1, 56
	sb t4, 0(a1)
	srli t4, t1, 48
	sb t4, 1(a1)
	srli t4, t1, 40
	sb t4, 2(a1)
	srli t4, t1, 32
	sb t4, 3(a1)
	srli t4, t1, 24
	sb t4, 4(a1)
	srli t4, t1, 16
	sb t4, 5(a1)
	srli t4, t1, 8
	sb t4, 6(a1)
	srli t4, t1, 0
	sb t4, 7(a1)
	addi a0, s5, 1024
	addi a1, s5, 2047
	addi a1, a1, 1
	srli a2, t3, 7
	addi a3, s5, 1664
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 24(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, s5, 1280
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 32(t1)
	jalr ra, 0(t1)
	j 253f
252:
	addi a0, s5, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	sub t1, s1, s3
	sub t1, t1, s4
	addi t1, t1, -1
	add t2, t1, s6
	addi t2, t2, 8
	addi t3, t2, 8
	srli t3, t3, 6
	addi t3, t3, 1
	slli t3, t3, 6
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t2
	sub t5, t3, t2
	addi t0, zero, 0
255:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 255b
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t2
	addi t1, zero, 128
	sb t1, 0(a1)
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t3
	addi a1, a1, -8
	slli t1, t2, 3
	srli t4, t1, 56
	sb t4, 0(a1)
	srli t4, t1, 48
	sb t4, 1(a1)
	srli t4, t1, 40
	sb t4, 2(a1)
	srli t4, t1, 32
	sb t4, 3(a1)
	srli t4, t1, 24
	sb t4, 4(a1)
	srli t4, t1, 16
	sb t4, 5(a1)
	srli t4, t1, 8
	sb t4, 6(a1)
	srli t4, t1, 0
	sb t4, 7(a1)
	addi a0, s5, 1024
	addi a1, s5, 2047
	addi a1, a1, 1
	srli a2, t3, 6
	addi a3, s5, 1664
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 24(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, s5, 1280
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 32(t1)
	jalr ra, 0(t1)
253:
	j 251f
250:
	addi a0, s5, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	sub t1, s1, s3
	sub t1, t1, s4
	addi t1, t1, -1
	add t2, t1, s6
	addi t2, t2, 8
	addi t3, t2, 8
	srli t3, t3, 6
	addi t3, t3, 1
	slli t3, t3, 6
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t2
	sub t5, t3, t2
	addi t0, zero, 0
256:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 256b
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t2
	addi t1, zero, 128
	sb t1, 0(a1)
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t3
	addi a1, a1, -8
	slli t1, t2, 3
	srli t4, t1, 56
	sb t4, 0(a1)
	srli t4, t1, 48
	sb t4, 1(a1)
	srli t4, t1, 40
	sb t4, 2(a1)
	srli t4, t1, 32
	sb t4, 3(a1)
	srli t4, t1, 24
	sb t4, 4(a1)
	srli t4, t1, 16
	sb t4, 5(a1)
	srli t4, t1, 8
	sb t4, 6(a1)
	srli t4, t1, 0
	sb t4, 7(a1)
	addi a0, s5, 1024
	addi a1, s5, 2047
	addi a1, a1, 1
	srli a2, t3, 6
	addi a3, s5, 1664
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 24(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, s5, 1280
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 32(t1)
	jalr ra, 0(t1)
251:
	j 249f
248:
	addi a0, s5, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	sub t1, s1, s3
	sub t1, t1, s4
	addi t1, t1, -1
	add t2, t1, s6
	addi t2, t2, 8
	addi t3, t2, 8
	srli t3, t3, 6
	addi t3, t3, 1
	slli t3, t3, 6
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t2
	sub t5, t3, t2
	addi t0, zero, 0
257:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 257b
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t2
	addi t1, zero, 128
	sb t1, 0(a1)
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t3
	addi a1, a1, -8
	slli t1, t2, 3
	sb t1, 0(a1)
	srli t4, t1, 8
	sb t4, 1(a1)
	srli t4, t1, 16
	sb t4, 2(a1)
	srli t4, t1, 24
	sb t4, 3(a1)
	srli t4, t1, 32
	sb t4, 4(a1)
	srli t5, t4, 8
	sb t5, 5(a1)
	srli t5, t4, 16
	sb t5, 6(a1)
	srli t5, t4, 24
	sb t5, 7(a1)
	addi a0, s5, 1024
	addi a1, s5, 2047
	addi a1, a1, 1
	srli a2, t3, 6
	addi a3, s5, 1664
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 24(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, s5, 1280
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 32(t1)
	jalr ra, 0(t1)
249:
	add a1, s5, s3
	add a1, a1, s4
	addi a2, s5, 1280
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
258:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t1, t1, t2
	or s10, s10, t1
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 258b
	addi a0, s10, -1
	srli a0, a0, 63
214:
	j 27f
26:
	addi a0, zero, 0
27:
	j 23f
22:
	addi a0, zero, 0
23:
	j 21f
20:
	addi a0, zero, 0
21:
	addi t0, sp, 0
	ld s1, 24(t0)
	ld s2, 32(t0)
	ld s3, 40(t0)
	ld s4, 48(t0)
	ld s5, 56(t0)
	ld s6, 64(t0)
	ld s7, 72(t0)
	ld s8, 80(t0)
	ld s9, 88(t0)
	ld s10, 96(t0)
	ld s11, 104(t0)
	ld ra, 112(t0)
	addi sp, sp, 128
	addi sp, sp, 64
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	addi t0, zero, 0
	addi sp, sp, -416
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 6
259:
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	addi t1, t1, 64
	addi t2, t2, -1
	bnez t2, 259b
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	addi sp, sp, 416
	addiw a0, a0, 0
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
	.p2align 6
	.option pop

vg_rsa_pss_sign_precomputed:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -144
	ld zero, 0(sp)
	addi t0, sp, 0
	ld t1, 160(t0)
	sd t1, 0(t0)
	ld t1, 168(t0)
	sd t1, 8(t0)
	ld t1, 176(t0)
	sd t1, 16(t0)
	ld t1, 184(t0)
	sd t1, 24(t0)
	ld t1, 192(t0)
	sd t1, 32(t0)
	ld t1, 200(t0)
	sd t1, 40(t0)
	ld t1, 208(t0)
	sd t1, 48(t0)
	ld t1, 216(t0)
	sd t1, 56(t0)
	ld t1, 224(t0)
	sd t1, 64(t0)
	ld t1, 232(t0)
	sd t1, 72(t0)
	ld t1, 240(t0)
	sd t1, 80(t0)
	ld t1, 248(t0)
	sd t1, 88(t0)
	ld t1, 256(t0)
	sd t1, 96(t0)
	ld t1, 264(t0)
	sd t1, 104(t0)
	ld t1, 272(t0)
	sd t1, 112(t0)
	ld t1, 280(t0)
	sd t1, 120(t0)
	ld t1, 288(t0)
	sd t1, 128(t0)
	ld t1, 296(t0)
	sd t1, 136(t0)
	addi sp, sp, -128
	ld zero, 0(sp)
	addi t0, sp, 0
	sd s1, 24(t0)
	sd s2, 32(t0)
	sd s3, 40(t0)
	sd s4, 48(t0)
	sd s5, 56(t0)
	sd s6, 64(t0)
	sd s7, 72(t0)
	sd s8, 80(t0)
	sd s9, 88(t0)
	sd s10, 96(t0)
	sd s11, 104(t0)
	sd ra, 112(t0)
	addi t6, sp, 128
	ld s5, 96(t6)
	addi s1, a3, 0
	addi s2, a0, 0
	ld s4, 88(t6)
	sd a2, 1352(s5)
	sd a4, 1360(s5)
	sd a5, 1368(s5)
	sd a6, 1376(s5)
	sd a7, 1384(s5)
	lbu t1, 0(a2)
	srli t2, t1, 1
	srli t3, t2, 1
	or t2, t2, t3
	srli t3, t2, 2
	or t2, t2, t3
	srli t3, t2, 4
	or t2, t2, t3
	addi t3, t2, -1
	srli s3, t3, 63
	addi t3, zero, 0
	sub t3, t3, s3
	addi t4, zero, 255
	and t3, t3, t4
	or t2, t2, t3
	sd t2, 1392(s5)
	beqz t1, 20f
	addi a0, sp, 240
	ld a0, 0(a0)
	ld a0, 48(a0)
	sub a0, s1, a0
	sub a0, a0, s3
	addi a0, a0, -2
	srli a0, a0, 63
	bnez a0, 22f
	addi a0, sp, 240
	ld a0, 0(a0)
	ld a0, 48(a0)
	sub a0, s1, a0
	sub a0, a0, s3
	addi a0, a0, -2
	sub a0, a0, s4
	srli a0, a0, 63
	srli a2, s4, 63
	or a0, a0, a2
	bnez a0, 24f
	addi a1, s5, 2047
	addi a1, a1, 1
	addi t5, zero, 8
	addi t0, zero, 0
26:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 26b
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi t6, sp, 128
	ld a4, 64(t6)
	addi a1, s5, 2047
	addi a1, a1, 1
	addi a1, a1, 8
	addi a5, t1, 0
27:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 27b
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t1
	addi a1, a1, 8
	addi t6, sp, 128
	ld a4, 80(t6)
	addi a5, s4, 0
	bnez a5, 28f
	j 29f
28:
210:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 210b
29:
	addi s6, s4, 0
	addi t5, sp, 240
	ld t5, 0(t5)
	ld t5, 40(t5)
	beqz t5, 211f
	addi t4, t5, -1
	beqz t4, 213f
	addi t4, t5, -4
	srli t4, t4, 63
	bnez t4, 215f
	addi a0, s5, 1024
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	add t2, t1, s6
	addi t2, t2, 8
	addi t3, t2, 16
	srli t3, t3, 7
	addi t3, t3, 1
	slli t3, t3, 7
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t2
	sub t5, t3, t2
	addi t0, zero, 0
217:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 217b
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t2
	addi t1, zero, 128
	sb t1, 0(a1)
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t3
	addi a1, a1, -8
	slli t1, t2, 3
	srli t4, t1, 56
	sb t4, 0(a1)
	srli t4, t1, 48
	sb t4, 1(a1)
	srli t4, t1, 40
	sb t4, 2(a1)
	srli t4, t1, 32
	sb t4, 3(a1)
	srli t4, t1, 24
	sb t4, 4(a1)
	srli t4, t1, 16
	sb t4, 5(a1)
	srli t4, t1, 8
	sb t4, 6(a1)
	srli t4, t1, 0
	sb t4, 7(a1)
	addi a0, s5, 1024
	addi a1, s5, 2047
	addi a1, a1, 1
	srli a2, t3, 7
	addi a3, s5, 1664
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 24(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, s5, 1280
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 32(t1)
	jalr ra, 0(t1)
	j 216f
215:
	addi a0, s5, 1024
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	add t2, t1, s6
	addi t2, t2, 8
	addi t3, t2, 8
	srli t3, t3, 6
	addi t3, t3, 1
	slli t3, t3, 6
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t2
	sub t5, t3, t2
	addi t0, zero, 0
218:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 218b
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t2
	addi t1, zero, 128
	sb t1, 0(a1)
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t3
	addi a1, a1, -8
	slli t1, t2, 3
	srli t4, t1, 56
	sb t4, 0(a1)
	srli t4, t1, 48
	sb t4, 1(a1)
	srli t4, t1, 40
	sb t4, 2(a1)
	srli t4, t1, 32
	sb t4, 3(a1)
	srli t4, t1, 24
	sb t4, 4(a1)
	srli t4, t1, 16
	sb t4, 5(a1)
	srli t4, t1, 8
	sb t4, 6(a1)
	srli t4, t1, 0
	sb t4, 7(a1)
	addi a0, s5, 1024
	addi a1, s5, 2047
	addi a1, a1, 1
	srli a2, t3, 6
	addi a3, s5, 1664
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 24(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, s5, 1280
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 32(t1)
	jalr ra, 0(t1)
216:
	j 214f
213:
	addi a0, s5, 1024
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	add t2, t1, s6
	addi t2, t2, 8
	addi t3, t2, 8
	srli t3, t3, 6
	addi t3, t3, 1
	slli t3, t3, 6
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t2
	sub t5, t3, t2
	addi t0, zero, 0
219:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 219b
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t2
	addi t1, zero, 128
	sb t1, 0(a1)
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t3
	addi a1, a1, -8
	slli t1, t2, 3
	srli t4, t1, 56
	sb t4, 0(a1)
	srli t4, t1, 48
	sb t4, 1(a1)
	srli t4, t1, 40
	sb t4, 2(a1)
	srli t4, t1, 32
	sb t4, 3(a1)
	srli t4, t1, 24
	sb t4, 4(a1)
	srli t4, t1, 16
	sb t4, 5(a1)
	srli t4, t1, 8
	sb t4, 6(a1)
	srli t4, t1, 0
	sb t4, 7(a1)
	addi a0, s5, 1024
	addi a1, s5, 2047
	addi a1, a1, 1
	srli a2, t3, 6
	addi a3, s5, 1664
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 24(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, s5, 1280
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 32(t1)
	jalr ra, 0(t1)
214:
	j 212f
211:
	addi a0, s5, 1024
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	add t2, t1, s6
	addi t2, t2, 8
	addi t3, t2, 8
	srli t3, t3, 6
	addi t3, t3, 1
	slli t3, t3, 6
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t2
	sub t5, t3, t2
	addi t0, zero, 0
220:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 220b
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t2
	addi t1, zero, 128
	sb t1, 0(a1)
	addi a1, s5, 2047
	addi a1, a1, 1
	add a1, a1, t3
	addi a1, a1, -8
	slli t1, t2, 3
	sb t1, 0(a1)
	srli t4, t1, 8
	sb t4, 1(a1)
	srli t4, t1, 16
	sb t4, 2(a1)
	srli t4, t1, 24
	sb t4, 3(a1)
	srli t4, t1, 32
	sb t4, 4(a1)
	srli t5, t4, 8
	sb t5, 5(a1)
	srli t5, t4, 16
	sb t5, 6(a1)
	srli t5, t4, 24
	sb t5, 7(a1)
	addi a0, s5, 1024
	addi a1, s5, 2047
	addi a1, a1, 1
	srli a2, t3, 6
	addi a3, s5, 1664
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 24(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, s5, 1280
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 32(t1)
	jalr ra, 0(t1)
212:
	addi a1, s5, 0
	addi t5, zero, 1024
	addi t0, zero, 0
221:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 221b
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	add a1, s5, s1
	sub a1, a1, s4
	sub a1, a1, t1
	addi a1, a1, -2
	addi t1, zero, 1
	sb t1, 0(a1)
	addi a1, a1, 1
	addi t6, sp, 128
	ld a4, 80(t6)
	addi a5, s4, 0
	bnez a5, 222f
	j 223f
222:
224:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 224b
223:
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi a4, s5, 1280
	add a1, s5, s1
	sub a1, a1, t1
	addi a1, a1, -1
	addi a5, t1, 0
225:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 225b
	add a1, s5, s1
	addi a1, a1, -1
	addi t1, zero, 188
	sb t1, 0(a1)
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s7, t1, 0
	add s6, s5, s1
	sub s6, s6, s7
	addi s6, s6, -1
	add s8, s5, s3
	sub s9, s1, s3
	sub s9, s9, s7
	addi s9, s9, -1
	addi s10, zero, 0
	addi s11, zero, 0
226:
	addi a0, s5, 1024
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, zero, 0
	addi a2, s6, 0
	addi a3, s7, 0
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a2, s5, 1344
	addi t1, s10, 0
	sb t1, 3(a2)
	srli t1, t1, 8
	sb t1, 2(a2)
	srli t1, t1, 8
	sb t1, 1(a2)
	srli t1, t1, 8
	sb t1, 0(a2)
	addi a0, s5, 1024
	addi a1, s7, 0
	addi a3, zero, 4
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, s7, 4
	addi a2, s5, 1280
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	addi a6, sp, 248
	ld a6, 0(a6)
	ld a6, 48(a6)
	addi a4, s5, 1280
	add a5, s8, s11
	sub t1, s9, s11
	sub t2, t1, a6
	srli t3, t2, 63
	addi t4, zero, 0
	sub t3, t4, t3
	and t2, t2, t3
	add a6, a6, t2
227:
	lbu t1, 0(a4)
	lbu t2, 0(a5)
	xor t2, t2, t1
	sb t2, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 227b
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s10, s10, 1
	add s11, s11, t1
	sub t1, s11, s9
	srli t1, t1, 63
	bnez t1, 226b
	ld t2, 1392(s5)
	add a1, s5, s3
	lbu a2, 0(a1)
	and a2, a2, t2
	sb a2, 0(a1)
	addi sp, sp, -112
	ld zero, 0(sp)
	addi t0, sp, 0
	addi t6, sp, 240
	ld t1, 1376(s5)
	sd t1, 0(t0)
	ld t1, 1384(s5)
	sd t1, 8(t0)
	ld t1, 0(t6)
	sd t1, 16(t0)
	ld t1, 8(t6)
	sd t1, 24(t0)
	ld t1, 16(t6)
	sd t1, 32(t0)
	ld t1, 24(t6)
	sd t1, 40(t0)
	ld t1, 32(t6)
	sd t1, 48(t0)
	ld t1, 40(t6)
	sd t1, 56(t0)
	ld t1, 48(t6)
	sd t1, 64(t0)
	ld t1, 56(t6)
	sd t1, 72(t0)
	addi t1, zero, 1024
	slli t1, t1, 3
	add t1, s5, t1
	sd t1, 80(t0)
	ld t1, 104(t6)
	addi t1, t1, -1024
	sd t1, 88(t0)
	addi a0, s2, 0
	addi a1, s1, 0
	ld a2, 1352(s5)
	addi a3, s1, 0
	ld a4, 1360(s5)
	ld a5, 1368(s5)
	addi a6, s5, 0
	addi a7, s1, 0
	ld t1, 128(t6)
	sd t1, 96(t0)
	ld t1, 136(t6)
	sd t1, 104(t0)
	call {vg_rsa_private_checked_precomputed}
	addi sp, sp, 112
	j 25f
24:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
228:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 228b
	addi a0, zero, 0
25:
	j 23f
22:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
229:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 229b
	addi a0, zero, 0
23:
	j 21f
20:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
230:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 230b
	addi a0, zero, 0
21:
	addi t0, sp, 0
	ld s1, 24(t0)
	ld s2, 32(t0)
	ld s3, 40(t0)
	ld s4, 48(t0)
	ld s5, 56(t0)
	ld s6, 64(t0)
	ld s7, 72(t0)
	ld s8, 80(t0)
	ld s9, 88(t0)
	ld s10, 96(t0)
	ld s11, 104(t0)
	ld ra, 112(t0)
	addi sp, sp, 128
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
231:
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	addi t1, t1, 64
	addi t2, t2, -1
	bnez t2, 231b
	addi sp, sp, -1440
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 22
232:
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	addi t1, t1, 64
	addi t2, t2, -1
	bnez t2, 232b
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	addi sp, sp, 1440
	addi sp, sp, 16
	addi sp, sp, 2032
	addiw a0, a0, 0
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
	addi sp, sp, 144
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop
