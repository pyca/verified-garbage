// The functions of `src/rsa_pss.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pss_verify_precomputed:
	.option push
	.option arch, +m, +c
	addi t5, sp, 48
	ld t5, 0(t5)
	ld t5, 40(t5)
	beqz t5, 20f
	addi t4, t5, -1
	beqz t4, 22f
	addi t4, t5, -4
	srli t4, t4, 63
	bnez t4, 24f
	addi sp, sp, -128
	addi t0, sp, 0
	sd s0, 16(t0)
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
	ld s0, 16(t6)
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
	or s5, t2, t3
	sub s4, s1, s3
	addi s4, s4, -1
	addi a0, sp, 176
	ld a0, 0(a0)
	ld a0, 48(a0)
	sub s4, s4, a0
	beqz t1, 26f
	addi a0, s4, -1
	srli a0, a0, 63
	bnez a0, 28f
	beqz s7, 210f
	addi a1, zero, 0
	j 211f
210:
	addi a1, s6, 0
211:
	addi a0, s4, -1
	sub a0, a0, a1
	srli a0, a0, 63
	srli a2, a1, 63
	or a0, a0, a2
	bnez a0, 212f
	addi t0, sp, 0
	addi t6, sp, 128
	addi t1, zero, 1024
	slli t1, t1, 3
	add t1, s0, t1
	sd t1, 0(t0)
	ld t1, 24(t6)
	addi t1, t1, -1024
	sd t1, 8(t0)
	addi a0, s0, 0
	addi a1, s1, 0
	ld a2, 32(t6)
	ld a3, 40(t6)
	addi a4, s8, 0
	addi a5, s9, 0
	addi a6, s10, 0
	addi a7, s1, 0
	call {vg_rsa_public_precomputed_checked}
	add a1, s0, s1
	addi a1, a1, -1
	lbu a2, 0(a1)
	addi a3, zero, 188
	xor a2, a2, a3
	add a4, s0, s3
	lbu a3, 0(a4)
	addi a5, zero, 255
	xor a5, a5, s5
	and a3, a3, a5
	or a2, a2, a3
	lbu a3, 0(s0)
	addi a5, zero, 0
	sub a5, a5, s3
	and a3, a3, a5
	or a2, a2, a3
	sb a2, 0(a1)
	sd s5, 1352(s0)
	sd s6, 1360(s0)
	sd s7, 1368(s0)
	add s8, s0, s3
	addi s9, s4, 0
	add s6, s8, s4
	sub s7, s1, s3
	sub s7, s7, s4
	addi s7, s7, -1
	addi s10, zero, 0
	addi s11, zero, 0
214:
	addi a0, s0, 1024
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, zero, 0
	addi a2, s6, 0
	addi a3, s7, 0
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a2, s0, 1344
	addi t1, s10, 0
	sb t1, 3(a2)
	srli t1, t1, 8
	sb t1, 2(a2)
	srli t1, t1, 8
	sb t1, 1(a2)
	srli t1, t1, 8
	sb t1, 0(a2)
	addi a0, s0, 1024
	addi a1, s7, 0
	addi a3, zero, 4
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, s7, 4
	addi a2, s0, 1280
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	addi a6, sp, 184
	ld a6, 0(a6)
	ld a6, 48(a6)
	addi a4, s0, 1280
	add a5, s8, s11
	sub t1, s9, s11
	sub t2, t1, a6
	srli t3, t2, 63
	addi t4, zero, 0
	sub t3, t4, t3
	and t2, t2, t3
	add a6, a6, t2
215:
	lbu t1, 0(a4)
	lbu t2, 0(a5)
	xor t2, t2, t1
	sb t2, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 215b
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s10, s10, 1
	add s11, s11, t1
	sub t1, s11, s9
	srli t1, t1, 63
	bnez t1, 214b
	ld s5, 1352(s0)
	ld s6, 1360(s0)
	ld s7, 1368(s0)
	add a1, s0, s3
	lbu a2, 0(a1)
	and a2, a2, s5
	sb a2, 0(a1)
	add a1, s0, s3
	addi a2, s4, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a4, a4, -1
	addi a5, zero, 0
	addi a6, zero, 0
216:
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
	bnez a2, 216b
	add t1, s0, s1
	addi t1, t1, -1
	lbu s10, 0(t1)
	addi t2, zero, 1
	xor a6, a6, t2
	or s10, s10, a6
	sub s11, s4, a5
	addi s11, s11, -1
	addi s8, a5, 0
	beqz s7, 217f
	j 218f
217:
	xor t1, s11, s6
	or s10, s10, t1
218:
	beqz s7, 219f
	addi a1, s0, 2047
	addi a1, a1, 1
	addi t5, zero, 1024
	slli t5, t5, 1
	addi t0, zero, 0
221:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 221b
	addi a4, s2, 0
	addi a1, s0, 2047
	addi a1, a1, 1
	addi a1, a1, 8
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
222:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 222b
	add a4, s0, s3
	addi a1, s0, 2047
	addi a1, a1, 1
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
	add a1, a1, a5
	addi a1, a1, 8
	addi a5, s4, 0
223:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 223b
	addi s8, s8, 1
	addi s9, zero, 1
	addi s5, zero, 10
224:
	addi a1, s0, 2047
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
225:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	sb t1, 0(a1)
	addi a1, a1, 1
	addi a2, a2, 1
	addi a5, a5, -1
	bnez a5, 225b
	srli s8, s8, 1
	add s9, s9, s9
	addi s5, s5, -1
	bnez s5, 224b
	addi a0, s0, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a1, zero, 0
	addi a2, s0, 2047
	addi a2, a2, 1
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
	addi a3, a3, 8
	addi a0, s0, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi s8, zero, 0
	addi s9, s4, 0
226:
	addi a4, s0, 1024
	addi a1, s0, 1376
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
	addi a0, s0, 1024
	addi a2, s0, 1280
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	xor t3, s8, s11
	addi t3, t3, -1
	srli t3, t3, 63
	addi t4, zero, 0
	sub t3, t4, t3
	addi a1, s0, 1280
	addi a2, s0, 1568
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
	addi a4, s0, 1376
	addi a1, s0, 1024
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
	addi a2, s0, 2047
	addi a2, a2, 1
	add a2, a2, a1
	addi a3, zero, 1
	addi a0, s0, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi s8, s8, 1
	addi s9, s9, -1
	bnez s9, 226b
	add a1, s0, s3
	add a1, a1, s4
	addi a2, s0, 1568
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
230:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t1, t1, t2
	or s10, s10, t1
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 230b
	addi a0, s10, -1
	srli a0, a0, 63
	j 220f
219:
	addi a1, s0, 2047
	addi a1, a1, 1
	addi t5, zero, 8
	addi t0, zero, 0
231:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 231b
	addi a4, s2, 0
	addi a1, s0, 2047
	addi a1, a1, 1
	addi a1, a1, 8
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
232:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 232b
	add a4, s0, s3
	add a4, a4, s4
	sub a4, a4, s6
	addi a1, s0, 2047
	addi a1, a1, 1
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
	add a1, a1, a5
	addi a1, a1, 8
	addi a5, s6, 0
	bnez a5, 233f
	j 234f
233:
235:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 235b
234:
	addi a0, s0, 1024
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
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t2
	sub t5, t3, t2
	addi t0, zero, 0
236:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 236b
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t2
	addi t1, zero, 128
	sb t1, 0(a1)
	addi a1, s0, 2047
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
	addi a0, s0, 1024
	addi a1, s0, 2047
	addi a1, a1, 1
	srli a2, t3, 7
	addi a3, s0, 1664
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 24(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, s0, 1280
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 32(t1)
	jalr ra, 0(t1)
	add a1, s0, s3
	add a1, a1, s4
	addi a2, s0, 1280
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
237:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t1, t1, t2
	or s10, s10, t1
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 237b
	addi a0, s10, -1
	srli a0, a0, 63
220:
	j 213f
212:
	addi a0, zero, 0
213:
	j 29f
28:
	addi a0, zero, 0
29:
	j 27f
26:
	addi a0, zero, 0
27:
	addi t0, sp, 0
	ld s0, 16(t0)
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
	j 25f
24:
	addi sp, sp, -128
	addi t0, sp, 0
	sd s0, 16(t0)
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
	ld s0, 16(t6)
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
	or s5, t2, t3
	sub s4, s1, s3
	addi s4, s4, -1
	addi a0, sp, 176
	ld a0, 0(a0)
	ld a0, 48(a0)
	sub s4, s4, a0
	beqz t1, 238f
	addi a0, s4, -1
	srli a0, a0, 63
	bnez a0, 240f
	beqz s7, 242f
	addi a1, zero, 0
	j 243f
242:
	addi a1, s6, 0
243:
	addi a0, s4, -1
	sub a0, a0, a1
	srli a0, a0, 63
	srli a2, a1, 63
	or a0, a0, a2
	bnez a0, 244f
	addi t0, sp, 0
	addi t6, sp, 128
	addi t1, zero, 1024
	slli t1, t1, 3
	add t1, s0, t1
	sd t1, 0(t0)
	ld t1, 24(t6)
	addi t1, t1, -1024
	sd t1, 8(t0)
	addi a0, s0, 0
	addi a1, s1, 0
	ld a2, 32(t6)
	ld a3, 40(t6)
	addi a4, s8, 0
	addi a5, s9, 0
	addi a6, s10, 0
	addi a7, s1, 0
	call {vg_rsa_public_precomputed_checked}
	add a1, s0, s1
	addi a1, a1, -1
	lbu a2, 0(a1)
	addi a3, zero, 188
	xor a2, a2, a3
	add a4, s0, s3
	lbu a3, 0(a4)
	addi a5, zero, 255
	xor a5, a5, s5
	and a3, a3, a5
	or a2, a2, a3
	lbu a3, 0(s0)
	addi a5, zero, 0
	sub a5, a5, s3
	and a3, a3, a5
	or a2, a2, a3
	sb a2, 0(a1)
	sd s5, 1352(s0)
	sd s6, 1360(s0)
	sd s7, 1368(s0)
	add s8, s0, s3
	addi s9, s4, 0
	add s6, s8, s4
	sub s7, s1, s3
	sub s7, s7, s4
	addi s7, s7, -1
	addi s10, zero, 0
	addi s11, zero, 0
246:
	addi a0, s0, 1024
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, zero, 0
	addi a2, s6, 0
	addi a3, s7, 0
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a2, s0, 1344
	addi t1, s10, 0
	sb t1, 3(a2)
	srli t1, t1, 8
	sb t1, 2(a2)
	srli t1, t1, 8
	sb t1, 1(a2)
	srli t1, t1, 8
	sb t1, 0(a2)
	addi a0, s0, 1024
	addi a1, s7, 0
	addi a3, zero, 4
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, s7, 4
	addi a2, s0, 1280
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	addi a6, sp, 184
	ld a6, 0(a6)
	ld a6, 48(a6)
	addi a4, s0, 1280
	add a5, s8, s11
	sub t1, s9, s11
	sub t2, t1, a6
	srli t3, t2, 63
	addi t4, zero, 0
	sub t3, t4, t3
	and t2, t2, t3
	add a6, a6, t2
247:
	lbu t1, 0(a4)
	lbu t2, 0(a5)
	xor t2, t2, t1
	sb t2, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 247b
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s10, s10, 1
	add s11, s11, t1
	sub t1, s11, s9
	srli t1, t1, 63
	bnez t1, 246b
	ld s5, 1352(s0)
	ld s6, 1360(s0)
	ld s7, 1368(s0)
	add a1, s0, s3
	lbu a2, 0(a1)
	and a2, a2, s5
	sb a2, 0(a1)
	add a1, s0, s3
	addi a2, s4, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a4, a4, -1
	addi a5, zero, 0
	addi a6, zero, 0
248:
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
	bnez a2, 248b
	add t1, s0, s1
	addi t1, t1, -1
	lbu s10, 0(t1)
	addi t2, zero, 1
	xor a6, a6, t2
	or s10, s10, a6
	sub s11, s4, a5
	addi s11, s11, -1
	addi s8, a5, 0
	beqz s7, 249f
	j 250f
249:
	xor t1, s11, s6
	or s10, s10, t1
250:
	beqz s7, 251f
	addi a1, s0, 2047
	addi a1, a1, 1
	addi t5, zero, 1024
	slli t5, t5, 1
	addi t0, zero, 0
253:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 253b
	addi a4, s2, 0
	addi a1, s0, 2047
	addi a1, a1, 1
	addi a1, a1, 8
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
254:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 254b
	add a4, s0, s3
	addi a1, s0, 2047
	addi a1, a1, 1
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
	add a1, a1, a5
	addi a1, a1, 8
	addi a5, s4, 0
255:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 255b
	addi s8, s8, 1
	addi s9, zero, 1
	addi s5, zero, 10
256:
	addi a1, s0, 2047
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
257:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	sb t1, 0(a1)
	addi a1, a1, 1
	addi a2, a2, 1
	addi a5, a5, -1
	bnez a5, 257b
	srli s8, s8, 1
	add s9, s9, s9
	addi s5, s5, -1
	bnez s5, 256b
	addi a0, s0, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a1, zero, 0
	addi a2, s0, 2047
	addi a2, a2, 1
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
	addi a3, a3, 8
	addi a0, s0, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi s8, zero, 0
	addi s9, s4, 0
258:
	addi a4, s0, 1024
	addi a1, s0, 1376
	addi a5, zero, 96
259:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 259b
	sub a1, s1, s3
	sub a1, a1, s4
	addi a1, a1, -1
	add a1, a1, s8
	addi a1, a1, 8
	addi a0, s0, 1024
	addi a2, s0, 1280
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	xor t3, s8, s11
	addi t3, t3, -1
	srli t3, t3, 63
	addi t4, zero, 0
	sub t3, t4, t3
	addi a1, s0, 1280
	addi a2, s0, 1568
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
260:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t1, t1, t2
	and t1, t1, t3
	xor t2, t2, t1
	sb t2, 0(a2)
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 260b
	addi a4, s0, 1376
	addi a1, s0, 1024
	addi a5, zero, 96
261:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 261b
	sub a1, s1, s3
	sub a1, a1, s4
	addi a1, a1, -1
	add a1, a1, s8
	addi a1, a1, 8
	addi a2, s0, 2047
	addi a2, a2, 1
	add a2, a2, a1
	addi a3, zero, 1
	addi a0, s0, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi s8, s8, 1
	addi s9, s9, -1
	bnez s9, 258b
	add a1, s0, s3
	add a1, a1, s4
	addi a2, s0, 1568
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
262:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t1, t1, t2
	or s10, s10, t1
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 262b
	addi a0, s10, -1
	srli a0, a0, 63
	j 252f
251:
	addi a1, s0, 2047
	addi a1, a1, 1
	addi t5, zero, 8
	addi t0, zero, 0
263:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 263b
	addi a4, s2, 0
	addi a1, s0, 2047
	addi a1, a1, 1
	addi a1, a1, 8
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
264:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 264b
	add a4, s0, s3
	add a4, a4, s4
	sub a4, a4, s6
	addi a1, s0, 2047
	addi a1, a1, 1
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
	add a1, a1, a5
	addi a1, a1, 8
	addi a5, s6, 0
	bnez a5, 265f
	j 266f
265:
267:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 267b
266:
	addi a0, s0, 1024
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
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t2
	sub t5, t3, t2
	addi t0, zero, 0
268:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 268b
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t2
	addi t1, zero, 128
	sb t1, 0(a1)
	addi a1, s0, 2047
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
	addi a0, s0, 1024
	addi a1, s0, 2047
	addi a1, a1, 1
	srli a2, t3, 6
	addi a3, s0, 1664
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 24(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, s0, 1280
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 32(t1)
	jalr ra, 0(t1)
	add a1, s0, s3
	add a1, a1, s4
	addi a2, s0, 1280
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
269:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t1, t1, t2
	or s10, s10, t1
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 269b
	addi a0, s10, -1
	srli a0, a0, 63
252:
	j 245f
244:
	addi a0, zero, 0
245:
	j 241f
240:
	addi a0, zero, 0
241:
	j 239f
238:
	addi a0, zero, 0
239:
	addi t0, sp, 0
	ld s0, 16(t0)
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
25:
	j 23f
22:
	addi sp, sp, -128
	addi t0, sp, 0
	sd s0, 16(t0)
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
	ld s0, 16(t6)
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
	or s5, t2, t3
	sub s4, s1, s3
	addi s4, s4, -1
	addi a0, sp, 176
	ld a0, 0(a0)
	ld a0, 48(a0)
	sub s4, s4, a0
	beqz t1, 270f
	addi a0, s4, -1
	srli a0, a0, 63
	bnez a0, 272f
	beqz s7, 274f
	addi a1, zero, 0
	j 275f
274:
	addi a1, s6, 0
275:
	addi a0, s4, -1
	sub a0, a0, a1
	srli a0, a0, 63
	srli a2, a1, 63
	or a0, a0, a2
	bnez a0, 276f
	addi t0, sp, 0
	addi t6, sp, 128
	addi t1, zero, 1024
	slli t1, t1, 3
	add t1, s0, t1
	sd t1, 0(t0)
	ld t1, 24(t6)
	addi t1, t1, -1024
	sd t1, 8(t0)
	addi a0, s0, 0
	addi a1, s1, 0
	ld a2, 32(t6)
	ld a3, 40(t6)
	addi a4, s8, 0
	addi a5, s9, 0
	addi a6, s10, 0
	addi a7, s1, 0
	call {vg_rsa_public_precomputed_checked}
	add a1, s0, s1
	addi a1, a1, -1
	lbu a2, 0(a1)
	addi a3, zero, 188
	xor a2, a2, a3
	add a4, s0, s3
	lbu a3, 0(a4)
	addi a5, zero, 255
	xor a5, a5, s5
	and a3, a3, a5
	or a2, a2, a3
	lbu a3, 0(s0)
	addi a5, zero, 0
	sub a5, a5, s3
	and a3, a3, a5
	or a2, a2, a3
	sb a2, 0(a1)
	sd s5, 1352(s0)
	sd s6, 1360(s0)
	sd s7, 1368(s0)
	add s8, s0, s3
	addi s9, s4, 0
	add s6, s8, s4
	sub s7, s1, s3
	sub s7, s7, s4
	addi s7, s7, -1
	addi s10, zero, 0
	addi s11, zero, 0
278:
	addi a0, s0, 1024
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, zero, 0
	addi a2, s6, 0
	addi a3, s7, 0
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a2, s0, 1344
	addi t1, s10, 0
	sb t1, 3(a2)
	srli t1, t1, 8
	sb t1, 2(a2)
	srli t1, t1, 8
	sb t1, 1(a2)
	srli t1, t1, 8
	sb t1, 0(a2)
	addi a0, s0, 1024
	addi a1, s7, 0
	addi a3, zero, 4
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, s7, 4
	addi a2, s0, 1280
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	addi a6, sp, 184
	ld a6, 0(a6)
	ld a6, 48(a6)
	addi a4, s0, 1280
	add a5, s8, s11
	sub t1, s9, s11
	sub t2, t1, a6
	srli t3, t2, 63
	addi t4, zero, 0
	sub t3, t4, t3
	and t2, t2, t3
	add a6, a6, t2
279:
	lbu t1, 0(a4)
	lbu t2, 0(a5)
	xor t2, t2, t1
	sb t2, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 279b
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s10, s10, 1
	add s11, s11, t1
	sub t1, s11, s9
	srli t1, t1, 63
	bnez t1, 278b
	ld s5, 1352(s0)
	ld s6, 1360(s0)
	ld s7, 1368(s0)
	add a1, s0, s3
	lbu a2, 0(a1)
	and a2, a2, s5
	sb a2, 0(a1)
	add a1, s0, s3
	addi a2, s4, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a4, a4, -1
	addi a5, zero, 0
	addi a6, zero, 0
280:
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
	bnez a2, 280b
	add t1, s0, s1
	addi t1, t1, -1
	lbu s10, 0(t1)
	addi t2, zero, 1
	xor a6, a6, t2
	or s10, s10, a6
	sub s11, s4, a5
	addi s11, s11, -1
	addi s8, a5, 0
	beqz s7, 281f
	j 282f
281:
	xor t1, s11, s6
	or s10, s10, t1
282:
	beqz s7, 283f
	addi a1, s0, 2047
	addi a1, a1, 1
	addi t5, zero, 1024
	slli t5, t5, 1
	addi t0, zero, 0
285:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 285b
	addi a4, s2, 0
	addi a1, s0, 2047
	addi a1, a1, 1
	addi a1, a1, 8
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
286:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 286b
	add a4, s0, s3
	addi a1, s0, 2047
	addi a1, a1, 1
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
	add a1, a1, a5
	addi a1, a1, 8
	addi a5, s4, 0
287:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 287b
	addi s8, s8, 1
	addi s9, zero, 1
	addi s5, zero, 10
288:
	addi a1, s0, 2047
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
289:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	sb t1, 0(a1)
	addi a1, a1, 1
	addi a2, a2, 1
	addi a5, a5, -1
	bnez a5, 289b
	srli s8, s8, 1
	add s9, s9, s9
	addi s5, s5, -1
	bnez s5, 288b
	addi a0, s0, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a1, zero, 0
	addi a2, s0, 2047
	addi a2, a2, 1
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
	addi a3, a3, 8
	addi a0, s0, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi s8, zero, 0
	addi s9, s4, 0
290:
	addi a4, s0, 1024
	addi a1, s0, 1376
	addi a5, zero, 84
291:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 291b
	sub a1, s1, s3
	sub a1, a1, s4
	addi a1, a1, -1
	add a1, a1, s8
	addi a1, a1, 8
	addi a0, s0, 1024
	addi a2, s0, 1280
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	xor t3, s8, s11
	addi t3, t3, -1
	srli t3, t3, 63
	addi t4, zero, 0
	sub t3, t4, t3
	addi a1, s0, 1280
	addi a2, s0, 1568
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
292:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t1, t1, t2
	and t1, t1, t3
	xor t2, t2, t1
	sb t2, 0(a2)
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 292b
	addi a4, s0, 1376
	addi a1, s0, 1024
	addi a5, zero, 84
293:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 293b
	sub a1, s1, s3
	sub a1, a1, s4
	addi a1, a1, -1
	add a1, a1, s8
	addi a1, a1, 8
	addi a2, s0, 2047
	addi a2, a2, 1
	add a2, a2, a1
	addi a3, zero, 1
	addi a0, s0, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi s8, s8, 1
	addi s9, s9, -1
	bnez s9, 290b
	add a1, s0, s3
	add a1, a1, s4
	addi a2, s0, 1568
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
294:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t1, t1, t2
	or s10, s10, t1
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 294b
	addi a0, s10, -1
	srli a0, a0, 63
	j 284f
283:
	addi a1, s0, 2047
	addi a1, a1, 1
	addi t5, zero, 8
	addi t0, zero, 0
295:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 295b
	addi a4, s2, 0
	addi a1, s0, 2047
	addi a1, a1, 1
	addi a1, a1, 8
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
296:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 296b
	add a4, s0, s3
	add a4, a4, s4
	sub a4, a4, s6
	addi a1, s0, 2047
	addi a1, a1, 1
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
	add a1, a1, a5
	addi a1, a1, 8
	addi a5, s6, 0
	bnez a5, 297f
	j 298f
297:
299:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 299b
298:
	addi a0, s0, 1024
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
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t2
	sub t5, t3, t2
	addi t0, zero, 0
2100:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 2100b
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t2
	addi t1, zero, 128
	sb t1, 0(a1)
	addi a1, s0, 2047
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
	addi a0, s0, 1024
	addi a1, s0, 2047
	addi a1, a1, 1
	srli a2, t3, 6
	addi a3, s0, 1664
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 24(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, s0, 1280
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 32(t1)
	jalr ra, 0(t1)
	add a1, s0, s3
	add a1, a1, s4
	addi a2, s0, 1280
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
2101:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t1, t1, t2
	or s10, s10, t1
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 2101b
	addi a0, s10, -1
	srli a0, a0, 63
284:
	j 277f
276:
	addi a0, zero, 0
277:
	j 273f
272:
	addi a0, zero, 0
273:
	j 271f
270:
	addi a0, zero, 0
271:
	addi t0, sp, 0
	ld s0, 16(t0)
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
23:
	j 21f
20:
	addi sp, sp, -128
	addi t0, sp, 0
	sd s0, 16(t0)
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
	ld s0, 16(t6)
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
	or s5, t2, t3
	sub s4, s1, s3
	addi s4, s4, -1
	addi a0, sp, 176
	ld a0, 0(a0)
	ld a0, 48(a0)
	sub s4, s4, a0
	beqz t1, 2102f
	addi a0, s4, -1
	srli a0, a0, 63
	bnez a0, 2104f
	beqz s7, 2106f
	addi a1, zero, 0
	j 2107f
2106:
	addi a1, s6, 0
2107:
	addi a0, s4, -1
	sub a0, a0, a1
	srli a0, a0, 63
	srli a2, a1, 63
	or a0, a0, a2
	bnez a0, 2108f
	addi t0, sp, 0
	addi t6, sp, 128
	addi t1, zero, 1024
	slli t1, t1, 3
	add t1, s0, t1
	sd t1, 0(t0)
	ld t1, 24(t6)
	addi t1, t1, -1024
	sd t1, 8(t0)
	addi a0, s0, 0
	addi a1, s1, 0
	ld a2, 32(t6)
	ld a3, 40(t6)
	addi a4, s8, 0
	addi a5, s9, 0
	addi a6, s10, 0
	addi a7, s1, 0
	call {vg_rsa_public_precomputed_checked}
	add a1, s0, s1
	addi a1, a1, -1
	lbu a2, 0(a1)
	addi a3, zero, 188
	xor a2, a2, a3
	add a4, s0, s3
	lbu a3, 0(a4)
	addi a5, zero, 255
	xor a5, a5, s5
	and a3, a3, a5
	or a2, a2, a3
	lbu a3, 0(s0)
	addi a5, zero, 0
	sub a5, a5, s3
	and a3, a3, a5
	or a2, a2, a3
	sb a2, 0(a1)
	sd s5, 1352(s0)
	sd s6, 1360(s0)
	sd s7, 1368(s0)
	add s8, s0, s3
	addi s9, s4, 0
	add s6, s8, s4
	sub s7, s1, s3
	sub s7, s7, s4
	addi s7, s7, -1
	addi s10, zero, 0
	addi s11, zero, 0
2110:
	addi a0, s0, 1024
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, zero, 0
	addi a2, s6, 0
	addi a3, s7, 0
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a2, s0, 1344
	addi t1, s10, 0
	sb t1, 3(a2)
	srli t1, t1, 8
	sb t1, 2(a2)
	srli t1, t1, 8
	sb t1, 1(a2)
	srli t1, t1, 8
	sb t1, 0(a2)
	addi a0, s0, 1024
	addi a1, s7, 0
	addi a3, zero, 4
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, s7, 4
	addi a2, s0, 1280
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	addi a6, sp, 184
	ld a6, 0(a6)
	ld a6, 48(a6)
	addi a4, s0, 1280
	add a5, s8, s11
	sub t1, s9, s11
	sub t2, t1, a6
	srli t3, t2, 63
	addi t4, zero, 0
	sub t3, t4, t3
	and t2, t2, t3
	add a6, a6, t2
2111:
	lbu t1, 0(a4)
	lbu t2, 0(a5)
	xor t2, t2, t1
	sb t2, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 2111b
	addi t1, sp, 184
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s10, s10, 1
	add s11, s11, t1
	sub t1, s11, s9
	srli t1, t1, 63
	bnez t1, 2110b
	ld s5, 1352(s0)
	ld s6, 1360(s0)
	ld s7, 1368(s0)
	add a1, s0, s3
	lbu a2, 0(a1)
	and a2, a2, s5
	sb a2, 0(a1)
	add a1, s0, s3
	addi a2, s4, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a4, a4, -1
	addi a5, zero, 0
	addi a6, zero, 0
2112:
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
	bnez a2, 2112b
	add t1, s0, s1
	addi t1, t1, -1
	lbu s10, 0(t1)
	addi t2, zero, 1
	xor a6, a6, t2
	or s10, s10, a6
	sub s11, s4, a5
	addi s11, s11, -1
	addi s8, a5, 0
	beqz s7, 2113f
	j 2114f
2113:
	xor t1, s11, s6
	or s10, s10, t1
2114:
	beqz s7, 2115f
	addi a1, s0, 2047
	addi a1, a1, 1
	addi t5, zero, 1024
	slli t5, t5, 1
	addi t0, zero, 0
2117:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 2117b
	addi a4, s2, 0
	addi a1, s0, 2047
	addi a1, a1, 1
	addi a1, a1, 8
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
2118:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 2118b
	add a4, s0, s3
	addi a1, s0, 2047
	addi a1, a1, 1
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
	add a1, a1, a5
	addi a1, a1, 8
	addi a5, s4, 0
2119:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 2119b
	addi s8, s8, 1
	addi s9, zero, 1
	addi s5, zero, 10
2120:
	addi a1, s0, 2047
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
2121:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	sb t1, 0(a1)
	addi a1, a1, 1
	addi a2, a2, 1
	addi a5, a5, -1
	bnez a5, 2121b
	srli s8, s8, 1
	add s9, s9, s9
	addi s5, s5, -1
	bnez s5, 2120b
	addi a0, s0, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a1, zero, 0
	addi a2, s0, 2047
	addi a2, a2, 1
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
	addi a3, a3, 8
	addi a0, s0, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi s8, zero, 0
	addi s9, s4, 0
2122:
	addi a4, s0, 1024
	addi a1, s0, 1376
	addi a5, zero, 80
2123:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 2123b
	sub a1, s1, s3
	sub a1, a1, s4
	addi a1, a1, -1
	add a1, a1, s8
	addi a1, a1, 8
	addi a0, s0, 1024
	addi a2, s0, 1280
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	xor t3, s8, s11
	addi t3, t3, -1
	srli t3, t3, 63
	addi t4, zero, 0
	sub t3, t4, t3
	addi a1, s0, 1280
	addi a2, s0, 1568
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
2124:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t1, t1, t2
	and t1, t1, t3
	xor t2, t2, t1
	sb t2, 0(a2)
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 2124b
	addi a4, s0, 1376
	addi a1, s0, 1024
	addi a5, zero, 80
2125:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 2125b
	sub a1, s1, s3
	sub a1, a1, s4
	addi a1, a1, -1
	add a1, a1, s8
	addi a1, a1, 8
	addi a2, s0, 2047
	addi a2, a2, 1
	add a2, a2, a1
	addi a3, zero, 1
	addi a0, s0, 1024
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi s8, s8, 1
	addi s9, s9, -1
	bnez s9, 2122b
	add a1, s0, s3
	add a1, a1, s4
	addi a2, s0, 1568
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
2126:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t1, t1, t2
	or s10, s10, t1
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 2126b
	addi a0, s10, -1
	srli a0, a0, 63
	j 2116f
2115:
	addi a1, s0, 2047
	addi a1, a1, 1
	addi t5, zero, 8
	addi t0, zero, 0
2127:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 2127b
	addi a4, s2, 0
	addi a1, s0, 2047
	addi a1, a1, 1
	addi a1, a1, 8
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
2128:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 2128b
	add a4, s0, s3
	add a4, a4, s4
	sub a4, a4, s6
	addi a1, s0, 2047
	addi a1, a1, 1
	sub a5, s1, s3
	sub a5, a5, s4
	addi a5, a5, -1
	add a1, a1, a5
	addi a1, a1, 8
	addi a5, s6, 0
	bnez a5, 2129f
	j 2130f
2129:
2131:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 2131b
2130:
	addi a0, s0, 1024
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
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t2
	sub t5, t3, t2
	addi t0, zero, 0
2132:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 2132b
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t2
	addi t1, zero, 128
	sb t1, 0(a1)
	addi a1, s0, 2047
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
	addi a0, s0, 1024
	addi a1, s0, 2047
	addi a1, a1, 1
	srli a2, t3, 6
	addi a3, s0, 1664
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 24(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, s0, 1280
	addi t1, sp, 176
	ld t1, 0(t1)
	ld t1, 32(t1)
	jalr ra, 0(t1)
	add a1, s0, s3
	add a1, a1, s4
	addi a2, s0, 1280
	sub a3, s1, s3
	sub a3, a3, s4
	addi a3, a3, -1
2133:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t1, t1, t2
	or s10, s10, t1
	addi a1, a1, 1
	addi a2, a2, 1
	addi a3, a3, -1
	bnez a3, 2133b
	addi a0, s10, -1
	srli a0, a0, 63
2116:
	j 2109f
2108:
	addi a0, zero, 0
2109:
	j 2105f
2104:
	addi a0, zero, 0
2105:
	j 2103f
2102:
	addi a0, zero, 0
2103:
	addi t0, sp, 0
	ld s0, 16(t0)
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
21:
	addi t0, zero, 0
	addi sp, sp, -336
	addi t1, sp, 0
	addi t2, zero, 5
2134:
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
	bnez t2, 2134b
	sd t0, 0(t1)
	sd t0, 8(t1)
	addi sp, sp, 336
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
	addi t5, sp, 112
	ld t5, 0(t5)
	ld t5, 40(t5)
	beqz t5, 20f
	addi t4, t5, -1
	beqz t4, 22f
	addi t4, t5, -4
	srli t4, t4, 63
	bnez t4, 24f
	addi sp, sp, -128
	addi t0, sp, 0
	sd s0, 16(t0)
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
	ld s0, 96(t6)
	addi s1, a3, 0
	addi s2, a0, 0
	ld s4, 88(t6)
	sd a2, 1352(s0)
	sd a4, 1360(s0)
	sd a5, 1368(s0)
	sd a6, 1376(s0)
	sd a7, 1384(s0)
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
	sd t2, 1392(s0)
	beqz t1, 26f
	addi a0, sp, 240
	ld a0, 0(a0)
	ld a0, 48(a0)
	sub a0, s1, a0
	sub a0, a0, s3
	addi a0, a0, -2
	srli a0, a0, 63
	bnez a0, 28f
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
	bnez a0, 210f
	addi a1, s0, 2047
	addi a1, a1, 1
	addi t5, zero, 8
	addi t0, zero, 0
212:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 212b
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi t6, sp, 128
	ld a4, 64(t6)
	addi a1, s0, 2047
	addi a1, a1, 1
	addi a1, a1, 8
	addi a5, t1, 0
213:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 213b
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t1
	addi a1, a1, 8
	addi t6, sp, 128
	ld a4, 80(t6)
	addi a5, s4, 0
	bnez a5, 214f
	j 215f
214:
216:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 216b
215:
	addi s6, s4, 0
	addi a0, s0, 1024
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
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t2
	sub t5, t3, t2
	addi t0, zero, 0
217:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 217b
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t2
	addi t1, zero, 128
	sb t1, 0(a1)
	addi a1, s0, 2047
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
	addi a0, s0, 1024
	addi a1, s0, 2047
	addi a1, a1, 1
	srli a2, t3, 7
	addi a3, s0, 1664
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 24(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, s0, 1280
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 32(t1)
	jalr ra, 0(t1)
	addi a1, s0, 0
	addi t5, zero, 1024
	addi t0, zero, 0
218:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 218b
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	add a1, s0, s1
	sub a1, a1, s4
	sub a1, a1, t1
	addi a1, a1, -2
	addi t1, zero, 1
	sb t1, 0(a1)
	addi a1, a1, 1
	addi t6, sp, 128
	ld a4, 80(t6)
	addi a5, s4, 0
	bnez a5, 219f
	j 220f
219:
221:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 221b
220:
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi a4, s0, 1280
	add a1, s0, s1
	sub a1, a1, t1
	addi a1, a1, -1
	addi a5, t1, 0
222:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 222b
	add a1, s0, s1
	addi a1, a1, -1
	addi t1, zero, 188
	sb t1, 0(a1)
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s7, t1, 0
	add s6, s0, s1
	sub s6, s6, s7
	addi s6, s6, -1
	add s8, s0, s3
	sub s9, s1, s3
	sub s9, s9, s7
	addi s9, s9, -1
	addi s10, zero, 0
	addi s11, zero, 0
223:
	addi a0, s0, 1024
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, zero, 0
	addi a2, s6, 0
	addi a3, s7, 0
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a2, s0, 1344
	addi t1, s10, 0
	sb t1, 3(a2)
	srli t1, t1, 8
	sb t1, 2(a2)
	srli t1, t1, 8
	sb t1, 1(a2)
	srli t1, t1, 8
	sb t1, 0(a2)
	addi a0, s0, 1024
	addi a1, s7, 0
	addi a3, zero, 4
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, s7, 4
	addi a2, s0, 1280
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	addi a6, sp, 248
	ld a6, 0(a6)
	ld a6, 48(a6)
	addi a4, s0, 1280
	add a5, s8, s11
	sub t1, s9, s11
	sub t2, t1, a6
	srli t3, t2, 63
	addi t4, zero, 0
	sub t3, t4, t3
	and t2, t2, t3
	add a6, a6, t2
224:
	lbu t1, 0(a4)
	lbu t2, 0(a5)
	xor t2, t2, t1
	sb t2, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 224b
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s10, s10, 1
	add s11, s11, t1
	sub t1, s11, s9
	srli t1, t1, 63
	bnez t1, 223b
	ld t2, 1392(s0)
	add a1, s0, s3
	lbu a2, 0(a1)
	and a2, a2, t2
	sb a2, 0(a1)
	addi sp, sp, -112
	addi t0, sp, 0
	addi t6, sp, 240
	ld t1, 1376(s0)
	sd t1, 0(t0)
	ld t1, 1384(s0)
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
	add t1, s0, t1
	sd t1, 80(t0)
	ld t1, 104(t6)
	addi t1, t1, -1024
	sd t1, 88(t0)
	addi a0, s2, 0
	addi a1, s1, 0
	ld a2, 1352(s0)
	addi a3, s1, 0
	ld a4, 1360(s0)
	ld a5, 1368(s0)
	addi a6, s0, 0
	addi a7, s1, 0
	ld t1, 128(t6)
	sd t1, 96(t0)
	ld t1, 136(t6)
	sd t1, 104(t0)
	call {vg_rsa_private_checked_precomputed}
	addi sp, sp, 112
	j 211f
210:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
225:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 225b
	addi a0, zero, 0
211:
	j 29f
28:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
226:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 226b
	addi a0, zero, 0
29:
	j 27f
26:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
227:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 227b
	addi a0, zero, 0
27:
	addi t0, sp, 0
	ld s0, 16(t0)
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
	j 25f
24:
	addi sp, sp, -128
	addi t0, sp, 0
	sd s0, 16(t0)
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
	ld s0, 96(t6)
	addi s1, a3, 0
	addi s2, a0, 0
	ld s4, 88(t6)
	sd a2, 1352(s0)
	sd a4, 1360(s0)
	sd a5, 1368(s0)
	sd a6, 1376(s0)
	sd a7, 1384(s0)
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
	sd t2, 1392(s0)
	beqz t1, 228f
	addi a0, sp, 240
	ld a0, 0(a0)
	ld a0, 48(a0)
	sub a0, s1, a0
	sub a0, a0, s3
	addi a0, a0, -2
	srli a0, a0, 63
	bnez a0, 230f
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
	bnez a0, 232f
	addi a1, s0, 2047
	addi a1, a1, 1
	addi t5, zero, 8
	addi t0, zero, 0
234:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 234b
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi t6, sp, 128
	ld a4, 64(t6)
	addi a1, s0, 2047
	addi a1, a1, 1
	addi a1, a1, 8
	addi a5, t1, 0
235:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 235b
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t1
	addi a1, a1, 8
	addi t6, sp, 128
	ld a4, 80(t6)
	addi a5, s4, 0
	bnez a5, 236f
	j 237f
236:
238:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 238b
237:
	addi s6, s4, 0
	addi a0, s0, 1024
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
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t2
	sub t5, t3, t2
	addi t0, zero, 0
239:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 239b
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t2
	addi t1, zero, 128
	sb t1, 0(a1)
	addi a1, s0, 2047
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
	addi a0, s0, 1024
	addi a1, s0, 2047
	addi a1, a1, 1
	srli a2, t3, 6
	addi a3, s0, 1664
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 24(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, s0, 1280
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 32(t1)
	jalr ra, 0(t1)
	addi a1, s0, 0
	addi t5, zero, 1024
	addi t0, zero, 0
240:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 240b
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	add a1, s0, s1
	sub a1, a1, s4
	sub a1, a1, t1
	addi a1, a1, -2
	addi t1, zero, 1
	sb t1, 0(a1)
	addi a1, a1, 1
	addi t6, sp, 128
	ld a4, 80(t6)
	addi a5, s4, 0
	bnez a5, 241f
	j 242f
241:
243:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 243b
242:
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi a4, s0, 1280
	add a1, s0, s1
	sub a1, a1, t1
	addi a1, a1, -1
	addi a5, t1, 0
244:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 244b
	add a1, s0, s1
	addi a1, a1, -1
	addi t1, zero, 188
	sb t1, 0(a1)
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s7, t1, 0
	add s6, s0, s1
	sub s6, s6, s7
	addi s6, s6, -1
	add s8, s0, s3
	sub s9, s1, s3
	sub s9, s9, s7
	addi s9, s9, -1
	addi s10, zero, 0
	addi s11, zero, 0
245:
	addi a0, s0, 1024
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, zero, 0
	addi a2, s6, 0
	addi a3, s7, 0
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a2, s0, 1344
	addi t1, s10, 0
	sb t1, 3(a2)
	srli t1, t1, 8
	sb t1, 2(a2)
	srli t1, t1, 8
	sb t1, 1(a2)
	srli t1, t1, 8
	sb t1, 0(a2)
	addi a0, s0, 1024
	addi a1, s7, 0
	addi a3, zero, 4
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, s7, 4
	addi a2, s0, 1280
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	addi a6, sp, 248
	ld a6, 0(a6)
	ld a6, 48(a6)
	addi a4, s0, 1280
	add a5, s8, s11
	sub t1, s9, s11
	sub t2, t1, a6
	srli t3, t2, 63
	addi t4, zero, 0
	sub t3, t4, t3
	and t2, t2, t3
	add a6, a6, t2
246:
	lbu t1, 0(a4)
	lbu t2, 0(a5)
	xor t2, t2, t1
	sb t2, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 246b
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s10, s10, 1
	add s11, s11, t1
	sub t1, s11, s9
	srli t1, t1, 63
	bnez t1, 245b
	ld t2, 1392(s0)
	add a1, s0, s3
	lbu a2, 0(a1)
	and a2, a2, t2
	sb a2, 0(a1)
	addi sp, sp, -112
	addi t0, sp, 0
	addi t6, sp, 240
	ld t1, 1376(s0)
	sd t1, 0(t0)
	ld t1, 1384(s0)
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
	add t1, s0, t1
	sd t1, 80(t0)
	ld t1, 104(t6)
	addi t1, t1, -1024
	sd t1, 88(t0)
	addi a0, s2, 0
	addi a1, s1, 0
	ld a2, 1352(s0)
	addi a3, s1, 0
	ld a4, 1360(s0)
	ld a5, 1368(s0)
	addi a6, s0, 0
	addi a7, s1, 0
	ld t1, 128(t6)
	sd t1, 96(t0)
	ld t1, 136(t6)
	sd t1, 104(t0)
	call {vg_rsa_private_checked_precomputed}
	addi sp, sp, 112
	j 233f
232:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
247:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 247b
	addi a0, zero, 0
233:
	j 231f
230:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
248:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 248b
	addi a0, zero, 0
231:
	j 229f
228:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
249:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 249b
	addi a0, zero, 0
229:
	addi t0, sp, 0
	ld s0, 16(t0)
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
25:
	j 23f
22:
	addi sp, sp, -128
	addi t0, sp, 0
	sd s0, 16(t0)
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
	ld s0, 96(t6)
	addi s1, a3, 0
	addi s2, a0, 0
	ld s4, 88(t6)
	sd a2, 1352(s0)
	sd a4, 1360(s0)
	sd a5, 1368(s0)
	sd a6, 1376(s0)
	sd a7, 1384(s0)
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
	sd t2, 1392(s0)
	beqz t1, 250f
	addi a0, sp, 240
	ld a0, 0(a0)
	ld a0, 48(a0)
	sub a0, s1, a0
	sub a0, a0, s3
	addi a0, a0, -2
	srli a0, a0, 63
	bnez a0, 252f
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
	bnez a0, 254f
	addi a1, s0, 2047
	addi a1, a1, 1
	addi t5, zero, 8
	addi t0, zero, 0
256:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 256b
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi t6, sp, 128
	ld a4, 64(t6)
	addi a1, s0, 2047
	addi a1, a1, 1
	addi a1, a1, 8
	addi a5, t1, 0
257:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 257b
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t1
	addi a1, a1, 8
	addi t6, sp, 128
	ld a4, 80(t6)
	addi a5, s4, 0
	bnez a5, 258f
	j 259f
258:
260:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 260b
259:
	addi s6, s4, 0
	addi a0, s0, 1024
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
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t2
	sub t5, t3, t2
	addi t0, zero, 0
261:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 261b
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t2
	addi t1, zero, 128
	sb t1, 0(a1)
	addi a1, s0, 2047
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
	addi a0, s0, 1024
	addi a1, s0, 2047
	addi a1, a1, 1
	srli a2, t3, 6
	addi a3, s0, 1664
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 24(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, s0, 1280
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 32(t1)
	jalr ra, 0(t1)
	addi a1, s0, 0
	addi t5, zero, 1024
	addi t0, zero, 0
262:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 262b
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	add a1, s0, s1
	sub a1, a1, s4
	sub a1, a1, t1
	addi a1, a1, -2
	addi t1, zero, 1
	sb t1, 0(a1)
	addi a1, a1, 1
	addi t6, sp, 128
	ld a4, 80(t6)
	addi a5, s4, 0
	bnez a5, 263f
	j 264f
263:
265:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 265b
264:
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi a4, s0, 1280
	add a1, s0, s1
	sub a1, a1, t1
	addi a1, a1, -1
	addi a5, t1, 0
266:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 266b
	add a1, s0, s1
	addi a1, a1, -1
	addi t1, zero, 188
	sb t1, 0(a1)
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s7, t1, 0
	add s6, s0, s1
	sub s6, s6, s7
	addi s6, s6, -1
	add s8, s0, s3
	sub s9, s1, s3
	sub s9, s9, s7
	addi s9, s9, -1
	addi s10, zero, 0
	addi s11, zero, 0
267:
	addi a0, s0, 1024
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, zero, 0
	addi a2, s6, 0
	addi a3, s7, 0
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a2, s0, 1344
	addi t1, s10, 0
	sb t1, 3(a2)
	srli t1, t1, 8
	sb t1, 2(a2)
	srli t1, t1, 8
	sb t1, 1(a2)
	srli t1, t1, 8
	sb t1, 0(a2)
	addi a0, s0, 1024
	addi a1, s7, 0
	addi a3, zero, 4
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, s7, 4
	addi a2, s0, 1280
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	addi a6, sp, 248
	ld a6, 0(a6)
	ld a6, 48(a6)
	addi a4, s0, 1280
	add a5, s8, s11
	sub t1, s9, s11
	sub t2, t1, a6
	srli t3, t2, 63
	addi t4, zero, 0
	sub t3, t4, t3
	and t2, t2, t3
	add a6, a6, t2
268:
	lbu t1, 0(a4)
	lbu t2, 0(a5)
	xor t2, t2, t1
	sb t2, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 268b
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s10, s10, 1
	add s11, s11, t1
	sub t1, s11, s9
	srli t1, t1, 63
	bnez t1, 267b
	ld t2, 1392(s0)
	add a1, s0, s3
	lbu a2, 0(a1)
	and a2, a2, t2
	sb a2, 0(a1)
	addi sp, sp, -112
	addi t0, sp, 0
	addi t6, sp, 240
	ld t1, 1376(s0)
	sd t1, 0(t0)
	ld t1, 1384(s0)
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
	add t1, s0, t1
	sd t1, 80(t0)
	ld t1, 104(t6)
	addi t1, t1, -1024
	sd t1, 88(t0)
	addi a0, s2, 0
	addi a1, s1, 0
	ld a2, 1352(s0)
	addi a3, s1, 0
	ld a4, 1360(s0)
	ld a5, 1368(s0)
	addi a6, s0, 0
	addi a7, s1, 0
	ld t1, 128(t6)
	sd t1, 96(t0)
	ld t1, 136(t6)
	sd t1, 104(t0)
	call {vg_rsa_private_checked_precomputed}
	addi sp, sp, 112
	j 255f
254:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
269:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 269b
	addi a0, zero, 0
255:
	j 253f
252:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
270:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 270b
	addi a0, zero, 0
253:
	j 251f
250:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
271:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 271b
	addi a0, zero, 0
251:
	addi t0, sp, 0
	ld s0, 16(t0)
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
23:
	j 21f
20:
	addi sp, sp, -128
	addi t0, sp, 0
	sd s0, 16(t0)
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
	ld s0, 96(t6)
	addi s1, a3, 0
	addi s2, a0, 0
	ld s4, 88(t6)
	sd a2, 1352(s0)
	sd a4, 1360(s0)
	sd a5, 1368(s0)
	sd a6, 1376(s0)
	sd a7, 1384(s0)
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
	sd t2, 1392(s0)
	beqz t1, 272f
	addi a0, sp, 240
	ld a0, 0(a0)
	ld a0, 48(a0)
	sub a0, s1, a0
	sub a0, a0, s3
	addi a0, a0, -2
	srli a0, a0, 63
	bnez a0, 274f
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
	bnez a0, 276f
	addi a1, s0, 2047
	addi a1, a1, 1
	addi t5, zero, 8
	addi t0, zero, 0
278:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 278b
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi t6, sp, 128
	ld a4, 64(t6)
	addi a1, s0, 2047
	addi a1, a1, 1
	addi a1, a1, 8
	addi a5, t1, 0
279:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 279b
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t1
	addi a1, a1, 8
	addi t6, sp, 128
	ld a4, 80(t6)
	addi a5, s4, 0
	bnez a5, 280f
	j 281f
280:
282:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 282b
281:
	addi s6, s4, 0
	addi a0, s0, 1024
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
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t2
	sub t5, t3, t2
	addi t0, zero, 0
283:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 283b
	addi a1, s0, 2047
	addi a1, a1, 1
	add a1, a1, t2
	addi t1, zero, 128
	sb t1, 0(a1)
	addi a1, s0, 2047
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
	addi a0, s0, 1024
	addi a1, s0, 2047
	addi a1, a1, 1
	srli a2, t3, 6
	addi a3, s0, 1664
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 24(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, s0, 1280
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 32(t1)
	jalr ra, 0(t1)
	addi a1, s0, 0
	addi t5, zero, 1024
	addi t0, zero, 0
284:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 284b
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	add a1, s0, s1
	sub a1, a1, s4
	sub a1, a1, t1
	addi a1, a1, -2
	addi t1, zero, 1
	sb t1, 0(a1)
	addi a1, a1, 1
	addi t6, sp, 128
	ld a4, 80(t6)
	addi a5, s4, 0
	bnez a5, 285f
	j 286f
285:
287:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 287b
286:
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi a4, s0, 1280
	add a1, s0, s1
	sub a1, a1, t1
	addi a1, a1, -1
	addi a5, t1, 0
288:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 288b
	add a1, s0, s1
	addi a1, a1, -1
	addi t1, zero, 188
	sb t1, 0(a1)
	addi t1, sp, 240
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s7, t1, 0
	add s6, s0, s1
	sub s6, s6, s7
	addi s6, s6, -1
	add s8, s0, s3
	sub s9, s1, s3
	sub s9, s9, s7
	addi s9, s9, -1
	addi s10, zero, 0
	addi s11, zero, 0
289:
	addi a0, s0, 1024
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, zero, 0
	addi a2, s6, 0
	addi a3, s7, 0
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a2, s0, 1344
	addi t1, s10, 0
	sb t1, 3(a2)
	srli t1, t1, 8
	sb t1, 2(a2)
	srli t1, t1, 8
	sb t1, 1(a2)
	srli t1, t1, 8
	sb t1, 0(a2)
	addi a0, s0, 1024
	addi a1, s7, 0
	addi a3, zero, 4
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a0, s0, 1024
	addi a1, s7, 4
	addi a2, s0, 1280
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	addi a6, sp, 248
	ld a6, 0(a6)
	ld a6, 48(a6)
	addi a4, s0, 1280
	add a5, s8, s11
	sub t1, s9, s11
	sub t2, t1, a6
	srli t3, t2, 63
	addi t4, zero, 0
	sub t3, t4, t3
	and t2, t2, t3
	add a6, a6, t2
290:
	lbu t1, 0(a4)
	lbu t2, 0(a5)
	xor t2, t2, t1
	sb t2, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 290b
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s10, s10, 1
	add s11, s11, t1
	sub t1, s11, s9
	srli t1, t1, 63
	bnez t1, 289b
	ld t2, 1392(s0)
	add a1, s0, s3
	lbu a2, 0(a1)
	and a2, a2, t2
	sb a2, 0(a1)
	addi sp, sp, -112
	addi t0, sp, 0
	addi t6, sp, 240
	ld t1, 1376(s0)
	sd t1, 0(t0)
	ld t1, 1384(s0)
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
	add t1, s0, t1
	sd t1, 80(t0)
	ld t1, 104(t6)
	addi t1, t1, -1024
	sd t1, 88(t0)
	addi a0, s2, 0
	addi a1, s1, 0
	ld a2, 1352(s0)
	addi a3, s1, 0
	ld a4, 1360(s0)
	ld a5, 1368(s0)
	addi a6, s0, 0
	addi a7, s1, 0
	ld t1, 128(t6)
	sd t1, 96(t0)
	ld t1, 136(t6)
	sd t1, 104(t0)
	call {vg_rsa_private_checked_precomputed}
	addi sp, sp, 112
	j 277f
276:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
291:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 291b
	addi a0, zero, 0
277:
	j 275f
274:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
292:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 292b
	addi a0, zero, 0
275:
	j 273f
272:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
293:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 293b
	addi a0, zero, 0
273:
	addi t0, sp, 0
	ld s0, 16(t0)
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
21:
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	addi t1, sp, 0
	addi t2, zero, 32
294:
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
	bnez t2, 294b
	addi sp, sp, -1440
	addi t1, sp, 0
	addi t2, zero, 22
295:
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
	bnez t2, 295b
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
	ret
	.p2align 6
	.option pop
