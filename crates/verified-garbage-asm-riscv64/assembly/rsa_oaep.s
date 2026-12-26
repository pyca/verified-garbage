// The functions of `src/rsa_oaep.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_oaep_decrypt_precomputed:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -160
	ld zero, 0(sp)
	addi t0, sp, 0
	ld t1, 176(t0)
	sd t1, 0(t0)
	ld t1, 184(t0)
	sd t1, 8(t0)
	ld t1, 192(t0)
	sd t1, 16(t0)
	ld t1, 200(t0)
	sd t1, 24(t0)
	ld t1, 208(t0)
	sd t1, 32(t0)
	ld t1, 216(t0)
	sd t1, 40(t0)
	ld t1, 224(t0)
	sd t1, 48(t0)
	ld t1, 232(t0)
	sd t1, 56(t0)
	ld t1, 240(t0)
	sd t1, 64(t0)
	ld t1, 248(t0)
	sd t1, 72(t0)
	ld t1, 256(t0)
	sd t1, 80(t0)
	ld t1, 264(t0)
	sd t1, 88(t0)
	ld t1, 272(t0)
	sd t1, 96(t0)
	ld t1, 280(t0)
	sd t1, 104(t0)
	ld t1, 288(t0)
	sd t1, 112(t0)
	ld t1, 296(t0)
	sd t1, 120(t0)
	ld t1, 304(t0)
	sd t1, 128(t0)
	ld t1, 312(t0)
	sd t1, 136(t0)
	ld t1, 320(t0)
	sd t1, 144(t0)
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
	ld s5, 104(t6)
	addi s1, a4, 0
	addi s2, a0, 0
	addi s3, a2, 0
	addi sp, sp, -112
	ld zero, 0(sp)
	addi t0, sp, 0
	addi t6, sp, 240
	sd a7, 0(t0)
	ld t1, 0(t6)
	sd t1, 8(t0)
	ld t1, 8(t6)
	sd t1, 16(t0)
	ld t1, 16(t6)
	sd t1, 24(t0)
	ld t1, 24(t6)
	sd t1, 32(t0)
	ld t1, 32(t6)
	sd t1, 40(t0)
	ld t1, 40(t6)
	sd t1, 48(t0)
	ld t1, 48(t6)
	sd t1, 56(t0)
	ld t1, 56(t6)
	sd t1, 64(t0)
	ld t1, 64(t6)
	sd t1, 72(t0)
	addi t1, zero, 1024
	slli t1, t1, 3
	add t1, s5, t1
	sd t1, 80(t0)
	ld t1, 112(t6)
	addi t1, t1, -1024
	sd t1, 88(t0)
	addi a2, a3, 0
	addi a3, s1, 0
	addi a4, a5, 0
	addi a5, a6, 0
	ld a6, 88(t6)
	addi a7, s1, 0
	addi a0, s5, 0
	addi a1, s1, 0
	ld t1, 136(t6)
	sd t1, 96(t0)
	ld t1, 144(t6)
	sd t1, 104(t0)
	call {vg_rsa_private_checked_precomputed}
	addi sp, sp, 112
	slli s4, a0, 32
	srli s4, s4, 32
	addi a0, sp, 248
	ld a0, 0(a0)
	ld a0, 48(a0)
	add a0, a0, a0
	addi a0, a0, 2
	sub a0, s1, a0
	srli a0, a0, 63
	bnez a0, 20f
	addi a0, sp, 248
	ld a0, 0(a0)
	ld a0, 48(a0)
	addi s6, s5, 1
	add s6, s6, a0
	sub s7, s1, a0
	addi s7, s7, -1
	addi s8, s5, 1
	addi s9, a0, 0
	addi s10, zero, 0
	addi s11, zero, 0
22:
	addi a0, s5, 1024
	addi t1, sp, 256
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, zero, 0
	addi a2, s6, 0
	addi a3, s7, 0
	addi t1, sp, 256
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
	addi t1, sp, 256
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, s7, 4
	addi a2, s5, 1280
	addi t1, sp, 256
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	addi a6, sp, 256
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
23:
	lbu t1, 0(a4)
	lbu t2, 0(a5)
	xor t2, t2, t1
	sb t2, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 23b
	addi t1, sp, 256
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s10, s10, 1
	add s11, s11, t1
	sub t1, s11, s9
	srli t1, t1, 63
	bnez t1, 22b
	addi a0, sp, 248
	ld a0, 0(a0)
	ld a0, 48(a0)
	addi s6, s5, 1
	addi s7, a0, 0
	addi s8, s5, 1
	add s8, s8, a0
	sub s9, s1, a0
	addi s9, s9, -1
	addi s10, zero, 0
	addi s11, zero, 0
24:
	addi a0, s5, 1024
	addi t1, sp, 256
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, zero, 0
	addi a2, s6, 0
	addi a3, s7, 0
	addi t1, sp, 256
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
	addi t1, sp, 256
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, s7, 4
	addi a2, s5, 1280
	addi t1, sp, 256
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	addi a6, sp, 256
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
25:
	lbu t1, 0(a4)
	lbu t2, 0(a5)
	xor t2, t2, t1
	sb t2, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 25b
	addi t1, sp, 256
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s10, s10, 1
	add s11, s11, t1
	sub t1, s11, s9
	srli t1, t1, 63
	bnez t1, 24b
	addi a0, s5, 1024
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi t6, sp, 128
	addi a0, s5, 1024
	addi a1, zero, 0
	ld a2, 72(t6)
	ld a3, 80(t6)
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi t6, sp, 128
	addi a0, s5, 1024
	ld a1, 80(t6)
	addi a2, s5, 1280
	addi t1, sp, 248
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	addi a0, sp, 248
	ld a0, 0(a0)
	ld a0, 48(a0)
	addi a4, s5, 1
	add a4, a4, a0
	addi a5, s5, 1280
	lbu s11, 0(s5)
	addi a6, a0, 0
26:
	lbu t1, 0(a4)
	lbu t2, 0(a5)
	xor t1, t1, t2
	or s11, s11, t1
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 26b
	add a2, a0, a0
	addi a1, s5, 1
	add a1, a1, a2
	sub a2, s1, a2
	addi a2, a2, -1
	addi a3, zero, 0
	addi a4, zero, 0
	addi a4, a4, -1
	addi s6, zero, 0
27:
	lbu a7, 0(a1)
	addi t1, a7, -1
	srli t1, t1, 63
	addi t2, zero, 1
	xor t2, a7, t2
	addi t2, t2, -1
	srli t2, t2, 63
	or t1, t1, t2
	addi t1, t1, -1
	and t1, t1, a4
	or s11, s11, t1
	addi t3, zero, 0
	sub t3, t3, t2
	and t1, a3, a4
	and t1, t1, t3
	or s6, s6, t1
	addi t2, t2, -1
	and a4, a4, t2
	addi a1, a1, 1
	addi a3, a3, 1
	addi a2, a2, -1
	bnez a2, 27b
	or s11, s11, a4
	addi a1, s5, 2047
	addi a1, a1, 513
	addi t5, zero, 1
	slli t5, t5, 11
	addi t0, zero, 0
28:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 28b
	add a5, a0, a0
	addi a4, s5, 1
	add a4, a4, a5
	addi a1, s5, 2047
	addi a1, a1, 513
	sub a5, s1, a5
	addi a5, a5, -1
29:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 29b
	addi s8, s6, 1
	addi s9, zero, 1
	addi s10, zero, 10
210:
	addi a1, s5, 2047
	addi a1, a1, 513
	add a2, a1, s9
	addi a3, zero, 1
	and a3, s8, a3
	addi a4, zero, 0
	sub a3, a4, a3
	addi a5, s1, 0
211:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	sb t1, 0(a1)
	addi a1, a1, 1
	addi a2, a2, 1
	addi a5, a5, -1
	bnez a5, 211b
	srli s8, s8, 1
	add s9, s9, s9
	addi s10, s10, -1
	bnez s10, 210b
	addi a1, zero, 1
	xor a1, s4, a1
	addi a1, a1, -1
	srli a1, a1, 63
	addi a2, zero, 0
	sub a2, a2, s11
	or a2, a2, s11
	srli a2, a2, 63
	addi a3, zero, 1
	xor a2, a2, a3
	and a1, a1, a2
	addi s7, zero, 0
	sub s7, s7, a1
	addi a4, s5, 2047
	addi a4, a4, 513
	addi a5, s2, 0
	addi a6, s1, 0
212:
	lbu t1, 0(a4)
	and t1, t1, s7
	sb t1, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 212b
	add a1, a0, a0
	addi a1, a1, 2
	sub a1, s1, a1
	sub a1, a1, s6
	and a1, a1, s7
	sd a1, 0(s3)
	addi a1, zero, 2
	xor a0, s4, a1
	addi a0, a0, -1
	srli a0, a0, 63
	add a0, a0, a0
	addi a1, zero, 1
	and a1, s7, a1
	or a0, a0, a1
	j 21f
20:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
213:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 213b
	addi t1, zero, 0
	sd t1, 0(s3)
	addi a1, zero, 2
	xor a0, s4, a1
	addi a0, a0, -1
	srli a0, a0, 63
	add a0, a0, a0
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
214:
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
	bnez t2, 214b
	addi sp, sp, -1440
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 22
215:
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
	bnez t2, 215b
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
	addi sp, sp, 160
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop

vg_rsa_oaep_encrypt_precomputed:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -80
	ld zero, 0(sp)
	addi t0, sp, 0
	ld t1, 96(t0)
	sd t1, 0(t0)
	ld t1, 104(t0)
	sd t1, 8(t0)
	ld t1, 112(t0)
	sd t1, 16(t0)
	ld t1, 120(t0)
	sd t1, 24(t0)
	ld t1, 128(t0)
	sd t1, 32(t0)
	ld t1, 136(t0)
	sd t1, 40(t0)
	ld t1, 144(t0)
	sd t1, 48(t0)
	ld t1, 152(t0)
	sd t1, 56(t0)
	ld t1, 160(t0)
	sd t1, 64(t0)
	ld t1, 168(t0)
	sd t1, 72(t0)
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
	ld s5, 32(t6)
	addi s1, a3, 0
	addi s2, a0, 0
	addi s3, a4, 0
	addi s4, a5, 0
	addi s6, a6, 0
	addi s7, a7, 0
	ld t2, 0(t6)
	ld t3, 8(t6)
	ld t4, 16(t6)
	addi a0, sp, 192
	ld a0, 0(a0)
	ld a0, 48(a0)
	add a0, a0, a0
	addi a0, a0, 2
	sub a0, s1, a0
	srli a0, a0, 63
	bnez a0, 20f
	addi a0, sp, 192
	ld a0, 0(a0)
	ld a0, 48(a0)
	add a0, a0, a0
	addi a0, a0, 2
	sub a1, s1, a0
	sub a1, a1, t3
	srli a1, a1, 63
	srli a0, t3, 63
	or a0, a0, a1
	bnez a0, 22f
	addi a0, sp, 192
	ld a0, 0(a0)
	ld a0, 48(a0)
	addi a1, s5, 0
	addi t5, zero, 1024
	addi t0, zero, 0
24:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 24b
	addi a4, t4, 0
	addi a1, s5, 1
	addi a5, a0, 0
25:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 25b
	add a1, s5, s1
	sub a1, a1, t3
	addi a1, a1, -1
	addi t1, zero, 1
	sb t1, 0(a1)
	addi a1, a1, 1
	addi a4, t2, 0
	addi a5, t3, 0
	bnez a5, 26f
	j 27f
26:
28:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 28b
27:
	addi a0, s5, 1024
	addi t1, sp, 192
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, zero, 0
	addi a2, s6, 0
	addi a3, s7, 0
	addi t1, sp, 192
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, s7, 0
	addi a2, s5, 1280
	addi t1, sp, 192
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	addi a0, sp, 192
	ld a0, 0(a0)
	ld a0, 48(a0)
	addi a4, s5, 1280
	addi a1, s5, 1
	add a1, a1, a0
	addi a5, a0, 0
29:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 29b
	addi a0, sp, 192
	ld a0, 0(a0)
	ld a0, 48(a0)
	addi s6, s5, 1
	addi s7, a0, 0
	addi s8, s5, 1
	add s8, s8, a0
	sub s9, s1, a0
	addi s9, s9, -1
	addi s10, zero, 0
	addi s11, zero, 0
210:
	addi a0, s5, 1024
	addi t1, sp, 200
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, zero, 0
	addi a2, s6, 0
	addi a3, s7, 0
	addi t1, sp, 200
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
	addi t1, sp, 200
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, s7, 4
	addi a2, s5, 1280
	addi t1, sp, 200
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	addi a6, sp, 200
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
211:
	lbu t1, 0(a4)
	lbu t2, 0(a5)
	xor t2, t2, t1
	sb t2, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 211b
	addi t1, sp, 200
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s10, s10, 1
	add s11, s11, t1
	sub t1, s11, s9
	srli t1, t1, 63
	bnez t1, 210b
	addi a0, sp, 192
	ld a0, 0(a0)
	ld a0, 48(a0)
	addi s6, s5, 1
	add s6, s6, a0
	sub s7, s1, a0
	addi s7, s7, -1
	addi s8, s5, 1
	addi s9, a0, 0
	addi s10, zero, 0
	addi s11, zero, 0
212:
	addi a0, s5, 1024
	addi t1, sp, 200
	ld t1, 0(t1)
	ld t1, 0(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, zero, 0
	addi a2, s6, 0
	addi a3, s7, 0
	addi t1, sp, 200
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
	addi t1, sp, 200
	ld t1, 0(t1)
	ld t1, 8(t1)
	jalr ra, 0(t1)
	addi a0, s5, 1024
	addi a1, s7, 4
	addi a2, s5, 1280
	addi t1, sp, 200
	ld t1, 0(t1)
	ld t1, 16(t1)
	jalr ra, 0(t1)
	addi a6, sp, 200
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
213:
	lbu t1, 0(a4)
	lbu t2, 0(a5)
	xor t2, t2, t1
	sb t2, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 213b
	addi t1, sp, 200
	ld t1, 0(t1)
	ld t1, 48(t1)
	addi s10, s10, 1
	add s11, s11, t1
	sub t1, s11, s9
	srli t1, t1, 63
	bnez t1, 212b
	addi t0, sp, 0
	addi t6, sp, 128
	addi t1, zero, 1024
	slli t1, t1, 3
	add t1, s5, t1
	sd t1, 0(t0)
	ld t1, 40(t6)
	addi t1, t1, -1024
	sd t1, 8(t0)
	addi a0, s2, 0
	addi a1, s1, 0
	ld a2, 48(t6)
	ld a3, 56(t6)
	addi a4, s3, 0
	addi a5, s4, 0
	addi a6, s5, 0
	addi a7, s1, 0
	call {vg_rsa_public_precomputed_checked}
	j 23f
22:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
214:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 214b
	addi a0, zero, 0
23:
	j 21f
20:
	addi a1, s2, 0
	addi t5, s1, 0
	addi t0, zero, 0
215:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 215b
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
	addi sp, sp, -336
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 5
216:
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
	bnez t2, 216b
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
	addi sp, sp, 80
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop
