// The functions of `src/rsa_pkcs1_enc.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_decrypt_precomputed:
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
	addi sp, sp, -176
	ld zero, 0(sp)
	addi t0, sp, 0
	addi t1, t0, 176
	ld t1, 0(t1)
	sd t1, 0(t0)
	addi t1, t0, 176
	ld t1, 8(t1)
	sd t1, 8(t0)
	addi t1, t0, 176
	ld t1, 16(t1)
	sd t1, 16(t0)
	addi t1, t0, 176
	ld t1, 24(t1)
	sd t1, 24(t0)
	addi t1, t0, 176
	ld t1, 32(t1)
	sd t1, 32(t0)
	addi t1, t0, 176
	ld t1, 40(t1)
	sd t1, 40(t0)
	addi t1, t0, 176
	ld t1, 48(t1)
	sd t1, 48(t0)
	addi t1, t0, 176
	ld t1, 56(t1)
	sd t1, 56(t0)
	addi t1, t0, 176
	ld t1, 64(t1)
	sd t1, 64(t0)
	addi t1, t0, 176
	ld t1, 72(t1)
	sd t1, 72(t0)
	addi t1, t0, 176
	ld t1, 80(t1)
	sd t1, 80(t0)
	addi t1, t0, 176
	ld t1, 88(t1)
	sd t1, 88(t0)
	addi t1, t0, 176
	ld t1, 96(t1)
	sd t1, 96(t0)
	addi t1, t0, 176
	ld t1, 104(t1)
	sd t1, 104(t0)
	addi t1, t0, 176
	ld t1, 112(t1)
	sd t1, 112(t0)
	addi t1, t0, 176
	ld t1, 120(t1)
	sd t1, 120(t0)
	addi t1, t0, 176
	ld t1, 128(t1)
	sd t1, 128(t0)
	sd ra, 136(t0)
	sd a0, 144(t0)
	sd a1, 152(t0)
	sd a2, 160(t0)
	call {vg_rsa_pkcs1_decrypt_precomputed_body}
	addi t0, sp, 0
	ld a7, 144(t0)
	ld t6, 152(t0)
	ld a6, 280(t0)
	ld t3, 160(t0)
	ld t3, 0(t3)
	sub t3, t6, t3
	add a1, a6, t6
	addi t5, t6, 0
	addi t0, zero, 0
20:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 20b
	addi a4, a7, 0
	addi a1, a6, 0
	addi a5, t6, 0
21:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 21b
	addi t4, zero, 1
	addi t5, t6, 0
22:
	addi a1, a6, 0
	add a2, a1, t4
	addi a3, zero, 1
	and a3, t3, a3
	addi a4, zero, 0
	sub a3, a4, a3
	addi a5, t6, 0
23:
	lbu t1, 0(a1)
	lbu t2, 0(a2)
	xor t2, t2, t1
	and t2, t2, a3
	xor t1, t1, t2
	sb t1, 0(a1)
	addi a1, a1, 1
	addi a2, a2, 1
	addi a5, a5, -1
	bnez a5, 23b
	srli t3, t3, 1
	add t4, t4, t4
	srli t5, t5, 1
	bnez t5, 22b
	addi a4, a6, 0
	addi a1, a7, 0
	addi a5, t6, 0
24:
	lbu t0, 0(a4)
	sb t0, 0(a1)
	addi a4, a4, 1
	addi a1, a1, 1
	addi a5, a5, -1
	bnez a5, 24b
	addi t0, sp, 0
	ld ra, 136(t0)
	addi sp, sp, 176
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
25:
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
	bnez t2, 25b
	addi sp, sp, -1584
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 24
26:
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
	bnez t2, 26b
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	addi sp, sp, 1584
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

vg_rsa_pkcs1_encrypt_random:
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
	addi sp, sp, -2032
	addi sp, sp, -96
	ld zero, 0(sp)
	addi t0, sp, 0
	sd s1, 16(t0)
	sd s2, 24(t0)
	sd s3, 32(t0)
	sd s4, 40(t0)
	sd ra, 48(t0)
	addi t6, sp, 2032
	addi t6, t6, 96
	ld t2, 0(t6)
	ld t3, 8(t6)
	ld t4, 16(t6)
	sub t5, a4, t2
	addi s1, t5, -3
	addi t1, t0, 72
	addi t2, zero, 0
	addi t5, zero, 0
	bnez t4, 20f
	j 21f
20:
22:
	add t6, t3, t2
	lbu t6, 0(t6)
	addi t2, t2, 1
	bnez t6, 23f
	j 24f
23:
	add t0, t1, t5
	sb t6, 0(t0)
	addi t5, t5, 1
24:
	beq t5, s1, 25f
	sub t0, t4, t2
	j 26f
25:
	addi t0, zero, 0
26:
	bnez t0, 22b
21:
	beq t5, s1, 27f
	addi t3, t5, 0
	addi a1, a0, 0
	addi t5, a4, 0
	addi t0, zero, 0
29:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 29b
	bnez t3, 210f
	j 211f
210:
	addi t0, sp, 0
	addi a1, t0, 72
	addi t5, t3, 0
	addi t0, zero, 0
212:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 212b
211:
	addi t0, s1, 128
	bltu t4, t0, 213f
	sd t4, 0(a2)
	addi t1, zero, 0
	sd t1, 8(a2)
	addi a0, zero, 3
	j 214f
213:
	addi t1, zero, 0
	sd t1, 0(a2)
	add t1, s1, t4
	sub t1, t1, t3
	bltu t0, t1, 215f
	j 216f
215:
	addi t1, t0, 0
216:
	sd t1, 8(a2)
	addi a0, zero, 0
214:
	addi t0, sp, 0
	ld s1, 16(t0)
	ld s2, 24(t0)
	ld s3, 32(t0)
	ld s4, 40(t0)
	ld ra, 48(t0)
	j 28f
27:
	sd t2, 0(a2)
	addi t0, zero, 0
	sd t0, 8(a2)
	addi a1, a4, 0
	addi a2, a3, 0
	addi a3, a4, 0
	addi a4, a5, 0
	addi a5, a6, 0
	addi a6, a7, 0
	addi t6, sp, 2032
	addi t6, t6, 96
	ld a7, 0(t6)
	ld t2, 24(t6)
	ld t3, 32(t6)
	ld t4, 40(t6)
	ld t5, 48(t6)
	addi sp, sp, -48
	ld zero, 0(sp)
	addi t0, sp, 0
	sd t1, 0(t0)
	sd s1, 8(t0)
	sd t2, 16(t0)
	sd t3, 24(t0)
	sd t4, 32(t0)
	sd t5, 40(t0)
	call {vg_rsa_pkcs1_encrypt_precomputed}
	addi sp, sp, 48
	addi t0, zero, 2
	sub a0, t0, a0
	addi t0, sp, 0
	addi a1, t0, 72
	addi t5, s1, 0
	addi t0, zero, 0
217:
	sb t0, 0(a1)
	addi a1, a1, 1
	addi t5, t5, -1
	bnez t5, 217b
	addi t0, sp, 0
	ld s1, 16(t0)
	ld s2, 24(t0)
	ld s3, 32(t0)
	ld s4, 40(t0)
	ld ra, 48(t0)
28:
	addi sp, sp, 96
	addi sp, sp, 2032
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
218:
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
	bnez t2, 218b
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
219:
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
	bnez t2, 219b
	addi sp, sp, -208
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 3
220:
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
	bnez t2, 220b
	sd t0, 0(t1)
	sd t0, 8(t1)
	addi sp, sp, 208
	addi sp, sp, 16
	addi sp, sp, 2032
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
	addi sp, sp, 64
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop
