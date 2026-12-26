// The functions of `src/pbkdf2_sha1.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_pbkdf2_hmac_sha1:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -240
	ld zero, 0(sp)
	addi sp, sp, -368
	ld zero, 0(sp)
	addi t0, sp, 0
	sd ra, 0(t0)
	sd s1, 8(t0)
	sd s2, 16(t0)
	sd s3, 24(t0)
	sd s4, 32(t0)
	sd s5, 40(t0)
	sd s6, 48(t0)
	sd s7, 56(t0)
	addi s1, t0, 0
	addi s2, a3, 0
	addi s3, a4, 0
	addi s4, a5, 0
	addi s5, a6, 0
	addi s6, a2, 0
	addi a2, a0, 0
	addi a3, a1, 0
	addi a0, s1, 64
	addi a1, s1, 148
	call {vg_hmac_sha1_init_core}
	addi s7, zero, 1
	beqz s5, 20f
21:
	lwu t1, 64(s1)
	sw t1, 232(s1)
	lwu t1, 68(s1)
	sw t1, 236(s1)
	lwu t1, 72(s1)
	sw t1, 240(s1)
	lwu t1, 76(s1)
	sw t1, 244(s1)
	lwu t1, 80(s1)
	sw t1, 248(s1)
	lwu t1, 84(s1)
	sw t1, 252(s1)
	lwu t1, 88(s1)
	sw t1, 256(s1)
	lwu t1, 92(s1)
	sw t1, 260(s1)
	lwu t1, 96(s1)
	sw t1, 264(s1)
	lwu t1, 100(s1)
	sw t1, 268(s1)
	lwu t1, 104(s1)
	sw t1, 272(s1)
	lwu t1, 108(s1)
	sw t1, 276(s1)
	lwu t1, 112(s1)
	sw t1, 280(s1)
	lwu t1, 116(s1)
	sw t1, 284(s1)
	lwu t1, 120(s1)
	sw t1, 288(s1)
	lwu t1, 124(s1)
	sw t1, 292(s1)
	lwu t1, 128(s1)
	sw t1, 296(s1)
	lwu t1, 132(s1)
	sw t1, 300(s1)
	lwu t1, 136(s1)
	sw t1, 304(s1)
	lwu t1, 140(s1)
	sw t1, 308(s1)
	lwu t1, 144(s1)
	sw t1, 312(s1)
	addi a0, s1, 232
	addi a1, zero, 64
	addi a2, s6, 0
	addi a3, s2, 0
	call {vg_sha1_update_core}
	srli t1, s7, 24
	sb t1, 356(s1)
	srli t1, s7, 16
	sb t1, 357(s1)
	srli t1, s7, 8
	sb t1, 358(s1)
	sb s7, 359(s1)
	addi a0, s1, 232
	addi a1, s2, 64
	addi a2, s1, 356
	addi a3, zero, 4
	call {vg_sha1_update_core}
	addi a0, s1, 232
	addi a1, s1, 148
	addi a2, s2, 68
	addi a3, s1, 316
	call {vg_hmac_sha1_finalize_core}
	lwu t1, 316(s1)
	sw t1, 336(s1)
	lwu t1, 320(s1)
	sw t1, 340(s1)
	lwu t1, 324(s1)
	sw t1, 344(s1)
	lwu t1, 328(s1)
	sw t1, 348(s1)
	lwu t1, 332(s1)
	sw t1, 352(s1)
	addi a0, s1, 64
	addi a1, s1, 316
	addi a2, s3, -1
	addi a3, s1, 336
	addi a4, s1, 368
	call {vg_pbkdf2_hmac_sha1_iterate}
	addi t1, s5, -20
	srli t1, t1, 63
	addi t2, s5, 0
	bnez t1, 22f
	addi t2, zero, 20
22:
	addi t3, zero, 0
23:
	add t4, s1, t3
	lbu t1, 336(t4)
	add t4, s4, t3
	sb t1, 0(t4)
	addi t3, t3, 1
	addi t2, t2, -1
	bnez t2, 23b
	add s4, s4, t3
	sub s5, s5, t3
	addi s7, s7, 1
	bnez s5, 21b
20:
	ld ra, 0(s1)
	ld s2, 16(s1)
	ld s3, 24(s1)
	ld s4, 32(s1)
	ld s5, 40(s1)
	ld s6, 48(s1)
	ld s7, 56(s1)
	ld s1, 8(s1)
	addi sp, sp, 368
	addi sp, sp, 240
	addi t0, zero, 0
	addi sp, sp, -912
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 14
24:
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
	bnez t2, 24b
	sd t0, 0(t1)
	sd t0, 8(t1)
	addi sp, sp, 912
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
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop
