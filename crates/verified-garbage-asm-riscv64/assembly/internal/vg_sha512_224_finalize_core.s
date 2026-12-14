// The functions of `src/internal/vg_sha512_224_finalize_core.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha512_224_finalize_core:
	.option push
	.option arch, +m, +c
	addi sp, sp, -208
	addi t0, sp, 0
	sd ra, 144(t0)
	sd s1, 152(t0)
	sd s2, 160(t0)
	sd s3, 168(t0)
	sd s4, 176(t0)
	sd s5, 184(t0)
	sd s6, 192(t0)
	addi s1, a0, 0
	addi s2, t0, 0
	addi s3, a2, 0
	addi s4, a1, 0
	andi s5, s4, 127
	addi t1, zero, 128
	add t3, s1, s5
	sb t1, 64(t3)
	addi s5, s5, 1
	addi s6, s5, 15
	srli s6, s6, 7
20:
	addi t2, zero, 128
	beqz s6, 21f
	j 22f
21:
	addi t2, zero, 112
22:
	addi t1, zero, 0
	sub t2, t2, s5
	beqz t2, 23f
24:
	add t3, s1, s5
	sb t1, 64(t3)
	addi s5, s5, 1
	addi t2, t2, -1
	bnez t2, 24b
23:
	beqz s6, 25f
	j 26f
25:
	srli t1, s4, 61
	srli t3, t1, 56
	sb t3, 176(s1)
	srli t3, t1, 48
	sb t3, 177(s1)
	srli t3, t1, 40
	sb t3, 178(s1)
	srli t3, t1, 32
	sb t3, 179(s1)
	srli t3, t1, 24
	sb t3, 180(s1)
	srli t3, t1, 16
	sb t3, 181(s1)
	srli t3, t1, 8
	sb t3, 182(s1)
	srli t3, t1, 0
	sb t3, 183(s1)
	slli t1, s4, 3
	srli t3, t1, 56
	sb t3, 184(s1)
	srli t3, t1, 48
	sb t3, 185(s1)
	srli t3, t1, 40
	sb t3, 186(s1)
	srli t3, t1, 32
	sb t3, 187(s1)
	srli t3, t1, 24
	sb t3, 188(s1)
	srli t3, t1, 16
	sb t3, 189(s1)
	srli t3, t1, 8
	sb t3, 190(s1)
	srli t3, t1, 0
	sb t3, 191(s1)
26:
	addi a1, s1, 64
	addi a0, s1, 0
	addi a2, zero, 1
	addi a3, s2, 0
	call {vg_sha512_compress}
	addi s5, zero, 0
	addi s6, s6, -1
	beqz s6, 20b
	addi a2, zero, 3
	call {vg_sha512_digest_words}
	lbu t1, 28(s1)
	lbu t2, 29(s1)
	slli t2, t2, 8
	or t1, t1, t2
	lbu t2, 30(s1)
	slli t2, t2, 16
	or t1, t1, t2
	lbu t2, 31(s1)
	slli t2, t2, 24
	or t1, t1, t2
	srli t2, t1, 24
	sb t2, 24(s3)
	srli t2, t1, 16
	sb t2, 25(s3)
	srli t2, t1, 8
	sb t2, 26(s3)
	srli t2, t1, 0
	sb t2, 27(s3)
	ld ra, 144(s2)
	ld s1, 152(s2)
	ld s3, 168(s2)
	ld s4, 176(s2)
	ld s5, 184(s2)
	ld s6, 192(s2)
	ld s2, 160(s2)
	addi sp, sp, 208
	ret
	.p2align 6
	.option pop
