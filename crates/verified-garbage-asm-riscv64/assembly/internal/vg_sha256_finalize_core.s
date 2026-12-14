// The functions of `src/internal/vg_sha256_finalize_core.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha256_finalize_core:
	.option push
	.option arch, +m, +c
	addi sp, sp, -144
	addi t0, sp, 0
	sd ra, 80(t0)
	sd s1, 88(t0)
	sd s2, 96(t0)
	sd s3, 104(t0)
	sd s4, 112(t0)
	sd s5, 120(t0)
	sd s6, 128(t0)
	addi s1, a0, 0
	addi s2, t0, 0
	addi s3, a2, 0
	addi s4, a1, 0
	andi s5, s4, 63
	addi t1, zero, 128
	add t3, s1, s5
	sb t1, 32(t3)
	addi s5, s5, 1
	addi s6, s5, 7
	srli s6, s6, 6
20:
	addi t2, zero, 64
	beqz s6, 21f
	j 22f
21:
	addi t2, zero, 56
22:
	addi t1, zero, 0
	sub t2, t2, s5
	beqz t2, 23f
24:
	add t3, s1, s5
	sb t1, 32(t3)
	addi s5, s5, 1
	addi t2, t2, -1
	bnez t2, 24b
23:
	beqz s6, 25f
	j 26f
25:
	slli t1, s4, 3
	srli t3, t1, 56
	sb t3, 88(s1)
	srli t3, t1, 48
	sb t3, 89(s1)
	srli t3, t1, 40
	sb t3, 90(s1)
	srli t3, t1, 32
	sb t3, 91(s1)
	srli t3, t1, 24
	sb t3, 92(s1)
	srli t3, t1, 16
	sb t3, 93(s1)
	srli t3, t1, 8
	sb t3, 94(s1)
	srli t3, t1, 0
	sb t3, 95(s1)
26:
	addi a1, s1, 32
	addi a0, s1, 0
	addi a2, zero, 1
	addi a3, s2, 0
	call {vg_sha256_compress}
	addi s5, zero, 0
	addi s6, s6, -1
	beqz s6, 20b
	addi a2, zero, 8
	call {vg_sha256_digest_words}
	ld ra, 80(s2)
	ld s1, 88(s2)
	ld s3, 104(s2)
	ld s4, 112(s2)
	ld s5, 120(s2)
	ld s6, 128(s2)
	ld s2, 96(s2)
	addi sp, sp, 144
	ret
	.p2align 6
	.option pop
