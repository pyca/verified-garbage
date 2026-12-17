// The functions of `src/internal/vg_sha256_update_core.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha256_update_core:
	.option push
	.option arch, +m, +c
	addi sp, sp, -144
	ld zero, 0(sp)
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
	addi s4, a3, 0
	andi s5, a1, 63
	beqz s4, 20f
21:
	addi t0, zero, 0
	beqz s5, 22f
	addi t2, zero, 64
	sub t2, t2, s5
	srli t1, s4, 6
	beqz t1, 24f
	j 25f
24:
	add t1, s4, s5
	srli t1, t1, 6
	beqz t1, 26f
	j 27f
26:
	addi t2, s4, 0
27:
25:
	sub s4, s4, t2
28:
	lbu t1, 0(s3)
	add t3, s1, s5
	sb t1, 32(t3)
	addi s3, s3, 1
	addi s5, s5, 1
	addi t2, t2, -1
	bnez t2, 28b
	addi t1, s5, -64
	beqz t1, 29f
	j 210f
29:
	addi a1, s1, 32
	addi s5, zero, 0
	addi t0, zero, 1
210:
	j 23f
22:
	srli t1, s4, 6
	beqz t1, 211f
	addi a1, s3, 0
	addi s3, s3, 64
	addi s4, s4, -64
	addi t0, zero, 1
	j 212f
211:
	addi t2, zero, 64
	sub t2, t2, s5
	srli t1, s4, 6
	beqz t1, 213f
	j 214f
213:
	add t1, s4, s5
	srli t1, t1, 6
	beqz t1, 215f
	j 216f
215:
	addi t2, s4, 0
216:
214:
	sub s4, s4, t2
217:
	lbu t1, 0(s3)
	add t3, s1, s5
	sb t1, 32(t3)
	addi s3, s3, 1
	addi s5, s5, 1
	addi t2, t2, -1
	bnez t2, 217b
	addi t1, s5, -64
	beqz t1, 218f
	j 219f
218:
	addi a1, s1, 32
	addi s5, zero, 0
	addi t0, zero, 1
219:
212:
23:
	beqz t0, 220f
	addi a0, s1, 0
	addi a2, zero, 1
	addi a3, s2, 0
	call {vg_sha256_compress}
220:
	bnez s4, 21b
20:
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
