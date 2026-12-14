// The functions of `src/internal/vg_blowfish_modes_prepare2_decrypt.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blowfish_modes_prepare2_decrypt:
	.option push
	.option arch, +m, +c
	addi t0, s4, 64
	addi t2, a0, 0
	addi t4, zero, 1042
	slli t4, t4, 2
20:
	lbu t1, 0(t2)
	sb t1, 0(t0)
	addi t2, t2, 1
	addi t0, t0, 1
	addi t4, t4, -1
	bnez t4, 20b
	addi t1, s4, 2047
	addi t1, t1, 2047
	addi t1, t1, 66
	lwu t2, 0(t1)
	lwu t3, 68(t1)
	sw t3, 0(t1)
	sw t2, 68(t1)
	lwu t2, 4(t1)
	lwu t3, 64(t1)
	sw t3, 4(t1)
	sw t2, 64(t1)
	lwu t2, 8(t1)
	lwu t3, 60(t1)
	sw t3, 8(t1)
	sw t2, 60(t1)
	lwu t2, 12(t1)
	lwu t3, 56(t1)
	sw t3, 12(t1)
	sw t2, 56(t1)
	lwu t2, 16(t1)
	lwu t3, 52(t1)
	sw t3, 16(t1)
	sw t2, 52(t1)
	lwu t2, 20(t1)
	lwu t3, 48(t1)
	sw t3, 20(t1)
	sw t2, 48(t1)
	lwu t2, 24(t1)
	lwu t3, 44(t1)
	sw t3, 24(t1)
	sw t2, 44(t1)
	lwu t2, 28(t1)
	lwu t3, 40(t1)
	sw t3, 28(t1)
	sw t2, 40(t1)
	lwu t2, 32(t1)
	lwu t3, 36(t1)
	sw t3, 32(t1)
	sw t2, 36(t1)
	ret
	.p2align 6
	.option pop
