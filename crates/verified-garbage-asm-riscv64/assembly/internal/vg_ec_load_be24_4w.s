// The functions of `src/internal/vg_ec_load_be24_4w.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_load_be24_4w:
	.option push
	.option arch, +m, +c
	addi t0, zero, 0
	sd t0, 24(a3)
	lbu t0, 0(a4)
	slli t0, t0, 8
	lbu t1, 1(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 2(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 3(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 4(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 5(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 6(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 7(a4)
	or t0, t0, t1
	sd t0, 16(a3)
	lbu t0, 8(a4)
	slli t0, t0, 8
	lbu t1, 9(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 10(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 11(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 12(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 13(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 14(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 15(a4)
	or t0, t0, t1
	sd t0, 8(a3)
	lbu t0, 16(a4)
	slli t0, t0, 8
	lbu t1, 17(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 18(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 19(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 20(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 21(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 22(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 23(a4)
	or t0, t0, t1
	sd t0, 0(a3)
	ret
	.p2align 6
	.option pop
