// The functions of `src/internal/vg_ec_load_be66.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_load_be66:
	.option push
	.option arch, +m, +c
	addi t0, zero, 0
	slli t0, t0, 8
	lbu t1, 0(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 1(a4)
	or t0, t0, t1
	sd t0, 64(a3)
	lbu t0, 2(a4)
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
	slli t0, t0, 8
	lbu t1, 8(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 9(a4)
	or t0, t0, t1
	sd t0, 56(a3)
	lbu t0, 10(a4)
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
	slli t0, t0, 8
	lbu t1, 16(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 17(a4)
	or t0, t0, t1
	sd t0, 48(a3)
	lbu t0, 18(a4)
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
	slli t0, t0, 8
	lbu t1, 24(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 25(a4)
	or t0, t0, t1
	sd t0, 40(a3)
	lbu t0, 26(a4)
	slli t0, t0, 8
	lbu t1, 27(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 28(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 29(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 30(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 31(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 32(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 33(a4)
	or t0, t0, t1
	sd t0, 32(a3)
	lbu t0, 34(a4)
	slli t0, t0, 8
	lbu t1, 35(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 36(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 37(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 38(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 39(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 40(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 41(a4)
	or t0, t0, t1
	sd t0, 24(a3)
	lbu t0, 42(a4)
	slli t0, t0, 8
	lbu t1, 43(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 44(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 45(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 46(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 47(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 48(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 49(a4)
	or t0, t0, t1
	sd t0, 16(a3)
	lbu t0, 50(a4)
	slli t0, t0, 8
	lbu t1, 51(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 52(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 53(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 54(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 55(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 56(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 57(a4)
	or t0, t0, t1
	sd t0, 8(a3)
	lbu t0, 58(a4)
	slli t0, t0, 8
	lbu t1, 59(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 60(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 61(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 62(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 63(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 64(a4)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 65(a4)
	or t0, t0, t1
	sd t0, 0(a3)
	ret
	.p2align 6
	.option pop
