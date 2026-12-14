// The functions of `src/internal/vg_ec_store_be48.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_store_be48:
	.option push
	.option arch, +m, +c
	ld t0, 40(a3)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 0(a4)
	srli t1, t0, 48
	sb t1, 1(a4)
	srli t1, t0, 40
	sb t1, 2(a4)
	srli t1, t0, 32
	sb t1, 3(a4)
	srli t1, t0, 24
	sb t1, 4(a4)
	srli t1, t0, 16
	sb t1, 5(a4)
	srli t1, t0, 8
	sb t1, 6(a4)
	srli t1, t0, 0
	sb t1, 7(a4)
	ld t0, 32(a3)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 8(a4)
	srli t1, t0, 48
	sb t1, 9(a4)
	srli t1, t0, 40
	sb t1, 10(a4)
	srli t1, t0, 32
	sb t1, 11(a4)
	srli t1, t0, 24
	sb t1, 12(a4)
	srli t1, t0, 16
	sb t1, 13(a4)
	srli t1, t0, 8
	sb t1, 14(a4)
	srli t1, t0, 0
	sb t1, 15(a4)
	ld t0, 24(a3)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 16(a4)
	srli t1, t0, 48
	sb t1, 17(a4)
	srli t1, t0, 40
	sb t1, 18(a4)
	srli t1, t0, 32
	sb t1, 19(a4)
	srli t1, t0, 24
	sb t1, 20(a4)
	srli t1, t0, 16
	sb t1, 21(a4)
	srli t1, t0, 8
	sb t1, 22(a4)
	srli t1, t0, 0
	sb t1, 23(a4)
	ld t0, 16(a3)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 24(a4)
	srli t1, t0, 48
	sb t1, 25(a4)
	srli t1, t0, 40
	sb t1, 26(a4)
	srli t1, t0, 32
	sb t1, 27(a4)
	srli t1, t0, 24
	sb t1, 28(a4)
	srli t1, t0, 16
	sb t1, 29(a4)
	srli t1, t0, 8
	sb t1, 30(a4)
	srli t1, t0, 0
	sb t1, 31(a4)
	ld t0, 8(a3)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 32(a4)
	srli t1, t0, 48
	sb t1, 33(a4)
	srli t1, t0, 40
	sb t1, 34(a4)
	srli t1, t0, 32
	sb t1, 35(a4)
	srli t1, t0, 24
	sb t1, 36(a4)
	srli t1, t0, 16
	sb t1, 37(a4)
	srli t1, t0, 8
	sb t1, 38(a4)
	srli t1, t0, 0
	sb t1, 39(a4)
	ld t0, 0(a3)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 40(a4)
	srli t1, t0, 48
	sb t1, 41(a4)
	srli t1, t0, 40
	sb t1, 42(a4)
	srli t1, t0, 32
	sb t1, 43(a4)
	srli t1, t0, 24
	sb t1, 44(a4)
	srli t1, t0, 16
	sb t1, 45(a4)
	srli t1, t0, 8
	sb t1, 46(a4)
	srli t1, t0, 0
	sb t1, 47(a4)
	ret
	.p2align 6
	.option pop
