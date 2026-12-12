// The functions of `src/internal/vg_brainpoolp320r1_window_add.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_window_add:
	.option push
	.option arch, +m, +c
	addi s0, s0, 2047
	sd ra, 337(s0)
	addi s0, s0, -2047
	addi a0, s0, 0
	addi a1, zero, 984
	addi a2, zero, 744
	addi a3, zero, 624
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1024
	addi a2, zero, 784
	addi a3, zero, 664
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1064
	addi a2, zero, 824
	addi a3, zero, 264
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1104
	addi a2, zero, 744
	addi a3, zero, 784
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1144
	addi a2, zero, 624
	addi a3, zero, 664
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1144
	addi a2, zero, 984
	addi a3, zero, 1024
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1104
	addi a2, zero, 1104
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1144
	addi a2, zero, 744
	addi a3, zero, 824
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1184
	addi a2, zero, 624
	addi a3, zero, 264
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1184
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1184
	addi a2, zero, 984
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1184
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1184
	addi a2, zero, 784
	addi a3, zero, 824
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 664
	addi a3, zero, 264
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1184
	addi a2, zero, 1184
	addi a3, zero, 864
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 1024
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1184
	addi a2, zero, 1184
	addi a3, zero, 864
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 944
	addi a2, zero, 304
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 344
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 944
	addi a2, zero, 864
	addi a3, zero, 944
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 1024
	addi a3, zero, 944
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 944
	addi a2, zero, 1024
	addi a3, zero, 944
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 904
	addi a2, zero, 864
	addi a3, zero, 944
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1024
	addi a2, zero, 984
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1064
	addi a2, zero, 304
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1144
	addi a2, zero, 344
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1064
	addi a2, zero, 984
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1064
	addi a2, zero, 304
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1144
	addi a2, zero, 1144
	addi a3, zero, 1064
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 984
	addi a2, zero, 1024
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 904
	addi a2, zero, 904
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 984
	addi a2, zero, 1184
	addi a3, zero, 1144
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 1104
	addi a3, zero, 864
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 864
	addi a2, zero, 864
	addi a3, zero, 984
	call {vg_brainpoolp320r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 984
	addi a2, zero, 1104
	addi a3, zero, 1024
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 944
	addi a2, zero, 1184
	addi a3, zero, 944
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 944
	addi a2, zero, 944
	addi a3, zero, 984
	call {vg_brainpoolp320r1_add_mod_p}
	addi ra, s0, 2047
	ld ra, 337(ra)
	ret
	.option pop
