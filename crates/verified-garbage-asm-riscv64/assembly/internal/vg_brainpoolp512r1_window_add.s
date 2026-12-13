// The functions of `src/internal/vg_brainpoolp512r1_window_add.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_window_add:
	.option push
	.option arch, +m, +c
	addi s0, s0, 2047
	sd ra, 1729(s0)
	addi s0, s0, -2047
	addi a0, s0, 0
	addi a1, zero, 1536
	addi a2, zero, 1152
	addi a3, zero, 960
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1600
	addi a2, zero, 1216
	addi a3, zero, 1024
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1664
	addi a2, zero, 1280
	addi a3, zero, 384
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1728
	addi a2, zero, 1152
	addi a3, zero, 1216
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1792
	addi a2, zero, 960
	addi a3, zero, 1024
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1792
	addi a2, zero, 1536
	addi a3, zero, 1600
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1728
	addi a2, zero, 1728
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1792
	addi a2, zero, 1152
	addi a3, zero, 1280
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1856
	addi a2, zero, 960
	addi a3, zero, 384
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1856
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1856
	addi a2, zero, 1536
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1856
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1856
	addi a2, zero, 1216
	addi a3, zero, 1280
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1344
	addi a2, zero, 1024
	addi a3, zero, 384
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1856
	addi a2, zero, 1856
	addi a3, zero, 1344
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1344
	addi a2, zero, 1600
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1856
	addi a2, zero, 1856
	addi a3, zero, 1344
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1472
	addi a2, zero, 448
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1344
	addi a2, zero, 512
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1472
	addi a2, zero, 1344
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1344
	addi a2, zero, 1600
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1472
	addi a2, zero, 1600
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1408
	addi a2, zero, 1344
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1600
	addi a2, zero, 1536
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1600
	addi a2, zero, 1600
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1664
	addi a2, zero, 448
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1792
	addi a2, zero, 512
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1600
	addi a2, zero, 1600
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1664
	addi a2, zero, 1536
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1664
	addi a2, zero, 448
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1792
	addi a2, zero, 1792
	addi a3, zero, 1664
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1536
	addi a2, zero, 1600
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1408
	addi a2, zero, 1408
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1536
	addi a2, zero, 1856
	addi a3, zero, 1792
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1344
	addi a2, zero, 1728
	addi a3, zero, 1344
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1344
	addi a2, zero, 1344
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_sub_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1536
	addi a2, zero, 1728
	addi a3, zero, 1600
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1472
	addi a2, zero, 1856
	addi a3, zero, 1472
	call {vg_brainpoolp512r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1472
	addi a2, zero, 1472
	addi a3, zero, 1536
	call {vg_brainpoolp512r1_add_mod_p}
	addi ra, s0, 2047
	ld ra, 1729(ra)
	ret
	.option pop
