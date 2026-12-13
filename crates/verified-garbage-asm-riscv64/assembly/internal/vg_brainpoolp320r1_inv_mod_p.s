// The functions of `src/internal/vg_brainpoolp320r1_inv_mod_p.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_inv_mod_p:
	.option push
	.option arch, +m, +c
	sd ra, 1864(s0)
	addi a0, s0, 0
	addi a1, zero, 1904
	addi a2, zero, 704
	addi a3, zero, 264
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 177
	addi a2, zero, 1904
	addi a3, zero, 1904
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1944
	addi a2, zero, 1904
	addi a3, zero, 2047
	addi a3, a3, 177
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1984
	addi a2, zero, 1944
	addi a3, zero, 2047
	addi a3, a3, 177
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 2024
	addi a2, zero, 1984
	addi a3, zero, 2047
	addi a3, a3, 177
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 17
	addi a2, zero, 2024
	addi a3, zero, 2047
	addi a3, a3, 177
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 57
	addi a2, zero, 2047
	addi a2, a2, 17
	addi a3, zero, 2047
	addi a3, a3, 177
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 97
	addi a2, zero, 2047
	addi a2, a2, 57
	addi a3, zero, 2047
	addi a3, a3, 177
	call {vg_brainpoolp320r1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 137
	addi a2, zero, 2047
	addi a2, a2, 97
	addi a3, zero, 2047
	addi a3, a3, 177
	call {vg_brainpoolp320r1_mul_mod_p}
	addi t0, s0, 2047
	ld t0, 97(t0)
	sd t0, 1224(s0)
	addi t0, s0, 2047
	ld t0, 105(t0)
	sd t0, 1232(s0)
	addi t0, s0, 2047
	ld t0, 113(t0)
	sd t0, 1240(s0)
	addi t0, s0, 2047
	ld t0, 121(t0)
	sd t0, 1248(s0)
	addi t0, s0, 2047
	ld t0, 129(t0)
	sd t0, 1256(s0)
	lui s1, 2144
	addi s1, s1, 6
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2184
	addi s1, s1, 5
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 1904
	addi s1, s1, 3
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2024
	addi s1, s1, 6
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 1904
	addi s1, s1, 3
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2144
	addi s1, s1, 11
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 1984
	addi s1, s1, 3
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2184
	addi s1, s1, 5
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2064
	addi s1, s1, 7
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2184
	addi s1, s1, 4
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2144
	addi s1, s1, 5
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2184
	addi s1, s1, 4
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 1904
	addi s1, s1, 1
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2064
	addi s1, s1, 8
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2024
	addi s1, s1, 3
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2184
	addi s1, s1, 7
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2104
	addi s1, s1, 8
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2144
	addi s1, s1, 4
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 1984
	addi s1, s1, 3
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 1904
	addi s1, s1, 3
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2184
	addi s1, s1, 12
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 1944
	addi s1, s1, 8
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2104
	addi s1, s1, 6
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2184
	addi s1, s1, 4
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 1944
	addi s1, s1, 4
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2184
	addi s1, s1, 7
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 1944
	addi s1, s1, 2
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2184
	addi s1, s1, 6
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 1984
	addi s1, s1, 3
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2144
	addi s1, s1, 6
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2024
	addi s1, s1, 3
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2144
	addi s1, s1, 5
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2024
	addi s1, s1, 3
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 1904
	addi s1, s1, 2
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2144
	addi s1, s1, 10
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2024
	addi s1, s1, 3
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2184
	addi s1, s1, 5
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2064
	addi s1, s1, 5
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2184
	addi s1, s1, 4
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2064
	addi s1, s1, 6
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2104
	addi s1, s1, 5
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2064
	addi s1, s1, 4
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2024
	addi s1, s1, 3
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 1944
	addi s1, s1, 3
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2184
	addi s1, s1, 7
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2064
	addi s1, s1, 7
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2184
	addi s1, s1, 6
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2104
	addi s1, s1, 4
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 1984
	addi s1, s1, 7
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2184
	addi s1, s1, 7
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 1944
	addi s1, s1, 2
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2144
	addi s1, s1, 6
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 1904
	addi s1, s1, 2
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2064
	addi s1, s1, 9
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2104
	addi s1, s1, 5
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2184
	addi s1, s1, 7
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 1904
	addi s1, s1, 1
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2144
	addi s1, s1, 7
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2064
	addi s1, s1, 4
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2064
	addi s1, s1, 4
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2024
	addi s1, s1, 4
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 2064
	addi s1, s1, 7
	call {vg_brainpoolp320r1_sqmul_mod_p}
	lui s1, 1904
	addi s1, s1, 2
	call {vg_brainpoolp320r1_sqmul_mod_p}
	ld ra, 1864(s0)
	ret
	.p2align 6
	.option pop
