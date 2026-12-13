// The functions of `src/internal/vg_brainpoolp512r1_inv_mod_n.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_inv_mod_n:
	.option push
	.option arch, +m, +c
	addi s0, s0, 2047
	sd ra, 897(s0)
	addi s0, s0, -2047
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 961
	addi a2, zero, 1344
	addi a3, zero, 2047
	addi a3, a3, 321
	call {vg_brainpoolp512r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1473
	addi a2, zero, 2047
	addi a2, a2, 961
	addi a3, zero, 2047
	addi a3, a3, 961
	call {vg_brainpoolp512r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1025
	addi a2, zero, 2047
	addi a2, a2, 961
	addi a3, zero, 2047
	addi a3, a3, 1473
	call {vg_brainpoolp512r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1089
	addi a2, zero, 2047
	addi a2, a2, 1025
	addi a3, zero, 2047
	addi a3, a3, 1473
	call {vg_brainpoolp512r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1153
	addi a2, zero, 2047
	addi a2, a2, 1089
	addi a3, zero, 2047
	addi a3, a3, 1473
	call {vg_brainpoolp512r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1217
	addi a2, zero, 2047
	addi a2, a2, 1153
	addi a3, zero, 2047
	addi a3, a3, 1473
	call {vg_brainpoolp512r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1281
	addi a2, zero, 2047
	addi a2, a2, 1217
	addi a3, zero, 2047
	addi a3, a3, 1473
	call {vg_brainpoolp512r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1345
	addi a2, zero, 2047
	addi a2, a2, 1281
	addi a3, zero, 2047
	addi a3, a3, 1473
	call {vg_brainpoolp512r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1409
	addi a2, zero, 2047
	addi a2, a2, 1345
	addi a3, zero, 2047
	addi a3, a3, 1473
	call {vg_brainpoolp512r1_mul_mod_n}
	addi t0, s0, 2047
	ld t0, 1089(t0)
	sd t0, 1920(s0)
	addi t0, s0, 2047
	ld t0, 1097(t0)
	sd t0, 1928(s0)
	addi t0, s0, 2047
	ld t0, 1105(t0)
	sd t0, 1936(s0)
	addi t0, s0, 2047
	ld t0, 1113(t0)
	sd t0, 1944(s0)
	addi t0, s0, 2047
	ld t0, 1121(t0)
	sd t0, 1952(s0)
	addi t0, s0, 2047
	ld t0, 1129(t0)
	sd t0, 1960(s0)
	addi t0, s0, 2047
	ld t0, 1137(t0)
	sd t0, 1968(s0)
	addi t0, s0, 2047
	ld t0, 1145(t0)
	sd t0, 1976(s0)
	lui s1, 3136
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3392
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3392
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3264
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3392
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3328
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3008
	addi s1, s1, 1
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3392
	addi s1, s1, 7
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3328
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3200
	addi s1, s1, 3
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3264
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 2
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3264
	addi s1, s1, 7
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3328
	addi s1, s1, 7
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3456
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3456
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3136
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3200
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3392
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3328
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3008
	addi s1, s1, 1
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3456
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3264
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3456
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 2
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3456
	addi s1, s1, 11
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3264
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 3
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3008
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3392
	addi s1, s1, 7
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3328
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3200
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 3
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3456
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3264
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3392
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3008
	addi s1, s1, 3
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3200
	addi s1, s1, 8
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3392
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 3
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3200
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3200
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3136
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3200
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 8
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3008
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3200
	addi s1, s1, 7
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3136
	addi s1, s1, 8
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3136
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3456
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3264
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3200
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3008
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3136
	addi s1, s1, 8
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3136
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3264
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3264
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3008
	addi s1, s1, 1
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3136
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 7
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3008
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3328
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3456
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3392
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 3
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3008
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3008
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3200
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3200
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3392
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3008
	addi s1, s1, 1
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3200
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3264
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 2
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3008
	addi s1, s1, 7
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3008
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3328
	addi s1, s1, 8
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3328
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3328
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3328
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3200
	addi s1, s1, 4
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3392
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3136
	addi s1, s1, 3
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 3
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3456
	addi s1, s1, 8
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3328
	addi s1, s1, 6
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3008
	addi s1, s1, 2
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3136
	addi s1, s1, 8
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3200
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3136
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3264
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3072
	addi s1, s1, 11
	call {vg_brainpoolp512r1_sqmul_mod_n}
	lui s1, 3200
	addi s1, s1, 5
	call {vg_brainpoolp512r1_sqmul_mod_n}
	addi ra, s0, 2047
	ld ra, 897(ra)
	ret
	.p2align 6
	.option pop
