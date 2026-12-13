// The functions of `src/internal/vg_p521_inv_mod_p.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_inv_mod_p:
	.option push
	.option arch, +m, +c
	addi s0, s0, 2047
	sd ra, 1257(s0)
	addi s0, s0, -2047
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1329
	addi a2, zero, 1216
	addi a3, zero, 424
	call {vg_p521_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1905
	addi a2, zero, 2047
	addi a2, a2, 1329
	addi a3, zero, 2047
	addi a3, a3, 1329
	call {vg_p521_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1401
	addi a2, zero, 2047
	addi a2, a2, 1329
	addi a3, zero, 2047
	addi a3, a3, 1905
	call {vg_p521_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1473
	addi a2, zero, 2047
	addi a2, a2, 1401
	addi a3, zero, 2047
	addi a3, a3, 1905
	call {vg_p521_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1545
	addi a2, zero, 2047
	addi a2, a2, 1473
	addi a3, zero, 2047
	addi a3, a3, 1905
	call {vg_p521_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1617
	addi a2, zero, 2047
	addi a2, a2, 1545
	addi a3, zero, 2047
	addi a3, a3, 1905
	call {vg_p521_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1689
	addi a2, zero, 2047
	addi a2, a2, 1617
	addi a3, zero, 2047
	addi a3, a3, 1905
	call {vg_p521_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1761
	addi a2, zero, 2047
	addi a2, a2, 1689
	addi a3, zero, 2047
	addi a3, a3, 1905
	call {vg_p521_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 1833
	addi a2, zero, 2047
	addi a2, a2, 1761
	addi a3, zero, 2047
	addi a3, a3, 1905
	call {vg_p521_mul_mod_p}
	addi t0, s0, 2047
	ld t0, 1833(t0)
	addi s0, s0, 2047
	sd t0, 105(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 1841(t0)
	addi s0, s0, 2047
	sd t0, 113(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 1849(t0)
	addi s0, s0, 2047
	sd t0, 121(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 1857(t0)
	addi s0, s0, 2047
	sd t0, 129(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 1865(t0)
	addi s0, s0, 2047
	sd t0, 137(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 1873(t0)
	addi s0, s0, 2047
	sd t0, 145(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 1881(t0)
	addi s0, s0, 2047
	sd t0, 153(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 1889(t0)
	addi s0, s0, 2047
	sd t0, 161(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 1897(t0)
	addi s0, s0, 2047
	sd t0, 169(s0)
	addi s0, s0, -2047
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3880
	addi s1, s1, 4
	call {vg_p521_sqmul_mod_p}
	lui s1, 3592
	addi s1, s1, 3
	call {vg_p521_sqmul_mod_p}
	lui s1, 3376
	addi s1, s1, 2
	call {vg_p521_sqmul_mod_p}
	addi ra, s0, 2047
	ld ra, 1257(ra)
	ret
	.p2align 6
	.option pop
