// The functions of `src/internal/vg_brainpoolp384r1_inv_mod_n.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_inv_mod_n:
	.option push
	.option arch, +m, +c
	addi s0, s0, 2047
	sd ra, 177(s0)
	addi s0, s0, -2047
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 225
	addi a2, zero, 1024
	addi a3, zero, 1792
	call {vg_brainpoolp384r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 609
	addi a2, zero, 2047
	addi a2, a2, 225
	addi a3, zero, 2047
	addi a3, a3, 225
	call {vg_brainpoolp384r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 273
	addi a2, zero, 2047
	addi a2, a2, 225
	addi a3, zero, 2047
	addi a3, a3, 609
	call {vg_brainpoolp384r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 321
	addi a2, zero, 2047
	addi a2, a2, 273
	addi a3, zero, 2047
	addi a3, a3, 609
	call {vg_brainpoolp384r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 369
	addi a2, zero, 2047
	addi a2, a2, 321
	addi a3, zero, 2047
	addi a3, a3, 609
	call {vg_brainpoolp384r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 417
	addi a2, zero, 2047
	addi a2, a2, 369
	addi a3, zero, 2047
	addi a3, a3, 609
	call {vg_brainpoolp384r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 465
	addi a2, zero, 2047
	addi a2, a2, 417
	addi a3, zero, 2047
	addi a3, a3, 609
	call {vg_brainpoolp384r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 513
	addi a2, zero, 2047
	addi a2, a2, 465
	addi a3, zero, 2047
	addi a3, a3, 609
	call {vg_brainpoolp384r1_mul_mod_n}
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 561
	addi a2, zero, 2047
	addi a2, a2, 513
	addi a3, zero, 2047
	addi a3, a3, 609
	call {vg_brainpoolp384r1_mul_mod_n}
	addi t0, s0, 2047
	ld t0, 225(t0)
	sd t0, 1456(s0)
	addi t0, s0, 2047
	ld t0, 233(t0)
	sd t0, 1464(s0)
	addi t0, s0, 2047
	ld t0, 241(t0)
	sd t0, 1472(s0)
	addi t0, s0, 2047
	ld t0, 249(t0)
	sd t0, 1480(s0)
	addi t0, s0, 2047
	ld t0, 257(t0)
	sd t0, 1488(s0)
	addi t0, s0, 2047
	ld t0, 265(t0)
	sd t0, 1496(s0)
	lui s1, 2320
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2512
	addi s1, s1, 6
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2464
	addi s1, s1, 4
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2608
	addi s1, s1, 7
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2272
	addi s1, s1, 2
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2368
	addi s1, s1, 8
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2272
	addi s1, s1, 2
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2320
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2416
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2560
	addi s1, s1, 8
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2368
	addi s1, s1, 3
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2368
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2608
	addi s1, s1, 11
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2512
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2368
	addi s1, s1, 3
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2560
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2416
	addi s1, s1, 3
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2608
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2320
	addi s1, s1, 2
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2368
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2416
	addi s1, s1, 7
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2320
	addi s1, s1, 4
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2272
	addi s1, s1, 3
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2416
	addi s1, s1, 8
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2608
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2272
	addi s1, s1, 1
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2368
	addi s1, s1, 6
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2464
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2608
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2416
	addi s1, s1, 4
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2272
	addi s1, s1, 4
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2464
	addi s1, s1, 8
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2416
	addi s1, s1, 3
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2560
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2368
	addi s1, s1, 4
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2272
	addi s1, s1, 2
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2368
	addi s1, s1, 6
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2560
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2320
	addi s1, s1, 3
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2320
	addi s1, s1, 4
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2608
	addi s1, s1, 7
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2272
	addi s1, s1, 1
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2512
	addi s1, s1, 7
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2560
	addi s1, s1, 6
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2320
	addi s1, s1, 2
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2560
	addi s1, s1, 6
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2464
	addi s1, s1, 4
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2512
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2272
	addi s1, s1, 8
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2464
	addi s1, s1, 8
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2560
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2608
	addi s1, s1, 6
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2464
	addi s1, s1, 4
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2416
	addi s1, s1, 3
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2416
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2368
	addi s1, s1, 4
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2560
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2368
	addi s1, s1, 3
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2512
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2560
	addi s1, s1, 4
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2368
	addi s1, s1, 3
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2560
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2608
	addi s1, s1, 4
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2608
	addi s1, s1, 4
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2320
	addi s1, s1, 6
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2272
	addi s1, s1, 4
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2416
	addi s1, s1, 9
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2416
	addi s1, s1, 4
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2272
	addi s1, s1, 4
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2320
	addi s1, s1, 7
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2272
	addi s1, s1, 3
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2512
	addi s1, s1, 11
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2368
	addi s1, s1, 3
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2272
	addi s1, s1, 3
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2272
	addi s1, s1, 6
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2320
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2368
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2320
	addi s1, s1, 3
	call {vg_brainpoolp384r1_sqmul_mod_n}
	lui s1, 2320
	addi s1, s1, 5
	call {vg_brainpoolp384r1_sqmul_mod_n}
	addi ra, s0, 2047
	ld ra, 177(ra)
	ret
	.p2align 6
	.option pop
