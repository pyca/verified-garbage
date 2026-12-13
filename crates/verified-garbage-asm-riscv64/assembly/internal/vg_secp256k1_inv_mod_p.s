// The functions of `src/internal/vg_secp256k1_inv_mod_p.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_secp256k1_inv_mod_p:
	.option push
	.option arch, +m, +c
	sd ra, 1504(s0)
	addi a0, s0, 0
	addi a1, zero, 1536
	addi a2, zero, 576
	addi a3, zero, 224
	call {vg_secp256k1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1792
	addi a2, zero, 1536
	addi a3, zero, 1536
	call {vg_secp256k1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1568
	addi a2, zero, 1536
	addi a3, zero, 1792
	call {vg_secp256k1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1600
	addi a2, zero, 1568
	addi a3, zero, 1792
	call {vg_secp256k1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1632
	addi a2, zero, 1600
	addi a3, zero, 1792
	call {vg_secp256k1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1664
	addi a2, zero, 1632
	addi a3, zero, 1792
	call {vg_secp256k1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1696
	addi a2, zero, 1664
	addi a3, zero, 1792
	call {vg_secp256k1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1728
	addi a2, zero, 1696
	addi a3, zero, 1792
	call {vg_secp256k1_mul_mod_p}
	addi a0, s0, 0
	addi a1, zero, 1760
	addi a2, zero, 1728
	addi a3, zero, 1792
	call {vg_secp256k1_mul_mod_p}
	ld t0, 1760(s0)
	sd t0, 992(s0)
	ld t0, 1768(s0)
	sd t0, 1000(s0)
	ld t0, 1776(s0)
	sd t0, 1008(s0)
	ld t0, 1784(s0)
	sd t0, 1016(s0)
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1632
	addi s1, s1, 3
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 5
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1760
	addi s1, s1, 4
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1568
	addi s1, s1, 2
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1696
	addi s1, s1, 8
	call {vg_secp256k1_sqmul_mod_p}
	lui s1, 1536
	addi s1, s1, 2
	call {vg_secp256k1_sqmul_mod_p}
	ld ra, 1504(s0)
	ret
	.p2align 6
	.option pop
