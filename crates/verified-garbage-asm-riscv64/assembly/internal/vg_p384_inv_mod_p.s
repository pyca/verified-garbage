// The functions of `src/internal/vg_p384_inv_mod_p.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_inv_mod_p:
	.option push
	.option arch, +m, +c
	addi s5, s5, 2047
	sd ra, 177(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, -1
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 1
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 249(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 1
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 257(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 1
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 265(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 273(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 281(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 289(s5)
	addi s5, s5, -2047
	addi a0, s5, 0
	addi a1, zero, 2047
	addi a1, a1, 185
	addi a2, zero, 832
	addi a3, zero, 2047
	addi a3, a3, 249
	call {vg_p384_mul_mod_p}
	addi ra, s5, 2047
	ld ra, 177(ra)
	addi a0, s7, 0
	addi a1, s8, 0
	addi a2, s9, 0
	addi a3, s10, 0
	addi a6, s11, 0
	lui t0, 0
	addiw t0, t0, 1
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 697(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, -1
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 705(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -2
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 713(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 721(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 729(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 737(s5)
	addi s5, s5, -2047
	addi s11, s5, 1976
	addi s9, zero, 6
	addi s10, zero, 64
	addi s8, zero, 12
	sd ra, 248(s11)
	call {vg_rsa_inverse_divsteps}
	ld ra, 248(s11)
	addi s5, s11, -1976
	addi s7, a0, 0
	addi s8, a1, 0
	addi s9, a2, 0
	addi s10, a3, 0
	addi s11, a6, 0
	lui t0, 0
	addiw t0, t0, 81
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -33
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 249(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, -49
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 257(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 144
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -50
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 265(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, -32
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 96
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 273(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 96
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -49
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 281(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, -48
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 48
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 289(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 313(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 321(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 329(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 337(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 345(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s5, s5, 2047
	sd t0, 353(s5)
	addi s5, s5, -2047
	addi t3, zero, 0
	addi t4, s5, 2047
	ld t4, 185(t4)
	or t3, t3, t4
	addi t4, s5, 2047
	ld t4, 193(t4)
	or t3, t3, t4
	addi t4, s5, 2047
	ld t4, 201(t4)
	or t3, t3, t4
	addi t4, s5, 2047
	ld t4, 209(t4)
	or t3, t3, t4
	addi t4, s5, 2047
	ld t4, 217(t4)
	or t3, t3, t4
	addi t4, s5, 2047
	ld t4, 225(t4)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	addi t0, s5, 2047
	ld t0, 249(t0)
	addi t1, s5, 2047
	ld t1, 313(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s5, s5, 2047
	sd t0, 249(s5)
	addi s5, s5, -2047
	addi t0, s5, 2047
	ld t0, 257(t0)
	addi t1, s5, 2047
	ld t1, 321(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s5, s5, 2047
	sd t0, 257(s5)
	addi s5, s5, -2047
	addi t0, s5, 2047
	ld t0, 265(t0)
	addi t1, s5, 2047
	ld t1, 329(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s5, s5, 2047
	sd t0, 265(s5)
	addi s5, s5, -2047
	addi t0, s5, 2047
	ld t0, 273(t0)
	addi t1, s5, 2047
	ld t1, 337(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s5, s5, 2047
	sd t0, 273(s5)
	addi s5, s5, -2047
	addi t0, s5, 2047
	ld t0, 281(t0)
	addi t1, s5, 2047
	ld t1, 345(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s5, s5, 2047
	sd t0, 281(s5)
	addi s5, s5, -2047
	addi t0, s5, 2047
	ld t0, 289(t0)
	addi t1, s5, 2047
	ld t1, 353(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s5, s5, 2047
	sd t0, 289(s5)
	addi s5, s5, -2047
	addi s5, s5, 2047
	sd ra, 177(s5)
	addi s5, s5, -2047
	addi a0, s5, 0
	addi a1, zero, 1456
	addi a2, zero, 2047
	addi a2, a2, 569
	addi a3, zero, 2047
	addi a3, a3, 249
	call {vg_p384_mul_mod_p}
	addi ra, s5, 2047
	ld ra, 177(ra)
	ret
	.p2align 6
	.option pop
