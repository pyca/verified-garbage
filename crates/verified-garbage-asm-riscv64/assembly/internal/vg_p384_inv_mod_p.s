// The functions of `src/internal/vg_p384_inv_mod_p.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_inv_mod_p:
	.option push
	.option arch, +m, +c
	addi s0, s0, 2047
	sd ra, 177(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, -1
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 1
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1057(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 1
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1065(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 1
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1073(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1081(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1089(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1097(s0)
	addi s0, s0, -2047
	addi a0, s0, 0
	addi a1, zero, 2047
	addi a1, a1, 225
	addi a2, zero, 832
	addi a3, zero, 2047
	addi a3, a3, 1057
	call {vg_p384_mul_mod_p}
	addi ra, s0, 2047
	ld ra, 177(ra)
	addi s0, s0, 2047
	sd s7, 1121(s0)
	addi s0, s0, -2047
	addi s0, s0, 2047
	sd s8, 1129(s0)
	addi s0, s0, -2047
	addi s0, s0, 2047
	sd s9, 1137(s0)
	addi s0, s0, -2047
	addi s0, s0, 2047
	sd s10, 1145(s0)
	addi s0, s0, -2047
	addi s0, s0, 2047
	sd s11, 1153(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 1
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 737(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, -1
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 745(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -2
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 753(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 761(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 769(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 777(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 81
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -33
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 865(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, -49
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 873(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 144
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -50
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 881(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, -32
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 96
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 889(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 96
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -49
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 897(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, -48
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 48
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 905(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 993(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1001(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1009(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1017(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1025(s0)
	addi s0, s0, -2047
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	addi s0, s0, 2047
	sd t0, 1033(s0)
	addi s0, s0, -2047
	addi t3, zero, 0
	addi t4, s0, 2047
	ld t4, 225(t4)
	or t3, t3, t4
	addi t4, s0, 2047
	ld t4, 233(t4)
	or t3, t3, t4
	addi t4, s0, 2047
	ld t4, 241(t4)
	or t3, t3, t4
	addi t4, s0, 2047
	ld t4, 249(t4)
	or t3, t3, t4
	addi t4, s0, 2047
	ld t4, 257(t4)
	or t3, t3, t4
	addi t4, s0, 2047
	ld t4, 265(t4)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	addi t0, s0, 2047
	ld t0, 865(t0)
	addi t1, s0, 2047
	ld t1, 993(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s0, s0, 2047
	sd t0, 865(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 873(t0)
	addi t1, s0, 2047
	ld t1, 1001(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s0, s0, 2047
	sd t0, 873(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 881(t0)
	addi t1, s0, 2047
	ld t1, 1009(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s0, s0, 2047
	sd t0, 881(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 889(t0)
	addi t1, s0, 2047
	ld t1, 1017(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s0, s0, 2047
	sd t0, 889(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 897(t0)
	addi t1, s0, 2047
	ld t1, 1025(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s0, s0, 2047
	sd t0, 897(s0)
	addi s0, s0, -2047
	addi t0, s0, 2047
	ld t0, 905(t0)
	addi t1, s0, 2047
	ld t1, 1033(t1)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	addi s0, s0, 2047
	sd t0, 905(s0)
	addi s0, s0, -2047
	addi s11, s0, 2016
	addi s9, zero, 6
	addi s10, zero, 64
	addi s8, zero, 12
	sd ra, 208(s11)
	call {vg_rsa_inverse_divsteps}
	ld ra, 208(s11)
	addi s0, s11, -2016
	addi s7, s0, 2047
	ld s7, 1121(s7)
	addi s8, s0, 2047
	ld s8, 1129(s8)
	addi s9, s0, 2047
	ld s9, 1137(s9)
	addi s10, s0, 2047
	ld s10, 1145(s10)
	addi s11, s0, 2047
	ld s11, 1153(s11)
	addi s0, s0, 2047
	sd ra, 177(s0)
	addi s0, s0, -2047
	addi a0, s0, 0
	addi a1, zero, 1456
	addi a2, zero, 2047
	addi a2, a2, 609
	addi a3, zero, 2047
	addi a3, a3, 865
	call {vg_p384_mul_mod_p}
	addi ra, s0, 2047
	ld ra, 177(ra)
	ret
	.p2align 6
	.option pop
