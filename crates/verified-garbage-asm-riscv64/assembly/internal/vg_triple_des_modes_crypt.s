// The functions of `src/internal/vg_triple_des_modes_crypt.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_modes_crypt:
	.option push
	.option arch, +m, +c
	addi t0, s4, 48
	sd ra, 968(t0)
	sd a0, 1032(t0)
	sd s5, 976(t0)
	sd s6, 984(t0)
	sd s7, 992(t0)
	sd s8, 1000(t0)
	sd s9, 1008(t0)
	sd s10, 1016(t0)
	sd s11, 1024(t0)
	sd s0, 1040(t0)
	addi a4, t0, 0
	addi a1, s1, 0
	addi a2, s2, 0
	addi s11, s3, 0
	call {vg_triple_des_transpose}
	addi a3, a4, 512
	call {vg_triple_des_pass}
	call {vg_triple_des_pass}
	call {vg_triple_des_pass}
	call {vg_triple_des_transpose}
	addi s1, a1, 0
	addi s2, a2, 0
	addi s3, s11, 0
	addi s4, a4, -48
	ld ra, 968(a4)
	ld a0, 1032(a4)
	ld s5, 976(a4)
	ld s6, 984(a4)
	ld s7, 992(a4)
	ld s8, 1000(a4)
	ld s9, 1008(a4)
	ld s10, 1016(a4)
	ld s11, 1024(a4)
	ld s0, 1040(a4)
	ret
	.p2align 6
	.option pop
