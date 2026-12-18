// The functions of `src/internal/vg_slhdsa_shake_xmss_256s.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_xmss_256s:
	.option push
	.option arch, +m, +c
	sd s2, 128(a0)
	sd s3, 136(a0)
	sd s4, 144(a0)
	sd s5, 152(a0)
	sd ra, 160(a0)
	addi s2, a0, 0
	addi s3, a1, 0
	addi s4, a2, 0
	addi t4, zero, 0
	addi t3, zero, 15
	addi t1, s2, 0
	addi t6, s2, 0
	addi t5, s2, 32
20:
	lbu t0, 960(t1)
	srli t2, t0, 4
	and t0, t0, t3
	sb t2, 832(t6)
	sb t0, 833(t6)
	add t4, t4, t2
	add t4, t4, t0
	addi t1, t1, 1
	addi t6, t6, 2
	bne t1, t5, 20b
	addi t5, zero, 960
	sub t5, t5, t4
	srli t2, t5, 8
	and t2, t2, t3
	sb t2, 896(s2)
	srli t2, t5, 4
	and t2, t2, t3
	sb t2, 897(s2)
	and t2, t5, t3
	sb t2, 898(s2)
	addi s5, zero, 0
21:
	addi a0, s2, 0
	addi a1, s5, 0
	addi a2, s3, 0
	addi a3, s4, 0
	call {vg_slhdsa_shake_wots4_n32}
	addi s5, s5, 4
	addi t0, s5, -256
	bnez t0, 21b
	lui t2, 1
	addiw t2, t2, -1952
	add t2, s4, t2
	addi a5, zero, 0
	addi t0, t2, 256
22:
	addi t0, t0, -1
	sb a5, 0(t0)
	bne t0, t2, 22b
	addi t0, zero, 0
	sd t0, 472(s2)
	addi t0, zero, 0
	sd t0, 480(s2)
	addi t0, zero, 2
	sd t0, 488(s2)
	addi t0, zero, 0
	sd t0, 496(s2)
	addi a0, s2, 0
	lui a1, 3
	addiw a1, a1, 32
	add a1, s2, a1
	addi a2, zero, 256
	addi a3, zero, 0
	addi a4, t2, 0
	addi a5, s3, 0
	call {vg_slhdsa_shake_levels_n32}
	lui t2, 3
	addiw t2, t2, 32
	add t2, s2, t2
	ld t6, 0(t2)
	sd t6, 960(s2)
	ld t6, 8(t2)
	sd t6, 968(s2)
	ld t6, 16(t2)
	sd t6, 976(s2)
	ld t6, 24(t2)
	sd t6, 984(s2)
	ld s3, 136(s2)
	ld s4, 144(s2)
	ld s5, 152(s2)
	ld ra, 160(s2)
	ld s2, 128(s2)
	ret
	.p2align 6
	.option pop
