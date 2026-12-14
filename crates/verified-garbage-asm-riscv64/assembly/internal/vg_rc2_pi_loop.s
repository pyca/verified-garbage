// The functions of `src/internal/vg_rc2_pi_loop.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rc2_pi_loop:
	.option push
	.option arch, +m, +c
	lbu t1, 0(a5)
20:
	add a5, a5, a1
	add t2, a5, a6
	lbu t2, 0(t2)
	bltu a6, a1, 21f
	add t0, t1, t2
	andi t0, t0, 255
	j 22f
21:
	xor t0, t1, t2
22:
	srli t3, t0, 3
	addi t2, zero, 1
	sll t3, t2, t3
	slli t2, t3, 63
	srai t2, t2, 63
	ld t1, 0(a4)
	and t1, t1, t2
	slli t2, t3, 62
	srai t2, t2, 63
	ld a7, 8(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 61
	srai t2, t2, 63
	ld a7, 16(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 60
	srai t2, t2, 63
	ld a7, 24(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 59
	srai t2, t2, 63
	ld a7, 32(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 58
	srai t2, t2, 63
	ld a7, 40(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 57
	srai t2, t2, 63
	ld a7, 48(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 56
	srai t2, t2, 63
	ld a7, 56(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 55
	srai t2, t2, 63
	ld a7, 64(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 54
	srai t2, t2, 63
	ld a7, 72(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 53
	srai t2, t2, 63
	ld a7, 80(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 52
	srai t2, t2, 63
	ld a7, 88(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 51
	srai t2, t2, 63
	ld a7, 96(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 50
	srai t2, t2, 63
	ld a7, 104(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 49
	srai t2, t2, 63
	ld a7, 112(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 48
	srai t2, t2, 63
	ld a7, 120(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 47
	srai t2, t2, 63
	ld a7, 128(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 46
	srai t2, t2, 63
	ld a7, 136(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 45
	srai t2, t2, 63
	ld a7, 144(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 44
	srai t2, t2, 63
	ld a7, 152(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 43
	srai t2, t2, 63
	ld a7, 160(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 42
	srai t2, t2, 63
	ld a7, 168(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 41
	srai t2, t2, 63
	ld a7, 176(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 40
	srai t2, t2, 63
	ld a7, 184(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 39
	srai t2, t2, 63
	ld a7, 192(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 38
	srai t2, t2, 63
	ld a7, 200(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 37
	srai t2, t2, 63
	ld a7, 208(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 36
	srai t2, t2, 63
	ld a7, 216(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 35
	srai t2, t2, 63
	ld a7, 224(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 34
	srai t2, t2, 63
	ld a7, 232(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 33
	srai t2, t2, 63
	ld a7, 240(a4)
	and a7, a7, t2
	or t1, t1, a7
	slli t2, t3, 32
	srai t2, t2, 63
	ld a7, 248(a4)
	and a7, a7, t2
	or t1, t1, a7
	andi t2, t0, 7
	slli t2, t2, 3
	srl t1, t1, t2
	slli t1, t1, 56
	srli t1, t1, 56
	sb t1, 0(a5)
	bne a5, a3, 20b
	ret
	.p2align 6
	.option pop
