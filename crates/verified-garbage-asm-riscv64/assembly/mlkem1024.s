// The functions of `src/mlkem1024.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_check_ek:
	.option push
	.option arch, +m, +c
	addi a1, zero, 512
	addi a2, zero, 0
	lui a5, 1
	addi a5, a5, -768
20:
	lbu a3, 1(a0)
	slli a3, a3, 60
	srli a3, a3, 52
	lbu a4, 0(a0)
	add a3, a3, a4
	sub a4, a5, a3
	srli a4, a4, 63
	add a2, a2, a4
	lbu a3, 1(a0)
	srli a3, a3, 4
	lbu a4, 2(a0)
	slli a4, a4, 4
	add a3, a3, a4
	sub a4, a5, a3
	srli a4, a4, 63
	add a2, a2, a4
	addi a0, a0, 3
	addi a1, a1, -1
	bnez a1, 20b
	addi a3, zero, 0
	sub a3, a3, a2
	srli a3, a3, 63
	addi a0, zero, 1
	sub a0, a0, a3
	addi t0, zero, 0
	addiw a0, a0, 0
	addi a1, zero, 0
	addi a2, zero, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	addi a7, zero, 0
	addi t0, zero, 0
	addi t1, zero, 0
	addi t2, zero, 0
	addi t3, zero, 0
	addi t4, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	ret
	.p2align 6
	.option pop

vg_mlkem1024_encaps:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -32
	ld zero, 0(sp)
	addi t0, sp, 0
	sd ra, 0(t0)
	sd a4, 8(t0)
	call {vg_mlkem1024_encaps_body}
	addi t0, sp, 0
	sd a0, 16(t0)
	ld a0, 8(t0)
	lui a1, 9
	addi a1, a1, -512
	call {vg_zeroize}
	addi t0, sp, 0
	ld a0, 16(t0)
	ld ra, 0(t0)
	addi sp, sp, 32
	addi t0, zero, 0
	addi sp, sp, -1200
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 18
20:
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	addi t1, t1, 64
	addi t2, t2, -1
	bnez t2, 20b
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	addi sp, sp, 1200
	addiw a0, a0, 0
	addi a1, zero, 0
	addi a2, zero, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	addi a7, zero, 0
	addi t0, zero, 0
	addi t1, zero, 0
	addi t2, zero, 0
	addi t3, zero, 0
	addi t4, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop

vg_mlkem1024_encaps_h:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -32
	ld zero, 0(sp)
	addi t0, sp, 0
	sd ra, 0(t0)
	sd a5, 8(t0)
	call {vg_mlkem1024_encaps_h_body}
	addi t0, sp, 0
	sd a0, 16(t0)
	ld a0, 8(t0)
	lui a1, 9
	addi a1, a1, -512
	call {vg_zeroize}
	addi t0, sp, 0
	ld a0, 16(t0)
	ld ra, 0(t0)
	addi sp, sp, 32
	addi t0, zero, 0
	addi sp, sp, -1200
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 18
20:
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	addi t1, t1, 64
	addi t2, t2, -1
	bnez t2, 20b
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	addi sp, sp, 1200
	addiw a0, a0, 0
	addi a1, zero, 0
	addi a2, zero, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	addi a7, zero, 0
	addi t0, zero, 0
	addi t1, zero, 0
	addi t2, zero, 0
	addi t3, zero, 0
	addi t4, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop

vg_mlkem1024_keygen_matrix:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -32
	ld zero, 0(sp)
	addi t0, sp, 0
	sd ra, 0(t0)
	sd a3, 8(t0)
	call {vg_mlkem1024_keygen_body}
	addi t0, sp, 0
	sd a0, 16(t0)
	ld a0, 8(t0)
	lui a1, 9
	addi a1, a1, -512
	call {vg_zeroize}
	addi t0, sp, 0
	ld a0, 16(t0)
	ld ra, 0(t0)
	addi sp, sp, 32
	addi t0, zero, 0
	addi sp, sp, -1200
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 18
20:
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	addi t1, t1, 64
	addi t2, t2, -1
	bnez t2, 20b
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	addi sp, sp, 1200
	addiw a0, a0, 0
	addi a1, zero, 0
	addi a2, zero, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	addi a7, zero, 0
	addi t0, zero, 0
	addi t1, zero, 0
	addi t2, zero, 0
	addi t3, zero, 0
	addi t4, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop

vg_mlkem1024_decaps_matrix:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -32
	ld zero, 0(sp)
	addi t0, sp, 0
	sd ra, 0(t0)
	sd a3, 8(t0)
	call {vg_mlkem1024_decaps_body}
	addi t0, sp, 0
	sd a0, 16(t0)
	ld a0, 8(t0)
	lui a1, 9
	addi a1, a1, -512
	call {vg_zeroize}
	addi t0, sp, 0
	ld a0, 16(t0)
	ld ra, 0(t0)
	addi sp, sp, 32
	addi t0, zero, 0
	addi sp, sp, -1200
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 18
20:
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	addi t1, t1, 64
	addi t2, t2, -1
	bnez t2, 20b
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	addi sp, sp, 1200
	addiw a0, a0, 0
	addi a1, zero, 0
	addi a2, zero, 0
	addi a3, zero, 0
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	addi a7, zero, 0
	addi t0, zero, 0
	addi t1, zero, 0
	addi t2, zero, 0
	addi t3, zero, 0
	addi t4, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	ld s0, 0(sp)
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.p2align 6
	.option pop
