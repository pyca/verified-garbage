// The functions of `src/internal/vg_seed_modes_crypt_decrypt_16.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_modes_crypt_decrypt_16:
	.option push
	.option arch, +m, +c
	addi t0, s4, 48
	addi a5, t0, 0
	sd s0, 936(a5)
	sd s1, 944(a5)
	sd s2, 952(a5)
	sd s3, 960(a5)
	sd s4, 968(a5)
	sd s5, 976(a5)
	sd s6, 984(a5)
	sd s7, 992(a5)
	sd s8, 1000(a5)
	sd s9, 1008(a5)
	sd s10, 1016(a5)
	sd s11, 1024(a5)
	lui t0, 349525
	addiw t0, t0, 1365
	slli t0, t0, 32
	lui t1, 349525
	addiw t1, t1, 1365
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 832(a5)
	lui t0, 209715
	addiw t0, t0, 819
	slli t0, t0, 32
	lui t1, 209715
	addiw t1, t1, 819
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 840(a5)
	lui t0, 61681
	addiw t0, t0, -241
	slli t0, t0, 32
	lui t1, 61681
	addiw t1, t1, -241
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 848(a5)
	lui t0, 4080
	addiw t0, t0, 255
	slli t0, t0, 32
	lui t1, 4080
	addiw t1, t1, 255
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 856(a5)
	lui t0, 1044496
	addiw t0, t0, -256
	slli t0, t0, 32
	lui t1, 1044496
	addiw t1, t1, -256
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 864(a5)
	lui t0, 851917
	addiw t0, t0, -4
	slli t0, t0, 32
	lui t1, 851917
	addiw t1, t1, -4
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 872(a5)
	lui t0, 3892
	addiw t0, t0, -13
	slli t0, t0, 32
	lui t1, 3892
	addiw t1, t1, -13
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 880(a5)
	lui t0, 258048
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 258048
	addiw t1, t1, 0
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 888(a5)
	lui t0, 16
	addiw t0, t0, -817
	slli t0, t0, 32
	lui t1, 16
	addiw t1, t1, -817
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 896(a5)
	lui t0, 1035504
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 1035504
	addiw t1, t1, 0
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 904(a5)
	lui t0, 0
	addiw t0, t0, 63
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 63
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 912(a5)
	lui t0, 996351
	addiw t0, t0, 768
	slli t0, t0, 32
	lui t1, 996351
	addiw t1, t1, 768
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 920(a5)
	lui t0, 946878
	addiw t0, t0, 1835
	slli t0, t0, 32
	lui t1, 946878
	addiw t1, t1, 1835
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 928(a5)
	addi a3, a5, 832
	sd ra, 1040(a5)
	addi a1, s1, 0
	addi a2, s2, 0
	addi a6, s3, 0
	addi a0, a0, 120
	addi t2, zero, 16
	addi t3, a5, 1048
	addi t4, a5, 0
20:
	lbu t0, 0(t3)
	slli t0, t0, 24
	lbu t1, 1(t3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 2(t3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 3(t3)
	or t0, t0, t1
	sw t0, 576(t4)
	lbu t0, 4(t3)
	slli t0, t0, 24
	lbu t1, 5(t3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 6(t3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 7(t3)
	or t0, t0, t1
	sw t0, 640(t4)
	lbu t0, 8(t3)
	slli t0, t0, 24
	lbu t1, 9(t3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 10(t3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 11(t3)
	or t0, t0, t1
	sw t0, 704(t4)
	lbu t0, 12(t3)
	slli t0, t0, 24
	lbu t1, 13(t3)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 14(t3)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 15(t3)
	or t0, t0, t1
	sw t0, 768(t4)
	addi t3, t3, 16
	addi t4, t4, 4
	addi t2, t2, -1
	bnez t2, 20b
	addi a4, zero, -128
	call {vg_seed_rounds}
	addi a0, a0, 128
	addi t2, zero, 16
	addi t3, a5, 1048
	addi t4, a5, 0
21:
	lwu t0, 704(t4)
	srli t1, t0, 24
	sb t1, 0(t3)
	srli t1, t0, 16
	sb t1, 1(t3)
	srli t1, t0, 8
	sb t1, 2(t3)
	srli t1, t0, 0
	sb t1, 3(t3)
	lwu t0, 768(t4)
	srli t1, t0, 24
	sb t1, 4(t3)
	srli t1, t0, 16
	sb t1, 5(t3)
	srli t1, t0, 8
	sb t1, 6(t3)
	srli t1, t0, 0
	sb t1, 7(t3)
	lwu t0, 576(t4)
	srli t1, t0, 24
	sb t1, 8(t3)
	srli t1, t0, 16
	sb t1, 9(t3)
	srli t1, t0, 8
	sb t1, 10(t3)
	srli t1, t0, 0
	sb t1, 11(t3)
	lwu t0, 640(t4)
	srli t1, t0, 24
	sb t1, 12(t3)
	srli t1, t0, 16
	sb t1, 13(t3)
	srli t1, t0, 8
	sb t1, 14(t3)
	srli t1, t0, 0
	sb t1, 15(t3)
	addi t3, t3, 16
	addi t4, t4, 4
	addi t2, t2, -1
	bnez t2, 21b
	addi a0, a0, -120
	ld s0, 936(a5)
	ld s1, 944(a5)
	ld s2, 952(a5)
	ld s3, 960(a5)
	ld s4, 968(a5)
	ld s5, 976(a5)
	ld s6, 984(a5)
	ld s7, 992(a5)
	ld s8, 1000(a5)
	ld s9, 1008(a5)
	ld s10, 1016(a5)
	ld s11, 1024(a5)
	addi s1, a1, 0
	addi s2, a2, 0
	addi s3, a6, 0
	ld ra, 1040(a5)
	addi s4, a5, -48
	ret
	.p2align 6
	.option pop
