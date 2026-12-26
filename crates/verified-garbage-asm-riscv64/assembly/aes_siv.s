// The functions of `src/aes_siv.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_siv_init:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -2032
	addi sp, sp, -528
	ld zero, 0(sp)
	addi a3, sp, 0
	addi t0, a3, 2047
	addi t0, t0, 136
	andi t0, t0, -8
	sd ra, 0(t0)
	sd s1, 8(t0)
	sd s2, 16(t0)
	sd s3, 24(t0)
	sd s4, 32(t0)
	addi s1, a0, 0
	srli s2, a1, 1
	addi s3, a2, 0
	addi s4, a3, 0
	addi a1, s2, 0
	call {vg_aes_expand_key_scratch}
	addi a0, s3, 0
	srli a1, s2, 2
	addi a1, a1, 6
	addi a2, s3, 240
	addi a3, s4, 0
	call {vg_cmac_aes_subkeys}
	add a0, s1, s2
	addi a1, s2, 0
	addi a2, s3, 272
	addi a3, s4, 0
	call {vg_aes_expand_key_scratch}
	addi t0, s4, 2047
	addi t0, t0, 136
	andi t0, t0, -8
	ld ra, 0(t0)
	ld s1, 8(t0)
	ld s2, 16(t0)
	ld s3, 24(t0)
	ld s4, 32(t0)
	addi sp, sp, 528
	addi sp, sp, 2032
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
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
	addi sp, sp, -512
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 8
21:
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
	bnez t2, 21b
	addi sp, sp, 512
	addi sp, sp, 16
	addi sp, sp, 2032
	addi a0, zero, 0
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

vg_aes_siv_encrypt:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -2032
	addi sp, sp, -544
	ld zero, 0(sp)
	addi a7, sp, 0
	sd s2, 136(a7)
	sd s3, 144(a7)
	sd s4, 152(a7)
	sd s5, 160(a7)
	sd s6, 168(a7)
	sd s7, 176(a7)
	sd s8, 184(a7)
	sd s9, 192(a7)
	sd s10, 200(a7)
	sd s11, 208(a7)
	sd s1, 128(a7)
	sd ra, 224(a7)
	addi s1, a7, 0
	addi s2, a0, 0
	addi s3, a1, 0
	addi s4, a2, 0
	addi s5, a3, 0
	addi s9, a4, 0
	addi s10, a5, 0
	addi s11, a6, 0
	addi t0, zero, 0
	sd t0, 16(s1)
	sd t0, 24(s1)
	addi t0, zero, 0
	sd t0, 256(s1)
	sd t0, 264(s1)
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s1, 256
	addi a5, s1, 384
	addi a3, s1, 16
	addi a4, zero, 16
	call {vg_cmac_aes_finalize}
	beqz s5, 20f
21:
	lbu s6, 0(s4)
	lbu t0, 1(s4)
	slli t0, t0, 8
	or s6, s6, t0
	lbu t0, 2(s4)
	slli t0, t0, 16
	or s6, s6, t0
	lbu t0, 3(s4)
	slli t0, t0, 24
	or s6, s6, t0
	lbu t1, 4(s4)
	lbu t0, 5(s4)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 6(s4)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 7(s4)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s6, s6, t1
	lbu s7, 8(s4)
	lbu t0, 9(s4)
	slli t0, t0, 8
	or s7, s7, t0
	lbu t0, 10(s4)
	slli t0, t0, 16
	or s7, s7, t0
	lbu t0, 11(s4)
	slli t0, t0, 24
	or s7, s7, t0
	lbu t1, 12(s4)
	lbu t0, 13(s4)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 14(s4)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 15(s4)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s7, s7, t1
	addi t0, zero, 0
	sd t0, 240(s1)
	sd t0, 248(s1)
	addi s8, zero, 0
	beqz s7, 22f
	addi s8, s7, -1
	srli s8, s8, 4
	slli s8, s8, 4
22:
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s1, 240
	addi a5, s1, 384
	addi a3, s6, 0
	srli a4, s8, 4
	call {vg_cmac_aes_update}
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s1, 240
	addi a5, s1, 384
	add a3, s6, s8
	sub a4, s7, s8
	call {vg_cmac_aes_finalize}
	lbu t1, 256(s1)
	srli t2, t1, 7
	addi t2, t2, -1
	andi t2, t2, 135
	xori t2, t2, 135
	lbu t3, 257(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 256(s1)
	addi t1, t3, 0
	lbu t3, 258(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 257(s1)
	addi t1, t3, 0
	lbu t3, 259(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 258(s1)
	addi t1, t3, 0
	lbu t3, 260(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 259(s1)
	addi t1, t3, 0
	lbu t3, 261(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 260(s1)
	addi t1, t3, 0
	lbu t3, 262(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 261(s1)
	addi t1, t3, 0
	lbu t3, 263(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 262(s1)
	addi t1, t3, 0
	lbu t3, 264(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 263(s1)
	addi t1, t3, 0
	lbu t3, 265(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 264(s1)
	addi t1, t3, 0
	lbu t3, 266(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 265(s1)
	addi t1, t3, 0
	lbu t3, 267(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 266(s1)
	addi t1, t3, 0
	lbu t3, 268(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 267(s1)
	addi t1, t3, 0
	lbu t3, 269(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 268(s1)
	addi t1, t3, 0
	lbu t3, 270(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 269(s1)
	addi t1, t3, 0
	lbu t3, 271(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 270(s1)
	addi t1, t3, 0
	slli t1, t1, 1
	xor t1, t1, t2
	sb t1, 271(s1)
	ld t0, 256(s1)
	ld t1, 240(s1)
	xor t0, t0, t1
	sd t0, 256(s1)
	ld t0, 264(s1)
	ld t1, 248(s1)
	xor t0, t0, t1
	sd t0, 264(s1)
	addi s4, s4, 16
	addi s5, s5, -1
	bnez s5, 21b
20:
	addi s6, s9, 0
	addi s7, s10, 0
	srli t0, s7, 4
	beqz t0, 23f
	addi t0, s7, -1
	srli t0, t0, 4
	addi s8, zero, 0
	beqz t0, 25f
	addi t0, t0, -1
	slli s8, t0, 4
25:
	add a0, s6, s8
	addi a1, s1, 32
	sub a2, s7, s8
26:
	lbu t0, 0(a0)
	sb t0, 0(a1)
	addi a0, a0, 1
	addi a1, a1, 1
	addi a2, a2, -1
	bnez a2, 26b
	addi a0, s1, 256
	sub a1, s7, s8
	add a1, s1, a1
	addi a1, a1, 16
	addi a2, zero, 16
27:
	lbu t0, 0(a0)
	lbu t1, 0(a1)
	xor t0, t0, t1
	sb t0, 0(a1)
	addi a0, a0, 1
	addi a1, a1, 1
	addi a2, a2, -1
	bnez a2, 27b
	addi t0, zero, 0
	sd t0, 0(s1)
	sd t0, 8(s1)
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s1, 0
	addi a5, s1, 384
	addi a3, s6, 0
	srli a4, s8, 4
	call {vg_cmac_aes_update}
	addi t0, s7, -1
	srli t0, t0, 4
	addi s5, zero, 0
	beqz t0, 28f
	addi s5, zero, 1
28:
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s1, 0
	addi a5, s1, 384
	addi a3, s1, 32
	addi a4, s5, 0
	call {vg_cmac_aes_update}
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s1, 0
	addi a5, s1, 384
	addi a3, s1, 32
	slli t0, s5, 4
	add a3, a3, t0
	sub a4, s7, s8
	sub a4, a4, t0
	call {vg_cmac_aes_finalize}
	j 24f
23:
	addi t0, zero, 0
	sd t0, 32(s1)
	sd t0, 40(s1)
	beqz s7, 29f
	addi a0, s6, 0
	addi a1, s1, 32
	addi a2, s7, 0
210:
	lbu t0, 0(a0)
	sb t0, 0(a1)
	addi a0, a0, 1
	addi a1, a1, 1
	addi a2, a2, -1
	bnez a2, 210b
29:
	add t0, s1, s7
	addi t1, zero, 128
	sb t1, 32(t0)
	lbu t1, 256(s1)
	srli t2, t1, 7
	addi t2, t2, -1
	andi t2, t2, 135
	xori t2, t2, 135
	lbu t3, 257(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 272(s1)
	addi t1, t3, 0
	lbu t3, 258(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 273(s1)
	addi t1, t3, 0
	lbu t3, 259(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 274(s1)
	addi t1, t3, 0
	lbu t3, 260(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 275(s1)
	addi t1, t3, 0
	lbu t3, 261(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 276(s1)
	addi t1, t3, 0
	lbu t3, 262(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 277(s1)
	addi t1, t3, 0
	lbu t3, 263(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 278(s1)
	addi t1, t3, 0
	lbu t3, 264(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 279(s1)
	addi t1, t3, 0
	lbu t3, 265(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 280(s1)
	addi t1, t3, 0
	lbu t3, 266(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 281(s1)
	addi t1, t3, 0
	lbu t3, 267(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 282(s1)
	addi t1, t3, 0
	lbu t3, 268(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 283(s1)
	addi t1, t3, 0
	lbu t3, 269(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 284(s1)
	addi t1, t3, 0
	lbu t3, 270(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 285(s1)
	addi t1, t3, 0
	lbu t3, 271(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 286(s1)
	addi t1, t3, 0
	slli t1, t1, 1
	xor t1, t1, t2
	sb t1, 287(s1)
	ld t0, 32(s1)
	ld t1, 272(s1)
	xor t0, t0, t1
	sd t0, 32(s1)
	ld t0, 40(s1)
	ld t1, 280(s1)
	xor t0, t0, t1
	sd t0, 40(s1)
	addi t0, zero, 0
	sd t0, 0(s1)
	sd t0, 8(s1)
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s1, 0
	addi a5, s1, 384
	addi a3, s1, 32
	addi a4, zero, 16
	call {vg_cmac_aes_finalize}
24:
	ld t0, 0(s1)
	sd t0, 64(s1)
	ld t0, 8(s1)
	addi t1, zero, 128
	slli t2, t1, 32
	or t1, t1, t2
	or t0, t0, t1
	xor t0, t0, t1
	sd t0, 72(s1)
	addi s6, s9, 0
	addi s7, s10, 0
	ld t0, 64(s1)
	sd t0, 96(s1)
	ld t0, 72(s1)
	sd t0, 104(s1)
	srli a4, s7, 4
	slli a4, a4, 33
	srli a4, a4, 33
	addi a0, s2, 272
	addi a1, s3, 0
	addi a2, s1, 96
	addi a5, s1, 384
	addi a3, s6, 0
	call {vg_aes_ctr32}
	srli t0, s7, 4
	slli t0, t0, 33
	srli t0, t0, 33
	lbu t1, 72(s1)
	slli t1, t1, 8
	lbu t2, 73(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 74(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 75(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 76(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 77(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 78(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 79(s1)
	or t1, t1, t2
	add t1, t1, t0
	srli t2, t1, 56
	sb t2, 72(s1)
	srli t2, t1, 48
	sb t2, 73(s1)
	srli t2, t1, 40
	sb t2, 74(s1)
	srli t2, t1, 32
	sb t2, 75(s1)
	srli t2, t1, 24
	sb t2, 76(s1)
	srli t2, t1, 16
	sb t2, 77(s1)
	srli t2, t1, 8
	sb t2, 78(s1)
	srli t2, t1, 0
	sb t2, 79(s1)
	slli t0, t0, 4
	add s6, s6, t0
	sub s7, s7, t0
	beqz s7, 211f
212:
	addi t0, zero, 0
	sd t0, 80(s1)
	sd t0, 88(s1)
	ld t0, 64(s1)
	sd t0, 96(s1)
	ld t0, 72(s1)
	sd t0, 104(s1)
	addi a0, s2, 272
	addi a1, s3, 0
	addi a2, s1, 96
	addi a5, s1, 384
	addi a3, s1, 80
	addi a4, zero, 1
	call {vg_aes_ctr32}
	srli t1, s7, 4
	addi a2, s7, 0
	addi a0, s1, 80
	addi a1, s6, 0
	beqz t1, 213f
	addi a2, zero, 16
213:
214:
	lbu t0, 0(a0)
	lbu t1, 0(a1)
	xor t0, t0, t1
	sb t0, 0(a1)
	addi a0, a0, 1
	addi a1, a1, 1
	addi a2, a2, -1
	bnez a2, 214b
	lbu t1, 72(s1)
	slli t1, t1, 8
	lbu t2, 73(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 74(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 75(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 76(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 77(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 78(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 79(s1)
	or t1, t1, t2
	addi t1, t1, 1
	srli t2, t1, 56
	sb t2, 72(s1)
	srli t2, t1, 48
	sb t2, 73(s1)
	srli t2, t1, 40
	sb t2, 74(s1)
	srli t2, t1, 32
	sb t2, 75(s1)
	srli t2, t1, 24
	sb t2, 76(s1)
	srli t2, t1, 16
	sb t2, 77(s1)
	srli t2, t1, 8
	sb t2, 78(s1)
	srli t2, t1, 0
	sb t2, 79(s1)
	addi s6, s6, 16
	srli t0, s7, 4
	beqz t0, 215f
	addi s7, s7, -16
	j 216f
215:
	addi s7, zero, 0
216:
	bnez s7, 212b
211:
	lbu t0, 0(s1)
	sb t0, 0(s11)
	lbu t0, 1(s1)
	sb t0, 1(s11)
	lbu t0, 2(s1)
	sb t0, 2(s11)
	lbu t0, 3(s1)
	sb t0, 3(s11)
	lbu t0, 4(s1)
	sb t0, 4(s11)
	lbu t0, 5(s1)
	sb t0, 5(s11)
	lbu t0, 6(s1)
	sb t0, 6(s11)
	lbu t0, 7(s1)
	sb t0, 7(s11)
	lbu t0, 8(s1)
	sb t0, 8(s11)
	lbu t0, 9(s1)
	sb t0, 9(s11)
	lbu t0, 10(s1)
	sb t0, 10(s11)
	lbu t0, 11(s1)
	sb t0, 11(s11)
	lbu t0, 12(s1)
	sb t0, 12(s11)
	lbu t0, 13(s1)
	sb t0, 13(s11)
	lbu t0, 14(s1)
	sb t0, 14(s11)
	lbu t0, 15(s1)
	sb t0, 15(s11)
	ld ra, 224(s1)
	ld s2, 136(s1)
	ld s3, 144(s1)
	ld s4, 152(s1)
	ld s5, 160(s1)
	ld s6, 168(s1)
	ld s7, 176(s1)
	ld s8, 184(s1)
	ld s9, 192(s1)
	ld s10, 200(s1)
	ld s11, 208(s1)
	ld s1, 128(s1)
	addi sp, sp, 544
	addi sp, sp, 2032
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
217:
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
	bnez t2, 217b
	addi sp, sp, -528
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 8
218:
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
	bnez t2, 218b
	sd t0, 0(t1)
	sd t0, 8(t1)
	addi sp, sp, 528
	addi sp, sp, 16
	addi sp, sp, 2032
	addi a0, zero, 0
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

vg_aes_siv_decrypt:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -2032
	addi sp, sp, -544
	ld zero, 0(sp)
	addi a7, sp, 0
	sd s2, 136(a7)
	sd s3, 144(a7)
	sd s4, 152(a7)
	sd s5, 160(a7)
	sd s6, 168(a7)
	sd s7, 176(a7)
	sd s8, 184(a7)
	sd s9, 192(a7)
	sd s10, 200(a7)
	sd s11, 208(a7)
	sd s1, 128(a7)
	sd ra, 224(a7)
	addi s1, a7, 0
	addi s2, a0, 0
	addi s3, a1, 0
	addi s4, a2, 0
	addi s5, a3, 0
	addi s9, a4, 0
	addi s10, a5, 0
	addi s11, a6, 0
	addi t0, zero, 0
	sd t0, 16(s1)
	sd t0, 24(s1)
	addi t0, zero, 0
	sd t0, 256(s1)
	sd t0, 264(s1)
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s1, 256
	addi a5, s1, 384
	addi a3, s1, 16
	addi a4, zero, 16
	call {vg_cmac_aes_finalize}
	beqz s5, 20f
21:
	lbu s6, 0(s4)
	lbu t0, 1(s4)
	slli t0, t0, 8
	or s6, s6, t0
	lbu t0, 2(s4)
	slli t0, t0, 16
	or s6, s6, t0
	lbu t0, 3(s4)
	slli t0, t0, 24
	or s6, s6, t0
	lbu t1, 4(s4)
	lbu t0, 5(s4)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 6(s4)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 7(s4)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s6, s6, t1
	lbu s7, 8(s4)
	lbu t0, 9(s4)
	slli t0, t0, 8
	or s7, s7, t0
	lbu t0, 10(s4)
	slli t0, t0, 16
	or s7, s7, t0
	lbu t0, 11(s4)
	slli t0, t0, 24
	or s7, s7, t0
	lbu t1, 12(s4)
	lbu t0, 13(s4)
	slli t0, t0, 8
	or t1, t1, t0
	lbu t0, 14(s4)
	slli t0, t0, 16
	or t1, t1, t0
	lbu t0, 15(s4)
	slli t0, t0, 24
	or t1, t1, t0
	slli t1, t1, 32
	or s7, s7, t1
	addi t0, zero, 0
	sd t0, 240(s1)
	sd t0, 248(s1)
	addi s8, zero, 0
	beqz s7, 22f
	addi s8, s7, -1
	srli s8, s8, 4
	slli s8, s8, 4
22:
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s1, 240
	addi a5, s1, 384
	addi a3, s6, 0
	srli a4, s8, 4
	call {vg_cmac_aes_update}
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s1, 240
	addi a5, s1, 384
	add a3, s6, s8
	sub a4, s7, s8
	call {vg_cmac_aes_finalize}
	lbu t1, 256(s1)
	srli t2, t1, 7
	addi t2, t2, -1
	andi t2, t2, 135
	xori t2, t2, 135
	lbu t3, 257(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 256(s1)
	addi t1, t3, 0
	lbu t3, 258(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 257(s1)
	addi t1, t3, 0
	lbu t3, 259(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 258(s1)
	addi t1, t3, 0
	lbu t3, 260(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 259(s1)
	addi t1, t3, 0
	lbu t3, 261(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 260(s1)
	addi t1, t3, 0
	lbu t3, 262(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 261(s1)
	addi t1, t3, 0
	lbu t3, 263(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 262(s1)
	addi t1, t3, 0
	lbu t3, 264(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 263(s1)
	addi t1, t3, 0
	lbu t3, 265(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 264(s1)
	addi t1, t3, 0
	lbu t3, 266(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 265(s1)
	addi t1, t3, 0
	lbu t3, 267(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 266(s1)
	addi t1, t3, 0
	lbu t3, 268(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 267(s1)
	addi t1, t3, 0
	lbu t3, 269(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 268(s1)
	addi t1, t3, 0
	lbu t3, 270(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 269(s1)
	addi t1, t3, 0
	lbu t3, 271(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 270(s1)
	addi t1, t3, 0
	slli t1, t1, 1
	xor t1, t1, t2
	sb t1, 271(s1)
	ld t0, 256(s1)
	ld t1, 240(s1)
	xor t0, t0, t1
	sd t0, 256(s1)
	ld t0, 264(s1)
	ld t1, 248(s1)
	xor t0, t0, t1
	sd t0, 264(s1)
	addi s4, s4, 16
	addi s5, s5, -1
	bnez s5, 21b
20:
	addi s6, s9, 0
	addi s7, s10, 0
	lbu t0, 0(s11)
	sb t0, 0(s1)
	lbu t0, 1(s11)
	sb t0, 1(s1)
	lbu t0, 2(s11)
	sb t0, 2(s1)
	lbu t0, 3(s11)
	sb t0, 3(s1)
	lbu t0, 4(s11)
	sb t0, 4(s1)
	lbu t0, 5(s11)
	sb t0, 5(s1)
	lbu t0, 6(s11)
	sb t0, 6(s1)
	lbu t0, 7(s11)
	sb t0, 7(s1)
	lbu t0, 8(s11)
	sb t0, 8(s1)
	lbu t0, 9(s11)
	sb t0, 9(s1)
	lbu t0, 10(s11)
	sb t0, 10(s1)
	lbu t0, 11(s11)
	sb t0, 11(s1)
	lbu t0, 12(s11)
	sb t0, 12(s1)
	lbu t0, 13(s11)
	sb t0, 13(s1)
	lbu t0, 14(s11)
	sb t0, 14(s1)
	lbu t0, 15(s11)
	sb t0, 15(s1)
	ld t0, 0(s1)
	sd t0, 64(s1)
	ld t0, 8(s1)
	addi t1, zero, 128
	slli t2, t1, 32
	or t1, t1, t2
	or t0, t0, t1
	xor t0, t0, t1
	sd t0, 72(s1)
	addi s6, s9, 0
	addi s7, s10, 0
	ld t0, 64(s1)
	sd t0, 96(s1)
	ld t0, 72(s1)
	sd t0, 104(s1)
	srli a4, s7, 4
	slli a4, a4, 33
	srli a4, a4, 33
	addi a0, s2, 272
	addi a1, s3, 0
	addi a2, s1, 96
	addi a5, s1, 384
	addi a3, s6, 0
	call {vg_aes_ctr32}
	srli t0, s7, 4
	slli t0, t0, 33
	srli t0, t0, 33
	lbu t1, 72(s1)
	slli t1, t1, 8
	lbu t2, 73(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 74(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 75(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 76(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 77(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 78(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 79(s1)
	or t1, t1, t2
	add t1, t1, t0
	srli t2, t1, 56
	sb t2, 72(s1)
	srli t2, t1, 48
	sb t2, 73(s1)
	srli t2, t1, 40
	sb t2, 74(s1)
	srli t2, t1, 32
	sb t2, 75(s1)
	srli t2, t1, 24
	sb t2, 76(s1)
	srli t2, t1, 16
	sb t2, 77(s1)
	srli t2, t1, 8
	sb t2, 78(s1)
	srli t2, t1, 0
	sb t2, 79(s1)
	slli t0, t0, 4
	add s6, s6, t0
	sub s7, s7, t0
	beqz s7, 23f
24:
	addi t0, zero, 0
	sd t0, 80(s1)
	sd t0, 88(s1)
	ld t0, 64(s1)
	sd t0, 96(s1)
	ld t0, 72(s1)
	sd t0, 104(s1)
	addi a0, s2, 272
	addi a1, s3, 0
	addi a2, s1, 96
	addi a5, s1, 384
	addi a3, s1, 80
	addi a4, zero, 1
	call {vg_aes_ctr32}
	srli t1, s7, 4
	addi a2, s7, 0
	addi a0, s1, 80
	addi a1, s6, 0
	beqz t1, 25f
	addi a2, zero, 16
25:
26:
	lbu t0, 0(a0)
	lbu t1, 0(a1)
	xor t0, t0, t1
	sb t0, 0(a1)
	addi a0, a0, 1
	addi a1, a1, 1
	addi a2, a2, -1
	bnez a2, 26b
	lbu t1, 72(s1)
	slli t1, t1, 8
	lbu t2, 73(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 74(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 75(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 76(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 77(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 78(s1)
	or t1, t1, t2
	slli t1, t1, 8
	lbu t2, 79(s1)
	or t1, t1, t2
	addi t1, t1, 1
	srli t2, t1, 56
	sb t2, 72(s1)
	srli t2, t1, 48
	sb t2, 73(s1)
	srli t2, t1, 40
	sb t2, 74(s1)
	srli t2, t1, 32
	sb t2, 75(s1)
	srli t2, t1, 24
	sb t2, 76(s1)
	srli t2, t1, 16
	sb t2, 77(s1)
	srli t2, t1, 8
	sb t2, 78(s1)
	srli t2, t1, 0
	sb t2, 79(s1)
	addi s6, s6, 16
	srli t0, s7, 4
	beqz t0, 27f
	addi s7, s7, -16
	j 28f
27:
	addi s7, zero, 0
28:
	bnez s7, 24b
23:
	addi s6, s9, 0
	addi s7, s10, 0
	srli t0, s7, 4
	beqz t0, 29f
	addi t0, s7, -1
	srli t0, t0, 4
	addi s8, zero, 0
	beqz t0, 211f
	addi t0, t0, -1
	slli s8, t0, 4
211:
	add a0, s6, s8
	addi a1, s1, 32
	sub a2, s7, s8
212:
	lbu t0, 0(a0)
	sb t0, 0(a1)
	addi a0, a0, 1
	addi a1, a1, 1
	addi a2, a2, -1
	bnez a2, 212b
	addi a0, s1, 256
	sub a1, s7, s8
	add a1, s1, a1
	addi a1, a1, 16
	addi a2, zero, 16
213:
	lbu t0, 0(a0)
	lbu t1, 0(a1)
	xor t0, t0, t1
	sb t0, 0(a1)
	addi a0, a0, 1
	addi a1, a1, 1
	addi a2, a2, -1
	bnez a2, 213b
	addi t0, zero, 0
	sd t0, 112(s1)
	sd t0, 120(s1)
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s1, 112
	addi a5, s1, 384
	addi a3, s6, 0
	srli a4, s8, 4
	call {vg_cmac_aes_update}
	addi t0, s7, -1
	srli t0, t0, 4
	addi s5, zero, 0
	beqz t0, 214f
	addi s5, zero, 1
214:
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s1, 112
	addi a5, s1, 384
	addi a3, s1, 32
	addi a4, s5, 0
	call {vg_cmac_aes_update}
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s1, 112
	addi a5, s1, 384
	addi a3, s1, 32
	slli t0, s5, 4
	add a3, a3, t0
	sub a4, s7, s8
	sub a4, a4, t0
	call {vg_cmac_aes_finalize}
	j 210f
29:
	addi t0, zero, 0
	sd t0, 32(s1)
	sd t0, 40(s1)
	beqz s7, 215f
	addi a0, s6, 0
	addi a1, s1, 32
	addi a2, s7, 0
216:
	lbu t0, 0(a0)
	sb t0, 0(a1)
	addi a0, a0, 1
	addi a1, a1, 1
	addi a2, a2, -1
	bnez a2, 216b
215:
	add t0, s1, s7
	addi t1, zero, 128
	sb t1, 32(t0)
	lbu t1, 256(s1)
	srli t2, t1, 7
	addi t2, t2, -1
	andi t2, t2, 135
	xori t2, t2, 135
	lbu t3, 257(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 272(s1)
	addi t1, t3, 0
	lbu t3, 258(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 273(s1)
	addi t1, t3, 0
	lbu t3, 259(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 274(s1)
	addi t1, t3, 0
	lbu t3, 260(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 275(s1)
	addi t1, t3, 0
	lbu t3, 261(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 276(s1)
	addi t1, t3, 0
	lbu t3, 262(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 277(s1)
	addi t1, t3, 0
	lbu t3, 263(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 278(s1)
	addi t1, t3, 0
	lbu t3, 264(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 279(s1)
	addi t1, t3, 0
	lbu t3, 265(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 280(s1)
	addi t1, t3, 0
	lbu t3, 266(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 281(s1)
	addi t1, t3, 0
	lbu t3, 267(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 282(s1)
	addi t1, t3, 0
	lbu t3, 268(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 283(s1)
	addi t1, t3, 0
	lbu t3, 269(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 284(s1)
	addi t1, t3, 0
	lbu t3, 270(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 285(s1)
	addi t1, t3, 0
	lbu t3, 271(s1)
	slli t1, t1, 1
	srli t4, t3, 7
	or t1, t1, t4
	sb t1, 286(s1)
	addi t1, t3, 0
	slli t1, t1, 1
	xor t1, t1, t2
	sb t1, 287(s1)
	ld t0, 32(s1)
	ld t1, 272(s1)
	xor t0, t0, t1
	sd t0, 32(s1)
	ld t0, 40(s1)
	ld t1, 280(s1)
	xor t0, t0, t1
	sd t0, 40(s1)
	addi t0, zero, 0
	sd t0, 112(s1)
	sd t0, 120(s1)
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s1, 112
	addi a5, s1, 384
	addi a3, s1, 32
	addi a4, zero, 16
	call {vg_cmac_aes_finalize}
210:
	ld t0, 0(s1)
	ld t1, 112(s1)
	xor t0, t0, t1
	ld t1, 8(s1)
	ld t2, 120(s1)
	xor t1, t1, t2
	or t0, t0, t1
	addi t1, zero, 0
	sltu t0, t1, t0
	addi s5, zero, 1
	sub s5, s5, t0
	addi t1, zero, 0
	sub t1, t1, s5
	addi a0, s9, 0
	addi a2, s10, 0
	beqz a2, 217f
218:
	lbu t0, 0(a0)
	and t0, t0, t1
	sb t0, 0(a0)
	addi a0, a0, 1
	addi a2, a2, -1
	bnez a2, 218b
217:
	addi a0, s5, 0
	ld ra, 224(s1)
	ld s2, 136(s1)
	ld s3, 144(s1)
	ld s4, 152(s1)
	ld s5, 160(s1)
	ld s6, 168(s1)
	ld s7, 176(s1)
	ld s8, 184(s1)
	ld s9, 192(s1)
	ld s10, 200(s1)
	ld s11, 208(s1)
	ld s1, 128(s1)
	addi sp, sp, 544
	addi sp, sp, 2032
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
219:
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
	bnez t2, 219b
	addi sp, sp, -528
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 8
220:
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
	bnez t2, 220b
	sd t0, 0(t1)
	sd t0, 8(t1)
	addi sp, sp, 528
	addi sp, sp, 16
	addi sp, sp, 2032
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
