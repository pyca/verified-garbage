// The functions of `src/aes_gcm_siv.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_siv_seal:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -2032
	addi sp, sp, -1824
	ld zero, 0(sp)
	addi t0, sp, 0
	addi t1, t0, 8
	sd t1, 0(t0)
	addi t1, sp, 0
	ld t1, 0(t1)
	sd s1, 136(t1)
	sd s2, 144(t1)
	sd s3, 152(t1)
	sd s4, 160(t1)
	sd s5, 168(t1)
	sd s6, 176(t1)
	sd s7, 184(t1)
	sd s8, 192(t1)
	sd s9, 200(t1)
	sd s10, 208(t1)
	sd s11, 216(t1)
	sd ra, 224(t1)
	addi s6, t1, 0
	addi ra, a2, 0
	addi s2, a0, 0
	addi s3, a1, 0
	addi s4, a3, 0
	addi s5, a4, 0
	addi s1, a5, 0
	addi s7, a6, 0
	addi s8, a7, 0
	lbu t0, 0(ra)
	sb t0, 1520(s6)
	lbu t0, 1(ra)
	sb t0, 1521(s6)
	lbu t0, 2(ra)
	sb t0, 1522(s6)
	lbu t0, 3(ra)
	sb t0, 1523(s6)
	lbu t0, 4(ra)
	sb t0, 1524(s6)
	lbu t0, 5(ra)
	sb t0, 1525(s6)
	lbu t0, 6(ra)
	sb t0, 1526(s6)
	lbu t0, 7(ra)
	sb t0, 1527(s6)
	lbu t0, 8(ra)
	sb t0, 1528(s6)
	lbu t0, 9(ra)
	sb t0, 1529(s6)
	lbu t0, 10(ra)
	sb t0, 1530(s6)
	lbu t0, 11(ra)
	sb t0, 1531(s6)
	addi s11, zero, 0
	addi a5, s6, 496
	srli a2, s3, 1
	addi a2, a2, -1
20:
	lwu a0, 1520(s6)
	lwu a1, 1524(s6)
	lwu a3, 1528(s6)
	sw s11, 0(a5)
	sw a0, 4(a5)
	sw a1, 8(a5)
	sw a3, 12(a5)
	addi s11, s11, 1
	addi a5, a5, 16
	addi a2, a2, -1
	bnez a2, 20b
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s6, 496
	addi a3, s11, 0
	addi a4, s6, 1792
	call {vg_aes_encrypt_blocks}
	addi a5, s6, 496
	addi a1, s6, 16
21:
	ld a0, 0(a5)
	sd a0, 0(a1)
	addi a5, a5, 16
	addi a1, a1, 8
	addi s11, s11, -1
	bnez s11, 21b
	addi a0, s6, 32
	addi a1, s3, -6
	slli a1, a1, 2
	addi a2, s6, 256
	addi a3, s6, 1792
	call {vg_aes_expand_key_scratch}
	ld a0, 16(s6)
	ld a1, 24(s6)
	andi a2, a0, 1
	addi a3, zero, 0
	sub a2, a3, a2
	srli a0, a0, 1
	slli a3, a1, 63
	or a0, a0, a3
	srli a1, a1, 1
	addi a3, zero, 225
	slli a3, a3, 56
	and a2, a2, a3
	xor a1, a1, a2
	srli t0, a1, 56
	sb t0, 64(s6)
	srli t0, a1, 48
	sb t0, 65(s6)
	srli t0, a1, 40
	sb t0, 66(s6)
	srli t0, a1, 32
	sb t0, 67(s6)
	srli t0, a1, 24
	sb t0, 68(s6)
	srli t0, a1, 16
	sb t0, 69(s6)
	srli t0, a1, 8
	sb t0, 70(s6)
	srli t0, a1, 0
	sb t0, 71(s6)
	srli t0, a0, 56
	sb t0, 72(s6)
	srli t0, a0, 48
	sb t0, 73(s6)
	srli t0, a0, 40
	sb t0, 74(s6)
	srli t0, a0, 32
	sb t0, 75(s6)
	srli t0, a0, 24
	sb t0, 76(s6)
	srli t0, a0, 16
	sb t0, 77(s6)
	srli t0, a0, 8
	sb t0, 78(s6)
	srli t0, a0, 0
	sb t0, 79(s6)
	addi t0, zero, 0
	sd t0, 80(s6)
	sd t0, 88(s6)
	addi s9, s4, 0
	addi s10, s5, 0
	srli a7, s10, 4
	beqz a7, 22f
23:
	srli s11, s10, 10
	beqz s11, 24f
	addi s11, zero, 64
	j 25f
24:
	srli s11, s10, 4
25:
	addi a1, s6, 496
	addi a0, s11, 0
26:
	lbu a2, 8(s9)
	slli a2, a2, 8
	lbu t0, 9(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 10(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 11(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 12(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 13(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 14(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 15(s9)
	or a2, a2, t0
	lbu a3, 0(s9)
	slli a3, a3, 8
	lbu t0, 1(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 2(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 3(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 4(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 5(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 6(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 7(s9)
	or a3, a3, t0
	sd a2, 0(a1)
	sd a3, 8(a1)
	addi s9, s9, 16
	addi a1, a1, 16
	addi a0, a0, -1
	bnez a0, 26b
	slli a2, s11, 4
	sub s10, s10, a2
	addi a0, s6, 64
	addi a1, s6, 80
	addi a2, s6, 496
	addi a3, s11, 0
	addi a4, s6, 1536
	call {vg_ghash}
	srli a7, s10, 4
	bnez a7, 23b
22:
	beqz s10, 27f
	addi t0, zero, 0
	sd t0, 240(s6)
	sd t0, 248(s6)
	addi a0, s9, 0
	addi a1, s6, 240
	addi a2, s10, 0
28:
	lbu t0, 0(a0)
	sb t0, 0(a1)
	addi a0, a0, 1
	addi a1, a1, 1
	addi a2, a2, -1
	bnez a2, 28b
	addi s9, s6, 240
	addi s10, zero, 16
	srli s11, s10, 10
	beqz s11, 29f
	addi s11, zero, 64
	j 210f
29:
	srli s11, s10, 4
210:
	addi a1, s6, 496
	addi a0, s11, 0
211:
	lbu a2, 8(s9)
	slli a2, a2, 8
	lbu t0, 9(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 10(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 11(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 12(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 13(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 14(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 15(s9)
	or a2, a2, t0
	lbu a3, 0(s9)
	slli a3, a3, 8
	lbu t0, 1(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 2(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 3(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 4(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 5(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 6(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 7(s9)
	or a3, a3, t0
	sd a2, 0(a1)
	sd a3, 8(a1)
	addi s9, s9, 16
	addi a1, a1, 16
	addi a0, a0, -1
	bnez a0, 211b
	slli a2, s11, 4
	sub s10, s10, a2
	addi a0, s6, 64
	addi a1, s6, 80
	addi a2, s6, 496
	addi a3, s11, 0
	addi a4, s6, 1536
	call {vg_ghash}
	srli a7, s10, 4
27:
	addi s9, s1, 0
	addi s10, s7, 0
	srli a7, s10, 4
	beqz a7, 212f
213:
	srli s11, s10, 10
	beqz s11, 214f
	addi s11, zero, 64
	j 215f
214:
	srli s11, s10, 4
215:
	addi a1, s6, 496
	addi a0, s11, 0
216:
	lbu a2, 8(s9)
	slli a2, a2, 8
	lbu t0, 9(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 10(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 11(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 12(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 13(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 14(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 15(s9)
	or a2, a2, t0
	lbu a3, 0(s9)
	slli a3, a3, 8
	lbu t0, 1(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 2(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 3(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 4(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 5(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 6(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 7(s9)
	or a3, a3, t0
	sd a2, 0(a1)
	sd a3, 8(a1)
	addi s9, s9, 16
	addi a1, a1, 16
	addi a0, a0, -1
	bnez a0, 216b
	slli a2, s11, 4
	sub s10, s10, a2
	addi a0, s6, 64
	addi a1, s6, 80
	addi a2, s6, 496
	addi a3, s11, 0
	addi a4, s6, 1536
	call {vg_ghash}
	srli a7, s10, 4
	bnez a7, 213b
212:
	beqz s10, 217f
	addi t0, zero, 0
	sd t0, 240(s6)
	sd t0, 248(s6)
	addi a0, s9, 0
	addi a1, s6, 240
	addi a2, s10, 0
218:
	lbu t0, 0(a0)
	sb t0, 0(a1)
	addi a0, a0, 1
	addi a1, a1, 1
	addi a2, a2, -1
	bnez a2, 218b
	addi s9, s6, 240
	addi s10, zero, 16
	srli s11, s10, 10
	beqz s11, 219f
	addi s11, zero, 64
	j 220f
219:
	srli s11, s10, 4
220:
	addi a1, s6, 496
	addi a0, s11, 0
221:
	lbu a2, 8(s9)
	slli a2, a2, 8
	lbu t0, 9(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 10(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 11(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 12(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 13(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 14(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 15(s9)
	or a2, a2, t0
	lbu a3, 0(s9)
	slli a3, a3, 8
	lbu t0, 1(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 2(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 3(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 4(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 5(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 6(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 7(s9)
	or a3, a3, t0
	sd a2, 0(a1)
	sd a3, 8(a1)
	addi s9, s9, 16
	addi a1, a1, 16
	addi a0, a0, -1
	bnez a0, 221b
	slli a2, s11, 4
	sub s10, s10, a2
	addi a0, s6, 64
	addi a1, s6, 80
	addi a2, s6, 496
	addi a3, s11, 0
	addi a4, s6, 1536
	call {vg_ghash}
	srli a7, s10, 4
217:
	slli a0, s5, 3
	sd a0, 240(s6)
	slli a0, s7, 3
	sd a0, 248(s6)
	addi s9, s6, 240
	addi s10, zero, 16
	srli s11, s10, 10
	beqz s11, 222f
	addi s11, zero, 64
	j 223f
222:
	srli s11, s10, 4
223:
	addi a1, s6, 496
	addi a0, s11, 0
224:
	lbu a2, 8(s9)
	slli a2, a2, 8
	lbu t0, 9(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 10(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 11(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 12(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 13(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 14(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 15(s9)
	or a2, a2, t0
	lbu a3, 0(s9)
	slli a3, a3, 8
	lbu t0, 1(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 2(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 3(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 4(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 5(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 6(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 7(s9)
	or a3, a3, t0
	sd a2, 0(a1)
	sd a3, 8(a1)
	addi s9, s9, 16
	addi a1, a1, 16
	addi a0, a0, -1
	bnez a0, 224b
	slli a2, s11, 4
	sub s10, s10, a2
	addi a0, s6, 64
	addi a1, s6, 80
	addi a2, s6, 496
	addi a3, s11, 0
	addi a4, s6, 1536
	call {vg_ghash}
	srli a7, s10, 4
	lbu a0, 88(s6)
	slli a0, a0, 8
	lbu t0, 89(s6)
	or a0, a0, t0
	slli a0, a0, 8
	lbu t0, 90(s6)
	or a0, a0, t0
	slli a0, a0, 8
	lbu t0, 91(s6)
	or a0, a0, t0
	slli a0, a0, 8
	lbu t0, 92(s6)
	or a0, a0, t0
	slli a0, a0, 8
	lbu t0, 93(s6)
	or a0, a0, t0
	slli a0, a0, 8
	lbu t0, 94(s6)
	or a0, a0, t0
	slli a0, a0, 8
	lbu t0, 95(s6)
	or a0, a0, t0
	lbu a1, 80(s6)
	slli a1, a1, 8
	lbu t0, 81(s6)
	or a1, a1, t0
	slli a1, a1, 8
	lbu t0, 82(s6)
	or a1, a1, t0
	slli a1, a1, 8
	lbu t0, 83(s6)
	or a1, a1, t0
	slli a1, a1, 8
	lbu t0, 84(s6)
	or a1, a1, t0
	slli a1, a1, 8
	lbu t0, 85(s6)
	or a1, a1, t0
	slli a1, a1, 8
	lbu t0, 86(s6)
	or a1, a1, t0
	slli a1, a1, 8
	lbu t0, 87(s6)
	or a1, a1, t0
	ld a2, 1520(s6)
	xor a0, a0, a2
	lwu a2, 1528(s6)
	xor a1, a1, a2
	slli a1, a1, 1
	srli a1, a1, 1
	sd a0, 96(s6)
	sd a1, 104(s6)
	ld a0, 96(s6)
	ld a1, 104(s6)
	sd a0, 0(s6)
	sd a1, 8(s6)
	addi a0, s6, 256
	addi a1, s3, 0
	addi a2, s6, 0
	addi a3, zero, 1
	addi a4, s6, 1792
	call {vg_aes_encrypt_blocks}
	addi s9, s1, 0
	addi s10, s7, 0
	ld a0, 0(s6)
	ld a1, 8(s6)
	addi a2, zero, 1
	slli a2, a2, 63
	or a1, a1, a2
	sd a0, 96(s6)
	sd a1, 104(s6)
	srli a7, s10, 4
	beqz a7, 225f
226:
	srli s11, s10, 10
	beqz s11, 227f
	addi s11, zero, 64
	j 228f
227:
	srli s11, s10, 4
228:
	addi a5, s6, 496
	addi a1, s11, 0
229:
	ld a2, 96(s6)
	ld a3, 104(s6)
	sd a2, 0(a5)
	sd a3, 8(a5)
	lwu a2, 96(s6)
	addi a2, a2, 1
	sw a2, 96(s6)
	addi a5, a5, 16
	addi a1, a1, -1
	bnez a1, 229b
	addi a0, s6, 256
	addi a1, s3, 0
	addi a2, s6, 496
	addi a3, s11, 0
	addi a4, s6, 1792
	call {vg_aes_encrypt_blocks}
	addi a0, s6, 496
	addi a1, s9, 0
	slli a2, s11, 4
230:
	lbu t0, 0(a1)
	lbu a3, 0(a0)
	xor t0, t0, a3
	sb t0, 0(a1)
	addi a0, a0, 1
	addi a1, a1, 1
	addi a2, a2, -1
	bnez a2, 230b
	addi s9, a1, 0
	slli a2, s11, 4
	sub s10, s10, a2
	srli a7, s10, 4
	bnez a7, 226b
225:
	beqz s10, 231f
	ld a0, 96(s6)
	ld a1, 104(s6)
	sd a0, 240(s6)
	sd a1, 248(s6)
	addi a0, s6, 256
	addi a1, s3, 0
	addi a2, s6, 240
	addi a3, zero, 1
	addi a4, s6, 1792
	call {vg_aes_encrypt_blocks}
	addi a0, s6, 240
	addi a1, s9, 0
	addi a2, s10, 0
232:
	lbu t0, 0(a1)
	lbu a3, 0(a0)
	xor t0, t0, a3
	sb t0, 0(a1)
	addi a0, a0, 1
	addi a1, a1, 1
	addi a2, a2, -1
	bnez a2, 232b
231:
	lbu t0, 0(s6)
	sb t0, 0(s8)
	lbu t0, 1(s6)
	sb t0, 1(s8)
	lbu t0, 2(s6)
	sb t0, 2(s8)
	lbu t0, 3(s6)
	sb t0, 3(s8)
	lbu t0, 4(s6)
	sb t0, 4(s8)
	lbu t0, 5(s6)
	sb t0, 5(s8)
	lbu t0, 6(s6)
	sb t0, 6(s8)
	lbu t0, 7(s6)
	sb t0, 7(s8)
	lbu t0, 8(s6)
	sb t0, 8(s8)
	lbu t0, 9(s6)
	sb t0, 9(s8)
	lbu t0, 10(s6)
	sb t0, 10(s8)
	lbu t0, 11(s6)
	sb t0, 11(s8)
	lbu t0, 12(s6)
	sb t0, 12(s8)
	lbu t0, 13(s6)
	sb t0, 13(s8)
	lbu t0, 14(s6)
	sb t0, 14(s8)
	lbu t0, 15(s6)
	sb t0, 15(s8)
	addi t1, s6, 0
	ld s1, 136(t1)
	ld s2, 144(t1)
	ld s3, 152(t1)
	ld s4, 160(t1)
	ld s5, 168(t1)
	ld s6, 176(t1)
	ld s7, 184(t1)
	ld s8, 192(t1)
	ld s9, 200(t1)
	ld s10, 208(t1)
	ld s11, 216(t1)
	ld ra, 224(t1)
	addi sp, sp, 1824
	addi sp, sp, 2032
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
233:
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
	bnez t2, 233b
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
234:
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
	bnez t2, 234b
	addi sp, sp, -1808
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 28
235:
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
	bnez t2, 235b
	sd t0, 0(t1)
	sd t0, 8(t1)
	addi sp, sp, 1808
	addi sp, sp, 16
	addi sp, sp, 2032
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

vg_aes_gcm_siv_open:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -2032
	addi sp, sp, -1824
	ld zero, 0(sp)
	addi t0, sp, 0
	addi t1, t0, 8
	sd t1, 0(t0)
	addi t1, sp, 0
	ld t1, 0(t1)
	sd s1, 136(t1)
	sd s2, 144(t1)
	sd s3, 152(t1)
	sd s4, 160(t1)
	sd s5, 168(t1)
	sd s6, 176(t1)
	sd s7, 184(t1)
	sd s8, 192(t1)
	sd s9, 200(t1)
	sd s10, 208(t1)
	sd s11, 216(t1)
	sd ra, 224(t1)
	addi s6, t1, 0
	addi ra, a2, 0
	addi s2, a0, 0
	addi s3, a1, 0
	addi s4, a3, 0
	addi s5, a4, 0
	addi s1, a5, 0
	addi s7, a6, 0
	addi s8, a7, 0
	lbu t0, 0(ra)
	sb t0, 1520(s6)
	lbu t0, 1(ra)
	sb t0, 1521(s6)
	lbu t0, 2(ra)
	sb t0, 1522(s6)
	lbu t0, 3(ra)
	sb t0, 1523(s6)
	lbu t0, 4(ra)
	sb t0, 1524(s6)
	lbu t0, 5(ra)
	sb t0, 1525(s6)
	lbu t0, 6(ra)
	sb t0, 1526(s6)
	lbu t0, 7(ra)
	sb t0, 1527(s6)
	lbu t0, 8(ra)
	sb t0, 1528(s6)
	lbu t0, 9(ra)
	sb t0, 1529(s6)
	lbu t0, 10(ra)
	sb t0, 1530(s6)
	lbu t0, 11(ra)
	sb t0, 1531(s6)
	lbu t0, 0(s8)
	sb t0, 0(s6)
	lbu t0, 1(s8)
	sb t0, 1(s6)
	lbu t0, 2(s8)
	sb t0, 2(s6)
	lbu t0, 3(s8)
	sb t0, 3(s6)
	lbu t0, 4(s8)
	sb t0, 4(s6)
	lbu t0, 5(s8)
	sb t0, 5(s6)
	lbu t0, 6(s8)
	sb t0, 6(s6)
	lbu t0, 7(s8)
	sb t0, 7(s6)
	lbu t0, 8(s8)
	sb t0, 8(s6)
	lbu t0, 9(s8)
	sb t0, 9(s6)
	lbu t0, 10(s8)
	sb t0, 10(s6)
	lbu t0, 11(s8)
	sb t0, 11(s6)
	lbu t0, 12(s8)
	sb t0, 12(s6)
	lbu t0, 13(s8)
	sb t0, 13(s6)
	lbu t0, 14(s8)
	sb t0, 14(s6)
	lbu t0, 15(s8)
	sb t0, 15(s6)
	addi s11, zero, 0
	addi a5, s6, 496
	srli a2, s3, 1
	addi a2, a2, -1
20:
	lwu a0, 1520(s6)
	lwu a1, 1524(s6)
	lwu a3, 1528(s6)
	sw s11, 0(a5)
	sw a0, 4(a5)
	sw a1, 8(a5)
	sw a3, 12(a5)
	addi s11, s11, 1
	addi a5, a5, 16
	addi a2, a2, -1
	bnez a2, 20b
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s6, 496
	addi a3, s11, 0
	addi a4, s6, 1792
	call {vg_aes_encrypt_blocks}
	addi a5, s6, 496
	addi a1, s6, 16
21:
	ld a0, 0(a5)
	sd a0, 0(a1)
	addi a5, a5, 16
	addi a1, a1, 8
	addi s11, s11, -1
	bnez s11, 21b
	addi a0, s6, 32
	addi a1, s3, -6
	slli a1, a1, 2
	addi a2, s6, 256
	addi a3, s6, 1792
	call {vg_aes_expand_key_scratch}
	ld a0, 16(s6)
	ld a1, 24(s6)
	andi a2, a0, 1
	addi a3, zero, 0
	sub a2, a3, a2
	srli a0, a0, 1
	slli a3, a1, 63
	or a0, a0, a3
	srli a1, a1, 1
	addi a3, zero, 225
	slli a3, a3, 56
	and a2, a2, a3
	xor a1, a1, a2
	srli t0, a1, 56
	sb t0, 64(s6)
	srli t0, a1, 48
	sb t0, 65(s6)
	srli t0, a1, 40
	sb t0, 66(s6)
	srli t0, a1, 32
	sb t0, 67(s6)
	srli t0, a1, 24
	sb t0, 68(s6)
	srli t0, a1, 16
	sb t0, 69(s6)
	srli t0, a1, 8
	sb t0, 70(s6)
	srli t0, a1, 0
	sb t0, 71(s6)
	srli t0, a0, 56
	sb t0, 72(s6)
	srli t0, a0, 48
	sb t0, 73(s6)
	srli t0, a0, 40
	sb t0, 74(s6)
	srli t0, a0, 32
	sb t0, 75(s6)
	srli t0, a0, 24
	sb t0, 76(s6)
	srli t0, a0, 16
	sb t0, 77(s6)
	srli t0, a0, 8
	sb t0, 78(s6)
	srli t0, a0, 0
	sb t0, 79(s6)
	addi t0, zero, 0
	sd t0, 80(s6)
	sd t0, 88(s6)
	addi s9, s1, 0
	addi s10, s7, 0
	ld a0, 0(s6)
	ld a1, 8(s6)
	addi a2, zero, 1
	slli a2, a2, 63
	or a1, a1, a2
	sd a0, 96(s6)
	sd a1, 104(s6)
	srli a7, s10, 4
	beqz a7, 22f
23:
	srli s11, s10, 10
	beqz s11, 24f
	addi s11, zero, 64
	j 25f
24:
	srli s11, s10, 4
25:
	addi a5, s6, 496
	addi a1, s11, 0
26:
	ld a2, 96(s6)
	ld a3, 104(s6)
	sd a2, 0(a5)
	sd a3, 8(a5)
	lwu a2, 96(s6)
	addi a2, a2, 1
	sw a2, 96(s6)
	addi a5, a5, 16
	addi a1, a1, -1
	bnez a1, 26b
	addi a0, s6, 256
	addi a1, s3, 0
	addi a2, s6, 496
	addi a3, s11, 0
	addi a4, s6, 1792
	call {vg_aes_encrypt_blocks}
	addi a0, s6, 496
	addi a1, s9, 0
	slli a2, s11, 4
27:
	lbu t0, 0(a1)
	lbu a3, 0(a0)
	xor t0, t0, a3
	sb t0, 0(a1)
	addi a0, a0, 1
	addi a1, a1, 1
	addi a2, a2, -1
	bnez a2, 27b
	addi s9, a1, 0
	slli a2, s11, 4
	sub s10, s10, a2
	srli a7, s10, 4
	bnez a7, 23b
22:
	beqz s10, 28f
	ld a0, 96(s6)
	ld a1, 104(s6)
	sd a0, 240(s6)
	sd a1, 248(s6)
	addi a0, s6, 256
	addi a1, s3, 0
	addi a2, s6, 240
	addi a3, zero, 1
	addi a4, s6, 1792
	call {vg_aes_encrypt_blocks}
	addi a0, s6, 240
	addi a1, s9, 0
	addi a2, s10, 0
29:
	lbu t0, 0(a1)
	lbu a3, 0(a0)
	xor t0, t0, a3
	sb t0, 0(a1)
	addi a0, a0, 1
	addi a1, a1, 1
	addi a2, a2, -1
	bnez a2, 29b
28:
	addi s9, s4, 0
	addi s10, s5, 0
	srli a7, s10, 4
	beqz a7, 210f
211:
	srli s11, s10, 10
	beqz s11, 212f
	addi s11, zero, 64
	j 213f
212:
	srli s11, s10, 4
213:
	addi a1, s6, 496
	addi a0, s11, 0
214:
	lbu a2, 8(s9)
	slli a2, a2, 8
	lbu t0, 9(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 10(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 11(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 12(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 13(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 14(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 15(s9)
	or a2, a2, t0
	lbu a3, 0(s9)
	slli a3, a3, 8
	lbu t0, 1(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 2(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 3(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 4(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 5(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 6(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 7(s9)
	or a3, a3, t0
	sd a2, 0(a1)
	sd a3, 8(a1)
	addi s9, s9, 16
	addi a1, a1, 16
	addi a0, a0, -1
	bnez a0, 214b
	slli a2, s11, 4
	sub s10, s10, a2
	addi a0, s6, 64
	addi a1, s6, 80
	addi a2, s6, 496
	addi a3, s11, 0
	addi a4, s6, 1536
	call {vg_ghash}
	srli a7, s10, 4
	bnez a7, 211b
210:
	beqz s10, 215f
	addi t0, zero, 0
	sd t0, 240(s6)
	sd t0, 248(s6)
	addi a0, s9, 0
	addi a1, s6, 240
	addi a2, s10, 0
216:
	lbu t0, 0(a0)
	sb t0, 0(a1)
	addi a0, a0, 1
	addi a1, a1, 1
	addi a2, a2, -1
	bnez a2, 216b
	addi s9, s6, 240
	addi s10, zero, 16
	srli s11, s10, 10
	beqz s11, 217f
	addi s11, zero, 64
	j 218f
217:
	srli s11, s10, 4
218:
	addi a1, s6, 496
	addi a0, s11, 0
219:
	lbu a2, 8(s9)
	slli a2, a2, 8
	lbu t0, 9(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 10(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 11(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 12(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 13(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 14(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 15(s9)
	or a2, a2, t0
	lbu a3, 0(s9)
	slli a3, a3, 8
	lbu t0, 1(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 2(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 3(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 4(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 5(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 6(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 7(s9)
	or a3, a3, t0
	sd a2, 0(a1)
	sd a3, 8(a1)
	addi s9, s9, 16
	addi a1, a1, 16
	addi a0, a0, -1
	bnez a0, 219b
	slli a2, s11, 4
	sub s10, s10, a2
	addi a0, s6, 64
	addi a1, s6, 80
	addi a2, s6, 496
	addi a3, s11, 0
	addi a4, s6, 1536
	call {vg_ghash}
	srli a7, s10, 4
215:
	addi s9, s1, 0
	addi s10, s7, 0
	srli a7, s10, 4
	beqz a7, 220f
221:
	srli s11, s10, 10
	beqz s11, 222f
	addi s11, zero, 64
	j 223f
222:
	srli s11, s10, 4
223:
	addi a1, s6, 496
	addi a0, s11, 0
224:
	lbu a2, 8(s9)
	slli a2, a2, 8
	lbu t0, 9(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 10(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 11(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 12(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 13(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 14(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 15(s9)
	or a2, a2, t0
	lbu a3, 0(s9)
	slli a3, a3, 8
	lbu t0, 1(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 2(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 3(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 4(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 5(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 6(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 7(s9)
	or a3, a3, t0
	sd a2, 0(a1)
	sd a3, 8(a1)
	addi s9, s9, 16
	addi a1, a1, 16
	addi a0, a0, -1
	bnez a0, 224b
	slli a2, s11, 4
	sub s10, s10, a2
	addi a0, s6, 64
	addi a1, s6, 80
	addi a2, s6, 496
	addi a3, s11, 0
	addi a4, s6, 1536
	call {vg_ghash}
	srli a7, s10, 4
	bnez a7, 221b
220:
	beqz s10, 225f
	addi t0, zero, 0
	sd t0, 240(s6)
	sd t0, 248(s6)
	addi a0, s9, 0
	addi a1, s6, 240
	addi a2, s10, 0
226:
	lbu t0, 0(a0)
	sb t0, 0(a1)
	addi a0, a0, 1
	addi a1, a1, 1
	addi a2, a2, -1
	bnez a2, 226b
	addi s9, s6, 240
	addi s10, zero, 16
	srli s11, s10, 10
	beqz s11, 227f
	addi s11, zero, 64
	j 228f
227:
	srli s11, s10, 4
228:
	addi a1, s6, 496
	addi a0, s11, 0
229:
	lbu a2, 8(s9)
	slli a2, a2, 8
	lbu t0, 9(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 10(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 11(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 12(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 13(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 14(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 15(s9)
	or a2, a2, t0
	lbu a3, 0(s9)
	slli a3, a3, 8
	lbu t0, 1(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 2(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 3(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 4(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 5(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 6(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 7(s9)
	or a3, a3, t0
	sd a2, 0(a1)
	sd a3, 8(a1)
	addi s9, s9, 16
	addi a1, a1, 16
	addi a0, a0, -1
	bnez a0, 229b
	slli a2, s11, 4
	sub s10, s10, a2
	addi a0, s6, 64
	addi a1, s6, 80
	addi a2, s6, 496
	addi a3, s11, 0
	addi a4, s6, 1536
	call {vg_ghash}
	srli a7, s10, 4
225:
	slli a0, s5, 3
	sd a0, 240(s6)
	slli a0, s7, 3
	sd a0, 248(s6)
	addi s9, s6, 240
	addi s10, zero, 16
	srli s11, s10, 10
	beqz s11, 230f
	addi s11, zero, 64
	j 231f
230:
	srli s11, s10, 4
231:
	addi a1, s6, 496
	addi a0, s11, 0
232:
	lbu a2, 8(s9)
	slli a2, a2, 8
	lbu t0, 9(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 10(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 11(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 12(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 13(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 14(s9)
	or a2, a2, t0
	slli a2, a2, 8
	lbu t0, 15(s9)
	or a2, a2, t0
	lbu a3, 0(s9)
	slli a3, a3, 8
	lbu t0, 1(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 2(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 3(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 4(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 5(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 6(s9)
	or a3, a3, t0
	slli a3, a3, 8
	lbu t0, 7(s9)
	or a3, a3, t0
	sd a2, 0(a1)
	sd a3, 8(a1)
	addi s9, s9, 16
	addi a1, a1, 16
	addi a0, a0, -1
	bnez a0, 232b
	slli a2, s11, 4
	sub s10, s10, a2
	addi a0, s6, 64
	addi a1, s6, 80
	addi a2, s6, 496
	addi a3, s11, 0
	addi a4, s6, 1536
	call {vg_ghash}
	srli a7, s10, 4
	lbu a0, 88(s6)
	slli a0, a0, 8
	lbu t0, 89(s6)
	or a0, a0, t0
	slli a0, a0, 8
	lbu t0, 90(s6)
	or a0, a0, t0
	slli a0, a0, 8
	lbu t0, 91(s6)
	or a0, a0, t0
	slli a0, a0, 8
	lbu t0, 92(s6)
	or a0, a0, t0
	slli a0, a0, 8
	lbu t0, 93(s6)
	or a0, a0, t0
	slli a0, a0, 8
	lbu t0, 94(s6)
	or a0, a0, t0
	slli a0, a0, 8
	lbu t0, 95(s6)
	or a0, a0, t0
	lbu a1, 80(s6)
	slli a1, a1, 8
	lbu t0, 81(s6)
	or a1, a1, t0
	slli a1, a1, 8
	lbu t0, 82(s6)
	or a1, a1, t0
	slli a1, a1, 8
	lbu t0, 83(s6)
	or a1, a1, t0
	slli a1, a1, 8
	lbu t0, 84(s6)
	or a1, a1, t0
	slli a1, a1, 8
	lbu t0, 85(s6)
	or a1, a1, t0
	slli a1, a1, 8
	lbu t0, 86(s6)
	or a1, a1, t0
	slli a1, a1, 8
	lbu t0, 87(s6)
	or a1, a1, t0
	ld a2, 1520(s6)
	xor a0, a0, a2
	lwu a2, 1528(s6)
	xor a1, a1, a2
	slli a1, a1, 1
	srli a1, a1, 1
	sd a0, 96(s6)
	sd a1, 104(s6)
	ld a0, 96(s6)
	ld a1, 104(s6)
	sd a0, 240(s6)
	sd a1, 248(s6)
	addi a0, s6, 256
	addi a1, s3, 0
	addi a2, s6, 240
	addi a3, zero, 1
	addi a4, s6, 1792
	call {vg_aes_encrypt_blocks}
	ld a0, 0(s6)
	ld a1, 240(s6)
	xor a0, a0, a1
	ld a1, 8(s6)
	ld a2, 248(s6)
	xor a1, a1, a2
	or a0, a0, a1
	addi a1, zero, 0
	sub a1, a1, a0
	or a0, a0, a1
	srli a0, a0, 63
	addi s11, zero, 1
	sub s11, s11, a0
	addi a2, zero, 0
	sub a2, a2, s11
	addi a0, s1, 0
	addi a1, s7, 0
	beqz a1, 233f
234:
	lbu t0, 0(a0)
	and t0, t0, a2
	sb t0, 0(a0)
	addi a0, a0, 1
	addi a1, a1, -1
	bnez a1, 234b
233:
	addi a0, s11, 0
	addi t1, s6, 0
	ld s1, 136(t1)
	ld s2, 144(t1)
	ld s3, 152(t1)
	ld s4, 160(t1)
	ld s5, 168(t1)
	ld s6, 176(t1)
	ld s7, 184(t1)
	ld s8, 192(t1)
	ld s9, 200(t1)
	ld s10, 208(t1)
	ld s11, 216(t1)
	ld ra, 224(t1)
	addi sp, sp, 1824
	addi sp, sp, 2032
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
235:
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
	bnez t2, 235b
	addi sp, sp, -2032
	addi sp, sp, -16
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 32
236:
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
	bnez t2, 236b
	addi sp, sp, -1808
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 28
237:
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
	bnez t2, 237b
	sd t0, 0(t1)
	sd t0, 8(t1)
	addi sp, sp, 1808
	addi sp, sp, 16
	addi sp, sp, 2032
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
