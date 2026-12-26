// The functions of `src/ecdsa_p384.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p384_verify:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -80
	ld zero, 0(sp)
	addi a5, sp, 0
	addi t0, zero, 48
	bltu a2, t0, 20f
	addi t2, a5, 0
22:
	lbu t1, 0(a1)
	sb t1, 0(t2)
	addi a1, a1, 1
	addi t2, t2, 1
	addi t0, t0, -1
	bnez t0, 22b
	j 21f
20:
	addi t1, zero, 0
	addi t2, a5, 0
	addi t0, zero, 9
23:
	sd t1, 0(t2)
	addi t2, t2, 8
	addi t0, t0, -1
	bnez t0, 23b
	addi t2, a5, 48
	sub t2, t2, a2
	beqz a2, 24f
25:
	lbu t1, 0(a1)
	sb t1, 0(t2)
	addi a1, a1, 1
	addi t2, t2, 1
	addi a2, a2, -1
	bnez a2, 25b
24:
21:
	addi a1, a5, 0
	addi a2, a3, 0
	addi a3, a4, 0
	sd s5, 0(a3)
	sd s1, 8(a3)
	sd s2, 16(a3)
	sd ra, 24(a3)
	sd s3, 32(a3)
	addi s5, a3, 0
	addi s3, a3, 0
	addi s2, a0, 0
	lbu t0, 1(a0)
	slli t0, t0, 8
	lbu t1, 2(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 3(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 4(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 5(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 6(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 7(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 8(a0)
	or t0, t0, t1
	sd t0, 1688(s5)
	lbu t0, 9(a0)
	slli t0, t0, 8
	lbu t1, 10(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 11(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 12(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 13(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 14(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 15(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 16(a0)
	or t0, t0, t1
	sd t0, 1680(s5)
	lbu t0, 17(a0)
	slli t0, t0, 8
	lbu t1, 18(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 19(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 20(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 21(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 22(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 23(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 24(a0)
	or t0, t0, t1
	sd t0, 1672(s5)
	lbu t0, 25(a0)
	slli t0, t0, 8
	lbu t1, 26(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 27(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 28(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 29(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 30(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 31(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 32(a0)
	or t0, t0, t1
	sd t0, 1664(s5)
	lbu t0, 33(a0)
	slli t0, t0, 8
	lbu t1, 34(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 35(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 36(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 37(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 38(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 39(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 40(a0)
	or t0, t0, t1
	sd t0, 1656(s5)
	lbu t0, 41(a0)
	slli t0, t0, 8
	lbu t1, 42(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 43(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 44(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 45(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 46(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 47(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 48(a0)
	or t0, t0, t1
	sd t0, 1648(s5)
	lbu t0, 49(a0)
	slli t0, t0, 8
	lbu t1, 50(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 51(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 52(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 53(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 54(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 55(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 56(a0)
	or t0, t0, t1
	sd t0, 1832(s5)
	lbu t0, 57(a0)
	slli t0, t0, 8
	lbu t1, 58(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 59(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 60(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 61(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 62(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 63(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 64(a0)
	or t0, t0, t1
	sd t0, 1824(s5)
	lbu t0, 65(a0)
	slli t0, t0, 8
	lbu t1, 66(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 67(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 68(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 69(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 70(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 71(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 72(a0)
	or t0, t0, t1
	sd t0, 1816(s5)
	lbu t0, 73(a0)
	slli t0, t0, 8
	lbu t1, 74(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 75(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 76(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 77(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 78(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 79(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 80(a0)
	or t0, t0, t1
	sd t0, 1808(s5)
	lbu t0, 81(a0)
	slli t0, t0, 8
	lbu t1, 82(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 83(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 84(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 85(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 86(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 87(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 88(a0)
	or t0, t0, t1
	sd t0, 1800(s5)
	lbu t0, 89(a0)
	slli t0, t0, 8
	lbu t1, 90(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 91(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 92(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 93(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 94(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 95(a0)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 96(a0)
	or t0, t0, t1
	sd t0, 1792(s5)
	lbu t0, 0(a0)
	xori t0, t0, 4
	addi t0, t0, -1
	srli t0, t0, 63
	addi t1, zero, 0
	sub a7, t1, t0
	addi s5, s5, 2047
	sd a7, 129(s5)
	addi s5, s5, -2047
	lui t0, 0
	addiw t0, t0, 1
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 64(s5)
	lui t0, 0
	addiw t0, t0, -1
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 72(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -2
	add t0, t0, t1
	sd t0, 80(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 88(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 96(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 104(s5)
	lui t0, 970434
	addiw t0, t0, -1685
	slli t0, t0, 32
	lui t1, 838739
	addiw t1, t1, -1677
	add t0, t0, t1
	sd t0, 112(s5)
	lui t0, 360865
	addiw t0, t0, -590
	slli t0, t0, 32
	lui t1, 297738
	addiw t1, t1, 1914
	add t0, t0, t1
	sd t0, 120(s5)
	lui t0, 816693
	addiw t0, t0, -638
	slli t0, t0, 32
	lui t1, 1000307
	addiw t1, t1, -545
	add t0, t0, t1
	sd t0, 128(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 136(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 144(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 152(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 208(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 216(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 224(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 232(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 240(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 248(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 1
	add t0, t0, t1
	sd t0, 256(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 264(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 272(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 280(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 288(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 296(s5)
	lui t0, 0
	addiw t0, t0, -1
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 1
	add t0, t0, t1
	sd t0, 304(s5)
	lui t0, 0
	addiw t0, t0, 1
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 312(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 1
	add t0, t0, t1
	sd t0, 320(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 328(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 336(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 344(s5)
	lui t0, 0
	addiw t0, t0, 4
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -4
	add t0, t0, t1
	sd t0, 352(s5)
	lui t0, 0
	addiw t0, t0, -4
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 360(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -5
	add t0, t0, t1
	sd t0, 368(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 376(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 384(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 392(s5)
	lui t0, 99146
	addiw t0, t0, -1709
	slli t0, t0, 32
	lui t1, 883769
	addiw t1, t1, -1690
	add t0, t0, t1
	sd t0, 400(s5)
	lui t0, 939985
	addiw t0, t0, -1653
	slli t0, t0, 32
	lui t1, 454218
	addiw t1, t1, -1852
	add t0, t0, t1
	sd t0, 408(s5)
	lui t0, 425318
	addiw t0, t0, 465
	slli t0, t0, 32
	lui t1, 308736
	addiw t1, t1, 1678
	add t0, t0, t1
	sd t0, 416(s5)
	lui t0, 694878
	addiw t0, t0, 972
	slli t0, t0, 32
	lui t1, 777130
	addiw t1, t1, 167
	add t0, t0, t1
	sd t0, 424(s5)
	lui t0, 141334
	addiw t0, t0, 1500
	slli t0, t0, 32
	lui t1, 381030
	addiw t1, t1, 446
	add t0, t0, t1
	sd t0, 432(s5)
	lui t0, 422275
	addiw t0, t0, 994
	slli t0, t0, 32
	lui t1, 134900
	addiw t1, t1, -19
	add t0, t0, t1
	sd t0, 440(s5)
	lui t0, 253191
	addiw t0, t0, 1382
	slli t0, t0, 32
	lui t1, 302091
	addiw t1, t1, 1320
	add t0, t0, t1
	sd t0, 448(s5)
	lui t0, 134712
	addiw t0, t0, -1821
	slli t0, t0, 32
	lui t1, 658797
	addiw t1, t1, -456
	add t0, t0, t1
	sd t0, 456(s5)
	lui t0, 555460
	addiw t0, t0, -1284
	slli t0, t0, 32
	lui t1, 344501
	addiw t1, t1, -658
	add t0, t0, t1
	sd t0, 464(s5)
	lui t0, 410952
	addiw t0, t0, 1668
	slli t0, t0, 32
	lui t1, 367153
	addiw t1, t1, -257
	add t0, t0, t1
	sd t0, 472(s5)
	lui t0, 529151
	addiw t0, t0, 1827
	slli t0, t0, 32
	lui t1, 398574
	addiw t1, t1, -469
	add t0, t0, t1
	sd t0, 480(s5)
	lui t0, 316331
	addiw t0, t0, -574
	slli t0, t0, 32
	lui t1, 170465
	addiw t1, t1, 1299
	add t0, t0, t1
	sd t0, 488(s5)
	lui t0, 143428
	addiw t0, t0, -595
	slli t0, t0, 32
	lui t1, 307258
	addiw t1, t1, 1278
	add t0, t0, t1
	sd t0, 496(s5)
	lui t0, 662523
	addiw t0, t0, -1857
	slli t0, t0, 32
	lui t1, 506699
	addiw t1, t1, -1620
	add t0, t0, t1
	sd t0, 504(s5)
	lui t0, 572126
	addiw t0, t0, 1878
	slli t0, t0, 32
	lui t1, 190523
	addiw t1, t1, 80
	add t0, t0, t1
	sd t0, 512(s5)
	lui t0, 814133
	addiw t0, t0, 537
	slli t0, t0, 32
	lui t1, 429904
	addiw t1, t1, -39
	add t0, t0, t1
	sd t0, 520(s5)
	lui t0, 907264
	addiw t0, t0, 550
	slli t0, t0, 32
	lui t1, 235163
	addiw t1, t1, -1984
	add t0, t0, t1
	sd t0, 528(s5)
	lui t0, 178059
	addiw t0, t0, -1086
	slli t0, t0, 32
	lui t1, 368988
	addiw t1, t1, 1513
	add t0, t0, t1
	sd t0, 536(s5)
	lui t0, 0
	addiw t0, t0, 1
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -3
	add t0, t0, t1
	sd t0, 640(s5)
	lui t0, 0
	addiw t0, t0, -1
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 648(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -2
	add t0, t0, t1
	sd t0, 656(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 664(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 672(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 680(s5)
	lui t0, 0
	addiw t0, t0, -2
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 1
	add t0, t0, t1
	sd t0, 1936(s5)
	lui t0, 0
	addiw t0, t0, 2
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 1944(s5)
	lui t0, 0
	addiw t0, t0, -2
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 1952(s5)
	lui t0, 0
	addiw t0, t0, 2
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 1960(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 1
	add t0, t0, t1
	sd t0, 1968(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 1976(s5)
	lui t0, 33049
	addiw t0, t0, -1934
	slli t0, t0, 32
	lui t1, 644115
	addiw t1, t1, -564
	add t0, t0, t1
	sd t0, 1984(s5)
	lui t0, 1012379
	addiw t0, t0, -552
	slli t0, t0, 32
	lui t1, 500931
	addiw t1, t1, 748
	add t0, t0, t1
	sd t0, 1992(s5)
	lui t0, 491298
	addiw t0, t0, 155
	slli t0, t0, 32
	lui t1, 102912
	addiw t1, t1, 558
	add t0, t0, t1
	sd t0, 2000(s5)
	lui t0, 930677
	addiw t0, t0, -1041
	slli t0, t0, 32
	lui t1, 608569
	addiw t1, t1, -1310
	add t0, t0, t1
	sd t0, 2008(s5)
	lui t0, 746162
	addiw t0, t0, 500
	slli t0, t0, 32
	lui t1, 127010
	addiw t1, t1, 148
	add t0, t0, t1
	sd t0, 2016(s5)
	lui t0, 839809
	addiw t0, t0, 331
	slli t0, t0, 32
	lui t1, 394492
	addiw t1, t1, -7
	add t0, t0, t1
	sd t0, 2024(s5)
	lbu t0, 0(a2)
	slli t0, t0, 8
	lbu t1, 1(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 2(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 3(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 4(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 5(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 6(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 7(a2)
	or t0, t0, t1
	sd t0, 584(s5)
	lbu t0, 8(a2)
	slli t0, t0, 8
	lbu t1, 9(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 10(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 11(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 12(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 13(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 14(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 15(a2)
	or t0, t0, t1
	sd t0, 576(s5)
	lbu t0, 16(a2)
	slli t0, t0, 8
	lbu t1, 17(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 18(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 19(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 20(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 21(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 22(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 23(a2)
	or t0, t0, t1
	sd t0, 568(s5)
	lbu t0, 24(a2)
	slli t0, t0, 8
	lbu t1, 25(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 26(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 27(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 28(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 29(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 30(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 31(a2)
	or t0, t0, t1
	sd t0, 560(s5)
	lbu t0, 32(a2)
	slli t0, t0, 8
	lbu t1, 33(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 34(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 35(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 36(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 37(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 38(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 39(a2)
	or t0, t0, t1
	sd t0, 552(s5)
	lbu t0, 40(a2)
	slli t0, t0, 8
	lbu t1, 41(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 42(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 43(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 44(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 45(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 46(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 47(a2)
	or t0, t0, t1
	sd t0, 544(s5)
	lbu t0, 48(a2)
	slli t0, t0, 8
	lbu t1, 49(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 50(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 51(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 52(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 53(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 54(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 55(a2)
	or t0, t0, t1
	sd t0, 632(s5)
	lbu t0, 56(a2)
	slli t0, t0, 8
	lbu t1, 57(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 58(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 59(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 60(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 61(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 62(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 63(a2)
	or t0, t0, t1
	sd t0, 624(s5)
	lbu t0, 64(a2)
	slli t0, t0, 8
	lbu t1, 65(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 66(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 67(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 68(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 69(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 70(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 71(a2)
	or t0, t0, t1
	sd t0, 616(s5)
	lbu t0, 72(a2)
	slli t0, t0, 8
	lbu t1, 73(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 74(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 75(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 76(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 77(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 78(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 79(a2)
	or t0, t0, t1
	sd t0, 608(s5)
	lbu t0, 80(a2)
	slli t0, t0, 8
	lbu t1, 81(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 82(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 83(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 84(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 85(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 86(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 87(a2)
	or t0, t0, t1
	sd t0, 600(s5)
	lbu t0, 88(a2)
	slli t0, t0, 8
	lbu t1, 89(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 90(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 91(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 92(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 93(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 94(a2)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 95(a2)
	or t0, t0, t1
	sd t0, 592(s5)
	lbu t0, 0(a1)
	slli t0, t0, 8
	lbu t1, 1(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 2(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 3(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 4(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 5(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 6(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 7(a1)
	or t0, t0, t1
	sd t0, 1640(s5)
	lbu t0, 8(a1)
	slli t0, t0, 8
	lbu t1, 9(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 10(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 11(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 12(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 13(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 14(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 15(a1)
	or t0, t0, t1
	sd t0, 1632(s5)
	lbu t0, 16(a1)
	slli t0, t0, 8
	lbu t1, 17(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 18(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 19(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 20(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 21(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 22(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 23(a1)
	or t0, t0, t1
	sd t0, 1624(s5)
	lbu t0, 24(a1)
	slli t0, t0, 8
	lbu t1, 25(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 26(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 27(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 28(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 29(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 30(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 31(a1)
	or t0, t0, t1
	sd t0, 1616(s5)
	lbu t0, 32(a1)
	slli t0, t0, 8
	lbu t1, 33(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 34(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 35(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 36(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 37(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 38(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 39(a1)
	or t0, t0, t1
	sd t0, 1608(s5)
	lbu t0, 40(a1)
	slli t0, t0, 8
	lbu t1, 41(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 42(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 43(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 44(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 45(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 46(a1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 47(a1)
	or t0, t0, t1
	sd t0, 1600(s5)
	addi t5, zero, 0
	ld t3, 544(s5)
	ld t4, 112(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 552(s5)
	ld t4, 120(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 560(s5)
	ld t4, 128(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 568(s5)
	ld t4, 136(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 576(s5)
	ld t4, 144(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 584(s5)
	ld t4, 152(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t6, zero, 0
	sub a7, t6, t5
	addi t0, s5, 2047
	ld t0, 129(t0)
	and t0, t0, a7
	addi s5, s5, 2047
	sd t0, 129(s5)
	addi s5, s5, -2047
	addi t3, zero, 0
	ld t4, 544(s5)
	or t3, t3, t4
	ld t4, 552(s5)
	or t3, t3, t4
	ld t4, 560(s5)
	or t3, t3, t4
	ld t4, 568(s5)
	or t3, t3, t4
	ld t4, 576(s5)
	or t3, t3, t4
	ld t4, 584(s5)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	xori a7, a7, -1
	addi t0, s5, 2047
	ld t0, 129(t0)
	and t0, t0, a7
	addi s5, s5, 2047
	sd t0, 129(s5)
	addi s5, s5, -2047
	addi t5, zero, 0
	ld t3, 592(s5)
	ld t4, 112(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 600(s5)
	ld t4, 120(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 608(s5)
	ld t4, 128(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 616(s5)
	ld t4, 136(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 624(s5)
	ld t4, 144(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	ld t3, 632(s5)
	ld t4, 152(s5)
	sltu t6, t3, t4
	sub t3, t3, t4
	sltu a4, t3, t5
	sub t3, t3, t5
	add t5, t6, a4
	addi t6, zero, 0
	sub a7, t6, t5
	addi t0, s5, 2047
	ld t0, 129(t0)
	and t0, t0, a7
	addi s5, s5, 2047
	sd t0, 129(s5)
	addi s5, s5, -2047
	addi t3, zero, 0
	ld t4, 592(s5)
	or t3, t3, t4
	ld t4, 600(s5)
	or t3, t3, t4
	ld t4, 608(s5)
	or t3, t3, t4
	ld t4, 616(s5)
	or t3, t3, t4
	ld t4, 624(s5)
	or t3, t3, t4
	ld t4, 632(s5)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	xori a7, a7, -1
	addi t0, s5, 2047
	ld t0, 129(t0)
	and t0, t0, a7
	addi s5, s5, 2047
	sd t0, 129(s5)
	addi s5, s5, -2047
	addi a0, s5, 0
	call {vg_p384_check_point}
	addi s5, s3, 0
	lui t0, 185114
	addiw t0, t0, -1244
	slli t0, t0, 32
	lui t1, 105281
	addiw t1, t1, -1623
	add t0, t0, t1
	sd t0, 1744(s5)
	lui t0, 1045464
	addiw t0, t0, 486
	slli t0, t0, 32
	lui t1, 913834
	addiw t1, t1, 1049
	add t0, t0, t1
	sd t0, 1752(s5)
	lui t0, 771045
	addiw t0, t0, -1989
	slli t0, t0, 32
	lui t1, 1035139
	addiw t1, t1, -1721
	add t0, t0, t1
	sd t0, 1760(s5)
	lui t0, 868565
	addiw t0, t0, -1769
	slli t0, t0, 32
	lui t1, 305842
	addiw t1, t1, -827
	add t0, t0, t1
	sd t0, 1768(s5)
	lui t0, 260870
	addiw t0, t0, -1158
	slli t0, t0, 32
	lui t1, 164455
	addiw t1, t1, -1899
	add t0, t0, t1
	sd t0, 1776(s5)
	lui t0, 51279
	addiw t0, t0, -511
	slli t0, t0, 32
	lui t1, 177052
	addiw t1, t1, -223
	add t0, t0, t1
	sd t0, 1784(s5)
	lui t0, 78142
	addiw t0, t0, 1685
	slli t0, t0, 32
	lui t1, 209837
	addiw t1, t1, 1677
	add t0, t0, t1
	sd t0, 1792(s5)
	lui t0, 687711
	addiw t0, t0, 590
	slli t0, t0, 32
	lui t1, 750838
	addiw t1, t1, -1915
	add t0, t0, t1
	sd t0, 1800(s5)
	lui t0, 231883
	addiw t0, t0, 638
	slli t0, t0, 32
	lui t1, 48269
	addiw t1, t1, 544
	add t0, t0, t1
	sd t0, 1808(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 1816(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 1824(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 1832(s5)
	lui t0, 970434
	addiw t0, t0, -1685
	slli t0, t0, 32
	lui t1, 838739
	addiw t1, t1, -1679
	add t0, t0, t1
	sd t0, 1840(s5)
	lui t0, 360865
	addiw t0, t0, -590
	slli t0, t0, 32
	lui t1, 297738
	addiw t1, t1, 1914
	add t0, t0, t1
	sd t0, 1848(s5)
	lui t0, 816693
	addiw t0, t0, -638
	slli t0, t0, 32
	lui t1, 1000307
	addiw t1, t1, -545
	add t0, t0, t1
	sd t0, 1856(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 1864(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 1872(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	add t0, t0, t1
	sd t0, 1880(s5)
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 592
	addi a3, zero, 1744
	call {vg_p384_mul_mod_n}
	call {vg_p384_inv_mod_n}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1600
	addi a3, zero, 1744
	call {vg_p384_mul_mod_n}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 1072
	addi a3, zero, 1456
	call {vg_p384_mul_mod_n}
	addi a0, s5, 0
	addi a1, zero, 1648
	addi a2, zero, 1120
	addi a3, zero, 256
	call {vg_p384_mul_mod_n}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 544
	addi a3, zero, 1744
	call {vg_p384_mul_mod_n}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1120
	addi a3, zero, 1456
	call {vg_p384_mul_mod_n}
	addi a0, s5, 0
	addi a1, zero, 1792
	addi a2, zero, 1216
	addi a3, zero, 256
	call {vg_p384_mul_mod_n}
	ld t0, 1792(s5)
	sd t0, 1552(s5)
	ld t0, 1800(s5)
	sd t0, 1560(s5)
	ld t0, 1808(s5)
	sd t0, 1568(s5)
	ld t0, 1816(s5)
	sd t0, 1576(s5)
	ld t0, 1824(s5)
	sd t0, 1584(s5)
	ld t0, 1832(s5)
	sd t0, 1592(s5)
	ld t0, 1888(s5)
	sd t0, 736(s5)
	ld t0, 1896(s5)
	sd t0, 744(s5)
	ld t0, 1904(s5)
	sd t0, 752(s5)
	ld t0, 1912(s5)
	sd t0, 760(s5)
	ld t0, 1920(s5)
	sd t0, 768(s5)
	ld t0, 1928(s5)
	sd t0, 776(s5)
	addi t0, s5, 2047
	ld t0, 81(t0)
	sd t0, 784(s5)
	addi t0, s5, 2047
	ld t0, 89(t0)
	sd t0, 792(s5)
	addi t0, s5, 2047
	ld t0, 97(t0)
	sd t0, 800(s5)
	addi t0, s5, 2047
	ld t0, 105(t0)
	sd t0, 808(s5)
	addi t0, s5, 2047
	ld t0, 113(t0)
	sd t0, 816(s5)
	addi t0, s5, 2047
	ld t0, 121(t0)
	sd t0, 824(s5)
	addi a0, s5, 0
	call {vg_p384_mul}
	addi s5, s3, 0
	addi t3, zero, 0
	ld t4, 1792(s5)
	or t3, t3, t4
	ld t4, 1800(s5)
	or t3, t3, t4
	ld t4, 1808(s5)
	or t3, t3, t4
	ld t4, 1816(s5)
	or t3, t3, t4
	ld t4, 1824(s5)
	or t3, t3, t4
	ld t4, 1832(s5)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	ld t0, 736(s5)
	ld t1, 208(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 736(s5)
	ld t0, 744(s5)
	ld t1, 216(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 744(s5)
	ld t0, 752(s5)
	ld t1, 224(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 752(s5)
	ld t0, 760(s5)
	ld t1, 232(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 760(s5)
	ld t0, 768(s5)
	ld t1, 240(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 768(s5)
	ld t0, 776(s5)
	ld t1, 248(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 776(s5)
	ld t0, 784(s5)
	ld t1, 304(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 784(s5)
	ld t0, 792(s5)
	ld t1, 312(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 792(s5)
	ld t0, 800(s5)
	ld t1, 320(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 800(s5)
	ld t0, 808(s5)
	ld t1, 328(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 808(s5)
	ld t0, 816(s5)
	ld t1, 336(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 816(s5)
	ld t0, 824(s5)
	ld t1, 344(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 824(s5)
	ld t0, 832(s5)
	ld t1, 208(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 832(s5)
	ld t0, 840(s5)
	ld t1, 216(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 840(s5)
	ld t0, 848(s5)
	ld t1, 224(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 848(s5)
	ld t0, 856(s5)
	ld t1, 232(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 856(s5)
	ld t0, 864(s5)
	ld t1, 240(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 864(s5)
	ld t0, 872(s5)
	ld t1, 248(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 872(s5)
	lui t0, 33049
	addiw t0, t0, -1934
	slli t0, t0, 32
	lui t1, 644115
	addiw t1, t1, -564
	add t0, t0, t1
	sd t0, 1984(s5)
	lui t0, 1012379
	addiw t0, t0, -552
	slli t0, t0, 32
	lui t1, 500931
	addiw t1, t1, 748
	add t0, t0, t1
	sd t0, 1992(s5)
	lui t0, 491298
	addiw t0, t0, 155
	slli t0, t0, 32
	lui t1, 102912
	addiw t1, t1, 558
	add t0, t0, t1
	sd t0, 2000(s5)
	lui t0, 930677
	addiw t0, t0, -1041
	slli t0, t0, 32
	lui t1, 608569
	addiw t1, t1, -1310
	add t0, t0, t1
	sd t0, 2008(s5)
	lui t0, 746162
	addiw t0, t0, 500
	slli t0, t0, 32
	lui t1, 127010
	addiw t1, t1, 148
	add t0, t0, t1
	sd t0, 2016(s5)
	lui t0, 839809
	addiw t0, t0, 331
	slli t0, t0, 32
	lui t1, 394492
	addiw t1, t1, -7
	add t0, t0, t1
	sd t0, 2024(s5)
	ld t0, 736(s5)
	sd t0, 448(s5)
	ld t0, 744(s5)
	sd t0, 456(s5)
	ld t0, 752(s5)
	sd t0, 464(s5)
	ld t0, 760(s5)
	sd t0, 472(s5)
	ld t0, 768(s5)
	sd t0, 480(s5)
	ld t0, 776(s5)
	sd t0, 488(s5)
	ld t0, 784(s5)
	sd t0, 1888(s5)
	ld t0, 792(s5)
	sd t0, 1896(s5)
	ld t0, 800(s5)
	sd t0, 1904(s5)
	ld t0, 808(s5)
	sd t0, 1912(s5)
	ld t0, 816(s5)
	sd t0, 1920(s5)
	ld t0, 824(s5)
	sd t0, 1928(s5)
	ld t0, 832(s5)
	addi s5, s5, 2047
	sd t0, 81(s5)
	addi s5, s5, -2047
	ld t0, 840(s5)
	addi s5, s5, 2047
	sd t0, 89(s5)
	addi s5, s5, -2047
	ld t0, 848(s5)
	addi s5, s5, 2047
	sd t0, 97(s5)
	addi s5, s5, -2047
	ld t0, 856(s5)
	addi s5, s5, 2047
	sd t0, 105(s5)
	addi s5, s5, -2047
	ld t0, 864(s5)
	addi s5, s5, 2047
	sd t0, 113(s5)
	addi s5, s5, -2047
	ld t0, 872(s5)
	addi s5, s5, 2047
	sd t0, 121(s5)
	addi s5, s5, -2047
	ld t0, 1648(s5)
	sd t0, 1552(s5)
	ld t0, 1656(s5)
	sd t0, 1560(s5)
	ld t0, 1664(s5)
	sd t0, 1568(s5)
	ld t0, 1672(s5)
	sd t0, 1576(s5)
	ld t0, 1680(s5)
	sd t0, 1584(s5)
	ld t0, 1688(s5)
	sd t0, 1592(s5)
	addi a0, s5, 0
	call {vg_p384_mul_g}
	addi s5, s3, 0
	addi t3, zero, 0
	ld t4, 1648(s5)
	or t3, t3, t4
	ld t4, 1656(s5)
	or t3, t3, t4
	ld t4, 1664(s5)
	or t3, t3, t4
	ld t4, 1672(s5)
	or t3, t3, t4
	ld t4, 1680(s5)
	or t3, t3, t4
	ld t4, 1688(s5)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	ld t0, 736(s5)
	ld t1, 208(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 736(s5)
	ld t0, 744(s5)
	ld t1, 216(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 744(s5)
	ld t0, 752(s5)
	ld t1, 224(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 752(s5)
	ld t0, 760(s5)
	ld t1, 232(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 760(s5)
	ld t0, 768(s5)
	ld t1, 240(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 768(s5)
	ld t0, 776(s5)
	ld t1, 248(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 776(s5)
	ld t0, 784(s5)
	ld t1, 304(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 784(s5)
	ld t0, 792(s5)
	ld t1, 312(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 792(s5)
	ld t0, 800(s5)
	ld t1, 320(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 800(s5)
	ld t0, 808(s5)
	ld t1, 328(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 808(s5)
	ld t0, 816(s5)
	ld t1, 336(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 816(s5)
	ld t0, 824(s5)
	ld t1, 344(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 824(s5)
	ld t0, 832(s5)
	ld t1, 208(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 832(s5)
	ld t0, 840(s5)
	ld t1, 216(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 840(s5)
	ld t0, 848(s5)
	ld t1, 224(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 848(s5)
	ld t0, 856(s5)
	ld t1, 232(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 856(s5)
	ld t0, 864(s5)
	ld t1, 240(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 864(s5)
	ld t0, 872(s5)
	ld t1, 248(s5)
	xor t1, t1, t0
	and t1, t1, a7
	xor t0, t0, t1
	sd t0, 872(s5)
	lui t0, 33049
	addiw t0, t0, -1934
	slli t0, t0, 32
	lui t1, 644115
	addiw t1, t1, -564
	add t0, t0, t1
	sd t0, 1984(s5)
	lui t0, 1012379
	addiw t0, t0, -552
	slli t0, t0, 32
	lui t1, 500931
	addiw t1, t1, 748
	add t0, t0, t1
	sd t0, 1992(s5)
	lui t0, 491298
	addiw t0, t0, 155
	slli t0, t0, 32
	lui t1, 102912
	addiw t1, t1, 558
	add t0, t0, t1
	sd t0, 2000(s5)
	lui t0, 930677
	addiw t0, t0, -1041
	slli t0, t0, 32
	lui t1, 608569
	addiw t1, t1, -1310
	add t0, t0, t1
	sd t0, 2008(s5)
	lui t0, 746162
	addiw t0, t0, 500
	slli t0, t0, 32
	lui t1, 127010
	addiw t1, t1, 148
	add t0, t0, t1
	sd t0, 2016(s5)
	lui t0, 839809
	addiw t0, t0, 331
	slli t0, t0, 32
	lui t1, 394492
	addiw t1, t1, -7
	add t0, t0, t1
	sd t0, 2024(s5)
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 736
	addi a3, zero, 448
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 784
	addi a3, zero, 1888
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 832
	addi a3, zero, 2047
	addi a3, a3, 81
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 736
	addi a3, zero, 784
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 448
	addi a3, zero, 1888
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1360
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1168
	addi a3, zero, 1216
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1312
	addi a2, zero, 1312
	addi a3, zero, 1360
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 784
	addi a3, zero, 832
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1888
	addi a3, zero, 2047
	addi a3, a3, 81
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1024
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1216
	addi a3, zero, 1264
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1360
	addi a2, zero, 1360
	addi a3, zero, 1024
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 736
	addi a3, zero, 832
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 448
	addi a3, zero, 2047
	addi a3, a3, 81
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 1072
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1168
	addi a3, zero, 1264
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1024
	addi a3, zero, 1072
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 1984
	addi a3, zero, 1264
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1072
	addi a3, zero, 1120
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 1024
	addi a3, zero, 1024
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 1120
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 1216
	addi a3, zero, 1024
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1216
	addi a3, zero, 1024
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1984
	addi a3, zero, 1072
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1264
	addi a3, zero, 1264
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1216
	addi a3, zero, 1264
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1072
	addi a3, zero, 1264
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1072
	addi a3, zero, 1168
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1072
	addi a3, zero, 1072
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1216
	addi a3, zero, 1072
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1168
	addi a3, zero, 1168
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 1216
	addi a3, zero, 1168
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1168
	addi a2, zero, 1168
	addi a3, zero, 1264
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1360
	addi a3, zero, 1072
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1264
	addi a2, zero, 1168
	addi a3, zero, 1072
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1024
	addi a3, zero, 1120
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 1072
	addi a3, zero, 1264
	call {vg_p384_add_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1312
	addi a3, zero, 1024
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 1024
	addi a3, zero, 1216
	call {vg_p384_sub_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 1360
	addi a3, zero, 1120
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1216
	addi a2, zero, 1312
	addi a3, zero, 1168
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 1120
	addi a2, zero, 1120
	addi a3, zero, 1216
	call {vg_p384_add_mod_p}
	ld t0, 1024(s5)
	sd t0, 736(s5)
	ld t0, 1032(s5)
	sd t0, 744(s5)
	ld t0, 1040(s5)
	sd t0, 752(s5)
	ld t0, 1048(s5)
	sd t0, 760(s5)
	ld t0, 1056(s5)
	sd t0, 768(s5)
	ld t0, 1064(s5)
	sd t0, 776(s5)
	ld t0, 1072(s5)
	sd t0, 784(s5)
	ld t0, 1080(s5)
	sd t0, 792(s5)
	ld t0, 1088(s5)
	sd t0, 800(s5)
	ld t0, 1096(s5)
	sd t0, 808(s5)
	ld t0, 1104(s5)
	sd t0, 816(s5)
	ld t0, 1112(s5)
	sd t0, 824(s5)
	ld t0, 1120(s5)
	sd t0, 832(s5)
	ld t0, 1128(s5)
	sd t0, 840(s5)
	ld t0, 1136(s5)
	sd t0, 848(s5)
	ld t0, 1144(s5)
	sd t0, 856(s5)
	ld t0, 1152(s5)
	sd t0, 864(s5)
	ld t0, 1160(s5)
	sd t0, 872(s5)
	call {vg_p384_inv_mod_p}
	addi a0, s5, 0
	addi a1, zero, 880
	addi a2, zero, 736
	addi a3, zero, 1456
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 928
	addi a2, zero, 880
	addi a3, zero, 256
	call {vg_p384_mul_mod_p}
	addi a0, s5, 0
	addi a1, zero, 976
	addi a2, zero, 928
	addi a3, zero, 208
	call {vg_p384_add_mod_n}
	addi a0, s5, 0
	addi a1, zero, 1024
	addi a2, zero, 544
	addi a3, zero, 208
	call {vg_p384_add_mod_n}
	addi a0, s5, 0
	addi a1, zero, 1072
	addi a2, zero, 976
	addi a3, zero, 1024
	call {vg_p384_sub_mod_n}
	addi t3, zero, 0
	ld t4, 832(s5)
	or t3, t3, t4
	ld t4, 840(s5)
	or t3, t3, t4
	ld t4, 848(s5)
	or t3, t3, t4
	ld t4, 856(s5)
	or t3, t3, t4
	ld t4, 864(s5)
	or t3, t3, t4
	ld t4, 872(s5)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	xori a7, a7, -1
	addi t0, s5, 2047
	ld t0, 129(t0)
	and t0, t0, a7
	addi s5, s5, 2047
	sd t0, 129(s5)
	addi s5, s5, -2047
	addi t3, zero, 0
	ld t4, 1072(s5)
	or t3, t3, t4
	ld t4, 1080(s5)
	or t3, t3, t4
	ld t4, 1088(s5)
	or t3, t3, t4
	ld t4, 1096(s5)
	or t3, t3, t4
	ld t4, 1104(s5)
	or t3, t3, t4
	ld t4, 1112(s5)
	or t3, t3, t4
	addi t4, zero, 0
	sub t4, t4, t3
	or t4, t4, t3
	srli t4, t4, 63
	addi a7, t4, -1
	addi t0, s5, 2047
	ld t0, 129(t0)
	and t0, t0, a7
	addi s5, s5, 2047
	sd t0, 129(s5)
	addi s5, s5, -2047
	addi a0, s5, 2047
	ld a0, 129(a0)
	andi a0, a0, 1
	ld ra, 24(s5)
	ld s2, 16(s5)
	ld s1, 8(s5)
	ld s3, 32(s5)
	ld s5, 0(s5)
	addi sp, sp, 80
	addi t0, zero, 0
	addi sp, sp, -80
	ld zero, 0(sp)
	addi t1, sp, 0
	sd t0, 0(t1)
	sd t0, 8(t1)
	sd t0, 16(t1)
	sd t0, 24(t1)
	sd t0, 32(t1)
	sd t0, 40(t1)
	sd t0, 48(t1)
	sd t0, 56(t1)
	sd t0, 64(t1)
	sd t0, 72(t1)
	addi sp, sp, 80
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

vg_ecdsa_p384_sign:
	.option push
	.option arch, +m, +c
	addi sp, sp, -16
	sd ra, 8(sp)
	sd s0, 0(sp)
	addi s0, sp, 16
	addi sp, sp, -512
	ld zero, 0(sp)
	addi t0, sp, 0
	sd ra, 0(t0)
	sd s5, 8(t0)
	sd s1, 16(t0)
	sd s2, 24(t0)
	sd s3, 32(t0)
	sd s4, 40(t0)
	sd s10, 48(t0)
	sd s6, 56(t0)
	sd s7, 64(t0)
	sd s8, 72(t0)
	sd s9, 80(t0)
	addi s1, t0, 0
	addi s2, a0, 0
	addi s3, a1, 0
	addi s4, a2, 0
	addi s5, a4, 0
	addi s6, a5, 0
	ld s7, 32(a5)
	ld s8, 40(a5)
	addi t0, zero, 0
	sd t0, 232(s1)
	sd t0, 240(s1)
	sd t0, 248(s1)
	sd t0, 256(s1)
	sd t0, 264(s1)
	sd t0, 272(s1)
	sd t0, 280(s1)
	sd t0, 288(s1)
	sd t0, 296(s1)
	addi t1, zero, 48
	sub t2, s7, t1
	srli t3, t2, 63
	addi t4, zero, 0
	sub t3, t4, t3
	and t2, t2, t3
	add a6, t1, t2
	addi a4, s4, 0
	addi a5, s1, 280
	sub a5, a5, a6
20:
	lbu t1, 0(a4)
	sb t1, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 20b
	lbu t0, 232(s1)
	slli t0, t0, 8
	lbu t1, 233(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 234(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 235(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 236(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 237(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 238(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 239(s1)
	or t0, t0, t1
	sd t0, 40(s5)
	lbu t0, 240(s1)
	slli t0, t0, 8
	lbu t1, 241(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 242(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 243(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 244(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 245(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 246(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 247(s1)
	or t0, t0, t1
	sd t0, 32(s5)
	lbu t0, 248(s1)
	slli t0, t0, 8
	lbu t1, 249(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 250(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 251(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 252(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 253(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 254(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 255(s1)
	or t0, t0, t1
	sd t0, 24(s5)
	lbu t0, 256(s1)
	slli t0, t0, 8
	lbu t1, 257(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 258(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 259(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 260(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 261(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 262(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 263(s1)
	or t0, t0, t1
	sd t0, 16(s5)
	lbu t0, 264(s1)
	slli t0, t0, 8
	lbu t1, 265(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 266(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 267(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 268(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 269(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 270(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 271(s1)
	or t0, t0, t1
	sd t0, 8(s5)
	lbu t0, 272(s1)
	slli t0, t0, 8
	lbu t1, 273(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 274(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 275(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 276(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 277(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 278(s1)
	or t0, t0, t1
	slli t0, t0, 8
	lbu t1, 279(s1)
	or t0, t0, t1
	sd t0, 0(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 48(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 56(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 64(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 72(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 80(s5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	add t0, t0, t1
	sd t0, 88(s5)
	addi a0, s5, 0
	addi a1, zero, 96
	addi a2, zero, 0
	addi a3, zero, 48
	call {vg_p384_add_mod_n}
	addi a7, zero, -1
	ld t0, 136(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 304(s1)
	srli t1, t0, 48
	sb t1, 305(s1)
	srli t1, t0, 40
	sb t1, 306(s1)
	srli t1, t0, 32
	sb t1, 307(s1)
	srli t1, t0, 24
	sb t1, 308(s1)
	srli t1, t0, 16
	sb t1, 309(s1)
	srli t1, t0, 8
	sb t1, 310(s1)
	srli t1, t0, 0
	sb t1, 311(s1)
	ld t0, 128(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 312(s1)
	srli t1, t0, 48
	sb t1, 313(s1)
	srli t1, t0, 40
	sb t1, 314(s1)
	srli t1, t0, 32
	sb t1, 315(s1)
	srli t1, t0, 24
	sb t1, 316(s1)
	srli t1, t0, 16
	sb t1, 317(s1)
	srli t1, t0, 8
	sb t1, 318(s1)
	srli t1, t0, 0
	sb t1, 319(s1)
	ld t0, 120(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 320(s1)
	srli t1, t0, 48
	sb t1, 321(s1)
	srli t1, t0, 40
	sb t1, 322(s1)
	srli t1, t0, 32
	sb t1, 323(s1)
	srli t1, t0, 24
	sb t1, 324(s1)
	srli t1, t0, 16
	sb t1, 325(s1)
	srli t1, t0, 8
	sb t1, 326(s1)
	srli t1, t0, 0
	sb t1, 327(s1)
	ld t0, 112(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 328(s1)
	srli t1, t0, 48
	sb t1, 329(s1)
	srli t1, t0, 40
	sb t1, 330(s1)
	srli t1, t0, 32
	sb t1, 331(s1)
	srli t1, t0, 24
	sb t1, 332(s1)
	srli t1, t0, 16
	sb t1, 333(s1)
	srli t1, t0, 8
	sb t1, 334(s1)
	srli t1, t0, 0
	sb t1, 335(s1)
	ld t0, 104(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 336(s1)
	srli t1, t0, 48
	sb t1, 337(s1)
	srli t1, t0, 40
	sb t1, 338(s1)
	srli t1, t0, 32
	sb t1, 339(s1)
	srli t1, t0, 24
	sb t1, 340(s1)
	srli t1, t0, 16
	sb t1, 341(s1)
	srli t1, t0, 8
	sb t1, 342(s1)
	srli t1, t0, 0
	sb t1, 343(s1)
	ld t0, 96(s5)
	and t0, t0, a7
	srli t1, t0, 56
	sb t1, 344(s1)
	srli t1, t0, 48
	sb t1, 345(s1)
	srli t1, t0, 40
	sb t1, 346(s1)
	srli t1, t0, 32
	sb t1, 347(s1)
	srli t1, t0, 24
	sb t1, 348(s1)
	srli t1, t0, 16
	sb t1, 349(s1)
	srli t1, t0, 8
	sb t1, 350(s1)
	srli t1, t0, 0
	sb t1, 351(s1)
	addi t0, zero, 257
	slli t1, t0, 16
	or t0, t0, t1
	slli t1, t0, 32
	or t0, t0, t1
	addi t1, zero, 0
	sd t1, 96(s1)
	sd t0, 160(s1)
	sd t1, 104(s1)
	sd t0, 168(s1)
	sd t1, 112(s1)
	sd t0, 176(s1)
	sd t1, 120(s1)
	sd t0, 184(s1)
	sd t1, 128(s1)
	sd t0, 192(s1)
	sd t1, 136(s1)
	sd t0, 200(s1)
	sd t1, 144(s1)
	sd t0, 208(s1)
	sd t1, 152(s1)
	sd t0, 216(s1)
	add t0, s1, s7
	addi t1, zero, 0
	sb t1, 160(t0)
	addi a0, s5, 0
	addi a1, s5, 192
	addi a2, s1, 96
	addi a3, s7, 0
	ld t1, 0(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s8, 0
	addi a2, s1, 160
	addi a3, s7, 1
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	add a1, s8, s7
	addi a1, a1, 1
	addi a2, s3, 0
	addi a3, zero, 48
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	add a1, s8, s7
	addi a1, a1, 49
	addi a2, s1, 304
	addi a3, zero, 48
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	add a2, s8, s7
	addi a2, a2, 97
	addi a3, s1, 96
	ld t1, 16(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	addi a2, s1, 96
	addi a3, s7, 0
	ld t1, 0(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s8, 0
	addi a2, s1, 160
	addi a3, s7, 0
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	add a2, s8, s7
	addi a2, a2, 0
	addi a3, s1, 160
	ld t1, 16(s6)
	jalr ra, 0(t1)
	add t0, s1, s7
	addi t1, zero, 1
	sb t1, 160(t0)
	addi a0, s5, 0
	addi a1, s5, 192
	addi a2, s1, 96
	addi a3, s7, 0
	ld t1, 0(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s8, 0
	addi a2, s1, 160
	addi a3, s7, 1
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	add a1, s8, s7
	addi a1, a1, 1
	addi a2, s3, 0
	addi a3, zero, 48
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	add a1, s8, s7
	addi a1, a1, 49
	addi a2, s1, 304
	addi a3, zero, 48
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	add a2, s8, s7
	addi a2, a2, 97
	addi a3, s1, 96
	ld t1, 16(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	addi a2, s1, 96
	addi a3, s7, 0
	ld t1, 0(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s8, 0
	addi a2, s1, 160
	addi a3, s7, 0
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	add a2, s8, s7
	addi a2, a2, 0
	addi a3, s1, 160
	ld t1, 16(s6)
	jalr ra, 0(t1)
	addi s10, zero, 8
21:
	addi s9, zero, 0
22:
	addi a0, s5, 0
	addi a1, s5, 192
	addi a2, s1, 96
	addi a3, s7, 0
	ld t1, 0(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s8, 0
	addi a2, s1, 160
	addi a3, s7, 0
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	add a2, s8, s7
	addi a2, a2, 0
	addi a3, s1, 160
	ld t1, 16(s6)
	jalr ra, 0(t1)
	addi a4, s1, 160
	addi a5, s1, 368
	add a5, a5, s9
	addi a6, s7, 0
23:
	lbu t1, 0(a4)
	sb t1, 0(a5)
	addi a4, a4, 1
	addi a5, a5, 1
	addi a6, a6, -1
	bnez a6, 23b
	add s9, s9, s7
	addi t0, zero, 48
	sltu t6, s9, t0
	bnez t6, 22b
	addi a0, s2, 0
	addi a1, s3, 0
	addi a2, s1, 232
	addi a3, s1, 368
	addi a4, s5, 0
	call {vg_ecdsa_p384_sign_k}
	addi s10, s10, -1
	andi t0, a0, 1
	addi t0, t0, -1
	and t6, t0, s10
	bnez t6, 24f
	addi t6, zero, 0
	j 25f
24:
	add t0, s1, s7
	addi t1, zero, 0
	sb t1, 160(t0)
	addi a0, s5, 0
	addi a1, s5, 192
	addi a2, s1, 96
	addi a3, s7, 0
	ld t1, 0(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s8, 0
	addi a2, s1, 160
	addi a3, s7, 1
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	add a2, s8, s7
	addi a2, a2, 1
	addi a3, s1, 96
	ld t1, 16(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	addi a2, s1, 96
	addi a3, s7, 0
	ld t1, 0(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s8, 0
	addi a2, s1, 160
	addi a3, s7, 0
	ld t1, 8(s6)
	jalr ra, 0(t1)
	addi a0, s5, 0
	addi a1, s5, 192
	add a2, s8, s7
	addi a2, a2, 0
	addi a3, s1, 160
	ld t1, 16(s6)
	jalr ra, 0(t1)
	addi t6, zero, 1
25:
	bnez t6, 21b
	addi t0, zero, 0
	sd t0, 96(s1)
	sd t0, 104(s1)
	sd t0, 112(s1)
	sd t0, 120(s1)
	sd t0, 128(s1)
	sd t0, 136(s1)
	sd t0, 144(s1)
	sd t0, 152(s1)
	sd t0, 160(s1)
	sd t0, 168(s1)
	sd t0, 176(s1)
	sd t0, 184(s1)
	sd t0, 192(s1)
	sd t0, 200(s1)
	sd t0, 208(s1)
	sd t0, 216(s1)
	sd t0, 224(s1)
	sd t0, 232(s1)
	sd t0, 240(s1)
	sd t0, 248(s1)
	sd t0, 256(s1)
	sd t0, 264(s1)
	sd t0, 272(s1)
	sd t0, 280(s1)
	sd t0, 288(s1)
	sd t0, 296(s1)
	sd t0, 304(s1)
	sd t0, 312(s1)
	sd t0, 320(s1)
	sd t0, 328(s1)
	sd t0, 336(s1)
	sd t0, 344(s1)
	sd t0, 352(s1)
	sd t0, 360(s1)
	sd t0, 368(s1)
	sd t0, 376(s1)
	sd t0, 384(s1)
	sd t0, 392(s1)
	sd t0, 400(s1)
	sd t0, 408(s1)
	sd t0, 416(s1)
	sd t0, 424(s1)
	sd t0, 432(s1)
	sd t0, 440(s1)
	sd t0, 448(s1)
	sd t0, 456(s1)
	sd t0, 464(s1)
	sd t0, 472(s1)
	sd t0, 480(s1)
	sd t0, 488(s1)
	sd t0, 496(s1)
	ld ra, 0(s1)
	ld s5, 8(s1)
	ld s2, 24(s1)
	ld s3, 32(s1)
	ld s4, 40(s1)
	ld s10, 48(s1)
	ld s6, 56(s1)
	ld s7, 64(s1)
	ld s8, 72(s1)
	ld s9, 80(s1)
	ld s1, 16(s1)
	addi sp, sp, 512
	addi t0, zero, 0
	addi sp, sp, -1024
	ld zero, 0(sp)
	addi t1, sp, 0
	addi t2, zero, 16
26:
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
	bnez t2, 26b
	addi sp, sp, 1024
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
