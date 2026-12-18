// The functions of `src/internal/vg_slhdsa_sha2_thash4_n16.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_thash4_n16:
	.option push
	.option arch, +m, +c
	sd s2, 848(a4)
	sd s3, 856(a4)
	sd s4, 864(a4)
	sd s5, 872(a4)
	sd s6, 880(a4)
	sd ra, 888(a4)
	addi s2, a4, 0
	addi s3, a0, 0
	addi s4, a1, 0
	addi s5, a2, 0
	addi s6, a2, 46
	srli s6, s6, 6
	addi t0, zero, 0
	addi t4, s2, 0
	slli t2, s6, 3
20:
	sd t0, 0(t4)
	addi t4, t4, 8
	addi t2, t2, -1
	bnez t2, 20b
	add t4, s2, s5
	addi t4, t4, -26
	addi t0, zero, 128
	sb t0, 0(t4)
	slli t4, s6, 6
	add t4, s2, t4
	addi t4, t4, -8
	addi t0, s5, 38
	slli t0, t0, 3
	srli t2, t0, 56
	sb t2, 0(t4)
	srli t2, t0, 48
	sb t2, 1(t4)
	srli t2, t0, 40
	sb t2, 2(t4)
	srli t2, t0, 32
	sb t2, 3(t4)
	srli t2, t0, 24
	sb t2, 4(t4)
	srli t2, t0, 16
	sb t2, 5(t4)
	srli t2, t0, 8
	sb t2, 6(t4)
	srli t2, t0, 0
	sb t2, 7(t4)
	ld t0, 1408(s2)
	sd t0, 704(s2)
	ld t0, 1416(s2)
	sd t0, 712(s2)
	ld t0, 1424(s2)
	sd t0, 720(s2)
	ld t0, 1432(s2)
	sd t0, 728(s2)
	lbu t0, 19(s3)
	sb t0, 0(s2)
	lbu t0, 24(s3)
	sb t0, 1(s2)
	lbu t0, 25(s3)
	sb t0, 2(s2)
	lbu t0, 26(s3)
	sb t0, 3(s2)
	lbu t0, 27(s3)
	sb t0, 4(s2)
	lbu t0, 28(s3)
	sb t0, 5(s2)
	lbu t0, 29(s3)
	sb t0, 6(s2)
	lbu t0, 30(s3)
	sb t0, 7(s2)
	lbu t0, 31(s3)
	sb t0, 8(s2)
	lbu t0, 35(s3)
	sb t0, 9(s2)
	lbu t0, 36(s3)
	sb t0, 10(s2)
	lbu t0, 37(s3)
	sb t0, 11(s2)
	lbu t0, 38(s3)
	sb t0, 12(s2)
	lbu t0, 39(s3)
	sb t0, 13(s2)
	lbu t0, 40(s3)
	sb t0, 14(s2)
	lbu t0, 41(s3)
	sb t0, 15(s2)
	lbu t0, 42(s3)
	sb t0, 16(s2)
	lbu t0, 43(s3)
	sb t0, 17(s2)
	lbu t0, 44(s3)
	sb t0, 18(s2)
	lbu t0, 45(s3)
	sb t0, 19(s2)
	lbu t0, 46(s3)
	sb t0, 20(s2)
	lbu t0, 47(s3)
	sb t0, 21(s2)
	addi t2, s5, -48
	srli t2, t2, 3
	addi t3, s3, 48
	addi t4, s2, 22
21:
	ld t0, 0(t3)
	sh t0, 0(t4)
	srli t1, t0, 16
	sh t1, 2(t4)
	srli t1, t0, 32
	sh t1, 4(t4)
	srli t1, t0, 48
	sh t1, 6(t4)
	addi t3, t3, 8
	addi t4, t4, 8
	addi t2, t2, -1
	bnez t2, 21b
	addi a0, s2, 704
	addi a1, s2, 0
	addi a2, s6, 0
	addi a3, s2, 768
	call {vg_sha256_compress}
	lwu t0, 704(s2)
	srli t1, t0, 24
	sb t1, 48(s3)
	srli t1, t0, 16
	sb t1, 49(s3)
	srli t1, t0, 8
	sb t1, 50(s3)
	srli t1, t0, 0
	sb t1, 51(s3)
	lwu t0, 708(s2)
	srli t1, t0, 24
	sb t1, 52(s3)
	srli t1, t0, 16
	sb t1, 53(s3)
	srli t1, t0, 8
	sb t1, 54(s3)
	srli t1, t0, 0
	sb t1, 55(s3)
	lwu t0, 712(s2)
	srli t1, t0, 24
	sb t1, 56(s3)
	srli t1, t0, 16
	sb t1, 57(s3)
	srli t1, t0, 8
	sb t1, 58(s3)
	srli t1, t0, 0
	sb t1, 59(s3)
	lwu t0, 716(s2)
	srli t1, t0, 24
	sb t1, 60(s3)
	srli t1, t0, 16
	sb t1, 61(s3)
	srli t1, t0, 8
	sb t1, 62(s3)
	srli t1, t0, 0
	sb t1, 63(s3)
	add s3, s3, s4
	ld t0, 1408(s2)
	sd t0, 704(s2)
	ld t0, 1416(s2)
	sd t0, 712(s2)
	ld t0, 1424(s2)
	sd t0, 720(s2)
	ld t0, 1432(s2)
	sd t0, 728(s2)
	lbu t0, 19(s3)
	sb t0, 0(s2)
	lbu t0, 24(s3)
	sb t0, 1(s2)
	lbu t0, 25(s3)
	sb t0, 2(s2)
	lbu t0, 26(s3)
	sb t0, 3(s2)
	lbu t0, 27(s3)
	sb t0, 4(s2)
	lbu t0, 28(s3)
	sb t0, 5(s2)
	lbu t0, 29(s3)
	sb t0, 6(s2)
	lbu t0, 30(s3)
	sb t0, 7(s2)
	lbu t0, 31(s3)
	sb t0, 8(s2)
	lbu t0, 35(s3)
	sb t0, 9(s2)
	lbu t0, 36(s3)
	sb t0, 10(s2)
	lbu t0, 37(s3)
	sb t0, 11(s2)
	lbu t0, 38(s3)
	sb t0, 12(s2)
	lbu t0, 39(s3)
	sb t0, 13(s2)
	lbu t0, 40(s3)
	sb t0, 14(s2)
	lbu t0, 41(s3)
	sb t0, 15(s2)
	lbu t0, 42(s3)
	sb t0, 16(s2)
	lbu t0, 43(s3)
	sb t0, 17(s2)
	lbu t0, 44(s3)
	sb t0, 18(s2)
	lbu t0, 45(s3)
	sb t0, 19(s2)
	lbu t0, 46(s3)
	sb t0, 20(s2)
	lbu t0, 47(s3)
	sb t0, 21(s2)
	addi t2, s5, -48
	srli t2, t2, 3
	addi t3, s3, 48
	addi t4, s2, 22
22:
	ld t0, 0(t3)
	sh t0, 0(t4)
	srli t1, t0, 16
	sh t1, 2(t4)
	srli t1, t0, 32
	sh t1, 4(t4)
	srli t1, t0, 48
	sh t1, 6(t4)
	addi t3, t3, 8
	addi t4, t4, 8
	addi t2, t2, -1
	bnez t2, 22b
	addi a0, s2, 704
	addi a1, s2, 0
	addi a2, s6, 0
	addi a3, s2, 768
	call {vg_sha256_compress}
	lwu t0, 704(s2)
	srli t1, t0, 24
	sb t1, 48(s3)
	srli t1, t0, 16
	sb t1, 49(s3)
	srli t1, t0, 8
	sb t1, 50(s3)
	srli t1, t0, 0
	sb t1, 51(s3)
	lwu t0, 708(s2)
	srli t1, t0, 24
	sb t1, 52(s3)
	srli t1, t0, 16
	sb t1, 53(s3)
	srli t1, t0, 8
	sb t1, 54(s3)
	srli t1, t0, 0
	sb t1, 55(s3)
	lwu t0, 712(s2)
	srli t1, t0, 24
	sb t1, 56(s3)
	srli t1, t0, 16
	sb t1, 57(s3)
	srli t1, t0, 8
	sb t1, 58(s3)
	srli t1, t0, 0
	sb t1, 59(s3)
	lwu t0, 716(s2)
	srli t1, t0, 24
	sb t1, 60(s3)
	srli t1, t0, 16
	sb t1, 61(s3)
	srli t1, t0, 8
	sb t1, 62(s3)
	srli t1, t0, 0
	sb t1, 63(s3)
	add s3, s3, s4
	ld t0, 1408(s2)
	sd t0, 704(s2)
	ld t0, 1416(s2)
	sd t0, 712(s2)
	ld t0, 1424(s2)
	sd t0, 720(s2)
	ld t0, 1432(s2)
	sd t0, 728(s2)
	lbu t0, 19(s3)
	sb t0, 0(s2)
	lbu t0, 24(s3)
	sb t0, 1(s2)
	lbu t0, 25(s3)
	sb t0, 2(s2)
	lbu t0, 26(s3)
	sb t0, 3(s2)
	lbu t0, 27(s3)
	sb t0, 4(s2)
	lbu t0, 28(s3)
	sb t0, 5(s2)
	lbu t0, 29(s3)
	sb t0, 6(s2)
	lbu t0, 30(s3)
	sb t0, 7(s2)
	lbu t0, 31(s3)
	sb t0, 8(s2)
	lbu t0, 35(s3)
	sb t0, 9(s2)
	lbu t0, 36(s3)
	sb t0, 10(s2)
	lbu t0, 37(s3)
	sb t0, 11(s2)
	lbu t0, 38(s3)
	sb t0, 12(s2)
	lbu t0, 39(s3)
	sb t0, 13(s2)
	lbu t0, 40(s3)
	sb t0, 14(s2)
	lbu t0, 41(s3)
	sb t0, 15(s2)
	lbu t0, 42(s3)
	sb t0, 16(s2)
	lbu t0, 43(s3)
	sb t0, 17(s2)
	lbu t0, 44(s3)
	sb t0, 18(s2)
	lbu t0, 45(s3)
	sb t0, 19(s2)
	lbu t0, 46(s3)
	sb t0, 20(s2)
	lbu t0, 47(s3)
	sb t0, 21(s2)
	addi t2, s5, -48
	srli t2, t2, 3
	addi t3, s3, 48
	addi t4, s2, 22
23:
	ld t0, 0(t3)
	sh t0, 0(t4)
	srli t1, t0, 16
	sh t1, 2(t4)
	srli t1, t0, 32
	sh t1, 4(t4)
	srli t1, t0, 48
	sh t1, 6(t4)
	addi t3, t3, 8
	addi t4, t4, 8
	addi t2, t2, -1
	bnez t2, 23b
	addi a0, s2, 704
	addi a1, s2, 0
	addi a2, s6, 0
	addi a3, s2, 768
	call {vg_sha256_compress}
	lwu t0, 704(s2)
	srli t1, t0, 24
	sb t1, 48(s3)
	srli t1, t0, 16
	sb t1, 49(s3)
	srli t1, t0, 8
	sb t1, 50(s3)
	srli t1, t0, 0
	sb t1, 51(s3)
	lwu t0, 708(s2)
	srli t1, t0, 24
	sb t1, 52(s3)
	srli t1, t0, 16
	sb t1, 53(s3)
	srli t1, t0, 8
	sb t1, 54(s3)
	srli t1, t0, 0
	sb t1, 55(s3)
	lwu t0, 712(s2)
	srli t1, t0, 24
	sb t1, 56(s3)
	srli t1, t0, 16
	sb t1, 57(s3)
	srli t1, t0, 8
	sb t1, 58(s3)
	srli t1, t0, 0
	sb t1, 59(s3)
	lwu t0, 716(s2)
	srli t1, t0, 24
	sb t1, 60(s3)
	srli t1, t0, 16
	sb t1, 61(s3)
	srli t1, t0, 8
	sb t1, 62(s3)
	srli t1, t0, 0
	sb t1, 63(s3)
	add s3, s3, s4
	ld t0, 1408(s2)
	sd t0, 704(s2)
	ld t0, 1416(s2)
	sd t0, 712(s2)
	ld t0, 1424(s2)
	sd t0, 720(s2)
	ld t0, 1432(s2)
	sd t0, 728(s2)
	lbu t0, 19(s3)
	sb t0, 0(s2)
	lbu t0, 24(s3)
	sb t0, 1(s2)
	lbu t0, 25(s3)
	sb t0, 2(s2)
	lbu t0, 26(s3)
	sb t0, 3(s2)
	lbu t0, 27(s3)
	sb t0, 4(s2)
	lbu t0, 28(s3)
	sb t0, 5(s2)
	lbu t0, 29(s3)
	sb t0, 6(s2)
	lbu t0, 30(s3)
	sb t0, 7(s2)
	lbu t0, 31(s3)
	sb t0, 8(s2)
	lbu t0, 35(s3)
	sb t0, 9(s2)
	lbu t0, 36(s3)
	sb t0, 10(s2)
	lbu t0, 37(s3)
	sb t0, 11(s2)
	lbu t0, 38(s3)
	sb t0, 12(s2)
	lbu t0, 39(s3)
	sb t0, 13(s2)
	lbu t0, 40(s3)
	sb t0, 14(s2)
	lbu t0, 41(s3)
	sb t0, 15(s2)
	lbu t0, 42(s3)
	sb t0, 16(s2)
	lbu t0, 43(s3)
	sb t0, 17(s2)
	lbu t0, 44(s3)
	sb t0, 18(s2)
	lbu t0, 45(s3)
	sb t0, 19(s2)
	lbu t0, 46(s3)
	sb t0, 20(s2)
	lbu t0, 47(s3)
	sb t0, 21(s2)
	addi t2, s5, -48
	srli t2, t2, 3
	addi t3, s3, 48
	addi t4, s2, 22
24:
	ld t0, 0(t3)
	sh t0, 0(t4)
	srli t1, t0, 16
	sh t1, 2(t4)
	srli t1, t0, 32
	sh t1, 4(t4)
	srli t1, t0, 48
	sh t1, 6(t4)
	addi t3, t3, 8
	addi t4, t4, 8
	addi t2, t2, -1
	bnez t2, 24b
	addi a0, s2, 704
	addi a1, s2, 0
	addi a2, s6, 0
	addi a3, s2, 768
	call {vg_sha256_compress}
	lwu t0, 704(s2)
	srli t1, t0, 24
	sb t1, 48(s3)
	srli t1, t0, 16
	sb t1, 49(s3)
	srli t1, t0, 8
	sb t1, 50(s3)
	srli t1, t0, 0
	sb t1, 51(s3)
	lwu t0, 708(s2)
	srli t1, t0, 24
	sb t1, 52(s3)
	srli t1, t0, 16
	sb t1, 53(s3)
	srli t1, t0, 8
	sb t1, 54(s3)
	srli t1, t0, 0
	sb t1, 55(s3)
	lwu t0, 712(s2)
	srli t1, t0, 24
	sb t1, 56(s3)
	srli t1, t0, 16
	sb t1, 57(s3)
	srli t1, t0, 8
	sb t1, 58(s3)
	srli t1, t0, 0
	sb t1, 59(s3)
	lwu t0, 716(s2)
	srli t1, t0, 24
	sb t1, 60(s3)
	srli t1, t0, 16
	sb t1, 61(s3)
	srli t1, t0, 8
	sb t1, 62(s3)
	srli t1, t0, 0
	sb t1, 63(s3)
	add s3, s3, s4
	ld s3, 856(s2)
	ld s4, 864(s2)
	ld s5, 872(s2)
	ld s6, 880(s2)
	ld ra, 888(s2)
	ld s2, 848(s2)
	ret
	.p2align 6
	.option pop
