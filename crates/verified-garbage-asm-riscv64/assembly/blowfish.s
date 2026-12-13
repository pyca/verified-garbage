// The functions of `src/blowfish.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blowfish_expand_key:
	.option push
	.option arch, +m, +c
	addi sp, sp, -2032
	addi sp, sp, -2032
	addi sp, sp, -112
	addi a7, sp, 0
	lla t1, {VG_BLOWFISH_INIT}
	addi t0, a7, 0
	addi t4, zero, 521
20:
	ld t2, 0(t1)
	sd t2, 0(t0)
	addi t1, t1, 8
	addi t0, t0, 8
	addi t4, t4, -1
	bnez t4, 20b
	addi t1, zero, 0
	addi a6, a7, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
	addi t5, zero, 18
21:
	addi t2, zero, 0
	add t4, a0, t1
	lbu t3, 0(t4)
	slli t2, t2, 8
	or t2, t2, t3
	addi t1, t1, 1
	sub t4, t1, a1
	beqz t4, 22f
	j 23f
22:
	addi t1, zero, 0
23:
	add t4, a0, t1
	lbu t3, 0(t4)
	slli t2, t2, 8
	or t2, t2, t3
	addi t1, t1, 1
	sub t4, t1, a1
	beqz t4, 24f
	j 25f
24:
	addi t1, zero, 0
25:
	add t4, a0, t1
	lbu t3, 0(t4)
	slli t2, t2, 8
	or t2, t2, t3
	addi t1, t1, 1
	sub t4, t1, a1
	beqz t4, 26f
	j 27f
26:
	addi t1, zero, 0
27:
	add t4, a0, t1
	lbu t3, 0(t4)
	slli t2, t2, 8
	or t2, t2, t3
	addi t1, t1, 1
	sub t4, t1, a1
	beqz t4, 28f
	j 29f
28:
	addi t1, zero, 0
29:
	lwu t3, 0(a6)
	xor t3, t3, t2
	sw t3, 0(a6)
	addi a6, a6, 4
	addi t5, t5, -1
	bnez t5, 21b
	addi a3, zero, 0
	addi a4, zero, 0
	addi a1, a7, 2047
	addi a1, a1, 2047
	addi a1, a1, 2
	addi a0, zero, 9
210:
	addi a6, a7, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
211:
	lwu t4, 0(a6)
	xor a3, a3, t4
	slli t1, a3, 32
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
212:
	slli t3, t1, 63
	srai t3, t3, 63
	ld t4, 0(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 256(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 512(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 768(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 62
	srai t3, t3, 63
	ld t4, 8(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 264(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 520(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 776(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 61
	srai t3, t3, 63
	ld t4, 16(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 272(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 528(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 784(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 60
	srai t3, t3, 63
	ld t4, 24(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 280(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 536(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 792(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 59
	srai t3, t3, 63
	ld t4, 32(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 288(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 544(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 800(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 58
	srai t3, t3, 63
	ld t4, 40(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 296(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 552(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 808(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 57
	srai t3, t3, 63
	ld t4, 48(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 304(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 560(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 816(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 56
	srai t3, t3, 63
	ld t4, 56(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 312(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 568(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 824(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 55
	srai t3, t3, 63
	ld t4, 64(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 320(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 576(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 832(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 54
	srai t3, t3, 63
	ld t4, 72(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 328(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 584(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 840(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 53
	srai t3, t3, 63
	ld t4, 80(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 336(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 592(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 848(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 52
	srai t3, t3, 63
	ld t4, 88(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 344(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 600(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 856(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 51
	srai t3, t3, 63
	ld t4, 96(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 352(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 608(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 864(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 50
	srai t3, t3, 63
	ld t4, 104(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 360(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 616(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 872(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 49
	srai t3, t3, 63
	ld t4, 112(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 368(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 624(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 880(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 48
	srai t3, t3, 63
	ld t4, 120(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 376(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 632(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 888(a7)
	and t4, t4, t3
	or t0, t0, t4
	addi a7, a7, 128
	srli t1, t1, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 212b
	addi a7, a7, -256
	srli t3, a3, 24
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	or a5, t2, t2
	addi a7, a7, 1024
	slli t1, a3, 40
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
213:
	slli t3, t1, 63
	srai t3, t3, 63
	ld t4, 0(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 256(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 512(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 768(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 62
	srai t3, t3, 63
	ld t4, 8(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 264(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 520(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 776(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 61
	srai t3, t3, 63
	ld t4, 16(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 272(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 528(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 784(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 60
	srai t3, t3, 63
	ld t4, 24(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 280(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 536(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 792(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 59
	srai t3, t3, 63
	ld t4, 32(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 288(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 544(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 800(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 58
	srai t3, t3, 63
	ld t4, 40(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 296(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 552(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 808(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 57
	srai t3, t3, 63
	ld t4, 48(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 304(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 560(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 816(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 56
	srai t3, t3, 63
	ld t4, 56(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 312(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 568(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 824(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 55
	srai t3, t3, 63
	ld t4, 64(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 320(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 576(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 832(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 54
	srai t3, t3, 63
	ld t4, 72(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 328(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 584(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 840(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 53
	srai t3, t3, 63
	ld t4, 80(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 336(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 592(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 848(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 52
	srai t3, t3, 63
	ld t4, 88(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 344(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 600(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 856(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 51
	srai t3, t3, 63
	ld t4, 96(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 352(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 608(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 864(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 50
	srai t3, t3, 63
	ld t4, 104(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 360(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 616(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 872(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 49
	srai t3, t3, 63
	ld t4, 112(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 368(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 624(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 880(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 48
	srai t3, t3, 63
	ld t4, 120(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 376(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 632(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 888(a7)
	and t4, t4, t3
	or t0, t0, t4
	addi a7, a7, 128
	srli t1, t1, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 213b
	addi a7, a7, -256
	srli t3, a3, 16
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	add a5, a5, t2
	addi a7, a7, 1024
	slli t1, a3, 48
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
214:
	slli t3, t1, 63
	srai t3, t3, 63
	ld t4, 0(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 256(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 512(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 768(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 62
	srai t3, t3, 63
	ld t4, 8(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 264(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 520(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 776(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 61
	srai t3, t3, 63
	ld t4, 16(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 272(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 528(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 784(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 60
	srai t3, t3, 63
	ld t4, 24(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 280(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 536(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 792(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 59
	srai t3, t3, 63
	ld t4, 32(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 288(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 544(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 800(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 58
	srai t3, t3, 63
	ld t4, 40(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 296(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 552(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 808(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 57
	srai t3, t3, 63
	ld t4, 48(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 304(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 560(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 816(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 56
	srai t3, t3, 63
	ld t4, 56(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 312(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 568(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 824(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 55
	srai t3, t3, 63
	ld t4, 64(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 320(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 576(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 832(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 54
	srai t3, t3, 63
	ld t4, 72(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 328(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 584(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 840(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 53
	srai t3, t3, 63
	ld t4, 80(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 336(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 592(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 848(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 52
	srai t3, t3, 63
	ld t4, 88(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 344(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 600(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 856(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 51
	srai t3, t3, 63
	ld t4, 96(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 352(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 608(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 864(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 50
	srai t3, t3, 63
	ld t4, 104(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 360(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 616(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 872(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 49
	srai t3, t3, 63
	ld t4, 112(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 368(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 624(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 880(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 48
	srai t3, t3, 63
	ld t4, 120(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 376(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 632(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 888(a7)
	and t4, t4, t3
	or t0, t0, t4
	addi a7, a7, 128
	srli t1, t1, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 214b
	addi a7, a7, -256
	srli t3, a3, 8
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	xor a5, a5, t2
	addi a7, a7, 1024
	slli t1, a3, 56
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
215:
	slli t3, t1, 63
	srai t3, t3, 63
	ld t4, 0(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 256(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 512(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 768(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 62
	srai t3, t3, 63
	ld t4, 8(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 264(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 520(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 776(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 61
	srai t3, t3, 63
	ld t4, 16(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 272(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 528(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 784(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 60
	srai t3, t3, 63
	ld t4, 24(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 280(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 536(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 792(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 59
	srai t3, t3, 63
	ld t4, 32(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 288(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 544(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 800(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 58
	srai t3, t3, 63
	ld t4, 40(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 296(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 552(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 808(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 57
	srai t3, t3, 63
	ld t4, 48(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 304(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 560(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 816(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 56
	srai t3, t3, 63
	ld t4, 56(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 312(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 568(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 824(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 55
	srai t3, t3, 63
	ld t4, 64(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 320(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 576(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 832(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 54
	srai t3, t3, 63
	ld t4, 72(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 328(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 584(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 840(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 53
	srai t3, t3, 63
	ld t4, 80(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 336(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 592(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 848(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 52
	srai t3, t3, 63
	ld t4, 88(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 344(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 600(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 856(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 51
	srai t3, t3, 63
	ld t4, 96(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 352(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 608(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 864(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 50
	srai t3, t3, 63
	ld t4, 104(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 360(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 616(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 872(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 49
	srai t3, t3, 63
	ld t4, 112(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 368(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 624(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 880(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 48
	srai t3, t3, 63
	ld t4, 120(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 376(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 632(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 888(a7)
	and t4, t4, t3
	or t0, t0, t4
	addi a7, a7, 128
	srli t1, t1, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 215b
	addi a7, a7, -256
	srli t3, a3, 0
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	add a5, a5, t2
	addi a7, a7, -2048
	addi a7, a7, -1024
	xor a4, a4, a5
	or t4, a3, a3
	or a3, a4, a4
	or a4, t4, t4
	addi a6, a6, 4
	sub t4, a6, a7
	addi t4, t4, -2047
	addi t4, t4, -2047
	addi t4, t4, -66
	bnez t4, 211b
	lwu t4, 0(a6)
	xor t4, a3, t4
	lwu a3, 4(a6)
	xor a3, a3, a4
	or a4, t4, t4
	sw a3, 0(a1)
	sw a4, 4(a1)
	addi a1, a1, 8
	addi a0, a0, -1
	bnez a0, 210b
	addi a1, a7, 0
	addi a0, zero, 512
216:
	addi a6, a7, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
217:
	lwu t4, 0(a6)
	xor a3, a3, t4
	slli t1, a3, 32
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
218:
	slli t3, t1, 63
	srai t3, t3, 63
	ld t4, 0(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 256(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 512(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 768(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 62
	srai t3, t3, 63
	ld t4, 8(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 264(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 520(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 776(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 61
	srai t3, t3, 63
	ld t4, 16(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 272(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 528(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 784(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 60
	srai t3, t3, 63
	ld t4, 24(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 280(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 536(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 792(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 59
	srai t3, t3, 63
	ld t4, 32(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 288(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 544(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 800(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 58
	srai t3, t3, 63
	ld t4, 40(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 296(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 552(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 808(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 57
	srai t3, t3, 63
	ld t4, 48(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 304(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 560(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 816(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 56
	srai t3, t3, 63
	ld t4, 56(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 312(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 568(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 824(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 55
	srai t3, t3, 63
	ld t4, 64(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 320(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 576(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 832(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 54
	srai t3, t3, 63
	ld t4, 72(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 328(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 584(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 840(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 53
	srai t3, t3, 63
	ld t4, 80(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 336(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 592(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 848(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 52
	srai t3, t3, 63
	ld t4, 88(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 344(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 600(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 856(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 51
	srai t3, t3, 63
	ld t4, 96(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 352(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 608(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 864(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 50
	srai t3, t3, 63
	ld t4, 104(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 360(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 616(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 872(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 49
	srai t3, t3, 63
	ld t4, 112(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 368(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 624(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 880(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 48
	srai t3, t3, 63
	ld t4, 120(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 376(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 632(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 888(a7)
	and t4, t4, t3
	or t0, t0, t4
	addi a7, a7, 128
	srli t1, t1, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 218b
	addi a7, a7, -256
	srli t3, a3, 24
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	or a5, t2, t2
	addi a7, a7, 1024
	slli t1, a3, 40
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
219:
	slli t3, t1, 63
	srai t3, t3, 63
	ld t4, 0(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 256(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 512(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 768(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 62
	srai t3, t3, 63
	ld t4, 8(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 264(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 520(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 776(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 61
	srai t3, t3, 63
	ld t4, 16(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 272(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 528(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 784(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 60
	srai t3, t3, 63
	ld t4, 24(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 280(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 536(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 792(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 59
	srai t3, t3, 63
	ld t4, 32(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 288(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 544(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 800(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 58
	srai t3, t3, 63
	ld t4, 40(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 296(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 552(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 808(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 57
	srai t3, t3, 63
	ld t4, 48(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 304(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 560(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 816(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 56
	srai t3, t3, 63
	ld t4, 56(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 312(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 568(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 824(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 55
	srai t3, t3, 63
	ld t4, 64(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 320(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 576(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 832(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 54
	srai t3, t3, 63
	ld t4, 72(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 328(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 584(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 840(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 53
	srai t3, t3, 63
	ld t4, 80(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 336(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 592(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 848(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 52
	srai t3, t3, 63
	ld t4, 88(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 344(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 600(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 856(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 51
	srai t3, t3, 63
	ld t4, 96(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 352(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 608(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 864(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 50
	srai t3, t3, 63
	ld t4, 104(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 360(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 616(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 872(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 49
	srai t3, t3, 63
	ld t4, 112(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 368(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 624(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 880(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 48
	srai t3, t3, 63
	ld t4, 120(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 376(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 632(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 888(a7)
	and t4, t4, t3
	or t0, t0, t4
	addi a7, a7, 128
	srli t1, t1, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 219b
	addi a7, a7, -256
	srli t3, a3, 16
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	add a5, a5, t2
	addi a7, a7, 1024
	slli t1, a3, 48
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
220:
	slli t3, t1, 63
	srai t3, t3, 63
	ld t4, 0(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 256(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 512(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 768(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 62
	srai t3, t3, 63
	ld t4, 8(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 264(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 520(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 776(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 61
	srai t3, t3, 63
	ld t4, 16(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 272(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 528(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 784(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 60
	srai t3, t3, 63
	ld t4, 24(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 280(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 536(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 792(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 59
	srai t3, t3, 63
	ld t4, 32(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 288(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 544(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 800(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 58
	srai t3, t3, 63
	ld t4, 40(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 296(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 552(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 808(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 57
	srai t3, t3, 63
	ld t4, 48(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 304(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 560(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 816(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 56
	srai t3, t3, 63
	ld t4, 56(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 312(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 568(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 824(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 55
	srai t3, t3, 63
	ld t4, 64(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 320(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 576(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 832(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 54
	srai t3, t3, 63
	ld t4, 72(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 328(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 584(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 840(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 53
	srai t3, t3, 63
	ld t4, 80(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 336(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 592(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 848(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 52
	srai t3, t3, 63
	ld t4, 88(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 344(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 600(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 856(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 51
	srai t3, t3, 63
	ld t4, 96(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 352(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 608(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 864(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 50
	srai t3, t3, 63
	ld t4, 104(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 360(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 616(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 872(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 49
	srai t3, t3, 63
	ld t4, 112(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 368(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 624(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 880(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 48
	srai t3, t3, 63
	ld t4, 120(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 376(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 632(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 888(a7)
	and t4, t4, t3
	or t0, t0, t4
	addi a7, a7, 128
	srli t1, t1, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 220b
	addi a7, a7, -256
	srli t3, a3, 8
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	xor a5, a5, t2
	addi a7, a7, 1024
	slli t1, a3, 56
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
221:
	slli t3, t1, 63
	srai t3, t3, 63
	ld t4, 0(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 256(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 512(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 768(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 62
	srai t3, t3, 63
	ld t4, 8(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 264(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 520(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 776(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 61
	srai t3, t3, 63
	ld t4, 16(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 272(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 528(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 784(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 60
	srai t3, t3, 63
	ld t4, 24(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 280(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 536(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 792(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 59
	srai t3, t3, 63
	ld t4, 32(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 288(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 544(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 800(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 58
	srai t3, t3, 63
	ld t4, 40(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 296(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 552(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 808(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 57
	srai t3, t3, 63
	ld t4, 48(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 304(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 560(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 816(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 56
	srai t3, t3, 63
	ld t4, 56(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 312(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 568(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 824(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 55
	srai t3, t3, 63
	ld t4, 64(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 320(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 576(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 832(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 54
	srai t3, t3, 63
	ld t4, 72(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 328(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 584(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 840(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 53
	srai t3, t3, 63
	ld t4, 80(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 336(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 592(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 848(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 52
	srai t3, t3, 63
	ld t4, 88(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 344(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 600(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 856(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 51
	srai t3, t3, 63
	ld t4, 96(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 352(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 608(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 864(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 50
	srai t3, t3, 63
	ld t4, 104(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 360(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 616(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 872(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 49
	srai t3, t3, 63
	ld t4, 112(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 368(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 624(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 880(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 48
	srai t3, t3, 63
	ld t4, 120(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 376(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 632(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 888(a7)
	and t4, t4, t3
	or t0, t0, t4
	addi a7, a7, 128
	srli t1, t1, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 221b
	addi a7, a7, -256
	srli t3, a3, 0
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	add a5, a5, t2
	addi a7, a7, -2048
	addi a7, a7, -1024
	xor a4, a4, a5
	or t4, a3, a3
	or a3, a4, a4
	or a4, t4, t4
	addi a6, a6, 4
	sub t4, a6, a7
	addi t4, t4, -2047
	addi t4, t4, -2047
	addi t4, t4, -66
	bnez t4, 217b
	lwu t4, 0(a6)
	xor t4, a3, t4
	lwu a3, 4(a6)
	xor a3, a3, a4
	or a4, t4, t4
	sb a3, 0(a1)
	srliw t4, a3, 8
	sb t4, 256(a1)
	srliw t4, a3, 16
	sb t4, 512(a1)
	srliw t4, a3, 24
	sb t4, 768(a1)
	sb a4, 1(a1)
	srliw t4, a4, 8
	sb t4, 257(a1)
	srliw t4, a4, 16
	sb t4, 513(a1)
	srliw t4, a4, 24
	sb t4, 769(a1)
	addi a1, a1, 2
	sub t4, a1, a7
	slli t4, t4, 56
	beqz t4, 222f
	j 223f
222:
	addi a1, a1, 768
223:
	addi a0, a0, -1
	bnez a0, 216b
	addi t0, a7, 0
	addi t4, zero, 1042
	slli t4, t4, 2
224:
	lbu t1, 0(t0)
	sb t1, 0(a2)
	addi t0, t0, 1
	addi a2, a2, 1
	addi t4, t4, -1
	bnez t4, 224b
	addi t1, zero, 0
	addi t0, a7, 0
	addi t4, zero, 522
225:
	sd t1, 0(t0)
	addi t0, t0, 8
	addi t4, t4, -1
	bnez t4, 225b
	addi sp, sp, 112
	addi sp, sp, 2032
	addi sp, sp, 2032
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	addi t1, sp, 0
	addi t2, zero, 32
226:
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
	bnez t2, 226b
	addi sp, sp, -2032
	addi sp, sp, -16
	addi t1, sp, 0
	addi t2, zero, 32
227:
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
	bnez t2, 227b
	addi sp, sp, -80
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
	ret
	.p2align 6
	.option pop

vg_blowfish_ecb_encrypt:
	.option push
	.option arch, +m, +c
	beqz a2, 20f
	addi sp, sp, -80
	addi t0, sp, 0
	sd s1, 0(t0)
	sd s2, 8(t0)
	sd s3, 16(t0)
	sd s4, 24(t0)
	sd s5, 32(t0)
	sd s6, 40(t0)
	sd s7, 48(t0)
	sd s8, 56(t0)
	sd s9, 64(t0)
	sd s10, 72(t0)
	addi sp, sp, -2032
	addi sp, sp, -2032
	addi sp, sp, -112
	addi a7, sp, 0
	addi t0, a7, 0
	addi t4, zero, 1042
	slli t4, t4, 2
21:
	lbu t1, 0(a0)
	sb t1, 0(t0)
	addi a0, a0, 1
	addi t0, t0, 1
	addi t4, t4, -1
	bnez t4, 21b
	srli t1, a2, 1
	beqz t1, 22f
23:
	lbu a3, 0(a1)
	slli a3, a3, 24
	lbu t4, 1(a1)
	slli t4, t4, 16
	or a3, a3, t4
	lbu t4, 2(a1)
	slli t4, t4, 8
	or a3, a3, t4
	lbu t4, 3(a1)
	or a3, a3, t4
	lbu a4, 4(a1)
	slli a4, a4, 24
	lbu t4, 5(a1)
	slli t4, t4, 16
	or a4, a4, t4
	lbu t4, 6(a1)
	slli t4, t4, 8
	or a4, a4, t4
	lbu t4, 7(a1)
	or a4, a4, t4
	lbu s1, 8(a1)
	slli s1, s1, 24
	lbu t4, 9(a1)
	slli t4, t4, 16
	or s1, s1, t4
	lbu t4, 10(a1)
	slli t4, t4, 8
	or s1, s1, t4
	lbu t4, 11(a1)
	or s1, s1, t4
	lbu s2, 12(a1)
	slli s2, s2, 24
	lbu t4, 13(a1)
	slli t4, t4, 16
	or s2, s2, t4
	lbu t4, 14(a1)
	slli t4, t4, 8
	or s2, s2, t4
	lbu t4, 15(a1)
	or s2, s2, t4
	addi a6, a7, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
24:
	lwu t4, 0(a6)
	xor a3, a3, t4
	xor s1, s1, t4
	slli t1, a3, 32
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	slli s4, s1, 32
	srli s4, s4, 59
	addi s5, zero, 1
	sll s4, s5, s4
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
	addi s6, zero, 0
	addi s7, zero, 0
	addi s8, zero, 0
	addi s9, zero, 0
25:
	slli t3, t1, 63
	srai t3, t3, 63
	slli s5, s4, 63
	srai s5, s5, 63
	ld t4, 0(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 256(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 512(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 768(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 62
	srai t3, t3, 63
	slli s5, s4, 62
	srai s5, s5, 63
	ld t4, 8(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 264(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 520(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 776(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 61
	srai t3, t3, 63
	slli s5, s4, 61
	srai s5, s5, 63
	ld t4, 16(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 272(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 528(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 784(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 60
	srai t3, t3, 63
	slli s5, s4, 60
	srai s5, s5, 63
	ld t4, 24(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 280(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 536(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 792(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 59
	srai t3, t3, 63
	slli s5, s4, 59
	srai s5, s5, 63
	ld t4, 32(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 288(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 544(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 800(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 58
	srai t3, t3, 63
	slli s5, s4, 58
	srai s5, s5, 63
	ld t4, 40(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 296(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 552(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 808(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 57
	srai t3, t3, 63
	slli s5, s4, 57
	srai s5, s5, 63
	ld t4, 48(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 304(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 560(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 816(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 56
	srai t3, t3, 63
	slli s5, s4, 56
	srai s5, s5, 63
	ld t4, 56(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 312(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 568(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 824(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 55
	srai t3, t3, 63
	slli s5, s4, 55
	srai s5, s5, 63
	ld t4, 64(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 320(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 576(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 832(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 54
	srai t3, t3, 63
	slli s5, s4, 54
	srai s5, s5, 63
	ld t4, 72(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 328(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 584(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 840(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 53
	srai t3, t3, 63
	slli s5, s4, 53
	srai s5, s5, 63
	ld t4, 80(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 336(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 592(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 848(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 52
	srai t3, t3, 63
	slli s5, s4, 52
	srai s5, s5, 63
	ld t4, 88(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 344(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 600(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 856(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 51
	srai t3, t3, 63
	slli s5, s4, 51
	srai s5, s5, 63
	ld t4, 96(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 352(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 608(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 864(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 50
	srai t3, t3, 63
	slli s5, s4, 50
	srai s5, s5, 63
	ld t4, 104(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 360(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 616(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 872(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 49
	srai t3, t3, 63
	slli s5, s4, 49
	srai s5, s5, 63
	ld t4, 112(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 368(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 624(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 880(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 48
	srai t3, t3, 63
	slli s5, s4, 48
	srai s5, s5, 63
	ld t4, 120(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 376(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 632(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 888(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	addi a7, a7, 128
	srli t1, t1, 16
	srli s4, s4, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 25b
	addi a7, a7, -256
	srli t3, a3, 24
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	srli s5, s1, 24
	andi s5, s5, 7
	slli s5, s5, 3
	srl s6, s6, s5
	andi s6, s6, 255
	srl s7, s7, s5
	andi s7, s7, 255
	slli s7, s7, 8
	srl s8, s8, s5
	andi s8, s8, 255
	slli s8, s8, 16
	srl s9, s9, s5
	andi s9, s9, 255
	slli s9, s9, 24
	or s6, s6, s7
	or s8, s8, s9
	or s6, s6, s8
	or a5, t2, t2
	or s3, s6, s6
	addi a7, a7, 1024
	slli t1, a3, 40
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	slli s4, s1, 40
	srli s4, s4, 59
	addi s5, zero, 1
	sll s4, s5, s4
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
	addi s6, zero, 0
	addi s7, zero, 0
	addi s8, zero, 0
	addi s9, zero, 0
26:
	slli t3, t1, 63
	srai t3, t3, 63
	slli s5, s4, 63
	srai s5, s5, 63
	ld t4, 0(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 256(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 512(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 768(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 62
	srai t3, t3, 63
	slli s5, s4, 62
	srai s5, s5, 63
	ld t4, 8(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 264(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 520(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 776(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 61
	srai t3, t3, 63
	slli s5, s4, 61
	srai s5, s5, 63
	ld t4, 16(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 272(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 528(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 784(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 60
	srai t3, t3, 63
	slli s5, s4, 60
	srai s5, s5, 63
	ld t4, 24(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 280(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 536(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 792(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 59
	srai t3, t3, 63
	slli s5, s4, 59
	srai s5, s5, 63
	ld t4, 32(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 288(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 544(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 800(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 58
	srai t3, t3, 63
	slli s5, s4, 58
	srai s5, s5, 63
	ld t4, 40(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 296(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 552(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 808(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 57
	srai t3, t3, 63
	slli s5, s4, 57
	srai s5, s5, 63
	ld t4, 48(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 304(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 560(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 816(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 56
	srai t3, t3, 63
	slli s5, s4, 56
	srai s5, s5, 63
	ld t4, 56(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 312(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 568(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 824(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 55
	srai t3, t3, 63
	slli s5, s4, 55
	srai s5, s5, 63
	ld t4, 64(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 320(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 576(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 832(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 54
	srai t3, t3, 63
	slli s5, s4, 54
	srai s5, s5, 63
	ld t4, 72(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 328(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 584(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 840(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 53
	srai t3, t3, 63
	slli s5, s4, 53
	srai s5, s5, 63
	ld t4, 80(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 336(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 592(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 848(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 52
	srai t3, t3, 63
	slli s5, s4, 52
	srai s5, s5, 63
	ld t4, 88(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 344(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 600(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 856(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 51
	srai t3, t3, 63
	slli s5, s4, 51
	srai s5, s5, 63
	ld t4, 96(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 352(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 608(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 864(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 50
	srai t3, t3, 63
	slli s5, s4, 50
	srai s5, s5, 63
	ld t4, 104(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 360(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 616(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 872(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 49
	srai t3, t3, 63
	slli s5, s4, 49
	srai s5, s5, 63
	ld t4, 112(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 368(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 624(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 880(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 48
	srai t3, t3, 63
	slli s5, s4, 48
	srai s5, s5, 63
	ld t4, 120(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 376(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 632(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 888(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	addi a7, a7, 128
	srli t1, t1, 16
	srli s4, s4, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 26b
	addi a7, a7, -256
	srli t3, a3, 16
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	srli s5, s1, 16
	andi s5, s5, 7
	slli s5, s5, 3
	srl s6, s6, s5
	andi s6, s6, 255
	srl s7, s7, s5
	andi s7, s7, 255
	slli s7, s7, 8
	srl s8, s8, s5
	andi s8, s8, 255
	slli s8, s8, 16
	srl s9, s9, s5
	andi s9, s9, 255
	slli s9, s9, 24
	or s6, s6, s7
	or s8, s8, s9
	or s6, s6, s8
	add a5, a5, t2
	add s3, s3, s6
	addi a7, a7, 1024
	slli t1, a3, 48
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	slli s4, s1, 48
	srli s4, s4, 59
	addi s5, zero, 1
	sll s4, s5, s4
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
	addi s6, zero, 0
	addi s7, zero, 0
	addi s8, zero, 0
	addi s9, zero, 0
27:
	slli t3, t1, 63
	srai t3, t3, 63
	slli s5, s4, 63
	srai s5, s5, 63
	ld t4, 0(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 256(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 512(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 768(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 62
	srai t3, t3, 63
	slli s5, s4, 62
	srai s5, s5, 63
	ld t4, 8(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 264(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 520(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 776(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 61
	srai t3, t3, 63
	slli s5, s4, 61
	srai s5, s5, 63
	ld t4, 16(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 272(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 528(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 784(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 60
	srai t3, t3, 63
	slli s5, s4, 60
	srai s5, s5, 63
	ld t4, 24(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 280(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 536(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 792(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 59
	srai t3, t3, 63
	slli s5, s4, 59
	srai s5, s5, 63
	ld t4, 32(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 288(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 544(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 800(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 58
	srai t3, t3, 63
	slli s5, s4, 58
	srai s5, s5, 63
	ld t4, 40(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 296(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 552(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 808(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 57
	srai t3, t3, 63
	slli s5, s4, 57
	srai s5, s5, 63
	ld t4, 48(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 304(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 560(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 816(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 56
	srai t3, t3, 63
	slli s5, s4, 56
	srai s5, s5, 63
	ld t4, 56(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 312(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 568(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 824(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 55
	srai t3, t3, 63
	slli s5, s4, 55
	srai s5, s5, 63
	ld t4, 64(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 320(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 576(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 832(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 54
	srai t3, t3, 63
	slli s5, s4, 54
	srai s5, s5, 63
	ld t4, 72(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 328(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 584(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 840(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 53
	srai t3, t3, 63
	slli s5, s4, 53
	srai s5, s5, 63
	ld t4, 80(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 336(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 592(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 848(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 52
	srai t3, t3, 63
	slli s5, s4, 52
	srai s5, s5, 63
	ld t4, 88(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 344(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 600(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 856(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 51
	srai t3, t3, 63
	slli s5, s4, 51
	srai s5, s5, 63
	ld t4, 96(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 352(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 608(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 864(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 50
	srai t3, t3, 63
	slli s5, s4, 50
	srai s5, s5, 63
	ld t4, 104(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 360(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 616(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 872(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 49
	srai t3, t3, 63
	slli s5, s4, 49
	srai s5, s5, 63
	ld t4, 112(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 368(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 624(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 880(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 48
	srai t3, t3, 63
	slli s5, s4, 48
	srai s5, s5, 63
	ld t4, 120(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 376(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 632(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 888(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	addi a7, a7, 128
	srli t1, t1, 16
	srli s4, s4, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 27b
	addi a7, a7, -256
	srli t3, a3, 8
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	srli s5, s1, 8
	andi s5, s5, 7
	slli s5, s5, 3
	srl s6, s6, s5
	andi s6, s6, 255
	srl s7, s7, s5
	andi s7, s7, 255
	slli s7, s7, 8
	srl s8, s8, s5
	andi s8, s8, 255
	slli s8, s8, 16
	srl s9, s9, s5
	andi s9, s9, 255
	slli s9, s9, 24
	or s6, s6, s7
	or s8, s8, s9
	or s6, s6, s8
	xor a5, a5, t2
	xor s3, s3, s6
	addi a7, a7, 1024
	slli t1, a3, 56
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	slli s4, s1, 56
	srli s4, s4, 59
	addi s5, zero, 1
	sll s4, s5, s4
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
	addi s6, zero, 0
	addi s7, zero, 0
	addi s8, zero, 0
	addi s9, zero, 0
28:
	slli t3, t1, 63
	srai t3, t3, 63
	slli s5, s4, 63
	srai s5, s5, 63
	ld t4, 0(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 256(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 512(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 768(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 62
	srai t3, t3, 63
	slli s5, s4, 62
	srai s5, s5, 63
	ld t4, 8(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 264(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 520(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 776(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 61
	srai t3, t3, 63
	slli s5, s4, 61
	srai s5, s5, 63
	ld t4, 16(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 272(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 528(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 784(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 60
	srai t3, t3, 63
	slli s5, s4, 60
	srai s5, s5, 63
	ld t4, 24(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 280(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 536(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 792(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 59
	srai t3, t3, 63
	slli s5, s4, 59
	srai s5, s5, 63
	ld t4, 32(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 288(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 544(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 800(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 58
	srai t3, t3, 63
	slli s5, s4, 58
	srai s5, s5, 63
	ld t4, 40(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 296(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 552(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 808(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 57
	srai t3, t3, 63
	slli s5, s4, 57
	srai s5, s5, 63
	ld t4, 48(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 304(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 560(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 816(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 56
	srai t3, t3, 63
	slli s5, s4, 56
	srai s5, s5, 63
	ld t4, 56(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 312(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 568(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 824(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 55
	srai t3, t3, 63
	slli s5, s4, 55
	srai s5, s5, 63
	ld t4, 64(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 320(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 576(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 832(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 54
	srai t3, t3, 63
	slli s5, s4, 54
	srai s5, s5, 63
	ld t4, 72(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 328(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 584(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 840(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 53
	srai t3, t3, 63
	slli s5, s4, 53
	srai s5, s5, 63
	ld t4, 80(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 336(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 592(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 848(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 52
	srai t3, t3, 63
	slli s5, s4, 52
	srai s5, s5, 63
	ld t4, 88(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 344(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 600(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 856(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 51
	srai t3, t3, 63
	slli s5, s4, 51
	srai s5, s5, 63
	ld t4, 96(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 352(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 608(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 864(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 50
	srai t3, t3, 63
	slli s5, s4, 50
	srai s5, s5, 63
	ld t4, 104(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 360(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 616(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 872(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 49
	srai t3, t3, 63
	slli s5, s4, 49
	srai s5, s5, 63
	ld t4, 112(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 368(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 624(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 880(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 48
	srai t3, t3, 63
	slli s5, s4, 48
	srai s5, s5, 63
	ld t4, 120(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 376(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 632(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 888(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	addi a7, a7, 128
	srli t1, t1, 16
	srli s4, s4, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 28b
	addi a7, a7, -256
	srli t3, a3, 0
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	srli s5, s1, 0
	andi s5, s5, 7
	slli s5, s5, 3
	srl s6, s6, s5
	andi s6, s6, 255
	srl s7, s7, s5
	andi s7, s7, 255
	slli s7, s7, 8
	srl s8, s8, s5
	andi s8, s8, 255
	slli s8, s8, 16
	srl s9, s9, s5
	andi s9, s9, 255
	slli s9, s9, 24
	or s6, s6, s7
	or s8, s8, s9
	or s6, s6, s8
	add a5, a5, t2
	add s3, s3, s6
	addi a7, a7, -2048
	addi a7, a7, -1024
	xor a4, a4, a5
	or t4, a3, a3
	or a3, a4, a4
	or a4, t4, t4
	xor s2, s2, s3
	or t4, s1, s1
	or s1, s2, s2
	or s2, t4, t4
	addi a6, a6, 4
	sub t4, a6, a7
	addi t4, t4, -2047
	addi t4, t4, -2047
	addi t4, t4, -66
	bnez t4, 24b
	lwu t4, 0(a6)
	xor a5, a3, t4
	xor s3, s1, t4
	lwu t4, 4(a6)
	xor a3, t4, a4
	xor s1, t4, s2
	or a4, a5, a5
	or s2, s3, s3
	srli t4, a3, 24
	sb t4, 0(a1)
	srli t4, a3, 16
	sb t4, 1(a1)
	srli t4, a3, 8
	sb t4, 2(a1)
	srli t4, a3, 0
	sb t4, 3(a1)
	srli t4, a4, 24
	sb t4, 4(a1)
	srli t4, a4, 16
	sb t4, 5(a1)
	srli t4, a4, 8
	sb t4, 6(a1)
	srli t4, a4, 0
	sb t4, 7(a1)
	srli t4, s1, 24
	sb t4, 8(a1)
	srli t4, s1, 16
	sb t4, 9(a1)
	srli t4, s1, 8
	sb t4, 10(a1)
	srli t4, s1, 0
	sb t4, 11(a1)
	srli t4, s2, 24
	sb t4, 12(a1)
	srli t4, s2, 16
	sb t4, 13(a1)
	srli t4, s2, 8
	sb t4, 14(a1)
	srli t4, s2, 0
	sb t4, 15(a1)
	addi a1, a1, 16
	addi a2, a2, -2
	srli t1, a2, 1
	bnez t1, 23b
22:
	beqz a2, 29f
	lbu a3, 0(a1)
	slli a3, a3, 24
	lbu t4, 1(a1)
	slli t4, t4, 16
	or a3, a3, t4
	lbu t4, 2(a1)
	slli t4, t4, 8
	or a3, a3, t4
	lbu t4, 3(a1)
	or a3, a3, t4
	lbu a4, 4(a1)
	slli a4, a4, 24
	lbu t4, 5(a1)
	slli t4, t4, 16
	or a4, a4, t4
	lbu t4, 6(a1)
	slli t4, t4, 8
	or a4, a4, t4
	lbu t4, 7(a1)
	or a4, a4, t4
	addi a6, a7, 2047
	addi a6, a6, 2047
	addi a6, a6, 2
210:
	lwu t4, 0(a6)
	xor a3, a3, t4
	slli t1, a3, 32
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
211:
	slli t3, t1, 63
	srai t3, t3, 63
	ld t4, 0(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 256(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 512(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 768(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 62
	srai t3, t3, 63
	ld t4, 8(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 264(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 520(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 776(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 61
	srai t3, t3, 63
	ld t4, 16(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 272(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 528(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 784(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 60
	srai t3, t3, 63
	ld t4, 24(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 280(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 536(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 792(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 59
	srai t3, t3, 63
	ld t4, 32(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 288(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 544(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 800(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 58
	srai t3, t3, 63
	ld t4, 40(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 296(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 552(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 808(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 57
	srai t3, t3, 63
	ld t4, 48(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 304(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 560(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 816(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 56
	srai t3, t3, 63
	ld t4, 56(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 312(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 568(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 824(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 55
	srai t3, t3, 63
	ld t4, 64(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 320(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 576(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 832(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 54
	srai t3, t3, 63
	ld t4, 72(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 328(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 584(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 840(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 53
	srai t3, t3, 63
	ld t4, 80(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 336(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 592(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 848(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 52
	srai t3, t3, 63
	ld t4, 88(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 344(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 600(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 856(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 51
	srai t3, t3, 63
	ld t4, 96(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 352(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 608(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 864(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 50
	srai t3, t3, 63
	ld t4, 104(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 360(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 616(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 872(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 49
	srai t3, t3, 63
	ld t4, 112(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 368(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 624(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 880(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 48
	srai t3, t3, 63
	ld t4, 120(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 376(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 632(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 888(a7)
	and t4, t4, t3
	or t0, t0, t4
	addi a7, a7, 128
	srli t1, t1, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 211b
	addi a7, a7, -256
	srli t3, a3, 24
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	or a5, t2, t2
	addi a7, a7, 1024
	slli t1, a3, 40
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
212:
	slli t3, t1, 63
	srai t3, t3, 63
	ld t4, 0(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 256(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 512(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 768(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 62
	srai t3, t3, 63
	ld t4, 8(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 264(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 520(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 776(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 61
	srai t3, t3, 63
	ld t4, 16(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 272(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 528(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 784(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 60
	srai t3, t3, 63
	ld t4, 24(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 280(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 536(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 792(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 59
	srai t3, t3, 63
	ld t4, 32(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 288(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 544(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 800(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 58
	srai t3, t3, 63
	ld t4, 40(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 296(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 552(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 808(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 57
	srai t3, t3, 63
	ld t4, 48(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 304(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 560(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 816(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 56
	srai t3, t3, 63
	ld t4, 56(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 312(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 568(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 824(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 55
	srai t3, t3, 63
	ld t4, 64(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 320(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 576(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 832(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 54
	srai t3, t3, 63
	ld t4, 72(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 328(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 584(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 840(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 53
	srai t3, t3, 63
	ld t4, 80(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 336(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 592(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 848(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 52
	srai t3, t3, 63
	ld t4, 88(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 344(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 600(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 856(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 51
	srai t3, t3, 63
	ld t4, 96(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 352(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 608(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 864(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 50
	srai t3, t3, 63
	ld t4, 104(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 360(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 616(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 872(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 49
	srai t3, t3, 63
	ld t4, 112(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 368(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 624(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 880(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 48
	srai t3, t3, 63
	ld t4, 120(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 376(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 632(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 888(a7)
	and t4, t4, t3
	or t0, t0, t4
	addi a7, a7, 128
	srli t1, t1, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 212b
	addi a7, a7, -256
	srli t3, a3, 16
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	add a5, a5, t2
	addi a7, a7, 1024
	slli t1, a3, 48
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
213:
	slli t3, t1, 63
	srai t3, t3, 63
	ld t4, 0(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 256(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 512(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 768(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 62
	srai t3, t3, 63
	ld t4, 8(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 264(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 520(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 776(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 61
	srai t3, t3, 63
	ld t4, 16(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 272(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 528(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 784(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 60
	srai t3, t3, 63
	ld t4, 24(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 280(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 536(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 792(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 59
	srai t3, t3, 63
	ld t4, 32(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 288(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 544(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 800(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 58
	srai t3, t3, 63
	ld t4, 40(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 296(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 552(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 808(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 57
	srai t3, t3, 63
	ld t4, 48(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 304(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 560(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 816(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 56
	srai t3, t3, 63
	ld t4, 56(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 312(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 568(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 824(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 55
	srai t3, t3, 63
	ld t4, 64(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 320(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 576(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 832(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 54
	srai t3, t3, 63
	ld t4, 72(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 328(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 584(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 840(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 53
	srai t3, t3, 63
	ld t4, 80(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 336(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 592(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 848(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 52
	srai t3, t3, 63
	ld t4, 88(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 344(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 600(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 856(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 51
	srai t3, t3, 63
	ld t4, 96(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 352(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 608(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 864(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 50
	srai t3, t3, 63
	ld t4, 104(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 360(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 616(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 872(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 49
	srai t3, t3, 63
	ld t4, 112(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 368(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 624(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 880(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 48
	srai t3, t3, 63
	ld t4, 120(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 376(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 632(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 888(a7)
	and t4, t4, t3
	or t0, t0, t4
	addi a7, a7, 128
	srli t1, t1, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 213b
	addi a7, a7, -256
	srli t3, a3, 8
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	xor a5, a5, t2
	addi a7, a7, 1024
	slli t1, a3, 56
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
214:
	slli t3, t1, 63
	srai t3, t3, 63
	ld t4, 0(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 256(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 512(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 768(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 62
	srai t3, t3, 63
	ld t4, 8(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 264(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 520(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 776(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 61
	srai t3, t3, 63
	ld t4, 16(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 272(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 528(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 784(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 60
	srai t3, t3, 63
	ld t4, 24(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 280(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 536(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 792(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 59
	srai t3, t3, 63
	ld t4, 32(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 288(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 544(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 800(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 58
	srai t3, t3, 63
	ld t4, 40(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 296(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 552(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 808(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 57
	srai t3, t3, 63
	ld t4, 48(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 304(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 560(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 816(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 56
	srai t3, t3, 63
	ld t4, 56(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 312(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 568(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 824(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 55
	srai t3, t3, 63
	ld t4, 64(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 320(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 576(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 832(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 54
	srai t3, t3, 63
	ld t4, 72(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 328(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 584(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 840(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 53
	srai t3, t3, 63
	ld t4, 80(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 336(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 592(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 848(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 52
	srai t3, t3, 63
	ld t4, 88(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 344(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 600(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 856(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 51
	srai t3, t3, 63
	ld t4, 96(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 352(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 608(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 864(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 50
	srai t3, t3, 63
	ld t4, 104(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 360(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 616(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 872(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 49
	srai t3, t3, 63
	ld t4, 112(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 368(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 624(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 880(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 48
	srai t3, t3, 63
	ld t4, 120(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 376(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 632(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 888(a7)
	and t4, t4, t3
	or t0, t0, t4
	addi a7, a7, 128
	srli t1, t1, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 214b
	addi a7, a7, -256
	srli t3, a3, 0
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	add a5, a5, t2
	addi a7, a7, -2048
	addi a7, a7, -1024
	xor a4, a4, a5
	or t4, a3, a3
	or a3, a4, a4
	or a4, t4, t4
	addi a6, a6, 4
	sub t4, a6, a7
	addi t4, t4, -2047
	addi t4, t4, -2047
	addi t4, t4, -66
	bnez t4, 210b
	lwu t4, 0(a6)
	xor t4, a3, t4
	lwu a3, 4(a6)
	xor a3, a3, a4
	or a4, t4, t4
	srli t4, a3, 24
	sb t4, 0(a1)
	srli t4, a3, 16
	sb t4, 1(a1)
	srli t4, a3, 8
	sb t4, 2(a1)
	srli t4, a3, 0
	sb t4, 3(a1)
	srli t4, a4, 24
	sb t4, 4(a1)
	srli t4, a4, 16
	sb t4, 5(a1)
	srli t4, a4, 8
	sb t4, 6(a1)
	srli t4, a4, 0
	sb t4, 7(a1)
	addi a1, a1, 8
	addi a2, a2, -1
29:
	addi t1, zero, 0
	addi t0, a7, 0
	addi t4, zero, 522
215:
	sd t1, 0(t0)
	addi t0, t0, 8
	addi t4, t4, -1
	bnez t4, 215b
	addi sp, sp, 112
	addi sp, sp, 2032
	addi sp, sp, 2032
	addi t0, sp, 0
	ld s1, 0(t0)
	ld s2, 8(t0)
	ld s3, 16(t0)
	ld s4, 24(t0)
	ld s5, 32(t0)
	ld s6, 40(t0)
	ld s7, 48(t0)
	ld s8, 56(t0)
	ld s9, 64(t0)
	ld s10, 72(t0)
	addi sp, sp, 80
20:
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	addi t1, sp, 0
	addi t2, zero, 32
216:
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
	bnez t2, 216b
	addi sp, sp, -2032
	addi sp, sp, -16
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
	addi sp, sp, -160
	addi t1, sp, 0
	addi t2, zero, 2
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
	sd t0, 16(t1)
	sd t0, 24(t1)
	addi sp, sp, 160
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
	ret
	.p2align 6
	.option pop

vg_blowfish_ecb_decrypt:
	.option push
	.option arch, +m, +c
	beqz a2, 20f
	addi sp, sp, -80
	addi t0, sp, 0
	sd s1, 0(t0)
	sd s2, 8(t0)
	sd s3, 16(t0)
	sd s4, 24(t0)
	sd s5, 32(t0)
	sd s6, 40(t0)
	sd s7, 48(t0)
	sd s8, 56(t0)
	sd s9, 64(t0)
	sd s10, 72(t0)
	addi sp, sp, -2032
	addi sp, sp, -2032
	addi sp, sp, -112
	addi a7, sp, 0
	addi t0, a7, 0
	addi t4, zero, 1042
	slli t4, t4, 2
21:
	lbu t1, 0(a0)
	sb t1, 0(t0)
	addi a0, a0, 1
	addi t0, t0, 1
	addi t4, t4, -1
	bnez t4, 21b
	srli t1, a2, 1
	beqz t1, 22f
23:
	lbu a3, 0(a1)
	slli a3, a3, 24
	lbu t4, 1(a1)
	slli t4, t4, 16
	or a3, a3, t4
	lbu t4, 2(a1)
	slli t4, t4, 8
	or a3, a3, t4
	lbu t4, 3(a1)
	or a3, a3, t4
	lbu a4, 4(a1)
	slli a4, a4, 24
	lbu t4, 5(a1)
	slli t4, t4, 16
	or a4, a4, t4
	lbu t4, 6(a1)
	slli t4, t4, 8
	or a4, a4, t4
	lbu t4, 7(a1)
	or a4, a4, t4
	lbu s1, 8(a1)
	slli s1, s1, 24
	lbu t4, 9(a1)
	slli t4, t4, 16
	or s1, s1, t4
	lbu t4, 10(a1)
	slli t4, t4, 8
	or s1, s1, t4
	lbu t4, 11(a1)
	or s1, s1, t4
	lbu s2, 12(a1)
	slli s2, s2, 24
	lbu t4, 13(a1)
	slli t4, t4, 16
	or s2, s2, t4
	lbu t4, 14(a1)
	slli t4, t4, 8
	or s2, s2, t4
	lbu t4, 15(a1)
	or s2, s2, t4
	addi a6, a7, 2047
	addi a6, a6, 2047
	addi a6, a6, 66
24:
	lwu t4, 4(a6)
	xor a3, a3, t4
	xor s1, s1, t4
	slli t1, a3, 32
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	slli s4, s1, 32
	srli s4, s4, 59
	addi s5, zero, 1
	sll s4, s5, s4
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
	addi s6, zero, 0
	addi s7, zero, 0
	addi s8, zero, 0
	addi s9, zero, 0
25:
	slli t3, t1, 63
	srai t3, t3, 63
	slli s5, s4, 63
	srai s5, s5, 63
	ld t4, 0(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 256(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 512(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 768(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 62
	srai t3, t3, 63
	slli s5, s4, 62
	srai s5, s5, 63
	ld t4, 8(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 264(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 520(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 776(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 61
	srai t3, t3, 63
	slli s5, s4, 61
	srai s5, s5, 63
	ld t4, 16(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 272(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 528(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 784(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 60
	srai t3, t3, 63
	slli s5, s4, 60
	srai s5, s5, 63
	ld t4, 24(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 280(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 536(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 792(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 59
	srai t3, t3, 63
	slli s5, s4, 59
	srai s5, s5, 63
	ld t4, 32(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 288(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 544(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 800(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 58
	srai t3, t3, 63
	slli s5, s4, 58
	srai s5, s5, 63
	ld t4, 40(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 296(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 552(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 808(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 57
	srai t3, t3, 63
	slli s5, s4, 57
	srai s5, s5, 63
	ld t4, 48(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 304(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 560(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 816(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 56
	srai t3, t3, 63
	slli s5, s4, 56
	srai s5, s5, 63
	ld t4, 56(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 312(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 568(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 824(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 55
	srai t3, t3, 63
	slli s5, s4, 55
	srai s5, s5, 63
	ld t4, 64(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 320(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 576(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 832(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 54
	srai t3, t3, 63
	slli s5, s4, 54
	srai s5, s5, 63
	ld t4, 72(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 328(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 584(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 840(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 53
	srai t3, t3, 63
	slli s5, s4, 53
	srai s5, s5, 63
	ld t4, 80(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 336(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 592(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 848(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 52
	srai t3, t3, 63
	slli s5, s4, 52
	srai s5, s5, 63
	ld t4, 88(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 344(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 600(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 856(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 51
	srai t3, t3, 63
	slli s5, s4, 51
	srai s5, s5, 63
	ld t4, 96(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 352(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 608(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 864(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 50
	srai t3, t3, 63
	slli s5, s4, 50
	srai s5, s5, 63
	ld t4, 104(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 360(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 616(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 872(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 49
	srai t3, t3, 63
	slli s5, s4, 49
	srai s5, s5, 63
	ld t4, 112(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 368(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 624(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 880(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 48
	srai t3, t3, 63
	slli s5, s4, 48
	srai s5, s5, 63
	ld t4, 120(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 376(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 632(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 888(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	addi a7, a7, 128
	srli t1, t1, 16
	srli s4, s4, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 25b
	addi a7, a7, -256
	srli t3, a3, 24
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	srli s5, s1, 24
	andi s5, s5, 7
	slli s5, s5, 3
	srl s6, s6, s5
	andi s6, s6, 255
	srl s7, s7, s5
	andi s7, s7, 255
	slli s7, s7, 8
	srl s8, s8, s5
	andi s8, s8, 255
	slli s8, s8, 16
	srl s9, s9, s5
	andi s9, s9, 255
	slli s9, s9, 24
	or s6, s6, s7
	or s8, s8, s9
	or s6, s6, s8
	or a5, t2, t2
	or s3, s6, s6
	addi a7, a7, 1024
	slli t1, a3, 40
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	slli s4, s1, 40
	srli s4, s4, 59
	addi s5, zero, 1
	sll s4, s5, s4
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
	addi s6, zero, 0
	addi s7, zero, 0
	addi s8, zero, 0
	addi s9, zero, 0
26:
	slli t3, t1, 63
	srai t3, t3, 63
	slli s5, s4, 63
	srai s5, s5, 63
	ld t4, 0(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 256(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 512(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 768(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 62
	srai t3, t3, 63
	slli s5, s4, 62
	srai s5, s5, 63
	ld t4, 8(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 264(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 520(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 776(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 61
	srai t3, t3, 63
	slli s5, s4, 61
	srai s5, s5, 63
	ld t4, 16(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 272(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 528(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 784(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 60
	srai t3, t3, 63
	slli s5, s4, 60
	srai s5, s5, 63
	ld t4, 24(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 280(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 536(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 792(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 59
	srai t3, t3, 63
	slli s5, s4, 59
	srai s5, s5, 63
	ld t4, 32(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 288(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 544(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 800(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 58
	srai t3, t3, 63
	slli s5, s4, 58
	srai s5, s5, 63
	ld t4, 40(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 296(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 552(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 808(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 57
	srai t3, t3, 63
	slli s5, s4, 57
	srai s5, s5, 63
	ld t4, 48(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 304(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 560(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 816(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 56
	srai t3, t3, 63
	slli s5, s4, 56
	srai s5, s5, 63
	ld t4, 56(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 312(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 568(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 824(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 55
	srai t3, t3, 63
	slli s5, s4, 55
	srai s5, s5, 63
	ld t4, 64(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 320(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 576(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 832(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 54
	srai t3, t3, 63
	slli s5, s4, 54
	srai s5, s5, 63
	ld t4, 72(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 328(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 584(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 840(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 53
	srai t3, t3, 63
	slli s5, s4, 53
	srai s5, s5, 63
	ld t4, 80(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 336(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 592(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 848(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 52
	srai t3, t3, 63
	slli s5, s4, 52
	srai s5, s5, 63
	ld t4, 88(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 344(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 600(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 856(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 51
	srai t3, t3, 63
	slli s5, s4, 51
	srai s5, s5, 63
	ld t4, 96(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 352(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 608(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 864(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 50
	srai t3, t3, 63
	slli s5, s4, 50
	srai s5, s5, 63
	ld t4, 104(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 360(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 616(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 872(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 49
	srai t3, t3, 63
	slli s5, s4, 49
	srai s5, s5, 63
	ld t4, 112(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 368(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 624(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 880(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 48
	srai t3, t3, 63
	slli s5, s4, 48
	srai s5, s5, 63
	ld t4, 120(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 376(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 632(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 888(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	addi a7, a7, 128
	srli t1, t1, 16
	srli s4, s4, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 26b
	addi a7, a7, -256
	srli t3, a3, 16
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	srli s5, s1, 16
	andi s5, s5, 7
	slli s5, s5, 3
	srl s6, s6, s5
	andi s6, s6, 255
	srl s7, s7, s5
	andi s7, s7, 255
	slli s7, s7, 8
	srl s8, s8, s5
	andi s8, s8, 255
	slli s8, s8, 16
	srl s9, s9, s5
	andi s9, s9, 255
	slli s9, s9, 24
	or s6, s6, s7
	or s8, s8, s9
	or s6, s6, s8
	add a5, a5, t2
	add s3, s3, s6
	addi a7, a7, 1024
	slli t1, a3, 48
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	slli s4, s1, 48
	srli s4, s4, 59
	addi s5, zero, 1
	sll s4, s5, s4
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
	addi s6, zero, 0
	addi s7, zero, 0
	addi s8, zero, 0
	addi s9, zero, 0
27:
	slli t3, t1, 63
	srai t3, t3, 63
	slli s5, s4, 63
	srai s5, s5, 63
	ld t4, 0(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 256(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 512(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 768(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 62
	srai t3, t3, 63
	slli s5, s4, 62
	srai s5, s5, 63
	ld t4, 8(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 264(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 520(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 776(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 61
	srai t3, t3, 63
	slli s5, s4, 61
	srai s5, s5, 63
	ld t4, 16(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 272(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 528(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 784(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 60
	srai t3, t3, 63
	slli s5, s4, 60
	srai s5, s5, 63
	ld t4, 24(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 280(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 536(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 792(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 59
	srai t3, t3, 63
	slli s5, s4, 59
	srai s5, s5, 63
	ld t4, 32(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 288(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 544(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 800(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 58
	srai t3, t3, 63
	slli s5, s4, 58
	srai s5, s5, 63
	ld t4, 40(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 296(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 552(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 808(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 57
	srai t3, t3, 63
	slli s5, s4, 57
	srai s5, s5, 63
	ld t4, 48(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 304(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 560(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 816(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 56
	srai t3, t3, 63
	slli s5, s4, 56
	srai s5, s5, 63
	ld t4, 56(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 312(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 568(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 824(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 55
	srai t3, t3, 63
	slli s5, s4, 55
	srai s5, s5, 63
	ld t4, 64(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 320(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 576(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 832(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 54
	srai t3, t3, 63
	slli s5, s4, 54
	srai s5, s5, 63
	ld t4, 72(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 328(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 584(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 840(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 53
	srai t3, t3, 63
	slli s5, s4, 53
	srai s5, s5, 63
	ld t4, 80(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 336(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 592(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 848(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 52
	srai t3, t3, 63
	slli s5, s4, 52
	srai s5, s5, 63
	ld t4, 88(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 344(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 600(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 856(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 51
	srai t3, t3, 63
	slli s5, s4, 51
	srai s5, s5, 63
	ld t4, 96(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 352(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 608(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 864(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 50
	srai t3, t3, 63
	slli s5, s4, 50
	srai s5, s5, 63
	ld t4, 104(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 360(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 616(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 872(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 49
	srai t3, t3, 63
	slli s5, s4, 49
	srai s5, s5, 63
	ld t4, 112(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 368(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 624(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 880(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 48
	srai t3, t3, 63
	slli s5, s4, 48
	srai s5, s5, 63
	ld t4, 120(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 376(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 632(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 888(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	addi a7, a7, 128
	srli t1, t1, 16
	srli s4, s4, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 27b
	addi a7, a7, -256
	srli t3, a3, 8
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	srli s5, s1, 8
	andi s5, s5, 7
	slli s5, s5, 3
	srl s6, s6, s5
	andi s6, s6, 255
	srl s7, s7, s5
	andi s7, s7, 255
	slli s7, s7, 8
	srl s8, s8, s5
	andi s8, s8, 255
	slli s8, s8, 16
	srl s9, s9, s5
	andi s9, s9, 255
	slli s9, s9, 24
	or s6, s6, s7
	or s8, s8, s9
	or s6, s6, s8
	xor a5, a5, t2
	xor s3, s3, s6
	addi a7, a7, 1024
	slli t1, a3, 56
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	slli s4, s1, 56
	srli s4, s4, 59
	addi s5, zero, 1
	sll s4, s5, s4
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
	addi s6, zero, 0
	addi s7, zero, 0
	addi s8, zero, 0
	addi s9, zero, 0
28:
	slli t3, t1, 63
	srai t3, t3, 63
	slli s5, s4, 63
	srai s5, s5, 63
	ld t4, 0(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 256(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 512(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 768(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 62
	srai t3, t3, 63
	slli s5, s4, 62
	srai s5, s5, 63
	ld t4, 8(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 264(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 520(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 776(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 61
	srai t3, t3, 63
	slli s5, s4, 61
	srai s5, s5, 63
	ld t4, 16(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 272(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 528(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 784(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 60
	srai t3, t3, 63
	slli s5, s4, 60
	srai s5, s5, 63
	ld t4, 24(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 280(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 536(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 792(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 59
	srai t3, t3, 63
	slli s5, s4, 59
	srai s5, s5, 63
	ld t4, 32(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 288(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 544(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 800(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 58
	srai t3, t3, 63
	slli s5, s4, 58
	srai s5, s5, 63
	ld t4, 40(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 296(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 552(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 808(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 57
	srai t3, t3, 63
	slli s5, s4, 57
	srai s5, s5, 63
	ld t4, 48(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 304(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 560(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 816(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 56
	srai t3, t3, 63
	slli s5, s4, 56
	srai s5, s5, 63
	ld t4, 56(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 312(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 568(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 824(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 55
	srai t3, t3, 63
	slli s5, s4, 55
	srai s5, s5, 63
	ld t4, 64(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 320(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 576(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 832(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 54
	srai t3, t3, 63
	slli s5, s4, 54
	srai s5, s5, 63
	ld t4, 72(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 328(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 584(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 840(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 53
	srai t3, t3, 63
	slli s5, s4, 53
	srai s5, s5, 63
	ld t4, 80(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 336(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 592(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 848(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 52
	srai t3, t3, 63
	slli s5, s4, 52
	srai s5, s5, 63
	ld t4, 88(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 344(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 600(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 856(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 51
	srai t3, t3, 63
	slli s5, s4, 51
	srai s5, s5, 63
	ld t4, 96(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 352(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 608(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 864(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 50
	srai t3, t3, 63
	slli s5, s4, 50
	srai s5, s5, 63
	ld t4, 104(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 360(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 616(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 872(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 49
	srai t3, t3, 63
	slli s5, s4, 49
	srai s5, s5, 63
	ld t4, 112(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 368(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 624(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 880(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	slli t3, t1, 48
	srai t3, t3, 63
	slli s5, s4, 48
	srai s5, s5, 63
	ld t4, 120(a7)
	and s10, t4, t3
	or t2, t2, s10
	and t4, t4, s5
	or s6, s6, t4
	ld t4, 376(a7)
	and s10, t4, t3
	or t5, t5, s10
	and t4, t4, s5
	or s7, s7, t4
	ld t4, 632(a7)
	and s10, t4, t3
	or t6, t6, s10
	and t4, t4, s5
	or s8, s8, t4
	ld t4, 888(a7)
	and s10, t4, t3
	or t0, t0, s10
	and t4, t4, s5
	or s9, s9, t4
	addi a7, a7, 128
	srli t1, t1, 16
	srli s4, s4, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 28b
	addi a7, a7, -256
	srli t3, a3, 0
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	srli s5, s1, 0
	andi s5, s5, 7
	slli s5, s5, 3
	srl s6, s6, s5
	andi s6, s6, 255
	srl s7, s7, s5
	andi s7, s7, 255
	slli s7, s7, 8
	srl s8, s8, s5
	andi s8, s8, 255
	slli s8, s8, 16
	srl s9, s9, s5
	andi s9, s9, 255
	slli s9, s9, 24
	or s6, s6, s7
	or s8, s8, s9
	or s6, s6, s8
	add a5, a5, t2
	add s3, s3, s6
	addi a7, a7, -2048
	addi a7, a7, -1024
	xor a4, a4, a5
	or t4, a3, a3
	or a3, a4, a4
	or a4, t4, t4
	xor s2, s2, s3
	or t4, s1, s1
	or s1, s2, s2
	or s2, t4, t4
	addi a6, a6, -4
	sub t4, a6, a7
	addi t4, t4, -2047
	addi t4, t4, -2047
	addi t4, t4, -2
	bnez t4, 24b
	lwu t4, 4(a6)
	xor a5, a3, t4
	xor s3, s1, t4
	lwu t4, 0(a6)
	xor a3, t4, a4
	xor s1, t4, s2
	or a4, a5, a5
	or s2, s3, s3
	srli t4, a3, 24
	sb t4, 0(a1)
	srli t4, a3, 16
	sb t4, 1(a1)
	srli t4, a3, 8
	sb t4, 2(a1)
	srli t4, a3, 0
	sb t4, 3(a1)
	srli t4, a4, 24
	sb t4, 4(a1)
	srli t4, a4, 16
	sb t4, 5(a1)
	srli t4, a4, 8
	sb t4, 6(a1)
	srli t4, a4, 0
	sb t4, 7(a1)
	srli t4, s1, 24
	sb t4, 8(a1)
	srli t4, s1, 16
	sb t4, 9(a1)
	srli t4, s1, 8
	sb t4, 10(a1)
	srli t4, s1, 0
	sb t4, 11(a1)
	srli t4, s2, 24
	sb t4, 12(a1)
	srli t4, s2, 16
	sb t4, 13(a1)
	srli t4, s2, 8
	sb t4, 14(a1)
	srli t4, s2, 0
	sb t4, 15(a1)
	addi a1, a1, 16
	addi a2, a2, -2
	srli t1, a2, 1
	bnez t1, 23b
22:
	beqz a2, 29f
	lbu a3, 0(a1)
	slli a3, a3, 24
	lbu t4, 1(a1)
	slli t4, t4, 16
	or a3, a3, t4
	lbu t4, 2(a1)
	slli t4, t4, 8
	or a3, a3, t4
	lbu t4, 3(a1)
	or a3, a3, t4
	lbu a4, 4(a1)
	slli a4, a4, 24
	lbu t4, 5(a1)
	slli t4, t4, 16
	or a4, a4, t4
	lbu t4, 6(a1)
	slli t4, t4, 8
	or a4, a4, t4
	lbu t4, 7(a1)
	or a4, a4, t4
	addi a6, a7, 2047
	addi a6, a6, 2047
	addi a6, a6, 66
210:
	lwu t4, 4(a6)
	xor a3, a3, t4
	slli t1, a3, 32
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
211:
	slli t3, t1, 63
	srai t3, t3, 63
	ld t4, 0(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 256(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 512(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 768(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 62
	srai t3, t3, 63
	ld t4, 8(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 264(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 520(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 776(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 61
	srai t3, t3, 63
	ld t4, 16(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 272(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 528(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 784(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 60
	srai t3, t3, 63
	ld t4, 24(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 280(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 536(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 792(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 59
	srai t3, t3, 63
	ld t4, 32(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 288(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 544(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 800(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 58
	srai t3, t3, 63
	ld t4, 40(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 296(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 552(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 808(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 57
	srai t3, t3, 63
	ld t4, 48(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 304(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 560(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 816(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 56
	srai t3, t3, 63
	ld t4, 56(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 312(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 568(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 824(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 55
	srai t3, t3, 63
	ld t4, 64(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 320(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 576(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 832(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 54
	srai t3, t3, 63
	ld t4, 72(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 328(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 584(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 840(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 53
	srai t3, t3, 63
	ld t4, 80(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 336(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 592(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 848(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 52
	srai t3, t3, 63
	ld t4, 88(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 344(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 600(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 856(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 51
	srai t3, t3, 63
	ld t4, 96(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 352(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 608(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 864(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 50
	srai t3, t3, 63
	ld t4, 104(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 360(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 616(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 872(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 49
	srai t3, t3, 63
	ld t4, 112(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 368(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 624(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 880(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 48
	srai t3, t3, 63
	ld t4, 120(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 376(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 632(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 888(a7)
	and t4, t4, t3
	or t0, t0, t4
	addi a7, a7, 128
	srli t1, t1, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 211b
	addi a7, a7, -256
	srli t3, a3, 24
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	or a5, t2, t2
	addi a7, a7, 1024
	slli t1, a3, 40
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
212:
	slli t3, t1, 63
	srai t3, t3, 63
	ld t4, 0(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 256(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 512(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 768(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 62
	srai t3, t3, 63
	ld t4, 8(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 264(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 520(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 776(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 61
	srai t3, t3, 63
	ld t4, 16(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 272(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 528(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 784(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 60
	srai t3, t3, 63
	ld t4, 24(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 280(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 536(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 792(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 59
	srai t3, t3, 63
	ld t4, 32(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 288(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 544(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 800(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 58
	srai t3, t3, 63
	ld t4, 40(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 296(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 552(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 808(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 57
	srai t3, t3, 63
	ld t4, 48(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 304(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 560(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 816(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 56
	srai t3, t3, 63
	ld t4, 56(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 312(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 568(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 824(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 55
	srai t3, t3, 63
	ld t4, 64(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 320(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 576(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 832(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 54
	srai t3, t3, 63
	ld t4, 72(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 328(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 584(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 840(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 53
	srai t3, t3, 63
	ld t4, 80(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 336(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 592(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 848(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 52
	srai t3, t3, 63
	ld t4, 88(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 344(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 600(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 856(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 51
	srai t3, t3, 63
	ld t4, 96(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 352(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 608(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 864(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 50
	srai t3, t3, 63
	ld t4, 104(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 360(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 616(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 872(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 49
	srai t3, t3, 63
	ld t4, 112(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 368(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 624(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 880(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 48
	srai t3, t3, 63
	ld t4, 120(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 376(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 632(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 888(a7)
	and t4, t4, t3
	or t0, t0, t4
	addi a7, a7, 128
	srli t1, t1, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 212b
	addi a7, a7, -256
	srli t3, a3, 16
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	add a5, a5, t2
	addi a7, a7, 1024
	slli t1, a3, 48
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
213:
	slli t3, t1, 63
	srai t3, t3, 63
	ld t4, 0(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 256(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 512(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 768(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 62
	srai t3, t3, 63
	ld t4, 8(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 264(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 520(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 776(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 61
	srai t3, t3, 63
	ld t4, 16(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 272(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 528(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 784(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 60
	srai t3, t3, 63
	ld t4, 24(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 280(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 536(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 792(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 59
	srai t3, t3, 63
	ld t4, 32(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 288(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 544(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 800(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 58
	srai t3, t3, 63
	ld t4, 40(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 296(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 552(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 808(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 57
	srai t3, t3, 63
	ld t4, 48(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 304(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 560(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 816(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 56
	srai t3, t3, 63
	ld t4, 56(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 312(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 568(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 824(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 55
	srai t3, t3, 63
	ld t4, 64(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 320(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 576(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 832(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 54
	srai t3, t3, 63
	ld t4, 72(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 328(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 584(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 840(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 53
	srai t3, t3, 63
	ld t4, 80(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 336(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 592(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 848(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 52
	srai t3, t3, 63
	ld t4, 88(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 344(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 600(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 856(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 51
	srai t3, t3, 63
	ld t4, 96(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 352(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 608(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 864(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 50
	srai t3, t3, 63
	ld t4, 104(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 360(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 616(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 872(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 49
	srai t3, t3, 63
	ld t4, 112(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 368(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 624(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 880(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 48
	srai t3, t3, 63
	ld t4, 120(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 376(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 632(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 888(a7)
	and t4, t4, t3
	or t0, t0, t4
	addi a7, a7, 128
	srli t1, t1, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 213b
	addi a7, a7, -256
	srli t3, a3, 8
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	xor a5, a5, t2
	addi a7, a7, 1024
	slli t1, a3, 56
	srli t1, t1, 59
	addi t3, zero, 1
	sll t1, t3, t1
	addi t2, zero, 0
	addi t5, zero, 0
	addi t6, zero, 0
	addi t0, zero, 0
214:
	slli t3, t1, 63
	srai t3, t3, 63
	ld t4, 0(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 256(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 512(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 768(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 62
	srai t3, t3, 63
	ld t4, 8(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 264(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 520(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 776(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 61
	srai t3, t3, 63
	ld t4, 16(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 272(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 528(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 784(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 60
	srai t3, t3, 63
	ld t4, 24(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 280(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 536(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 792(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 59
	srai t3, t3, 63
	ld t4, 32(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 288(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 544(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 800(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 58
	srai t3, t3, 63
	ld t4, 40(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 296(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 552(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 808(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 57
	srai t3, t3, 63
	ld t4, 48(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 304(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 560(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 816(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 56
	srai t3, t3, 63
	ld t4, 56(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 312(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 568(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 824(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 55
	srai t3, t3, 63
	ld t4, 64(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 320(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 576(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 832(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 54
	srai t3, t3, 63
	ld t4, 72(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 328(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 584(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 840(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 53
	srai t3, t3, 63
	ld t4, 80(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 336(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 592(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 848(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 52
	srai t3, t3, 63
	ld t4, 88(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 344(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 600(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 856(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 51
	srai t3, t3, 63
	ld t4, 96(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 352(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 608(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 864(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 50
	srai t3, t3, 63
	ld t4, 104(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 360(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 616(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 872(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 49
	srai t3, t3, 63
	ld t4, 112(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 368(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 624(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 880(a7)
	and t4, t4, t3
	or t0, t0, t4
	slli t3, t1, 48
	srai t3, t3, 63
	ld t4, 120(a7)
	and t4, t4, t3
	or t2, t2, t4
	ld t4, 376(a7)
	and t4, t4, t3
	or t5, t5, t4
	ld t4, 632(a7)
	and t4, t4, t3
	or t6, t6, t4
	ld t4, 888(a7)
	and t4, t4, t3
	or t0, t0, t4
	addi a7, a7, 128
	srli t1, t1, 16
	sub t4, a6, a7
	andi t4, t4, 128
	bnez t4, 214b
	addi a7, a7, -256
	srli t3, a3, 0
	andi t3, t3, 7
	slli t3, t3, 3
	srl t2, t2, t3
	andi t2, t2, 255
	srl t5, t5, t3
	andi t5, t5, 255
	slli t5, t5, 8
	srl t6, t6, t3
	andi t6, t6, 255
	slli t6, t6, 16
	srl t0, t0, t3
	andi t0, t0, 255
	slli t0, t0, 24
	or t2, t2, t5
	or t6, t6, t0
	or t2, t2, t6
	add a5, a5, t2
	addi a7, a7, -2048
	addi a7, a7, -1024
	xor a4, a4, a5
	or t4, a3, a3
	or a3, a4, a4
	or a4, t4, t4
	addi a6, a6, -4
	sub t4, a6, a7
	addi t4, t4, -2047
	addi t4, t4, -2047
	addi t4, t4, -2
	bnez t4, 210b
	lwu t4, 4(a6)
	xor t4, a3, t4
	lwu a3, 0(a6)
	xor a3, a3, a4
	or a4, t4, t4
	srli t4, a3, 24
	sb t4, 0(a1)
	srli t4, a3, 16
	sb t4, 1(a1)
	srli t4, a3, 8
	sb t4, 2(a1)
	srli t4, a3, 0
	sb t4, 3(a1)
	srli t4, a4, 24
	sb t4, 4(a1)
	srli t4, a4, 16
	sb t4, 5(a1)
	srli t4, a4, 8
	sb t4, 6(a1)
	srli t4, a4, 0
	sb t4, 7(a1)
	addi a1, a1, 8
	addi a2, a2, -1
29:
	addi t1, zero, 0
	addi t0, a7, 0
	addi t4, zero, 522
215:
	sd t1, 0(t0)
	addi t0, t0, 8
	addi t4, t4, -1
	bnez t4, 215b
	addi sp, sp, 112
	addi sp, sp, 2032
	addi sp, sp, 2032
	addi t0, sp, 0
	ld s1, 0(t0)
	ld s2, 8(t0)
	ld s3, 16(t0)
	ld s4, 24(t0)
	ld s5, 32(t0)
	ld s6, 40(t0)
	ld s7, 48(t0)
	ld s8, 56(t0)
	ld s9, 64(t0)
	ld s10, 72(t0)
	addi sp, sp, 80
20:
	addi t0, zero, 0
	addi sp, sp, -2032
	addi sp, sp, -16
	addi t1, sp, 0
	addi t2, zero, 32
216:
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
	bnez t2, 216b
	addi sp, sp, -2032
	addi sp, sp, -16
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
	addi sp, sp, -160
	addi t1, sp, 0
	addi t2, zero, 2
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
	sd t0, 16(t1)
	sd t0, 24(t1)
	addi sp, sp, 160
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
	ret
	.p2align 6
	.option pop
