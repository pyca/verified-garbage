// The functions of `src/internal/vg_blowfish_cipher2_decrypt.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blowfish_cipher2_decrypt:
	.option push
	.option arch, +m, +c
	addi a6, a7, 2047
	addi a6, a6, 2047
	addi a6, a6, 66
20:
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
21:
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
	bnez t4, 21b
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
22:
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
	bnez t4, 22b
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
23:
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
	bnez t4, 23b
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
24:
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
	bnez t4, 24b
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
	bnez t4, 20b
	lwu t4, 4(a6)
	xor a5, a3, t4
	xor s3, s1, t4
	lwu t4, 0(a6)
	xor a3, t4, a4
	xor s1, t4, s2
	or a4, a5, a5
	or s2, s3, s3
	ret
	.p2align 6
	.option pop
