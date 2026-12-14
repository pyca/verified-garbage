// The functions of `src/internal/vg_aes_ctr32_bs_to.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_ctr32_bs_to:
	.option push
	.option arch, +m, +c
	addi a5, a5, 7
	andi a5, a5, -8
	sd ra, 496(a5)
	sd s0, 320(a5)
	sd s1, 328(a5)
	sd s2, 336(a5)
	sd s3, 344(a5)
	sd s4, 352(a5)
	sd s5, 360(a5)
	sd s6, 368(a5)
	sd s7, 376(a5)
	sd s8, 384(a5)
	sd s9, 392(a5)
	sd s10, 400(a5)
	sd s11, 408(a5)
	lui t0, 349525
	addiw t0, t0, 1365
	slli t0, t0, 32
	lui t1, 349525
	addiw t1, t1, 1365
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 416(a5)
	lui t0, 209715
	addiw t0, t0, 819
	slli t0, t0, 32
	lui t1, 209715
	addiw t1, t1, 819
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 424(a5)
	lui t0, 61681
	addiw t0, t0, -241
	slli t0, t0, 32
	lui t1, 61681
	addiw t1, t1, -241
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 432(a5)
	lui t0, 4080
	addiw t0, t0, 255
	slli t0, t0, 32
	lui t1, 4080
	addiw t1, t1, 255
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 440(a5)
	lui t0, 16
	addiw t0, t0, -1
	slli t0, t0, 32
	lui t1, 16
	addiw t1, t1, -1
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 448(a5)
	lui t0, 0
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, -1
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 456(a5)
	lui t0, 4080
	addiw t0, t0, 255
	slli t0, t0, 32
	lui t1, 0
	addiw t1, t1, 0
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 512(a5)
	lui t0, 1048560
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 1048560
	addiw t1, t1, 0
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 520(a5)
	lui t0, 65521
	addiw t0, t0, -1
	slli t0, t0, 32
	lui t1, 65521
	addiw t1, t1, -1
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 528(a5)
	lui t0, 4080
	addiw t0, t0, 0
	slli t0, t0, 32
	lui t1, 4080
	addiw t1, t1, 0
	slli t1, t1, 32
	srli t1, t1, 32
	or t0, t0, t1
	sd t0, 536(a5)
	lbu t0, 0(a2)
	lbu t1, 1(a2)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 2(a2)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 3(a2)
	slli t1, t1, 24
	or t0, t0, t1
	lbu t2, 4(a2)
	lbu t1, 5(a2)
	slli t1, t1, 8
	or t2, t2, t1
	lbu t1, 6(a2)
	slli t1, t1, 16
	or t2, t2, t1
	lbu t1, 7(a2)
	slli t1, t1, 24
	or t2, t2, t1
	slli t2, t2, 32
	or t0, t0, t2
	sd t0, 472(a5)
	lbu t0, 8(a2)
	lbu t1, 9(a2)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 10(a2)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 11(a2)
	slli t1, t1, 24
	or t0, t0, t1
	sd t0, 480(a5)
	lbu t0, 12(a2)
	slli t0, t0, 24
	lbu t1, 13(a2)
	slli t1, t1, 16
	or t0, t0, t1
	lbu t1, 14(a2)
	slli t1, t1, 8
	or t0, t0, t1
	lbu t1, 15(a2)
	or t0, t0, t1
	sd t0, 488(a5)
	add t0, t0, a4
	srli t1, t0, 24
	sb t1, 12(a2)
	srli t1, t0, 16
	sb t1, 13(a2)
	srli t1, t0, 8
	sb t1, 14(a2)
	srli t1, t0, 0
	sb t1, 15(a2)
	srli t0, a4, 3
	bnez t0, 20f
	addi a2, a6, 0
	beqz a4, 22f
	or t0, a3, a2
	andi t0, t0, 7
	beqz t0, 23f
	sd a1, 624(a5)
25:
	sd a3, 608(a5)
	sd a4, 616(a5)
	sd a2, 632(a5)
	srli t0, a4, 2
	bnez t0, 26f
	slli t1, a4, 4
	j 27f
26:
	addi t1, zero, 64
	addi a4, zero, 4
27:
	addi t2, a5, 640
28:
	lbu t3, 0(a2)
	sb t3, 0(t2)
	addi a2, a2, 1
	addi t2, t2, 1
	addi t1, t1, -1
	bnez t1, 28b
	addi a3, a5, 640
	ld a1, 624(a5)
	call {vg_aes_ctr32_bs_groups}
	ld a3, 608(a5)
	ld a4, 616(a5)
	ld a2, 632(a5)
	srli t0, a4, 2
	bnez t0, 29f
	slli t1, a4, 4
	addi a4, zero, 0
	j 210f
29:
	addi t1, zero, 64
	addi a4, a4, -4
210:
	addi t2, a5, 640
211:
	lbu t3, 0(t2)
	sb t3, 0(a3)
	addi t2, t2, 1
	addi a3, a3, 1
	addi t1, t1, -1
	bnez t1, 211b
	addi a2, a2, 64
	bnez a4, 25b
	j 24f
23:
	call {vg_aes_ctr32_bs_to_groups}
24:
22:
	j 21f
20:
	addi ra, a6, 0
	slli t0, a1, 6
	add a0, a0, t0
	addi a2, a5, 1920
	addi a1, a1, 1
212:
	ld s0, 0(a0)
	ld s1, 8(a0)
	ld s2, 16(a0)
	ld s3, 24(a0)
	ld s4, 32(a0)
	ld s5, 40(a0)
	ld s6, 48(a0)
	ld s7, 56(a0)
	andi t0, a1, 1
	bnez t0, 213f
	ld t3, 512(a5)
	ld t4, 520(a5)
	srli t0, s0, 8
	xor t0, t0, s0
	and t0, t0, t3
	xor s0, s0, t0
	slli t0, t0, 8
	xor s0, s0, t0
	and t0, s0, t4
	xor s0, s0, t0
	srli t1, t0, 12
	slli t0, t0, 4
	xor t0, t0, t1
	and t0, t0, t4
	xor s0, s0, t0
	srli t0, s1, 8
	xor t0, t0, s1
	and t0, t0, t3
	xor s1, s1, t0
	slli t0, t0, 8
	xor s1, s1, t0
	and t0, s1, t4
	xor s1, s1, t0
	srli t1, t0, 12
	slli t0, t0, 4
	xor t0, t0, t1
	and t0, t0, t4
	xor s1, s1, t0
	srli t0, s2, 8
	xor t0, t0, s2
	and t0, t0, t3
	xor s2, s2, t0
	slli t0, t0, 8
	xor s2, s2, t0
	and t0, s2, t4
	xor s2, s2, t0
	srli t1, t0, 12
	slli t0, t0, 4
	xor t0, t0, t1
	and t0, t0, t4
	xor s2, s2, t0
	srli t0, s3, 8
	xor t0, t0, s3
	and t0, t0, t3
	xor s3, s3, t0
	slli t0, t0, 8
	xor s3, s3, t0
	and t0, s3, t4
	xor s3, s3, t0
	srli t1, t0, 12
	slli t0, t0, 4
	xor t0, t0, t1
	and t0, t0, t4
	xor s3, s3, t0
	srli t0, s4, 8
	xor t0, t0, s4
	and t0, t0, t3
	xor s4, s4, t0
	slli t0, t0, 8
	xor s4, s4, t0
	and t0, s4, t4
	xor s4, s4, t0
	srli t1, t0, 12
	slli t0, t0, 4
	xor t0, t0, t1
	and t0, t0, t4
	xor s4, s4, t0
	srli t0, s5, 8
	xor t0, t0, s5
	and t0, t0, t3
	xor s5, s5, t0
	slli t0, t0, 8
	xor s5, s5, t0
	and t0, s5, t4
	xor s5, s5, t0
	srli t1, t0, 12
	slli t0, t0, 4
	xor t0, t0, t1
	and t0, t0, t4
	xor s5, s5, t0
	srli t0, s6, 8
	xor t0, t0, s6
	and t0, t0, t3
	xor s6, s6, t0
	slli t0, t0, 8
	xor s6, s6, t0
	and t0, s6, t4
	xor s6, s6, t0
	srli t1, t0, 12
	slli t0, t0, 4
	xor t0, t0, t1
	and t0, t0, t4
	xor s6, s6, t0
	srli t0, s7, 8
	xor t0, t0, s7
	and t0, t0, t3
	xor s7, s7, t0
	slli t0, t0, 8
	xor s7, s7, t0
	and t0, s7, t4
	xor s7, s7, t0
	srli t1, t0, 12
	slli t0, t0, 4
	xor t0, t0, t1
	and t0, t0, t4
	xor s7, s7, t0
213:
	addi t0, a1, -1
	bnez t0, 214f
	j 215f
214:
	xori s0, s0, -1
	xori s1, s1, -1
	xori s5, s5, -1
	xori s6, s6, -1
215:
	sd s0, 0(a2)
	sd s1, 8(a2)
	sd s2, 16(a2)
	sd s3, 24(a2)
	sd s4, 32(a2)
	sd s5, 40(a2)
	sd s6, 48(a2)
	sd s7, 56(a2)
	addi a0, a0, -64
	addi a2, a2, -64
	addi a1, a1, -1
	bnez a1, 212b
	addi a0, a2, 64
	addi a2, ra, 0
	or t0, a3, a2
	andi t0, t0, 7
	beqz t0, 216f
	sd a1, 624(a5)
218:
	sd a3, 608(a5)
	sd a4, 616(a5)
	sd a2, 632(a5)
	srli t0, a4, 2
	bnez t0, 219f
	slli t1, a4, 4
	j 220f
219:
	addi t1, zero, 64
	addi a4, zero, 4
220:
	addi t2, a5, 640
221:
	lbu t3, 0(a2)
	sb t3, 0(t2)
	addi a2, a2, 1
	addi t2, t2, 1
	addi t1, t1, -1
	bnez t1, 221b
	addi a3, a5, 640
	ld a1, 624(a5)
	call {vg_aes_ctr32_groups}
	ld a3, 608(a5)
	ld a4, 616(a5)
	ld a2, 632(a5)
	srli t0, a4, 2
	bnez t0, 222f
	slli t1, a4, 4
	addi a4, zero, 0
	j 223f
222:
	addi t1, zero, 64
	addi a4, a4, -4
223:
	addi t2, a5, 640
224:
	lbu t3, 0(t2)
	sb t3, 0(a3)
	addi t2, t2, 1
	addi a3, a3, 1
	addi t1, t1, -1
	bnez t1, 224b
	addi a2, a2, 64
	bnez a4, 218b
	j 217f
216:
	call {vg_aes_ctr32_to_groups}
217:
21:
	ld s0, 320(a5)
	ld s1, 328(a5)
	ld s2, 336(a5)
	ld s3, 344(a5)
	ld s4, 352(a5)
	ld s5, 360(a5)
	ld s6, 368(a5)
	ld s7, 376(a5)
	ld s8, 384(a5)
	ld s9, 392(a5)
	ld s10, 400(a5)
	ld s11, 408(a5)
	ld ra, 496(a5)
	ret
	.p2align 6
	.option pop
