// The functions of `src/internal/vg_ed25519_comb.rs` of `verified-garbage-asm-riscv64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_comb:
	.option push
	.option arch, +m, +c
	sd ra, 1240(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 736(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 740(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 744(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 748(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 752(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 756(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 760(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 764(a3)
	lui a4, 18636
	addiw a4, a4, 1107
	sw a4, 64(a3)
	lui a4, 453947
	addiw a4, a4, -673
	sw a4, 68(a3)
	lui a4, 45275
	addiw a4, a4, 895
	sw a4, 72(a3)
	lui a4, 411698
	addiw a4, a4, 1887
	sw a4, 76(a3)
	lui a4, 708860
	addiw a4, a4, -890
	sw a4, 80(a3)
	lui a4, 494877
	addiw a4, a4, 1362
	sw a4, 84(a3)
	lui a4, 290247
	addiw a4, a4, -1938
	sw a4, 88(a3)
	lui a4, 372885
	addiw a4, a4, -219
	sw a4, 92(a3)
	lui a4, 787327
	addiw a4, a4, 1075
	sw a4, 96(a3)
	lui a4, 208361
	addiw a4, a4, 1220
	sw a4, 100(a3)
	lui a4, 343106
	addiw a4, a4, 81
	sw a4, 104(a3)
	lui a4, 590889
	addiw a4, a4, 1449
	sw a4, 108(a3)
	lui a4, 741873
	addiw a4, a4, 98
	sw a4, 112(a3)
	lui a4, 50390
	addiw a4, a4, 1373
	sw a4, 116(a3)
	lui a4, 325412
	addiw a4, a4, 1842
	sw a4, 120(a3)
	lui a4, 329334
	addiw a4, a4, 1047
	sw a4, 124(a3)
	lui a4, 0
	addiw a4, a4, 1
	sw a4, 128(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 132(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 136(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 140(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 144(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 148(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 152(a3)
	lui a4, 0
	addiw a4, a4, 0
	sw a4, 156(a3)
	lui a4, 675472
	addiw a4, a4, 1599
	sw a4, 160(a3)
	lui a4, 605298
	addiw a4, a4, -211
	sw a4, 164(a3)
	lui a4, 127753
	addiw a4, a4, 1020
	sw a4, 168(a3)
	lui a4, 995740
	addiw a4, a4, -599
	sw a4, 172(a3)
	lui a4, 538996
	addiw a4, a4, 1423
	sw a4, 176(a3)
	lui a4, 569854
	addiw a4, a4, 1039
	sw a4, 180(a3)
	lui a4, 570748
	addiw a4, a4, 963
	sw a4, 184(a3)
	lui a4, 472823
	addiw a4, a4, -1643
	sw a4, 188(a3)
	addi s1, zero, 0
	andi a1, s1, 31
	addi a2, zero, 768
	mul a1, a1, a2
	lla s2, {VG_ED25519_COMB}
	add s2, s2, a1
	andi a1, s1, 31
	add a1, a3, a1
	lbu a2, 1152(a1)
	srli t0, s1, 5
	slli t0, t0, 2
	addi a5, zero, 4
	sub t0, a5, t0
	srl a4, a2, t0
	andi a4, a4, 15
	addi a0, zero, 0
	addi a4, a4, -8
	srli a5, a4, 63
	sub a5, a0, a5
	sd a5, 56(a3)
	xor a4, a4, a5
	sub a4, a4, a5
	sltu t1, a0, a4
	xori t1, t1, 1
	sd t1, 1184(a3)
	xori s0, a4, 1
	addi s0, s0, -1
	srli s0, s0, 63
	sub s0, a0, s0
	xori s5, a4, 2
	addi s5, s5, -1
	srli s5, s5, 63
	sub s5, a0, s5
	xori s6, a4, 3
	addi s6, s6, -1
	srli s6, s6, 63
	sub s6, a0, s6
	xori t1, a4, 4
	addi t1, t1, -1
	srli t1, t1, 63
	sub t1, a0, t1
	sd t1, 1192(a3)
	xori t1, a4, 5
	addi t1, t1, -1
	srli t1, t1, 63
	sub t1, a0, t1
	sd t1, 1200(a3)
	xori t1, a4, 6
	addi t1, t1, -1
	srli t1, t1, 63
	sub t1, a0, t1
	sd t1, 1208(a3)
	xori t1, a4, 7
	addi t1, t1, -1
	srli t1, t1, 63
	sub t1, a0, t1
	sd t1, 1216(a3)
	xori t1, a4, 8
	addi t1, t1, -1
	srli t1, t1, 63
	sub t1, a0, t1
	sd t1, 1224(a3)
	ld a0, 1184(a3)
	ld t1, 0(s2)
	and t1, t1, s0
	or a0, a0, t1
	ld t1, 96(s2)
	and t1, t1, s5
	or a0, a0, t1
	ld t1, 192(s2)
	and t1, t1, s6
	or a0, a0, t1
	ld t1, 288(s2)
	ld t2, 1192(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 384(s2)
	ld t2, 1200(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 480(s2)
	ld t2, 1208(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 576(s2)
	ld t2, 1216(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 672(s2)
	ld t2, 1224(a3)
	and t1, t1, t2
	or a0, a0, t1
	sd a0, 192(a3)
	addi a0, zero, 0
	ld t1, 8(s2)
	and t1, t1, s0
	or a0, a0, t1
	ld t1, 104(s2)
	and t1, t1, s5
	or a0, a0, t1
	ld t1, 200(s2)
	and t1, t1, s6
	or a0, a0, t1
	ld t1, 296(s2)
	ld t2, 1192(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 392(s2)
	ld t2, 1200(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 488(s2)
	ld t2, 1208(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 584(s2)
	ld t2, 1216(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 680(s2)
	ld t2, 1224(a3)
	and t1, t1, t2
	or a0, a0, t1
	sd a0, 200(a3)
	addi a0, zero, 0
	ld t1, 16(s2)
	and t1, t1, s0
	or a0, a0, t1
	ld t1, 112(s2)
	and t1, t1, s5
	or a0, a0, t1
	ld t1, 208(s2)
	and t1, t1, s6
	or a0, a0, t1
	ld t1, 304(s2)
	ld t2, 1192(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 400(s2)
	ld t2, 1200(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 496(s2)
	ld t2, 1208(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 592(s2)
	ld t2, 1216(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 688(s2)
	ld t2, 1224(a3)
	and t1, t1, t2
	or a0, a0, t1
	sd a0, 208(a3)
	addi a0, zero, 0
	ld t1, 24(s2)
	and t1, t1, s0
	or a0, a0, t1
	ld t1, 120(s2)
	and t1, t1, s5
	or a0, a0, t1
	ld t1, 216(s2)
	and t1, t1, s6
	or a0, a0, t1
	ld t1, 312(s2)
	ld t2, 1192(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 408(s2)
	ld t2, 1200(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 504(s2)
	ld t2, 1208(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 600(s2)
	ld t2, 1216(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 696(s2)
	ld t2, 1224(a3)
	and t1, t1, t2
	or a0, a0, t1
	sd a0, 216(a3)
	ld a0, 1184(a3)
	ld t1, 32(s2)
	and t1, t1, s0
	or a0, a0, t1
	ld t1, 128(s2)
	and t1, t1, s5
	or a0, a0, t1
	ld t1, 224(s2)
	and t1, t1, s6
	or a0, a0, t1
	ld t1, 320(s2)
	ld t2, 1192(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 416(s2)
	ld t2, 1200(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 512(s2)
	ld t2, 1208(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 608(s2)
	ld t2, 1216(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 704(s2)
	ld t2, 1224(a3)
	and t1, t1, t2
	or a0, a0, t1
	sd a0, 224(a3)
	addi a0, zero, 0
	ld t1, 40(s2)
	and t1, t1, s0
	or a0, a0, t1
	ld t1, 136(s2)
	and t1, t1, s5
	or a0, a0, t1
	ld t1, 232(s2)
	and t1, t1, s6
	or a0, a0, t1
	ld t1, 328(s2)
	ld t2, 1192(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 424(s2)
	ld t2, 1200(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 520(s2)
	ld t2, 1208(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 616(s2)
	ld t2, 1216(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 712(s2)
	ld t2, 1224(a3)
	and t1, t1, t2
	or a0, a0, t1
	sd a0, 232(a3)
	addi a0, zero, 0
	ld t1, 48(s2)
	and t1, t1, s0
	or a0, a0, t1
	ld t1, 144(s2)
	and t1, t1, s5
	or a0, a0, t1
	ld t1, 240(s2)
	and t1, t1, s6
	or a0, a0, t1
	ld t1, 336(s2)
	ld t2, 1192(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 432(s2)
	ld t2, 1200(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 528(s2)
	ld t2, 1208(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 624(s2)
	ld t2, 1216(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 720(s2)
	ld t2, 1224(a3)
	and t1, t1, t2
	or a0, a0, t1
	sd a0, 240(a3)
	addi a0, zero, 0
	ld t1, 56(s2)
	and t1, t1, s0
	or a0, a0, t1
	ld t1, 152(s2)
	and t1, t1, s5
	or a0, a0, t1
	ld t1, 248(s2)
	and t1, t1, s6
	or a0, a0, t1
	ld t1, 344(s2)
	ld t2, 1192(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 440(s2)
	ld t2, 1200(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 536(s2)
	ld t2, 1208(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 632(s2)
	ld t2, 1216(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 728(s2)
	ld t2, 1224(a3)
	and t1, t1, t2
	or a0, a0, t1
	sd a0, 248(a3)
	addi a0, zero, 0
	ld t1, 64(s2)
	and t1, t1, s0
	or a0, a0, t1
	ld t1, 160(s2)
	and t1, t1, s5
	or a0, a0, t1
	ld t1, 256(s2)
	and t1, t1, s6
	or a0, a0, t1
	ld t1, 352(s2)
	ld t2, 1192(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 448(s2)
	ld t2, 1200(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 544(s2)
	ld t2, 1208(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 640(s2)
	ld t2, 1216(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 736(s2)
	ld t2, 1224(a3)
	and t1, t1, t2
	or a0, a0, t1
	sd a0, 256(a3)
	addi a0, zero, 0
	ld t1, 72(s2)
	and t1, t1, s0
	or a0, a0, t1
	ld t1, 168(s2)
	and t1, t1, s5
	or a0, a0, t1
	ld t1, 264(s2)
	and t1, t1, s6
	or a0, a0, t1
	ld t1, 360(s2)
	ld t2, 1192(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 456(s2)
	ld t2, 1200(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 552(s2)
	ld t2, 1208(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 648(s2)
	ld t2, 1216(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 744(s2)
	ld t2, 1224(a3)
	and t1, t1, t2
	or a0, a0, t1
	sd a0, 264(a3)
	addi a0, zero, 0
	ld t1, 80(s2)
	and t1, t1, s0
	or a0, a0, t1
	ld t1, 176(s2)
	and t1, t1, s5
	or a0, a0, t1
	ld t1, 272(s2)
	and t1, t1, s6
	or a0, a0, t1
	ld t1, 368(s2)
	ld t2, 1192(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 464(s2)
	ld t2, 1200(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 560(s2)
	ld t2, 1208(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 656(s2)
	ld t2, 1216(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 752(s2)
	ld t2, 1224(a3)
	and t1, t1, t2
	or a0, a0, t1
	sd a0, 272(a3)
	addi a0, zero, 0
	ld t1, 88(s2)
	and t1, t1, s0
	or a0, a0, t1
	ld t1, 184(s2)
	and t1, t1, s5
	or a0, a0, t1
	ld t1, 280(s2)
	and t1, t1, s6
	or a0, a0, t1
	ld t1, 376(s2)
	ld t2, 1192(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 472(s2)
	ld t2, 1200(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 568(s2)
	ld t2, 1208(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 664(s2)
	ld t2, 1216(a3)
	and t1, t1, t2
	or a0, a0, t1
	ld t1, 760(s2)
	ld t2, 1224(a3)
	and t1, t1, t2
	or a0, a0, t1
	sd a0, 280(a3)
	addi s1, zero, 1
	andi a1, s1, 31
	addi a2, zero, 768
	mul a1, a1, a2
	lla s2, {VG_ED25519_COMB}
	add s2, s2, a1
20:
	ld t3, 736(a3)
	ld a7, 256(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 744(a3)
	ld a7, 264(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 752(a3)
	ld a7, 272(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 760(a3)
	ld a7, 280(a3)
	sltu a6, t6, a7
	sub t6, t6, a7
	sltu a7, t6, a5
	sub t6, t6, a5
	add a5, a6, a7
	addi a4, zero, 38
	mul a7, a5, a4
	sltu t0, t3, a7
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	sub t6, t6, t0
	mul a7, a5, a4
	sltu t0, t3, a7
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	sub t6, t6, t0
	sd t3, 288(a3)
	sd t4, 296(a3)
	sd t5, 304(a3)
	sd t6, 312(a3)
	ld t0, 56(a3)
	lwu a2, 192(a3)
	lwu a4, 224(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 192(a3)
	sw a4, 224(a3)
	lwu a2, 196(a3)
	lwu a4, 228(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 196(a3)
	sw a4, 228(a3)
	lwu a2, 200(a3)
	lwu a4, 232(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 200(a3)
	sw a4, 232(a3)
	lwu a2, 204(a3)
	lwu a4, 236(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 204(a3)
	sw a4, 236(a3)
	lwu a2, 208(a3)
	lwu a4, 240(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 208(a3)
	sw a4, 240(a3)
	lwu a2, 212(a3)
	lwu a4, 244(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 212(a3)
	sw a4, 244(a3)
	lwu a2, 216(a3)
	lwu a4, 248(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 216(a3)
	sw a4, 248(a3)
	lwu a2, 220(a3)
	lwu a4, 252(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 220(a3)
	sw a4, 252(a3)
	lwu a2, 256(a3)
	lwu a4, 288(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 256(a3)
	sw a4, 288(a3)
	lwu a2, 260(a3)
	lwu a4, 292(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 260(a3)
	sw a4, 292(a3)
	lwu a2, 264(a3)
	lwu a4, 296(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 264(a3)
	sw a4, 296(a3)
	lwu a2, 268(a3)
	lwu a4, 300(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 268(a3)
	sw a4, 300(a3)
	lwu a2, 272(a3)
	lwu a4, 304(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 272(a3)
	sw a4, 304(a3)
	lwu a2, 276(a3)
	lwu a4, 308(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 276(a3)
	sw a4, 308(a3)
	lwu a2, 280(a3)
	lwu a4, 312(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 280(a3)
	sw a4, 312(a3)
	lwu a2, 284(a3)
	lwu a4, 316(a3)
	xor a5, a2, a4
	and a5, a5, t0
	xor a2, a2, a5
	xor a4, a4, a5
	sw a2, 284(a3)
	sw a4, 316(a3)
	andi a1, s1, 31
	add a1, a3, a1
	lbu a2, 1152(a1)
	srli t0, s1, 5
	slli t0, t0, 2
	addi a5, zero, 4
	sub t0, a5, t0
	srl a4, a2, t0
	andi a4, a4, 15
	addi a0, zero, 0
	addi a4, a4, -8
	srli a5, a4, 63
	sub a5, a0, a5
	sd a5, 56(a3)
	xor a4, a4, a5
	sub a4, a4, a5
	sltu t1, a0, a4
	xori t1, t1, 1
	sd t1, 1184(a3)
	xori s0, a4, 1
	addi s0, s0, -1
	srli s0, s0, 63
	sub s0, a0, s0
	xori s5, a4, 2
	addi s5, s5, -1
	srli s5, s5, 63
	sub s5, a0, s5
	xori s6, a4, 3
	addi s6, s6, -1
	srli s6, s6, 63
	sub s6, a0, s6
	xori t1, a4, 4
	addi t1, t1, -1
	srli t1, t1, 63
	sub t1, a0, t1
	sd t1, 1192(a3)
	xori t1, a4, 5
	addi t1, t1, -1
	srli t1, t1, 63
	sub t1, a0, t1
	sd t1, 1200(a3)
	xori t1, a4, 6
	addi t1, t1, -1
	srli t1, t1, 63
	sub t1, a0, t1
	sd t1, 1208(a3)
	xori t1, a4, 7
	addi t1, t1, -1
	srli t1, t1, 63
	sub t1, a0, t1
	sd t1, 1216(a3)
	xori t1, a4, 8
	addi t1, t1, -1
	srli t1, t1, 63
	sub t1, a0, t1
	sd t1, 1224(a3)
	ld t3, 96(a3)
	ld a7, 64(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t4, 104(a3)
	ld a7, 72(a3)
	sltu a6, t4, a7
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	add a5, a6, a7
	ld t5, 112(a3)
	ld a7, 80(a3)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 120(a3)
	ld a7, 88(a3)
	sltu a6, t6, a7
	sub t6, t6, a7
	sltu a7, t6, a5
	sub t6, t6, a5
	add a5, a6, a7
	addi a4, zero, 38
	mul a7, a5, a4
	sltu t0, t3, a7
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	sub t6, t6, t0
	mul a7, a5, a4
	sltu t0, t3, a7
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	sub t6, t6, t0
	sd t3, 320(a3)
	sd t4, 328(a3)
	sd t5, 336(a3)
	sd t6, 344(a3)
	ld t3, 192(a3)
	ld t4, 200(a3)
	ld t5, 208(a3)
	ld t6, 216(a3)
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	ld t0, 320(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 864(a3)
	addi a4, zero, 0
	ld t0, 328(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 320(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 872(a3)
	addi a5, zero, 0
	ld t0, 336(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 328(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 320(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 880(a3)
	addi a6, zero, 0
	ld t0, 344(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 336(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 328(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 320(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 888(a3)
	addi a4, zero, 0
	ld t0, 344(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 336(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 328(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 896(a3)
	addi a5, zero, 0
	ld t0, 344(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 336(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 904(a3)
	addi a6, zero, 0
	ld t0, 344(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 912(a3)
	addi a4, zero, 0
	sd a5, 920(a3)
	addi a5, zero, 0
	addi a4, zero, 38
	ld t3, 864(a3)
	ld a7, 896(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t3, t3, t0
	sltu a5, t3, t0
	ld t4, 872(a3)
	ld a7, 904(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t4, t4, t0
	sltu a6, t4, t0
	add t4, t4, a1
	sltu a7, t4, a1
	add a6, a6, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	ld t5, 880(a3)
	ld a7, 912(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t5, t5, t0
	sltu a5, t5, t0
	add t5, t5, a2
	sltu a7, t5, a2
	add a5, a5, a7
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	ld t6, 888(a3)
	ld a7, 920(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t6, t6, t0
	sltu a6, t6, t0
	add t6, t6, a1
	sltu a7, t6, a1
	add a6, a6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	add a5, a2, a6
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 320(a3)
	sd t4, 328(a3)
	sd t5, 336(a3)
	sd t6, 344(a3)
	ld t3, 96(a3)
	ld a7, 64(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 104(a3)
	ld a7, 72(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	ld t5, 112(a3)
	ld a7, 80(a3)
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 120(a3)
	ld a7, 88(a3)
	add t6, t6, a7
	sltu a6, t6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a5, a6, a7
	addi a4, zero, 38
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 352(a3)
	sd t4, 360(a3)
	sd t5, 368(a3)
	sd t6, 376(a3)
	ld t3, 224(a3)
	ld t4, 232(a3)
	ld t5, 240(a3)
	ld t6, 248(a3)
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	ld t0, 352(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 864(a3)
	addi a4, zero, 0
	ld t0, 360(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 352(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 872(a3)
	addi a5, zero, 0
	ld t0, 368(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 360(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 352(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 880(a3)
	addi a6, zero, 0
	ld t0, 376(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 368(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 360(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 352(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 888(a3)
	addi a4, zero, 0
	ld t0, 376(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 368(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 360(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 896(a3)
	addi a5, zero, 0
	ld t0, 376(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 368(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 904(a3)
	addi a6, zero, 0
	ld t0, 376(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 912(a3)
	addi a4, zero, 0
	sd a5, 920(a3)
	addi a5, zero, 0
	addi a4, zero, 38
	ld t3, 864(a3)
	ld a7, 896(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t3, t3, t0
	sltu a5, t3, t0
	ld t4, 872(a3)
	ld a7, 904(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t4, t4, t0
	sltu a6, t4, t0
	add t4, t4, a1
	sltu a7, t4, a1
	add a6, a6, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	ld t5, 880(a3)
	ld a7, 912(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t5, t5, t0
	sltu a5, t5, t0
	add t5, t5, a2
	sltu a7, t5, a2
	add a5, a5, a7
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	ld t6, 888(a3)
	ld a7, 920(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t6, t6, t0
	sltu a6, t6, t0
	add t6, t6, a1
	sltu a7, t6, a1
	add a6, a6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	add a5, a2, a6
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 352(a3)
	sd t4, 360(a3)
	sd t5, 368(a3)
	sd t6, 376(a3)
	ld t3, 256(a3)
	ld t4, 264(a3)
	ld t5, 272(a3)
	ld t6, 280(a3)
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	ld t0, 160(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 864(a3)
	addi a4, zero, 0
	ld t0, 168(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 160(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 872(a3)
	addi a5, zero, 0
	ld t0, 176(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 168(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 160(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 880(a3)
	addi a6, zero, 0
	ld t0, 184(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 176(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 168(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 160(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 888(a3)
	addi a4, zero, 0
	ld t0, 184(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 176(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 168(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 896(a3)
	addi a5, zero, 0
	ld t0, 184(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 176(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 904(a3)
	addi a6, zero, 0
	ld t0, 184(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 912(a3)
	addi a4, zero, 0
	sd a5, 920(a3)
	addi a5, zero, 0
	addi a4, zero, 38
	ld t3, 864(a3)
	ld a7, 896(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t3, t3, t0
	sltu a5, t3, t0
	ld t4, 872(a3)
	ld a7, 904(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t4, t4, t0
	sltu a6, t4, t0
	add t4, t4, a1
	sltu a7, t4, a1
	add a6, a6, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	ld t5, 880(a3)
	ld a7, 912(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t5, t5, t0
	sltu a5, t5, t0
	add t5, t5, a2
	sltu a7, t5, a2
	add a5, a5, a7
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	ld t6, 888(a3)
	ld a7, 920(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t6, t6, t0
	sltu a6, t6, t0
	add t6, t6, a1
	sltu a7, t6, a1
	add a6, a6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	add a5, a2, a6
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 384(a3)
	sd t4, 392(a3)
	sd t5, 400(a3)
	sd t6, 408(a3)
	ld t3, 128(a3)
	ld a7, 128(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 136(a3)
	ld a7, 136(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	ld t5, 144(a3)
	ld a7, 144(a3)
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 152(a3)
	ld a7, 152(a3)
	add t6, t6, a7
	sltu a6, t6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a5, a6, a7
	addi a4, zero, 38
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 416(a3)
	sd t4, 424(a3)
	sd t5, 432(a3)
	sd t6, 440(a3)
	ld t3, 352(a3)
	ld a0, 1184(a3)
	ld a7, 320(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	ld t1, 0(s2)
	ld t4, 360(a3)
	ld a7, 328(a3)
	sltu a6, t4, a7
	and t1, t1, s0
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	or a0, a0, t1
	add a5, a6, a7
	ld t5, 368(a3)
	ld a7, 336(a3)
	ld t1, 96(s2)
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	and t1, t1, s5
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 376(a3)
	or a0, a0, t1
	ld a7, 344(a3)
	sltu a6, t6, a7
	sub t6, t6, a7
	ld t1, 192(s2)
	sltu a7, t6, a5
	sub t6, t6, a5
	add a5, a6, a7
	and t1, t1, s6
	addi a4, zero, 38
	mul a7, a5, a4
	sltu t0, t3, a7
	or a0, a0, t1
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	ld t1, 288(s2)
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	ld t2, 1192(a3)
	sub t6, t6, t0
	mul a7, a5, a4
	sltu t0, t3, a7
	and t1, t1, t2
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	or a0, a0, t1
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	ld t1, 384(s2)
	sub t6, t6, t0
	sd t3, 448(a3)
	sd t4, 456(a3)
	ld t2, 1200(a3)
	sd t5, 464(a3)
	sd t6, 472(a3)
	ld t3, 352(a3)
	and t1, t1, t2
	ld a7, 320(a3)
	add t3, t3, a7
	sltu a5, t3, a7
	or a0, a0, t1
	ld t4, 360(a3)
	ld a7, 328(a3)
	add t4, t4, a7
	ld t1, 480(s2)
	sltu a6, t4, a7
	add t4, t4, a5
	sltu a7, t4, a5
	ld t2, 1208(a3)
	add a5, a6, a7
	ld t5, 368(a3)
	ld a7, 336(a3)
	and t1, t1, t2
	add t5, t5, a7
	sltu a6, t5, a7
	add t5, t5, a5
	or a0, a0, t1
	sltu a7, t5, a5
	add a5, a6, a7
	ld t6, 376(a3)
	ld t1, 576(s2)
	ld a7, 344(a3)
	add t6, t6, a7
	sltu a6, t6, a7
	ld t2, 1216(a3)
	add t6, t6, a5
	sltu a7, t6, a5
	add a5, a6, a7
	and t1, t1, t2
	addi a4, zero, 38
	mul a7, a5, a4
	add t3, t3, a7
	or a0, a0, t1
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	ld t1, 672(s2)
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	ld t2, 1224(a3)
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	and t1, t1, t2
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	or a0, a0, t1
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sd a0, 192(a3)
	sltu a5, t6, t0
	sd t3, 480(a3)
	sd t4, 488(a3)
	addi a0, zero, 0
	sd t5, 496(a3)
	sd t6, 504(a3)
	ld t3, 416(a3)
	ld t1, 8(s2)
	ld a7, 384(a3)
	sltu a5, t3, a7
	sub t3, t3, a7
	and t1, t1, s0
	ld t4, 424(a3)
	ld a7, 392(a3)
	sltu a6, t4, a7
	or a0, a0, t1
	sub t4, t4, a7
	sltu a7, t4, a5
	sub t4, t4, a5
	ld t1, 104(s2)
	add a5, a6, a7
	ld t5, 432(a3)
	ld a7, 400(a3)
	and t1, t1, s5
	sltu a6, t5, a7
	sub t5, t5, a7
	sltu a7, t5, a5
	or a0, a0, t1
	sub t5, t5, a5
	add a5, a6, a7
	ld t6, 440(a3)
	ld t1, 200(s2)
	ld a7, 408(a3)
	sltu a6, t6, a7
	sub t6, t6, a7
	and t1, t1, s6
	sltu a7, t6, a5
	sub t6, t6, a5
	add a5, a6, a7
	or a0, a0, t1
	addi a4, zero, 38
	mul a7, a5, a4
	sltu t0, t3, a7
	ld t1, 296(s2)
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	ld t2, 1192(a3)
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	and t1, t1, t2
	sub t6, t6, t0
	mul a7, a5, a4
	sltu t0, t3, a7
	or a0, a0, t1
	sub t3, t3, a7
	sltu a7, t4, t0
	sub t4, t4, t0
	ld t1, 392(s2)
	sltu t0, t5, a7
	sub t5, t5, a7
	sltu a5, t6, t0
	ld t2, 1200(a3)
	sub t6, t6, t0
	sd t3, 512(a3)
	sd t4, 520(a3)
	sd t5, 528(a3)
	and t1, t1, t2
	sd t6, 536(a3)
	ld t3, 416(a3)
	ld a7, 384(a3)
	or a0, a0, t1
	add t3, t3, a7
	sltu a5, t3, a7
	ld t4, 424(a3)
	ld t1, 488(s2)
	ld a7, 392(a3)
	add t4, t4, a7
	sltu a6, t4, a7
	ld t2, 1208(a3)
	add t4, t4, a5
	sltu a7, t4, a5
	add a5, a6, a7
	and t1, t1, t2
	ld t5, 432(a3)
	ld a7, 400(a3)
	add t5, t5, a7
	or a0, a0, t1
	sltu a6, t5, a7
	add t5, t5, a5
	sltu a7, t5, a5
	ld t1, 584(s2)
	add a5, a6, a7
	ld t6, 440(a3)
	ld a7, 408(a3)
	ld t2, 1216(a3)
	add t6, t6, a7
	sltu a6, t6, a7
	add t6, t6, a5
	and t1, t1, t2
	sltu a7, t6, a5
	add a5, a6, a7
	addi a4, zero, 38
	or a0, a0, t1
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	ld t1, 680(s2)
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	ld t2, 1224(a3)
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	and t1, t1, t2
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	or a0, a0, t1
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sd a0, 200(a3)
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	addi a0, zero, 0
	sd t3, 544(a3)
	sd t4, 552(a3)
	sd t5, 560(a3)
	ld t1, 16(s2)
	sd t6, 568(a3)
	ld t3, 512(a3)
	ld t4, 520(a3)
	and t1, t1, s0
	ld t5, 528(a3)
	ld t6, 536(a3)
	addi a4, zero, 0
	or a0, a0, t1
	addi a5, zero, 0
	addi a6, zero, 0
	ld t0, 448(a3)
	ld t1, 112(s2)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	and t1, t1, s5
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	or a0, a0, t1
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 864(a3)
	ld t1, 208(s2)
	addi a4, zero, 0
	ld t0, 456(a3)
	mul a7, t0, t3
	and t1, t1, s6
	mulhu t0, t0, t3
	add a5, a5, a7
	sltu a7, a5, a7
	or a0, a0, t1
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	ld t1, 304(s2)
	add a4, a4, t0
	ld t0, 448(a3)
	mul a7, t0, t4
	ld t2, 1192(a3)
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	and t1, t1, t2
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	or a0, a0, t1
	add a4, a4, t0
	sd a5, 872(a3)
	addi a5, zero, 0
	ld t1, 400(s2)
	ld t0, 464(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	ld t2, 1200(a3)
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	and t1, t1, t2
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	or a0, a0, t1
	ld t0, 456(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	ld t1, 496(s2)
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	ld t2, 1208(a3)
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	and t1, t1, t2
	ld t0, 448(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	or a0, a0, t1
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	ld t1, 592(s2)
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t2, 1216(a3)
	sd a6, 880(a3)
	addi a6, zero, 0
	ld t0, 472(a3)
	and t1, t1, t2
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	or a0, a0, t1
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	ld t1, 688(s2)
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 464(a3)
	ld t2, 1224(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a4, a4, a7
	and t1, t1, t2
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	or a0, a0, t1
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 456(a3)
	sd a0, 208(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a4, a4, a7
	sltu a7, a4, a7
	addi a0, zero, 0
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	ld t1, 24(s2)
	add a6, a6, t0
	ld t0, 448(a3)
	mul a7, t0, t6
	and t1, t1, s0
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	or a0, a0, t1
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	ld t1, 120(s2)
	add a6, a6, t0
	sd a4, 888(a3)
	addi a4, zero, 0
	and t1, t1, s5
	ld t0, 472(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	or a0, a0, t1
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	ld t1, 216(s2)
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	and t1, t1, s6
	ld t0, 464(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	or a0, a0, t1
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	ld t1, 312(s2)
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t2, 1192(a3)
	ld t0, 456(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	and t1, t1, t2
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	or a0, a0, t1
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t1, 408(s2)
	sd a5, 896(a3)
	addi a5, zero, 0
	ld t0, 472(a3)
	ld t2, 1200(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	and t1, t1, t2
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	or a0, a0, t1
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 464(a3)
	ld t1, 504(s2)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a6, a6, a7
	ld t2, 1208(a3)
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	and t1, t1, t2
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 904(a3)
	or a0, a0, t1
	addi a6, zero, 0
	ld t0, 472(a3)
	mul a7, t0, t6
	ld t1, 600(s2)
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	ld t2, 1216(a3)
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	and t1, t1, t2
	add a6, a6, t0
	sd a4, 912(a3)
	addi a4, zero, 0
	or a0, a0, t1
	sd a5, 920(a3)
	addi a5, zero, 0
	addi a4, zero, 38
	ld t1, 696(s2)
	ld t3, 864(a3)
	ld a7, 896(a3)
	mul t0, a7, a4
	ld t2, 1224(a3)
	mulhu a1, a7, a4
	add t3, t3, t0
	sltu a5, t3, t0
	and t1, t1, t2
	ld t4, 872(a3)
	ld a7, 904(a3)
	mul t0, a7, a4
	or a0, a0, t1
	mulhu a2, a7, a4
	add t4, t4, t0
	sltu a6, t4, t0
	sd a0, 216(a3)
	add t4, t4, a1
	sltu a7, t4, a1
	add a6, a6, a7
	ld a0, 1184(a3)
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	ld t1, 32(s2)
	ld t5, 880(a3)
	ld a7, 912(a3)
	mul t0, a7, a4
	and t1, t1, s0
	mulhu a1, a7, a4
	add t5, t5, t0
	sltu a5, t5, t0
	or a0, a0, t1
	add t5, t5, a2
	sltu a7, t5, a2
	add a5, a5, a7
	ld t1, 128(s2)
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	and t1, t1, s5
	ld t6, 888(a3)
	ld a7, 920(a3)
	mul t0, a7, a4
	or a0, a0, t1
	mulhu a2, a7, a4
	add t6, t6, t0
	sltu a6, t6, t0
	ld t1, 224(s2)
	add t6, t6, a1
	sltu a7, t6, a1
	add a6, a6, a7
	and t1, t1, s6
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	or a0, a0, t1
	add a5, a2, a6
	mul a7, a5, a4
	add t3, t3, a7
	ld t1, 320(s2)
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	ld t2, 1192(a3)
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	and t1, t1, t2
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	or a0, a0, t1
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	ld t1, 416(s2)
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	ld t2, 1200(a3)
	sltu a5, t6, t0
	sd t3, 64(a3)
	sd t4, 72(a3)
	sd t5, 80(a3)
	and t1, t1, t2
	sd t6, 88(a3)
	ld t3, 480(a3)
	ld t4, 488(a3)
	or a0, a0, t1
	ld t5, 496(a3)
	ld t6, 504(a3)
	addi a4, zero, 0
	ld t1, 512(s2)
	addi a5, zero, 0
	addi a6, zero, 0
	ld t0, 544(a3)
	ld t2, 1208(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	and t1, t1, t2
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	or a0, a0, t1
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 864(a3)
	ld t1, 608(s2)
	addi a4, zero, 0
	ld t0, 552(a3)
	mul a7, t0, t3
	ld t2, 1216(a3)
	mulhu t0, t0, t3
	add a5, a5, a7
	sltu a7, a5, a7
	and t1, t1, t2
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	or a0, a0, t1
	add a4, a4, t0
	ld t0, 544(a3)
	mul a7, t0, t4
	ld t1, 704(s2)
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	ld t2, 1224(a3)
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	and t1, t1, t2
	add a4, a4, t0
	sd a5, 872(a3)
	addi a5, zero, 0
	or a0, a0, t1
	ld t0, 560(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	sd a0, 224(a3)
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	addi a0, zero, 0
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t1, 40(s2)
	ld t0, 552(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	and t1, t1, s0
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	or a0, a0, t1
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t1, 136(s2)
	ld t0, 544(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	and t1, t1, s5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	or a0, a0, t1
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t1, 232(s2)
	sd a6, 880(a3)
	addi a6, zero, 0
	ld t0, 568(a3)
	and t1, t1, s6
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	or a0, a0, t1
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	ld t1, 328(s2)
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 560(a3)
	ld t2, 1192(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a4, a4, a7
	and t1, t1, t2
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	or a0, a0, t1
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 552(a3)
	ld t1, 424(s2)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a4, a4, a7
	ld t2, 1200(a3)
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	and t1, t1, t2
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 544(a3)
	or a0, a0, t1
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	ld t1, 520(s2)
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	ld t2, 1208(a3)
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 888(a3)
	and t1, t1, t2
	addi a4, zero, 0
	ld t0, 568(a3)
	mul a7, t0, t4
	or a0, a0, t1
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	ld t1, 616(s2)
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	ld t2, 1216(a3)
	add a4, a4, t0
	ld t0, 560(a3)
	mul a7, t0, t5
	and t1, t1, t2
	mulhu t0, t0, t5
	add a5, a5, a7
	sltu a7, a5, a7
	or a0, a0, t1
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	ld t1, 712(s2)
	add a4, a4, t0
	ld t0, 552(a3)
	mul a7, t0, t6
	ld t2, 1224(a3)
	mulhu t0, t0, t6
	add a5, a5, a7
	sltu a7, a5, a7
	and t1, t1, t2
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	or a0, a0, t1
	add a4, a4, t0
	sd a5, 896(a3)
	addi a5, zero, 0
	sd a0, 232(a3)
	ld t0, 568(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	addi a0, zero, 0
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	ld t1, 48(s2)
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 560(a3)
	and t1, t1, s0
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a6, a6, a7
	or a0, a0, t1
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	ld t1, 144(s2)
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 904(a3)
	and t1, t1, s5
	addi a6, zero, 0
	ld t0, 568(a3)
	mul a7, t0, t6
	or a0, a0, t1
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	ld t1, 240(s2)
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	and t1, t1, s6
	add a6, a6, t0
	sd a4, 912(a3)
	addi a4, zero, 0
	or a0, a0, t1
	sd a5, 920(a3)
	addi a5, zero, 0
	addi a4, zero, 38
	ld t1, 336(s2)
	ld t3, 864(a3)
	ld a7, 896(a3)
	mul t0, a7, a4
	ld t2, 1192(a3)
	mulhu a1, a7, a4
	add t3, t3, t0
	sltu a5, t3, t0
	and t1, t1, t2
	ld t4, 872(a3)
	ld a7, 904(a3)
	mul t0, a7, a4
	or a0, a0, t1
	mulhu a2, a7, a4
	add t4, t4, t0
	sltu a6, t4, t0
	ld t1, 432(s2)
	add t4, t4, a1
	sltu a7, t4, a1
	add a6, a6, a7
	ld t2, 1200(a3)
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	and t1, t1, t2
	ld t5, 880(a3)
	ld a7, 912(a3)
	mul t0, a7, a4
	or a0, a0, t1
	mulhu a1, a7, a4
	add t5, t5, t0
	sltu a5, t5, t0
	ld t1, 528(s2)
	add t5, t5, a2
	sltu a7, t5, a2
	add a5, a5, a7
	ld t2, 1208(a3)
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	and t1, t1, t2
	ld t6, 888(a3)
	ld a7, 920(a3)
	mul t0, a7, a4
	or a0, a0, t1
	mulhu a2, a7, a4
	add t6, t6, t0
	sltu a6, t6, t0
	ld t1, 624(s2)
	add t6, t6, a1
	sltu a7, t6, a1
	add a6, a6, a7
	ld t2, 1216(a3)
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	and t1, t1, t2
	add a5, a2, a6
	mul a7, a5, a4
	add t3, t3, a7
	or a0, a0, t1
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	ld t1, 720(s2)
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	ld t2, 1224(a3)
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	and t1, t1, t2
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	or a0, a0, t1
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sd a0, 240(a3)
	sltu a5, t6, t0
	sd t3, 96(a3)
	sd t4, 104(a3)
	addi a0, zero, 0
	sd t5, 112(a3)
	sd t6, 120(a3)
	ld t3, 544(a3)
	ld t1, 56(s2)
	ld t4, 552(a3)
	ld t5, 560(a3)
	ld t6, 568(a3)
	and t1, t1, s0
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	or a0, a0, t1
	ld t0, 512(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	ld t1, 152(s2)
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	and t1, t1, s5
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	or a0, a0, t1
	sd a4, 864(a3)
	addi a4, zero, 0
	ld t0, 520(a3)
	ld t1, 248(s2)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a5, a5, a7
	and t1, t1, s6
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	or a0, a0, t1
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 512(a3)
	ld t1, 344(s2)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	ld t2, 1192(a3)
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	and t1, t1, t2
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 872(a3)
	or a0, a0, t1
	addi a5, zero, 0
	ld t0, 528(a3)
	mul a7, t0, t3
	ld t1, 440(s2)
	mulhu t0, t0, t3
	add a6, a6, a7
	sltu a7, a6, a7
	ld t2, 1200(a3)
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	and t1, t1, t2
	ld t0, 520(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	or a0, a0, t1
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	ld t1, 536(s2)
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t2, 1208(a3)
	ld t0, 512(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	and t1, t1, t2
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	or a0, a0, t1
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t1, 632(s2)
	sd a6, 880(a3)
	addi a6, zero, 0
	ld t0, 536(a3)
	ld t2, 1216(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	and t1, t1, t2
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	or a0, a0, t1
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 528(a3)
	ld t1, 728(s2)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a4, a4, a7
	ld t2, 1224(a3)
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	and t1, t1, t2
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 520(a3)
	or a0, a0, t1
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a4, a4, a7
	sd a0, 248(a3)
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	addi a0, zero, 0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 512(a3)
	ld t1, 64(s2)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	and t1, t1, s0
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	or a0, a0, t1
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 888(a3)
	ld t1, 160(s2)
	addi a4, zero, 0
	ld t0, 536(a3)
	mul a7, t0, t4
	and t1, t1, s5
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	or a0, a0, t1
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	ld t1, 256(s2)
	add a4, a4, t0
	ld t0, 528(a3)
	mul a7, t0, t5
	and t1, t1, s6
	mulhu t0, t0, t5
	add a5, a5, a7
	sltu a7, a5, a7
	or a0, a0, t1
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	ld t1, 352(s2)
	add a4, a4, t0
	ld t0, 520(a3)
	mul a7, t0, t6
	ld t2, 1192(a3)
	mulhu t0, t0, t6
	add a5, a5, a7
	sltu a7, a5, a7
	and t1, t1, t2
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	or a0, a0, t1
	add a4, a4, t0
	sd a5, 896(a3)
	addi a5, zero, 0
	ld t1, 448(s2)
	ld t0, 536(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	ld t2, 1200(a3)
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	and t1, t1, t2
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	or a0, a0, t1
	ld t0, 528(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	ld t1, 544(s2)
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	ld t2, 1208(a3)
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	and t1, t1, t2
	sd a6, 904(a3)
	addi a6, zero, 0
	ld t0, 536(a3)
	or a0, a0, t1
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	ld t1, 640(s2)
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	ld t2, 1216(a3)
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 912(a3)
	and t1, t1, t2
	addi a4, zero, 0
	sd a5, 920(a3)
	addi a5, zero, 0
	or a0, a0, t1
	addi a4, zero, 38
	ld t3, 864(a3)
	ld a7, 896(a3)
	ld t1, 736(s2)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t3, t3, t0
	ld t2, 1224(a3)
	sltu a5, t3, t0
	ld t4, 872(a3)
	ld a7, 904(a3)
	and t1, t1, t2
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t4, t4, t0
	or a0, a0, t1
	sltu a6, t4, t0
	add t4, t4, a1
	sltu a7, t4, a1
	sd a0, 256(a3)
	add a6, a6, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	addi a0, zero, 0
	ld t5, 880(a3)
	ld a7, 912(a3)
	mul t0, a7, a4
	ld t1, 72(s2)
	mulhu a1, a7, a4
	add t5, t5, t0
	sltu a5, t5, t0
	and t1, t1, s0
	add t5, t5, a2
	sltu a7, t5, a2
	add a5, a5, a7
	or a0, a0, t1
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	ld t1, 168(s2)
	ld t6, 888(a3)
	ld a7, 920(a3)
	mul t0, a7, a4
	and t1, t1, s5
	mulhu a2, a7, a4
	add t6, t6, t0
	sltu a6, t6, t0
	or a0, a0, t1
	add t6, t6, a1
	sltu a7, t6, a1
	add a6, a6, a7
	ld t1, 264(s2)
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	and t1, t1, s6
	add a5, a2, a6
	mul a7, a5, a4
	add t3, t3, a7
	or a0, a0, t1
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	ld t1, 360(s2)
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	ld t2, 1192(a3)
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	and t1, t1, t2
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	or a0, a0, t1
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	ld t1, 456(s2)
	sltu a5, t6, t0
	sd t3, 128(a3)
	sd t4, 136(a3)
	ld t2, 1200(a3)
	sd t5, 144(a3)
	sd t6, 152(a3)
	ld t3, 480(a3)
	and t1, t1, t2
	ld t4, 488(a3)
	ld t5, 496(a3)
	ld t6, 504(a3)
	or a0, a0, t1
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	ld t1, 552(s2)
	ld t0, 448(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	ld t2, 1208(a3)
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	and t1, t1, t2
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	or a0, a0, t1
	sd a4, 864(a3)
	addi a4, zero, 0
	ld t0, 456(a3)
	ld t1, 648(s2)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a5, a5, a7
	ld t2, 1216(a3)
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	and t1, t1, t2
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 448(a3)
	or a0, a0, t1
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	ld t1, 744(s2)
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	ld t2, 1224(a3)
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 872(a3)
	and t1, t1, t2
	addi a5, zero, 0
	ld t0, 464(a3)
	mul a7, t0, t3
	or a0, a0, t1
	mulhu t0, t0, t3
	add a6, a6, a7
	sltu a7, a6, a7
	sd a0, 264(a3)
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	addi a0, zero, 0
	add a5, a5, t0
	ld t0, 456(a3)
	mul a7, t0, t4
	ld t1, 80(s2)
	mulhu t0, t0, t4
	add a6, a6, a7
	sltu a7, a6, a7
	and t1, t1, s0
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	or a0, a0, t1
	add a5, a5, t0
	ld t0, 448(a3)
	mul a7, t0, t5
	ld t1, 176(s2)
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	and t1, t1, s5
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	or a0, a0, t1
	add a5, a5, t0
	sd a6, 880(a3)
	addi a6, zero, 0
	ld t1, 272(s2)
	ld t0, 472(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	and t1, t1, s6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	or a0, a0, t1
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t1, 368(s2)
	ld t0, 464(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	ld t2, 1192(a3)
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	and t1, t1, t2
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	or a0, a0, t1
	ld t0, 456(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	ld t1, 464(s2)
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	ld t2, 1200(a3)
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 448(a3)
	and t1, t1, t2
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	or a0, a0, t1
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	ld t1, 560(s2)
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 888(a3)
	ld t2, 1208(a3)
	addi a4, zero, 0
	ld t0, 472(a3)
	mul a7, t0, t4
	and t1, t1, t2
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	or a0, a0, t1
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	ld t1, 656(s2)
	add a4, a4, t0
	ld t0, 464(a3)
	mul a7, t0, t5
	ld t2, 1216(a3)
	mulhu t0, t0, t5
	add a5, a5, a7
	sltu a7, a5, a7
	and t1, t1, t2
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	or a0, a0, t1
	add a4, a4, t0
	ld t0, 456(a3)
	mul a7, t0, t6
	ld t1, 752(s2)
	mulhu t0, t0, t6
	add a5, a5, a7
	sltu a7, a5, a7
	ld t2, 1224(a3)
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	and t1, t1, t2
	add a4, a4, t0
	sd a5, 896(a3)
	addi a5, zero, 0
	or a0, a0, t1
	ld t0, 472(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	sd a0, 272(a3)
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	addi a0, zero, 0
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t1, 88(s2)
	ld t0, 464(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	and t1, t1, s0
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	or a0, a0, t1
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t1, 184(s2)
	sd a6, 904(a3)
	addi a6, zero, 0
	ld t0, 472(a3)
	and t1, t1, s5
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	or a0, a0, t1
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	ld t1, 280(s2)
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 912(a3)
	and t1, t1, s6
	addi a4, zero, 0
	sd a5, 920(a3)
	addi a5, zero, 0
	or a0, a0, t1
	addi a4, zero, 38
	ld t3, 864(a3)
	ld a7, 896(a3)
	ld t1, 376(s2)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t3, t3, t0
	ld t2, 1192(a3)
	sltu a5, t3, t0
	ld t4, 872(a3)
	ld a7, 904(a3)
	and t1, t1, t2
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t4, t4, t0
	or a0, a0, t1
	sltu a6, t4, t0
	add t4, t4, a1
	sltu a7, t4, a1
	ld t1, 472(s2)
	add a6, a6, a7
	add t4, t4, a5
	sltu a7, t4, a5
	ld t2, 1200(a3)
	add a6, a6, a7
	ld t5, 880(a3)
	ld a7, 912(a3)
	and t1, t1, t2
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t5, t5, t0
	or a0, a0, t1
	sltu a5, t5, t0
	add t5, t5, a2
	sltu a7, t5, a2
	ld t1, 568(s2)
	add a5, a5, a7
	add t5, t5, a6
	sltu a7, t5, a6
	ld t2, 1208(a3)
	add a5, a5, a7
	ld t6, 888(a3)
	ld a7, 920(a3)
	and t1, t1, t2
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t6, t6, t0
	or a0, a0, t1
	sltu a6, t6, t0
	add t6, t6, a1
	sltu a7, t6, a1
	ld t1, 664(s2)
	add a6, a6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	ld t2, 1216(a3)
	add a6, a6, a7
	add a5, a2, a6
	mul a7, a5, a4
	and t1, t1, t2
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	or a0, a0, t1
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	ld t1, 760(s2)
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	ld t2, 1224(a3)
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	and t1, t1, t2
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	or a0, a0, t1
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 160(a3)
	sd a0, 280(a3)
	sd t4, 168(a3)
	sd t5, 176(a3)
	sd t6, 184(a3)
	addi s1, s1, 1
	andi a1, s1, 31
	addi a2, zero, 768
	mul a1, a1, a2
	lla s2, {VG_ED25519_COMB}
	add s2, s2, a1
	addi a1, s1, -33
	beqz a1, 21f
	j 22f
21:
	addi s6, zero, 4
23:
	call {vg_ed25519_verify_double_xyz}
	addi s6, s6, -1
	bnez s6, 23b
	ld t3, 512(a3)
	ld t4, 520(a3)
	ld t5, 528(a3)
	ld t6, 536(a3)
	addi a4, zero, 0
	addi a5, zero, 0
	addi a6, zero, 0
	ld t0, 416(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 864(a3)
	addi a4, zero, 0
	ld t0, 424(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 416(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 872(a3)
	addi a5, zero, 0
	ld t0, 432(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 424(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 416(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 880(a3)
	addi a6, zero, 0
	ld t0, 440(a3)
	mul a7, t0, t3
	mulhu t0, t0, t3
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 432(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 424(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	ld t0, 416(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 888(a3)
	addi a4, zero, 0
	ld t0, 440(a3)
	mul a7, t0, t4
	mulhu t0, t0, t4
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 432(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	ld t0, 424(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a5, a5, a7
	sltu a7, a5, a7
	add t0, t0, a7
	add a6, a6, t0
	sltu t0, a6, t0
	add a4, a4, t0
	sd a5, 896(a3)
	addi a5, zero, 0
	ld t0, 440(a3)
	mul a7, t0, t5
	mulhu t0, t0, t5
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	ld t0, 432(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a6, a6, a7
	sltu a7, a6, a7
	add t0, t0, a7
	add a4, a4, t0
	sltu t0, a4, t0
	add a5, a5, t0
	sd a6, 904(a3)
	addi a6, zero, 0
	ld t0, 440(a3)
	mul a7, t0, t6
	mulhu t0, t0, t6
	add a4, a4, a7
	sltu a7, a4, a7
	add t0, t0, a7
	add a5, a5, t0
	sltu t0, a5, t0
	add a6, a6, t0
	sd a4, 912(a3)
	addi a4, zero, 0
	sd a5, 920(a3)
	addi a5, zero, 0
	addi a4, zero, 38
	ld t3, 864(a3)
	ld a7, 896(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t3, t3, t0
	sltu a5, t3, t0
	ld t4, 872(a3)
	ld a7, 904(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t4, t4, t0
	sltu a6, t4, t0
	add t4, t4, a1
	sltu a7, t4, a1
	add a6, a6, a7
	add t4, t4, a5
	sltu a7, t4, a5
	add a6, a6, a7
	ld t5, 880(a3)
	ld a7, 912(a3)
	mul t0, a7, a4
	mulhu a1, a7, a4
	add t5, t5, t0
	sltu a5, t5, t0
	add t5, t5, a2
	sltu a7, t5, a2
	add a5, a5, a7
	add t5, t5, a6
	sltu a7, t5, a6
	add a5, a5, a7
	ld t6, 888(a3)
	ld a7, 920(a3)
	mul t0, a7, a4
	mulhu a2, a7, a4
	add t6, t6, t0
	sltu a6, t6, t0
	add t6, t6, a1
	sltu a7, t6, a1
	add a6, a6, a7
	add t6, t6, a5
	sltu a7, t6, a5
	add a6, a6, a7
	add a5, a2, a6
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	mul a7, a5, a4
	add t3, t3, a7
	sltu t0, t3, a7
	add t4, t4, t0
	sltu t0, t4, t0
	add t5, t5, t0
	sltu t0, t5, t0
	add t6, t6, t0
	sltu a5, t6, t0
	sd t3, 160(a3)
	sd t4, 168(a3)
	sd t5, 176(a3)
	sd t6, 184(a3)
22:
	addi a4, s1, -65
	bnez a4, 20b
	ld ra, 1240(a3)
	ret
	.option pop
