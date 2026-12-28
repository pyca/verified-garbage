// The functions of `src/internal/vg_p384_sel_y8_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_sel_y8_ifma:
	mov eax, 240
	kmovw k7, eax
	vpbroadcastq zmm5, QWORD PTR [rbx]
	vpbroadcastq zmm7, QWORD PTR [rbx+24]
	vpblendmq zmm5 {k7}, zmm5, zmm7
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+7936]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm17, zmm5, 43
	vpsraq zmm17, zmm17, 63
	vpbroadcastq zmm8, QWORD PTR [rdi+8000]
	vpternlogq zmm5, zmm17, zmm8, 210
	vpsllq zmm16, zmm5, 47
	vpsraq zmm16, zmm16, 63
	vpbroadcastq zmm9, QWORD PTR [rdi+8008]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 3
	vpsrlq zmm13, zmm11, 6
	vpsrlq zmm14, zmm11, 9
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vpbroadcastq zmm4, QWORD PTR [rdi+8016]
	vpternlogq zmm4, zmm12, zmm13, 224
	vpbroadcastq zmm15, QWORD PTR [rdi+8024]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+26112]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+26176]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+26240]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+26304]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm20 {k7}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+26368]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+26432]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+26496]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+26560]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm21 {k7}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+26624]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+26688]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+26752]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+26816]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm22 {k7}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+26880]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+26944]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+27008]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+27072]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm23 {k7}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+27136]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+27200]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+27264]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+27328]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm24 {k7}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+27392]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+27456]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+27520]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+27584]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm25 {k7}, zmm0, zmm5
	vpbroadcastq zmm15, QWORD PTR [rdi+8032]
	vpandq zmm0, zmm20, zmm15
	vpbroadcastq zmm27, QWORD PTR [rdi+8040]
	vpsubq zmm27, zmm27, zmm0
	vpternlogq zmm0, zmm27, zmm17, 216
	vpsrlq zmm1, zmm20, 48
	vpsllq zmm27, zmm21, 16
	vpternlogq zmm1, zmm27, zmm15, 248
	vpbroadcastq zmm27, QWORD PTR [rdi+8048]
	vpsubq zmm27, zmm27, zmm1
	vpternlogq zmm1, zmm27, zmm17, 216
	vpsrlq zmm2, zmm21, 32
	vpsllq zmm27, zmm22, 32
	vpternlogq zmm2, zmm27, zmm15, 248
	vpbroadcastq zmm27, QWORD PTR [rdi+8056]
	vpsubq zmm27, zmm27, zmm2
	vpternlogq zmm2, zmm27, zmm17, 216
	vpsrlq zmm3, zmm22, 16
	vpbroadcastq zmm27, QWORD PTR [rdi+8064]
	vpsubq zmm27, zmm27, zmm3
	vpternlogq zmm3, zmm27, zmm17, 216
	vpandq zmm4, zmm23, zmm15
	vpbroadcastq zmm27, QWORD PTR [rdi+8072]
	vpsubq zmm27, zmm27, zmm4
	vpternlogq zmm4, zmm27, zmm17, 216
	vpsrlq zmm5, zmm23, 48
	vpsllq zmm27, zmm24, 16
	vpternlogq zmm5, zmm27, zmm15, 248
	vpbroadcastq zmm27, QWORD PTR [rdi+8080]
	vpsubq zmm27, zmm27, zmm5
	vpternlogq zmm5, zmm27, zmm17, 216
	vpsrlq zmm6, zmm24, 32
	vpsllq zmm27, zmm25, 32
	vpternlogq zmm6, zmm27, zmm15, 248
	vpbroadcastq zmm27, QWORD PTR [rdi+8088]
	vpsubq zmm27, zmm27, zmm6
	vpternlogq zmm6, zmm27, zmm17, 216
	vpsrlq zmm7, zmm25, 16
	vpbroadcastq zmm27, QWORD PTR [rdi+8096]
	vpsubq zmm27, zmm27, zmm7
	vpternlogq zmm7, zmm27, zmm17, 216
	ret
	.p2align 6
