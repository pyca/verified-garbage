// The functions of `src/internal/vg_p384_sel_y1_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_sel_y1_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm18, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm19, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm20, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm21, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm22, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm23, ZMMWORD PTR [r8+704]
	vmovdqu64 zmm24, ZMMWORD PTR [r8+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r8+832]
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm18, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm19, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm20, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm21, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3072]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3136]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3200]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3264]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm22, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3328]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3392]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3520]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm23, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3584]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3648]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3712]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3776]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm24, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3840]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3904]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3968]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+4032]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm25, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	ret
	.cfi_endproc
	.p2align 6
