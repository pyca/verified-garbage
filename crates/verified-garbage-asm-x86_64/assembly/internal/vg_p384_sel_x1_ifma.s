// The functions of `src/internal/vg_p384_sel_x1_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_sel_x1_ifma:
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
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	ret
	.cfi_endproc
	.p2align 6
