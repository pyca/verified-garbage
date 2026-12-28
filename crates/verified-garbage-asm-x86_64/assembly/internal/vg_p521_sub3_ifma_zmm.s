// The functions of `src/internal/vg_p521_sub3_ifma_zmm.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_sub3_ifma_zmm:
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+r8*2]
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+r8*2+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+r8*2+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+r8*2+192]
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+r8*2+256]
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+r8*2+320]
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+r8*2+384]
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+r8*2+448]
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+r8*2+512]
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+r8*2+576]
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+r8*2+640]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+r9*2]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+r9*2+64]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+r9*2+128]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+r9*2+192]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+r9*2+256]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+r9*2+320]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+r9*2+384]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+r9*2+448]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+r9*2+512]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+r9*2+576]
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+r9*2+640]
	vpsubq zmm11, zmm11, zmm0
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8768]
	vpermq zmm22, zmm22, 0
	vpaddq zmm11, zmm11, zmm22
	vpsllq zmm22, zmm22, 1
	vpaddq zmm11, zmm11, zmm22
	vpsubq zmm12, zmm12, zmm1
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8832]
	vpermq zmm22, zmm22, 0
	vpaddq zmm12, zmm12, zmm22
	vpsllq zmm22, zmm22, 1
	vpaddq zmm12, zmm12, zmm22
	vpsubq zmm13, zmm13, zmm2
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8896]
	vpermq zmm22, zmm22, 0
	vpaddq zmm13, zmm13, zmm22
	vpsllq zmm22, zmm22, 1
	vpaddq zmm13, zmm13, zmm22
	vpsubq zmm14, zmm14, zmm3
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8960]
	vpermq zmm22, zmm22, 0
	vpaddq zmm14, zmm14, zmm22
	vpsllq zmm22, zmm22, 1
	vpaddq zmm14, zmm14, zmm22
	vpsubq zmm15, zmm15, zmm4
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+9024]
	vpermq zmm22, zmm22, 0
	vpaddq zmm15, zmm15, zmm22
	vpsllq zmm22, zmm22, 1
	vpaddq zmm15, zmm15, zmm22
	vpsubq zmm16, zmm16, zmm5
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+9088]
	vpermq zmm22, zmm22, 0
	vpaddq zmm16, zmm16, zmm22
	vpsllq zmm22, zmm22, 1
	vpaddq zmm16, zmm16, zmm22
	vpsubq zmm17, zmm17, zmm6
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+9152]
	vpermq zmm22, zmm22, 0
	vpaddq zmm17, zmm17, zmm22
	vpsllq zmm22, zmm22, 1
	vpaddq zmm17, zmm17, zmm22
	vpsubq zmm18, zmm18, zmm7
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+9216]
	vpermq zmm22, zmm22, 0
	vpaddq zmm18, zmm18, zmm22
	vpsllq zmm22, zmm22, 1
	vpaddq zmm18, zmm18, zmm22
	vpsubq zmm19, zmm19, zmm8
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+9280]
	vpermq zmm22, zmm22, 0
	vpaddq zmm19, zmm19, zmm22
	vpsllq zmm22, zmm22, 1
	vpaddq zmm19, zmm19, zmm22
	vpsubq zmm20, zmm20, zmm9
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+9344]
	vpermq zmm22, zmm22, 0
	vpaddq zmm20, zmm20, zmm22
	vpsllq zmm22, zmm22, 1
	vpaddq zmm20, zmm20, zmm22
	vpsubq zmm21, zmm21, zmm10
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+9408]
	vpermq zmm22, zmm22, 0
	vpaddq zmm21, zmm21, zmm22
	vpsllq zmm22, zmm22, 1
	vpaddq zmm21, zmm21, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2], zmm11
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+64], zmm12
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+128], zmm13
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+192], zmm14
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+256], zmm15
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+320], zmm16
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+384], zmm17
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+448], zmm18
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+512], zmm19
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+576], zmm20
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+640], zmm21
	ret
	.p2align 6
