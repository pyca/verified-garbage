// The functions of `src/internal/vg_p521_hcomb_madd3_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_madd3_ifma:
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
	vpermq zmm11, zmm0, 255
	vpaddq zmm22, zmm0, zmm0
	vpaddq zmm22, zmm22, zmm11
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3328]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm0, zmm22
	vpternlogq zmm11, zmm24, zmm30, 216
	vpternlogq zmm0, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm0
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4032]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm0, zmm22
	vpermq zmm12, zmm1, 255
	vpaddq zmm22, zmm1, zmm1
	vpaddq zmm22, zmm22, zmm12
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3392]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm1, zmm22
	vpternlogq zmm12, zmm24, zmm30, 216
	vpternlogq zmm1, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm1
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4096]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm1, zmm22
	vpermq zmm13, zmm2, 255
	vpaddq zmm22, zmm2, zmm2
	vpaddq zmm22, zmm22, zmm13
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3456]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm2, zmm22
	vpternlogq zmm13, zmm24, zmm30, 216
	vpternlogq zmm2, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm2
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4160]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm2, zmm22
	vpermq zmm14, zmm3, 255
	vpaddq zmm22, zmm3, zmm3
	vpaddq zmm22, zmm22, zmm14
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3520]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm3, zmm22
	vpternlogq zmm14, zmm24, zmm30, 216
	vpternlogq zmm3, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm3
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4224]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm3, zmm22
	vpermq zmm15, zmm4, 255
	vpaddq zmm22, zmm4, zmm4
	vpaddq zmm22, zmm22, zmm15
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3584]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm4, zmm22
	vpternlogq zmm15, zmm24, zmm30, 216
	vpternlogq zmm4, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm4
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4288]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4992]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm4, zmm22
	vpermq zmm16, zmm5, 255
	vpaddq zmm22, zmm5, zmm5
	vpaddq zmm22, zmm22, zmm16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3648]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm5, zmm22
	vpternlogq zmm16, zmm24, zmm30, 216
	vpternlogq zmm5, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm5
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4352]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5056]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm5, zmm22
	vpermq zmm17, zmm6, 255
	vpaddq zmm22, zmm6, zmm6
	vpaddq zmm22, zmm22, zmm17
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3712]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm6, zmm22
	vpternlogq zmm17, zmm24, zmm30, 216
	vpternlogq zmm6, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm6
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4416]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm6, zmm22
	vpermq zmm18, zmm7, 255
	vpaddq zmm22, zmm7, zmm7
	vpaddq zmm22, zmm22, zmm18
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3776]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm7, zmm22
	vpternlogq zmm18, zmm24, zmm30, 216
	vpternlogq zmm7, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm7
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4480]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm7, zmm22
	vpermq zmm19, zmm8, 255
	vpaddq zmm22, zmm8, zmm8
	vpaddq zmm22, zmm22, zmm19
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3840]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm8, zmm22
	vpternlogq zmm19, zmm24, zmm30, 216
	vpternlogq zmm8, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm8
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4544]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm8, zmm22
	vpermq zmm20, zmm9, 255
	vpaddq zmm22, zmm9, zmm9
	vpaddq zmm22, zmm22, zmm20
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3904]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm9, zmm22
	vpternlogq zmm20, zmm24, zmm30, 216
	vpternlogq zmm9, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm9
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4608]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm9, zmm22
	vpermq zmm21, zmm10, 255
	vpaddq zmm22, zmm10, zmm10
	vpaddq zmm22, zmm22, zmm21
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+3968]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm10, zmm22
	vpternlogq zmm21, zmm24, zmm30, 216
	vpternlogq zmm10, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm10
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4672]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm10, zmm22
	ret
	.p2align 6
