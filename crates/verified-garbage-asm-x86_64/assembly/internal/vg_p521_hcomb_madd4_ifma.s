// The functions of `src/internal/vg_p521_hcomb_madd4_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_madd4_ifma:
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vmovdqu64 zmm30, ZMMWORD PTR [r10+240]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5440]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm0, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm0, 255
	vpsubq zmm24, zmm0, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4032]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4032], zmm23
	vpternlogq zmm22, zmm0, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5504]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm1, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm1, 255
	vpsubq zmm24, zmm1, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4096]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm23
	vpternlogq zmm22, zmm1, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5568]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm2, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm2, 255
	vpsubq zmm24, zmm2, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4160]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm23
	vpternlogq zmm22, zmm2, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5632]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm3, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm3, 255
	vpsubq zmm24, zmm3, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4224]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm23
	vpternlogq zmm22, zmm3, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5696]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm4, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm4, 255
	vpsubq zmm24, zmm4, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4288]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm23
	vpternlogq zmm22, zmm4, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5760]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm5, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm5, 255
	vpsubq zmm24, zmm5, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4352]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm23
	vpternlogq zmm22, zmm5, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5824]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm6, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm6, 255
	vpsubq zmm24, zmm6, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4416]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm23
	vpternlogq zmm22, zmm6, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5888]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm7, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm7, 255
	vpsubq zmm24, zmm7, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4480]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm23
	vpternlogq zmm22, zmm7, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5952]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm8, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm8, 255
	vpsubq zmm24, zmm8, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4544]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm23
	vpternlogq zmm22, zmm8, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6016]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm9, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm9, 255
	vpsubq zmm24, zmm9, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4608]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm23
	vpternlogq zmm22, zmm9, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6080]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm10, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm10, 255
	vpsubq zmm24, zmm10, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+4672]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm23
	vpternlogq zmm22, zmm10, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm22
	ret
	.p2align 6
