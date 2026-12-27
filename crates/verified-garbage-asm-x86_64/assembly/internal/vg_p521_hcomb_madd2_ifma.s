// The functions of `src/internal/vg_p521_hcomb_madd2_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_madd2_ifma:
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+152]
	vmovdqu64 ZMMWORD PTR [rdi+3328], zmm0
	vpermq zmm11, zmm0, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4032]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm0, zmm31, 216
	vmovdqa64 zmm0, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3392], zmm1
	vpermq zmm12, zmm1, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4096]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm1, zmm31, 216
	vmovdqa64 zmm1, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3456], zmm2
	vpermq zmm13, zmm2, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4160]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm2, zmm31, 216
	vmovdqa64 zmm2, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3520], zmm3
	vpermq zmm14, zmm3, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4224]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm3, zmm31, 216
	vmovdqa64 zmm3, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3584], zmm4
	vpermq zmm15, zmm4, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4288]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+4992]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm4, zmm31, 216
	vmovdqa64 zmm4, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3648], zmm5
	vpermq zmm16, zmm5, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4352]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5056]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm5, zmm31, 216
	vmovdqa64 zmm5, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3712], zmm6
	vpermq zmm17, zmm6, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4416]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm6, zmm31, 216
	vmovdqa64 zmm6, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3776], zmm7
	vpermq zmm18, zmm7, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4480]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm7, zmm31, 216
	vmovdqa64 zmm7, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3840], zmm8
	vpermq zmm19, zmm8, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4544]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm8, zmm31, 216
	vmovdqa64 zmm8, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3904], zmm9
	vpermq zmm20, zmm9, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4608]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm9, zmm31, 216
	vmovdqa64 zmm9, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+3968], zmm10
	vpermq zmm21, zmm10, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4672]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm10, zmm31, 216
	vmovdqa64 zmm10, zmm22
	ret
	.p2align 6
