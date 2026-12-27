// The functions of `src/internal/vg_p521_hcomb_madd1_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_madd1_ifma:
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+3328]
	vpternlogq zmm0, zmm22, zmm29, 216
	vpternlogq zmm11, zmm22, zmm29, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+3392]
	vpternlogq zmm1, zmm22, zmm29, 216
	vpternlogq zmm12, zmm22, zmm29, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+3456]
	vpternlogq zmm2, zmm22, zmm29, 216
	vpternlogq zmm13, zmm22, zmm29, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+3520]
	vpternlogq zmm3, zmm22, zmm29, 216
	vpternlogq zmm14, zmm22, zmm29, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+3584]
	vpternlogq zmm4, zmm22, zmm29, 216
	vpternlogq zmm15, zmm22, zmm29, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+3648]
	vpternlogq zmm5, zmm22, zmm29, 216
	vpternlogq zmm16, zmm22, zmm29, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5120]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+3712]
	vpternlogq zmm6, zmm22, zmm29, 216
	vpternlogq zmm17, zmm22, zmm29, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5184]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+3776]
	vpternlogq zmm7, zmm22, zmm29, 216
	vpternlogq zmm18, zmm22, zmm29, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5248]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+3840]
	vpternlogq zmm8, zmm22, zmm29, 216
	vpternlogq zmm19, zmm22, zmm29, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5312]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+3904]
	vpternlogq zmm9, zmm22, zmm29, 216
	vpternlogq zmm20, zmm22, zmm29, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5376]
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+3968]
	vpternlogq zmm10, zmm22, zmm29, 216
	vpternlogq zmm21, zmm22, zmm29, 216
	ret
	.p2align 6
