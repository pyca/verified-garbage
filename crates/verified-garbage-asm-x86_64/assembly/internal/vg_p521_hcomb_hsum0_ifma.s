// The functions of `src/internal/vg_p521_hcomb_hsum0_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_hsum0_ifma:
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4032]
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4096]
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4160]
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4224]
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4288]
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4352]
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4416]
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4480]
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4544]
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4608]
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4672]
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vextracti64x4 YMMWORD PTR [rdi+4032], zmm0, 1
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
	vextracti64x4 YMMWORD PTR [rdi+4064], zmm1, 1
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
	vextracti64x4 YMMWORD PTR [rdi+4096], zmm2, 1
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
	vextracti64x4 YMMWORD PTR [rdi+4128], zmm3, 1
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
	vextracti64x4 YMMWORD PTR [rdi+4160], zmm4, 1
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
	vextracti64x4 YMMWORD PTR [rdi+4192], zmm5, 1
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
	vextracti64x4 YMMWORD PTR [rdi+4224], zmm6, 1
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
	vextracti64x4 YMMWORD PTR [rdi+4256], zmm7, 1
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
	vextracti64x4 YMMWORD PTR [rdi+4288], zmm8, 1
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
	vextracti64x4 YMMWORD PTR [rdi+4320], zmm9, 1
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	vextracti64x4 YMMWORD PTR [rdi+4352], zmm10, 1
	vpbroadcastq ymm11, QWORD PTR [rdi+3104]
	vpbroadcastq ymm12, QWORD PTR [rdi+3112]
	vpbroadcastq ymm13, QWORD PTR [rdi+3120]
	vpbroadcastq ymm14, QWORD PTR [rdi+3128]
	vpbroadcastq ymm15, QWORD PTR [rdi+3136]
	vpbroadcastq ymm16, QWORD PTR [rdi+3144]
	vpbroadcastq ymm17, QWORD PTR [rdi+3152]
	vpbroadcastq ymm18, QWORD PTR [rdi+3160]
	vpbroadcastq ymm19, QWORD PTR [rdi+3168]
	vpbroadcastq ymm20, QWORD PTR [rdi+3176]
	vpbroadcastq ymm21, QWORD PTR [rdi+3184]
	ret
	.p2align 6
