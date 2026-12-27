// The functions of `src/internal/vg_p521_hcomb_sum0_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_sum0_ifma:
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3680]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4032]
	vpermq ymm11, ymm22, 68
	vpermq ymm23, ymm0, 68
	vpternlogq ymm11, ymm23, ymm31, 216
	vpermq ymm0, ymm0, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm0, ymm22, ymm31, 216
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3712]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4064]
	vpermq ymm12, ymm22, 68
	vpermq ymm23, ymm1, 68
	vpternlogq ymm12, ymm23, ymm31, 216
	vpermq ymm1, ymm1, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm1, ymm22, ymm31, 216
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3744]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4096]
	vpermq ymm13, ymm22, 68
	vpermq ymm23, ymm2, 68
	vpternlogq ymm13, ymm23, ymm31, 216
	vpermq ymm2, ymm2, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm2, ymm22, ymm31, 216
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3776]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4128]
	vpermq ymm14, ymm22, 68
	vpermq ymm23, ymm3, 68
	vpternlogq ymm14, ymm23, ymm31, 216
	vpermq ymm3, ymm3, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm3, ymm22, ymm31, 216
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3808]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4160]
	vpermq ymm15, ymm22, 68
	vpermq ymm23, ymm4, 68
	vpternlogq ymm15, ymm23, ymm31, 216
	vpermq ymm4, ymm4, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm4, ymm22, ymm31, 216
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3840]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4192]
	vpermq ymm16, ymm22, 68
	vpermq ymm23, ymm5, 68
	vpternlogq ymm16, ymm23, ymm31, 216
	vpermq ymm5, ymm5, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm5, ymm22, ymm31, 216
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3872]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4224]
	vpermq ymm17, ymm22, 68
	vpermq ymm23, ymm6, 68
	vpternlogq ymm17, ymm23, ymm31, 216
	vpermq ymm6, ymm6, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm6, ymm22, ymm31, 216
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3904]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4256]
	vpermq ymm18, ymm22, 68
	vpermq ymm23, ymm7, 68
	vpternlogq ymm18, ymm23, ymm31, 216
	vpermq ymm7, ymm7, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm7, ymm22, ymm31, 216
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3936]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4288]
	vpermq ymm19, ymm22, 68
	vpermq ymm23, ymm8, 68
	vpternlogq ymm19, ymm23, ymm31, 216
	vpermq ymm8, ymm8, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm8, ymm22, ymm31, 216
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3968]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4320]
	vpermq ymm20, ymm22, 68
	vpermq ymm23, ymm9, 68
	vpternlogq ymm20, ymm23, ymm31, 216
	vpermq ymm9, ymm9, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm9, ymm22, ymm31, 216
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4000]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4352]
	vpermq ymm21, ymm22, 68
	vpermq ymm23, ymm10, 68
	vpternlogq ymm21, ymm23, ymm31, 216
	vpermq ymm10, ymm10, 187
	vpermq ymm22, ymm22, 187
	vpternlogq ymm10, ymm22, ymm31, 216
	ret
	.p2align 6
