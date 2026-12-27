// The functions of `src/internal/vg_p521_hcomb_sum1_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_sum1_ifma:
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vpermq ymm22, ymm0, 238
	vpsubq ymm0, ymm22, ymm0
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3680]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4032]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm11, ymm0
	vpternlogq ymm11, ymm23, ymm31, 216
	vpternlogq ymm0, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vpermq ymm22, ymm1, 238
	vpsubq ymm1, ymm22, ymm1
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm1
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3712]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4064]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm12, ymm1
	vpternlogq ymm12, ymm23, ymm31, 216
	vpternlogq ymm1, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vpermq ymm22, ymm2, 238
	vpsubq ymm2, ymm22, ymm2
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm2
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3744]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4096]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm13, ymm2
	vpternlogq ymm13, ymm23, ymm31, 216
	vpternlogq ymm2, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vpermq ymm22, ymm3, 238
	vpsubq ymm3, ymm22, ymm3
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm3
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3776]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4128]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm14, ymm3
	vpternlogq ymm14, ymm23, ymm31, 216
	vpternlogq ymm3, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vpermq ymm22, ymm4, 238
	vpsubq ymm4, ymm22, ymm4
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm4
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3808]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4160]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm15, ymm4
	vpternlogq ymm15, ymm23, ymm31, 216
	vpternlogq ymm4, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vpermq ymm22, ymm5, 238
	vpsubq ymm5, ymm22, ymm5
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm5
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3840]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4192]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm16, ymm5
	vpternlogq ymm16, ymm23, ymm31, 216
	vpternlogq ymm5, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vpermq ymm22, ymm6, 238
	vpsubq ymm6, ymm22, ymm6
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm6
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3872]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4224]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm17, ymm6
	vpternlogq ymm17, ymm23, ymm31, 216
	vpternlogq ymm6, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vpermq ymm22, ymm7, 238
	vpsubq ymm7, ymm22, ymm7
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm7
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3904]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4256]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm18, ymm7
	vpternlogq ymm18, ymm23, ymm31, 216
	vpternlogq ymm7, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vpermq ymm22, ymm8, 238
	vpsubq ymm8, ymm22, ymm8
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm8
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3936]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4288]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm19, ymm8
	vpternlogq ymm19, ymm23, ymm31, 216
	vpternlogq ymm8, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vpermq ymm22, ymm9, 238
	vpsubq ymm9, ymm22, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm9
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3968]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4320]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm20, ymm9
	vpternlogq ymm20, ymm23, ymm31, 216
	vpternlogq ymm9, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vpermq ymm22, ymm10, 238
	vpsubq ymm10, ymm22, ymm10
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm10
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4000]
	vpermq ymm22, ymm22, 68
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4352]
	vpermq ymm23, ymm23, 68
	vmovdqa64 ymm21, ymm10
	vpternlogq ymm21, ymm23, ymm31, 216
	vpternlogq ymm10, ymm22, ymm31, 216
	ret
	.p2align 6
