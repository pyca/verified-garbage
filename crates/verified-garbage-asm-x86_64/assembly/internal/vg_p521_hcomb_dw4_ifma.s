// The functions of `src/internal/vg_p521_hcomb_dw4_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_dw4_ifma:
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4032]
	vpermq ymm23, ymm0, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4064]
	vpermq ymm23, ymm1, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4096]
	vpermq ymm23, ymm2, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4128]
	vpermq ymm23, ymm3, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4160]
	vpermq ymm23, ymm4, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4192]
	vpermq ymm23, ymm5, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4224]
	vpermq ymm23, ymm6, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4256]
	vpermq ymm23, ymm7, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4288]
	vpermq ymm23, ymm8, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4320]
	vpermq ymm23, ymm9, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4352]
	vpermq ymm23, ymm10, 0
	vpsubq ymm23, ymm23, ymm22
	vpternlogq ymm22, ymm23, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm22
	ret
	.p2align 6
