// The functions of `src/internal/vg_p521_hcomb_dw0_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_hcomb_dw0_ifma:
	vmovdqu64 ymm31, YMMWORD PTR [r10+136]
	vmovdqu64 ymm0, YMMWORD PTR [rdi+4032]
	vpaddq ymm22, ymm0, ymm0
	vpermq ymm22, ymm22, 170
	vpternlogq ymm0, ymm22, ymm31, 216
	vpternlogq ymm11, ymm22, ymm31, 216
	vmovdqu64 ymm1, YMMWORD PTR [rdi+4064]
	vpaddq ymm22, ymm1, ymm1
	vpermq ymm22, ymm22, 170
	vpternlogq ymm1, ymm22, ymm31, 216
	vpternlogq ymm12, ymm22, ymm31, 216
	vmovdqu64 ymm2, YMMWORD PTR [rdi+4096]
	vpaddq ymm22, ymm2, ymm2
	vpermq ymm22, ymm22, 170
	vpternlogq ymm2, ymm22, ymm31, 216
	vpternlogq ymm13, ymm22, ymm31, 216
	vmovdqu64 ymm3, YMMWORD PTR [rdi+4128]
	vpaddq ymm22, ymm3, ymm3
	vpermq ymm22, ymm22, 170
	vpternlogq ymm3, ymm22, ymm31, 216
	vpternlogq ymm14, ymm22, ymm31, 216
	vmovdqu64 ymm4, YMMWORD PTR [rdi+4160]
	vpaddq ymm22, ymm4, ymm4
	vpermq ymm22, ymm22, 170
	vpternlogq ymm4, ymm22, ymm31, 216
	vpternlogq ymm15, ymm22, ymm31, 216
	vmovdqu64 ymm5, YMMWORD PTR [rdi+4192]
	vpaddq ymm22, ymm5, ymm5
	vpermq ymm22, ymm22, 170
	vpternlogq ymm5, ymm22, ymm31, 216
	vpternlogq ymm16, ymm22, ymm31, 216
	vmovdqu64 ymm6, YMMWORD PTR [rdi+4224]
	vpaddq ymm22, ymm6, ymm6
	vpermq ymm22, ymm22, 170
	vpternlogq ymm6, ymm22, ymm31, 216
	vpternlogq ymm17, ymm22, ymm31, 216
	vmovdqu64 ymm7, YMMWORD PTR [rdi+4256]
	vpaddq ymm22, ymm7, ymm7
	vpermq ymm22, ymm22, 170
	vpternlogq ymm7, ymm22, ymm31, 216
	vpternlogq ymm18, ymm22, ymm31, 216
	vmovdqu64 ymm8, YMMWORD PTR [rdi+4288]
	vpaddq ymm22, ymm8, ymm8
	vpermq ymm22, ymm22, 170
	vpternlogq ymm8, ymm22, ymm31, 216
	vpternlogq ymm19, ymm22, ymm31, 216
	vmovdqu64 ymm9, YMMWORD PTR [rdi+4320]
	vpaddq ymm22, ymm9, ymm9
	vpermq ymm22, ymm22, 170
	vpternlogq ymm9, ymm22, ymm31, 216
	vpternlogq ymm20, ymm22, ymm31, 216
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4352]
	vpaddq ymm22, ymm10, ymm10
	vpermq ymm22, ymm22, 170
	vpternlogq ymm10, ymm22, ymm31, 216
	vpternlogq ymm21, ymm22, ymm31, 216
	ret
	.p2align 6
