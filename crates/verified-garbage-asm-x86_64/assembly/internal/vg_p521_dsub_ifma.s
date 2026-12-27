// The functions of `src/internal/vg_p521_dsub_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_dsub_ifma:
	vmovdqu64 ymm0, YMMWORD PTR [r8]
	vmovdqu64 ymm1, YMMWORD PTR [r8+32]
	vmovdqu64 ymm2, YMMWORD PTR [r8+64]
	vmovdqu64 ymm3, YMMWORD PTR [r8+96]
	vmovdqu64 ymm4, YMMWORD PTR [r8+128]
	vmovdqu64 ymm5, YMMWORD PTR [r8+160]
	vmovdqu64 ymm6, YMMWORD PTR [r8+192]
	vmovdqu64 ymm7, YMMWORD PTR [r8+224]
	vmovdqu64 ymm8, YMMWORD PTR [r8+256]
	vmovdqu64 ymm9, YMMWORD PTR [r8+288]
	vmovdqu64 ymm10, YMMWORD PTR [r8+320]
	vmovdqu64 ymm11, YMMWORD PTR [r9]
	vmovdqu64 ymm12, YMMWORD PTR [r9+32]
	vmovdqu64 ymm13, YMMWORD PTR [r9+64]
	vmovdqu64 ymm14, YMMWORD PTR [r9+96]
	vmovdqu64 ymm15, YMMWORD PTR [r9+128]
	vmovdqu64 ymm16, YMMWORD PTR [r9+160]
	vmovdqu64 ymm17, YMMWORD PTR [r9+192]
	vmovdqu64 ymm18, YMMWORD PTR [r9+224]
	vmovdqu64 ymm19, YMMWORD PTR [r9+256]
	vmovdqu64 ymm20, YMMWORD PTR [r9+288]
	vmovdqu64 ymm21, YMMWORD PTR [r9+320]
	vpsllq ymm11, ymm11, 1
	vpsubq ymm11, ymm11, ymm0
	vpsllq ymm12, ymm12, 1
	vpsubq ymm12, ymm12, ymm1
	vpsllq ymm13, ymm13, 1
	vpsubq ymm13, ymm13, ymm2
	vpsllq ymm14, ymm14, 1
	vpsubq ymm14, ymm14, ymm3
	vpsllq ymm15, ymm15, 1
	vpsubq ymm15, ymm15, ymm4
	vpsllq ymm16, ymm16, 1
	vpsubq ymm16, ymm16, ymm5
	vpsllq ymm17, ymm17, 1
	vpsubq ymm17, ymm17, ymm6
	vpsllq ymm18, ymm18, 1
	vpsubq ymm18, ymm18, ymm7
	vpsllq ymm19, ymm19, 1
	vpsubq ymm19, ymm19, ymm8
	vpsllq ymm20, ymm20, 1
	vpsubq ymm20, ymm20, ymm9
	vpsllq ymm21, ymm21, 1
	vpsubq ymm21, ymm21, ymm10
	vmovdqu64 YMMWORD PTR [rdx], ymm11
	vmovdqu64 YMMWORD PTR [rdx+32], ymm12
	vmovdqu64 YMMWORD PTR [rdx+64], ymm13
	vmovdqu64 YMMWORD PTR [rdx+96], ymm14
	vmovdqu64 YMMWORD PTR [rdx+128], ymm15
	vmovdqu64 YMMWORD PTR [rdx+160], ymm16
	vmovdqu64 YMMWORD PTR [rdx+192], ymm17
	vmovdqu64 YMMWORD PTR [rdx+224], ymm18
	vmovdqu64 YMMWORD PTR [rdx+256], ymm19
	vmovdqu64 YMMWORD PTR [rdx+288], ymm20
	vmovdqu64 YMMWORD PTR [rdx+320], ymm21
	ret
	.p2align 6
