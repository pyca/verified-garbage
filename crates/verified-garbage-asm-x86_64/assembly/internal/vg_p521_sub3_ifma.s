// The functions of `src/internal/vg_p521_sub3_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_sub3_ifma:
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
	vpsubq ymm11, ymm11, ymm0
	vpbroadcastq ymm22, QWORD PTR [rdi+3328]
	vpaddq ymm11, ymm11, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm11, ymm11, ymm22
	vpsubq ymm12, ymm12, ymm1
	vpbroadcastq ymm22, QWORD PTR [rdi+3360]
	vpaddq ymm12, ymm12, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm12, ymm12, ymm22
	vpsubq ymm13, ymm13, ymm2
	vpbroadcastq ymm22, QWORD PTR [rdi+3392]
	vpaddq ymm13, ymm13, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm13, ymm13, ymm22
	vpsubq ymm14, ymm14, ymm3
	vpbroadcastq ymm22, QWORD PTR [rdi+3424]
	vpaddq ymm14, ymm14, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm14, ymm14, ymm22
	vpsubq ymm15, ymm15, ymm4
	vpbroadcastq ymm22, QWORD PTR [rdi+3456]
	vpaddq ymm15, ymm15, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm15, ymm15, ymm22
	vpsubq ymm16, ymm16, ymm5
	vpbroadcastq ymm22, QWORD PTR [rdi+3488]
	vpaddq ymm16, ymm16, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm16, ymm16, ymm22
	vpsubq ymm17, ymm17, ymm6
	vpbroadcastq ymm22, QWORD PTR [rdi+3520]
	vpaddq ymm17, ymm17, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm17, ymm17, ymm22
	vpsubq ymm18, ymm18, ymm7
	vpbroadcastq ymm22, QWORD PTR [rdi+3552]
	vpaddq ymm18, ymm18, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm18, ymm18, ymm22
	vpsubq ymm19, ymm19, ymm8
	vpbroadcastq ymm22, QWORD PTR [rdi+3584]
	vpaddq ymm19, ymm19, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm19, ymm19, ymm22
	vpsubq ymm20, ymm20, ymm9
	vpbroadcastq ymm22, QWORD PTR [rdi+3616]
	vpaddq ymm20, ymm20, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm20, ymm20, ymm22
	vpsubq ymm21, ymm21, ymm10
	vpbroadcastq ymm22, QWORD PTR [rdi+3648]
	vpaddq ymm21, ymm21, ymm22
	vpsllq ymm22, ymm22, 1
	vpaddq ymm21, ymm21, ymm22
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
