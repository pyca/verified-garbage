// The functions of `src/internal/vg_p521_mul_cb_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul_cb_ifma:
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
	vmovdqu64 ymm28, YMMWORD PTR [r10+448]
	vmovdqu64 ymm29, YMMWORD PTR [r10+160]
	vpsrlq ymm30, ymm11, 48
	vpandq ymm11, ymm11, ymm28
	vpsrlq ymm31, ymm12, 47
	vpandq ymm12, ymm12, ymm29
	vpaddq ymm12, ymm12, ymm30
	vpsrlq ymm30, ymm13, 48
	vpandq ymm13, ymm13, ymm28
	vpaddq ymm13, ymm13, ymm31
	vpsrlq ymm31, ymm14, 47
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm14, ymm14, ymm30
	vpsrlq ymm30, ymm15, 47
	vpandq ymm15, ymm15, ymm29
	vpaddq ymm15, ymm15, ymm31
	vpsrlq ymm31, ymm16, 48
	vpandq ymm16, ymm16, ymm28
	vpaddq ymm16, ymm16, ymm30
	vpsrlq ymm30, ymm17, 47
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm17, ymm17, ymm31
	vpsrlq ymm31, ymm18, 47
	vpandq ymm18, ymm18, ymm29
	vpaddq ymm18, ymm18, ymm30
	vpsrlq ymm30, ymm19, 48
	vpandq ymm19, ymm19, ymm28
	vpaddq ymm19, ymm19, ymm31
	vpsrlq ymm31, ymm20, 47
	vpandq ymm20, ymm20, ymm29
	vpaddq ymm20, ymm20, ymm30
	vpsrlq ymm30, ymm21, 47
	vpandq ymm21, ymm21, ymm29
	vpaddq ymm21, ymm21, ymm31
	vpaddq ymm11, ymm11, ymm30
	call {vg_p521_mulk_ifma}
	vmovdqu64 YMMWORD PTR [rdx], ymm0
	vmovdqu64 YMMWORD PTR [rdx+32], ymm1
	vmovdqu64 YMMWORD PTR [rdx+64], ymm2
	vmovdqu64 YMMWORD PTR [rdx+96], ymm3
	vmovdqu64 YMMWORD PTR [rdx+128], ymm4
	vmovdqu64 YMMWORD PTR [rdx+160], ymm5
	vmovdqu64 YMMWORD PTR [rdx+192], ymm6
	vmovdqu64 YMMWORD PTR [rdx+224], ymm7
	vmovdqu64 YMMWORD PTR [rdx+256], ymm8
	vmovdqu64 YMMWORD PTR [rdx+288], ymm9
	vmovdqu64 YMMWORD PTR [rdx+320], ymm10
	ret
	.p2align 6
