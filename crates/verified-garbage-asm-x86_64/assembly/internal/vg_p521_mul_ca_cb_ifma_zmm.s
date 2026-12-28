// The functions of `src/internal/vg_p521_mul_ca_cb_ifma_zmm.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul_ca_cb_ifma_zmm:
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+r8*2]
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+r8*2+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+r8*2+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+r8*2+192]
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+r8*2+256]
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+r8*2+320]
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+r8*2+384]
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+r8*2+448]
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+r8*2+512]
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+r8*2+576]
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+r8*2+640]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+r9*2]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+r9*2+64]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+r9*2+128]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+r9*2+192]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+r9*2+256]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+r9*2+320]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+r9*2+384]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+r9*2+448]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+r9*2+512]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+r9*2+576]
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+r9*2+640]
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+r10*2+896]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+r10*2+320]
	vpsrlq zmm30, zmm0, 48
	vpandq zmm0, zmm0, zmm28
	vpsrlq zmm31, zmm1, 47
	vpandq zmm1, zmm1, zmm29
	vpaddq zmm1, zmm1, zmm30
	vpsrlq zmm30, zmm2, 48
	vpandq zmm2, zmm2, zmm28
	vpaddq zmm2, zmm2, zmm31
	vpsrlq zmm31, zmm3, 47
	vpandq zmm3, zmm3, zmm29
	vpaddq zmm3, zmm3, zmm30
	vpsrlq zmm30, zmm4, 47
	vpandq zmm4, zmm4, zmm29
	vpaddq zmm4, zmm4, zmm31
	vpsrlq zmm31, zmm5, 48
	vpandq zmm5, zmm5, zmm28
	vpaddq zmm5, zmm5, zmm30
	vpsrlq zmm30, zmm6, 47
	vpandq zmm6, zmm6, zmm29
	vpaddq zmm6, zmm6, zmm31
	vpsrlq zmm31, zmm7, 47
	vpandq zmm7, zmm7, zmm29
	vpaddq zmm7, zmm7, zmm30
	vpsrlq zmm30, zmm8, 48
	vpandq zmm8, zmm8, zmm28
	vpaddq zmm8, zmm8, zmm31
	vpsrlq zmm31, zmm9, 47
	vpandq zmm9, zmm9, zmm29
	vpaddq zmm9, zmm9, zmm30
	vpsrlq zmm30, zmm10, 47
	vpandq zmm10, zmm10, zmm29
	vpaddq zmm10, zmm10, zmm31
	vpaddq zmm0, zmm0, zmm30
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+r10*2+896]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+r10*2+320]
	vpsrlq zmm30, zmm11, 48
	vpandq zmm11, zmm11, zmm28
	vpsrlq zmm31, zmm12, 47
	vpandq zmm12, zmm12, zmm29
	vpaddq zmm12, zmm12, zmm30
	vpsrlq zmm30, zmm13, 48
	vpandq zmm13, zmm13, zmm28
	vpaddq zmm13, zmm13, zmm31
	vpsrlq zmm31, zmm14, 47
	vpandq zmm14, zmm14, zmm29
	vpaddq zmm14, zmm14, zmm30
	vpsrlq zmm30, zmm15, 47
	vpandq zmm15, zmm15, zmm29
	vpaddq zmm15, zmm15, zmm31
	vpsrlq zmm31, zmm16, 48
	vpandq zmm16, zmm16, zmm28
	vpaddq zmm16, zmm16, zmm30
	vpsrlq zmm30, zmm17, 47
	vpandq zmm17, zmm17, zmm29
	vpaddq zmm17, zmm17, zmm31
	vpsrlq zmm31, zmm18, 47
	vpandq zmm18, zmm18, zmm29
	vpaddq zmm18, zmm18, zmm30
	vpsrlq zmm30, zmm19, 48
	vpandq zmm19, zmm19, zmm28
	vpaddq zmm19, zmm19, zmm31
	vpsrlq zmm31, zmm20, 47
	vpandq zmm20, zmm20, zmm29
	vpaddq zmm20, zmm20, zmm30
	vpsrlq zmm30, zmm21, 47
	vpandq zmm21, zmm21, zmm29
	vpaddq zmm21, zmm21, zmm31
	vpaddq zmm11, zmm11, zmm30
	call {vg_p521_mulk_ifma_zmm}
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2], zmm0
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+64], zmm1
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+128], zmm2
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+192], zmm3
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+256], zmm4
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+320], zmm5
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+384], zmm6
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+448], zmm7
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+512], zmm8
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+576], zmm9
	vmovdqu64 ZMMWORD PTR [rdi+rdx*2+640], zmm10
	ret
	.p2align 6
