// The functions of `src/internal/vg_p521_mul_ifma_zmm.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul_ifma_zmm:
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
