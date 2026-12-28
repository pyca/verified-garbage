// The functions of `src/internal/vg_p384_swap8_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_swap8_ifma:
	vmovdqu64 ymm0, YMMWORD PTR [r8]
	vmovdqu64 ymm1, YMMWORD PTR [r8+32]
	vmovdqu64 YMMWORD PTR [rdx], ymm1
	vmovdqu64 YMMWORD PTR [rdx+32], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [r8+64]
	vmovdqu64 ymm1, YMMWORD PTR [r8+96]
	vmovdqu64 YMMWORD PTR [rdx+64], ymm1
	vmovdqu64 YMMWORD PTR [rdx+96], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [r8+128]
	vmovdqu64 ymm1, YMMWORD PTR [r8+160]
	vmovdqu64 YMMWORD PTR [rdx+128], ymm1
	vmovdqu64 YMMWORD PTR [rdx+160], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [r8+192]
	vmovdqu64 ymm1, YMMWORD PTR [r8+224]
	vmovdqu64 YMMWORD PTR [rdx+192], ymm1
	vmovdqu64 YMMWORD PTR [rdx+224], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [r8+256]
	vmovdqu64 ymm1, YMMWORD PTR [r8+288]
	vmovdqu64 YMMWORD PTR [rdx+256], ymm1
	vmovdqu64 YMMWORD PTR [rdx+288], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [r8+320]
	vmovdqu64 ymm1, YMMWORD PTR [r8+352]
	vmovdqu64 YMMWORD PTR [rdx+320], ymm1
	vmovdqu64 YMMWORD PTR [rdx+352], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [r8+384]
	vmovdqu64 ymm1, YMMWORD PTR [r8+416]
	vmovdqu64 YMMWORD PTR [rdx+384], ymm1
	vmovdqu64 YMMWORD PTR [rdx+416], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [r8+448]
	vmovdqu64 ymm1, YMMWORD PTR [r8+480]
	vmovdqu64 YMMWORD PTR [rdx+448], ymm1
	vmovdqu64 YMMWORD PTR [rdx+480], ymm0
	ret
	.p2align 6
