// The functions of `src/internal/vg_p384_sqr8_slot_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_sqr8_slot_ifma:
	vmovdqu64 zmm0, ZMMWORD PTR [r8]
	vmovdqu64 zmm1, ZMMWORD PTR [r8+64]
	vmovdqu64 zmm2, ZMMWORD PTR [r8+128]
	vmovdqu64 zmm3, ZMMWORD PTR [r8+192]
	vmovdqu64 zmm4, ZMMWORD PTR [r8+256]
	vmovdqu64 zmm5, ZMMWORD PTR [r8+320]
	vmovdqu64 zmm6, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm7, ZMMWORD PTR [r8+448]
	call {vg_p384_sqr8_ifma}
	vmovdqu64 ZMMWORD PTR [rdx], zmm0
	vmovdqu64 ZMMWORD PTR [rdx+64], zmm1
	vmovdqu64 ZMMWORD PTR [rdx+128], zmm2
	vmovdqu64 ZMMWORD PTR [rdx+192], zmm3
	vmovdqu64 ZMMWORD PTR [rdx+256], zmm4
	vmovdqu64 ZMMWORD PTR [rdx+320], zmm5
	vmovdqu64 ZMMWORD PTR [rdx+384], zmm6
	vmovdqu64 ZMMWORD PTR [rdx+448], zmm7
	ret
	.p2align 6
