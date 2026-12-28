// The functions of `src/internal/vg_p384_store8_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_store8_ifma:
	vmovdqu64 ZMMWORD PTR [r8], zmm0
	vmovdqu64 ZMMWORD PTR [r8+64], zmm1
	vmovdqu64 ZMMWORD PTR [r8+128], zmm2
	vmovdqu64 ZMMWORD PTR [r8+192], zmm3
	vmovdqu64 ZMMWORD PTR [r8+256], zmm4
	vmovdqu64 ZMMWORD PTR [r8+320], zmm5
	vmovdqu64 ZMMWORD PTR [r8+384], zmm6
	vmovdqu64 ZMMWORD PTR [r8+448], zmm7
	ret
	.p2align 6
