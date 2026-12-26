// The functions of `src/internal/vg_mldsa_masks_park_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_masks_park_avx512:
	.cfi_startproc
	vmovdqu64 YMMWORD PTR [rax], ymm0
	vmovdqu64 YMMWORD PTR [rax+32], ymm1
	vmovdqu64 YMMWORD PTR [rax+64], ymm16
	vmovdqu64 YMMWORD PTR [rax+96], ymm17
	vmovdqu64 YMMWORD PTR [rax+128], ymm18
	vmovdqu64 YMMWORD PTR [rax+160], ymm19
	vmovdqu64 YMMWORD PTR [rax+192], ymm20
	vmovdqu64 YMMWORD PTR [rax+224], ymm2
	vmovdqu64 YMMWORD PTR [rax+256], ymm3
	vmovdqu64 YMMWORD PTR [rax+288], ymm21
	vmovdqu64 YMMWORD PTR [rax+320], ymm5
	vmovdqu64 YMMWORD PTR [rax+352], ymm22
	vmovdqu64 YMMWORD PTR [rax+384], ymm23
	vmovdqu64 YMMWORD PTR [rax+416], ymm24
	vmovdqu64 YMMWORD PTR [rax+448], ymm4
	vmovdqu64 YMMWORD PTR [rax+480], ymm25
	vmovdqu64 YMMWORD PTR [rax+512], ymm6
	vmovdqu64 YMMWORD PTR [rax+544], ymm7
	vmovdqu64 YMMWORD PTR [rax+576], ymm26
	vmovdqu64 YMMWORD PTR [rax+608], ymm27
	vmovdqu64 YMMWORD PTR [rax+640], ymm28
	vmovdqu64 YMMWORD PTR [rax+672], ymm29
	vmovdqu64 YMMWORD PTR [rax+704], ymm30
	vmovdqu64 YMMWORD PTR [rax+736], ymm8
	vmovdqu64 YMMWORD PTR [rax+768], ymm9
	ret
	.cfi_endproc
	.p2align 6
