// The functions of `src/internal/vg_mldsa_masks_pull_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_masks_pull_avx512:
	.cfi_startproc
	vpxorq ymm10, ymm10, ymm10
	vpaddq ymm0 {k1}, ymm10, QWORD PTR [rax]{1to4}
	vpaddq ymm1 {k1}, ymm10, QWORD PTR [rax+32]{1to4}
	vpaddq ymm16 {k1}, ymm10, QWORD PTR [rax+64]{1to4}
	vpaddq ymm17 {k1}, ymm10, QWORD PTR [rax+96]{1to4}
	vpaddq ymm18 {k1}, ymm10, QWORD PTR [rax+128]{1to4}
	vpaddq ymm19 {k1}, ymm10, QWORD PTR [rax+160]{1to4}
	vpaddq ymm20 {k1}, ymm10, QWORD PTR [rax+192]{1to4}
	vpaddq ymm2 {k1}, ymm10, QWORD PTR [rax+224]{1to4}
	vpaddq ymm3 {k1}, ymm10, QWORD PTR [rax+256]{1to4}
	vpaddq ymm21 {k1}, ymm10, QWORD PTR [rax+288]{1to4}
	vpaddq ymm5 {k1}, ymm10, QWORD PTR [rax+320]{1to4}
	vpaddq ymm22 {k1}, ymm10, QWORD PTR [rax+352]{1to4}
	vpaddq ymm23 {k1}, ymm10, QWORD PTR [rax+384]{1to4}
	vpaddq ymm24 {k1}, ymm10, QWORD PTR [rax+416]{1to4}
	vpaddq ymm4 {k1}, ymm10, QWORD PTR [rax+448]{1to4}
	vpaddq ymm25 {k1}, ymm10, QWORD PTR [rax+480]{1to4}
	vpaddq ymm6 {k1}, ymm10, QWORD PTR [rax+512]{1to4}
	vpaddq ymm7 {k1}, ymm10, QWORD PTR [rax+544]{1to4}
	vpaddq ymm26 {k1}, ymm10, QWORD PTR [rax+576]{1to4}
	vpaddq ymm27 {k1}, ymm10, QWORD PTR [rax+608]{1to4}
	vpaddq ymm28 {k1}, ymm10, QWORD PTR [rax+640]{1to4}
	vpaddq ymm29 {k1}, ymm10, QWORD PTR [rax+672]{1to4}
	vpaddq ymm30 {k1}, ymm10, QWORD PTR [rax+704]{1to4}
	vpaddq ymm8 {k1}, ymm10, QWORD PTR [rax+736]{1to4}
	vpaddq ymm9 {k1}, ymm10, QWORD PTR [rax+768]{1to4}
	ret
	.cfi_endproc
	.p2align 6
