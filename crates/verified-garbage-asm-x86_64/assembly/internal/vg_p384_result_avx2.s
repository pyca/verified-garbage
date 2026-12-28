// The functions of `src/internal/vg_p384_result_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_result_avx2:
	vpxor ymm15, ymm15, ymm15
	vpbroadcastq ymm0, QWORD PTR [rdi+2496]
	vpbroadcastq ymm9, QWORD PTR [rdi+2520]
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vpbroadcastq ymm11, QWORD PTR [rdi+2760]
	vpaddq ymm11, ymm11, ymm11
	vpblendd ymm0, ymm0, ymm10, 3
	vpblendd ymm0, ymm0, ymm11, 12
	vpbroadcastq ymm1, QWORD PTR [rdi+2528]
	vpbroadcastq ymm9, QWORD PTR [rdi+2552]
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vpbroadcastq ymm11, QWORD PTR [rdi+2792]
	vpaddq ymm11, ymm11, ymm11
	vpblendd ymm1, ymm1, ymm10, 3
	vpblendd ymm1, ymm1, ymm11, 12
	vpbroadcastq ymm2, QWORD PTR [rdi+2560]
	vpbroadcastq ymm9, QWORD PTR [rdi+2584]
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vpbroadcastq ymm11, QWORD PTR [rdi+2824]
	vpaddq ymm11, ymm11, ymm11
	vpblendd ymm2, ymm2, ymm10, 3
	vpblendd ymm2, ymm2, ymm11, 12
	vpbroadcastq ymm3, QWORD PTR [rdi+2592]
	vpbroadcastq ymm9, QWORD PTR [rdi+2616]
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vpbroadcastq ymm11, QWORD PTR [rdi+2856]
	vpaddq ymm11, ymm11, ymm11
	vpblendd ymm3, ymm3, ymm10, 3
	vpblendd ymm3, ymm3, ymm11, 12
	vpbroadcastq ymm4, QWORD PTR [rdi+2624]
	vpbroadcastq ymm9, QWORD PTR [rdi+2648]
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vpbroadcastq ymm11, QWORD PTR [rdi+2888]
	vpaddq ymm11, ymm11, ymm11
	vpblendd ymm4, ymm4, ymm10, 3
	vpblendd ymm4, ymm4, ymm11, 12
	vpbroadcastq ymm5, QWORD PTR [rdi+2656]
	vpbroadcastq ymm9, QWORD PTR [rdi+2680]
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vpbroadcastq ymm11, QWORD PTR [rdi+2920]
	vpaddq ymm11, ymm11, ymm11
	vpblendd ymm5, ymm5, ymm10, 3
	vpblendd ymm5, ymm5, ymm11, 12
	vpbroadcastq ymm6, QWORD PTR [rdi+2688]
	vpbroadcastq ymm9, QWORD PTR [rdi+2712]
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vpbroadcastq ymm11, QWORD PTR [rdi+2952]
	vpaddq ymm11, ymm11, ymm11
	vpblendd ymm6, ymm6, ymm10, 3
	vpblendd ymm6, ymm6, ymm11, 12
	vpbroadcastq ymm7, QWORD PTR [rdi+2720]
	vpbroadcastq ymm9, QWORD PTR [rdi+2744]
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vpbroadcastq ymm11, QWORD PTR [rdi+2984]
	vpaddq ymm11, ymm11, ymm11
	vpblendd ymm7, ymm7, ymm10, 3
	vpblendd ymm7, ymm7, ymm11, 12
	call {vg_p384_carry_save_avx2}
	call {vg_p384_result_words}
	movabs rax, -17179869182
	mov QWORD PTR [rdi+928], rax
	movabs rax, 17179869185
	mov QWORD PTR [rdi+936], rax
	movabs rax, -17179869184
	mov QWORD PTR [rdi+944], rax
	movabs rax, 17179869185
	mov QWORD PTR [rdi+952], rax
	mov eax, 2
	mov QWORD PTR [rdi+960], rax
	xor eax, eax
	mov QWORD PTR [rdi+968], rax
	ret
	.p2align 6
