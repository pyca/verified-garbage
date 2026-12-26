// The functions of `src/internal/vg_ifma_mont_mul_1024.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ifma_mont_mul_1024:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	mov r10, rbx
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm2, ymm2, ymm2
	vpxorq ymm3, ymm3, ymm3
	vpxorq ymm4, ymm4, ymm4
	vpxorq ymm13, ymm13, ymm13
	mov rax, QWORD PTR [r9]
	vmovq xmm5, rax
	vpbroadcastq ymm5, xmm5
	vpmadd52luq ymm0, ymm5, YMMWORD PTR [r8]
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm0, YMMWORD PTR [r10+160]
	vpbroadcastq ymm7, xmm9
	vpmadd52luq ymm0, ymm7, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm7, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm7, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm5, YMMWORD PTR [r8+32]
	vpmadd52huq ymm1, ymm5, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+32]
	vmovq xmm6, rax
	vpbroadcastq ymm6, xmm6
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm6, YMMWORD PTR [r8]
	vpaddq ymm1, ymm1, ymm12
	vpaddq ymm1, ymm1, ymm10
	vpaddq ymm1, ymm1, ymm11
	vpsrlq ymm9, ymm0, 52
	vmovq xmm9, xmm9
	vpaddq ymm1, ymm1, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm1, YMMWORD PTR [r10+160]
	vpbroadcastq ymm8, xmm9
	valignq ymm0, ymm13, ymm0, 1
	vpmadd52luq ymm2, ymm5, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm5, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm7, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm7, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm5, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm5, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm7, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm5, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm7, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm7, YMMWORD PTR [r10+128]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm8, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm8, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm6, YMMWORD PTR [r8+32]
	vpmadd52huq ymm2, ymm6, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+64]
	vmovq xmm5, rax
	vpbroadcastq ymm5, xmm5
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm5, YMMWORD PTR [r8]
	vpaddq ymm2, ymm2, ymm12
	vpaddq ymm2, ymm2, ymm10
	vpaddq ymm2, ymm2, ymm11
	vpsrlq ymm9, ymm1, 52
	vmovq xmm9, xmm9
	vpaddq ymm2, ymm2, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm2, YMMWORD PTR [r10+160]
	vpbroadcastq ymm7, xmm9
	valignq ymm1, ymm13, ymm1, 1
	vpmadd52luq ymm3, ymm6, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm6, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm6, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm6, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm6, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r10+128]
	vpmadd52luq ymm2, ymm7, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm7, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm7, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm5, YMMWORD PTR [r8+32]
	vpmadd52huq ymm3, ymm5, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+96]
	vmovq xmm6, rax
	vpbroadcastq ymm6, xmm6
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm6, YMMWORD PTR [r8]
	vpaddq ymm3, ymm3, ymm12
	vpaddq ymm3, ymm3, ymm10
	vpaddq ymm3, ymm3, ymm11
	vpsrlq ymm9, ymm2, 52
	vmovq xmm9, xmm9
	vpaddq ymm3, ymm3, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm3, YMMWORD PTR [r10+160]
	vpbroadcastq ymm8, xmm9
	valignq ymm2, ymm13, ymm2, 1
	vpmadd52luq ymm4, ymm5, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm5, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm7, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm7, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm5, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm5, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm7, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm5, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm7, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm7, YMMWORD PTR [r10+128]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm8, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm8, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm6, YMMWORD PTR [r8+32]
	vpmadd52huq ymm4, ymm6, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+128]
	vmovq xmm5, rax
	vpbroadcastq ymm5, xmm5
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm5, YMMWORD PTR [r8]
	vpaddq ymm4, ymm4, ymm12
	vpaddq ymm4, ymm4, ymm10
	vpaddq ymm4, ymm4, ymm11
	vpsrlq ymm9, ymm3, 52
	vmovq xmm9, xmm9
	vpaddq ymm4, ymm4, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm4, YMMWORD PTR [r10+160]
	vpbroadcastq ymm7, xmm9
	valignq ymm3, ymm13, ymm3, 1
	vpmadd52luq ymm0, ymm6, YMMWORD PTR [r8+64]
	vpmadd52huq ymm0, ymm6, YMMWORD PTR [r8+32]
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r10+64]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r10+32]
	vpmadd52luq ymm1, ymm6, YMMWORD PTR [r8+96]
	vpmadd52huq ymm1, ymm6, YMMWORD PTR [r8+64]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r10+64]
	vpmadd52luq ymm2, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm6, YMMWORD PTR [r8+96]
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r10+128]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r10+128]
	vpmadd52luq ymm4, ymm7, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm7, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm7, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm5, YMMWORD PTR [r8+32]
	vpmadd52huq ymm0, ymm5, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+8]
	vmovq xmm6, rax
	vpbroadcastq ymm6, xmm6
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm6, YMMWORD PTR [r8]
	vpaddq ymm0, ymm0, ymm12
	vpaddq ymm0, ymm0, ymm10
	vpaddq ymm0, ymm0, ymm11
	vpsrlq ymm9, ymm4, 52
	vmovq xmm9, xmm9
	vpaddq ymm0, ymm0, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm0, YMMWORD PTR [r10+160]
	vpbroadcastq ymm8, xmm9
	valignq ymm4, ymm13, ymm4, 1
	vpmadd52luq ymm1, ymm5, YMMWORD PTR [r8+64]
	vpmadd52huq ymm1, ymm5, YMMWORD PTR [r8+32]
	vpmadd52luq ymm1, ymm7, YMMWORD PTR [r10+64]
	vpmadd52huq ymm1, ymm7, YMMWORD PTR [r10+32]
	vpmadd52luq ymm2, ymm5, YMMWORD PTR [r8+96]
	vpmadd52huq ymm2, ymm5, YMMWORD PTR [r8+64]
	vpmadd52luq ymm2, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm7, YMMWORD PTR [r10+64]
	vpmadd52luq ymm3, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm5, YMMWORD PTR [r8+96]
	vpmadd52luq ymm3, ymm7, YMMWORD PTR [r10+128]
	vpmadd52huq ymm3, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm7, YMMWORD PTR [r10+128]
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm8, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm8, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm6, YMMWORD PTR [r8+32]
	vpmadd52huq ymm1, ymm6, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+40]
	vmovq xmm5, rax
	vpbroadcastq ymm5, xmm5
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm5, YMMWORD PTR [r8]
	vpaddq ymm1, ymm1, ymm12
	vpaddq ymm1, ymm1, ymm10
	vpaddq ymm1, ymm1, ymm11
	vpsrlq ymm9, ymm0, 52
	vmovq xmm9, xmm9
	vpaddq ymm1, ymm1, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm1, YMMWORD PTR [r10+160]
	vpbroadcastq ymm7, xmm9
	valignq ymm0, ymm13, ymm0, 1
	vpmadd52luq ymm2, ymm6, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm6, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm6, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm6, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm6, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r10+128]
	vpmadd52luq ymm1, ymm7, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm7, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm7, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm5, YMMWORD PTR [r8+32]
	vpmadd52huq ymm2, ymm5, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+72]
	vmovq xmm6, rax
	vpbroadcastq ymm6, xmm6
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm6, YMMWORD PTR [r8]
	vpaddq ymm2, ymm2, ymm12
	vpaddq ymm2, ymm2, ymm10
	vpaddq ymm2, ymm2, ymm11
	vpsrlq ymm9, ymm1, 52
	vmovq xmm9, xmm9
	vpaddq ymm2, ymm2, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm2, YMMWORD PTR [r10+160]
	vpbroadcastq ymm8, xmm9
	valignq ymm1, ymm13, ymm1, 1
	vpmadd52luq ymm3, ymm5, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm5, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm7, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm7, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm5, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm5, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm7, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm5, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm7, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm7, YMMWORD PTR [r10+128]
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm8, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm8, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm6, YMMWORD PTR [r8+32]
	vpmadd52huq ymm3, ymm6, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+104]
	vmovq xmm5, rax
	vpbroadcastq ymm5, xmm5
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm5, YMMWORD PTR [r8]
	vpaddq ymm3, ymm3, ymm12
	vpaddq ymm3, ymm3, ymm10
	vpaddq ymm3, ymm3, ymm11
	vpsrlq ymm9, ymm2, 52
	vmovq xmm9, xmm9
	vpaddq ymm3, ymm3, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm3, YMMWORD PTR [r10+160]
	vpbroadcastq ymm7, xmm9
	valignq ymm2, ymm13, ymm2, 1
	vpmadd52luq ymm4, ymm6, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm6, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm6, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm6, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm6, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r10+128]
	vpmadd52luq ymm3, ymm7, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm7, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm7, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm5, YMMWORD PTR [r8+32]
	vpmadd52huq ymm4, ymm5, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+136]
	vmovq xmm6, rax
	vpbroadcastq ymm6, xmm6
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm6, YMMWORD PTR [r8]
	vpaddq ymm4, ymm4, ymm12
	vpaddq ymm4, ymm4, ymm10
	vpaddq ymm4, ymm4, ymm11
	vpsrlq ymm9, ymm3, 52
	vmovq xmm9, xmm9
	vpaddq ymm4, ymm4, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm4, YMMWORD PTR [r10+160]
	vpbroadcastq ymm8, xmm9
	valignq ymm3, ymm13, ymm3, 1
	vpmadd52luq ymm0, ymm5, YMMWORD PTR [r8+64]
	vpmadd52huq ymm0, ymm5, YMMWORD PTR [r8+32]
	vpmadd52luq ymm0, ymm7, YMMWORD PTR [r10+64]
	vpmadd52huq ymm0, ymm7, YMMWORD PTR [r10+32]
	vpmadd52luq ymm1, ymm5, YMMWORD PTR [r8+96]
	vpmadd52huq ymm1, ymm5, YMMWORD PTR [r8+64]
	vpmadd52luq ymm1, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm7, YMMWORD PTR [r10+64]
	vpmadd52luq ymm2, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm5, YMMWORD PTR [r8+96]
	vpmadd52luq ymm2, ymm7, YMMWORD PTR [r10+128]
	vpmadd52huq ymm2, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm7, YMMWORD PTR [r10+128]
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm8, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm8, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm6, YMMWORD PTR [r8+32]
	vpmadd52huq ymm0, ymm6, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+16]
	vmovq xmm5, rax
	vpbroadcastq ymm5, xmm5
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm5, YMMWORD PTR [r8]
	vpaddq ymm0, ymm0, ymm12
	vpaddq ymm0, ymm0, ymm10
	vpaddq ymm0, ymm0, ymm11
	vpsrlq ymm9, ymm4, 52
	vmovq xmm9, xmm9
	vpaddq ymm0, ymm0, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm0, YMMWORD PTR [r10+160]
	vpbroadcastq ymm7, xmm9
	valignq ymm4, ymm13, ymm4, 1
	vpmadd52luq ymm1, ymm6, YMMWORD PTR [r8+64]
	vpmadd52huq ymm1, ymm6, YMMWORD PTR [r8+32]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r10+64]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r10+32]
	vpmadd52luq ymm2, ymm6, YMMWORD PTR [r8+96]
	vpmadd52huq ymm2, ymm6, YMMWORD PTR [r8+64]
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r10+64]
	vpmadd52luq ymm3, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm6, YMMWORD PTR [r8+96]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r10+128]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r10+128]
	vpmadd52luq ymm0, ymm7, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm7, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm7, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm5, YMMWORD PTR [r8+32]
	vpmadd52huq ymm1, ymm5, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+48]
	vmovq xmm6, rax
	vpbroadcastq ymm6, xmm6
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm6, YMMWORD PTR [r8]
	vpaddq ymm1, ymm1, ymm12
	vpaddq ymm1, ymm1, ymm10
	vpaddq ymm1, ymm1, ymm11
	vpsrlq ymm9, ymm0, 52
	vmovq xmm9, xmm9
	vpaddq ymm1, ymm1, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm1, YMMWORD PTR [r10+160]
	vpbroadcastq ymm8, xmm9
	valignq ymm0, ymm13, ymm0, 1
	vpmadd52luq ymm2, ymm5, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm5, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm7, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm7, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm5, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm5, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm7, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm5, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm7, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm7, YMMWORD PTR [r10+128]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm8, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm8, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm6, YMMWORD PTR [r8+32]
	vpmadd52huq ymm2, ymm6, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+80]
	vmovq xmm5, rax
	vpbroadcastq ymm5, xmm5
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm5, YMMWORD PTR [r8]
	vpaddq ymm2, ymm2, ymm12
	vpaddq ymm2, ymm2, ymm10
	vpaddq ymm2, ymm2, ymm11
	vpsrlq ymm9, ymm1, 52
	vmovq xmm9, xmm9
	vpaddq ymm2, ymm2, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm2, YMMWORD PTR [r10+160]
	vpbroadcastq ymm7, xmm9
	valignq ymm1, ymm13, ymm1, 1
	vpmadd52luq ymm3, ymm6, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm6, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm6, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm6, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm6, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r10+128]
	vpmadd52luq ymm2, ymm7, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm7, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm7, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm5, YMMWORD PTR [r8+32]
	vpmadd52huq ymm3, ymm5, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+112]
	vmovq xmm6, rax
	vpbroadcastq ymm6, xmm6
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm6, YMMWORD PTR [r8]
	vpaddq ymm3, ymm3, ymm12
	vpaddq ymm3, ymm3, ymm10
	vpaddq ymm3, ymm3, ymm11
	vpsrlq ymm9, ymm2, 52
	vmovq xmm9, xmm9
	vpaddq ymm3, ymm3, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm3, YMMWORD PTR [r10+160]
	vpbroadcastq ymm8, xmm9
	valignq ymm2, ymm13, ymm2, 1
	vpmadd52luq ymm4, ymm5, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm5, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm7, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm7, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm5, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm5, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm7, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm5, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm7, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm7, YMMWORD PTR [r10+128]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm8, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm8, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm6, YMMWORD PTR [r8+32]
	vpmadd52huq ymm4, ymm6, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+144]
	vmovq xmm5, rax
	vpbroadcastq ymm5, xmm5
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm5, YMMWORD PTR [r8]
	vpaddq ymm4, ymm4, ymm12
	vpaddq ymm4, ymm4, ymm10
	vpaddq ymm4, ymm4, ymm11
	vpsrlq ymm9, ymm3, 52
	vmovq xmm9, xmm9
	vpaddq ymm4, ymm4, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm4, YMMWORD PTR [r10+160]
	vpbroadcastq ymm7, xmm9
	valignq ymm3, ymm13, ymm3, 1
	vpmadd52luq ymm0, ymm6, YMMWORD PTR [r8+64]
	vpmadd52huq ymm0, ymm6, YMMWORD PTR [r8+32]
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r10+64]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r10+32]
	vpmadd52luq ymm1, ymm6, YMMWORD PTR [r8+96]
	vpmadd52huq ymm1, ymm6, YMMWORD PTR [r8+64]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r10+64]
	vpmadd52luq ymm2, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm6, YMMWORD PTR [r8+96]
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r10+128]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r10+128]
	vpmadd52luq ymm4, ymm7, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm7, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm7, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm5, YMMWORD PTR [r8+32]
	vpmadd52huq ymm0, ymm5, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+24]
	vmovq xmm6, rax
	vpbroadcastq ymm6, xmm6
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm6, YMMWORD PTR [r8]
	vpaddq ymm0, ymm0, ymm12
	vpaddq ymm0, ymm0, ymm10
	vpaddq ymm0, ymm0, ymm11
	vpsrlq ymm9, ymm4, 52
	vmovq xmm9, xmm9
	vpaddq ymm0, ymm0, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm0, YMMWORD PTR [r10+160]
	vpbroadcastq ymm8, xmm9
	valignq ymm4, ymm13, ymm4, 1
	vpmadd52luq ymm1, ymm5, YMMWORD PTR [r8+64]
	vpmadd52huq ymm1, ymm5, YMMWORD PTR [r8+32]
	vpmadd52luq ymm1, ymm7, YMMWORD PTR [r10+64]
	vpmadd52huq ymm1, ymm7, YMMWORD PTR [r10+32]
	vpmadd52luq ymm2, ymm5, YMMWORD PTR [r8+96]
	vpmadd52huq ymm2, ymm5, YMMWORD PTR [r8+64]
	vpmadd52luq ymm2, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm7, YMMWORD PTR [r10+64]
	vpmadd52luq ymm3, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm5, YMMWORD PTR [r8+96]
	vpmadd52luq ymm3, ymm7, YMMWORD PTR [r10+128]
	vpmadd52huq ymm3, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm7, YMMWORD PTR [r10+128]
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm8, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm8, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm6, YMMWORD PTR [r8+32]
	vpmadd52huq ymm1, ymm6, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+56]
	vmovq xmm5, rax
	vpbroadcastq ymm5, xmm5
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm5, YMMWORD PTR [r8]
	vpaddq ymm1, ymm1, ymm12
	vpaddq ymm1, ymm1, ymm10
	vpaddq ymm1, ymm1, ymm11
	vpsrlq ymm9, ymm0, 52
	vmovq xmm9, xmm9
	vpaddq ymm1, ymm1, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm1, YMMWORD PTR [r10+160]
	vpbroadcastq ymm7, xmm9
	valignq ymm0, ymm13, ymm0, 1
	vpmadd52luq ymm2, ymm6, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm6, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm6, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm6, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm6, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r10+128]
	vpmadd52luq ymm1, ymm7, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm7, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm7, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm5, YMMWORD PTR [r8+32]
	vpmadd52huq ymm2, ymm5, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+88]
	vmovq xmm6, rax
	vpbroadcastq ymm6, xmm6
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm6, YMMWORD PTR [r8]
	vpaddq ymm2, ymm2, ymm12
	vpaddq ymm2, ymm2, ymm10
	vpaddq ymm2, ymm2, ymm11
	vpsrlq ymm9, ymm1, 52
	vmovq xmm9, xmm9
	vpaddq ymm2, ymm2, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm2, YMMWORD PTR [r10+160]
	vpbroadcastq ymm8, xmm9
	valignq ymm1, ymm13, ymm1, 1
	vpmadd52luq ymm3, ymm5, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm5, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm7, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm7, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm5, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm5, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm7, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm5, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm7, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm7, YMMWORD PTR [r10+128]
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm8, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm8, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm6, YMMWORD PTR [r8+32]
	vpmadd52huq ymm3, ymm6, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+120]
	vmovq xmm5, rax
	vpbroadcastq ymm5, xmm5
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm5, YMMWORD PTR [r8]
	vpaddq ymm3, ymm3, ymm12
	vpaddq ymm3, ymm3, ymm10
	vpaddq ymm3, ymm3, ymm11
	vpsrlq ymm9, ymm2, 52
	vmovq xmm9, xmm9
	vpaddq ymm3, ymm3, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm3, YMMWORD PTR [r10+160]
	vpbroadcastq ymm7, xmm9
	valignq ymm2, ymm13, ymm2, 1
	vpmadd52luq ymm4, ymm6, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm6, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm6, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm6, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm6, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r10+128]
	vpmadd52luq ymm3, ymm7, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm7, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm7, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm5, YMMWORD PTR [r8+32]
	vpmadd52huq ymm4, ymm5, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+152]
	vmovq xmm6, rax
	vpbroadcastq ymm6, xmm6
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm6, YMMWORD PTR [r8]
	vpaddq ymm4, ymm4, ymm12
	vpaddq ymm4, ymm4, ymm10
	vpaddq ymm4, ymm4, ymm11
	vpsrlq ymm9, ymm3, 52
	vmovq xmm9, xmm9
	vpaddq ymm4, ymm4, ymm9
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm4, YMMWORD PTR [r10+160]
	vpbroadcastq ymm8, xmm9
	valignq ymm3, ymm13, ymm3, 1
	vpmadd52luq ymm0, ymm5, YMMWORD PTR [r8+64]
	vpmadd52huq ymm0, ymm5, YMMWORD PTR [r8+32]
	vpmadd52luq ymm0, ymm7, YMMWORD PTR [r10+64]
	vpmadd52huq ymm0, ymm7, YMMWORD PTR [r10+32]
	vpmadd52luq ymm1, ymm5, YMMWORD PTR [r8+96]
	vpmadd52huq ymm1, ymm5, YMMWORD PTR [r8+64]
	vpmadd52luq ymm1, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm7, YMMWORD PTR [r10+64]
	vpmadd52luq ymm2, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm5, YMMWORD PTR [r8+96]
	vpmadd52luq ymm2, ymm7, YMMWORD PTR [r10+128]
	vpmadd52huq ymm2, ymm7, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm5, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm7, YMMWORD PTR [r10+128]
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r10]
	vpxorq ymm10, ymm10, ymm10
	vpmadd52luq ymm10, ymm8, YMMWORD PTR [r10+32]
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm8, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm6, YMMWORD PTR [r8+32]
	vpmadd52huq ymm0, ymm6, YMMWORD PTR [r8]
	vpaddq ymm0, ymm0, ymm10
	vpaddq ymm0, ymm0, ymm11
	vpsrlq ymm9, ymm4, 52
	vmovq xmm9, xmm9
	vpaddq ymm0, ymm0, ymm9
	valignq ymm4, ymm13, ymm4, 1
	vpmadd52luq ymm1, ymm6, YMMWORD PTR [r8+64]
	vpmadd52huq ymm1, ymm6, YMMWORD PTR [r8+32]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r10+64]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r10+32]
	vpmadd52luq ymm2, ymm6, YMMWORD PTR [r8+96]
	vpmadd52huq ymm2, ymm6, YMMWORD PTR [r8+64]
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r10+64]
	vpmadd52luq ymm3, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm6, YMMWORD PTR [r8+96]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r10+128]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm6, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r10+128]
	vmovdqu64 YMMWORD PTR [r11], ymm0
	vmovdqu64 YMMWORD PTR [r11+32], ymm1
	vmovdqu64 YMMWORD PTR [r11+64], ymm2
	vmovdqu64 YMMWORD PTR [r11+96], ymm3
	vmovdqu64 YMMWORD PTR [r11+128], ymm4
	movabs r12, 4503599627370495
	mov edx, 0
	add rdx, QWORD PTR [r11]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+32]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+32], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+64]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+64], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+96]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+96], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+128]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+128], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+8]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+8], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+40]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+40], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+72]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+72], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+104]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+104], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+136]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+136], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+16]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+16], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+48]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+48], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+80]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+80], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+112]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+112], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+144]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+144], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+24]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+24], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+56]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+56], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+88]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+88], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+120]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+120], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+152]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+152], rax
	shr rdx, 52
	ret
	.cfi_endproc
	.p2align 6
