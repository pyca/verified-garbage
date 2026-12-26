// The functions of `src/internal/vg_ifma_mont_mul_1536.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ifma_mont_mul_1536:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	mov r10, rbx
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm2, ymm2, ymm2
	vpxorq ymm3, ymm3, ymm3
	vpxorq ymm4, ymm4, ymm4
	vpxorq ymm5, ymm5, ymm5
	vpxorq ymm6, ymm6, ymm6
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm16, ymm16, ymm16
	mov rax, QWORD PTR [r9]
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r8]
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm0, YMMWORD PTR [r10+256]
	vpbroadcastq ymm10, xmm12
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm10, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm10, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r8+32]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+32]
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm9, YMMWORD PTR [r8]
	vpaddq ymm1, ymm1, ymm15
	vpaddq ymm1, ymm1, ymm13
	vpaddq ymm1, ymm1, ymm14
	vpsrlq ymm12, ymm0, 52
	vmovq xmm12, xmm12
	vpaddq ymm1, ymm1, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm1, YMMWORD PTR [r10+256]
	vpbroadcastq ymm11, xmm12
	valignq ymm0, ymm16, ymm0, 1
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r10+96]
	vpmadd52luq ymm5, ymm8, YMMWORD PTR [r8+160]
	vpmadd52huq ymm5, ymm8, YMMWORD PTR [r8+128]
	vpmadd52luq ymm5, ymm10, YMMWORD PTR [r10+160]
	vpmadd52huq ymm5, ymm10, YMMWORD PTR [r10+128]
	vpmadd52luq ymm6, ymm8, YMMWORD PTR [r8+192]
	vpmadd52huq ymm6, ymm8, YMMWORD PTR [r8+160]
	vpmadd52luq ymm6, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm6, ymm10, YMMWORD PTR [r10+160]
	vpmadd52luq ymm7, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm7, ymm8, YMMWORD PTR [r8+192]
	vpmadd52luq ymm7, ymm10, YMMWORD PTR [r10+224]
	vpmadd52huq ymm7, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r10+224]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm11, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm11, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm9, YMMWORD PTR [r8+32]
	vpmadd52huq ymm2, ymm9, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+64]
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm8, YMMWORD PTR [r8]
	vpaddq ymm2, ymm2, ymm15
	vpaddq ymm2, ymm2, ymm13
	vpaddq ymm2, ymm2, ymm14
	vpsrlq ymm12, ymm1, 52
	vmovq xmm12, xmm12
	vpaddq ymm2, ymm2, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm2, YMMWORD PTR [r10+256]
	vpbroadcastq ymm10, xmm12
	valignq ymm1, ymm16, ymm1, 1
	vpmadd52luq ymm3, ymm9, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm9, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm9, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm9, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r10+64]
	vpmadd52luq ymm5, ymm9, YMMWORD PTR [r8+128]
	vpmadd52huq ymm5, ymm9, YMMWORD PTR [r8+96]
	vpmadd52luq ymm5, ymm11, YMMWORD PTR [r10+128]
	vpmadd52huq ymm5, ymm11, YMMWORD PTR [r10+96]
	vpmadd52luq ymm6, ymm9, YMMWORD PTR [r8+160]
	vpmadd52huq ymm6, ymm9, YMMWORD PTR [r8+128]
	vpmadd52luq ymm6, ymm11, YMMWORD PTR [r10+160]
	vpmadd52huq ymm6, ymm11, YMMWORD PTR [r10+128]
	vpmadd52luq ymm7, ymm9, YMMWORD PTR [r8+192]
	vpmadd52huq ymm7, ymm9, YMMWORD PTR [r8+160]
	vpmadd52luq ymm7, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm7, ymm11, YMMWORD PTR [r10+160]
	vpmadd52luq ymm0, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm0, ymm9, YMMWORD PTR [r8+192]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r10+224]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm1, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r10+224]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm10, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm10, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r8+32]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+96]
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm9, YMMWORD PTR [r8]
	vpaddq ymm3, ymm3, ymm15
	vpaddq ymm3, ymm3, ymm13
	vpaddq ymm3, ymm3, ymm14
	vpsrlq ymm12, ymm2, 52
	vmovq xmm12, xmm12
	vpaddq ymm3, ymm3, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm3, YMMWORD PTR [r10+256]
	vpbroadcastq ymm11, xmm12
	valignq ymm2, ymm16, ymm2, 1
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r10+32]
	vpmadd52luq ymm5, ymm8, YMMWORD PTR [r8+96]
	vpmadd52huq ymm5, ymm8, YMMWORD PTR [r8+64]
	vpmadd52luq ymm5, ymm10, YMMWORD PTR [r10+96]
	vpmadd52huq ymm5, ymm10, YMMWORD PTR [r10+64]
	vpmadd52luq ymm6, ymm8, YMMWORD PTR [r8+128]
	vpmadd52huq ymm6, ymm8, YMMWORD PTR [r8+96]
	vpmadd52luq ymm6, ymm10, YMMWORD PTR [r10+128]
	vpmadd52huq ymm6, ymm10, YMMWORD PTR [r10+96]
	vpmadd52luq ymm7, ymm8, YMMWORD PTR [r8+160]
	vpmadd52huq ymm7, ymm8, YMMWORD PTR [r8+128]
	vpmadd52luq ymm7, ymm10, YMMWORD PTR [r10+160]
	vpmadd52huq ymm7, ymm10, YMMWORD PTR [r10+128]
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r8+192]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r8+160]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r10+160]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r8+192]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r10+224]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r10+224]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm11, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm11, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm9, YMMWORD PTR [r8+32]
	vpmadd52huq ymm4, ymm9, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+128]
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm8, YMMWORD PTR [r8]
	vpaddq ymm4, ymm4, ymm15
	vpaddq ymm4, ymm4, ymm13
	vpaddq ymm4, ymm4, ymm14
	vpsrlq ymm12, ymm3, 52
	vmovq xmm12, xmm12
	vpaddq ymm4, ymm4, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm4, YMMWORD PTR [r10+256]
	vpbroadcastq ymm10, xmm12
	valignq ymm3, ymm16, ymm3, 1
	vpmadd52luq ymm5, ymm9, YMMWORD PTR [r8+64]
	vpmadd52huq ymm5, ymm9, YMMWORD PTR [r8+32]
	vpmadd52luq ymm5, ymm11, YMMWORD PTR [r10+64]
	vpmadd52huq ymm5, ymm11, YMMWORD PTR [r10+32]
	vpmadd52luq ymm6, ymm9, YMMWORD PTR [r8+96]
	vpmadd52huq ymm6, ymm9, YMMWORD PTR [r8+64]
	vpmadd52luq ymm6, ymm11, YMMWORD PTR [r10+96]
	vpmadd52huq ymm6, ymm11, YMMWORD PTR [r10+64]
	vpmadd52luq ymm7, ymm9, YMMWORD PTR [r8+128]
	vpmadd52huq ymm7, ymm9, YMMWORD PTR [r8+96]
	vpmadd52luq ymm7, ymm11, YMMWORD PTR [r10+128]
	vpmadd52huq ymm7, ymm11, YMMWORD PTR [r10+96]
	vpmadd52luq ymm0, ymm9, YMMWORD PTR [r8+160]
	vpmadd52huq ymm0, ymm9, YMMWORD PTR [r8+128]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r10+160]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r10+128]
	vpmadd52luq ymm1, ymm9, YMMWORD PTR [r8+192]
	vpmadd52huq ymm1, ymm9, YMMWORD PTR [r8+160]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r10+160]
	vpmadd52luq ymm2, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm2, ymm9, YMMWORD PTR [r8+192]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r10+224]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm3, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r10+224]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm10, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm10, YMMWORD PTR [r10]
	vpmadd52luq ymm5, ymm8, YMMWORD PTR [r8+32]
	vpmadd52huq ymm5, ymm8, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+160]
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm9, YMMWORD PTR [r8]
	vpaddq ymm5, ymm5, ymm15
	vpaddq ymm5, ymm5, ymm13
	vpaddq ymm5, ymm5, ymm14
	vpsrlq ymm12, ymm4, 52
	vmovq xmm12, xmm12
	vpaddq ymm5, ymm5, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm5, YMMWORD PTR [r10+256]
	vpbroadcastq ymm11, xmm12
	valignq ymm4, ymm16, ymm4, 1
	vpmadd52luq ymm6, ymm8, YMMWORD PTR [r8+64]
	vpmadd52huq ymm6, ymm8, YMMWORD PTR [r8+32]
	vpmadd52luq ymm6, ymm10, YMMWORD PTR [r10+64]
	vpmadd52huq ymm6, ymm10, YMMWORD PTR [r10+32]
	vpmadd52luq ymm7, ymm8, YMMWORD PTR [r8+96]
	vpmadd52huq ymm7, ymm8, YMMWORD PTR [r8+64]
	vpmadd52luq ymm7, ymm10, YMMWORD PTR [r10+96]
	vpmadd52huq ymm7, ymm10, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r10+96]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r8+160]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r8+128]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r10+160]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r10+128]
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r8+192]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r8+160]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r10+160]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r8+192]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r10+224]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r10+224]
	vpmadd52luq ymm5, ymm11, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm11, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm11, YMMWORD PTR [r10]
	vpmadd52luq ymm6, ymm9, YMMWORD PTR [r8+32]
	vpmadd52huq ymm6, ymm9, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+192]
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm8, YMMWORD PTR [r8]
	vpaddq ymm6, ymm6, ymm15
	vpaddq ymm6, ymm6, ymm13
	vpaddq ymm6, ymm6, ymm14
	vpsrlq ymm12, ymm5, 52
	vmovq xmm12, xmm12
	vpaddq ymm6, ymm6, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm6, YMMWORD PTR [r10+256]
	vpbroadcastq ymm10, xmm12
	valignq ymm5, ymm16, ymm5, 1
	vpmadd52luq ymm7, ymm9, YMMWORD PTR [r8+64]
	vpmadd52huq ymm7, ymm9, YMMWORD PTR [r8+32]
	vpmadd52luq ymm7, ymm11, YMMWORD PTR [r10+64]
	vpmadd52huq ymm7, ymm11, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm9, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm9, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm9, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm9, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r10+96]
	vpmadd52luq ymm2, ymm9, YMMWORD PTR [r8+160]
	vpmadd52huq ymm2, ymm9, YMMWORD PTR [r8+128]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r10+160]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r10+128]
	vpmadd52luq ymm3, ymm9, YMMWORD PTR [r8+192]
	vpmadd52huq ymm3, ymm9, YMMWORD PTR [r8+160]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r10+160]
	vpmadd52luq ymm4, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm4, ymm9, YMMWORD PTR [r8+192]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r10+224]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm5, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm5, ymm11, YMMWORD PTR [r10+224]
	vpmadd52luq ymm6, ymm10, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm10, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm10, YMMWORD PTR [r10]
	vpmadd52luq ymm7, ymm8, YMMWORD PTR [r8+32]
	vpmadd52huq ymm7, ymm8, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+224]
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm9, YMMWORD PTR [r8]
	vpaddq ymm7, ymm7, ymm15
	vpaddq ymm7, ymm7, ymm13
	vpaddq ymm7, ymm7, ymm14
	vpsrlq ymm12, ymm6, 52
	vmovq xmm12, xmm12
	vpaddq ymm7, ymm7, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm7, YMMWORD PTR [r10+256]
	vpbroadcastq ymm11, xmm12
	valignq ymm6, ymm16, ymm6, 1
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r8+64]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r8+32]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r10+64]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r10+32]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r8+96]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r8+64]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r10+64]
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r8+96]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r10+128]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r10+96]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r8+160]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r8+128]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r10+160]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r10+128]
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r8+192]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r8+160]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r10+160]
	vpmadd52luq ymm5, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm5, ymm8, YMMWORD PTR [r8+192]
	vpmadd52luq ymm5, ymm10, YMMWORD PTR [r10+224]
	vpmadd52huq ymm5, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm6, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm6, ymm10, YMMWORD PTR [r10+224]
	vpmadd52luq ymm7, ymm11, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm11, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm11, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm9, YMMWORD PTR [r8+32]
	vpmadd52huq ymm0, ymm9, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+8]
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm8, YMMWORD PTR [r8]
	vpaddq ymm0, ymm0, ymm15
	vpaddq ymm0, ymm0, ymm13
	vpaddq ymm0, ymm0, ymm14
	vpsrlq ymm12, ymm7, 52
	vmovq xmm12, xmm12
	vpaddq ymm0, ymm0, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm0, YMMWORD PTR [r10+256]
	vpbroadcastq ymm10, xmm12
	valignq ymm7, ymm16, ymm7, 1
	vpmadd52luq ymm1, ymm9, YMMWORD PTR [r8+64]
	vpmadd52huq ymm1, ymm9, YMMWORD PTR [r8+32]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r10+64]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r10+32]
	vpmadd52luq ymm2, ymm9, YMMWORD PTR [r8+96]
	vpmadd52huq ymm2, ymm9, YMMWORD PTR [r8+64]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r10+64]
	vpmadd52luq ymm3, ymm9, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm9, YMMWORD PTR [r8+96]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r10+128]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r10+96]
	vpmadd52luq ymm4, ymm9, YMMWORD PTR [r8+160]
	vpmadd52huq ymm4, ymm9, YMMWORD PTR [r8+128]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r10+160]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r10+128]
	vpmadd52luq ymm5, ymm9, YMMWORD PTR [r8+192]
	vpmadd52huq ymm5, ymm9, YMMWORD PTR [r8+160]
	vpmadd52luq ymm5, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm5, ymm11, YMMWORD PTR [r10+160]
	vpmadd52luq ymm6, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm6, ymm9, YMMWORD PTR [r8+192]
	vpmadd52luq ymm6, ymm11, YMMWORD PTR [r10+224]
	vpmadd52huq ymm6, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm7, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm7, ymm11, YMMWORD PTR [r10+224]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm10, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm10, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r8+32]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+40]
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm9, YMMWORD PTR [r8]
	vpaddq ymm1, ymm1, ymm15
	vpaddq ymm1, ymm1, ymm13
	vpaddq ymm1, ymm1, ymm14
	vpsrlq ymm12, ymm0, 52
	vmovq xmm12, xmm12
	vpaddq ymm1, ymm1, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm1, YMMWORD PTR [r10+256]
	vpbroadcastq ymm11, xmm12
	valignq ymm0, ymm16, ymm0, 1
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r10+96]
	vpmadd52luq ymm5, ymm8, YMMWORD PTR [r8+160]
	vpmadd52huq ymm5, ymm8, YMMWORD PTR [r8+128]
	vpmadd52luq ymm5, ymm10, YMMWORD PTR [r10+160]
	vpmadd52huq ymm5, ymm10, YMMWORD PTR [r10+128]
	vpmadd52luq ymm6, ymm8, YMMWORD PTR [r8+192]
	vpmadd52huq ymm6, ymm8, YMMWORD PTR [r8+160]
	vpmadd52luq ymm6, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm6, ymm10, YMMWORD PTR [r10+160]
	vpmadd52luq ymm7, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm7, ymm8, YMMWORD PTR [r8+192]
	vpmadd52luq ymm7, ymm10, YMMWORD PTR [r10+224]
	vpmadd52huq ymm7, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r10+224]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm11, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm11, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm9, YMMWORD PTR [r8+32]
	vpmadd52huq ymm2, ymm9, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+72]
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm8, YMMWORD PTR [r8]
	vpaddq ymm2, ymm2, ymm15
	vpaddq ymm2, ymm2, ymm13
	vpaddq ymm2, ymm2, ymm14
	vpsrlq ymm12, ymm1, 52
	vmovq xmm12, xmm12
	vpaddq ymm2, ymm2, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm2, YMMWORD PTR [r10+256]
	vpbroadcastq ymm10, xmm12
	valignq ymm1, ymm16, ymm1, 1
	vpmadd52luq ymm3, ymm9, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm9, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm9, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm9, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r10+64]
	vpmadd52luq ymm5, ymm9, YMMWORD PTR [r8+128]
	vpmadd52huq ymm5, ymm9, YMMWORD PTR [r8+96]
	vpmadd52luq ymm5, ymm11, YMMWORD PTR [r10+128]
	vpmadd52huq ymm5, ymm11, YMMWORD PTR [r10+96]
	vpmadd52luq ymm6, ymm9, YMMWORD PTR [r8+160]
	vpmadd52huq ymm6, ymm9, YMMWORD PTR [r8+128]
	vpmadd52luq ymm6, ymm11, YMMWORD PTR [r10+160]
	vpmadd52huq ymm6, ymm11, YMMWORD PTR [r10+128]
	vpmadd52luq ymm7, ymm9, YMMWORD PTR [r8+192]
	vpmadd52huq ymm7, ymm9, YMMWORD PTR [r8+160]
	vpmadd52luq ymm7, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm7, ymm11, YMMWORD PTR [r10+160]
	vpmadd52luq ymm0, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm0, ymm9, YMMWORD PTR [r8+192]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r10+224]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm1, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r10+224]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm10, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm10, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r8+32]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+104]
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm9, YMMWORD PTR [r8]
	vpaddq ymm3, ymm3, ymm15
	vpaddq ymm3, ymm3, ymm13
	vpaddq ymm3, ymm3, ymm14
	vpsrlq ymm12, ymm2, 52
	vmovq xmm12, xmm12
	vpaddq ymm3, ymm3, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm3, YMMWORD PTR [r10+256]
	vpbroadcastq ymm11, xmm12
	valignq ymm2, ymm16, ymm2, 1
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r10+32]
	vpmadd52luq ymm5, ymm8, YMMWORD PTR [r8+96]
	vpmadd52huq ymm5, ymm8, YMMWORD PTR [r8+64]
	vpmadd52luq ymm5, ymm10, YMMWORD PTR [r10+96]
	vpmadd52huq ymm5, ymm10, YMMWORD PTR [r10+64]
	vpmadd52luq ymm6, ymm8, YMMWORD PTR [r8+128]
	vpmadd52huq ymm6, ymm8, YMMWORD PTR [r8+96]
	vpmadd52luq ymm6, ymm10, YMMWORD PTR [r10+128]
	vpmadd52huq ymm6, ymm10, YMMWORD PTR [r10+96]
	vpmadd52luq ymm7, ymm8, YMMWORD PTR [r8+160]
	vpmadd52huq ymm7, ymm8, YMMWORD PTR [r8+128]
	vpmadd52luq ymm7, ymm10, YMMWORD PTR [r10+160]
	vpmadd52huq ymm7, ymm10, YMMWORD PTR [r10+128]
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r8+192]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r8+160]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r10+160]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r8+192]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r10+224]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r10+224]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm11, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm11, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm9, YMMWORD PTR [r8+32]
	vpmadd52huq ymm4, ymm9, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+136]
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm8, YMMWORD PTR [r8]
	vpaddq ymm4, ymm4, ymm15
	vpaddq ymm4, ymm4, ymm13
	vpaddq ymm4, ymm4, ymm14
	vpsrlq ymm12, ymm3, 52
	vmovq xmm12, xmm12
	vpaddq ymm4, ymm4, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm4, YMMWORD PTR [r10+256]
	vpbroadcastq ymm10, xmm12
	valignq ymm3, ymm16, ymm3, 1
	vpmadd52luq ymm5, ymm9, YMMWORD PTR [r8+64]
	vpmadd52huq ymm5, ymm9, YMMWORD PTR [r8+32]
	vpmadd52luq ymm5, ymm11, YMMWORD PTR [r10+64]
	vpmadd52huq ymm5, ymm11, YMMWORD PTR [r10+32]
	vpmadd52luq ymm6, ymm9, YMMWORD PTR [r8+96]
	vpmadd52huq ymm6, ymm9, YMMWORD PTR [r8+64]
	vpmadd52luq ymm6, ymm11, YMMWORD PTR [r10+96]
	vpmadd52huq ymm6, ymm11, YMMWORD PTR [r10+64]
	vpmadd52luq ymm7, ymm9, YMMWORD PTR [r8+128]
	vpmadd52huq ymm7, ymm9, YMMWORD PTR [r8+96]
	vpmadd52luq ymm7, ymm11, YMMWORD PTR [r10+128]
	vpmadd52huq ymm7, ymm11, YMMWORD PTR [r10+96]
	vpmadd52luq ymm0, ymm9, YMMWORD PTR [r8+160]
	vpmadd52huq ymm0, ymm9, YMMWORD PTR [r8+128]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r10+160]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r10+128]
	vpmadd52luq ymm1, ymm9, YMMWORD PTR [r8+192]
	vpmadd52huq ymm1, ymm9, YMMWORD PTR [r8+160]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r10+160]
	vpmadd52luq ymm2, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm2, ymm9, YMMWORD PTR [r8+192]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r10+224]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm3, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r10+224]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm10, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm10, YMMWORD PTR [r10]
	vpmadd52luq ymm5, ymm8, YMMWORD PTR [r8+32]
	vpmadd52huq ymm5, ymm8, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+168]
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm9, YMMWORD PTR [r8]
	vpaddq ymm5, ymm5, ymm15
	vpaddq ymm5, ymm5, ymm13
	vpaddq ymm5, ymm5, ymm14
	vpsrlq ymm12, ymm4, 52
	vmovq xmm12, xmm12
	vpaddq ymm5, ymm5, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm5, YMMWORD PTR [r10+256]
	vpbroadcastq ymm11, xmm12
	valignq ymm4, ymm16, ymm4, 1
	vpmadd52luq ymm6, ymm8, YMMWORD PTR [r8+64]
	vpmadd52huq ymm6, ymm8, YMMWORD PTR [r8+32]
	vpmadd52luq ymm6, ymm10, YMMWORD PTR [r10+64]
	vpmadd52huq ymm6, ymm10, YMMWORD PTR [r10+32]
	vpmadd52luq ymm7, ymm8, YMMWORD PTR [r8+96]
	vpmadd52huq ymm7, ymm8, YMMWORD PTR [r8+64]
	vpmadd52luq ymm7, ymm10, YMMWORD PTR [r10+96]
	vpmadd52huq ymm7, ymm10, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r10+96]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r8+160]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r8+128]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r10+160]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r10+128]
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r8+192]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r8+160]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r10+160]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r8+192]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r10+224]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r10+224]
	vpmadd52luq ymm5, ymm11, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm11, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm11, YMMWORD PTR [r10]
	vpmadd52luq ymm6, ymm9, YMMWORD PTR [r8+32]
	vpmadd52huq ymm6, ymm9, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+200]
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm8, YMMWORD PTR [r8]
	vpaddq ymm6, ymm6, ymm15
	vpaddq ymm6, ymm6, ymm13
	vpaddq ymm6, ymm6, ymm14
	vpsrlq ymm12, ymm5, 52
	vmovq xmm12, xmm12
	vpaddq ymm6, ymm6, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm6, YMMWORD PTR [r10+256]
	vpbroadcastq ymm10, xmm12
	valignq ymm5, ymm16, ymm5, 1
	vpmadd52luq ymm7, ymm9, YMMWORD PTR [r8+64]
	vpmadd52huq ymm7, ymm9, YMMWORD PTR [r8+32]
	vpmadd52luq ymm7, ymm11, YMMWORD PTR [r10+64]
	vpmadd52huq ymm7, ymm11, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm9, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm9, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm9, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm9, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r10+96]
	vpmadd52luq ymm2, ymm9, YMMWORD PTR [r8+160]
	vpmadd52huq ymm2, ymm9, YMMWORD PTR [r8+128]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r10+160]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r10+128]
	vpmadd52luq ymm3, ymm9, YMMWORD PTR [r8+192]
	vpmadd52huq ymm3, ymm9, YMMWORD PTR [r8+160]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r10+160]
	vpmadd52luq ymm4, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm4, ymm9, YMMWORD PTR [r8+192]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r10+224]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm5, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm5, ymm11, YMMWORD PTR [r10+224]
	vpmadd52luq ymm6, ymm10, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm10, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm10, YMMWORD PTR [r10]
	vpmadd52luq ymm7, ymm8, YMMWORD PTR [r8+32]
	vpmadd52huq ymm7, ymm8, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+232]
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm9, YMMWORD PTR [r8]
	vpaddq ymm7, ymm7, ymm15
	vpaddq ymm7, ymm7, ymm13
	vpaddq ymm7, ymm7, ymm14
	vpsrlq ymm12, ymm6, 52
	vmovq xmm12, xmm12
	vpaddq ymm7, ymm7, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm7, YMMWORD PTR [r10+256]
	vpbroadcastq ymm11, xmm12
	valignq ymm6, ymm16, ymm6, 1
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r8+64]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r8+32]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r10+64]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r10+32]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r8+96]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r8+64]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r10+64]
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r8+96]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r10+128]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r10+96]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r8+160]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r8+128]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r10+160]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r10+128]
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r8+192]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r8+160]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r10+160]
	vpmadd52luq ymm5, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm5, ymm8, YMMWORD PTR [r8+192]
	vpmadd52luq ymm5, ymm10, YMMWORD PTR [r10+224]
	vpmadd52huq ymm5, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm6, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm6, ymm10, YMMWORD PTR [r10+224]
	vpmadd52luq ymm7, ymm11, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm11, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm11, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm9, YMMWORD PTR [r8+32]
	vpmadd52huq ymm0, ymm9, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+16]
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm8, YMMWORD PTR [r8]
	vpaddq ymm0, ymm0, ymm15
	vpaddq ymm0, ymm0, ymm13
	vpaddq ymm0, ymm0, ymm14
	vpsrlq ymm12, ymm7, 52
	vmovq xmm12, xmm12
	vpaddq ymm0, ymm0, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm0, YMMWORD PTR [r10+256]
	vpbroadcastq ymm10, xmm12
	valignq ymm7, ymm16, ymm7, 1
	vpmadd52luq ymm1, ymm9, YMMWORD PTR [r8+64]
	vpmadd52huq ymm1, ymm9, YMMWORD PTR [r8+32]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r10+64]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r10+32]
	vpmadd52luq ymm2, ymm9, YMMWORD PTR [r8+96]
	vpmadd52huq ymm2, ymm9, YMMWORD PTR [r8+64]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r10+64]
	vpmadd52luq ymm3, ymm9, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm9, YMMWORD PTR [r8+96]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r10+128]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r10+96]
	vpmadd52luq ymm4, ymm9, YMMWORD PTR [r8+160]
	vpmadd52huq ymm4, ymm9, YMMWORD PTR [r8+128]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r10+160]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r10+128]
	vpmadd52luq ymm5, ymm9, YMMWORD PTR [r8+192]
	vpmadd52huq ymm5, ymm9, YMMWORD PTR [r8+160]
	vpmadd52luq ymm5, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm5, ymm11, YMMWORD PTR [r10+160]
	vpmadd52luq ymm6, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm6, ymm9, YMMWORD PTR [r8+192]
	vpmadd52luq ymm6, ymm11, YMMWORD PTR [r10+224]
	vpmadd52huq ymm6, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm7, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm7, ymm11, YMMWORD PTR [r10+224]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm10, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm10, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r8+32]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+48]
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm9, YMMWORD PTR [r8]
	vpaddq ymm1, ymm1, ymm15
	vpaddq ymm1, ymm1, ymm13
	vpaddq ymm1, ymm1, ymm14
	vpsrlq ymm12, ymm0, 52
	vmovq xmm12, xmm12
	vpaddq ymm1, ymm1, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm1, YMMWORD PTR [r10+256]
	vpbroadcastq ymm11, xmm12
	valignq ymm0, ymm16, ymm0, 1
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r10+96]
	vpmadd52luq ymm5, ymm8, YMMWORD PTR [r8+160]
	vpmadd52huq ymm5, ymm8, YMMWORD PTR [r8+128]
	vpmadd52luq ymm5, ymm10, YMMWORD PTR [r10+160]
	vpmadd52huq ymm5, ymm10, YMMWORD PTR [r10+128]
	vpmadd52luq ymm6, ymm8, YMMWORD PTR [r8+192]
	vpmadd52huq ymm6, ymm8, YMMWORD PTR [r8+160]
	vpmadd52luq ymm6, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm6, ymm10, YMMWORD PTR [r10+160]
	vpmadd52luq ymm7, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm7, ymm8, YMMWORD PTR [r8+192]
	vpmadd52luq ymm7, ymm10, YMMWORD PTR [r10+224]
	vpmadd52huq ymm7, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r10+224]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm11, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm11, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm9, YMMWORD PTR [r8+32]
	vpmadd52huq ymm2, ymm9, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+80]
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm8, YMMWORD PTR [r8]
	vpaddq ymm2, ymm2, ymm15
	vpaddq ymm2, ymm2, ymm13
	vpaddq ymm2, ymm2, ymm14
	vpsrlq ymm12, ymm1, 52
	vmovq xmm12, xmm12
	vpaddq ymm2, ymm2, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm2, YMMWORD PTR [r10+256]
	vpbroadcastq ymm10, xmm12
	valignq ymm1, ymm16, ymm1, 1
	vpmadd52luq ymm3, ymm9, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm9, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm9, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm9, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r10+64]
	vpmadd52luq ymm5, ymm9, YMMWORD PTR [r8+128]
	vpmadd52huq ymm5, ymm9, YMMWORD PTR [r8+96]
	vpmadd52luq ymm5, ymm11, YMMWORD PTR [r10+128]
	vpmadd52huq ymm5, ymm11, YMMWORD PTR [r10+96]
	vpmadd52luq ymm6, ymm9, YMMWORD PTR [r8+160]
	vpmadd52huq ymm6, ymm9, YMMWORD PTR [r8+128]
	vpmadd52luq ymm6, ymm11, YMMWORD PTR [r10+160]
	vpmadd52huq ymm6, ymm11, YMMWORD PTR [r10+128]
	vpmadd52luq ymm7, ymm9, YMMWORD PTR [r8+192]
	vpmadd52huq ymm7, ymm9, YMMWORD PTR [r8+160]
	vpmadd52luq ymm7, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm7, ymm11, YMMWORD PTR [r10+160]
	vpmadd52luq ymm0, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm0, ymm9, YMMWORD PTR [r8+192]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r10+224]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm1, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r10+224]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm10, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm10, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r8+32]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+112]
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm9, YMMWORD PTR [r8]
	vpaddq ymm3, ymm3, ymm15
	vpaddq ymm3, ymm3, ymm13
	vpaddq ymm3, ymm3, ymm14
	vpsrlq ymm12, ymm2, 52
	vmovq xmm12, xmm12
	vpaddq ymm3, ymm3, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm3, YMMWORD PTR [r10+256]
	vpbroadcastq ymm11, xmm12
	valignq ymm2, ymm16, ymm2, 1
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r10+32]
	vpmadd52luq ymm5, ymm8, YMMWORD PTR [r8+96]
	vpmadd52huq ymm5, ymm8, YMMWORD PTR [r8+64]
	vpmadd52luq ymm5, ymm10, YMMWORD PTR [r10+96]
	vpmadd52huq ymm5, ymm10, YMMWORD PTR [r10+64]
	vpmadd52luq ymm6, ymm8, YMMWORD PTR [r8+128]
	vpmadd52huq ymm6, ymm8, YMMWORD PTR [r8+96]
	vpmadd52luq ymm6, ymm10, YMMWORD PTR [r10+128]
	vpmadd52huq ymm6, ymm10, YMMWORD PTR [r10+96]
	vpmadd52luq ymm7, ymm8, YMMWORD PTR [r8+160]
	vpmadd52huq ymm7, ymm8, YMMWORD PTR [r8+128]
	vpmadd52luq ymm7, ymm10, YMMWORD PTR [r10+160]
	vpmadd52huq ymm7, ymm10, YMMWORD PTR [r10+128]
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r8+192]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r8+160]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r10+160]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r8+192]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r10+224]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r10+224]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm11, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm11, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm9, YMMWORD PTR [r8+32]
	vpmadd52huq ymm4, ymm9, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+144]
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm8, YMMWORD PTR [r8]
	vpaddq ymm4, ymm4, ymm15
	vpaddq ymm4, ymm4, ymm13
	vpaddq ymm4, ymm4, ymm14
	vpsrlq ymm12, ymm3, 52
	vmovq xmm12, xmm12
	vpaddq ymm4, ymm4, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm4, YMMWORD PTR [r10+256]
	vpbroadcastq ymm10, xmm12
	valignq ymm3, ymm16, ymm3, 1
	vpmadd52luq ymm5, ymm9, YMMWORD PTR [r8+64]
	vpmadd52huq ymm5, ymm9, YMMWORD PTR [r8+32]
	vpmadd52luq ymm5, ymm11, YMMWORD PTR [r10+64]
	vpmadd52huq ymm5, ymm11, YMMWORD PTR [r10+32]
	vpmadd52luq ymm6, ymm9, YMMWORD PTR [r8+96]
	vpmadd52huq ymm6, ymm9, YMMWORD PTR [r8+64]
	vpmadd52luq ymm6, ymm11, YMMWORD PTR [r10+96]
	vpmadd52huq ymm6, ymm11, YMMWORD PTR [r10+64]
	vpmadd52luq ymm7, ymm9, YMMWORD PTR [r8+128]
	vpmadd52huq ymm7, ymm9, YMMWORD PTR [r8+96]
	vpmadd52luq ymm7, ymm11, YMMWORD PTR [r10+128]
	vpmadd52huq ymm7, ymm11, YMMWORD PTR [r10+96]
	vpmadd52luq ymm0, ymm9, YMMWORD PTR [r8+160]
	vpmadd52huq ymm0, ymm9, YMMWORD PTR [r8+128]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r10+160]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r10+128]
	vpmadd52luq ymm1, ymm9, YMMWORD PTR [r8+192]
	vpmadd52huq ymm1, ymm9, YMMWORD PTR [r8+160]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r10+160]
	vpmadd52luq ymm2, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm2, ymm9, YMMWORD PTR [r8+192]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r10+224]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm3, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r10+224]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm10, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm10, YMMWORD PTR [r10]
	vpmadd52luq ymm5, ymm8, YMMWORD PTR [r8+32]
	vpmadd52huq ymm5, ymm8, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+176]
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm9, YMMWORD PTR [r8]
	vpaddq ymm5, ymm5, ymm15
	vpaddq ymm5, ymm5, ymm13
	vpaddq ymm5, ymm5, ymm14
	vpsrlq ymm12, ymm4, 52
	vmovq xmm12, xmm12
	vpaddq ymm5, ymm5, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm5, YMMWORD PTR [r10+256]
	vpbroadcastq ymm11, xmm12
	valignq ymm4, ymm16, ymm4, 1
	vpmadd52luq ymm6, ymm8, YMMWORD PTR [r8+64]
	vpmadd52huq ymm6, ymm8, YMMWORD PTR [r8+32]
	vpmadd52luq ymm6, ymm10, YMMWORD PTR [r10+64]
	vpmadd52huq ymm6, ymm10, YMMWORD PTR [r10+32]
	vpmadd52luq ymm7, ymm8, YMMWORD PTR [r8+96]
	vpmadd52huq ymm7, ymm8, YMMWORD PTR [r8+64]
	vpmadd52luq ymm7, ymm10, YMMWORD PTR [r10+96]
	vpmadd52huq ymm7, ymm10, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r10+96]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r8+160]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r8+128]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r10+160]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r10+128]
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r8+192]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r8+160]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r10+160]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r8+192]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r10+224]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r10+224]
	vpmadd52luq ymm5, ymm11, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm11, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm11, YMMWORD PTR [r10]
	vpmadd52luq ymm6, ymm9, YMMWORD PTR [r8+32]
	vpmadd52huq ymm6, ymm9, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+208]
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm8, YMMWORD PTR [r8]
	vpaddq ymm6, ymm6, ymm15
	vpaddq ymm6, ymm6, ymm13
	vpaddq ymm6, ymm6, ymm14
	vpsrlq ymm12, ymm5, 52
	vmovq xmm12, xmm12
	vpaddq ymm6, ymm6, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm6, YMMWORD PTR [r10+256]
	vpbroadcastq ymm10, xmm12
	valignq ymm5, ymm16, ymm5, 1
	vpmadd52luq ymm7, ymm9, YMMWORD PTR [r8+64]
	vpmadd52huq ymm7, ymm9, YMMWORD PTR [r8+32]
	vpmadd52luq ymm7, ymm11, YMMWORD PTR [r10+64]
	vpmadd52huq ymm7, ymm11, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm9, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm9, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm9, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm9, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r10+96]
	vpmadd52luq ymm2, ymm9, YMMWORD PTR [r8+160]
	vpmadd52huq ymm2, ymm9, YMMWORD PTR [r8+128]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r10+160]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r10+128]
	vpmadd52luq ymm3, ymm9, YMMWORD PTR [r8+192]
	vpmadd52huq ymm3, ymm9, YMMWORD PTR [r8+160]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r10+160]
	vpmadd52luq ymm4, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm4, ymm9, YMMWORD PTR [r8+192]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r10+224]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm5, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm5, ymm11, YMMWORD PTR [r10+224]
	vpmadd52luq ymm6, ymm10, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm10, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm10, YMMWORD PTR [r10]
	vpmadd52luq ymm7, ymm8, YMMWORD PTR [r8+32]
	vpmadd52huq ymm7, ymm8, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+240]
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm9, YMMWORD PTR [r8]
	vpaddq ymm7, ymm7, ymm15
	vpaddq ymm7, ymm7, ymm13
	vpaddq ymm7, ymm7, ymm14
	vpsrlq ymm12, ymm6, 52
	vmovq xmm12, xmm12
	vpaddq ymm7, ymm7, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm7, YMMWORD PTR [r10+256]
	vpbroadcastq ymm11, xmm12
	valignq ymm6, ymm16, ymm6, 1
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r8+64]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r8+32]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r10+64]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r10+32]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r8+96]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r8+64]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r10+64]
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r8+96]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r10+128]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r10+96]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r8+160]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r8+128]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r10+160]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r10+128]
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r8+192]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r8+160]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r10+160]
	vpmadd52luq ymm5, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm5, ymm8, YMMWORD PTR [r8+192]
	vpmadd52luq ymm5, ymm10, YMMWORD PTR [r10+224]
	vpmadd52huq ymm5, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm6, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm6, ymm10, YMMWORD PTR [r10+224]
	vpmadd52luq ymm7, ymm11, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm11, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm11, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm9, YMMWORD PTR [r8+32]
	vpmadd52huq ymm0, ymm9, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+24]
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm8, YMMWORD PTR [r8]
	vpaddq ymm0, ymm0, ymm15
	vpaddq ymm0, ymm0, ymm13
	vpaddq ymm0, ymm0, ymm14
	vpsrlq ymm12, ymm7, 52
	vmovq xmm12, xmm12
	vpaddq ymm0, ymm0, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm0, YMMWORD PTR [r10+256]
	vpbroadcastq ymm10, xmm12
	valignq ymm7, ymm16, ymm7, 1
	vpmadd52luq ymm1, ymm9, YMMWORD PTR [r8+64]
	vpmadd52huq ymm1, ymm9, YMMWORD PTR [r8+32]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r10+64]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r10+32]
	vpmadd52luq ymm2, ymm9, YMMWORD PTR [r8+96]
	vpmadd52huq ymm2, ymm9, YMMWORD PTR [r8+64]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r10+64]
	vpmadd52luq ymm3, ymm9, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm9, YMMWORD PTR [r8+96]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r10+128]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r10+96]
	vpmadd52luq ymm4, ymm9, YMMWORD PTR [r8+160]
	vpmadd52huq ymm4, ymm9, YMMWORD PTR [r8+128]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r10+160]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r10+128]
	vpmadd52luq ymm5, ymm9, YMMWORD PTR [r8+192]
	vpmadd52huq ymm5, ymm9, YMMWORD PTR [r8+160]
	vpmadd52luq ymm5, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm5, ymm11, YMMWORD PTR [r10+160]
	vpmadd52luq ymm6, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm6, ymm9, YMMWORD PTR [r8+192]
	vpmadd52luq ymm6, ymm11, YMMWORD PTR [r10+224]
	vpmadd52huq ymm6, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm7, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm7, ymm11, YMMWORD PTR [r10+224]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm10, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm10, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r8+32]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+56]
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm9, YMMWORD PTR [r8]
	vpaddq ymm1, ymm1, ymm15
	vpaddq ymm1, ymm1, ymm13
	vpaddq ymm1, ymm1, ymm14
	vpsrlq ymm12, ymm0, 52
	vmovq xmm12, xmm12
	vpaddq ymm1, ymm1, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm1, YMMWORD PTR [r10+256]
	vpbroadcastq ymm11, xmm12
	valignq ymm0, ymm16, ymm0, 1
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r10+96]
	vpmadd52luq ymm5, ymm8, YMMWORD PTR [r8+160]
	vpmadd52huq ymm5, ymm8, YMMWORD PTR [r8+128]
	vpmadd52luq ymm5, ymm10, YMMWORD PTR [r10+160]
	vpmadd52huq ymm5, ymm10, YMMWORD PTR [r10+128]
	vpmadd52luq ymm6, ymm8, YMMWORD PTR [r8+192]
	vpmadd52huq ymm6, ymm8, YMMWORD PTR [r8+160]
	vpmadd52luq ymm6, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm6, ymm10, YMMWORD PTR [r10+160]
	vpmadd52luq ymm7, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm7, ymm8, YMMWORD PTR [r8+192]
	vpmadd52luq ymm7, ymm10, YMMWORD PTR [r10+224]
	vpmadd52huq ymm7, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r10+224]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm11, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm11, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm9, YMMWORD PTR [r8+32]
	vpmadd52huq ymm2, ymm9, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+88]
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm8, YMMWORD PTR [r8]
	vpaddq ymm2, ymm2, ymm15
	vpaddq ymm2, ymm2, ymm13
	vpaddq ymm2, ymm2, ymm14
	vpsrlq ymm12, ymm1, 52
	vmovq xmm12, xmm12
	vpaddq ymm2, ymm2, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm2, YMMWORD PTR [r10+256]
	vpbroadcastq ymm10, xmm12
	valignq ymm1, ymm16, ymm1, 1
	vpmadd52luq ymm3, ymm9, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm9, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm9, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm9, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r10+64]
	vpmadd52luq ymm5, ymm9, YMMWORD PTR [r8+128]
	vpmadd52huq ymm5, ymm9, YMMWORD PTR [r8+96]
	vpmadd52luq ymm5, ymm11, YMMWORD PTR [r10+128]
	vpmadd52huq ymm5, ymm11, YMMWORD PTR [r10+96]
	vpmadd52luq ymm6, ymm9, YMMWORD PTR [r8+160]
	vpmadd52huq ymm6, ymm9, YMMWORD PTR [r8+128]
	vpmadd52luq ymm6, ymm11, YMMWORD PTR [r10+160]
	vpmadd52huq ymm6, ymm11, YMMWORD PTR [r10+128]
	vpmadd52luq ymm7, ymm9, YMMWORD PTR [r8+192]
	vpmadd52huq ymm7, ymm9, YMMWORD PTR [r8+160]
	vpmadd52luq ymm7, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm7, ymm11, YMMWORD PTR [r10+160]
	vpmadd52luq ymm0, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm0, ymm9, YMMWORD PTR [r8+192]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r10+224]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm1, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r10+224]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm10, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm10, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r8+32]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+120]
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm9, YMMWORD PTR [r8]
	vpaddq ymm3, ymm3, ymm15
	vpaddq ymm3, ymm3, ymm13
	vpaddq ymm3, ymm3, ymm14
	vpsrlq ymm12, ymm2, 52
	vmovq xmm12, xmm12
	vpaddq ymm3, ymm3, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm3, YMMWORD PTR [r10+256]
	vpbroadcastq ymm11, xmm12
	valignq ymm2, ymm16, ymm2, 1
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r10+32]
	vpmadd52luq ymm5, ymm8, YMMWORD PTR [r8+96]
	vpmadd52huq ymm5, ymm8, YMMWORD PTR [r8+64]
	vpmadd52luq ymm5, ymm10, YMMWORD PTR [r10+96]
	vpmadd52huq ymm5, ymm10, YMMWORD PTR [r10+64]
	vpmadd52luq ymm6, ymm8, YMMWORD PTR [r8+128]
	vpmadd52huq ymm6, ymm8, YMMWORD PTR [r8+96]
	vpmadd52luq ymm6, ymm10, YMMWORD PTR [r10+128]
	vpmadd52huq ymm6, ymm10, YMMWORD PTR [r10+96]
	vpmadd52luq ymm7, ymm8, YMMWORD PTR [r8+160]
	vpmadd52huq ymm7, ymm8, YMMWORD PTR [r8+128]
	vpmadd52luq ymm7, ymm10, YMMWORD PTR [r10+160]
	vpmadd52huq ymm7, ymm10, YMMWORD PTR [r10+128]
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r8+192]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r8+160]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r10+160]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r8+192]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r10+224]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r10+224]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm11, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm11, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm9, YMMWORD PTR [r8+32]
	vpmadd52huq ymm4, ymm9, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+152]
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm8, YMMWORD PTR [r8]
	vpaddq ymm4, ymm4, ymm15
	vpaddq ymm4, ymm4, ymm13
	vpaddq ymm4, ymm4, ymm14
	vpsrlq ymm12, ymm3, 52
	vmovq xmm12, xmm12
	vpaddq ymm4, ymm4, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm4, YMMWORD PTR [r10+256]
	vpbroadcastq ymm10, xmm12
	valignq ymm3, ymm16, ymm3, 1
	vpmadd52luq ymm5, ymm9, YMMWORD PTR [r8+64]
	vpmadd52huq ymm5, ymm9, YMMWORD PTR [r8+32]
	vpmadd52luq ymm5, ymm11, YMMWORD PTR [r10+64]
	vpmadd52huq ymm5, ymm11, YMMWORD PTR [r10+32]
	vpmadd52luq ymm6, ymm9, YMMWORD PTR [r8+96]
	vpmadd52huq ymm6, ymm9, YMMWORD PTR [r8+64]
	vpmadd52luq ymm6, ymm11, YMMWORD PTR [r10+96]
	vpmadd52huq ymm6, ymm11, YMMWORD PTR [r10+64]
	vpmadd52luq ymm7, ymm9, YMMWORD PTR [r8+128]
	vpmadd52huq ymm7, ymm9, YMMWORD PTR [r8+96]
	vpmadd52luq ymm7, ymm11, YMMWORD PTR [r10+128]
	vpmadd52huq ymm7, ymm11, YMMWORD PTR [r10+96]
	vpmadd52luq ymm0, ymm9, YMMWORD PTR [r8+160]
	vpmadd52huq ymm0, ymm9, YMMWORD PTR [r8+128]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r10+160]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r10+128]
	vpmadd52luq ymm1, ymm9, YMMWORD PTR [r8+192]
	vpmadd52huq ymm1, ymm9, YMMWORD PTR [r8+160]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r10+160]
	vpmadd52luq ymm2, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm2, ymm9, YMMWORD PTR [r8+192]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r10+224]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm3, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r10+224]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm10, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm10, YMMWORD PTR [r10]
	vpmadd52luq ymm5, ymm8, YMMWORD PTR [r8+32]
	vpmadd52huq ymm5, ymm8, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+184]
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm9, YMMWORD PTR [r8]
	vpaddq ymm5, ymm5, ymm15
	vpaddq ymm5, ymm5, ymm13
	vpaddq ymm5, ymm5, ymm14
	vpsrlq ymm12, ymm4, 52
	vmovq xmm12, xmm12
	vpaddq ymm5, ymm5, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm5, YMMWORD PTR [r10+256]
	vpbroadcastq ymm11, xmm12
	valignq ymm4, ymm16, ymm4, 1
	vpmadd52luq ymm6, ymm8, YMMWORD PTR [r8+64]
	vpmadd52huq ymm6, ymm8, YMMWORD PTR [r8+32]
	vpmadd52luq ymm6, ymm10, YMMWORD PTR [r10+64]
	vpmadd52huq ymm6, ymm10, YMMWORD PTR [r10+32]
	vpmadd52luq ymm7, ymm8, YMMWORD PTR [r8+96]
	vpmadd52huq ymm7, ymm8, YMMWORD PTR [r8+64]
	vpmadd52luq ymm7, ymm10, YMMWORD PTR [r10+96]
	vpmadd52huq ymm7, ymm10, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r10+96]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r8+160]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r8+128]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r10+160]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r10+128]
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r8+192]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r8+160]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r10+160]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r8+192]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r10+224]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r10+224]
	vpmadd52luq ymm5, ymm11, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm11, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm11, YMMWORD PTR [r10]
	vpmadd52luq ymm6, ymm9, YMMWORD PTR [r8+32]
	vpmadd52huq ymm6, ymm9, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+216]
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm8, YMMWORD PTR [r8]
	vpaddq ymm6, ymm6, ymm15
	vpaddq ymm6, ymm6, ymm13
	vpaddq ymm6, ymm6, ymm14
	vpsrlq ymm12, ymm5, 52
	vmovq xmm12, xmm12
	vpaddq ymm6, ymm6, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm6, YMMWORD PTR [r10+256]
	vpbroadcastq ymm10, xmm12
	valignq ymm5, ymm16, ymm5, 1
	vpmadd52luq ymm7, ymm9, YMMWORD PTR [r8+64]
	vpmadd52huq ymm7, ymm9, YMMWORD PTR [r8+32]
	vpmadd52luq ymm7, ymm11, YMMWORD PTR [r10+64]
	vpmadd52huq ymm7, ymm11, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm9, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm9, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm11, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm11, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm9, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm9, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r10+96]
	vpmadd52luq ymm2, ymm9, YMMWORD PTR [r8+160]
	vpmadd52huq ymm2, ymm9, YMMWORD PTR [r8+128]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r10+160]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r10+128]
	vpmadd52luq ymm3, ymm9, YMMWORD PTR [r8+192]
	vpmadd52huq ymm3, ymm9, YMMWORD PTR [r8+160]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r10+160]
	vpmadd52luq ymm4, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm4, ymm9, YMMWORD PTR [r8+192]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r10+224]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm5, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm5, ymm11, YMMWORD PTR [r10+224]
	vpmadd52luq ymm6, ymm10, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm10, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm10, YMMWORD PTR [r10]
	vpmadd52luq ymm7, ymm8, YMMWORD PTR [r8+32]
	vpmadd52huq ymm7, ymm8, YMMWORD PTR [r8]
	mov rax, QWORD PTR [r9+248]
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm9, YMMWORD PTR [r8]
	vpaddq ymm7, ymm7, ymm15
	vpaddq ymm7, ymm7, ymm13
	vpaddq ymm7, ymm7, ymm14
	vpsrlq ymm12, ymm6, 52
	vmovq xmm12, xmm12
	vpaddq ymm7, ymm7, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm7, YMMWORD PTR [r10+256]
	vpbroadcastq ymm11, xmm12
	valignq ymm6, ymm16, ymm6, 1
	vpmadd52luq ymm0, ymm8, YMMWORD PTR [r8+64]
	vpmadd52huq ymm0, ymm8, YMMWORD PTR [r8+32]
	vpmadd52luq ymm0, ymm10, YMMWORD PTR [r10+64]
	vpmadd52huq ymm0, ymm10, YMMWORD PTR [r10+32]
	vpmadd52luq ymm1, ymm8, YMMWORD PTR [r8+96]
	vpmadd52huq ymm1, ymm8, YMMWORD PTR [r8+64]
	vpmadd52luq ymm1, ymm10, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm10, YMMWORD PTR [r10+64]
	vpmadd52luq ymm2, ymm8, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm8, YMMWORD PTR [r8+96]
	vpmadd52luq ymm2, ymm10, YMMWORD PTR [r10+128]
	vpmadd52huq ymm2, ymm10, YMMWORD PTR [r10+96]
	vpmadd52luq ymm3, ymm8, YMMWORD PTR [r8+160]
	vpmadd52huq ymm3, ymm8, YMMWORD PTR [r8+128]
	vpmadd52luq ymm3, ymm10, YMMWORD PTR [r10+160]
	vpmadd52huq ymm3, ymm10, YMMWORD PTR [r10+128]
	vpmadd52luq ymm4, ymm8, YMMWORD PTR [r8+192]
	vpmadd52huq ymm4, ymm8, YMMWORD PTR [r8+160]
	vpmadd52luq ymm4, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm4, ymm10, YMMWORD PTR [r10+160]
	vpmadd52luq ymm5, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm5, ymm8, YMMWORD PTR [r8+192]
	vpmadd52luq ymm5, ymm10, YMMWORD PTR [r10+224]
	vpmadd52huq ymm5, ymm10, YMMWORD PTR [r10+192]
	vpmadd52huq ymm6, ymm8, YMMWORD PTR [r8+224]
	vpmadd52huq ymm6, ymm10, YMMWORD PTR [r10+224]
	vpmadd52luq ymm7, ymm11, YMMWORD PTR [r10]
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm11, YMMWORD PTR [r10+32]
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm11, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm9, YMMWORD PTR [r8+32]
	vpmadd52huq ymm0, ymm9, YMMWORD PTR [r8]
	vpaddq ymm0, ymm0, ymm13
	vpaddq ymm0, ymm0, ymm14
	vpsrlq ymm12, ymm7, 52
	vmovq xmm12, xmm12
	vpaddq ymm0, ymm0, ymm12
	valignq ymm7, ymm16, ymm7, 1
	vpmadd52luq ymm1, ymm9, YMMWORD PTR [r8+64]
	vpmadd52huq ymm1, ymm9, YMMWORD PTR [r8+32]
	vpmadd52luq ymm1, ymm11, YMMWORD PTR [r10+64]
	vpmadd52huq ymm1, ymm11, YMMWORD PTR [r10+32]
	vpmadd52luq ymm2, ymm9, YMMWORD PTR [r8+96]
	vpmadd52huq ymm2, ymm9, YMMWORD PTR [r8+64]
	vpmadd52luq ymm2, ymm11, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm11, YMMWORD PTR [r10+64]
	vpmadd52luq ymm3, ymm9, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm9, YMMWORD PTR [r8+96]
	vpmadd52luq ymm3, ymm11, YMMWORD PTR [r10+128]
	vpmadd52huq ymm3, ymm11, YMMWORD PTR [r10+96]
	vpmadd52luq ymm4, ymm9, YMMWORD PTR [r8+160]
	vpmadd52huq ymm4, ymm9, YMMWORD PTR [r8+128]
	vpmadd52luq ymm4, ymm11, YMMWORD PTR [r10+160]
	vpmadd52huq ymm4, ymm11, YMMWORD PTR [r10+128]
	vpmadd52luq ymm5, ymm9, YMMWORD PTR [r8+192]
	vpmadd52huq ymm5, ymm9, YMMWORD PTR [r8+160]
	vpmadd52luq ymm5, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm5, ymm11, YMMWORD PTR [r10+160]
	vpmadd52luq ymm6, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm6, ymm9, YMMWORD PTR [r8+192]
	vpmadd52luq ymm6, ymm11, YMMWORD PTR [r10+224]
	vpmadd52huq ymm6, ymm11, YMMWORD PTR [r10+192]
	vpmadd52huq ymm7, ymm9, YMMWORD PTR [r8+224]
	vpmadd52huq ymm7, ymm11, YMMWORD PTR [r10+224]
	vmovdqu64 YMMWORD PTR [r11], ymm0
	vmovdqu64 YMMWORD PTR [r11+32], ymm1
	vmovdqu64 YMMWORD PTR [r11+64], ymm2
	vmovdqu64 YMMWORD PTR [r11+96], ymm3
	vmovdqu64 YMMWORD PTR [r11+128], ymm4
	vmovdqu64 YMMWORD PTR [r11+160], ymm5
	vmovdqu64 YMMWORD PTR [r11+192], ymm6
	vmovdqu64 YMMWORD PTR [r11+224], ymm7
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
	add rdx, QWORD PTR [r11+160]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+160], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+192]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+192], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+224]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+224], rax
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
	add rdx, QWORD PTR [r11+168]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+168], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+200]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+200], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+232]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+232], rax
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
	add rdx, QWORD PTR [r11+176]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+176], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+208]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+208], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+240]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+240], rax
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
	add rdx, QWORD PTR [r11+184]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+184], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+216]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+216], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+248]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+248], rax
	shr rdx, 52
	ret
	.cfi_endproc
	.p2align 6
