// The functions of `src/internal/vg_rsa_amm_core_ifma512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_amm_core_ifma512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	mov r10, rbx
	mov ecx, 3
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm2, ymm2, ymm2
	vpxorq ymm3, ymm3, ymm3
	vpxorq ymm4, ymm4, ymm4
	vpxorq ymm5, ymm5, ymm5
	vpxorq ymm6, ymm6, ymm6
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm8, ymm8, ymm8
	vpxorq ymm9, ymm9, ymm9
	vpxorq ymm10, ymm10, ymm10
	vpxorq ymm11, ymm11, ymm11
	vpxorq ymm12, ymm12, ymm12
	vpxorq ymm13, ymm13, ymm13
	vpxorq ymm14, ymm14, ymm14
	vpxorq ymm15, ymm15, ymm15
	vpxorq ymm16, ymm16, ymm16
20:
	mov rax, QWORD PTR [r9]
	vmovq xmm12, rax
	vpbroadcastq ymm12, xmm12
	mov rax, QWORD PTR [r9+4800]
	vmovq xmm13, rax
	vpbroadcastq ymm13, xmm13
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm6, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm7, ymm13, YMMWORD PTR [r8+4832]
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm0, YMMWORD PTR [r10+192]
	vpbroadcastq ymm14, xmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm6, YMMWORD PTR [r10+4992]
	vpbroadcastq ymm15, xmm17
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm0, ymm14, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm14, YMMWORD PTR [r10+32]
	vpmadd52huq ymm7, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r10+4832]
	vpsrlq ymm17, ymm0, 52
	vmovq xmm17, xmm17
	vpaddq ymm1, ymm1, ymm17
	valignq ymm0, ymm16, ymm0, 1
	vpsrlq ymm17, ymm6, 52
	vmovq xmm17, xmm17
	vpaddq ymm7, ymm7, ymm17
	valignq ymm6, ymm16, ymm6, 1
	vpmadd52huq ymm1, ymm14, YMMWORD PTR [r10]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm14, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm14, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm14, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm14, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm14, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm14, YMMWORD PTR [r10+96]
	vpmadd52luq ymm5, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm5, ymm12, YMMWORD PTR [r8+128]
	vpmadd52luq ymm5, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm5, ymm14, YMMWORD PTR [r10+128]
	vpmadd52luq ymm8, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52huq ymm8, ymm13, YMMWORD PTR [r8+4832]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r10+4832]
	vpmadd52luq ymm9, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52huq ymm9, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52luq ymm10, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52huq ymm10, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52luq ymm11, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm11, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r10+4960]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm0, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm6, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r10+4960]
	mov rax, QWORD PTR [r9+32]
	vmovq xmm12, rax
	vpbroadcastq ymm12, xmm12
	mov rax, QWORD PTR [r9+4832]
	vmovq xmm13, rax
	vpbroadcastq ymm13, xmm13
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm7, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm8, ymm13, YMMWORD PTR [r8+4832]
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm1, YMMWORD PTR [r10+192]
	vpbroadcastq ymm14, xmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm7, YMMWORD PTR [r10+4992]
	vpbroadcastq ymm15, xmm17
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm1, ymm14, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm14, YMMWORD PTR [r10+32]
	vpmadd52huq ymm8, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r10+4832]
	vpsrlq ymm17, ymm1, 52
	vmovq xmm17, xmm17
	vpaddq ymm2, ymm2, ymm17
	valignq ymm1, ymm16, ymm1, 1
	vpsrlq ymm17, ymm7, 52
	vmovq xmm17, xmm17
	vpaddq ymm8, ymm8, ymm17
	valignq ymm7, ymm16, ymm7, 1
	vpmadd52huq ymm2, ymm14, YMMWORD PTR [r10]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm14, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm14, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm14, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm14, YMMWORD PTR [r10+64]
	vpmadd52luq ymm5, ymm12, YMMWORD PTR [r8+128]
	vpmadd52huq ymm5, ymm12, YMMWORD PTR [r8+96]
	vpmadd52luq ymm5, ymm14, YMMWORD PTR [r10+128]
	vpmadd52huq ymm5, ymm14, YMMWORD PTR [r10+96]
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r8+128]
	vpmadd52luq ymm0, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm0, ymm14, YMMWORD PTR [r10+128]
	vpmadd52luq ymm9, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52huq ymm9, ymm13, YMMWORD PTR [r8+4832]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r10+4832]
	vpmadd52luq ymm10, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52huq ymm10, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52luq ymm11, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52huq ymm11, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52luq ymm6, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm6, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r10+4960]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm1, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm7, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r10+4960]
	mov rax, QWORD PTR [r9+64]
	vmovq xmm12, rax
	vpbroadcastq ymm12, xmm12
	mov rax, QWORD PTR [r9+4864]
	vmovq xmm13, rax
	vpbroadcastq ymm13, xmm13
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm8, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm9, ymm13, YMMWORD PTR [r8+4832]
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm2, YMMWORD PTR [r10+192]
	vpbroadcastq ymm14, xmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm8, YMMWORD PTR [r10+4992]
	vpbroadcastq ymm15, xmm17
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm2, ymm14, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm14, YMMWORD PTR [r10+32]
	vpmadd52huq ymm9, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r10+4832]
	vpsrlq ymm17, ymm2, 52
	vmovq xmm17, xmm17
	vpaddq ymm3, ymm3, ymm17
	valignq ymm2, ymm16, ymm2, 1
	vpsrlq ymm17, ymm8, 52
	vmovq xmm17, xmm17
	vpaddq ymm9, ymm9, ymm17
	valignq ymm8, ymm16, ymm8, 1
	vpmadd52huq ymm3, ymm14, YMMWORD PTR [r10]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm14, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm14, YMMWORD PTR [r10+32]
	vpmadd52luq ymm5, ymm12, YMMWORD PTR [r8+96]
	vpmadd52huq ymm5, ymm12, YMMWORD PTR [r8+64]
	vpmadd52luq ymm5, ymm14, YMMWORD PTR [r10+96]
	vpmadd52huq ymm5, ymm14, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm14, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm14, YMMWORD PTR [r10+96]
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r8+128]
	vpmadd52luq ymm1, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm1, ymm14, YMMWORD PTR [r10+128]
	vpmadd52luq ymm10, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52huq ymm10, ymm13, YMMWORD PTR [r8+4832]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r10+4832]
	vpmadd52luq ymm11, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52huq ymm11, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52luq ymm6, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52huq ymm6, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52luq ymm7, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm7, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r10+4960]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm2, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm8, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r10+4960]
	mov rax, QWORD PTR [r9+96]
	vmovq xmm12, rax
	vpbroadcastq ymm12, xmm12
	mov rax, QWORD PTR [r9+4896]
	vmovq xmm13, rax
	vpbroadcastq ymm13, xmm13
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm9, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm10, ymm13, YMMWORD PTR [r8+4832]
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm3, YMMWORD PTR [r10+192]
	vpbroadcastq ymm14, xmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm9, YMMWORD PTR [r10+4992]
	vpbroadcastq ymm15, xmm17
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm3, ymm14, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm14, YMMWORD PTR [r10+32]
	vpmadd52huq ymm10, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r10+4832]
	vpsrlq ymm17, ymm3, 52
	vmovq xmm17, xmm17
	vpaddq ymm4, ymm4, ymm17
	valignq ymm3, ymm16, ymm3, 1
	vpsrlq ymm17, ymm9, 52
	vmovq xmm17, xmm17
	vpaddq ymm10, ymm10, ymm17
	valignq ymm9, ymm16, ymm9, 1
	vpmadd52huq ymm4, ymm14, YMMWORD PTR [r10]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm5, ymm12, YMMWORD PTR [r8+64]
	vpmadd52huq ymm5, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm5, ymm14, YMMWORD PTR [r10+64]
	vpmadd52huq ymm5, ymm14, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm14, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm14, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm14, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm14, YMMWORD PTR [r10+96]
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r8+128]
	vpmadd52luq ymm2, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm2, ymm14, YMMWORD PTR [r10+128]
	vpmadd52luq ymm11, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52huq ymm11, ymm13, YMMWORD PTR [r8+4832]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r10+4832]
	vpmadd52luq ymm6, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52huq ymm6, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52luq ymm7, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52huq ymm7, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52luq ymm8, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm8, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r10+4960]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm3, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm9, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r10+4960]
	mov rax, QWORD PTR [r9+128]
	vmovq xmm12, rax
	vpbroadcastq ymm12, xmm12
	mov rax, QWORD PTR [r9+4928]
	vmovq xmm13, rax
	vpbroadcastq ymm13, xmm13
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm5, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm10, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm11, ymm13, YMMWORD PTR [r8+4832]
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm4, YMMWORD PTR [r10+192]
	vpbroadcastq ymm14, xmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm10, YMMWORD PTR [r10+4992]
	vpbroadcastq ymm15, xmm17
	vpmadd52huq ymm5, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm4, ymm14, YMMWORD PTR [r10]
	vpmadd52luq ymm5, ymm14, YMMWORD PTR [r10+32]
	vpmadd52huq ymm11, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r10+4832]
	vpsrlq ymm17, ymm4, 52
	vmovq xmm17, xmm17
	vpaddq ymm5, ymm5, ymm17
	valignq ymm4, ymm16, ymm4, 1
	vpsrlq ymm17, ymm10, 52
	vmovq xmm17, xmm17
	vpaddq ymm11, ymm11, ymm17
	valignq ymm10, ymm16, ymm10, 1
	vpmadd52huq ymm5, ymm14, YMMWORD PTR [r10]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r8+64]
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm0, ymm14, YMMWORD PTR [r10+64]
	vpmadd52huq ymm0, ymm14, YMMWORD PTR [r10+32]
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r8+96]
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r8+64]
	vpmadd52luq ymm1, ymm14, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm14, YMMWORD PTR [r10+64]
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r8+96]
	vpmadd52luq ymm2, ymm14, YMMWORD PTR [r10+128]
	vpmadd52huq ymm2, ymm14, YMMWORD PTR [r10+96]
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r8+128]
	vpmadd52luq ymm3, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm3, ymm14, YMMWORD PTR [r10+128]
	vpmadd52luq ymm6, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52huq ymm6, ymm13, YMMWORD PTR [r8+4832]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r10+4832]
	vpmadd52luq ymm7, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52huq ymm7, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52luq ymm8, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52huq ymm8, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52luq ymm9, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm9, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r10+4960]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm4, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm10, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r10+4960]
	mov rax, QWORD PTR [r9+160]
	vmovq xmm12, rax
	vpbroadcastq ymm12, xmm12
	mov rax, QWORD PTR [r9+4960]
	vmovq xmm13, rax
	vpbroadcastq ymm13, xmm13
	vpmadd52luq ymm5, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm11, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm6, ymm13, YMMWORD PTR [r8+4832]
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm5, YMMWORD PTR [r10+192]
	vpbroadcastq ymm14, xmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm11, YMMWORD PTR [r10+4992]
	vpbroadcastq ymm15, xmm17
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm5, ymm14, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm14, YMMWORD PTR [r10+32]
	vpmadd52huq ymm6, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r10+4832]
	vpsrlq ymm17, ymm5, 52
	vmovq xmm17, xmm17
	vpaddq ymm0, ymm0, ymm17
	valignq ymm5, ymm16, ymm5, 1
	vpsrlq ymm17, ymm11, 52
	vmovq xmm17, xmm17
	vpaddq ymm6, ymm6, ymm17
	valignq ymm11, ymm16, ymm11, 1
	vpmadd52huq ymm0, ymm14, YMMWORD PTR [r10]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r8+64]
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm1, ymm14, YMMWORD PTR [r10+64]
	vpmadd52huq ymm1, ymm14, YMMWORD PTR [r10+32]
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r8+96]
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r8+64]
	vpmadd52luq ymm2, ymm14, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm14, YMMWORD PTR [r10+64]
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r8+96]
	vpmadd52luq ymm3, ymm14, YMMWORD PTR [r10+128]
	vpmadd52huq ymm3, ymm14, YMMWORD PTR [r10+96]
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r8+128]
	vpmadd52luq ymm4, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm4, ymm14, YMMWORD PTR [r10+128]
	vpmadd52luq ymm7, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52huq ymm7, ymm13, YMMWORD PTR [r8+4832]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r10+4832]
	vpmadd52luq ymm8, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52huq ymm8, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52luq ymm9, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52huq ymm9, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52luq ymm10, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm10, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r10+4960]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm5, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm5, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm11, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r10+4960]
	add r9, 8
	sub rcx, 1
	jne 20b
	mov rax, QWORD PTR [r9]
	vmovq xmm12, rax
	vpbroadcastq ymm12, xmm12
	mov rax, QWORD PTR [r9+4800]
	vmovq xmm13, rax
	vpbroadcastq ymm13, xmm13
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm6, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm7, ymm13, YMMWORD PTR [r8+4832]
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm0, YMMWORD PTR [r10+192]
	vpbroadcastq ymm14, xmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm6, YMMWORD PTR [r10+4992]
	vpbroadcastq ymm15, xmm17
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm0, ymm14, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm14, YMMWORD PTR [r10+32]
	vpmadd52huq ymm7, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r10+4832]
	vpsrlq ymm17, ymm0, 52
	vmovq xmm17, xmm17
	vpaddq ymm1, ymm1, ymm17
	valignq ymm0, ymm16, ymm0, 1
	vpsrlq ymm17, ymm6, 52
	vmovq xmm17, xmm17
	vpaddq ymm7, ymm7, ymm17
	valignq ymm6, ymm16, ymm6, 1
	vpmadd52huq ymm1, ymm14, YMMWORD PTR [r10]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm14, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm14, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm14, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm14, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm14, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm14, YMMWORD PTR [r10+96]
	vpmadd52luq ymm5, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm5, ymm12, YMMWORD PTR [r8+128]
	vpmadd52luq ymm5, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm5, ymm14, YMMWORD PTR [r10+128]
	vpmadd52luq ymm8, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52huq ymm8, ymm13, YMMWORD PTR [r8+4832]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r10+4832]
	vpmadd52luq ymm9, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52huq ymm9, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52luq ymm10, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52huq ymm10, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52luq ymm11, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm11, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r10+4960]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm0, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm6, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r10+4960]
	mov rax, QWORD PTR [r9+32]
	vmovq xmm12, rax
	vpbroadcastq ymm12, xmm12
	mov rax, QWORD PTR [r9+4832]
	vmovq xmm13, rax
	vpbroadcastq ymm13, xmm13
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm7, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm8, ymm13, YMMWORD PTR [r8+4832]
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm1, YMMWORD PTR [r10+192]
	vpbroadcastq ymm14, xmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm7, YMMWORD PTR [r10+4992]
	vpbroadcastq ymm15, xmm17
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm1, ymm14, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm14, YMMWORD PTR [r10+32]
	vpmadd52huq ymm8, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r10+4832]
	vpsrlq ymm17, ymm1, 52
	vmovq xmm17, xmm17
	vpaddq ymm2, ymm2, ymm17
	valignq ymm1, ymm16, ymm1, 1
	vpsrlq ymm17, ymm7, 52
	vmovq xmm17, xmm17
	vpaddq ymm8, ymm8, ymm17
	valignq ymm7, ymm16, ymm7, 1
	vpmadd52huq ymm2, ymm14, YMMWORD PTR [r10]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm14, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm14, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm14, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm14, YMMWORD PTR [r10+64]
	vpmadd52luq ymm5, ymm12, YMMWORD PTR [r8+128]
	vpmadd52huq ymm5, ymm12, YMMWORD PTR [r8+96]
	vpmadd52luq ymm5, ymm14, YMMWORD PTR [r10+128]
	vpmadd52huq ymm5, ymm14, YMMWORD PTR [r10+96]
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r8+128]
	vpmadd52luq ymm0, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm0, ymm14, YMMWORD PTR [r10+128]
	vpmadd52luq ymm9, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52huq ymm9, ymm13, YMMWORD PTR [r8+4832]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r10+4832]
	vpmadd52luq ymm10, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52huq ymm10, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52luq ymm11, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52huq ymm11, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52luq ymm6, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm6, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r10+4960]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm1, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm7, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r10+4960]
	mov rax, QWORD PTR [r9+64]
	vmovq xmm12, rax
	vpbroadcastq ymm12, xmm12
	mov rax, QWORD PTR [r9+4864]
	vmovq xmm13, rax
	vpbroadcastq ymm13, xmm13
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm8, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm9, ymm13, YMMWORD PTR [r8+4832]
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm2, YMMWORD PTR [r10+192]
	vpbroadcastq ymm14, xmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm8, YMMWORD PTR [r10+4992]
	vpbroadcastq ymm15, xmm17
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm2, ymm14, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm14, YMMWORD PTR [r10+32]
	vpmadd52huq ymm9, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r10+4832]
	vpsrlq ymm17, ymm2, 52
	vmovq xmm17, xmm17
	vpaddq ymm3, ymm3, ymm17
	valignq ymm2, ymm16, ymm2, 1
	vpsrlq ymm17, ymm8, 52
	vmovq xmm17, xmm17
	vpaddq ymm9, ymm9, ymm17
	valignq ymm8, ymm16, ymm8, 1
	vpmadd52huq ymm3, ymm14, YMMWORD PTR [r10]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm14, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm14, YMMWORD PTR [r10+32]
	vpmadd52luq ymm5, ymm12, YMMWORD PTR [r8+96]
	vpmadd52huq ymm5, ymm12, YMMWORD PTR [r8+64]
	vpmadd52luq ymm5, ymm14, YMMWORD PTR [r10+96]
	vpmadd52huq ymm5, ymm14, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm14, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm14, YMMWORD PTR [r10+96]
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r8+128]
	vpmadd52luq ymm1, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm1, ymm14, YMMWORD PTR [r10+128]
	vpmadd52luq ymm10, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52huq ymm10, ymm13, YMMWORD PTR [r8+4832]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r10+4832]
	vpmadd52luq ymm11, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52huq ymm11, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52luq ymm6, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52huq ymm6, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52luq ymm7, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm7, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r10+4960]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm2, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm8, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r10+4960]
	mov rax, QWORD PTR [r9+96]
	vmovq xmm12, rax
	vpbroadcastq ymm12, xmm12
	mov rax, QWORD PTR [r9+4896]
	vmovq xmm13, rax
	vpbroadcastq ymm13, xmm13
	vpmadd52luq ymm3, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm4, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm9, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm10, ymm13, YMMWORD PTR [r8+4832]
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm3, YMMWORD PTR [r10+192]
	vpbroadcastq ymm14, xmm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm9, YMMWORD PTR [r10+4992]
	vpbroadcastq ymm15, xmm17
	vpmadd52huq ymm4, ymm12, YMMWORD PTR [r8]
	vpmadd52luq ymm3, ymm14, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm14, YMMWORD PTR [r10+32]
	vpmadd52huq ymm10, ymm13, YMMWORD PTR [r8+4800]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r10+4832]
	vpsrlq ymm17, ymm3, 52
	vmovq xmm17, xmm17
	vpaddq ymm4, ymm4, ymm17
	valignq ymm3, ymm16, ymm3, 1
	vpsrlq ymm17, ymm9, 52
	vmovq xmm17, xmm17
	vpaddq ymm10, ymm10, ymm17
	valignq ymm9, ymm16, ymm9, 1
	vpmadd52huq ymm4, ymm14, YMMWORD PTR [r10]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r10+4800]
	vpmadd52luq ymm5, ymm12, YMMWORD PTR [r8+64]
	vpmadd52huq ymm5, ymm12, YMMWORD PTR [r8+32]
	vpmadd52luq ymm5, ymm14, YMMWORD PTR [r10+64]
	vpmadd52huq ymm5, ymm14, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm12, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm12, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm14, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm14, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm12, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm12, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm14, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm14, YMMWORD PTR [r10+96]
	vpmadd52luq ymm2, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm2, ymm12, YMMWORD PTR [r8+128]
	vpmadd52luq ymm2, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm2, ymm14, YMMWORD PTR [r10+128]
	vpmadd52luq ymm11, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52huq ymm11, ymm13, YMMWORD PTR [r8+4832]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r10+4832]
	vpmadd52luq ymm6, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52huq ymm6, ymm13, YMMWORD PTR [r8+4864]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r10+4864]
	vpmadd52luq ymm7, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52huq ymm7, ymm13, YMMWORD PTR [r8+4896]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r10+4896]
	vpmadd52luq ymm8, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm8, ymm13, YMMWORD PTR [r8+4928]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r10+4960]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r10+4928]
	vpmadd52huq ymm3, ymm12, YMMWORD PTR [r8+160]
	vpmadd52huq ymm3, ymm14, YMMWORD PTR [r10+160]
	vpmadd52huq ymm9, ymm13, YMMWORD PTR [r8+4960]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r10+4960]
	vmovdqu64 YMMWORD PTR [r11], ymm4
	vmovdqu64 YMMWORD PTR [r11+32], ymm5
	vmovdqu64 YMMWORD PTR [r11+64], ymm0
	vmovdqu64 YMMWORD PTR [r11+96], ymm1
	vmovdqu64 YMMWORD PTR [r11+128], ymm2
	vmovdqu64 YMMWORD PTR [r11+160], ymm3
	vmovdqu64 YMMWORD PTR [r11+4800], ymm10
	vmovdqu64 YMMWORD PTR [r11+4832], ymm11
	vmovdqu64 YMMWORD PTR [r11+4864], ymm6
	vmovdqu64 YMMWORD PTR [r11+4896], ymm7
	vmovdqu64 YMMWORD PTR [r11+4928], ymm8
	vmovdqu64 YMMWORD PTR [r11+4960], ymm9
	movabs r12, 4503599627370495
	mov edx, 0
	mov esi, 0
	add rdx, QWORD PTR [r11]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4800]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4800], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+32]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+32], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4832]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4832], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+64]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+64], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4864]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4864], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+96]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+96], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4896]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4896], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+128]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+128], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4928]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4928], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+160]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+160], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4960]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4960], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+8]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+8], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4808]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4808], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+40]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+40], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4840]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4840], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+72]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+72], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4872]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4872], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+104]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+104], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4904]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4904], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+136]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+136], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4936]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4936], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+168]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+168], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4968]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4968], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+16]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+16], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4816]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4816], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+48]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+48], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4848]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4848], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+80]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+80], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4880]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4880], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+112]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+112], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4912]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4912], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+144]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+144], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4944]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4944], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+176]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+176], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4976]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4976], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+24]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+24], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4824]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4824], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+56]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+56], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4856]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4856], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+88]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+88], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4888]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4888], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+120]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+120], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4920]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4920], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+152]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+152], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4952]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4952], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+184]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+184], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+4984]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+4984], rcx
	shr rsi, 52
	ret
	.cfi_endproc
	.p2align 6
