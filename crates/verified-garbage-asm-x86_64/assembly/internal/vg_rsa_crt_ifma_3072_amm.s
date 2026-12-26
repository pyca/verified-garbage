// The functions of `src/internal/vg_rsa_crt_ifma_3072_amm.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_crt_ifma_3072_amm:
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
	vpxorq ymm17, ymm17, ymm17
	vpxorq ymm18, ymm18, ymm18
	vpxorq ymm19, ymm19, ymm19
	vpxorq ymm20, ymm20, ymm20
20:
	mov rax, QWORD PTR [r9]
	vmovq xmm16, rax
	vpbroadcastq ymm16, xmm16
	mov rax, QWORD PTR [r9+10336]
	vmovq xmm17, rax
	vpbroadcastq ymm17, xmm17
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm8, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm9, ymm17, YMMWORD PTR [r8+10368]
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm0, YMMWORD PTR [r10+256]
	vpbroadcastq ymm18, xmm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm8, YMMWORD PTR [r10+10592]
	vpbroadcastq ymm19, xmm21
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm0, ymm18, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm18, YMMWORD PTR [r10+32]
	vpmadd52huq ymm9, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r10+10368]
	vpsrlq ymm21, ymm0, 52
	vmovq xmm21, xmm21
	vpaddq ymm1, ymm1, ymm21
	valignq ymm0, ymm20, ymm0, 1
	vpsrlq ymm21, ymm8, 52
	vmovq xmm21, xmm21
	vpaddq ymm9, ymm9, ymm21
	valignq ymm8, ymm20, ymm8, 1
	vpmadd52huq ymm1, ymm18, YMMWORD PTR [r10]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm18, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm18, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm18, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm18, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm18, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm18, YMMWORD PTR [r10+96]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r8+160]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r8+128]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r10+160]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r10+128]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r8+192]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r8+160]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r10+192]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r10+160]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r8+192]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r10+192]
	vpmadd52luq ymm10, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52huq ymm10, ymm17, YMMWORD PTR [r8+10368]
	vpmadd52luq ymm10, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52huq ymm10, ymm19, YMMWORD PTR [r10+10368]
	vpmadd52luq ymm11, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52huq ymm11, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52luq ymm11, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52huq ymm11, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52luq ymm12, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52huq ymm12, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52luq ymm12, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52huq ymm12, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52luq ymm13, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52huq ymm13, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52luq ymm13, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52huq ymm13, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52luq ymm14, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52huq ymm14, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52luq ymm14, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm14, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52luq ymm15, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm15, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52luq ymm15, ymm19, YMMWORD PTR [r10+10560]
	vpmadd52huq ymm15, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm0, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm8, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r10+10560]
	mov rax, QWORD PTR [r9+32]
	vmovq xmm16, rax
	vpbroadcastq ymm16, xmm16
	mov rax, QWORD PTR [r9+10368]
	vmovq xmm17, rax
	vpbroadcastq ymm17, xmm17
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm9, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm10, ymm17, YMMWORD PTR [r8+10368]
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm1, YMMWORD PTR [r10+256]
	vpbroadcastq ymm18, xmm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm9, YMMWORD PTR [r10+10592]
	vpbroadcastq ymm19, xmm21
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm1, ymm18, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm18, YMMWORD PTR [r10+32]
	vpmadd52huq ymm10, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm10, ymm19, YMMWORD PTR [r10+10368]
	vpsrlq ymm21, ymm1, 52
	vmovq xmm21, xmm21
	vpaddq ymm2, ymm2, ymm21
	valignq ymm1, ymm20, ymm1, 1
	vpsrlq ymm21, ymm9, 52
	vmovq xmm21, xmm21
	vpaddq ymm10, ymm10, ymm21
	valignq ymm9, ymm20, ymm9, 1
	vpmadd52huq ymm2, ymm18, YMMWORD PTR [r10]
	vpmadd52huq ymm10, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm18, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm18, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm18, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm18, YMMWORD PTR [r10+64]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r8+128]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r8+96]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r10+128]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r10+96]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r8+160]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r8+128]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r10+160]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r10+128]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r8+192]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r8+160]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r10+192]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r10+160]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r8+192]
	vpmadd52luq ymm0, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm0, ymm18, YMMWORD PTR [r10+192]
	vpmadd52luq ymm11, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52huq ymm11, ymm17, YMMWORD PTR [r8+10368]
	vpmadd52luq ymm11, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52huq ymm11, ymm19, YMMWORD PTR [r10+10368]
	vpmadd52luq ymm12, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52huq ymm12, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52luq ymm12, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52huq ymm12, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52luq ymm13, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52huq ymm13, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52luq ymm13, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52huq ymm13, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52luq ymm14, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52huq ymm14, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52luq ymm14, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52huq ymm14, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52luq ymm15, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52huq ymm15, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52luq ymm15, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm15, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52luq ymm8, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm8, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r10+10560]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm1, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm9, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r10+10560]
	mov rax, QWORD PTR [r9+64]
	vmovq xmm16, rax
	vpbroadcastq ymm16, xmm16
	mov rax, QWORD PTR [r9+10400]
	vmovq xmm17, rax
	vpbroadcastq ymm17, xmm17
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm10, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm11, ymm17, YMMWORD PTR [r8+10368]
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm2, YMMWORD PTR [r10+256]
	vpbroadcastq ymm18, xmm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm10, YMMWORD PTR [r10+10592]
	vpbroadcastq ymm19, xmm21
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm2, ymm18, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm18, YMMWORD PTR [r10+32]
	vpmadd52huq ymm11, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm10, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm11, ymm19, YMMWORD PTR [r10+10368]
	vpsrlq ymm21, ymm2, 52
	vmovq xmm21, xmm21
	vpaddq ymm3, ymm3, ymm21
	valignq ymm2, ymm20, ymm2, 1
	vpsrlq ymm21, ymm10, 52
	vmovq xmm21, xmm21
	vpaddq ymm11, ymm11, ymm21
	valignq ymm10, ymm20, ymm10, 1
	vpmadd52huq ymm3, ymm18, YMMWORD PTR [r10]
	vpmadd52huq ymm11, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm18, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm18, YMMWORD PTR [r10+32]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r8+96]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r8+64]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r10+96]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r10+64]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r8+128]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r8+96]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r10+128]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r10+96]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r8+160]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r8+128]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r10+160]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r10+128]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r8+192]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r8+160]
	vpmadd52luq ymm0, ymm18, YMMWORD PTR [r10+192]
	vpmadd52huq ymm0, ymm18, YMMWORD PTR [r10+160]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r8+192]
	vpmadd52luq ymm1, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm1, ymm18, YMMWORD PTR [r10+192]
	vpmadd52luq ymm12, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52huq ymm12, ymm17, YMMWORD PTR [r8+10368]
	vpmadd52luq ymm12, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52huq ymm12, ymm19, YMMWORD PTR [r10+10368]
	vpmadd52luq ymm13, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52huq ymm13, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52luq ymm13, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52huq ymm13, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52luq ymm14, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52huq ymm14, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52luq ymm14, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52huq ymm14, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52luq ymm15, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52huq ymm15, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52luq ymm15, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52huq ymm15, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52luq ymm8, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52huq ymm8, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52luq ymm9, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm9, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r10+10560]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm2, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm10, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm10, ymm19, YMMWORD PTR [r10+10560]
	mov rax, QWORD PTR [r9+96]
	vmovq xmm16, rax
	vpbroadcastq ymm16, xmm16
	mov rax, QWORD PTR [r9+10432]
	vmovq xmm17, rax
	vpbroadcastq ymm17, xmm17
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm11, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm12, ymm17, YMMWORD PTR [r8+10368]
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm3, YMMWORD PTR [r10+256]
	vpbroadcastq ymm18, xmm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm11, YMMWORD PTR [r10+10592]
	vpbroadcastq ymm19, xmm21
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm3, ymm18, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm18, YMMWORD PTR [r10+32]
	vpmadd52huq ymm12, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm11, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm12, ymm19, YMMWORD PTR [r10+10368]
	vpsrlq ymm21, ymm3, 52
	vmovq xmm21, xmm21
	vpaddq ymm4, ymm4, ymm21
	valignq ymm3, ymm20, ymm3, 1
	vpsrlq ymm21, ymm11, 52
	vmovq xmm21, xmm21
	vpaddq ymm12, ymm12, ymm21
	valignq ymm11, ymm20, ymm11, 1
	vpmadd52huq ymm4, ymm18, YMMWORD PTR [r10]
	vpmadd52huq ymm12, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r8+64]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r10+64]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r10+32]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r8+96]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r8+64]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r10+96]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r10+64]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r8+128]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r8+96]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r10+128]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r10+96]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r8+160]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r8+128]
	vpmadd52luq ymm0, ymm18, YMMWORD PTR [r10+160]
	vpmadd52huq ymm0, ymm18, YMMWORD PTR [r10+128]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r8+192]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r8+160]
	vpmadd52luq ymm1, ymm18, YMMWORD PTR [r10+192]
	vpmadd52huq ymm1, ymm18, YMMWORD PTR [r10+160]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r8+192]
	vpmadd52luq ymm2, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm2, ymm18, YMMWORD PTR [r10+192]
	vpmadd52luq ymm13, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52huq ymm13, ymm17, YMMWORD PTR [r8+10368]
	vpmadd52luq ymm13, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52huq ymm13, ymm19, YMMWORD PTR [r10+10368]
	vpmadd52luq ymm14, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52huq ymm14, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52luq ymm14, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52huq ymm14, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52luq ymm15, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52huq ymm15, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52luq ymm15, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52huq ymm15, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52luq ymm8, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52huq ymm8, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52luq ymm9, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52huq ymm9, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52luq ymm10, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm10, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52luq ymm10, ymm19, YMMWORD PTR [r10+10560]
	vpmadd52huq ymm10, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm3, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm11, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm11, ymm19, YMMWORD PTR [r10+10560]
	mov rax, QWORD PTR [r9+128]
	vmovq xmm16, rax
	vpbroadcastq ymm16, xmm16
	mov rax, QWORD PTR [r9+10464]
	vmovq xmm17, rax
	vpbroadcastq ymm17, xmm17
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm12, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm13, ymm17, YMMWORD PTR [r8+10368]
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm4, YMMWORD PTR [r10+256]
	vpbroadcastq ymm18, xmm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm12, YMMWORD PTR [r10+10592]
	vpbroadcastq ymm19, xmm21
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm4, ymm18, YMMWORD PTR [r10]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r10+32]
	vpmadd52huq ymm13, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm12, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm13, ymm19, YMMWORD PTR [r10+10368]
	vpsrlq ymm21, ymm4, 52
	vmovq xmm21, xmm21
	vpaddq ymm5, ymm5, ymm21
	valignq ymm4, ymm20, ymm4, 1
	vpsrlq ymm21, ymm12, 52
	vmovq xmm21, xmm21
	vpaddq ymm13, ymm13, ymm21
	valignq ymm12, ymm20, ymm12, 1
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r10]
	vpmadd52huq ymm13, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r8+64]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r10+64]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r10+32]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r8+96]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r8+64]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r10+96]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm18, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm18, YMMWORD PTR [r10+96]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r8+160]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r8+128]
	vpmadd52luq ymm1, ymm18, YMMWORD PTR [r10+160]
	vpmadd52huq ymm1, ymm18, YMMWORD PTR [r10+128]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r8+192]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r8+160]
	vpmadd52luq ymm2, ymm18, YMMWORD PTR [r10+192]
	vpmadd52huq ymm2, ymm18, YMMWORD PTR [r10+160]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r8+192]
	vpmadd52luq ymm3, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm3, ymm18, YMMWORD PTR [r10+192]
	vpmadd52luq ymm14, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52huq ymm14, ymm17, YMMWORD PTR [r8+10368]
	vpmadd52luq ymm14, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52huq ymm14, ymm19, YMMWORD PTR [r10+10368]
	vpmadd52luq ymm15, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52huq ymm15, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52luq ymm15, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52huq ymm15, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52luq ymm8, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52huq ymm8, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52luq ymm9, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52huq ymm9, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52luq ymm10, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52huq ymm10, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52luq ymm10, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm10, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52luq ymm11, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm11, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52luq ymm11, ymm19, YMMWORD PTR [r10+10560]
	vpmadd52huq ymm11, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm4, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm12, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm12, ymm19, YMMWORD PTR [r10+10560]
	mov rax, QWORD PTR [r9+160]
	vmovq xmm16, rax
	vpbroadcastq ymm16, xmm16
	mov rax, QWORD PTR [r9+10496]
	vmovq xmm17, rax
	vpbroadcastq ymm17, xmm17
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm13, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm14, ymm17, YMMWORD PTR [r8+10368]
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm5, YMMWORD PTR [r10+256]
	vpbroadcastq ymm18, xmm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm13, YMMWORD PTR [r10+10592]
	vpbroadcastq ymm19, xmm21
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r10]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r10+32]
	vpmadd52huq ymm14, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm13, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm14, ymm19, YMMWORD PTR [r10+10368]
	vpsrlq ymm21, ymm5, 52
	vmovq xmm21, xmm21
	vpaddq ymm6, ymm6, ymm21
	valignq ymm5, ymm20, ymm5, 1
	vpsrlq ymm21, ymm13, 52
	vmovq xmm21, xmm21
	vpaddq ymm14, ymm14, ymm21
	valignq ymm13, ymm20, ymm13, 1
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r10]
	vpmadd52huq ymm14, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r8+64]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r10+64]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm18, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm18, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm18, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm18, YMMWORD PTR [r10+96]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r8+160]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r8+128]
	vpmadd52luq ymm2, ymm18, YMMWORD PTR [r10+160]
	vpmadd52huq ymm2, ymm18, YMMWORD PTR [r10+128]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r8+192]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r8+160]
	vpmadd52luq ymm3, ymm18, YMMWORD PTR [r10+192]
	vpmadd52huq ymm3, ymm18, YMMWORD PTR [r10+160]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r8+192]
	vpmadd52luq ymm4, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm4, ymm18, YMMWORD PTR [r10+192]
	vpmadd52luq ymm15, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52huq ymm15, ymm17, YMMWORD PTR [r8+10368]
	vpmadd52luq ymm15, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52huq ymm15, ymm19, YMMWORD PTR [r10+10368]
	vpmadd52luq ymm8, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52huq ymm8, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52luq ymm9, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52huq ymm9, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52luq ymm10, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52huq ymm10, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52luq ymm10, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52huq ymm10, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52luq ymm11, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52huq ymm11, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52luq ymm11, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm11, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52luq ymm12, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm12, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52luq ymm12, ymm19, YMMWORD PTR [r10+10560]
	vpmadd52huq ymm12, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm13, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm13, ymm19, YMMWORD PTR [r10+10560]
	mov rax, QWORD PTR [r9+192]
	vmovq xmm16, rax
	vpbroadcastq ymm16, xmm16
	mov rax, QWORD PTR [r9+10528]
	vmovq xmm17, rax
	vpbroadcastq ymm17, xmm17
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm14, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm15, ymm17, YMMWORD PTR [r8+10368]
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm6, YMMWORD PTR [r10+256]
	vpbroadcastq ymm18, xmm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm14, YMMWORD PTR [r10+10592]
	vpbroadcastq ymm19, xmm21
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r10]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r10+32]
	vpmadd52huq ymm15, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm14, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm15, ymm19, YMMWORD PTR [r10+10368]
	vpsrlq ymm21, ymm6, 52
	vmovq xmm21, xmm21
	vpaddq ymm7, ymm7, ymm21
	valignq ymm6, ymm20, ymm6, 1
	vpsrlq ymm21, ymm14, 52
	vmovq xmm21, xmm21
	vpaddq ymm15, ymm15, ymm21
	valignq ymm14, ymm20, ymm14, 1
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r10]
	vpmadd52huq ymm15, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r8+64]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm0, ymm18, YMMWORD PTR [r10+64]
	vpmadd52huq ymm0, ymm18, YMMWORD PTR [r10+32]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r8+96]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r8+64]
	vpmadd52luq ymm1, ymm18, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm18, YMMWORD PTR [r10+64]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r8+96]
	vpmadd52luq ymm2, ymm18, YMMWORD PTR [r10+128]
	vpmadd52huq ymm2, ymm18, YMMWORD PTR [r10+96]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r8+160]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r8+128]
	vpmadd52luq ymm3, ymm18, YMMWORD PTR [r10+160]
	vpmadd52huq ymm3, ymm18, YMMWORD PTR [r10+128]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r8+192]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r8+160]
	vpmadd52luq ymm4, ymm18, YMMWORD PTR [r10+192]
	vpmadd52huq ymm4, ymm18, YMMWORD PTR [r10+160]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r8+192]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r10+192]
	vpmadd52luq ymm8, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52huq ymm8, ymm17, YMMWORD PTR [r8+10368]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r10+10368]
	vpmadd52luq ymm9, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52huq ymm9, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52luq ymm10, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52huq ymm10, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52luq ymm10, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52huq ymm10, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52luq ymm11, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52huq ymm11, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52luq ymm11, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52huq ymm11, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52luq ymm12, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52huq ymm12, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52luq ymm12, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm12, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52luq ymm13, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm13, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52luq ymm13, ymm19, YMMWORD PTR [r10+10560]
	vpmadd52huq ymm13, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm14, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm14, ymm19, YMMWORD PTR [r10+10560]
	mov rax, QWORD PTR [r9+224]
	vmovq xmm16, rax
	vpbroadcastq ymm16, xmm16
	mov rax, QWORD PTR [r9+10560]
	vmovq xmm17, rax
	vpbroadcastq ymm17, xmm17
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm15, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm8, ymm17, YMMWORD PTR [r8+10368]
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm7, YMMWORD PTR [r10+256]
	vpbroadcastq ymm18, xmm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm15, YMMWORD PTR [r10+10592]
	vpbroadcastq ymm19, xmm21
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm18, YMMWORD PTR [r10+32]
	vpmadd52huq ymm8, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm15, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r10+10368]
	vpsrlq ymm21, ymm7, 52
	vmovq xmm21, xmm21
	vpaddq ymm0, ymm0, ymm21
	valignq ymm7, ymm20, ymm7, 1
	vpsrlq ymm21, ymm15, 52
	vmovq xmm21, xmm21
	vpaddq ymm8, ymm8, ymm21
	valignq ymm15, ymm20, ymm15, 1
	vpmadd52huq ymm0, ymm18, YMMWORD PTR [r10]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r8+64]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm1, ymm18, YMMWORD PTR [r10+64]
	vpmadd52huq ymm1, ymm18, YMMWORD PTR [r10+32]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r8+96]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r8+64]
	vpmadd52luq ymm2, ymm18, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm18, YMMWORD PTR [r10+64]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r8+96]
	vpmadd52luq ymm3, ymm18, YMMWORD PTR [r10+128]
	vpmadd52huq ymm3, ymm18, YMMWORD PTR [r10+96]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r8+160]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r8+128]
	vpmadd52luq ymm4, ymm18, YMMWORD PTR [r10+160]
	vpmadd52huq ymm4, ymm18, YMMWORD PTR [r10+128]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r8+192]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r8+160]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r10+192]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r10+160]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r8+192]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r10+192]
	vpmadd52luq ymm9, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52huq ymm9, ymm17, YMMWORD PTR [r8+10368]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r10+10368]
	vpmadd52luq ymm10, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52huq ymm10, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52luq ymm10, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52huq ymm10, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52luq ymm11, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52huq ymm11, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52luq ymm11, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52huq ymm11, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52luq ymm12, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52huq ymm12, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52luq ymm12, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52huq ymm12, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52luq ymm13, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52huq ymm13, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52luq ymm13, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm13, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52luq ymm14, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm14, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52luq ymm14, ymm19, YMMWORD PTR [r10+10560]
	vpmadd52huq ymm14, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm15, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm15, ymm19, YMMWORD PTR [r10+10560]
	add r9, 8
	sub rcx, 1
	jne 20b
	mov rax, QWORD PTR [r9]
	vmovq xmm16, rax
	vpbroadcastq ymm16, xmm16
	mov rax, QWORD PTR [r9+10336]
	vmovq xmm17, rax
	vpbroadcastq ymm17, xmm17
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm8, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm9, ymm17, YMMWORD PTR [r8+10368]
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm0, YMMWORD PTR [r10+256]
	vpbroadcastq ymm18, xmm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm8, YMMWORD PTR [r10+10592]
	vpbroadcastq ymm19, xmm21
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm0, ymm18, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm18, YMMWORD PTR [r10+32]
	vpmadd52huq ymm9, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r10+10368]
	vpsrlq ymm21, ymm0, 52
	vmovq xmm21, xmm21
	vpaddq ymm1, ymm1, ymm21
	valignq ymm0, ymm20, ymm0, 1
	vpsrlq ymm21, ymm8, 52
	vmovq xmm21, xmm21
	vpaddq ymm9, ymm9, ymm21
	valignq ymm8, ymm20, ymm8, 1
	vpmadd52huq ymm1, ymm18, YMMWORD PTR [r10]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm18, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm18, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm18, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm18, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm18, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm18, YMMWORD PTR [r10+96]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r8+160]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r8+128]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r10+160]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r10+128]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r8+192]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r8+160]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r10+192]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r10+160]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r8+192]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r10+192]
	vpmadd52luq ymm10, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52huq ymm10, ymm17, YMMWORD PTR [r8+10368]
	vpmadd52luq ymm10, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52huq ymm10, ymm19, YMMWORD PTR [r10+10368]
	vpmadd52luq ymm11, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52huq ymm11, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52luq ymm11, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52huq ymm11, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52luq ymm12, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52huq ymm12, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52luq ymm12, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52huq ymm12, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52luq ymm13, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52huq ymm13, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52luq ymm13, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52huq ymm13, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52luq ymm14, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52huq ymm14, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52luq ymm14, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm14, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52luq ymm15, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm15, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52luq ymm15, ymm19, YMMWORD PTR [r10+10560]
	vpmadd52huq ymm15, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm0, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm8, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r10+10560]
	mov rax, QWORD PTR [r9+32]
	vmovq xmm16, rax
	vpbroadcastq ymm16, xmm16
	mov rax, QWORD PTR [r9+10368]
	vmovq xmm17, rax
	vpbroadcastq ymm17, xmm17
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm9, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm10, ymm17, YMMWORD PTR [r8+10368]
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm1, YMMWORD PTR [r10+256]
	vpbroadcastq ymm18, xmm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm9, YMMWORD PTR [r10+10592]
	vpbroadcastq ymm19, xmm21
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm1, ymm18, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm18, YMMWORD PTR [r10+32]
	vpmadd52huq ymm10, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm10, ymm19, YMMWORD PTR [r10+10368]
	vpsrlq ymm21, ymm1, 52
	vmovq xmm21, xmm21
	vpaddq ymm2, ymm2, ymm21
	valignq ymm1, ymm20, ymm1, 1
	vpsrlq ymm21, ymm9, 52
	vmovq xmm21, xmm21
	vpaddq ymm10, ymm10, ymm21
	valignq ymm9, ymm20, ymm9, 1
	vpmadd52huq ymm2, ymm18, YMMWORD PTR [r10]
	vpmadd52huq ymm10, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm18, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm18, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm18, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm18, YMMWORD PTR [r10+64]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r8+128]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r8+96]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r10+128]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r10+96]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r8+160]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r8+128]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r10+160]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r10+128]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r8+192]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r8+160]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r10+192]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r10+160]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r8+192]
	vpmadd52luq ymm0, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm0, ymm18, YMMWORD PTR [r10+192]
	vpmadd52luq ymm11, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52huq ymm11, ymm17, YMMWORD PTR [r8+10368]
	vpmadd52luq ymm11, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52huq ymm11, ymm19, YMMWORD PTR [r10+10368]
	vpmadd52luq ymm12, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52huq ymm12, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52luq ymm12, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52huq ymm12, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52luq ymm13, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52huq ymm13, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52luq ymm13, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52huq ymm13, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52luq ymm14, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52huq ymm14, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52luq ymm14, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52huq ymm14, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52luq ymm15, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52huq ymm15, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52luq ymm15, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm15, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52luq ymm8, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm8, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r10+10560]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm1, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm9, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r10+10560]
	mov rax, QWORD PTR [r9+64]
	vmovq xmm16, rax
	vpbroadcastq ymm16, xmm16
	mov rax, QWORD PTR [r9+10400]
	vmovq xmm17, rax
	vpbroadcastq ymm17, xmm17
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm10, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm11, ymm17, YMMWORD PTR [r8+10368]
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm2, YMMWORD PTR [r10+256]
	vpbroadcastq ymm18, xmm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm10, YMMWORD PTR [r10+10592]
	vpbroadcastq ymm19, xmm21
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm2, ymm18, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm18, YMMWORD PTR [r10+32]
	vpmadd52huq ymm11, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm10, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm11, ymm19, YMMWORD PTR [r10+10368]
	vpsrlq ymm21, ymm2, 52
	vmovq xmm21, xmm21
	vpaddq ymm3, ymm3, ymm21
	valignq ymm2, ymm20, ymm2, 1
	vpsrlq ymm21, ymm10, 52
	vmovq xmm21, xmm21
	vpaddq ymm11, ymm11, ymm21
	valignq ymm10, ymm20, ymm10, 1
	vpmadd52huq ymm3, ymm18, YMMWORD PTR [r10]
	vpmadd52huq ymm11, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm18, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm18, YMMWORD PTR [r10+32]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r8+96]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r8+64]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r10+96]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r10+64]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r8+128]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r8+96]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r10+128]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r10+96]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r8+160]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r8+128]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r10+160]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r10+128]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r8+192]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r8+160]
	vpmadd52luq ymm0, ymm18, YMMWORD PTR [r10+192]
	vpmadd52huq ymm0, ymm18, YMMWORD PTR [r10+160]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r8+192]
	vpmadd52luq ymm1, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm1, ymm18, YMMWORD PTR [r10+192]
	vpmadd52luq ymm12, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52huq ymm12, ymm17, YMMWORD PTR [r8+10368]
	vpmadd52luq ymm12, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52huq ymm12, ymm19, YMMWORD PTR [r10+10368]
	vpmadd52luq ymm13, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52huq ymm13, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52luq ymm13, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52huq ymm13, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52luq ymm14, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52huq ymm14, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52luq ymm14, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52huq ymm14, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52luq ymm15, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52huq ymm15, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52luq ymm15, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52huq ymm15, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52luq ymm8, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52huq ymm8, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52luq ymm9, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm9, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r10+10560]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm2, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm10, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm10, ymm19, YMMWORD PTR [r10+10560]
	mov rax, QWORD PTR [r9+96]
	vmovq xmm16, rax
	vpbroadcastq ymm16, xmm16
	mov rax, QWORD PTR [r9+10432]
	vmovq xmm17, rax
	vpbroadcastq ymm17, xmm17
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm11, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm12, ymm17, YMMWORD PTR [r8+10368]
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm3, YMMWORD PTR [r10+256]
	vpbroadcastq ymm18, xmm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm11, YMMWORD PTR [r10+10592]
	vpbroadcastq ymm19, xmm21
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm3, ymm18, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm18, YMMWORD PTR [r10+32]
	vpmadd52huq ymm12, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm11, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm12, ymm19, YMMWORD PTR [r10+10368]
	vpsrlq ymm21, ymm3, 52
	vmovq xmm21, xmm21
	vpaddq ymm4, ymm4, ymm21
	valignq ymm3, ymm20, ymm3, 1
	vpsrlq ymm21, ymm11, 52
	vmovq xmm21, xmm21
	vpaddq ymm12, ymm12, ymm21
	valignq ymm11, ymm20, ymm11, 1
	vpmadd52huq ymm4, ymm18, YMMWORD PTR [r10]
	vpmadd52huq ymm12, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r8+64]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r10+64]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r10+32]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r8+96]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r8+64]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r10+96]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r10+64]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r8+128]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r8+96]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r10+128]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r10+96]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r8+160]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r8+128]
	vpmadd52luq ymm0, ymm18, YMMWORD PTR [r10+160]
	vpmadd52huq ymm0, ymm18, YMMWORD PTR [r10+128]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r8+192]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r8+160]
	vpmadd52luq ymm1, ymm18, YMMWORD PTR [r10+192]
	vpmadd52huq ymm1, ymm18, YMMWORD PTR [r10+160]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r8+192]
	vpmadd52luq ymm2, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm2, ymm18, YMMWORD PTR [r10+192]
	vpmadd52luq ymm13, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52huq ymm13, ymm17, YMMWORD PTR [r8+10368]
	vpmadd52luq ymm13, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52huq ymm13, ymm19, YMMWORD PTR [r10+10368]
	vpmadd52luq ymm14, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52huq ymm14, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52luq ymm14, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52huq ymm14, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52luq ymm15, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52huq ymm15, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52luq ymm15, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52huq ymm15, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52luq ymm8, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52huq ymm8, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52luq ymm9, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52huq ymm9, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52luq ymm10, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm10, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52luq ymm10, ymm19, YMMWORD PTR [r10+10560]
	vpmadd52huq ymm10, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm3, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm11, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm11, ymm19, YMMWORD PTR [r10+10560]
	mov rax, QWORD PTR [r9+128]
	vmovq xmm16, rax
	vpbroadcastq ymm16, xmm16
	mov rax, QWORD PTR [r9+10464]
	vmovq xmm17, rax
	vpbroadcastq ymm17, xmm17
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm12, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm13, ymm17, YMMWORD PTR [r8+10368]
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm4, YMMWORD PTR [r10+256]
	vpbroadcastq ymm18, xmm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm12, YMMWORD PTR [r10+10592]
	vpbroadcastq ymm19, xmm21
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm4, ymm18, YMMWORD PTR [r10]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r10+32]
	vpmadd52huq ymm13, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm12, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm13, ymm19, YMMWORD PTR [r10+10368]
	vpsrlq ymm21, ymm4, 52
	vmovq xmm21, xmm21
	vpaddq ymm5, ymm5, ymm21
	valignq ymm4, ymm20, ymm4, 1
	vpsrlq ymm21, ymm12, 52
	vmovq xmm21, xmm21
	vpaddq ymm13, ymm13, ymm21
	valignq ymm12, ymm20, ymm12, 1
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r10]
	vpmadd52huq ymm13, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r8+64]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r10+64]
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r10+32]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r8+96]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r8+64]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r10+96]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm18, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm18, YMMWORD PTR [r10+96]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r8+160]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r8+128]
	vpmadd52luq ymm1, ymm18, YMMWORD PTR [r10+160]
	vpmadd52huq ymm1, ymm18, YMMWORD PTR [r10+128]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r8+192]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r8+160]
	vpmadd52luq ymm2, ymm18, YMMWORD PTR [r10+192]
	vpmadd52huq ymm2, ymm18, YMMWORD PTR [r10+160]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r8+192]
	vpmadd52luq ymm3, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm3, ymm18, YMMWORD PTR [r10+192]
	vpmadd52luq ymm14, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52huq ymm14, ymm17, YMMWORD PTR [r8+10368]
	vpmadd52luq ymm14, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52huq ymm14, ymm19, YMMWORD PTR [r10+10368]
	vpmadd52luq ymm15, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52huq ymm15, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52luq ymm15, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52huq ymm15, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52luq ymm8, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52huq ymm8, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52luq ymm9, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52huq ymm9, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52luq ymm10, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52huq ymm10, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52luq ymm10, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm10, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52luq ymm11, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm11, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52luq ymm11, ymm19, YMMWORD PTR [r10+10560]
	vpmadd52huq ymm11, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm4, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm12, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm12, ymm19, YMMWORD PTR [r10+10560]
	mov rax, QWORD PTR [r9+160]
	vmovq xmm16, rax
	vpbroadcastq ymm16, xmm16
	mov rax, QWORD PTR [r9+10496]
	vmovq xmm17, rax
	vpbroadcastq ymm17, xmm17
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm13, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm14, ymm17, YMMWORD PTR [r8+10368]
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm5, YMMWORD PTR [r10+256]
	vpbroadcastq ymm18, xmm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm13, YMMWORD PTR [r10+10592]
	vpbroadcastq ymm19, xmm21
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r8]
	vpmadd52luq ymm5, ymm18, YMMWORD PTR [r10]
	vpmadd52luq ymm6, ymm18, YMMWORD PTR [r10+32]
	vpmadd52huq ymm14, ymm17, YMMWORD PTR [r8+10336]
	vpmadd52luq ymm13, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm14, ymm19, YMMWORD PTR [r10+10368]
	vpsrlq ymm21, ymm5, 52
	vmovq xmm21, xmm21
	vpaddq ymm6, ymm6, ymm21
	valignq ymm5, ymm20, ymm5, 1
	vpsrlq ymm21, ymm13, 52
	vmovq xmm21, xmm21
	vpaddq ymm14, ymm14, ymm21
	valignq ymm13, ymm20, ymm13, 1
	vpmadd52huq ymm6, ymm18, YMMWORD PTR [r10]
	vpmadd52huq ymm14, ymm19, YMMWORD PTR [r10+10336]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r8+64]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r8+32]
	vpmadd52luq ymm7, ymm18, YMMWORD PTR [r10+64]
	vpmadd52huq ymm7, ymm18, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm18, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm18, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm18, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm18, YMMWORD PTR [r10+96]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r8+160]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r8+128]
	vpmadd52luq ymm2, ymm18, YMMWORD PTR [r10+160]
	vpmadd52huq ymm2, ymm18, YMMWORD PTR [r10+128]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r8+192]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r8+160]
	vpmadd52luq ymm3, ymm18, YMMWORD PTR [r10+192]
	vpmadd52huq ymm3, ymm18, YMMWORD PTR [r10+160]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r8+192]
	vpmadd52luq ymm4, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm4, ymm18, YMMWORD PTR [r10+192]
	vpmadd52luq ymm15, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52huq ymm15, ymm17, YMMWORD PTR [r8+10368]
	vpmadd52luq ymm15, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52huq ymm15, ymm19, YMMWORD PTR [r10+10368]
	vpmadd52luq ymm8, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52huq ymm8, ymm17, YMMWORD PTR [r8+10400]
	vpmadd52luq ymm8, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52huq ymm8, ymm19, YMMWORD PTR [r10+10400]
	vpmadd52luq ymm9, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52huq ymm9, ymm17, YMMWORD PTR [r8+10432]
	vpmadd52luq ymm9, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52huq ymm9, ymm19, YMMWORD PTR [r10+10432]
	vpmadd52luq ymm10, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52huq ymm10, ymm17, YMMWORD PTR [r8+10464]
	vpmadd52luq ymm10, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52huq ymm10, ymm19, YMMWORD PTR [r10+10464]
	vpmadd52luq ymm11, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52huq ymm11, ymm17, YMMWORD PTR [r8+10496]
	vpmadd52luq ymm11, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm11, ymm19, YMMWORD PTR [r10+10496]
	vpmadd52luq ymm12, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm12, ymm17, YMMWORD PTR [r8+10528]
	vpmadd52luq ymm12, ymm19, YMMWORD PTR [r10+10560]
	vpmadd52huq ymm12, ymm19, YMMWORD PTR [r10+10528]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r8+224]
	vpmadd52huq ymm5, ymm18, YMMWORD PTR [r10+224]
	vpmadd52huq ymm13, ymm17, YMMWORD PTR [r8+10560]
	vpmadd52huq ymm13, ymm19, YMMWORD PTR [r10+10560]
	movabs r12, 4503599627370495
	vmovq xmm24, r12
	vpbroadcastq ymm24, xmm24
	mov eax, 1
	vmovq xmm25, rax
	vpbroadcastq ymm25, xmm25
	vpxorq ymm26, ymm26, ymm26
	mov esi, 16843009
	vpsrlq ymm16, ymm6, 52
	vpandq ymm6, ymm6, ymm24
	vpsrlq ymm17, ymm7, 52
	vpandq ymm7, ymm7, ymm24
	vpsrlq ymm18, ymm0, 52
	vpandq ymm0, ymm0, ymm24
	vpsrlq ymm19, ymm1, 52
	vpandq ymm1, ymm1, ymm24
	vpsrlq ymm20, ymm2, 52
	vpandq ymm2, ymm2, ymm24
	vpsrlq ymm21, ymm3, 52
	vpandq ymm3, ymm3, ymm24
	vpsrlq ymm22, ymm4, 52
	vpandq ymm4, ymm4, ymm24
	vpsrlq ymm23, ymm5, 52
	vpandq ymm5, ymm5, ymm24
	valignq ymm27, ymm23, ymm26, 3
	xor eax, eax
	xor ecx, ecx
	vpaddq ymm6, ymm6, ymm27
	vpcmpuq k1, ymm6, ymm24, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	or eax, edx
	vpcmpuq k1, ymm6, ymm24, 0
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	or ecx, edx
	vpaddq ymm7, ymm7, ymm16
	vpcmpuq k1, ymm7, ymm24, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 1
	or eax, edx
	vpcmpuq k1, ymm7, ymm24, 0
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 1
	or ecx, edx
	vpaddq ymm0, ymm0, ymm17
	vpcmpuq k1, ymm0, ymm24, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 2
	or eax, edx
	vpcmpuq k1, ymm0, ymm24, 0
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 2
	or ecx, edx
	vpaddq ymm1, ymm1, ymm18
	vpcmpuq k1, ymm1, ymm24, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 3
	or eax, edx
	vpcmpuq k1, ymm1, ymm24, 0
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 3
	or ecx, edx
	vpaddq ymm2, ymm2, ymm19
	vpcmpuq k1, ymm2, ymm24, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 4
	or eax, edx
	vpcmpuq k1, ymm2, ymm24, 0
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 4
	or ecx, edx
	vpaddq ymm3, ymm3, ymm20
	vpcmpuq k1, ymm3, ymm24, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 5
	or eax, edx
	vpcmpuq k1, ymm3, ymm24, 0
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 5
	or ecx, edx
	vpaddq ymm4, ymm4, ymm21
	vpcmpuq k1, ymm4, ymm24, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 6
	or eax, edx
	vpcmpuq k1, ymm4, ymm24, 0
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 6
	or ecx, edx
	vpaddq ymm5, ymm5, ymm22
	vpcmpuq k1, ymm5, ymm24, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 7
	or eax, edx
	vpcmpuq k1, ymm5, ymm24, 0
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 7
	or ecx, edx
	shl rax, 1
	add rax, rcx
	xor rax, rcx
	mov rdx, rax
	and rdx, rsi
	imul rdx, rdx, 16909320
	shr rdx, 24
	and rdx, 15
	kmovw k1, edx
	vpaddq ymm6 {k1}, ymm6, ymm25
	kxorw k1, k1, k1
	vpandq ymm6, ymm6, ymm24
	vmovdqu64 YMMWORD PTR [r11], ymm6
	shr rax, 1
	mov rdx, rax
	and rdx, rsi
	imul rdx, rdx, 16909320
	shr rdx, 24
	and rdx, 15
	kmovw k1, edx
	vpaddq ymm7 {k1}, ymm7, ymm25
	kxorw k1, k1, k1
	vpandq ymm7, ymm7, ymm24
	vmovdqu64 YMMWORD PTR [r11+32], ymm7
	shr rax, 1
	mov rdx, rax
	and rdx, rsi
	imul rdx, rdx, 16909320
	shr rdx, 24
	and rdx, 15
	kmovw k1, edx
	vpaddq ymm0 {k1}, ymm0, ymm25
	kxorw k1, k1, k1
	vpandq ymm0, ymm0, ymm24
	vmovdqu64 YMMWORD PTR [r11+64], ymm0
	shr rax, 1
	mov rdx, rax
	and rdx, rsi
	imul rdx, rdx, 16909320
	shr rdx, 24
	and rdx, 15
	kmovw k1, edx
	vpaddq ymm1 {k1}, ymm1, ymm25
	kxorw k1, k1, k1
	vpandq ymm1, ymm1, ymm24
	vmovdqu64 YMMWORD PTR [r11+96], ymm1
	shr rax, 1
	mov rdx, rax
	and rdx, rsi
	imul rdx, rdx, 16909320
	shr rdx, 24
	and rdx, 15
	kmovw k1, edx
	vpaddq ymm2 {k1}, ymm2, ymm25
	kxorw k1, k1, k1
	vpandq ymm2, ymm2, ymm24
	vmovdqu64 YMMWORD PTR [r11+128], ymm2
	shr rax, 1
	mov rdx, rax
	and rdx, rsi
	imul rdx, rdx, 16909320
	shr rdx, 24
	and rdx, 15
	kmovw k1, edx
	vpaddq ymm3 {k1}, ymm3, ymm25
	kxorw k1, k1, k1
	vpandq ymm3, ymm3, ymm24
	vmovdqu64 YMMWORD PTR [r11+160], ymm3
	shr rax, 1
	mov rdx, rax
	and rdx, rsi
	imul rdx, rdx, 16909320
	shr rdx, 24
	and rdx, 15
	kmovw k1, edx
	vpaddq ymm4 {k1}, ymm4, ymm25
	kxorw k1, k1, k1
	vpandq ymm4, ymm4, ymm24
	vmovdqu64 YMMWORD PTR [r11+192], ymm4
	shr rax, 1
	mov rdx, rax
	and rdx, rsi
	imul rdx, rdx, 16909320
	shr rdx, 24
	and rdx, 15
	kmovw k1, edx
	vpaddq ymm5 {k1}, ymm5, ymm25
	kxorw k1, k1, k1
	vpandq ymm5, ymm5, ymm24
	vmovdqu64 YMMWORD PTR [r11+224], ymm5
	shr rax, 25
	vpermq ymm6, ymm23, 255
	movq rdx, xmm6
	add rdx, rax
	mov r10, rdx
	vpsrlq ymm16, ymm14, 52
	vpandq ymm14, ymm14, ymm24
	vpsrlq ymm17, ymm15, 52
	vpandq ymm15, ymm15, ymm24
	vpsrlq ymm18, ymm8, 52
	vpandq ymm8, ymm8, ymm24
	vpsrlq ymm19, ymm9, 52
	vpandq ymm9, ymm9, ymm24
	vpsrlq ymm20, ymm10, 52
	vpandq ymm10, ymm10, ymm24
	vpsrlq ymm21, ymm11, 52
	vpandq ymm11, ymm11, ymm24
	vpsrlq ymm22, ymm12, 52
	vpandq ymm12, ymm12, ymm24
	vpsrlq ymm23, ymm13, 52
	vpandq ymm13, ymm13, ymm24
	valignq ymm27, ymm23, ymm26, 3
	xor eax, eax
	xor ecx, ecx
	vpaddq ymm14, ymm14, ymm27
	vpcmpuq k1, ymm14, ymm24, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	or eax, edx
	vpcmpuq k1, ymm14, ymm24, 0
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	or ecx, edx
	vpaddq ymm15, ymm15, ymm16
	vpcmpuq k1, ymm15, ymm24, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 1
	or eax, edx
	vpcmpuq k1, ymm15, ymm24, 0
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 1
	or ecx, edx
	vpaddq ymm8, ymm8, ymm17
	vpcmpuq k1, ymm8, ymm24, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 2
	or eax, edx
	vpcmpuq k1, ymm8, ymm24, 0
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 2
	or ecx, edx
	vpaddq ymm9, ymm9, ymm18
	vpcmpuq k1, ymm9, ymm24, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 3
	or eax, edx
	vpcmpuq k1, ymm9, ymm24, 0
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 3
	or ecx, edx
	vpaddq ymm10, ymm10, ymm19
	vpcmpuq k1, ymm10, ymm24, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 4
	or eax, edx
	vpcmpuq k1, ymm10, ymm24, 0
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 4
	or ecx, edx
	vpaddq ymm11, ymm11, ymm20
	vpcmpuq k1, ymm11, ymm24, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 5
	or eax, edx
	vpcmpuq k1, ymm11, ymm24, 0
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 5
	or ecx, edx
	vpaddq ymm12, ymm12, ymm21
	vpcmpuq k1, ymm12, ymm24, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 6
	or eax, edx
	vpcmpuq k1, ymm12, ymm24, 0
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 6
	or ecx, edx
	vpaddq ymm13, ymm13, ymm22
	vpcmpuq k1, ymm13, ymm24, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 7
	or eax, edx
	vpcmpuq k1, ymm13, ymm24, 0
	kmovw edx, k1
	kxorw k1, k1, k1
	imul rdx, rdx, 2113665
	and rdx, rsi
	shl edx, 7
	or ecx, edx
	shl rax, 1
	add rax, rcx
	xor rax, rcx
	mov rdx, rax
	and rdx, rsi
	imul rdx, rdx, 16909320
	shr rdx, 24
	and rdx, 15
	kmovw k1, edx
	vpaddq ymm14 {k1}, ymm14, ymm25
	kxorw k1, k1, k1
	vpandq ymm14, ymm14, ymm24
	vmovdqu64 YMMWORD PTR [r11+10336], ymm14
	shr rax, 1
	mov rdx, rax
	and rdx, rsi
	imul rdx, rdx, 16909320
	shr rdx, 24
	and rdx, 15
	kmovw k1, edx
	vpaddq ymm15 {k1}, ymm15, ymm25
	kxorw k1, k1, k1
	vpandq ymm15, ymm15, ymm24
	vmovdqu64 YMMWORD PTR [r11+10368], ymm15
	shr rax, 1
	mov rdx, rax
	and rdx, rsi
	imul rdx, rdx, 16909320
	shr rdx, 24
	and rdx, 15
	kmovw k1, edx
	vpaddq ymm8 {k1}, ymm8, ymm25
	kxorw k1, k1, k1
	vpandq ymm8, ymm8, ymm24
	vmovdqu64 YMMWORD PTR [r11+10400], ymm8
	shr rax, 1
	mov rdx, rax
	and rdx, rsi
	imul rdx, rdx, 16909320
	shr rdx, 24
	and rdx, 15
	kmovw k1, edx
	vpaddq ymm9 {k1}, ymm9, ymm25
	kxorw k1, k1, k1
	vpandq ymm9, ymm9, ymm24
	vmovdqu64 YMMWORD PTR [r11+10432], ymm9
	shr rax, 1
	mov rdx, rax
	and rdx, rsi
	imul rdx, rdx, 16909320
	shr rdx, 24
	and rdx, 15
	kmovw k1, edx
	vpaddq ymm10 {k1}, ymm10, ymm25
	kxorw k1, k1, k1
	vpandq ymm10, ymm10, ymm24
	vmovdqu64 YMMWORD PTR [r11+10464], ymm10
	shr rax, 1
	mov rdx, rax
	and rdx, rsi
	imul rdx, rdx, 16909320
	shr rdx, 24
	and rdx, 15
	kmovw k1, edx
	vpaddq ymm11 {k1}, ymm11, ymm25
	kxorw k1, k1, k1
	vpandq ymm11, ymm11, ymm24
	vmovdqu64 YMMWORD PTR [r11+10496], ymm11
	shr rax, 1
	mov rdx, rax
	and rdx, rsi
	imul rdx, rdx, 16909320
	shr rdx, 24
	and rdx, 15
	kmovw k1, edx
	vpaddq ymm12 {k1}, ymm12, ymm25
	kxorw k1, k1, k1
	vpandq ymm12, ymm12, ymm24
	vmovdqu64 YMMWORD PTR [r11+10528], ymm12
	shr rax, 1
	mov rdx, rax
	and rdx, rsi
	imul rdx, rdx, 16909320
	shr rdx, 24
	and rdx, 15
	kmovw k1, edx
	vpaddq ymm13 {k1}, ymm13, ymm25
	kxorw k1, k1, k1
	vpandq ymm13, ymm13, ymm24
	vmovdqu64 YMMWORD PTR [r11+10560], ymm13
	shr rax, 25
	vpermq ymm14, ymm23, 255
	movq rsi, xmm14
	add rsi, rax
	mov rdx, r10
	ret
	.cfi_endproc
	.p2align 6
