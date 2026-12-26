// The functions of `src/internal/vg_rsa_crt_ifma_4096_amm.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_crt_ifma_4096_amm:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	mov r10, rbx
	mov ecx, 4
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
	vpxorq ymm21, ymm21, ymm21
	vpxorq ymm22, ymm22, ymm22
	vpxorq ymm23, ymm23, ymm23
	vpxorq ymm24, ymm24, ymm24
20:
	mov rax, QWORD PTR [r9]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	mov rax, QWORD PTR [r9+12928]
	vmovq xmm21, rax
	vpbroadcastq ymm21, xmm21
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r8+12960]
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm0, YMMWORD PTR [r10+320]
	vpbroadcastq ymm22, xmm25
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm10, YMMWORD PTR [r10+13248]
	vpbroadcastq ymm23, xmm25
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm0, ymm22, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm22, YMMWORD PTR [r10+32]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm10, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm11, ymm23, YMMWORD PTR [r10+12960]
	vpsrlq ymm25, ymm0, 52
	vmovq xmm25, xmm25
	vpaddq ymm1, ymm1, ymm25
	valignq ymm0, ymm24, ymm0, 1
	vpsrlq ymm25, ymm10, 52
	vmovq xmm25, xmm25
	vpaddq ymm11, ymm11, ymm25
	valignq ymm10, ymm24, ymm10, 1
	vpmadd52huq ymm1, ymm22, YMMWORD PTR [r10]
	vpmadd52huq ymm11, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm22, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm22, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm22, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm22, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm22, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm22, YMMWORD PTR [r10+96]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm5, ymm22, YMMWORD PTR [r10+160]
	vpmadd52huq ymm5, ymm22, YMMWORD PTR [r10+128]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm6, ymm22, YMMWORD PTR [r10+192]
	vpmadd52huq ymm6, ymm22, YMMWORD PTR [r10+160]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm7, ymm22, YMMWORD PTR [r10+224]
	vpmadd52huq ymm7, ymm22, YMMWORD PTR [r10+192]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm8, ymm22, YMMWORD PTR [r10+256]
	vpmadd52huq ymm8, ymm22, YMMWORD PTR [r10+224]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm9, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm9, ymm22, YMMWORD PTR [r10+256]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r8+12960]
	vpmadd52luq ymm12, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52huq ymm12, ymm23, YMMWORD PTR [r10+12960]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52luq ymm13, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52huq ymm13, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52luq ymm14, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52huq ymm14, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52luq ymm15, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52huq ymm15, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52luq ymm16, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52huq ymm16, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52luq ymm17, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52huq ymm17, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52luq ymm18, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm18, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52luq ymm19, ymm23, YMMWORD PTR [r10+13216]
	vpmadd52huq ymm19, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm0, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm10, ymm23, YMMWORD PTR [r10+13216]
	mov rax, QWORD PTR [r9+32]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	mov rax, QWORD PTR [r9+12960]
	vmovq xmm21, rax
	vpbroadcastq ymm21, xmm21
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r8+12960]
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm1, YMMWORD PTR [r10+320]
	vpbroadcastq ymm22, xmm25
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm11, YMMWORD PTR [r10+13248]
	vpbroadcastq ymm23, xmm25
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm1, ymm22, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm22, YMMWORD PTR [r10+32]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm11, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm12, ymm23, YMMWORD PTR [r10+12960]
	vpsrlq ymm25, ymm1, 52
	vmovq xmm25, xmm25
	vpaddq ymm2, ymm2, ymm25
	valignq ymm1, ymm24, ymm1, 1
	vpsrlq ymm25, ymm11, 52
	vmovq xmm25, xmm25
	vpaddq ymm12, ymm12, ymm25
	valignq ymm11, ymm24, ymm11, 1
	vpmadd52huq ymm2, ymm22, YMMWORD PTR [r10]
	vpmadd52huq ymm12, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm22, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm22, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm22, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm22, YMMWORD PTR [r10+64]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm5, ymm22, YMMWORD PTR [r10+128]
	vpmadd52huq ymm5, ymm22, YMMWORD PTR [r10+96]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm6, ymm22, YMMWORD PTR [r10+160]
	vpmadd52huq ymm6, ymm22, YMMWORD PTR [r10+128]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm7, ymm22, YMMWORD PTR [r10+192]
	vpmadd52huq ymm7, ymm22, YMMWORD PTR [r10+160]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm8, ymm22, YMMWORD PTR [r10+224]
	vpmadd52huq ymm8, ymm22, YMMWORD PTR [r10+192]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm9, ymm22, YMMWORD PTR [r10+256]
	vpmadd52huq ymm9, ymm22, YMMWORD PTR [r10+224]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm0, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm0, ymm22, YMMWORD PTR [r10+256]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r8+12960]
	vpmadd52luq ymm13, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52huq ymm13, ymm23, YMMWORD PTR [r10+12960]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52luq ymm14, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52huq ymm14, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52luq ymm15, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52huq ymm15, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52luq ymm16, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52huq ymm16, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52luq ymm17, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52huq ymm17, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52luq ymm18, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52huq ymm18, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52luq ymm19, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm19, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52luq ymm10, ymm23, YMMWORD PTR [r10+13216]
	vpmadd52huq ymm10, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm1, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm11, ymm23, YMMWORD PTR [r10+13216]
	mov rax, QWORD PTR [r9+64]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	mov rax, QWORD PTR [r9+12992]
	vmovq xmm21, rax
	vpbroadcastq ymm21, xmm21
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r8+12960]
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm2, YMMWORD PTR [r10+320]
	vpbroadcastq ymm22, xmm25
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm12, YMMWORD PTR [r10+13248]
	vpbroadcastq ymm23, xmm25
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm2, ymm22, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm22, YMMWORD PTR [r10+32]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm12, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm13, ymm23, YMMWORD PTR [r10+12960]
	vpsrlq ymm25, ymm2, 52
	vmovq xmm25, xmm25
	vpaddq ymm3, ymm3, ymm25
	valignq ymm2, ymm24, ymm2, 1
	vpsrlq ymm25, ymm12, 52
	vmovq xmm25, xmm25
	vpaddq ymm13, ymm13, ymm25
	valignq ymm12, ymm24, ymm12, 1
	vpmadd52huq ymm3, ymm22, YMMWORD PTR [r10]
	vpmadd52huq ymm13, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm22, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm22, YMMWORD PTR [r10+32]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm5, ymm22, YMMWORD PTR [r10+96]
	vpmadd52huq ymm5, ymm22, YMMWORD PTR [r10+64]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm6, ymm22, YMMWORD PTR [r10+128]
	vpmadd52huq ymm6, ymm22, YMMWORD PTR [r10+96]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm7, ymm22, YMMWORD PTR [r10+160]
	vpmadd52huq ymm7, ymm22, YMMWORD PTR [r10+128]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm8, ymm22, YMMWORD PTR [r10+192]
	vpmadd52huq ymm8, ymm22, YMMWORD PTR [r10+160]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm9, ymm22, YMMWORD PTR [r10+224]
	vpmadd52huq ymm9, ymm22, YMMWORD PTR [r10+192]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm0, ymm22, YMMWORD PTR [r10+256]
	vpmadd52huq ymm0, ymm22, YMMWORD PTR [r10+224]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm1, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm1, ymm22, YMMWORD PTR [r10+256]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r8+12960]
	vpmadd52luq ymm14, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52huq ymm14, ymm23, YMMWORD PTR [r10+12960]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52luq ymm15, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52huq ymm15, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52luq ymm16, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52huq ymm16, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52luq ymm17, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52huq ymm17, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52luq ymm18, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52huq ymm18, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52luq ymm19, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52huq ymm19, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52luq ymm10, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm10, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52luq ymm11, ymm23, YMMWORD PTR [r10+13216]
	vpmadd52huq ymm11, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm2, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm12, ymm23, YMMWORD PTR [r10+13216]
	mov rax, QWORD PTR [r9+96]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	mov rax, QWORD PTR [r9+13024]
	vmovq xmm21, rax
	vpbroadcastq ymm21, xmm21
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r8+12960]
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm3, YMMWORD PTR [r10+320]
	vpbroadcastq ymm22, xmm25
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm13, YMMWORD PTR [r10+13248]
	vpbroadcastq ymm23, xmm25
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm3, ymm22, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm22, YMMWORD PTR [r10+32]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm13, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm14, ymm23, YMMWORD PTR [r10+12960]
	vpsrlq ymm25, ymm3, 52
	vmovq xmm25, xmm25
	vpaddq ymm4, ymm4, ymm25
	valignq ymm3, ymm24, ymm3, 1
	vpsrlq ymm25, ymm13, 52
	vmovq xmm25, xmm25
	vpaddq ymm14, ymm14, ymm25
	valignq ymm13, ymm24, ymm13, 1
	vpmadd52huq ymm4, ymm22, YMMWORD PTR [r10]
	vpmadd52huq ymm14, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm5, ymm22, YMMWORD PTR [r10+64]
	vpmadd52huq ymm5, ymm22, YMMWORD PTR [r10+32]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm6, ymm22, YMMWORD PTR [r10+96]
	vpmadd52huq ymm6, ymm22, YMMWORD PTR [r10+64]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm7, ymm22, YMMWORD PTR [r10+128]
	vpmadd52huq ymm7, ymm22, YMMWORD PTR [r10+96]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm8, ymm22, YMMWORD PTR [r10+160]
	vpmadd52huq ymm8, ymm22, YMMWORD PTR [r10+128]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm9, ymm22, YMMWORD PTR [r10+192]
	vpmadd52huq ymm9, ymm22, YMMWORD PTR [r10+160]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm0, ymm22, YMMWORD PTR [r10+224]
	vpmadd52huq ymm0, ymm22, YMMWORD PTR [r10+192]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm1, ymm22, YMMWORD PTR [r10+256]
	vpmadd52huq ymm1, ymm22, YMMWORD PTR [r10+224]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm2, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm2, ymm22, YMMWORD PTR [r10+256]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r8+12960]
	vpmadd52luq ymm15, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52huq ymm15, ymm23, YMMWORD PTR [r10+12960]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52luq ymm16, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52huq ymm16, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52luq ymm17, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52huq ymm17, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52luq ymm18, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52huq ymm18, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52luq ymm19, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52huq ymm19, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52luq ymm10, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52huq ymm10, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52luq ymm11, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm11, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52luq ymm12, ymm23, YMMWORD PTR [r10+13216]
	vpmadd52huq ymm12, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm3, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm13, ymm23, YMMWORD PTR [r10+13216]
	mov rax, QWORD PTR [r9+128]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	mov rax, QWORD PTR [r9+13056]
	vmovq xmm21, rax
	vpbroadcastq ymm21, xmm21
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r8+12960]
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm4, YMMWORD PTR [r10+320]
	vpbroadcastq ymm22, xmm25
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm14, YMMWORD PTR [r10+13248]
	vpbroadcastq ymm23, xmm25
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm4, ymm22, YMMWORD PTR [r10]
	vpmadd52luq ymm5, ymm22, YMMWORD PTR [r10+32]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm14, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm15, ymm23, YMMWORD PTR [r10+12960]
	vpsrlq ymm25, ymm4, 52
	vmovq xmm25, xmm25
	vpaddq ymm5, ymm5, ymm25
	valignq ymm4, ymm24, ymm4, 1
	vpsrlq ymm25, ymm14, 52
	vmovq xmm25, xmm25
	vpaddq ymm15, ymm15, ymm25
	valignq ymm14, ymm24, ymm14, 1
	vpmadd52huq ymm5, ymm22, YMMWORD PTR [r10]
	vpmadd52huq ymm15, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm6, ymm22, YMMWORD PTR [r10+64]
	vpmadd52huq ymm6, ymm22, YMMWORD PTR [r10+32]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm7, ymm22, YMMWORD PTR [r10+96]
	vpmadd52huq ymm7, ymm22, YMMWORD PTR [r10+64]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm8, ymm22, YMMWORD PTR [r10+128]
	vpmadd52huq ymm8, ymm22, YMMWORD PTR [r10+96]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm9, ymm22, YMMWORD PTR [r10+160]
	vpmadd52huq ymm9, ymm22, YMMWORD PTR [r10+128]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm0, ymm22, YMMWORD PTR [r10+192]
	vpmadd52huq ymm0, ymm22, YMMWORD PTR [r10+160]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm1, ymm22, YMMWORD PTR [r10+224]
	vpmadd52huq ymm1, ymm22, YMMWORD PTR [r10+192]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm2, ymm22, YMMWORD PTR [r10+256]
	vpmadd52huq ymm2, ymm22, YMMWORD PTR [r10+224]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm3, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm3, ymm22, YMMWORD PTR [r10+256]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r8+12960]
	vpmadd52luq ymm16, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52huq ymm16, ymm23, YMMWORD PTR [r10+12960]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52luq ymm17, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52huq ymm17, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52luq ymm18, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52huq ymm18, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52luq ymm19, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52huq ymm19, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52luq ymm10, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52huq ymm10, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52luq ymm11, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52huq ymm11, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52luq ymm12, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm12, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52luq ymm13, ymm23, YMMWORD PTR [r10+13216]
	vpmadd52huq ymm13, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm4, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm14, ymm23, YMMWORD PTR [r10+13216]
	mov rax, QWORD PTR [r9+160]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	mov rax, QWORD PTR [r9+13088]
	vmovq xmm21, rax
	vpbroadcastq ymm21, xmm21
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r8+12960]
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm5, YMMWORD PTR [r10+320]
	vpbroadcastq ymm22, xmm25
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm15, YMMWORD PTR [r10+13248]
	vpbroadcastq ymm23, xmm25
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm5, ymm22, YMMWORD PTR [r10]
	vpmadd52luq ymm6, ymm22, YMMWORD PTR [r10+32]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm15, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm16, ymm23, YMMWORD PTR [r10+12960]
	vpsrlq ymm25, ymm5, 52
	vmovq xmm25, xmm25
	vpaddq ymm6, ymm6, ymm25
	valignq ymm5, ymm24, ymm5, 1
	vpsrlq ymm25, ymm15, 52
	vmovq xmm25, xmm25
	vpaddq ymm16, ymm16, ymm25
	valignq ymm15, ymm24, ymm15, 1
	vpmadd52huq ymm6, ymm22, YMMWORD PTR [r10]
	vpmadd52huq ymm16, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm7, ymm22, YMMWORD PTR [r10+64]
	vpmadd52huq ymm7, ymm22, YMMWORD PTR [r10+32]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm8, ymm22, YMMWORD PTR [r10+96]
	vpmadd52huq ymm8, ymm22, YMMWORD PTR [r10+64]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm9, ymm22, YMMWORD PTR [r10+128]
	vpmadd52huq ymm9, ymm22, YMMWORD PTR [r10+96]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm0, ymm22, YMMWORD PTR [r10+160]
	vpmadd52huq ymm0, ymm22, YMMWORD PTR [r10+128]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm1, ymm22, YMMWORD PTR [r10+192]
	vpmadd52huq ymm1, ymm22, YMMWORD PTR [r10+160]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm2, ymm22, YMMWORD PTR [r10+224]
	vpmadd52huq ymm2, ymm22, YMMWORD PTR [r10+192]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm3, ymm22, YMMWORD PTR [r10+256]
	vpmadd52huq ymm3, ymm22, YMMWORD PTR [r10+224]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm4, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm4, ymm22, YMMWORD PTR [r10+256]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r8+12960]
	vpmadd52luq ymm17, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52huq ymm17, ymm23, YMMWORD PTR [r10+12960]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52luq ymm18, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52huq ymm18, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52luq ymm19, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52huq ymm19, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52luq ymm10, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52huq ymm10, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52luq ymm11, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52huq ymm11, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52luq ymm12, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52huq ymm12, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52luq ymm13, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm13, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52luq ymm14, ymm23, YMMWORD PTR [r10+13216]
	vpmadd52huq ymm14, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm5, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm15, ymm23, YMMWORD PTR [r10+13216]
	mov rax, QWORD PTR [r9+192]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	mov rax, QWORD PTR [r9+13120]
	vmovq xmm21, rax
	vpbroadcastq ymm21, xmm21
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r8+12960]
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm6, YMMWORD PTR [r10+320]
	vpbroadcastq ymm22, xmm25
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm16, YMMWORD PTR [r10+13248]
	vpbroadcastq ymm23, xmm25
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm6, ymm22, YMMWORD PTR [r10]
	vpmadd52luq ymm7, ymm22, YMMWORD PTR [r10+32]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm16, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm17, ymm23, YMMWORD PTR [r10+12960]
	vpsrlq ymm25, ymm6, 52
	vmovq xmm25, xmm25
	vpaddq ymm7, ymm7, ymm25
	valignq ymm6, ymm24, ymm6, 1
	vpsrlq ymm25, ymm16, 52
	vmovq xmm25, xmm25
	vpaddq ymm17, ymm17, ymm25
	valignq ymm16, ymm24, ymm16, 1
	vpmadd52huq ymm7, ymm22, YMMWORD PTR [r10]
	vpmadd52huq ymm17, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm8, ymm22, YMMWORD PTR [r10+64]
	vpmadd52huq ymm8, ymm22, YMMWORD PTR [r10+32]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm9, ymm22, YMMWORD PTR [r10+96]
	vpmadd52huq ymm9, ymm22, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm22, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm22, YMMWORD PTR [r10+96]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm1, ymm22, YMMWORD PTR [r10+160]
	vpmadd52huq ymm1, ymm22, YMMWORD PTR [r10+128]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm2, ymm22, YMMWORD PTR [r10+192]
	vpmadd52huq ymm2, ymm22, YMMWORD PTR [r10+160]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm3, ymm22, YMMWORD PTR [r10+224]
	vpmadd52huq ymm3, ymm22, YMMWORD PTR [r10+192]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm4, ymm22, YMMWORD PTR [r10+256]
	vpmadd52huq ymm4, ymm22, YMMWORD PTR [r10+224]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm5, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm5, ymm22, YMMWORD PTR [r10+256]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r8+12960]
	vpmadd52luq ymm18, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52huq ymm18, ymm23, YMMWORD PTR [r10+12960]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52luq ymm19, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52huq ymm19, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52luq ymm10, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52huq ymm10, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52luq ymm11, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52huq ymm11, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52luq ymm12, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52huq ymm12, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52luq ymm13, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52huq ymm13, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52luq ymm14, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm14, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52luq ymm15, ymm23, YMMWORD PTR [r10+13216]
	vpmadd52huq ymm15, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm6, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm16, ymm23, YMMWORD PTR [r10+13216]
	mov rax, QWORD PTR [r9+224]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	mov rax, QWORD PTR [r9+13152]
	vmovq xmm21, rax
	vpbroadcastq ymm21, xmm21
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r8+12960]
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm7, YMMWORD PTR [r10+320]
	vpbroadcastq ymm22, xmm25
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm17, YMMWORD PTR [r10+13248]
	vpbroadcastq ymm23, xmm25
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm7, ymm22, YMMWORD PTR [r10]
	vpmadd52luq ymm8, ymm22, YMMWORD PTR [r10+32]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm17, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm18, ymm23, YMMWORD PTR [r10+12960]
	vpsrlq ymm25, ymm7, 52
	vmovq xmm25, xmm25
	vpaddq ymm8, ymm8, ymm25
	valignq ymm7, ymm24, ymm7, 1
	vpsrlq ymm25, ymm17, 52
	vmovq xmm25, xmm25
	vpaddq ymm18, ymm18, ymm25
	valignq ymm17, ymm24, ymm17, 1
	vpmadd52huq ymm8, ymm22, YMMWORD PTR [r10]
	vpmadd52huq ymm18, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm9, ymm22, YMMWORD PTR [r10+64]
	vpmadd52huq ymm9, ymm22, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm22, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm22, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm22, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm22, YMMWORD PTR [r10+96]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm2, ymm22, YMMWORD PTR [r10+160]
	vpmadd52huq ymm2, ymm22, YMMWORD PTR [r10+128]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm3, ymm22, YMMWORD PTR [r10+192]
	vpmadd52huq ymm3, ymm22, YMMWORD PTR [r10+160]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm4, ymm22, YMMWORD PTR [r10+224]
	vpmadd52huq ymm4, ymm22, YMMWORD PTR [r10+192]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm5, ymm22, YMMWORD PTR [r10+256]
	vpmadd52huq ymm5, ymm22, YMMWORD PTR [r10+224]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm6, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm6, ymm22, YMMWORD PTR [r10+256]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r8+12960]
	vpmadd52luq ymm19, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52huq ymm19, ymm23, YMMWORD PTR [r10+12960]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52luq ymm10, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52huq ymm10, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52luq ymm11, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52huq ymm11, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52luq ymm12, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52huq ymm12, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52luq ymm13, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52huq ymm13, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52luq ymm14, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52huq ymm14, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52luq ymm15, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm15, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52luq ymm16, ymm23, YMMWORD PTR [r10+13216]
	vpmadd52huq ymm16, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm7, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm17, ymm23, YMMWORD PTR [r10+13216]
	mov rax, QWORD PTR [r9+256]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	mov rax, QWORD PTR [r9+13184]
	vmovq xmm21, rax
	vpbroadcastq ymm21, xmm21
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r8+12960]
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm8, YMMWORD PTR [r10+320]
	vpbroadcastq ymm22, xmm25
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm18, YMMWORD PTR [r10+13248]
	vpbroadcastq ymm23, xmm25
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm8, ymm22, YMMWORD PTR [r10]
	vpmadd52luq ymm9, ymm22, YMMWORD PTR [r10+32]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm18, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm19, ymm23, YMMWORD PTR [r10+12960]
	vpsrlq ymm25, ymm8, 52
	vmovq xmm25, xmm25
	vpaddq ymm9, ymm9, ymm25
	valignq ymm8, ymm24, ymm8, 1
	vpsrlq ymm25, ymm18, 52
	vmovq xmm25, xmm25
	vpaddq ymm19, ymm19, ymm25
	valignq ymm18, ymm24, ymm18, 1
	vpmadd52huq ymm9, ymm22, YMMWORD PTR [r10]
	vpmadd52huq ymm19, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm0, ymm22, YMMWORD PTR [r10+64]
	vpmadd52huq ymm0, ymm22, YMMWORD PTR [r10+32]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm1, ymm22, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm22, YMMWORD PTR [r10+64]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm2, ymm22, YMMWORD PTR [r10+128]
	vpmadd52huq ymm2, ymm22, YMMWORD PTR [r10+96]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm3, ymm22, YMMWORD PTR [r10+160]
	vpmadd52huq ymm3, ymm22, YMMWORD PTR [r10+128]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm4, ymm22, YMMWORD PTR [r10+192]
	vpmadd52huq ymm4, ymm22, YMMWORD PTR [r10+160]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm5, ymm22, YMMWORD PTR [r10+224]
	vpmadd52huq ymm5, ymm22, YMMWORD PTR [r10+192]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm6, ymm22, YMMWORD PTR [r10+256]
	vpmadd52huq ymm6, ymm22, YMMWORD PTR [r10+224]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm7, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm7, ymm22, YMMWORD PTR [r10+256]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r8+12960]
	vpmadd52luq ymm10, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52huq ymm10, ymm23, YMMWORD PTR [r10+12960]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52luq ymm11, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52huq ymm11, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52luq ymm12, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52huq ymm12, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52luq ymm13, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52huq ymm13, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52luq ymm14, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52huq ymm14, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52luq ymm15, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52huq ymm15, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52luq ymm16, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm16, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52luq ymm17, ymm23, YMMWORD PTR [r10+13216]
	vpmadd52huq ymm17, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm8, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm18, ymm23, YMMWORD PTR [r10+13216]
	mov rax, QWORD PTR [r9+288]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	mov rax, QWORD PTR [r9+13216]
	vmovq xmm21, rax
	vpbroadcastq ymm21, xmm21
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r8+12960]
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm9, YMMWORD PTR [r10+320]
	vpbroadcastq ymm22, xmm25
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm19, YMMWORD PTR [r10+13248]
	vpbroadcastq ymm23, xmm25
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm9, ymm22, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm22, YMMWORD PTR [r10+32]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r8+12928]
	vpmadd52luq ymm19, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm10, ymm23, YMMWORD PTR [r10+12960]
	vpsrlq ymm25, ymm9, 52
	vmovq xmm25, xmm25
	vpaddq ymm0, ymm0, ymm25
	valignq ymm9, ymm24, ymm9, 1
	vpsrlq ymm25, ymm19, 52
	vmovq xmm25, xmm25
	vpaddq ymm10, ymm10, ymm25
	valignq ymm19, ymm24, ymm19, 1
	vpmadd52huq ymm0, ymm22, YMMWORD PTR [r10]
	vpmadd52huq ymm10, ymm23, YMMWORD PTR [r10+12928]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm1, ymm22, YMMWORD PTR [r10+64]
	vpmadd52huq ymm1, ymm22, YMMWORD PTR [r10+32]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm2, ymm22, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm22, YMMWORD PTR [r10+64]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm3, ymm22, YMMWORD PTR [r10+128]
	vpmadd52huq ymm3, ymm22, YMMWORD PTR [r10+96]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm4, ymm22, YMMWORD PTR [r10+160]
	vpmadd52huq ymm4, ymm22, YMMWORD PTR [r10+128]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm5, ymm22, YMMWORD PTR [r10+192]
	vpmadd52huq ymm5, ymm22, YMMWORD PTR [r10+160]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm6, ymm22, YMMWORD PTR [r10+224]
	vpmadd52huq ymm6, ymm22, YMMWORD PTR [r10+192]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm7, ymm22, YMMWORD PTR [r10+256]
	vpmadd52huq ymm7, ymm22, YMMWORD PTR [r10+224]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm8, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm8, ymm22, YMMWORD PTR [r10+256]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r8+12960]
	vpmadd52luq ymm11, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52huq ymm11, ymm23, YMMWORD PTR [r10+12960]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r8+12992]
	vpmadd52luq ymm12, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52huq ymm12, ymm23, YMMWORD PTR [r10+12992]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r8+13024]
	vpmadd52luq ymm13, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52huq ymm13, ymm23, YMMWORD PTR [r10+13024]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r8+13056]
	vpmadd52luq ymm14, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52huq ymm14, ymm23, YMMWORD PTR [r10+13056]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r8+13088]
	vpmadd52luq ymm15, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52huq ymm15, ymm23, YMMWORD PTR [r10+13088]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r8+13120]
	vpmadd52luq ymm16, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52huq ymm16, ymm23, YMMWORD PTR [r10+13120]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r8+13152]
	vpmadd52luq ymm17, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm17, ymm23, YMMWORD PTR [r10+13152]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r8+13184]
	vpmadd52luq ymm18, ymm23, YMMWORD PTR [r10+13216]
	vpmadd52huq ymm18, ymm23, YMMWORD PTR [r10+13184]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm9, ymm22, YMMWORD PTR [r10+288]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r8+13216]
	vpmadd52huq ymm19, ymm23, YMMWORD PTR [r10+13216]
	add r9, 8
	sub rcx, 1
	jne 20b
	vmovdqu64 YMMWORD PTR [r11], ymm0
	vmovdqu64 YMMWORD PTR [r11+32], ymm1
	vmovdqu64 YMMWORD PTR [r11+64], ymm2
	vmovdqu64 YMMWORD PTR [r11+96], ymm3
	vmovdqu64 YMMWORD PTR [r11+128], ymm4
	vmovdqu64 YMMWORD PTR [r11+160], ymm5
	vmovdqu64 YMMWORD PTR [r11+192], ymm6
	vmovdqu64 YMMWORD PTR [r11+224], ymm7
	vmovdqu64 YMMWORD PTR [r11+256], ymm8
	vmovdqu64 YMMWORD PTR [r11+288], ymm9
	vmovdqu64 YMMWORD PTR [r11+12928], ymm10
	vmovdqu64 YMMWORD PTR [r11+12960], ymm11
	vmovdqu64 YMMWORD PTR [r11+12992], ymm12
	vmovdqu64 YMMWORD PTR [r11+13024], ymm13
	vmovdqu64 YMMWORD PTR [r11+13056], ymm14
	vmovdqu64 YMMWORD PTR [r11+13088], ymm15
	vmovdqu64 YMMWORD PTR [r11+13120], ymm16
	vmovdqu64 YMMWORD PTR [r11+13152], ymm17
	vmovdqu64 YMMWORD PTR [r11+13184], ymm18
	vmovdqu64 YMMWORD PTR [r11+13216], ymm19
	movabs r12, 4503599627370495
	mov edx, 0
	mov esi, 0
	add rdx, QWORD PTR [r11]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+12928]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+12928], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+32]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+32], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+12960]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+12960], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+64]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+64], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+12992]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+12992], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+96]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+96], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13024]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13024], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+128]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+128], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13056]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13056], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+160]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+160], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13088]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13088], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+192]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+192], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13120]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13120], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+224]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+224], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13152]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13152], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+256]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+256], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13184]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13184], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+288]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+288], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13216]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13216], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+8]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+8], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+12936]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+12936], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+40]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+40], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+12968]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+12968], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+72]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+72], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13000]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13000], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+104]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+104], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13032]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13032], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+136]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+136], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13064]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13064], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+168]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+168], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13096]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13096], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+200]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+200], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13128]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13128], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+232]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+232], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13160]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13160], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+264]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+264], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13192]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13192], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+296]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+296], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13224]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13224], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+16]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+16], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+12944]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+12944], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+48]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+48], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+12976]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+12976], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+80]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+80], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13008]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13008], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+112]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+112], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13040]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13040], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+144]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+144], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13072]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13072], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+176]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+176], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13104]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13104], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+208]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+208], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13136]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13136], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+240]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+240], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13168]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13168], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+272]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+272], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13200]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13200], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+304]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+304], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13232]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13232], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+24]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+24], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+12952]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+12952], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+56]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+56], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+12984]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+12984], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+88]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+88], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13016]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13016], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+120]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+120], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13048]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13048], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+152]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+152], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13080]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13080], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+184]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+184], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13112]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13112], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+216]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+216], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13144]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13144], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+248]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+248], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13176]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13176], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+280]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+280], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13208]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13208], rcx
	shr rsi, 52
	add rdx, QWORD PTR [r11+312]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+312], rax
	shr rdx, 52
	add rsi, QWORD PTR [r11+13240]
	mov rcx, rsi
	and rcx, r12
	mov QWORD PTR [r11+13240], rcx
	shr rsi, 52
	ret
	.cfi_endproc
	.p2align 6
