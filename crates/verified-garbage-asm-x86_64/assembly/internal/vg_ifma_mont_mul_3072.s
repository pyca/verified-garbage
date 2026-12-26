// The functions of `src/internal/vg_ifma_mont_mul_3072.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ifma_mont_mul_3072:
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
20:
	mov rax, QWORD PTR [r9]
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vpmadd52luq ymm0, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm1, ymm15, YMMWORD PTR [r8+32]
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm0, YMMWORD PTR [r10+480]
	vpbroadcastq ymm16, xmm18
	vpmadd52huq ymm1, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r10+32]
	vpsrlq ymm18, ymm0, 52
	vmovq xmm18, xmm18
	vpaddq ymm1, ymm1, ymm18
	valignq ymm0, ymm17, ymm0, 1
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm15, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm15, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm15, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm15, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm15, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm15, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r10+96]
	vpmadd52luq ymm5, ymm15, YMMWORD PTR [r8+160]
	vpmadd52huq ymm5, ymm15, YMMWORD PTR [r8+128]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r10+160]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r10+128]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r8+192]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r8+160]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r10+192]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r10+160]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r8+224]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r8+192]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r10+224]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r10+192]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r8+256]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r8+224]
	vpmadd52luq ymm8, ymm16, YMMWORD PTR [r10+256]
	vpmadd52huq ymm8, ymm16, YMMWORD PTR [r10+224]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r8+288]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r8+256]
	vpmadd52luq ymm9, ymm16, YMMWORD PTR [r10+288]
	vpmadd52huq ymm9, ymm16, YMMWORD PTR [r10+256]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r8+320]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r8+288]
	vpmadd52luq ymm10, ymm16, YMMWORD PTR [r10+320]
	vpmadd52huq ymm10, ymm16, YMMWORD PTR [r10+288]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r8+352]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r8+320]
	vpmadd52luq ymm11, ymm16, YMMWORD PTR [r10+352]
	vpmadd52huq ymm11, ymm16, YMMWORD PTR [r10+320]
	vpmadd52luq ymm12, ymm15, YMMWORD PTR [r8+384]
	vpmadd52huq ymm12, ymm15, YMMWORD PTR [r8+352]
	vpmadd52luq ymm12, ymm16, YMMWORD PTR [r10+384]
	vpmadd52huq ymm12, ymm16, YMMWORD PTR [r10+352]
	vpmadd52luq ymm13, ymm15, YMMWORD PTR [r8+416]
	vpmadd52huq ymm13, ymm15, YMMWORD PTR [r8+384]
	vpmadd52luq ymm13, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm13, ymm16, YMMWORD PTR [r10+384]
	vpmadd52luq ymm14, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm14, ymm15, YMMWORD PTR [r8+416]
	vpmadd52luq ymm14, ymm16, YMMWORD PTR [r10+448]
	vpmadd52huq ymm14, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm0, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r10+448]
	mov rax, QWORD PTR [r9+32]
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vpmadd52luq ymm1, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm2, ymm15, YMMWORD PTR [r8+32]
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm1, YMMWORD PTR [r10+480]
	vpbroadcastq ymm16, xmm18
	vpmadd52huq ymm2, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r10+32]
	vpsrlq ymm18, ymm1, 52
	vmovq xmm18, xmm18
	vpaddq ymm2, ymm2, ymm18
	valignq ymm1, ymm17, ymm1, 1
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm15, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm15, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm15, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm15, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r10+64]
	vpmadd52luq ymm5, ymm15, YMMWORD PTR [r8+128]
	vpmadd52huq ymm5, ymm15, YMMWORD PTR [r8+96]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r10+128]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r10+96]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r8+160]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r8+128]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r10+160]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r10+128]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r8+192]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r8+160]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r10+192]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r10+160]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r8+224]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r8+192]
	vpmadd52luq ymm8, ymm16, YMMWORD PTR [r10+224]
	vpmadd52huq ymm8, ymm16, YMMWORD PTR [r10+192]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r8+256]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r8+224]
	vpmadd52luq ymm9, ymm16, YMMWORD PTR [r10+256]
	vpmadd52huq ymm9, ymm16, YMMWORD PTR [r10+224]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r8+288]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r8+256]
	vpmadd52luq ymm10, ymm16, YMMWORD PTR [r10+288]
	vpmadd52huq ymm10, ymm16, YMMWORD PTR [r10+256]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r8+320]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r8+288]
	vpmadd52luq ymm11, ymm16, YMMWORD PTR [r10+320]
	vpmadd52huq ymm11, ymm16, YMMWORD PTR [r10+288]
	vpmadd52luq ymm12, ymm15, YMMWORD PTR [r8+352]
	vpmadd52huq ymm12, ymm15, YMMWORD PTR [r8+320]
	vpmadd52luq ymm12, ymm16, YMMWORD PTR [r10+352]
	vpmadd52huq ymm12, ymm16, YMMWORD PTR [r10+320]
	vpmadd52luq ymm13, ymm15, YMMWORD PTR [r8+384]
	vpmadd52huq ymm13, ymm15, YMMWORD PTR [r8+352]
	vpmadd52luq ymm13, ymm16, YMMWORD PTR [r10+384]
	vpmadd52huq ymm13, ymm16, YMMWORD PTR [r10+352]
	vpmadd52luq ymm14, ymm15, YMMWORD PTR [r8+416]
	vpmadd52huq ymm14, ymm15, YMMWORD PTR [r8+384]
	vpmadd52luq ymm14, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm14, ymm16, YMMWORD PTR [r10+384]
	vpmadd52luq ymm0, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm0, ymm15, YMMWORD PTR [r8+416]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r10+448]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm1, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r10+448]
	mov rax, QWORD PTR [r9+64]
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vpmadd52luq ymm2, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm3, ymm15, YMMWORD PTR [r8+32]
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm2, YMMWORD PTR [r10+480]
	vpbroadcastq ymm16, xmm18
	vpmadd52huq ymm3, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r10+32]
	vpsrlq ymm18, ymm2, 52
	vmovq xmm18, xmm18
	vpaddq ymm3, ymm3, ymm18
	valignq ymm2, ymm17, ymm2, 1
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm15, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm15, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r10+32]
	vpmadd52luq ymm5, ymm15, YMMWORD PTR [r8+96]
	vpmadd52huq ymm5, ymm15, YMMWORD PTR [r8+64]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r10+96]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r10+64]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r8+128]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r8+96]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r10+128]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r10+96]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r8+160]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r8+128]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r10+160]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r10+128]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r8+192]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r8+160]
	vpmadd52luq ymm8, ymm16, YMMWORD PTR [r10+192]
	vpmadd52huq ymm8, ymm16, YMMWORD PTR [r10+160]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r8+224]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r8+192]
	vpmadd52luq ymm9, ymm16, YMMWORD PTR [r10+224]
	vpmadd52huq ymm9, ymm16, YMMWORD PTR [r10+192]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r8+256]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r8+224]
	vpmadd52luq ymm10, ymm16, YMMWORD PTR [r10+256]
	vpmadd52huq ymm10, ymm16, YMMWORD PTR [r10+224]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r8+288]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r8+256]
	vpmadd52luq ymm11, ymm16, YMMWORD PTR [r10+288]
	vpmadd52huq ymm11, ymm16, YMMWORD PTR [r10+256]
	vpmadd52luq ymm12, ymm15, YMMWORD PTR [r8+320]
	vpmadd52huq ymm12, ymm15, YMMWORD PTR [r8+288]
	vpmadd52luq ymm12, ymm16, YMMWORD PTR [r10+320]
	vpmadd52huq ymm12, ymm16, YMMWORD PTR [r10+288]
	vpmadd52luq ymm13, ymm15, YMMWORD PTR [r8+352]
	vpmadd52huq ymm13, ymm15, YMMWORD PTR [r8+320]
	vpmadd52luq ymm13, ymm16, YMMWORD PTR [r10+352]
	vpmadd52huq ymm13, ymm16, YMMWORD PTR [r10+320]
	vpmadd52luq ymm14, ymm15, YMMWORD PTR [r8+384]
	vpmadd52huq ymm14, ymm15, YMMWORD PTR [r8+352]
	vpmadd52luq ymm14, ymm16, YMMWORD PTR [r10+384]
	vpmadd52huq ymm14, ymm16, YMMWORD PTR [r10+352]
	vpmadd52luq ymm0, ymm15, YMMWORD PTR [r8+416]
	vpmadd52huq ymm0, ymm15, YMMWORD PTR [r8+384]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r10+384]
	vpmadd52luq ymm1, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm1, ymm15, YMMWORD PTR [r8+416]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r10+448]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm2, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r10+448]
	mov rax, QWORD PTR [r9+96]
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vpmadd52luq ymm3, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm4, ymm15, YMMWORD PTR [r8+32]
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm3, YMMWORD PTR [r10+480]
	vpbroadcastq ymm16, xmm18
	vpmadd52huq ymm4, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r10+32]
	vpsrlq ymm18, ymm3, 52
	vmovq xmm18, xmm18
	vpaddq ymm4, ymm4, ymm18
	valignq ymm3, ymm17, ymm3, 1
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm5, ymm15, YMMWORD PTR [r8+64]
	vpmadd52huq ymm5, ymm15, YMMWORD PTR [r8+32]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r10+64]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r10+32]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r8+96]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r8+64]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r10+96]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r10+64]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r8+128]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r8+96]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r10+128]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r10+96]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r8+160]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r8+128]
	vpmadd52luq ymm8, ymm16, YMMWORD PTR [r10+160]
	vpmadd52huq ymm8, ymm16, YMMWORD PTR [r10+128]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r8+192]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r8+160]
	vpmadd52luq ymm9, ymm16, YMMWORD PTR [r10+192]
	vpmadd52huq ymm9, ymm16, YMMWORD PTR [r10+160]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r8+224]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r8+192]
	vpmadd52luq ymm10, ymm16, YMMWORD PTR [r10+224]
	vpmadd52huq ymm10, ymm16, YMMWORD PTR [r10+192]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r8+256]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r8+224]
	vpmadd52luq ymm11, ymm16, YMMWORD PTR [r10+256]
	vpmadd52huq ymm11, ymm16, YMMWORD PTR [r10+224]
	vpmadd52luq ymm12, ymm15, YMMWORD PTR [r8+288]
	vpmadd52huq ymm12, ymm15, YMMWORD PTR [r8+256]
	vpmadd52luq ymm12, ymm16, YMMWORD PTR [r10+288]
	vpmadd52huq ymm12, ymm16, YMMWORD PTR [r10+256]
	vpmadd52luq ymm13, ymm15, YMMWORD PTR [r8+320]
	vpmadd52huq ymm13, ymm15, YMMWORD PTR [r8+288]
	vpmadd52luq ymm13, ymm16, YMMWORD PTR [r10+320]
	vpmadd52huq ymm13, ymm16, YMMWORD PTR [r10+288]
	vpmadd52luq ymm14, ymm15, YMMWORD PTR [r8+352]
	vpmadd52huq ymm14, ymm15, YMMWORD PTR [r8+320]
	vpmadd52luq ymm14, ymm16, YMMWORD PTR [r10+352]
	vpmadd52huq ymm14, ymm16, YMMWORD PTR [r10+320]
	vpmadd52luq ymm0, ymm15, YMMWORD PTR [r8+384]
	vpmadd52huq ymm0, ymm15, YMMWORD PTR [r8+352]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r10+384]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r10+352]
	vpmadd52luq ymm1, ymm15, YMMWORD PTR [r8+416]
	vpmadd52huq ymm1, ymm15, YMMWORD PTR [r8+384]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r10+384]
	vpmadd52luq ymm2, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm2, ymm15, YMMWORD PTR [r8+416]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r10+448]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm3, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r10+448]
	mov rax, QWORD PTR [r9+128]
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vpmadd52luq ymm4, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm5, ymm15, YMMWORD PTR [r8+32]
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm4, YMMWORD PTR [r10+480]
	vpbroadcastq ymm16, xmm18
	vpmadd52huq ymm5, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r10+32]
	vpsrlq ymm18, ymm4, 52
	vmovq xmm18, xmm18
	vpaddq ymm5, ymm5, ymm18
	valignq ymm4, ymm17, ymm4, 1
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r8+64]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r8+32]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r10+64]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r10+32]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r8+96]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r8+64]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r10+96]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r10+64]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r8+128]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r8+96]
	vpmadd52luq ymm8, ymm16, YMMWORD PTR [r10+128]
	vpmadd52huq ymm8, ymm16, YMMWORD PTR [r10+96]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r8+160]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r8+128]
	vpmadd52luq ymm9, ymm16, YMMWORD PTR [r10+160]
	vpmadd52huq ymm9, ymm16, YMMWORD PTR [r10+128]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r8+192]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r8+160]
	vpmadd52luq ymm10, ymm16, YMMWORD PTR [r10+192]
	vpmadd52huq ymm10, ymm16, YMMWORD PTR [r10+160]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r8+224]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r8+192]
	vpmadd52luq ymm11, ymm16, YMMWORD PTR [r10+224]
	vpmadd52huq ymm11, ymm16, YMMWORD PTR [r10+192]
	vpmadd52luq ymm12, ymm15, YMMWORD PTR [r8+256]
	vpmadd52huq ymm12, ymm15, YMMWORD PTR [r8+224]
	vpmadd52luq ymm12, ymm16, YMMWORD PTR [r10+256]
	vpmadd52huq ymm12, ymm16, YMMWORD PTR [r10+224]
	vpmadd52luq ymm13, ymm15, YMMWORD PTR [r8+288]
	vpmadd52huq ymm13, ymm15, YMMWORD PTR [r8+256]
	vpmadd52luq ymm13, ymm16, YMMWORD PTR [r10+288]
	vpmadd52huq ymm13, ymm16, YMMWORD PTR [r10+256]
	vpmadd52luq ymm14, ymm15, YMMWORD PTR [r8+320]
	vpmadd52huq ymm14, ymm15, YMMWORD PTR [r8+288]
	vpmadd52luq ymm14, ymm16, YMMWORD PTR [r10+320]
	vpmadd52huq ymm14, ymm16, YMMWORD PTR [r10+288]
	vpmadd52luq ymm0, ymm15, YMMWORD PTR [r8+352]
	vpmadd52huq ymm0, ymm15, YMMWORD PTR [r8+320]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r10+352]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r10+320]
	vpmadd52luq ymm1, ymm15, YMMWORD PTR [r8+384]
	vpmadd52huq ymm1, ymm15, YMMWORD PTR [r8+352]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r10+384]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r10+352]
	vpmadd52luq ymm2, ymm15, YMMWORD PTR [r8+416]
	vpmadd52huq ymm2, ymm15, YMMWORD PTR [r8+384]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r10+384]
	vpmadd52luq ymm3, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm3, ymm15, YMMWORD PTR [r8+416]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r10+448]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm4, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r10+448]
	mov rax, QWORD PTR [r9+160]
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vpmadd52luq ymm5, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r8+32]
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm5, YMMWORD PTR [r10+480]
	vpbroadcastq ymm16, xmm18
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r10+32]
	vpsrlq ymm18, ymm5, 52
	vmovq xmm18, xmm18
	vpaddq ymm6, ymm6, ymm18
	valignq ymm5, ymm17, ymm5, 1
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r8+64]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r8+32]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r10+64]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r10+32]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r8+96]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r8+64]
	vpmadd52luq ymm8, ymm16, YMMWORD PTR [r10+96]
	vpmadd52huq ymm8, ymm16, YMMWORD PTR [r10+64]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r8+128]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r8+96]
	vpmadd52luq ymm9, ymm16, YMMWORD PTR [r10+128]
	vpmadd52huq ymm9, ymm16, YMMWORD PTR [r10+96]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r8+160]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r8+128]
	vpmadd52luq ymm10, ymm16, YMMWORD PTR [r10+160]
	vpmadd52huq ymm10, ymm16, YMMWORD PTR [r10+128]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r8+192]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r8+160]
	vpmadd52luq ymm11, ymm16, YMMWORD PTR [r10+192]
	vpmadd52huq ymm11, ymm16, YMMWORD PTR [r10+160]
	vpmadd52luq ymm12, ymm15, YMMWORD PTR [r8+224]
	vpmadd52huq ymm12, ymm15, YMMWORD PTR [r8+192]
	vpmadd52luq ymm12, ymm16, YMMWORD PTR [r10+224]
	vpmadd52huq ymm12, ymm16, YMMWORD PTR [r10+192]
	vpmadd52luq ymm13, ymm15, YMMWORD PTR [r8+256]
	vpmadd52huq ymm13, ymm15, YMMWORD PTR [r8+224]
	vpmadd52luq ymm13, ymm16, YMMWORD PTR [r10+256]
	vpmadd52huq ymm13, ymm16, YMMWORD PTR [r10+224]
	vpmadd52luq ymm14, ymm15, YMMWORD PTR [r8+288]
	vpmadd52huq ymm14, ymm15, YMMWORD PTR [r8+256]
	vpmadd52luq ymm14, ymm16, YMMWORD PTR [r10+288]
	vpmadd52huq ymm14, ymm16, YMMWORD PTR [r10+256]
	vpmadd52luq ymm0, ymm15, YMMWORD PTR [r8+320]
	vpmadd52huq ymm0, ymm15, YMMWORD PTR [r8+288]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r10+320]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r10+288]
	vpmadd52luq ymm1, ymm15, YMMWORD PTR [r8+352]
	vpmadd52huq ymm1, ymm15, YMMWORD PTR [r8+320]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r10+352]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r10+320]
	vpmadd52luq ymm2, ymm15, YMMWORD PTR [r8+384]
	vpmadd52huq ymm2, ymm15, YMMWORD PTR [r8+352]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r10+384]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r10+352]
	vpmadd52luq ymm3, ymm15, YMMWORD PTR [r8+416]
	vpmadd52huq ymm3, ymm15, YMMWORD PTR [r8+384]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r10+384]
	vpmadd52luq ymm4, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm4, ymm15, YMMWORD PTR [r8+416]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r10+448]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm5, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r10+448]
	mov rax, QWORD PTR [r9+192]
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r8+32]
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm6, YMMWORD PTR [r10+480]
	vpbroadcastq ymm16, xmm18
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r10+32]
	vpsrlq ymm18, ymm6, 52
	vmovq xmm18, xmm18
	vpaddq ymm7, ymm7, ymm18
	valignq ymm6, ymm17, ymm6, 1
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r8+64]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r8+32]
	vpmadd52luq ymm8, ymm16, YMMWORD PTR [r10+64]
	vpmadd52huq ymm8, ymm16, YMMWORD PTR [r10+32]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r8+96]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r8+64]
	vpmadd52luq ymm9, ymm16, YMMWORD PTR [r10+96]
	vpmadd52huq ymm9, ymm16, YMMWORD PTR [r10+64]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r8+128]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r8+96]
	vpmadd52luq ymm10, ymm16, YMMWORD PTR [r10+128]
	vpmadd52huq ymm10, ymm16, YMMWORD PTR [r10+96]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r8+160]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r8+128]
	vpmadd52luq ymm11, ymm16, YMMWORD PTR [r10+160]
	vpmadd52huq ymm11, ymm16, YMMWORD PTR [r10+128]
	vpmadd52luq ymm12, ymm15, YMMWORD PTR [r8+192]
	vpmadd52huq ymm12, ymm15, YMMWORD PTR [r8+160]
	vpmadd52luq ymm12, ymm16, YMMWORD PTR [r10+192]
	vpmadd52huq ymm12, ymm16, YMMWORD PTR [r10+160]
	vpmadd52luq ymm13, ymm15, YMMWORD PTR [r8+224]
	vpmadd52huq ymm13, ymm15, YMMWORD PTR [r8+192]
	vpmadd52luq ymm13, ymm16, YMMWORD PTR [r10+224]
	vpmadd52huq ymm13, ymm16, YMMWORD PTR [r10+192]
	vpmadd52luq ymm14, ymm15, YMMWORD PTR [r8+256]
	vpmadd52huq ymm14, ymm15, YMMWORD PTR [r8+224]
	vpmadd52luq ymm14, ymm16, YMMWORD PTR [r10+256]
	vpmadd52huq ymm14, ymm16, YMMWORD PTR [r10+224]
	vpmadd52luq ymm0, ymm15, YMMWORD PTR [r8+288]
	vpmadd52huq ymm0, ymm15, YMMWORD PTR [r8+256]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r10+288]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r10+256]
	vpmadd52luq ymm1, ymm15, YMMWORD PTR [r8+320]
	vpmadd52huq ymm1, ymm15, YMMWORD PTR [r8+288]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r10+320]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r10+288]
	vpmadd52luq ymm2, ymm15, YMMWORD PTR [r8+352]
	vpmadd52huq ymm2, ymm15, YMMWORD PTR [r8+320]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r10+352]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r10+320]
	vpmadd52luq ymm3, ymm15, YMMWORD PTR [r8+384]
	vpmadd52huq ymm3, ymm15, YMMWORD PTR [r8+352]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r10+384]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r10+352]
	vpmadd52luq ymm4, ymm15, YMMWORD PTR [r8+416]
	vpmadd52huq ymm4, ymm15, YMMWORD PTR [r8+384]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r10+384]
	vpmadd52luq ymm5, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm5, ymm15, YMMWORD PTR [r8+416]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r10+448]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r10+448]
	mov rax, QWORD PTR [r9+224]
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r8+32]
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm7, YMMWORD PTR [r10+480]
	vpbroadcastq ymm16, xmm18
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm8, ymm16, YMMWORD PTR [r10+32]
	vpsrlq ymm18, ymm7, 52
	vmovq xmm18, xmm18
	vpaddq ymm8, ymm8, ymm18
	valignq ymm7, ymm17, ymm7, 1
	vpmadd52huq ymm8, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r8+64]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r8+32]
	vpmadd52luq ymm9, ymm16, YMMWORD PTR [r10+64]
	vpmadd52huq ymm9, ymm16, YMMWORD PTR [r10+32]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r8+96]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r8+64]
	vpmadd52luq ymm10, ymm16, YMMWORD PTR [r10+96]
	vpmadd52huq ymm10, ymm16, YMMWORD PTR [r10+64]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r8+128]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r8+96]
	vpmadd52luq ymm11, ymm16, YMMWORD PTR [r10+128]
	vpmadd52huq ymm11, ymm16, YMMWORD PTR [r10+96]
	vpmadd52luq ymm12, ymm15, YMMWORD PTR [r8+160]
	vpmadd52huq ymm12, ymm15, YMMWORD PTR [r8+128]
	vpmadd52luq ymm12, ymm16, YMMWORD PTR [r10+160]
	vpmadd52huq ymm12, ymm16, YMMWORD PTR [r10+128]
	vpmadd52luq ymm13, ymm15, YMMWORD PTR [r8+192]
	vpmadd52huq ymm13, ymm15, YMMWORD PTR [r8+160]
	vpmadd52luq ymm13, ymm16, YMMWORD PTR [r10+192]
	vpmadd52huq ymm13, ymm16, YMMWORD PTR [r10+160]
	vpmadd52luq ymm14, ymm15, YMMWORD PTR [r8+224]
	vpmadd52huq ymm14, ymm15, YMMWORD PTR [r8+192]
	vpmadd52luq ymm14, ymm16, YMMWORD PTR [r10+224]
	vpmadd52huq ymm14, ymm16, YMMWORD PTR [r10+192]
	vpmadd52luq ymm0, ymm15, YMMWORD PTR [r8+256]
	vpmadd52huq ymm0, ymm15, YMMWORD PTR [r8+224]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r10+256]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r10+224]
	vpmadd52luq ymm1, ymm15, YMMWORD PTR [r8+288]
	vpmadd52huq ymm1, ymm15, YMMWORD PTR [r8+256]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r10+288]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r10+256]
	vpmadd52luq ymm2, ymm15, YMMWORD PTR [r8+320]
	vpmadd52huq ymm2, ymm15, YMMWORD PTR [r8+288]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r10+320]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r10+288]
	vpmadd52luq ymm3, ymm15, YMMWORD PTR [r8+352]
	vpmadd52huq ymm3, ymm15, YMMWORD PTR [r8+320]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r10+352]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r10+320]
	vpmadd52luq ymm4, ymm15, YMMWORD PTR [r8+384]
	vpmadd52huq ymm4, ymm15, YMMWORD PTR [r8+352]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r10+384]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r10+352]
	vpmadd52luq ymm5, ymm15, YMMWORD PTR [r8+416]
	vpmadd52huq ymm5, ymm15, YMMWORD PTR [r8+384]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r10+384]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r8+416]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r10+448]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r10+448]
	mov rax, QWORD PTR [r9+256]
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r8+32]
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm8, YMMWORD PTR [r10+480]
	vpbroadcastq ymm16, xmm18
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm8, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm9, ymm16, YMMWORD PTR [r10+32]
	vpsrlq ymm18, ymm8, 52
	vmovq xmm18, xmm18
	vpaddq ymm9, ymm9, ymm18
	valignq ymm8, ymm17, ymm8, 1
	vpmadd52huq ymm9, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r8+64]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r8+32]
	vpmadd52luq ymm10, ymm16, YMMWORD PTR [r10+64]
	vpmadd52huq ymm10, ymm16, YMMWORD PTR [r10+32]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r8+96]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r8+64]
	vpmadd52luq ymm11, ymm16, YMMWORD PTR [r10+96]
	vpmadd52huq ymm11, ymm16, YMMWORD PTR [r10+64]
	vpmadd52luq ymm12, ymm15, YMMWORD PTR [r8+128]
	vpmadd52huq ymm12, ymm15, YMMWORD PTR [r8+96]
	vpmadd52luq ymm12, ymm16, YMMWORD PTR [r10+128]
	vpmadd52huq ymm12, ymm16, YMMWORD PTR [r10+96]
	vpmadd52luq ymm13, ymm15, YMMWORD PTR [r8+160]
	vpmadd52huq ymm13, ymm15, YMMWORD PTR [r8+128]
	vpmadd52luq ymm13, ymm16, YMMWORD PTR [r10+160]
	vpmadd52huq ymm13, ymm16, YMMWORD PTR [r10+128]
	vpmadd52luq ymm14, ymm15, YMMWORD PTR [r8+192]
	vpmadd52huq ymm14, ymm15, YMMWORD PTR [r8+160]
	vpmadd52luq ymm14, ymm16, YMMWORD PTR [r10+192]
	vpmadd52huq ymm14, ymm16, YMMWORD PTR [r10+160]
	vpmadd52luq ymm0, ymm15, YMMWORD PTR [r8+224]
	vpmadd52huq ymm0, ymm15, YMMWORD PTR [r8+192]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r10+224]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r10+192]
	vpmadd52luq ymm1, ymm15, YMMWORD PTR [r8+256]
	vpmadd52huq ymm1, ymm15, YMMWORD PTR [r8+224]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r10+256]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r10+224]
	vpmadd52luq ymm2, ymm15, YMMWORD PTR [r8+288]
	vpmadd52huq ymm2, ymm15, YMMWORD PTR [r8+256]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r10+288]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r10+256]
	vpmadd52luq ymm3, ymm15, YMMWORD PTR [r8+320]
	vpmadd52huq ymm3, ymm15, YMMWORD PTR [r8+288]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r10+320]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r10+288]
	vpmadd52luq ymm4, ymm15, YMMWORD PTR [r8+352]
	vpmadd52huq ymm4, ymm15, YMMWORD PTR [r8+320]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r10+352]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r10+320]
	vpmadd52luq ymm5, ymm15, YMMWORD PTR [r8+384]
	vpmadd52huq ymm5, ymm15, YMMWORD PTR [r8+352]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r10+384]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r10+352]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r8+416]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r8+384]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r10+384]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r8+416]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r10+448]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm8, ymm16, YMMWORD PTR [r10+448]
	mov rax, QWORD PTR [r9+288]
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r8+32]
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm9, YMMWORD PTR [r10+480]
	vpbroadcastq ymm16, xmm18
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm9, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm10, ymm16, YMMWORD PTR [r10+32]
	vpsrlq ymm18, ymm9, 52
	vmovq xmm18, xmm18
	vpaddq ymm10, ymm10, ymm18
	valignq ymm9, ymm17, ymm9, 1
	vpmadd52huq ymm10, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r8+64]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r8+32]
	vpmadd52luq ymm11, ymm16, YMMWORD PTR [r10+64]
	vpmadd52huq ymm11, ymm16, YMMWORD PTR [r10+32]
	vpmadd52luq ymm12, ymm15, YMMWORD PTR [r8+96]
	vpmadd52huq ymm12, ymm15, YMMWORD PTR [r8+64]
	vpmadd52luq ymm12, ymm16, YMMWORD PTR [r10+96]
	vpmadd52huq ymm12, ymm16, YMMWORD PTR [r10+64]
	vpmadd52luq ymm13, ymm15, YMMWORD PTR [r8+128]
	vpmadd52huq ymm13, ymm15, YMMWORD PTR [r8+96]
	vpmadd52luq ymm13, ymm16, YMMWORD PTR [r10+128]
	vpmadd52huq ymm13, ymm16, YMMWORD PTR [r10+96]
	vpmadd52luq ymm14, ymm15, YMMWORD PTR [r8+160]
	vpmadd52huq ymm14, ymm15, YMMWORD PTR [r8+128]
	vpmadd52luq ymm14, ymm16, YMMWORD PTR [r10+160]
	vpmadd52huq ymm14, ymm16, YMMWORD PTR [r10+128]
	vpmadd52luq ymm0, ymm15, YMMWORD PTR [r8+192]
	vpmadd52huq ymm0, ymm15, YMMWORD PTR [r8+160]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r10+192]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r10+160]
	vpmadd52luq ymm1, ymm15, YMMWORD PTR [r8+224]
	vpmadd52huq ymm1, ymm15, YMMWORD PTR [r8+192]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r10+224]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r10+192]
	vpmadd52luq ymm2, ymm15, YMMWORD PTR [r8+256]
	vpmadd52huq ymm2, ymm15, YMMWORD PTR [r8+224]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r10+256]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r10+224]
	vpmadd52luq ymm3, ymm15, YMMWORD PTR [r8+288]
	vpmadd52huq ymm3, ymm15, YMMWORD PTR [r8+256]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r10+288]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r10+256]
	vpmadd52luq ymm4, ymm15, YMMWORD PTR [r8+320]
	vpmadd52huq ymm4, ymm15, YMMWORD PTR [r8+288]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r10+320]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r10+288]
	vpmadd52luq ymm5, ymm15, YMMWORD PTR [r8+352]
	vpmadd52huq ymm5, ymm15, YMMWORD PTR [r8+320]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r10+352]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r10+320]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r8+384]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r8+352]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r10+384]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r10+352]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r8+416]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r8+384]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r10+384]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r8+416]
	vpmadd52luq ymm8, ymm16, YMMWORD PTR [r10+448]
	vpmadd52huq ymm8, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm9, ymm16, YMMWORD PTR [r10+448]
	mov rax, QWORD PTR [r9+320]
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r8+32]
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm10, YMMWORD PTR [r10+480]
	vpbroadcastq ymm16, xmm18
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm10, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm11, ymm16, YMMWORD PTR [r10+32]
	vpsrlq ymm18, ymm10, 52
	vmovq xmm18, xmm18
	vpaddq ymm11, ymm11, ymm18
	valignq ymm10, ymm17, ymm10, 1
	vpmadd52huq ymm11, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm12, ymm15, YMMWORD PTR [r8+64]
	vpmadd52huq ymm12, ymm15, YMMWORD PTR [r8+32]
	vpmadd52luq ymm12, ymm16, YMMWORD PTR [r10+64]
	vpmadd52huq ymm12, ymm16, YMMWORD PTR [r10+32]
	vpmadd52luq ymm13, ymm15, YMMWORD PTR [r8+96]
	vpmadd52huq ymm13, ymm15, YMMWORD PTR [r8+64]
	vpmadd52luq ymm13, ymm16, YMMWORD PTR [r10+96]
	vpmadd52huq ymm13, ymm16, YMMWORD PTR [r10+64]
	vpmadd52luq ymm14, ymm15, YMMWORD PTR [r8+128]
	vpmadd52huq ymm14, ymm15, YMMWORD PTR [r8+96]
	vpmadd52luq ymm14, ymm16, YMMWORD PTR [r10+128]
	vpmadd52huq ymm14, ymm16, YMMWORD PTR [r10+96]
	vpmadd52luq ymm0, ymm15, YMMWORD PTR [r8+160]
	vpmadd52huq ymm0, ymm15, YMMWORD PTR [r8+128]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r10+160]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r10+128]
	vpmadd52luq ymm1, ymm15, YMMWORD PTR [r8+192]
	vpmadd52huq ymm1, ymm15, YMMWORD PTR [r8+160]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r10+192]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r10+160]
	vpmadd52luq ymm2, ymm15, YMMWORD PTR [r8+224]
	vpmadd52huq ymm2, ymm15, YMMWORD PTR [r8+192]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r10+224]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r10+192]
	vpmadd52luq ymm3, ymm15, YMMWORD PTR [r8+256]
	vpmadd52huq ymm3, ymm15, YMMWORD PTR [r8+224]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r10+256]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r10+224]
	vpmadd52luq ymm4, ymm15, YMMWORD PTR [r8+288]
	vpmadd52huq ymm4, ymm15, YMMWORD PTR [r8+256]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r10+288]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r10+256]
	vpmadd52luq ymm5, ymm15, YMMWORD PTR [r8+320]
	vpmadd52huq ymm5, ymm15, YMMWORD PTR [r8+288]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r10+320]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r10+288]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r8+352]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r8+320]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r10+352]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r10+320]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r8+384]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r8+352]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r10+384]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r10+352]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r8+416]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r8+384]
	vpmadd52luq ymm8, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm8, ymm16, YMMWORD PTR [r10+384]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r8+416]
	vpmadd52luq ymm9, ymm16, YMMWORD PTR [r10+448]
	vpmadd52huq ymm9, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm10, ymm16, YMMWORD PTR [r10+448]
	mov rax, QWORD PTR [r9+352]
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm12, ymm15, YMMWORD PTR [r8+32]
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm11, YMMWORD PTR [r10+480]
	vpbroadcastq ymm16, xmm18
	vpmadd52huq ymm12, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm11, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm12, ymm16, YMMWORD PTR [r10+32]
	vpsrlq ymm18, ymm11, 52
	vmovq xmm18, xmm18
	vpaddq ymm12, ymm12, ymm18
	valignq ymm11, ymm17, ymm11, 1
	vpmadd52huq ymm12, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm13, ymm15, YMMWORD PTR [r8+64]
	vpmadd52huq ymm13, ymm15, YMMWORD PTR [r8+32]
	vpmadd52luq ymm13, ymm16, YMMWORD PTR [r10+64]
	vpmadd52huq ymm13, ymm16, YMMWORD PTR [r10+32]
	vpmadd52luq ymm14, ymm15, YMMWORD PTR [r8+96]
	vpmadd52huq ymm14, ymm15, YMMWORD PTR [r8+64]
	vpmadd52luq ymm14, ymm16, YMMWORD PTR [r10+96]
	vpmadd52huq ymm14, ymm16, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm15, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm15, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r10+96]
	vpmadd52luq ymm1, ymm15, YMMWORD PTR [r8+160]
	vpmadd52huq ymm1, ymm15, YMMWORD PTR [r8+128]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r10+160]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r10+128]
	vpmadd52luq ymm2, ymm15, YMMWORD PTR [r8+192]
	vpmadd52huq ymm2, ymm15, YMMWORD PTR [r8+160]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r10+192]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r10+160]
	vpmadd52luq ymm3, ymm15, YMMWORD PTR [r8+224]
	vpmadd52huq ymm3, ymm15, YMMWORD PTR [r8+192]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r10+224]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r10+192]
	vpmadd52luq ymm4, ymm15, YMMWORD PTR [r8+256]
	vpmadd52huq ymm4, ymm15, YMMWORD PTR [r8+224]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r10+256]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r10+224]
	vpmadd52luq ymm5, ymm15, YMMWORD PTR [r8+288]
	vpmadd52huq ymm5, ymm15, YMMWORD PTR [r8+256]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r10+288]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r10+256]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r8+320]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r8+288]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r10+320]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r10+288]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r8+352]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r8+320]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r10+352]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r10+320]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r8+384]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r8+352]
	vpmadd52luq ymm8, ymm16, YMMWORD PTR [r10+384]
	vpmadd52huq ymm8, ymm16, YMMWORD PTR [r10+352]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r8+416]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r8+384]
	vpmadd52luq ymm9, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm9, ymm16, YMMWORD PTR [r10+384]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r8+416]
	vpmadd52luq ymm10, ymm16, YMMWORD PTR [r10+448]
	vpmadd52huq ymm10, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm11, ymm16, YMMWORD PTR [r10+448]
	mov rax, QWORD PTR [r9+384]
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vpmadd52luq ymm12, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm13, ymm15, YMMWORD PTR [r8+32]
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm12, YMMWORD PTR [r10+480]
	vpbroadcastq ymm16, xmm18
	vpmadd52huq ymm13, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm12, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm13, ymm16, YMMWORD PTR [r10+32]
	vpsrlq ymm18, ymm12, 52
	vmovq xmm18, xmm18
	vpaddq ymm13, ymm13, ymm18
	valignq ymm12, ymm17, ymm12, 1
	vpmadd52huq ymm13, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm14, ymm15, YMMWORD PTR [r8+64]
	vpmadd52huq ymm14, ymm15, YMMWORD PTR [r8+32]
	vpmadd52luq ymm14, ymm16, YMMWORD PTR [r10+64]
	vpmadd52huq ymm14, ymm16, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm15, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm15, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm15, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm15, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r10+96]
	vpmadd52luq ymm2, ymm15, YMMWORD PTR [r8+160]
	vpmadd52huq ymm2, ymm15, YMMWORD PTR [r8+128]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r10+160]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r10+128]
	vpmadd52luq ymm3, ymm15, YMMWORD PTR [r8+192]
	vpmadd52huq ymm3, ymm15, YMMWORD PTR [r8+160]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r10+192]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r10+160]
	vpmadd52luq ymm4, ymm15, YMMWORD PTR [r8+224]
	vpmadd52huq ymm4, ymm15, YMMWORD PTR [r8+192]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r10+224]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r10+192]
	vpmadd52luq ymm5, ymm15, YMMWORD PTR [r8+256]
	vpmadd52huq ymm5, ymm15, YMMWORD PTR [r8+224]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r10+256]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r10+224]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r8+288]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r8+256]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r10+288]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r10+256]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r8+320]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r8+288]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r10+320]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r10+288]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r8+352]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r8+320]
	vpmadd52luq ymm8, ymm16, YMMWORD PTR [r10+352]
	vpmadd52huq ymm8, ymm16, YMMWORD PTR [r10+320]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r8+384]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r8+352]
	vpmadd52luq ymm9, ymm16, YMMWORD PTR [r10+384]
	vpmadd52huq ymm9, ymm16, YMMWORD PTR [r10+352]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r8+416]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r8+384]
	vpmadd52luq ymm10, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm10, ymm16, YMMWORD PTR [r10+384]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r8+416]
	vpmadd52luq ymm11, ymm16, YMMWORD PTR [r10+448]
	vpmadd52huq ymm11, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm12, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm12, ymm16, YMMWORD PTR [r10+448]
	mov rax, QWORD PTR [r9+416]
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vpmadd52luq ymm13, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm14, ymm15, YMMWORD PTR [r8+32]
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm13, YMMWORD PTR [r10+480]
	vpbroadcastq ymm16, xmm18
	vpmadd52huq ymm14, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm13, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm14, ymm16, YMMWORD PTR [r10+32]
	vpsrlq ymm18, ymm13, 52
	vmovq xmm18, xmm18
	vpaddq ymm14, ymm14, ymm18
	valignq ymm13, ymm17, ymm13, 1
	vpmadd52huq ymm14, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm15, YMMWORD PTR [r8+64]
	vpmadd52huq ymm0, ymm15, YMMWORD PTR [r8+32]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r10+64]
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r10+32]
	vpmadd52luq ymm1, ymm15, YMMWORD PTR [r8+96]
	vpmadd52huq ymm1, ymm15, YMMWORD PTR [r8+64]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r10+64]
	vpmadd52luq ymm2, ymm15, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm15, YMMWORD PTR [r8+96]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r10+128]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r10+96]
	vpmadd52luq ymm3, ymm15, YMMWORD PTR [r8+160]
	vpmadd52huq ymm3, ymm15, YMMWORD PTR [r8+128]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r10+160]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r10+128]
	vpmadd52luq ymm4, ymm15, YMMWORD PTR [r8+192]
	vpmadd52huq ymm4, ymm15, YMMWORD PTR [r8+160]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r10+192]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r10+160]
	vpmadd52luq ymm5, ymm15, YMMWORD PTR [r8+224]
	vpmadd52huq ymm5, ymm15, YMMWORD PTR [r8+192]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r10+224]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r10+192]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r8+256]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r8+224]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r10+256]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r10+224]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r8+288]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r8+256]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r10+288]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r10+256]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r8+320]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r8+288]
	vpmadd52luq ymm8, ymm16, YMMWORD PTR [r10+320]
	vpmadd52huq ymm8, ymm16, YMMWORD PTR [r10+288]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r8+352]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r8+320]
	vpmadd52luq ymm9, ymm16, YMMWORD PTR [r10+352]
	vpmadd52huq ymm9, ymm16, YMMWORD PTR [r10+320]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r8+384]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r8+352]
	vpmadd52luq ymm10, ymm16, YMMWORD PTR [r10+384]
	vpmadd52huq ymm10, ymm16, YMMWORD PTR [r10+352]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r8+416]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r8+384]
	vpmadd52luq ymm11, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm11, ymm16, YMMWORD PTR [r10+384]
	vpmadd52luq ymm12, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm12, ymm15, YMMWORD PTR [r8+416]
	vpmadd52luq ymm12, ymm16, YMMWORD PTR [r10+448]
	vpmadd52huq ymm12, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm13, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm13, ymm16, YMMWORD PTR [r10+448]
	mov rax, QWORD PTR [r9+448]
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vpmadd52luq ymm14, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm0, ymm15, YMMWORD PTR [r8+32]
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm14, YMMWORD PTR [r10+480]
	vpbroadcastq ymm16, xmm18
	vpmadd52huq ymm0, ymm15, YMMWORD PTR [r8]
	vpmadd52luq ymm14, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm16, YMMWORD PTR [r10+32]
	vpsrlq ymm18, ymm14, 52
	vmovq xmm18, xmm18
	vpaddq ymm0, ymm0, ymm18
	valignq ymm14, ymm17, ymm14, 1
	vpmadd52huq ymm0, ymm16, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm15, YMMWORD PTR [r8+64]
	vpmadd52huq ymm1, ymm15, YMMWORD PTR [r8+32]
	vpmadd52luq ymm1, ymm16, YMMWORD PTR [r10+64]
	vpmadd52huq ymm1, ymm16, YMMWORD PTR [r10+32]
	vpmadd52luq ymm2, ymm15, YMMWORD PTR [r8+96]
	vpmadd52huq ymm2, ymm15, YMMWORD PTR [r8+64]
	vpmadd52luq ymm2, ymm16, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm16, YMMWORD PTR [r10+64]
	vpmadd52luq ymm3, ymm15, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm15, YMMWORD PTR [r8+96]
	vpmadd52luq ymm3, ymm16, YMMWORD PTR [r10+128]
	vpmadd52huq ymm3, ymm16, YMMWORD PTR [r10+96]
	vpmadd52luq ymm4, ymm15, YMMWORD PTR [r8+160]
	vpmadd52huq ymm4, ymm15, YMMWORD PTR [r8+128]
	vpmadd52luq ymm4, ymm16, YMMWORD PTR [r10+160]
	vpmadd52huq ymm4, ymm16, YMMWORD PTR [r10+128]
	vpmadd52luq ymm5, ymm15, YMMWORD PTR [r8+192]
	vpmadd52huq ymm5, ymm15, YMMWORD PTR [r8+160]
	vpmadd52luq ymm5, ymm16, YMMWORD PTR [r10+192]
	vpmadd52huq ymm5, ymm16, YMMWORD PTR [r10+160]
	vpmadd52luq ymm6, ymm15, YMMWORD PTR [r8+224]
	vpmadd52huq ymm6, ymm15, YMMWORD PTR [r8+192]
	vpmadd52luq ymm6, ymm16, YMMWORD PTR [r10+224]
	vpmadd52huq ymm6, ymm16, YMMWORD PTR [r10+192]
	vpmadd52luq ymm7, ymm15, YMMWORD PTR [r8+256]
	vpmadd52huq ymm7, ymm15, YMMWORD PTR [r8+224]
	vpmadd52luq ymm7, ymm16, YMMWORD PTR [r10+256]
	vpmadd52huq ymm7, ymm16, YMMWORD PTR [r10+224]
	vpmadd52luq ymm8, ymm15, YMMWORD PTR [r8+288]
	vpmadd52huq ymm8, ymm15, YMMWORD PTR [r8+256]
	vpmadd52luq ymm8, ymm16, YMMWORD PTR [r10+288]
	vpmadd52huq ymm8, ymm16, YMMWORD PTR [r10+256]
	vpmadd52luq ymm9, ymm15, YMMWORD PTR [r8+320]
	vpmadd52huq ymm9, ymm15, YMMWORD PTR [r8+288]
	vpmadd52luq ymm9, ymm16, YMMWORD PTR [r10+320]
	vpmadd52huq ymm9, ymm16, YMMWORD PTR [r10+288]
	vpmadd52luq ymm10, ymm15, YMMWORD PTR [r8+352]
	vpmadd52huq ymm10, ymm15, YMMWORD PTR [r8+320]
	vpmadd52luq ymm10, ymm16, YMMWORD PTR [r10+352]
	vpmadd52huq ymm10, ymm16, YMMWORD PTR [r10+320]
	vpmadd52luq ymm11, ymm15, YMMWORD PTR [r8+384]
	vpmadd52huq ymm11, ymm15, YMMWORD PTR [r8+352]
	vpmadd52luq ymm11, ymm16, YMMWORD PTR [r10+384]
	vpmadd52huq ymm11, ymm16, YMMWORD PTR [r10+352]
	vpmadd52luq ymm12, ymm15, YMMWORD PTR [r8+416]
	vpmadd52huq ymm12, ymm15, YMMWORD PTR [r8+384]
	vpmadd52luq ymm12, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm12, ymm16, YMMWORD PTR [r10+384]
	vpmadd52luq ymm13, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm13, ymm15, YMMWORD PTR [r8+416]
	vpmadd52luq ymm13, ymm16, YMMWORD PTR [r10+448]
	vpmadd52huq ymm13, ymm16, YMMWORD PTR [r10+416]
	vpmadd52huq ymm14, ymm15, YMMWORD PTR [r8+448]
	vpmadd52huq ymm14, ymm16, YMMWORD PTR [r10+448]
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
	vmovdqu64 YMMWORD PTR [r11+320], ymm10
	vmovdqu64 YMMWORD PTR [r11+352], ymm11
	vmovdqu64 YMMWORD PTR [r11+384], ymm12
	vmovdqu64 YMMWORD PTR [r11+416], ymm13
	vmovdqu64 YMMWORD PTR [r11+448], ymm14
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
	add rdx, QWORD PTR [r11+256]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+256], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+288]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+288], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+320]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+320], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+352]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+352], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+384]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+384], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+416]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+416], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+448]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+448], rax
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
	add rdx, QWORD PTR [r11+264]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+264], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+296]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+296], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+328]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+328], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+360]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+360], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+392]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+392], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+424]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+424], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+456]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+456], rax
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
	add rdx, QWORD PTR [r11+272]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+272], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+304]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+304], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+336]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+336], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+368]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+368], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+400]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+400], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+432]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+432], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+464]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+464], rax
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
	add rdx, QWORD PTR [r11+280]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+280], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+312]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+312], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+344]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+344], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+376]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+376], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+408]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+408], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+440]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+440], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+472]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+472], rax
	shr rdx, 52
	ret
	.cfi_endproc
	.p2align 6
