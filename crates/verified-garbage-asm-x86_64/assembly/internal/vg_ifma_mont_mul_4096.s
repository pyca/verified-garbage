// The functions of `src/internal/vg_ifma_mont_mul_4096.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ifma_mont_mul_4096:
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
20:
	mov rax, QWORD PTR [r9]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm0, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm0, 52
	vmovq xmm23, xmm23
	vpaddq ymm1, ymm1, ymm23
	valignq ymm0, ymm22, ymm0, 1
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+32]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm1, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm1, 52
	vmovq xmm23, xmm23
	vpaddq ymm2, ymm2, ymm23
	valignq ymm1, ymm22, ymm1, 1
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+64]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm2, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm2, 52
	vmovq xmm23, xmm23
	vpaddq ymm3, ymm3, ymm23
	valignq ymm2, ymm22, ymm2, 1
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+96]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm3, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm3, 52
	vmovq xmm23, xmm23
	vpaddq ymm4, ymm4, ymm23
	valignq ymm3, ymm22, ymm3, 1
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+128]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm4, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm4, 52
	vmovq xmm23, xmm23
	vpaddq ymm5, ymm5, ymm23
	valignq ymm4, ymm22, ymm4, 1
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+160]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm5, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm5, 52
	vmovq xmm23, xmm23
	vpaddq ymm6, ymm6, ymm23
	valignq ymm5, ymm22, ymm5, 1
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+192]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm6, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm6, 52
	vmovq xmm23, xmm23
	vpaddq ymm7, ymm7, ymm23
	valignq ymm6, ymm22, ymm6, 1
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+224]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm7, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm7, 52
	vmovq xmm23, xmm23
	vpaddq ymm8, ymm8, ymm23
	valignq ymm7, ymm22, ymm7, 1
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+256]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm8, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm8, 52
	vmovq xmm23, xmm23
	vpaddq ymm9, ymm9, ymm23
	valignq ymm8, ymm22, ymm8, 1
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+288]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm9, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm9, 52
	vmovq xmm23, xmm23
	vpaddq ymm10, ymm10, ymm23
	valignq ymm9, ymm22, ymm9, 1
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+320]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm10, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm10, 52
	vmovq xmm23, xmm23
	vpaddq ymm11, ymm11, ymm23
	valignq ymm10, ymm22, ymm10, 1
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+352]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm11, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm11, 52
	vmovq xmm23, xmm23
	vpaddq ymm12, ymm12, ymm23
	valignq ymm11, ymm22, ymm11, 1
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+384]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm12, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm12, 52
	vmovq xmm23, xmm23
	vpaddq ymm13, ymm13, ymm23
	valignq ymm12, ymm22, ymm12, 1
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+416]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm13, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm13, 52
	vmovq xmm23, xmm23
	vpaddq ymm14, ymm14, ymm23
	valignq ymm13, ymm22, ymm13, 1
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+448]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm14, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm14, 52
	vmovq xmm23, xmm23
	vpaddq ymm15, ymm15, ymm23
	valignq ymm14, ymm22, ymm14, 1
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+480]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm15, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm15, 52
	vmovq xmm23, xmm23
	vpaddq ymm16, ymm16, ymm23
	valignq ymm15, ymm22, ymm15, 1
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+512]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm16, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm16, 52
	vmovq xmm23, xmm23
	vpaddq ymm17, ymm17, ymm23
	valignq ymm16, ymm22, ymm16, 1
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+544]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm17, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm17, 52
	vmovq xmm23, xmm23
	vpaddq ymm18, ymm18, ymm23
	valignq ymm17, ymm22, ymm17, 1
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+576]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm18, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm18, 52
	vmovq xmm23, xmm23
	vpaddq ymm19, ymm19, ymm23
	valignq ymm18, ymm22, ymm18, 1
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+608]
	mov rax, QWORD PTR [r9+608]
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vpmadd52luq ymm19, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm0, ymm20, YMMWORD PTR [r8+32]
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm19, YMMWORD PTR [r10+640]
	vpbroadcastq ymm21, xmm23
	vpmadd52huq ymm0, ymm20, YMMWORD PTR [r8]
	vpmadd52luq ymm19, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm0, ymm21, YMMWORD PTR [r10+32]
	vpsrlq ymm23, ymm19, 52
	vmovq xmm23, xmm23
	vpaddq ymm0, ymm0, ymm23
	valignq ymm19, ymm22, ymm19, 1
	vpmadd52huq ymm0, ymm21, YMMWORD PTR [r10]
	vpmadd52luq ymm1, ymm20, YMMWORD PTR [r8+64]
	vpmadd52huq ymm1, ymm20, YMMWORD PTR [r8+32]
	vpmadd52luq ymm1, ymm21, YMMWORD PTR [r10+64]
	vpmadd52huq ymm1, ymm21, YMMWORD PTR [r10+32]
	vpmadd52luq ymm2, ymm20, YMMWORD PTR [r8+96]
	vpmadd52huq ymm2, ymm20, YMMWORD PTR [r8+64]
	vpmadd52luq ymm2, ymm21, YMMWORD PTR [r10+96]
	vpmadd52huq ymm2, ymm21, YMMWORD PTR [r10+64]
	vpmadd52luq ymm3, ymm20, YMMWORD PTR [r8+128]
	vpmadd52huq ymm3, ymm20, YMMWORD PTR [r8+96]
	vpmadd52luq ymm3, ymm21, YMMWORD PTR [r10+128]
	vpmadd52huq ymm3, ymm21, YMMWORD PTR [r10+96]
	vpmadd52luq ymm4, ymm20, YMMWORD PTR [r8+160]
	vpmadd52huq ymm4, ymm20, YMMWORD PTR [r8+128]
	vpmadd52luq ymm4, ymm21, YMMWORD PTR [r10+160]
	vpmadd52huq ymm4, ymm21, YMMWORD PTR [r10+128]
	vpmadd52luq ymm5, ymm20, YMMWORD PTR [r8+192]
	vpmadd52huq ymm5, ymm20, YMMWORD PTR [r8+160]
	vpmadd52luq ymm5, ymm21, YMMWORD PTR [r10+192]
	vpmadd52huq ymm5, ymm21, YMMWORD PTR [r10+160]
	vpmadd52luq ymm6, ymm20, YMMWORD PTR [r8+224]
	vpmadd52huq ymm6, ymm20, YMMWORD PTR [r8+192]
	vpmadd52luq ymm6, ymm21, YMMWORD PTR [r10+224]
	vpmadd52huq ymm6, ymm21, YMMWORD PTR [r10+192]
	vpmadd52luq ymm7, ymm20, YMMWORD PTR [r8+256]
	vpmadd52huq ymm7, ymm20, YMMWORD PTR [r8+224]
	vpmadd52luq ymm7, ymm21, YMMWORD PTR [r10+256]
	vpmadd52huq ymm7, ymm21, YMMWORD PTR [r10+224]
	vpmadd52luq ymm8, ymm20, YMMWORD PTR [r8+288]
	vpmadd52huq ymm8, ymm20, YMMWORD PTR [r8+256]
	vpmadd52luq ymm8, ymm21, YMMWORD PTR [r10+288]
	vpmadd52huq ymm8, ymm21, YMMWORD PTR [r10+256]
	vpmadd52luq ymm9, ymm20, YMMWORD PTR [r8+320]
	vpmadd52huq ymm9, ymm20, YMMWORD PTR [r8+288]
	vpmadd52luq ymm9, ymm21, YMMWORD PTR [r10+320]
	vpmadd52huq ymm9, ymm21, YMMWORD PTR [r10+288]
	vpmadd52luq ymm10, ymm20, YMMWORD PTR [r8+352]
	vpmadd52huq ymm10, ymm20, YMMWORD PTR [r8+320]
	vpmadd52luq ymm10, ymm21, YMMWORD PTR [r10+352]
	vpmadd52huq ymm10, ymm21, YMMWORD PTR [r10+320]
	vpmadd52luq ymm11, ymm20, YMMWORD PTR [r8+384]
	vpmadd52huq ymm11, ymm20, YMMWORD PTR [r8+352]
	vpmadd52luq ymm11, ymm21, YMMWORD PTR [r10+384]
	vpmadd52huq ymm11, ymm21, YMMWORD PTR [r10+352]
	vpmadd52luq ymm12, ymm20, YMMWORD PTR [r8+416]
	vpmadd52huq ymm12, ymm20, YMMWORD PTR [r8+384]
	vpmadd52luq ymm12, ymm21, YMMWORD PTR [r10+416]
	vpmadd52huq ymm12, ymm21, YMMWORD PTR [r10+384]
	vpmadd52luq ymm13, ymm20, YMMWORD PTR [r8+448]
	vpmadd52huq ymm13, ymm20, YMMWORD PTR [r8+416]
	vpmadd52luq ymm13, ymm21, YMMWORD PTR [r10+448]
	vpmadd52huq ymm13, ymm21, YMMWORD PTR [r10+416]
	vpmadd52luq ymm14, ymm20, YMMWORD PTR [r8+480]
	vpmadd52huq ymm14, ymm20, YMMWORD PTR [r8+448]
	vpmadd52luq ymm14, ymm21, YMMWORD PTR [r10+480]
	vpmadd52huq ymm14, ymm21, YMMWORD PTR [r10+448]
	vpmadd52luq ymm15, ymm20, YMMWORD PTR [r8+512]
	vpmadd52huq ymm15, ymm20, YMMWORD PTR [r8+480]
	vpmadd52luq ymm15, ymm21, YMMWORD PTR [r10+512]
	vpmadd52huq ymm15, ymm21, YMMWORD PTR [r10+480]
	vpmadd52luq ymm16, ymm20, YMMWORD PTR [r8+544]
	vpmadd52huq ymm16, ymm20, YMMWORD PTR [r8+512]
	vpmadd52luq ymm16, ymm21, YMMWORD PTR [r10+544]
	vpmadd52huq ymm16, ymm21, YMMWORD PTR [r10+512]
	vpmadd52luq ymm17, ymm20, YMMWORD PTR [r8+576]
	vpmadd52huq ymm17, ymm20, YMMWORD PTR [r8+544]
	vpmadd52luq ymm17, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm17, ymm21, YMMWORD PTR [r10+544]
	vpmadd52luq ymm18, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm18, ymm20, YMMWORD PTR [r8+576]
	vpmadd52luq ymm18, ymm21, YMMWORD PTR [r10+608]
	vpmadd52huq ymm18, ymm21, YMMWORD PTR [r10+576]
	vpmadd52huq ymm19, ymm20, YMMWORD PTR [r8+608]
	vpmadd52huq ymm19, ymm21, YMMWORD PTR [r10+608]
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
	vmovdqu64 YMMWORD PTR [r11+480], ymm15
	vmovdqu64 YMMWORD PTR [r11+512], ymm16
	vmovdqu64 YMMWORD PTR [r11+544], ymm17
	vmovdqu64 YMMWORD PTR [r11+576], ymm18
	vmovdqu64 YMMWORD PTR [r11+608], ymm19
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
	add rdx, QWORD PTR [r11+480]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+480], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+512]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+512], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+544]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+544], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+576]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+576], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+608]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+608], rax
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
	add rdx, QWORD PTR [r11+488]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+488], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+520]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+520], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+552]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+552], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+584]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+584], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+616]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+616], rax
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
	add rdx, QWORD PTR [r11+496]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+496], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+528]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+528], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+560]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+560], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+592]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+592], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+624]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+624], rax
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
	add rdx, QWORD PTR [r11+504]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+504], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+536]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+536], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+568]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+568], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+600]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+600], rax
	shr rdx, 52
	add rdx, QWORD PTR [r11+632]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r11+632], rax
	shr rdx, 52
	ret
	.cfi_endproc
	.p2align 6
