// The functions of `src/rsa_pkcs1_enc.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_decrypt_precomputed_sha256_shani_crt_ifma512:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_ifma512}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch_shani}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch_shani}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	add rsp, 200
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	test byte ptr [rsp], 0
	mov ecx, 1920
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 1952
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_shani_crt_ifma:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_ifma}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch_shani}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch_shani}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	add rsp, 200
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	test byte ptr [rsp], 0
	mov ecx, 1920
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 1952
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_shani_crt_adx:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_adx}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch_shani}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch_shani}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	add rsp, 200
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	test byte ptr [rsp], 0
	mov ecx, 1920
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 1952
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_shani:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch_shani}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch_shani}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	add rsp, 200
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	test byte ptr [rsp], 0
	mov ecx, 1920
20:
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1952
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_avx2_crt_ifma512:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_ifma512}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch_avx2}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch_avx2}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch_avx2}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch_avx2}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	add rsp, 200
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	test byte ptr [rsp], 0
	mov ecx, 1920
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 1952
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_avx2_crt_ifma:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_ifma}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch_avx2}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch_avx2}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch_avx2}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch_avx2}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	add rsp, 200
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	test byte ptr [rsp], 0
	mov ecx, 1920
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 1952
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_avx2_crt_adx:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_adx}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch_avx2}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch_avx2}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch_avx2}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch_avx2}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	add rsp, 200
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	test byte ptr [rsp], 0
	mov ecx, 1920
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 1952
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_avx2:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch_avx2}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch_avx2}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch_avx2}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch_avx2}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	add rsp, 200
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	test byte ptr [rsp], 0
	mov ecx, 1920
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 1952
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_crt_ifma512:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_ifma512}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	add rsp, 200
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	test byte ptr [rsp], 0
	mov ecx, 1920
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 1952
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_crt_ifma:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_ifma}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	add rsp, 200
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	test byte ptr [rsp], 0
	mov ecx, 1920
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 1952
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_crt_adx:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_adx}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	add rsp, 200
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	test byte ptr [rsp], 0
	mov ecx, 1920
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 1952
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 200
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	add rsp, 200
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	test byte ptr [rsp], 0
	mov ecx, 1920
20:
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1952
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_encrypt_random_ifma:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 104
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+64], rax
	call {vg_rsa_pkcs1_encrypt_random_body_ifma}
	add rsp, 104
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 16
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp], xmm0
	sub rsp, 2384
	test byte ptr [rsp], 0
	mov ecx, 2304
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1+48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-48], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2384
	add rsp, 16
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_encrypt_random_adx:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 104
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+64], rax
	call {vg_rsa_pkcs1_encrypt_random_body_adx}
	add rsp, 104
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 16
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp], xmm0
	sub rsp, 2384
	test byte ptr [rsp], 0
	mov ecx, 2368
20:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2384
	add rsp, 16
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_encrypt_random:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 104
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+64], rax
	call {vg_rsa_pkcs1_encrypt_random_body}
	add rsp, 104
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 16
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp], xmm0
	sub rsp, 2384
	test byte ptr [rsp], 0
	mov ecx, 2368
20:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2384
	add rsp, 16
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6
