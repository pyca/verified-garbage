// The functions of `src/rsa_pkcs1_enc.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_decrypt_precomputed_sha256_shani_crt_ifma512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 168
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+144], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+152], rax
	xor eax, eax
	sub rsp, 200
	.cfi_def_cfa_offset 384
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 384
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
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
	.cfi_def_cfa_offset 184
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
	.cfi_def_cfa_offset 192
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 192
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	.cfi_def_cfa_offset 2144
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2144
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
	.cfi_def_cfa_offset 192
	add rsp, 8
	.cfi_def_cfa_offset 184
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	mov QWORD PTR [rsp+104], r11
	mov QWORD PTR [rsp+112], r11
	mov QWORD PTR [rsp+120], r11
	mov QWORD PTR [rsp+128], r11
	mov QWORD PTR [rsp+136], r11
	mov QWORD PTR [rsp+144], r11
	mov QWORD PTR [rsp+152], r11
	add rsp, 168
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_shani_crt_ifma:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 168
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+144], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+152], rax
	xor eax, eax
	sub rsp, 200
	.cfi_def_cfa_offset 384
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 384
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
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
	.cfi_def_cfa_offset 184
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
	.cfi_def_cfa_offset 192
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 192
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	.cfi_def_cfa_offset 2144
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2144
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
	.cfi_def_cfa_offset 192
	add rsp, 8
	.cfi_def_cfa_offset 184
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	mov QWORD PTR [rsp+104], r11
	mov QWORD PTR [rsp+112], r11
	mov QWORD PTR [rsp+120], r11
	mov QWORD PTR [rsp+128], r11
	mov QWORD PTR [rsp+136], r11
	mov QWORD PTR [rsp+144], r11
	mov QWORD PTR [rsp+152], r11
	add rsp, 168
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_shani_crt_adx:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 168
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+144], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+152], rax
	xor eax, eax
	sub rsp, 200
	.cfi_def_cfa_offset 384
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 384
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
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
	.cfi_def_cfa_offset 184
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
	.cfi_def_cfa_offset 192
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 192
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	.cfi_def_cfa_offset 2144
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2144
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
	.cfi_def_cfa_offset 192
	add rsp, 8
	.cfi_def_cfa_offset 184
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	mov QWORD PTR [rsp+104], r11
	mov QWORD PTR [rsp+112], r11
	mov QWORD PTR [rsp+120], r11
	mov QWORD PTR [rsp+128], r11
	mov QWORD PTR [rsp+136], r11
	mov QWORD PTR [rsp+144], r11
	mov QWORD PTR [rsp+152], r11
	add rsp, 168
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_shani:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 168
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+144], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+152], rax
	xor eax, eax
	sub rsp, 200
	.cfi_def_cfa_offset 384
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 384
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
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
	.cfi_def_cfa_offset 184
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
	.cfi_def_cfa_offset 192
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 192
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	.cfi_def_cfa_offset 2144
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2144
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
	.cfi_def_cfa_offset 192
	add rsp, 8
	.cfi_def_cfa_offset 184
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	mov QWORD PTR [rsp+104], r11
	mov QWORD PTR [rsp+112], r11
	mov QWORD PTR [rsp+120], r11
	mov QWORD PTR [rsp+128], r11
	mov QWORD PTR [rsp+136], r11
	mov QWORD PTR [rsp+144], r11
	mov QWORD PTR [rsp+152], r11
	add rsp, 168
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_avx2_crt_ifma512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 168
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+144], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+152], rax
	xor eax, eax
	sub rsp, 200
	.cfi_def_cfa_offset 384
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 384
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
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
	.cfi_def_cfa_offset 184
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
	.cfi_def_cfa_offset 192
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 192
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	.cfi_def_cfa_offset 2144
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2144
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
	.cfi_def_cfa_offset 192
	add rsp, 8
	.cfi_def_cfa_offset 184
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	mov QWORD PTR [rsp+104], r11
	mov QWORD PTR [rsp+112], r11
	mov QWORD PTR [rsp+120], r11
	mov QWORD PTR [rsp+128], r11
	mov QWORD PTR [rsp+136], r11
	mov QWORD PTR [rsp+144], r11
	mov QWORD PTR [rsp+152], r11
	add rsp, 168
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_avx2_crt_ifma:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 168
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+144], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+152], rax
	xor eax, eax
	sub rsp, 200
	.cfi_def_cfa_offset 384
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 384
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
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
	.cfi_def_cfa_offset 184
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
	.cfi_def_cfa_offset 192
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 192
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	.cfi_def_cfa_offset 2144
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2144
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
	.cfi_def_cfa_offset 192
	add rsp, 8
	.cfi_def_cfa_offset 184
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	mov QWORD PTR [rsp+104], r11
	mov QWORD PTR [rsp+112], r11
	mov QWORD PTR [rsp+120], r11
	mov QWORD PTR [rsp+128], r11
	mov QWORD PTR [rsp+136], r11
	mov QWORD PTR [rsp+144], r11
	mov QWORD PTR [rsp+152], r11
	add rsp, 168
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_avx2_crt_adx:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 168
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+144], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+152], rax
	xor eax, eax
	sub rsp, 200
	.cfi_def_cfa_offset 384
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 384
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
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
	.cfi_def_cfa_offset 184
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
	.cfi_def_cfa_offset 192
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 192
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	.cfi_def_cfa_offset 2144
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2144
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
	.cfi_def_cfa_offset 192
	add rsp, 8
	.cfi_def_cfa_offset 184
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	mov QWORD PTR [rsp+104], r11
	mov QWORD PTR [rsp+112], r11
	mov QWORD PTR [rsp+120], r11
	mov QWORD PTR [rsp+128], r11
	mov QWORD PTR [rsp+136], r11
	mov QWORD PTR [rsp+144], r11
	mov QWORD PTR [rsp+152], r11
	add rsp, 168
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 168
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+144], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+152], rax
	xor eax, eax
	sub rsp, 200
	.cfi_def_cfa_offset 384
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 384
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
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
	.cfi_def_cfa_offset 184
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
	.cfi_def_cfa_offset 192
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 192
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	.cfi_def_cfa_offset 2144
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2144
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
	.cfi_def_cfa_offset 192
	add rsp, 8
	.cfi_def_cfa_offset 184
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	mov QWORD PTR [rsp+104], r11
	mov QWORD PTR [rsp+112], r11
	mov QWORD PTR [rsp+120], r11
	mov QWORD PTR [rsp+128], r11
	mov QWORD PTR [rsp+136], r11
	mov QWORD PTR [rsp+144], r11
	mov QWORD PTR [rsp+152], r11
	add rsp, 168
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_crt_ifma512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 168
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+144], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+152], rax
	xor eax, eax
	sub rsp, 200
	.cfi_def_cfa_offset 384
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 384
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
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
	.cfi_def_cfa_offset 184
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
	.cfi_def_cfa_offset 192
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 192
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	.cfi_def_cfa_offset 2144
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2144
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
	.cfi_def_cfa_offset 192
	add rsp, 8
	.cfi_def_cfa_offset 184
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	mov QWORD PTR [rsp+104], r11
	mov QWORD PTR [rsp+112], r11
	mov QWORD PTR [rsp+120], r11
	mov QWORD PTR [rsp+128], r11
	mov QWORD PTR [rsp+136], r11
	mov QWORD PTR [rsp+144], r11
	mov QWORD PTR [rsp+152], r11
	add rsp, 168
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_crt_ifma:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 168
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+144], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+152], rax
	xor eax, eax
	sub rsp, 200
	.cfi_def_cfa_offset 384
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 384
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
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
	.cfi_def_cfa_offset 184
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
	.cfi_def_cfa_offset 192
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 192
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	.cfi_def_cfa_offset 2144
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2144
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
	.cfi_def_cfa_offset 192
	add rsp, 8
	.cfi_def_cfa_offset 184
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	kxorw k1, k1, k1
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	mov QWORD PTR [rsp+104], r11
	mov QWORD PTR [rsp+112], r11
	mov QWORD PTR [rsp+120], r11
	mov QWORD PTR [rsp+128], r11
	mov QWORD PTR [rsp+136], r11
	mov QWORD PTR [rsp+144], r11
	mov QWORD PTR [rsp+152], r11
	add rsp, 168
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_crt_adx:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 168
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+144], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+152], rax
	xor eax, eax
	sub rsp, 200
	.cfi_def_cfa_offset 384
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 384
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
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
	.cfi_def_cfa_offset 184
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
	.cfi_def_cfa_offset 192
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 192
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	.cfi_def_cfa_offset 2144
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2144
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
	.cfi_def_cfa_offset 192
	add rsp, 8
	.cfi_def_cfa_offset 184
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	mov QWORD PTR [rsp+104], r11
	mov QWORD PTR [rsp+112], r11
	mov QWORD PTR [rsp+120], r11
	mov QWORD PTR [rsp+128], r11
	mov QWORD PTR [rsp+136], r11
	mov QWORD PTR [rsp+144], r11
	mov QWORD PTR [rsp+152], r11
	add rsp, 168
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 168
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+144], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+152], rax
	xor eax, eax
	sub rsp, 200
	.cfi_def_cfa_offset 384
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 384
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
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
	.cfi_def_cfa_offset 184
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
	.cfi_def_cfa_offset 192
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 192
	mov QWORD PTR [rsp], r11
	sub rsp, 1952
	.cfi_def_cfa_offset 2144
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2144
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
	.cfi_def_cfa_offset 192
	add rsp, 8
	.cfi_def_cfa_offset 184
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	mov QWORD PTR [rsp+104], r11
	mov QWORD PTR [rsp+112], r11
	mov QWORD PTR [rsp+120], r11
	mov QWORD PTR [rsp+128], r11
	mov QWORD PTR [rsp+136], r11
	mov QWORD PTR [rsp+144], r11
	mov QWORD PTR [rsp+152], r11
	add rsp, 168
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_encrypt_random_ifma:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 88
	.cfi_def_cfa_offset 104
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 104
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+72], rax
	xor eax, eax
	sub rsp, 1160
	.cfi_def_cfa_offset 1264
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1264
	mov rax, r8
	sub rax, QWORD PTR [rsp+1184]
	sub rax, 3
	mov rsi, QWORD PTR [rsp+1192]
	mov r11, QWORD PTR [rsp+1200]
	mov QWORD PTR [rsp+64], rdi
	mov QWORD PTR [rsp+72], rdx
	mov QWORD PTR [rsp+80], rcx
	mov QWORD PTR [rsp+88], r8
	mov QWORD PTR [rsp+96], r9
	mov QWORD PTR [rsp+104], rax
	mov rdi, rsp
	add rdi, 128
	xor ecx, ecx
	xor edx, edx
	test r11, r11
	jne 20f
	jmp 21f
20:
22:
	movzx eax, BYTE PTR [rsi+rcx*1]
	add rcx, 1
	test rax, rax
	jne 23f
	jmp 24f
23:
	mov BYTE PTR [rdi+rdx*1], al
	add rdx, 1
24:
	cmp rdx, QWORD PTR [rsp+104]
	je 25f
	mov rax, r11
	sub rax, rcx
	jmp 26f
25:
	xor eax, eax
	test rax, rax
26:
	jne 22b
21:
	cmp rdx, QWORD PTR [rsp+104]
	je 27f
	mov rdi, QWORD PTR [rsp+64]
	mov r10, QWORD PTR [rsp+88]
	xor eax, eax
29:
	mov BYTE PTR [rdi], al
	add rdi, 1
	sub r10, 1
	jne 29b
	mov rdi, rsp
	add rdi, 128
	xor r10d, r10d
	mov rcx, rdx
	test rdx, rdx
	jne 210f
	jmp 211f
210:
212:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 212b
211:
	mov r10, QWORD PTR [rsp+104]
	add r10, 128
	mov r8, QWORD PTR [rsp+72]
	cmp r11, r10
	jae 213f
	xor eax, eax
	mov QWORD PTR [r8], rax
	mov r9, QWORD PTR [rsp+104]
	add r9, r11
	sub r9, rdx
	cmp r10, r9
	cmovb r9, r10
	mov QWORD PTR [r8+8], r9
	jmp 214f
213:
	mov QWORD PTR [r8], r11
	xor eax, eax
	mov QWORD PTR [r8+8], rax
	mov eax, 3
214:
	jmp 28f
27:
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rax], rcx
	xor r10d, r10d
	mov QWORD PTR [rax+8], r10
	mov rax, QWORD PTR [rsp+1176]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+1184]
	mov QWORD PTR [rsp+8], rax
	mov QWORD PTR [rsp+16], rdi
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+1208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+1216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+1224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+1232]
	mov QWORD PTR [rsp+56], rax
	mov rdi, QWORD PTR [rsp+64]
	mov rsi, QWORD PTR [rsp+88]
	mov rdx, QWORD PTR [rsp+80]
	mov rcx, QWORD PTR [rsp+88]
	mov r8, QWORD PTR [rsp+96]
	mov r9, QWORD PTR [rsp+1168]
	call {vg_rsa_pkcs1_encrypt_precomputed_ifma}
	mov r11d, 2
	sub r11d, eax
	mov rdi, rsp
	add rdi, 128
	mov rcx, QWORD PTR [rsp+104]
	xor r10d, r10d
	xor eax, eax
215:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 215b
	mov eax, r11d
28:
	add rsp, 1160
	.cfi_def_cfa_offset 104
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
	.cfi_def_cfa_offset 112
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 112
	mov QWORD PTR [rsp], r11
	sub rsp, 2288
	.cfi_def_cfa_offset 2400
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2400
	mov ecx, 2176
216:
	vmovdqu YMMWORD PTR [rsp+rcx*1+80], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	add ecx, -128
	jne 216b
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2288
	.cfi_def_cfa_offset 112
	add rsp, 8
	.cfi_def_cfa_offset 104
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	add rsp, 88
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_encrypt_random_adx:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 88
	.cfi_def_cfa_offset 104
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 104
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+72], rax
	xor eax, eax
	sub rsp, 1160
	.cfi_def_cfa_offset 1264
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1264
	mov rax, r8
	sub rax, QWORD PTR [rsp+1184]
	sub rax, 3
	mov rsi, QWORD PTR [rsp+1192]
	mov r11, QWORD PTR [rsp+1200]
	mov QWORD PTR [rsp+64], rdi
	mov QWORD PTR [rsp+72], rdx
	mov QWORD PTR [rsp+80], rcx
	mov QWORD PTR [rsp+88], r8
	mov QWORD PTR [rsp+96], r9
	mov QWORD PTR [rsp+104], rax
	mov rdi, rsp
	add rdi, 128
	xor ecx, ecx
	xor edx, edx
	test r11, r11
	jne 20f
	jmp 21f
20:
22:
	movzx eax, BYTE PTR [rsi+rcx*1]
	add rcx, 1
	test rax, rax
	jne 23f
	jmp 24f
23:
	mov BYTE PTR [rdi+rdx*1], al
	add rdx, 1
24:
	cmp rdx, QWORD PTR [rsp+104]
	je 25f
	mov rax, r11
	sub rax, rcx
	jmp 26f
25:
	xor eax, eax
	test rax, rax
26:
	jne 22b
21:
	cmp rdx, QWORD PTR [rsp+104]
	je 27f
	mov rdi, QWORD PTR [rsp+64]
	mov r10, QWORD PTR [rsp+88]
	xor eax, eax
29:
	mov BYTE PTR [rdi], al
	add rdi, 1
	sub r10, 1
	jne 29b
	mov rdi, rsp
	add rdi, 128
	xor r10d, r10d
	mov rcx, rdx
	test rdx, rdx
	jne 210f
	jmp 211f
210:
212:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 212b
211:
	mov r10, QWORD PTR [rsp+104]
	add r10, 128
	mov r8, QWORD PTR [rsp+72]
	cmp r11, r10
	jae 213f
	xor eax, eax
	mov QWORD PTR [r8], rax
	mov r9, QWORD PTR [rsp+104]
	add r9, r11
	sub r9, rdx
	cmp r10, r9
	cmovb r9, r10
	mov QWORD PTR [r8+8], r9
	jmp 214f
213:
	mov QWORD PTR [r8], r11
	xor eax, eax
	mov QWORD PTR [r8+8], rax
	mov eax, 3
214:
	jmp 28f
27:
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rax], rcx
	xor r10d, r10d
	mov QWORD PTR [rax+8], r10
	mov rax, QWORD PTR [rsp+1176]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+1184]
	mov QWORD PTR [rsp+8], rax
	mov QWORD PTR [rsp+16], rdi
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+1208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+1216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+1224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+1232]
	mov QWORD PTR [rsp+56], rax
	mov rdi, QWORD PTR [rsp+64]
	mov rsi, QWORD PTR [rsp+88]
	mov rdx, QWORD PTR [rsp+80]
	mov rcx, QWORD PTR [rsp+88]
	mov r8, QWORD PTR [rsp+96]
	mov r9, QWORD PTR [rsp+1168]
	call {vg_rsa_pkcs1_encrypt_precomputed_adx}
	mov r11d, 2
	sub r11d, eax
	mov rdi, rsp
	add rdi, 128
	mov rcx, QWORD PTR [rsp+104]
	xor r10d, r10d
	xor eax, eax
215:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 215b
	mov eax, r11d
28:
	add rsp, 1160
	.cfi_def_cfa_offset 104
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
	.cfi_def_cfa_offset 112
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 112
	mov QWORD PTR [rsp], r11
	sub rsp, 2288
	.cfi_def_cfa_offset 2400
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2400
	mov ecx, 2240
216:
	movdqu XMMWORD PTR [rsp+rcx*1+32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	sub ecx, 64
	jne 216b
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2288
	.cfi_def_cfa_offset 112
	add rsp, 8
	.cfi_def_cfa_offset 104
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	add rsp, 88
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pkcs1_encrypt_random:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 88
	.cfi_def_cfa_offset 104
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 104
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+72], rax
	xor eax, eax
	sub rsp, 1160
	.cfi_def_cfa_offset 1264
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1264
	mov rax, r8
	sub rax, QWORD PTR [rsp+1184]
	sub rax, 3
	mov rsi, QWORD PTR [rsp+1192]
	mov r11, QWORD PTR [rsp+1200]
	mov QWORD PTR [rsp+64], rdi
	mov QWORD PTR [rsp+72], rdx
	mov QWORD PTR [rsp+80], rcx
	mov QWORD PTR [rsp+88], r8
	mov QWORD PTR [rsp+96], r9
	mov QWORD PTR [rsp+104], rax
	mov rdi, rsp
	add rdi, 128
	xor ecx, ecx
	xor edx, edx
	test r11, r11
	jne 20f
	jmp 21f
20:
22:
	movzx eax, BYTE PTR [rsi+rcx*1]
	add rcx, 1
	test rax, rax
	jne 23f
	jmp 24f
23:
	mov BYTE PTR [rdi+rdx*1], al
	add rdx, 1
24:
	cmp rdx, QWORD PTR [rsp+104]
	je 25f
	mov rax, r11
	sub rax, rcx
	jmp 26f
25:
	xor eax, eax
	test rax, rax
26:
	jne 22b
21:
	cmp rdx, QWORD PTR [rsp+104]
	je 27f
	mov rdi, QWORD PTR [rsp+64]
	mov r10, QWORD PTR [rsp+88]
	xor eax, eax
29:
	mov BYTE PTR [rdi], al
	add rdi, 1
	sub r10, 1
	jne 29b
	mov rdi, rsp
	add rdi, 128
	xor r10d, r10d
	mov rcx, rdx
	test rdx, rdx
	jne 210f
	jmp 211f
210:
212:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 212b
211:
	mov r10, QWORD PTR [rsp+104]
	add r10, 128
	mov r8, QWORD PTR [rsp+72]
	cmp r11, r10
	jae 213f
	xor eax, eax
	mov QWORD PTR [r8], rax
	mov r9, QWORD PTR [rsp+104]
	add r9, r11
	sub r9, rdx
	cmp r10, r9
	cmovb r9, r10
	mov QWORD PTR [r8+8], r9
	jmp 214f
213:
	mov QWORD PTR [r8], r11
	xor eax, eax
	mov QWORD PTR [r8+8], rax
	mov eax, 3
214:
	jmp 28f
27:
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rax], rcx
	xor r10d, r10d
	mov QWORD PTR [rax+8], r10
	mov rax, QWORD PTR [rsp+1176]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+1184]
	mov QWORD PTR [rsp+8], rax
	mov QWORD PTR [rsp+16], rdi
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+1208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+1216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+1224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+1232]
	mov QWORD PTR [rsp+56], rax
	mov rdi, QWORD PTR [rsp+64]
	mov rsi, QWORD PTR [rsp+88]
	mov rdx, QWORD PTR [rsp+80]
	mov rcx, QWORD PTR [rsp+88]
	mov r8, QWORD PTR [rsp+96]
	mov r9, QWORD PTR [rsp+1168]
	call {vg_rsa_pkcs1_encrypt_precomputed}
	mov r11d, 2
	sub r11d, eax
	mov rdi, rsp
	add rdi, 128
	mov rcx, QWORD PTR [rsp+104]
	xor r10d, r10d
	xor eax, eax
215:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 215b
	mov eax, r11d
28:
	add rsp, 1160
	.cfi_def_cfa_offset 104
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
	.cfi_def_cfa_offset 112
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 112
	mov QWORD PTR [rsp], r11
	sub rsp, 2288
	.cfi_def_cfa_offset 2400
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2400
	mov ecx, 2240
216:
	movdqu XMMWORD PTR [rsp+rcx*1+32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	sub ecx, 64
	jne 216b
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2288
	.cfi_def_cfa_offset 112
	add rsp, 8
	.cfi_def_cfa_offset 104
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	add rsp, 88
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6
