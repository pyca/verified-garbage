// The functions of `src/rsa_pss.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pss_sign_precomputed_crt_ifma512:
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
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+160], rax
	xor eax, eax
	sub rsp, 392
	.cfi_def_cfa_offset 576
	mov QWORD PTR [rsp+328], rbx
	mov QWORD PTR [rsp+336], rbp
	mov QWORD PTR [rsp+344], r12
	mov QWORD PTR [rsp+128], rdi
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+136], rcx
	mov QWORD PTR [rsp+152], r8
	mov QWORD PTR [rsp+160], r9
	mov rax, QWORD PTR [rsp+480]
	mov QWORD PTR [rsp+296], rax
	mov rax, QWORD PTR [rsp+496]
	mov QWORD PTR [rsp+312], rax
	mov rax, QWORD PTR [rsp+504]
	mov QWORD PTR [rsp+320], rax
	mov rax, QWORD PTR [rsp+512]
	mov QWORD PTR [rsp+168], rax
	mov rax, QWORD PTR [rsp+520]
	mov QWORD PTR [rsp+176], rax
	mov rsi, QWORD PTR [rsp+144]
	movzx eax, BYTE PTR [rsi]
	test rax, rax
	mov r11, QWORD PTR [rsp+528]
	mov r11, QWORD PTR [r11+40]
	mov QWORD PTR [rsp+376], r11
	je 20f
	mov rdx, QWORD PTR [rsp+136]
	shl rdx, 3
	sub rdx, 1
	cmp rax, 2
	sbb rdx, 0
	cmp rax, 4
	sbb rdx, 0
	cmp rax, 8
	sbb rdx, 0
	cmp rax, 16
	sbb rdx, 0
	cmp rax, 32
	sbb rdx, 0
	cmp rax, 64
	sbb rdx, 0
	cmp rax, 128
	sbb rdx, 0
	mov QWORD PTR [rsp+216], rdx
	mov rax, rdx
	add rax, 7
	shr rax, 3
	mov QWORD PTR [rsp+224], rax
	mov r8, QWORD PTR [rsp+136]
	sub r8, rax
	mov QWORD PTR [rsp+208], r8
	mov rdi, QWORD PTR [rsp+168]
	add rdi, 2560
	xor eax, eax
	mov BYTE PTR [rdi], al
	add rdi, QWORD PTR [rsp+208]
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+296]
	mov rcx, QWORD PTR [rsp+312]
	mov r8, QWORD PTR [rsp+320]
	mov r9, QWORD PTR [rsp+216]
	mov rax, QWORD PTR [rsp+168]
	add rax, 4096
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+176]
	sub rax, 512
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+528]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+536]
	mov QWORD PTR [rsp+24], rax
	mov r11, QWORD PTR [rsp+376]
	cmp r11, 0
	je 22f
	cmp r11, 1
	je 24f
	cmp r11, 2
	je 26f
	cmp r11, 3
	je 28f
	cmp r11, 4
	je 210f
	cmp r11, 5
	je 212f
	cmp r11, 6
	je 214f
	call {vg_rsa_pss_sha512_256_encode}
	jmp 215f
214:
	call {vg_rsa_pss_sha512_224_encode}
215:
	jmp 213f
212:
	call {vg_rsa_pss_sha512_encode}
213:
	jmp 211f
210:
	call {vg_rsa_pss_sha384_encode}
211:
	jmp 29f
28:
	call {vg_rsa_pss_sha256_encode}
29:
	jmp 27f
26:
	call {vg_rsa_pss_sha224_encode}
27:
	jmp 25f
24:
	call {vg_rsa_pss_sha1_encode}
25:
	jmp 23f
22:
	call {vg_rsa_pss_md5_encode}
23:
	test eax, eax
	je 216f
	mov rax, QWORD PTR [rsp+400]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+408]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+416]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+424]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+432]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+440]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+448]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+456]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+464]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+472]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+168]
	add rax, 2560
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+168]
	add rax, 8192
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+176]
	sub rax, 1024
	mov QWORD PTR [rsp+104], rax
	mov rdi, QWORD PTR [rsp+128]
	mov rsi, QWORD PTR [rsp+136]
	mov rdx, QWORD PTR [rsp+144]
	mov rcx, QWORD PTR [rsp+136]
	mov r8, QWORD PTR [rsp+152]
	mov r9, QWORD PTR [rsp+160]
	mov rax, QWORD PTR [rsp+544]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+552]
	mov QWORD PTR [rsp+120], rax
	call {vg_rsa_private_checked_precomputed_ifma512}
	jmp 217f
216:
	mov rdi, QWORD PTR [rsp+128]
	mov r10, QWORD PTR [rsp+136]
	xor eax, eax
	xor r8d, r8d
218:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 218b
217:
	jmp 21f
20:
	mov rdi, QWORD PTR [rsp+128]
	mov r10, QWORD PTR [rsp+136]
	xor eax, eax
	xor r8d, r8d
219:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 219b
21:
	mov rbx, QWORD PTR [rsp+328]
	mov rbp, QWORD PTR [rsp+336]
	mov r12, QWORD PTR [rsp+344]
	add rsp, 392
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
	mov QWORD PTR [rsp], r11
	sub rsp, 3648
	.cfi_def_cfa_offset 3840
	mov ecx, 3584
220:
	vmovdqu YMMWORD PTR [rsp+rcx*1+32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	add ecx, -128
	jne 220b
	vmovdqu YMMWORD PTR [rsp+32], ymm0
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 3648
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
	mov QWORD PTR [rsp+160], r11
	add rsp, 168
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pss_sign_precomputed_crt_ifma:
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
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+160], rax
	xor eax, eax
	sub rsp, 392
	.cfi_def_cfa_offset 576
	mov QWORD PTR [rsp+328], rbx
	mov QWORD PTR [rsp+336], rbp
	mov QWORD PTR [rsp+344], r12
	mov QWORD PTR [rsp+128], rdi
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+136], rcx
	mov QWORD PTR [rsp+152], r8
	mov QWORD PTR [rsp+160], r9
	mov rax, QWORD PTR [rsp+480]
	mov QWORD PTR [rsp+296], rax
	mov rax, QWORD PTR [rsp+496]
	mov QWORD PTR [rsp+312], rax
	mov rax, QWORD PTR [rsp+504]
	mov QWORD PTR [rsp+320], rax
	mov rax, QWORD PTR [rsp+512]
	mov QWORD PTR [rsp+168], rax
	mov rax, QWORD PTR [rsp+520]
	mov QWORD PTR [rsp+176], rax
	mov rsi, QWORD PTR [rsp+144]
	movzx eax, BYTE PTR [rsi]
	test rax, rax
	mov r11, QWORD PTR [rsp+528]
	mov r11, QWORD PTR [r11+40]
	mov QWORD PTR [rsp+376], r11
	je 20f
	mov rdx, QWORD PTR [rsp+136]
	shl rdx, 3
	sub rdx, 1
	cmp rax, 2
	sbb rdx, 0
	cmp rax, 4
	sbb rdx, 0
	cmp rax, 8
	sbb rdx, 0
	cmp rax, 16
	sbb rdx, 0
	cmp rax, 32
	sbb rdx, 0
	cmp rax, 64
	sbb rdx, 0
	cmp rax, 128
	sbb rdx, 0
	mov QWORD PTR [rsp+216], rdx
	mov rax, rdx
	add rax, 7
	shr rax, 3
	mov QWORD PTR [rsp+224], rax
	mov r8, QWORD PTR [rsp+136]
	sub r8, rax
	mov QWORD PTR [rsp+208], r8
	mov rdi, QWORD PTR [rsp+168]
	add rdi, 2560
	xor eax, eax
	mov BYTE PTR [rdi], al
	add rdi, QWORD PTR [rsp+208]
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+296]
	mov rcx, QWORD PTR [rsp+312]
	mov r8, QWORD PTR [rsp+320]
	mov r9, QWORD PTR [rsp+216]
	mov rax, QWORD PTR [rsp+168]
	add rax, 4096
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+176]
	sub rax, 512
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+528]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+536]
	mov QWORD PTR [rsp+24], rax
	mov r11, QWORD PTR [rsp+376]
	cmp r11, 0
	je 22f
	cmp r11, 1
	je 24f
	cmp r11, 2
	je 26f
	cmp r11, 3
	je 28f
	cmp r11, 4
	je 210f
	cmp r11, 5
	je 212f
	cmp r11, 6
	je 214f
	call {vg_rsa_pss_sha512_256_encode}
	jmp 215f
214:
	call {vg_rsa_pss_sha512_224_encode}
215:
	jmp 213f
212:
	call {vg_rsa_pss_sha512_encode}
213:
	jmp 211f
210:
	call {vg_rsa_pss_sha384_encode}
211:
	jmp 29f
28:
	call {vg_rsa_pss_sha256_encode}
29:
	jmp 27f
26:
	call {vg_rsa_pss_sha224_encode}
27:
	jmp 25f
24:
	call {vg_rsa_pss_sha1_encode}
25:
	jmp 23f
22:
	call {vg_rsa_pss_md5_encode}
23:
	test eax, eax
	je 216f
	mov rax, QWORD PTR [rsp+400]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+408]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+416]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+424]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+432]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+440]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+448]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+456]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+464]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+472]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+168]
	add rax, 2560
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+168]
	add rax, 8192
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+176]
	sub rax, 1024
	mov QWORD PTR [rsp+104], rax
	mov rdi, QWORD PTR [rsp+128]
	mov rsi, QWORD PTR [rsp+136]
	mov rdx, QWORD PTR [rsp+144]
	mov rcx, QWORD PTR [rsp+136]
	mov r8, QWORD PTR [rsp+152]
	mov r9, QWORD PTR [rsp+160]
	mov rax, QWORD PTR [rsp+544]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+552]
	mov QWORD PTR [rsp+120], rax
	call {vg_rsa_private_checked_precomputed_ifma}
	jmp 217f
216:
	mov rdi, QWORD PTR [rsp+128]
	mov r10, QWORD PTR [rsp+136]
	xor eax, eax
	xor r8d, r8d
218:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 218b
217:
	jmp 21f
20:
	mov rdi, QWORD PTR [rsp+128]
	mov r10, QWORD PTR [rsp+136]
	xor eax, eax
	xor r8d, r8d
219:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 219b
21:
	mov rbx, QWORD PTR [rsp+328]
	mov rbp, QWORD PTR [rsp+336]
	mov r12, QWORD PTR [rsp+344]
	add rsp, 392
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
	mov QWORD PTR [rsp], r11
	sub rsp, 3648
	.cfi_def_cfa_offset 3840
	mov ecx, 3584
220:
	vmovdqu YMMWORD PTR [rsp+rcx*1+32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	add ecx, -128
	jne 220b
	vmovdqu YMMWORD PTR [rsp+32], ymm0
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 3648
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
	mov QWORD PTR [rsp+160], r11
	add rsp, 168
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pss_sign_precomputed_crt_adx:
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
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+160], rax
	xor eax, eax
	sub rsp, 392
	.cfi_def_cfa_offset 576
	mov QWORD PTR [rsp+328], rbx
	mov QWORD PTR [rsp+336], rbp
	mov QWORD PTR [rsp+344], r12
	mov QWORD PTR [rsp+128], rdi
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+136], rcx
	mov QWORD PTR [rsp+152], r8
	mov QWORD PTR [rsp+160], r9
	mov rax, QWORD PTR [rsp+480]
	mov QWORD PTR [rsp+296], rax
	mov rax, QWORD PTR [rsp+496]
	mov QWORD PTR [rsp+312], rax
	mov rax, QWORD PTR [rsp+504]
	mov QWORD PTR [rsp+320], rax
	mov rax, QWORD PTR [rsp+512]
	mov QWORD PTR [rsp+168], rax
	mov rax, QWORD PTR [rsp+520]
	mov QWORD PTR [rsp+176], rax
	mov rsi, QWORD PTR [rsp+144]
	movzx eax, BYTE PTR [rsi]
	test rax, rax
	mov r11, QWORD PTR [rsp+528]
	mov r11, QWORD PTR [r11+40]
	mov QWORD PTR [rsp+376], r11
	je 20f
	mov rdx, QWORD PTR [rsp+136]
	shl rdx, 3
	sub rdx, 1
	cmp rax, 2
	sbb rdx, 0
	cmp rax, 4
	sbb rdx, 0
	cmp rax, 8
	sbb rdx, 0
	cmp rax, 16
	sbb rdx, 0
	cmp rax, 32
	sbb rdx, 0
	cmp rax, 64
	sbb rdx, 0
	cmp rax, 128
	sbb rdx, 0
	mov QWORD PTR [rsp+216], rdx
	mov rax, rdx
	add rax, 7
	shr rax, 3
	mov QWORD PTR [rsp+224], rax
	mov r8, QWORD PTR [rsp+136]
	sub r8, rax
	mov QWORD PTR [rsp+208], r8
	mov rdi, QWORD PTR [rsp+168]
	add rdi, 2560
	xor eax, eax
	mov BYTE PTR [rdi], al
	add rdi, QWORD PTR [rsp+208]
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+296]
	mov rcx, QWORD PTR [rsp+312]
	mov r8, QWORD PTR [rsp+320]
	mov r9, QWORD PTR [rsp+216]
	mov rax, QWORD PTR [rsp+168]
	add rax, 4096
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+176]
	sub rax, 512
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+528]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+536]
	mov QWORD PTR [rsp+24], rax
	mov r11, QWORD PTR [rsp+376]
	cmp r11, 0
	je 22f
	cmp r11, 1
	je 24f
	cmp r11, 2
	je 26f
	cmp r11, 3
	je 28f
	cmp r11, 4
	je 210f
	cmp r11, 5
	je 212f
	cmp r11, 6
	je 214f
	call {vg_rsa_pss_sha512_256_encode}
	jmp 215f
214:
	call {vg_rsa_pss_sha512_224_encode}
215:
	jmp 213f
212:
	call {vg_rsa_pss_sha512_encode}
213:
	jmp 211f
210:
	call {vg_rsa_pss_sha384_encode}
211:
	jmp 29f
28:
	call {vg_rsa_pss_sha256_encode}
29:
	jmp 27f
26:
	call {vg_rsa_pss_sha224_encode}
27:
	jmp 25f
24:
	call {vg_rsa_pss_sha1_encode}
25:
	jmp 23f
22:
	call {vg_rsa_pss_md5_encode}
23:
	test eax, eax
	je 216f
	mov rax, QWORD PTR [rsp+400]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+408]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+416]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+424]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+432]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+440]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+448]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+456]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+464]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+472]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+168]
	add rax, 2560
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+168]
	add rax, 8192
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+176]
	sub rax, 1024
	mov QWORD PTR [rsp+104], rax
	mov rdi, QWORD PTR [rsp+128]
	mov rsi, QWORD PTR [rsp+136]
	mov rdx, QWORD PTR [rsp+144]
	mov rcx, QWORD PTR [rsp+136]
	mov r8, QWORD PTR [rsp+152]
	mov r9, QWORD PTR [rsp+160]
	mov rax, QWORD PTR [rsp+544]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+552]
	mov QWORD PTR [rsp+120], rax
	call {vg_rsa_private_checked_precomputed_adx}
	jmp 217f
216:
	mov rdi, QWORD PTR [rsp+128]
	mov r10, QWORD PTR [rsp+136]
	xor eax, eax
	xor r8d, r8d
218:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 218b
217:
	jmp 21f
20:
	mov rdi, QWORD PTR [rsp+128]
	mov r10, QWORD PTR [rsp+136]
	xor eax, eax
	xor r8d, r8d
219:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 219b
21:
	mov rbx, QWORD PTR [rsp+328]
	mov rbp, QWORD PTR [rsp+336]
	mov r12, QWORD PTR [rsp+344]
	add rsp, 392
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
	mov QWORD PTR [rsp], r11
	sub rsp, 3648
	.cfi_def_cfa_offset 3840
	mov ecx, 3584
220:
	vmovdqu YMMWORD PTR [rsp+rcx*1+32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	add ecx, -128
	jne 220b
	vmovdqu YMMWORD PTR [rsp+32], ymm0
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 3648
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
	mov QWORD PTR [rsp+160], r11
	add rsp, 168
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pss_sign_precomputed:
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
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+160], rax
	xor eax, eax
	sub rsp, 392
	.cfi_def_cfa_offset 576
	mov QWORD PTR [rsp+328], rbx
	mov QWORD PTR [rsp+336], rbp
	mov QWORD PTR [rsp+344], r12
	mov QWORD PTR [rsp+128], rdi
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+136], rcx
	mov QWORD PTR [rsp+152], r8
	mov QWORD PTR [rsp+160], r9
	mov rax, QWORD PTR [rsp+480]
	mov QWORD PTR [rsp+296], rax
	mov rax, QWORD PTR [rsp+496]
	mov QWORD PTR [rsp+312], rax
	mov rax, QWORD PTR [rsp+504]
	mov QWORD PTR [rsp+320], rax
	mov rax, QWORD PTR [rsp+512]
	mov QWORD PTR [rsp+168], rax
	mov rax, QWORD PTR [rsp+520]
	mov QWORD PTR [rsp+176], rax
	mov rsi, QWORD PTR [rsp+144]
	movzx eax, BYTE PTR [rsi]
	test rax, rax
	mov r11, QWORD PTR [rsp+528]
	mov r11, QWORD PTR [r11+40]
	mov QWORD PTR [rsp+376], r11
	je 20f
	mov rdx, QWORD PTR [rsp+136]
	shl rdx, 3
	sub rdx, 1
	cmp rax, 2
	sbb rdx, 0
	cmp rax, 4
	sbb rdx, 0
	cmp rax, 8
	sbb rdx, 0
	cmp rax, 16
	sbb rdx, 0
	cmp rax, 32
	sbb rdx, 0
	cmp rax, 64
	sbb rdx, 0
	cmp rax, 128
	sbb rdx, 0
	mov QWORD PTR [rsp+216], rdx
	mov rax, rdx
	add rax, 7
	shr rax, 3
	mov QWORD PTR [rsp+224], rax
	mov r8, QWORD PTR [rsp+136]
	sub r8, rax
	mov QWORD PTR [rsp+208], r8
	mov rdi, QWORD PTR [rsp+168]
	add rdi, 2560
	xor eax, eax
	mov BYTE PTR [rdi], al
	add rdi, QWORD PTR [rsp+208]
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+296]
	mov rcx, QWORD PTR [rsp+312]
	mov r8, QWORD PTR [rsp+320]
	mov r9, QWORD PTR [rsp+216]
	mov rax, QWORD PTR [rsp+168]
	add rax, 4096
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+176]
	sub rax, 512
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+528]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+536]
	mov QWORD PTR [rsp+24], rax
	mov r11, QWORD PTR [rsp+376]
	cmp r11, 0
	je 22f
	cmp r11, 1
	je 24f
	cmp r11, 2
	je 26f
	cmp r11, 3
	je 28f
	cmp r11, 4
	je 210f
	cmp r11, 5
	je 212f
	cmp r11, 6
	je 214f
	call {vg_rsa_pss_sha512_256_encode}
	jmp 215f
214:
	call {vg_rsa_pss_sha512_224_encode}
215:
	jmp 213f
212:
	call {vg_rsa_pss_sha512_encode}
213:
	jmp 211f
210:
	call {vg_rsa_pss_sha384_encode}
211:
	jmp 29f
28:
	call {vg_rsa_pss_sha256_encode}
29:
	jmp 27f
26:
	call {vg_rsa_pss_sha224_encode}
27:
	jmp 25f
24:
	call {vg_rsa_pss_sha1_encode}
25:
	jmp 23f
22:
	call {vg_rsa_pss_md5_encode}
23:
	test eax, eax
	je 216f
	mov rax, QWORD PTR [rsp+400]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+408]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+416]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+424]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+432]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+440]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+448]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+456]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+464]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+472]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+168]
	add rax, 2560
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+168]
	add rax, 8192
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+176]
	sub rax, 1024
	mov QWORD PTR [rsp+104], rax
	mov rdi, QWORD PTR [rsp+128]
	mov rsi, QWORD PTR [rsp+136]
	mov rdx, QWORD PTR [rsp+144]
	mov rcx, QWORD PTR [rsp+136]
	mov r8, QWORD PTR [rsp+152]
	mov r9, QWORD PTR [rsp+160]
	mov rax, QWORD PTR [rsp+544]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+552]
	mov QWORD PTR [rsp+120], rax
	call {vg_rsa_private_checked_precomputed}
	jmp 217f
216:
	mov rdi, QWORD PTR [rsp+128]
	mov r10, QWORD PTR [rsp+136]
	xor eax, eax
	xor r8d, r8d
218:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 218b
217:
	jmp 21f
20:
	mov rdi, QWORD PTR [rsp+128]
	mov r10, QWORD PTR [rsp+136]
	xor eax, eax
	xor r8d, r8d
219:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 219b
21:
	mov rbx, QWORD PTR [rsp+328]
	mov rbp, QWORD PTR [rsp+336]
	mov r12, QWORD PTR [rsp+344]
	add rsp, 392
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
	mov QWORD PTR [rsp], r11
	sub rsp, 3648
	.cfi_def_cfa_offset 3840
	mov ecx, 3648
220:
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-64], xmm0
	sub ecx, 64
	jne 220b
	add rsp, 3648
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
	mov QWORD PTR [rsp+160], r11
	add rsp, 168
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pss_verify_precomputed_rsa_ifma:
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
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+80], rax
	xor eax, eax
	sub rsp, 392
	.cfi_def_cfa_offset 496
	mov QWORD PTR [rsp+328], rbx
	mov QWORD PTR [rsp+336], rbp
	mov QWORD PTR [rsp+344], r12
	mov QWORD PTR [rsp+144], rdi
	mov QWORD PTR [rsp+136], rsi
	mov QWORD PTR [rsp+152], rdx
	mov QWORD PTR [rsp+160], rcx
	mov QWORD PTR [rsp+296], r8
	mov rax, QWORD PTR [rsp+400]
	mov QWORD PTR [rsp+304], rax
	mov rax, QWORD PTR [rsp+432]
	mov QWORD PTR [rsp+168], rax
	mov rax, QWORD PTR [rsp+440]
	mov QWORD PTR [rsp+176], rax
	mov rsi, QWORD PTR [rsp+144]
	movzx eax, BYTE PTR [rsi]
	test rax, rax
	mov r11, QWORD PTR [rsp+464]
	mov r11, QWORD PTR [r11+40]
	mov QWORD PTR [rsp+376], r11
	je 20f
	mov rdx, QWORD PTR [rsp+136]
	shl rdx, 3
	sub rdx, 1
	cmp rax, 2
	sbb rdx, 0
	cmp rax, 4
	sbb rdx, 0
	cmp rax, 8
	sbb rdx, 0
	cmp rax, 16
	sbb rdx, 0
	cmp rax, 32
	sbb rdx, 0
	cmp rax, 64
	sbb rdx, 0
	cmp rax, 128
	sbb rdx, 0
	mov QWORD PTR [rsp+216], rdx
	mov rax, rdx
	add rax, 7
	shr rax, 3
	mov QWORD PTR [rsp+224], rax
	mov r8, QWORD PTR [rsp+136]
	sub r8, rax
	mov QWORD PTR [rsp+208], r8
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+168]
	add rax, 8192
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+176]
	sub rax, 1024
	mov QWORD PTR [rsp+24], rax
	mov rdi, QWORD PTR [rsp+168]
	mov rsi, QWORD PTR [rsp+136]
	mov rdx, QWORD PTR [rsp+448]
	mov rcx, QWORD PTR [rsp+456]
	mov r8, QWORD PTR [rsp+152]
	mov r9, QWORD PTR [rsp+160]
	call {vg_rsa_public_precomputed_checked_ifma}
	mov rcx, QWORD PTR [rsp+168]
	movzx r9d, BYTE PTR [rcx]
	mov r10, QWORD PTR [rsp+208]
	xor r11d, r11d
	sub r11, r10
	and r9, r11
	cmp r9, 1
	sbb r9, r9
	mov QWORD PTR [rsp+264], r9
	mov rdi, QWORD PTR [rsp+296]
	mov rsi, rcx
	add rsi, r10
	mov rdx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+416]
	mov r9, QWORD PTR [rsp+424]
	mov rax, QWORD PTR [rsp+136]
	add rax, 7
	shr rax, 3
	mov r10, QWORD PTR [rsp+176]
	sub r10, rax
	mov QWORD PTR [rsp+8], r10
	shl rax, 3
	add rax, rcx
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+464]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+472]
	mov QWORD PTR [rsp+24], rax
	mov rcx, QWORD PTR [rsp+216]
	mov r11, QWORD PTR [rsp+376]
	cmp r11, 0
	je 22f
	cmp r11, 1
	je 24f
	cmp r11, 2
	je 26f
	cmp r11, 3
	je 28f
	cmp r11, 4
	je 210f
	cmp r11, 5
	je 212f
	cmp r11, 6
	je 214f
	call {vg_rsa_pss_sha512_256_check_encoding}
	jmp 215f
214:
	call {vg_rsa_pss_sha512_224_check_encoding}
215:
	jmp 213f
212:
	call {vg_rsa_pss_sha512_check_encoding}
213:
	jmp 211f
210:
	call {vg_rsa_pss_sha384_check_encoding}
211:
	jmp 29f
28:
	call {vg_rsa_pss_sha256_check_encoding}
29:
	jmp 27f
26:
	call {vg_rsa_pss_sha224_check_encoding}
27:
	jmp 25f
24:
	call {vg_rsa_pss_sha1_check_encoding}
25:
	jmp 23f
22:
	call {vg_rsa_pss_md5_check_encoding}
23:
	and rax, QWORD PTR [rsp+264]
	jmp 21f
20:
	xor eax, eax
21:
	mov rbx, QWORD PTR [rsp+328]
	mov rbp, QWORD PTR [rsp+336]
	mov r12, QWORD PTR [rsp+344]
	add rsp, 392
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
	mov QWORD PTR [rsp], r11
	sub rsp, 800
	.cfi_def_cfa_offset 912
	vmovdqu YMMWORD PTR [rsp+768], ymm0
	vmovdqu YMMWORD PTR [rsp+736], ymm0
	vmovdqu YMMWORD PTR [rsp+704], ymm0
	vmovdqu YMMWORD PTR [rsp+672], ymm0
	vmovdqu YMMWORD PTR [rsp+640], ymm0
	vmovdqu YMMWORD PTR [rsp+608], ymm0
	vmovdqu YMMWORD PTR [rsp+576], ymm0
	vmovdqu YMMWORD PTR [rsp+544], ymm0
	vmovdqu YMMWORD PTR [rsp+512], ymm0
	vmovdqu YMMWORD PTR [rsp+480], ymm0
	vmovdqu YMMWORD PTR [rsp+448], ymm0
	vmovdqu YMMWORD PTR [rsp+416], ymm0
	vmovdqu YMMWORD PTR [rsp+384], ymm0
	vmovdqu YMMWORD PTR [rsp+352], ymm0
	vmovdqu YMMWORD PTR [rsp+320], ymm0
	vmovdqu YMMWORD PTR [rsp+288], ymm0
	vmovdqu YMMWORD PTR [rsp+256], ymm0
	vmovdqu YMMWORD PTR [rsp+224], ymm0
	vmovdqu YMMWORD PTR [rsp+192], ymm0
	vmovdqu YMMWORD PTR [rsp+160], ymm0
	vmovdqu YMMWORD PTR [rsp+128], ymm0
	vmovdqu YMMWORD PTR [rsp+96], ymm0
	vmovdqu YMMWORD PTR [rsp+64], ymm0
	vmovdqu YMMWORD PTR [rsp+32], ymm0
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 800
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
	mov QWORD PTR [rsp+80], r11
	add rsp, 88
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pss_verify_precomputed_rsa_adx:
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
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+80], rax
	xor eax, eax
	sub rsp, 392
	.cfi_def_cfa_offset 496
	mov QWORD PTR [rsp+328], rbx
	mov QWORD PTR [rsp+336], rbp
	mov QWORD PTR [rsp+344], r12
	mov QWORD PTR [rsp+144], rdi
	mov QWORD PTR [rsp+136], rsi
	mov QWORD PTR [rsp+152], rdx
	mov QWORD PTR [rsp+160], rcx
	mov QWORD PTR [rsp+296], r8
	mov rax, QWORD PTR [rsp+400]
	mov QWORD PTR [rsp+304], rax
	mov rax, QWORD PTR [rsp+432]
	mov QWORD PTR [rsp+168], rax
	mov rax, QWORD PTR [rsp+440]
	mov QWORD PTR [rsp+176], rax
	mov rsi, QWORD PTR [rsp+144]
	movzx eax, BYTE PTR [rsi]
	test rax, rax
	mov r11, QWORD PTR [rsp+464]
	mov r11, QWORD PTR [r11+40]
	mov QWORD PTR [rsp+376], r11
	je 20f
	mov rdx, QWORD PTR [rsp+136]
	shl rdx, 3
	sub rdx, 1
	cmp rax, 2
	sbb rdx, 0
	cmp rax, 4
	sbb rdx, 0
	cmp rax, 8
	sbb rdx, 0
	cmp rax, 16
	sbb rdx, 0
	cmp rax, 32
	sbb rdx, 0
	cmp rax, 64
	sbb rdx, 0
	cmp rax, 128
	sbb rdx, 0
	mov QWORD PTR [rsp+216], rdx
	mov rax, rdx
	add rax, 7
	shr rax, 3
	mov QWORD PTR [rsp+224], rax
	mov r8, QWORD PTR [rsp+136]
	sub r8, rax
	mov QWORD PTR [rsp+208], r8
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+168]
	add rax, 8192
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+176]
	sub rax, 1024
	mov QWORD PTR [rsp+24], rax
	mov rdi, QWORD PTR [rsp+168]
	mov rsi, QWORD PTR [rsp+136]
	mov rdx, QWORD PTR [rsp+448]
	mov rcx, QWORD PTR [rsp+456]
	mov r8, QWORD PTR [rsp+152]
	mov r9, QWORD PTR [rsp+160]
	call {vg_rsa_public_precomputed_checked_adx}
	mov rcx, QWORD PTR [rsp+168]
	movzx r9d, BYTE PTR [rcx]
	mov r10, QWORD PTR [rsp+208]
	xor r11d, r11d
	sub r11, r10
	and r9, r11
	cmp r9, 1
	sbb r9, r9
	mov QWORD PTR [rsp+264], r9
	mov rdi, QWORD PTR [rsp+296]
	mov rsi, rcx
	add rsi, r10
	mov rdx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+416]
	mov r9, QWORD PTR [rsp+424]
	mov rax, QWORD PTR [rsp+136]
	add rax, 7
	shr rax, 3
	mov r10, QWORD PTR [rsp+176]
	sub r10, rax
	mov QWORD PTR [rsp+8], r10
	shl rax, 3
	add rax, rcx
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+464]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+472]
	mov QWORD PTR [rsp+24], rax
	mov rcx, QWORD PTR [rsp+216]
	mov r11, QWORD PTR [rsp+376]
	cmp r11, 0
	je 22f
	cmp r11, 1
	je 24f
	cmp r11, 2
	je 26f
	cmp r11, 3
	je 28f
	cmp r11, 4
	je 210f
	cmp r11, 5
	je 212f
	cmp r11, 6
	je 214f
	call {vg_rsa_pss_sha512_256_check_encoding}
	jmp 215f
214:
	call {vg_rsa_pss_sha512_224_check_encoding}
215:
	jmp 213f
212:
	call {vg_rsa_pss_sha512_check_encoding}
213:
	jmp 211f
210:
	call {vg_rsa_pss_sha384_check_encoding}
211:
	jmp 29f
28:
	call {vg_rsa_pss_sha256_check_encoding}
29:
	jmp 27f
26:
	call {vg_rsa_pss_sha224_check_encoding}
27:
	jmp 25f
24:
	call {vg_rsa_pss_sha1_check_encoding}
25:
	jmp 23f
22:
	call {vg_rsa_pss_md5_check_encoding}
23:
	and rax, QWORD PTR [rsp+264]
	jmp 21f
20:
	xor eax, eax
21:
	mov rbx, QWORD PTR [rsp+328]
	mov rbp, QWORD PTR [rsp+336]
	mov r12, QWORD PTR [rsp+344]
	add rsp, 392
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
	mov QWORD PTR [rsp], r11
	sub rsp, 800
	.cfi_def_cfa_offset 912
	movdqu XMMWORD PTR [rsp+784], xmm0
	movdqu XMMWORD PTR [rsp+768], xmm0
	movdqu XMMWORD PTR [rsp+752], xmm0
	movdqu XMMWORD PTR [rsp+736], xmm0
	movdqu XMMWORD PTR [rsp+720], xmm0
	movdqu XMMWORD PTR [rsp+704], xmm0
	movdqu XMMWORD PTR [rsp+688], xmm0
	movdqu XMMWORD PTR [rsp+672], xmm0
	movdqu XMMWORD PTR [rsp+656], xmm0
	movdqu XMMWORD PTR [rsp+640], xmm0
	movdqu XMMWORD PTR [rsp+624], xmm0
	movdqu XMMWORD PTR [rsp+608], xmm0
	movdqu XMMWORD PTR [rsp+592], xmm0
	movdqu XMMWORD PTR [rsp+576], xmm0
	movdqu XMMWORD PTR [rsp+560], xmm0
	movdqu XMMWORD PTR [rsp+544], xmm0
	movdqu XMMWORD PTR [rsp+528], xmm0
	movdqu XMMWORD PTR [rsp+512], xmm0
	movdqu XMMWORD PTR [rsp+496], xmm0
	movdqu XMMWORD PTR [rsp+480], xmm0
	movdqu XMMWORD PTR [rsp+464], xmm0
	movdqu XMMWORD PTR [rsp+448], xmm0
	movdqu XMMWORD PTR [rsp+432], xmm0
	movdqu XMMWORD PTR [rsp+416], xmm0
	movdqu XMMWORD PTR [rsp+400], xmm0
	movdqu XMMWORD PTR [rsp+384], xmm0
	movdqu XMMWORD PTR [rsp+368], xmm0
	movdqu XMMWORD PTR [rsp+352], xmm0
	movdqu XMMWORD PTR [rsp+336], xmm0
	movdqu XMMWORD PTR [rsp+320], xmm0
	movdqu XMMWORD PTR [rsp+304], xmm0
	movdqu XMMWORD PTR [rsp+288], xmm0
	movdqu XMMWORD PTR [rsp+272], xmm0
	movdqu XMMWORD PTR [rsp+256], xmm0
	movdqu XMMWORD PTR [rsp+240], xmm0
	movdqu XMMWORD PTR [rsp+224], xmm0
	movdqu XMMWORD PTR [rsp+208], xmm0
	movdqu XMMWORD PTR [rsp+192], xmm0
	movdqu XMMWORD PTR [rsp+176], xmm0
	movdqu XMMWORD PTR [rsp+160], xmm0
	movdqu XMMWORD PTR [rsp+144], xmm0
	movdqu XMMWORD PTR [rsp+128], xmm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 800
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
	mov QWORD PTR [rsp+80], r11
	add rsp, 88
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_pss_verify_precomputed:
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
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+80], rax
	xor eax, eax
	sub rsp, 392
	.cfi_def_cfa_offset 496
	mov QWORD PTR [rsp+328], rbx
	mov QWORD PTR [rsp+336], rbp
	mov QWORD PTR [rsp+344], r12
	mov QWORD PTR [rsp+144], rdi
	mov QWORD PTR [rsp+136], rsi
	mov QWORD PTR [rsp+152], rdx
	mov QWORD PTR [rsp+160], rcx
	mov QWORD PTR [rsp+296], r8
	mov rax, QWORD PTR [rsp+400]
	mov QWORD PTR [rsp+304], rax
	mov rax, QWORD PTR [rsp+432]
	mov QWORD PTR [rsp+168], rax
	mov rax, QWORD PTR [rsp+440]
	mov QWORD PTR [rsp+176], rax
	mov rsi, QWORD PTR [rsp+144]
	movzx eax, BYTE PTR [rsi]
	test rax, rax
	mov r11, QWORD PTR [rsp+464]
	mov r11, QWORD PTR [r11+40]
	mov QWORD PTR [rsp+376], r11
	je 20f
	mov rdx, QWORD PTR [rsp+136]
	shl rdx, 3
	sub rdx, 1
	cmp rax, 2
	sbb rdx, 0
	cmp rax, 4
	sbb rdx, 0
	cmp rax, 8
	sbb rdx, 0
	cmp rax, 16
	sbb rdx, 0
	cmp rax, 32
	sbb rdx, 0
	cmp rax, 64
	sbb rdx, 0
	cmp rax, 128
	sbb rdx, 0
	mov QWORD PTR [rsp+216], rdx
	mov rax, rdx
	add rax, 7
	shr rax, 3
	mov QWORD PTR [rsp+224], rax
	mov r8, QWORD PTR [rsp+136]
	sub r8, rax
	mov QWORD PTR [rsp+208], r8
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+168]
	add rax, 8192
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+176]
	sub rax, 1024
	mov QWORD PTR [rsp+24], rax
	mov rdi, QWORD PTR [rsp+168]
	mov rsi, QWORD PTR [rsp+136]
	mov rdx, QWORD PTR [rsp+448]
	mov rcx, QWORD PTR [rsp+456]
	mov r8, QWORD PTR [rsp+152]
	mov r9, QWORD PTR [rsp+160]
	call {vg_rsa_public_precomputed_checked}
	mov rcx, QWORD PTR [rsp+168]
	movzx r9d, BYTE PTR [rcx]
	mov r10, QWORD PTR [rsp+208]
	xor r11d, r11d
	sub r11, r10
	and r9, r11
	cmp r9, 1
	sbb r9, r9
	mov QWORD PTR [rsp+264], r9
	mov rdi, QWORD PTR [rsp+296]
	mov rsi, rcx
	add rsi, r10
	mov rdx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+416]
	mov r9, QWORD PTR [rsp+424]
	mov rax, QWORD PTR [rsp+136]
	add rax, 7
	shr rax, 3
	mov r10, QWORD PTR [rsp+176]
	sub r10, rax
	mov QWORD PTR [rsp+8], r10
	shl rax, 3
	add rax, rcx
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+464]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+472]
	mov QWORD PTR [rsp+24], rax
	mov rcx, QWORD PTR [rsp+216]
	mov r11, QWORD PTR [rsp+376]
	cmp r11, 0
	je 22f
	cmp r11, 1
	je 24f
	cmp r11, 2
	je 26f
	cmp r11, 3
	je 28f
	cmp r11, 4
	je 210f
	cmp r11, 5
	je 212f
	cmp r11, 6
	je 214f
	call {vg_rsa_pss_sha512_256_check_encoding}
	jmp 215f
214:
	call {vg_rsa_pss_sha512_224_check_encoding}
215:
	jmp 213f
212:
	call {vg_rsa_pss_sha512_check_encoding}
213:
	jmp 211f
210:
	call {vg_rsa_pss_sha384_check_encoding}
211:
	jmp 29f
28:
	call {vg_rsa_pss_sha256_check_encoding}
29:
	jmp 27f
26:
	call {vg_rsa_pss_sha224_check_encoding}
27:
	jmp 25f
24:
	call {vg_rsa_pss_sha1_check_encoding}
25:
	jmp 23f
22:
	call {vg_rsa_pss_md5_check_encoding}
23:
	and rax, QWORD PTR [rsp+264]
	jmp 21f
20:
	xor eax, eax
21:
	mov rbx, QWORD PTR [rsp+328]
	mov rbp, QWORD PTR [rsp+336]
	mov r12, QWORD PTR [rsp+344]
	add rsp, 392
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
	mov QWORD PTR [rsp], r11
	sub rsp, 800
	.cfi_def_cfa_offset 912
	movdqu XMMWORD PTR [rsp+784], xmm0
	movdqu XMMWORD PTR [rsp+768], xmm0
	movdqu XMMWORD PTR [rsp+752], xmm0
	movdqu XMMWORD PTR [rsp+736], xmm0
	movdqu XMMWORD PTR [rsp+720], xmm0
	movdqu XMMWORD PTR [rsp+704], xmm0
	movdqu XMMWORD PTR [rsp+688], xmm0
	movdqu XMMWORD PTR [rsp+672], xmm0
	movdqu XMMWORD PTR [rsp+656], xmm0
	movdqu XMMWORD PTR [rsp+640], xmm0
	movdqu XMMWORD PTR [rsp+624], xmm0
	movdqu XMMWORD PTR [rsp+608], xmm0
	movdqu XMMWORD PTR [rsp+592], xmm0
	movdqu XMMWORD PTR [rsp+576], xmm0
	movdqu XMMWORD PTR [rsp+560], xmm0
	movdqu XMMWORD PTR [rsp+544], xmm0
	movdqu XMMWORD PTR [rsp+528], xmm0
	movdqu XMMWORD PTR [rsp+512], xmm0
	movdqu XMMWORD PTR [rsp+496], xmm0
	movdqu XMMWORD PTR [rsp+480], xmm0
	movdqu XMMWORD PTR [rsp+464], xmm0
	movdqu XMMWORD PTR [rsp+448], xmm0
	movdqu XMMWORD PTR [rsp+432], xmm0
	movdqu XMMWORD PTR [rsp+416], xmm0
	movdqu XMMWORD PTR [rsp+400], xmm0
	movdqu XMMWORD PTR [rsp+384], xmm0
	movdqu XMMWORD PTR [rsp+368], xmm0
	movdqu XMMWORD PTR [rsp+352], xmm0
	movdqu XMMWORD PTR [rsp+336], xmm0
	movdqu XMMWORD PTR [rsp+320], xmm0
	movdqu XMMWORD PTR [rsp+304], xmm0
	movdqu XMMWORD PTR [rsp+288], xmm0
	movdqu XMMWORD PTR [rsp+272], xmm0
	movdqu XMMWORD PTR [rsp+256], xmm0
	movdqu XMMWORD PTR [rsp+240], xmm0
	movdqu XMMWORD PTR [rsp+224], xmm0
	movdqu XMMWORD PTR [rsp+208], xmm0
	movdqu XMMWORD PTR [rsp+192], xmm0
	movdqu XMMWORD PTR [rsp+176], xmm0
	movdqu XMMWORD PTR [rsp+160], xmm0
	movdqu XMMWORD PTR [rsp+144], xmm0
	movdqu XMMWORD PTR [rsp+128], xmm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 800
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
	mov QWORD PTR [rsp+80], r11
	add rsp, 88
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6
