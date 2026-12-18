// The functions of `src/rsa_oaep.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_oaep_decrypt_precomputed_crt_ifma512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 184
	.cfi_def_cfa_offset 200
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 200
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+144], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+160], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+168], rax
	xor eax, eax
	sub rsp, 296
	.cfi_def_cfa_offset 496
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 496
	mov QWORD PTR [rsp+168], rdi
	mov QWORD PTR [rsp+232], rdx
	mov QWORD PTR [rsp+176], rcx
	mov QWORD PTR [rsp+184], r8
	mov QWORD PTR [rsp+192], r9
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+200], rax
	mov rax, QWORD PTR [rsp+392]
	mov QWORD PTR [rsp+216], rax
	mov rax, QWORD PTR [rsp+400]
	mov QWORD PTR [rsp+224], rax
	mov rax, QWORD PTR [rsp+424]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+432]
	mov QWORD PTR [rsp+208], rax
	mov rax, QWORD PTR [rsp+408]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+376]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+384]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+112]
	add rax, 8192
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+208]
	sub rax, 1024
	mov QWORD PTR [rsp+104], rax
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	mov rdx, QWORD PTR [rsp+176]
	mov rcx, QWORD PTR [rsp+184]
	mov r8, QWORD PTR [rsp+192]
	mov r9, QWORD PTR [rsp+200]
	mov rax, QWORD PTR [rsp+456]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+464]
	mov QWORD PTR [rsp+120], rax
	call {vg_rsa_private_checked_precomputed_ifma512}
	mov r11, QWORD PTR [rsp+424]
	mov QWORD PTR [rsp+112], r11
	mov r11, QWORD PTR [rsp+440]
	mov QWORD PTR [rsp+280], r11
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+48]
	mov QWORD PTR [rsp+104], r11
	mov eax, eax
	mov QWORD PTR [rsp+240], rax
	mov rcx, QWORD PTR [rsp+104]
	add rcx, rcx
	add rcx, 2
	mov rax, QWORD PTR [rsp+184]
	cmp rax, rcx
	jb 20f
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+216]
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3392
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rax, QWORD PTR [rsp+112]
	add rax, 1
	mov rdx, QWORD PTR [rsp+104]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	add rcx, rdx
	mov r9, QWORD PTR [rsp+184]
	sub r9, rdx
	sub r9, 1
	mov QWORD PTR [rsp+136], rax
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+128], r9
	mov rax, QWORD PTR [rsp+448]
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+280]
	mov rax, QWORD PTR [rax+48]
	mov QWORD PTR [rsp+288], rax
	xor eax, eax
	mov QWORD PTR [rsp+152], rax
	mov QWORD PTR [rsp+160], rax
22:
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+128]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3456
	mov rax, QWORD PTR [rsp+152]
	mov BYTE PTR [rdx+3], al
	shr rax, 8
	mov BYTE PTR [rdx+2], al
	shr rax, 8
	mov BYTE PTR [rdx+1], al
	shr rax, 8
	mov BYTE PTR [rdx], al
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	mov ecx, 4
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	add rsi, 4
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3328
	mov rdx, QWORD PTR [rsp+160]
	mov rdi, QWORD PTR [rsp+136]
	add rdi, rdx
	mov rax, QWORD PTR [rsp+144]
	sub rax, rdx
	mov r10, QWORD PTR [rsp+288]
	cmp rax, r10
	jb 23f
	jmp 24f
23:
	mov r10, rax
24:
	xor r8d, r8d
25:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edx, BYTE PTR [rdi+r8*1]
	xor rdx, rax
	mov BYTE PTR [rdi+r8*1], dl
	add r8, 1
	cmp r8, r10
	jne 25b
	mov rax, QWORD PTR [rsp+152]
	add rax, 1
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+160]
	add rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+160], rax
	cmp rax, QWORD PTR [rsp+144]
	jb 22b
	mov rax, QWORD PTR [rsp+112]
	add rax, 1
	mov r9, QWORD PTR [rsp+104]
	add rax, r9
	mov rdx, QWORD PTR [rsp+184]
	sub rdx, r9
	sub rdx, 1
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	mov QWORD PTR [rsp+136], rax
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+128], r9
	mov rax, QWORD PTR [rsp+448]
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+280]
	mov rax, QWORD PTR [rax+48]
	mov QWORD PTR [rsp+288], rax
	xor eax, eax
	mov QWORD PTR [rsp+152], rax
	mov QWORD PTR [rsp+160], rax
26:
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+128]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3456
	mov rax, QWORD PTR [rsp+152]
	mov BYTE PTR [rdx+3], al
	shr rax, 8
	mov BYTE PTR [rdx+2], al
	shr rax, 8
	mov BYTE PTR [rdx+1], al
	shr rax, 8
	mov BYTE PTR [rdx], al
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	mov ecx, 4
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	add rsi, 4
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3328
	mov rdx, QWORD PTR [rsp+160]
	mov rdi, QWORD PTR [rsp+136]
	add rdi, rdx
	mov rax, QWORD PTR [rsp+144]
	sub rax, rdx
	mov r10, QWORD PTR [rsp+288]
	cmp rax, r10
	jb 27f
	jmp 28f
27:
	mov r10, rax
28:
	xor r8d, r8d
29:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edx, BYTE PTR [rdi+r8*1]
	xor rdx, rax
	mov BYTE PTR [rdi+r8*1], dl
	add r8, 1
	cmp r8, r10
	jne 29b
	mov rax, QWORD PTR [rsp+152]
	add rax, 1
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+160]
	add rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+160], rax
	cmp rax, QWORD PTR [rsp+144]
	jb 26b
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3392
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 1
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 0
	mov r10, QWORD PTR [rsp+104]
	add rdi, r10
	movzx edx, BYTE PTR [rsi]
	xor r8d, r8d
210:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx r9d, BYTE PTR [rdi+r8*1]
	xor rax, r9
	or rdx, rax
	add r8, 1
	cmp r8, r10
	jne 210b
	mov QWORD PTR [rsp+248], rdx
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 1
	mov r10, QWORD PTR [rsp+184]
	mov r11, QWORD PTR [rsp+104]
	sub r10, r11
	sub r10, r11
	sub r10, 1
	add rdi, r11
	add rdi, r11
	mov rdx, -1
	xor esi, esi
	mov rcx, QWORD PTR [rsp+248]
	xor r8d, r8d
211:
	movzx eax, BYTE PTR [rdi+r8*1]
	mov r9, rax
	cmp r9, 1
	sbb r9, r9
	mov r11, rax
	xor r11, 1
	cmp r11, 1
	sbb r11, r11
	mov rax, r9
	or rax, r11
	xor rax, -1
	and rax, rdx
	or rcx, rax
	mov rax, r8
	and rax, rdx
	and rax, r11
	or rsi, rax
	xor r11, -1
	and rdx, r11
	add r8, 1
	cmp r8, r10
	jne 211b
	or rcx, rdx
	mov QWORD PTR [rsp+248], rcx
	mov QWORD PTR [rsp+256], rsi
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 1
	mov r10, QWORD PTR [rsp+184]
	mov r11, QWORD PTR [rsp+104]
	sub r10, r11
	sub r10, r11
	sub r10, 1
	add rsi, r11
	add rsi, r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1024
	xor eax, eax
	xor r8d, r8d
212:
	mov QWORD PTR [rcx+r8*1], rax
	add r8, 8
	cmp r8, 2048
	jne 212b
	xor r8d, r8d
213:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rcx+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 213b
	mov rax, QWORD PTR [rsp+256]
	add rax, 1
	mov QWORD PTR [rsp+272], rax
	mov edx, 1
	mov r10d, 10
214:
	mov rsi, rdx
	add rsi, rcx
	mov r11, QWORD PTR [rsp+272]
	and r11, 1
	xor r9d, r9d
	sub r9, r11
	xor r8d, r8d
215:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edi, BYTE PTR [rsi+r8*1]
	xor rdi, rax
	and rdi, r9
	xor rax, rdi
	mov BYTE PTR [rcx+r8*1], al
	add r8, 1
	cmp r8, 1024
	jne 215b
	mov rax, QWORD PTR [rsp+272]
	shr rax, 1
	mov QWORD PTR [rsp+272], rax
	add rdx, rdx
	sub r10, 1
	jne 214b
	mov rax, QWORD PTR [rsp+240]
	xor rax, 1
	cmp rax, 1
	sbb rax, rax
	mov r11, QWORD PTR [rsp+248]
	cmp r11, 1
	sbb r11, r11
	and r11, rax
	mov QWORD PTR [rsp+264], r11
	mov rdi, QWORD PTR [rsp+168]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1024
	mov r10, QWORD PTR [rsp+184]
	mov r11, QWORD PTR [rsp+264]
	xor r8d, r8d
216:
	movzx eax, BYTE PTR [rcx+r8*1]
	and rax, r11
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 216b
	mov r11, QWORD PTR [rsp+264]
	mov rax, QWORD PTR [rsp+184]
	sub rax, QWORD PTR [rsp+104]
	sub rax, QWORD PTR [rsp+104]
	sub rax, 2
	sub rax, QWORD PTR [rsp+256]
	and rax, r11
	mov rdi, QWORD PTR [rsp+232]
	mov QWORD PTR [rdi], rax
	and r11, 1
	mov rax, QWORD PTR [rsp+240]
	xor rax, 2
	cmp rax, 1
	sbb rax, rax
	and rax, 2
	or rax, r11
	jmp 21f
20:
	mov rdi, QWORD PTR [rsp+168]
	mov r10, QWORD PTR [rsp+184]
	xor eax, eax
	xor r8d, r8d
217:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 217b
	mov rdi, QWORD PTR [rsp+232]
	mov QWORD PTR [rdi], rax
	mov rax, QWORD PTR [rsp+240]
	xor rax, 2
	cmp rax, 1
	sbb rax, rax
	and rax, 2
21:
	add rsp, 296
	.cfi_def_cfa_offset 200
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
	.cfi_def_cfa_offset 208
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 208
	mov QWORD PTR [rsp], r11
	sub rsp, 1520
	.cfi_def_cfa_offset 1728
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1728
	mov ecx, 1408
218:
	vmovdqu YMMWORD PTR [rsp+rcx*1+80], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	add ecx, -128
	jne 218b
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1520
	.cfi_def_cfa_offset 208
	add rsp, 8
	.cfi_def_cfa_offset 200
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
	mov QWORD PTR [rsp+168], r11
	add rsp, 184
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_oaep_decrypt_precomputed_crt_ifma:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 184
	.cfi_def_cfa_offset 200
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 200
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+144], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+160], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+168], rax
	xor eax, eax
	sub rsp, 296
	.cfi_def_cfa_offset 496
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 496
	mov QWORD PTR [rsp+168], rdi
	mov QWORD PTR [rsp+232], rdx
	mov QWORD PTR [rsp+176], rcx
	mov QWORD PTR [rsp+184], r8
	mov QWORD PTR [rsp+192], r9
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+200], rax
	mov rax, QWORD PTR [rsp+392]
	mov QWORD PTR [rsp+216], rax
	mov rax, QWORD PTR [rsp+400]
	mov QWORD PTR [rsp+224], rax
	mov rax, QWORD PTR [rsp+424]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+432]
	mov QWORD PTR [rsp+208], rax
	mov rax, QWORD PTR [rsp+408]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+376]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+384]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+112]
	add rax, 8192
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+208]
	sub rax, 1024
	mov QWORD PTR [rsp+104], rax
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	mov rdx, QWORD PTR [rsp+176]
	mov rcx, QWORD PTR [rsp+184]
	mov r8, QWORD PTR [rsp+192]
	mov r9, QWORD PTR [rsp+200]
	mov rax, QWORD PTR [rsp+456]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+464]
	mov QWORD PTR [rsp+120], rax
	call {vg_rsa_private_checked_precomputed_ifma}
	mov r11, QWORD PTR [rsp+424]
	mov QWORD PTR [rsp+112], r11
	mov r11, QWORD PTR [rsp+440]
	mov QWORD PTR [rsp+280], r11
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+48]
	mov QWORD PTR [rsp+104], r11
	mov eax, eax
	mov QWORD PTR [rsp+240], rax
	mov rcx, QWORD PTR [rsp+104]
	add rcx, rcx
	add rcx, 2
	mov rax, QWORD PTR [rsp+184]
	cmp rax, rcx
	jb 20f
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+216]
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3392
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rax, QWORD PTR [rsp+112]
	add rax, 1
	mov rdx, QWORD PTR [rsp+104]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	add rcx, rdx
	mov r9, QWORD PTR [rsp+184]
	sub r9, rdx
	sub r9, 1
	mov QWORD PTR [rsp+136], rax
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+128], r9
	mov rax, QWORD PTR [rsp+448]
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+280]
	mov rax, QWORD PTR [rax+48]
	mov QWORD PTR [rsp+288], rax
	xor eax, eax
	mov QWORD PTR [rsp+152], rax
	mov QWORD PTR [rsp+160], rax
22:
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+128]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3456
	mov rax, QWORD PTR [rsp+152]
	mov BYTE PTR [rdx+3], al
	shr rax, 8
	mov BYTE PTR [rdx+2], al
	shr rax, 8
	mov BYTE PTR [rdx+1], al
	shr rax, 8
	mov BYTE PTR [rdx], al
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	mov ecx, 4
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	add rsi, 4
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3328
	mov rdx, QWORD PTR [rsp+160]
	mov rdi, QWORD PTR [rsp+136]
	add rdi, rdx
	mov rax, QWORD PTR [rsp+144]
	sub rax, rdx
	mov r10, QWORD PTR [rsp+288]
	cmp rax, r10
	jb 23f
	jmp 24f
23:
	mov r10, rax
24:
	xor r8d, r8d
25:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edx, BYTE PTR [rdi+r8*1]
	xor rdx, rax
	mov BYTE PTR [rdi+r8*1], dl
	add r8, 1
	cmp r8, r10
	jne 25b
	mov rax, QWORD PTR [rsp+152]
	add rax, 1
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+160]
	add rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+160], rax
	cmp rax, QWORD PTR [rsp+144]
	jb 22b
	mov rax, QWORD PTR [rsp+112]
	add rax, 1
	mov r9, QWORD PTR [rsp+104]
	add rax, r9
	mov rdx, QWORD PTR [rsp+184]
	sub rdx, r9
	sub rdx, 1
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	mov QWORD PTR [rsp+136], rax
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+128], r9
	mov rax, QWORD PTR [rsp+448]
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+280]
	mov rax, QWORD PTR [rax+48]
	mov QWORD PTR [rsp+288], rax
	xor eax, eax
	mov QWORD PTR [rsp+152], rax
	mov QWORD PTR [rsp+160], rax
26:
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+128]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3456
	mov rax, QWORD PTR [rsp+152]
	mov BYTE PTR [rdx+3], al
	shr rax, 8
	mov BYTE PTR [rdx+2], al
	shr rax, 8
	mov BYTE PTR [rdx+1], al
	shr rax, 8
	mov BYTE PTR [rdx], al
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	mov ecx, 4
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	add rsi, 4
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3328
	mov rdx, QWORD PTR [rsp+160]
	mov rdi, QWORD PTR [rsp+136]
	add rdi, rdx
	mov rax, QWORD PTR [rsp+144]
	sub rax, rdx
	mov r10, QWORD PTR [rsp+288]
	cmp rax, r10
	jb 27f
	jmp 28f
27:
	mov r10, rax
28:
	xor r8d, r8d
29:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edx, BYTE PTR [rdi+r8*1]
	xor rdx, rax
	mov BYTE PTR [rdi+r8*1], dl
	add r8, 1
	cmp r8, r10
	jne 29b
	mov rax, QWORD PTR [rsp+152]
	add rax, 1
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+160]
	add rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+160], rax
	cmp rax, QWORD PTR [rsp+144]
	jb 26b
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3392
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 1
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 0
	mov r10, QWORD PTR [rsp+104]
	add rdi, r10
	movzx edx, BYTE PTR [rsi]
	xor r8d, r8d
210:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx r9d, BYTE PTR [rdi+r8*1]
	xor rax, r9
	or rdx, rax
	add r8, 1
	cmp r8, r10
	jne 210b
	mov QWORD PTR [rsp+248], rdx
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 1
	mov r10, QWORD PTR [rsp+184]
	mov r11, QWORD PTR [rsp+104]
	sub r10, r11
	sub r10, r11
	sub r10, 1
	add rdi, r11
	add rdi, r11
	mov rdx, -1
	xor esi, esi
	mov rcx, QWORD PTR [rsp+248]
	xor r8d, r8d
211:
	movzx eax, BYTE PTR [rdi+r8*1]
	mov r9, rax
	cmp r9, 1
	sbb r9, r9
	mov r11, rax
	xor r11, 1
	cmp r11, 1
	sbb r11, r11
	mov rax, r9
	or rax, r11
	xor rax, -1
	and rax, rdx
	or rcx, rax
	mov rax, r8
	and rax, rdx
	and rax, r11
	or rsi, rax
	xor r11, -1
	and rdx, r11
	add r8, 1
	cmp r8, r10
	jne 211b
	or rcx, rdx
	mov QWORD PTR [rsp+248], rcx
	mov QWORD PTR [rsp+256], rsi
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 1
	mov r10, QWORD PTR [rsp+184]
	mov r11, QWORD PTR [rsp+104]
	sub r10, r11
	sub r10, r11
	sub r10, 1
	add rsi, r11
	add rsi, r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1024
	xor eax, eax
	xor r8d, r8d
212:
	mov QWORD PTR [rcx+r8*1], rax
	add r8, 8
	cmp r8, 2048
	jne 212b
	xor r8d, r8d
213:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rcx+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 213b
	mov rax, QWORD PTR [rsp+256]
	add rax, 1
	mov QWORD PTR [rsp+272], rax
	mov edx, 1
	mov r10d, 10
214:
	mov rsi, rdx
	add rsi, rcx
	mov r11, QWORD PTR [rsp+272]
	and r11, 1
	xor r9d, r9d
	sub r9, r11
	xor r8d, r8d
215:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edi, BYTE PTR [rsi+r8*1]
	xor rdi, rax
	and rdi, r9
	xor rax, rdi
	mov BYTE PTR [rcx+r8*1], al
	add r8, 1
	cmp r8, 1024
	jne 215b
	mov rax, QWORD PTR [rsp+272]
	shr rax, 1
	mov QWORD PTR [rsp+272], rax
	add rdx, rdx
	sub r10, 1
	jne 214b
	mov rax, QWORD PTR [rsp+240]
	xor rax, 1
	cmp rax, 1
	sbb rax, rax
	mov r11, QWORD PTR [rsp+248]
	cmp r11, 1
	sbb r11, r11
	and r11, rax
	mov QWORD PTR [rsp+264], r11
	mov rdi, QWORD PTR [rsp+168]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1024
	mov r10, QWORD PTR [rsp+184]
	mov r11, QWORD PTR [rsp+264]
	xor r8d, r8d
216:
	movzx eax, BYTE PTR [rcx+r8*1]
	and rax, r11
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 216b
	mov r11, QWORD PTR [rsp+264]
	mov rax, QWORD PTR [rsp+184]
	sub rax, QWORD PTR [rsp+104]
	sub rax, QWORD PTR [rsp+104]
	sub rax, 2
	sub rax, QWORD PTR [rsp+256]
	and rax, r11
	mov rdi, QWORD PTR [rsp+232]
	mov QWORD PTR [rdi], rax
	and r11, 1
	mov rax, QWORD PTR [rsp+240]
	xor rax, 2
	cmp rax, 1
	sbb rax, rax
	and rax, 2
	or rax, r11
	jmp 21f
20:
	mov rdi, QWORD PTR [rsp+168]
	mov r10, QWORD PTR [rsp+184]
	xor eax, eax
	xor r8d, r8d
217:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 217b
	mov rdi, QWORD PTR [rsp+232]
	mov QWORD PTR [rdi], rax
	mov rax, QWORD PTR [rsp+240]
	xor rax, 2
	cmp rax, 1
	sbb rax, rax
	and rax, 2
21:
	add rsp, 296
	.cfi_def_cfa_offset 200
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
	.cfi_def_cfa_offset 208
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 208
	mov QWORD PTR [rsp], r11
	sub rsp, 1520
	.cfi_def_cfa_offset 1728
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1728
	mov ecx, 1408
218:
	vmovdqu YMMWORD PTR [rsp+rcx*1+80], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	add ecx, -128
	jne 218b
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1520
	.cfi_def_cfa_offset 208
	add rsp, 8
	.cfi_def_cfa_offset 200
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
	mov QWORD PTR [rsp+168], r11
	add rsp, 184
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_oaep_decrypt_precomputed_crt_adx:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 184
	.cfi_def_cfa_offset 200
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 200
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+144], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+160], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+168], rax
	xor eax, eax
	sub rsp, 296
	.cfi_def_cfa_offset 496
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 496
	mov QWORD PTR [rsp+168], rdi
	mov QWORD PTR [rsp+232], rdx
	mov QWORD PTR [rsp+176], rcx
	mov QWORD PTR [rsp+184], r8
	mov QWORD PTR [rsp+192], r9
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+200], rax
	mov rax, QWORD PTR [rsp+392]
	mov QWORD PTR [rsp+216], rax
	mov rax, QWORD PTR [rsp+400]
	mov QWORD PTR [rsp+224], rax
	mov rax, QWORD PTR [rsp+424]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+432]
	mov QWORD PTR [rsp+208], rax
	mov rax, QWORD PTR [rsp+408]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+376]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+384]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+112]
	add rax, 8192
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+208]
	sub rax, 1024
	mov QWORD PTR [rsp+104], rax
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	mov rdx, QWORD PTR [rsp+176]
	mov rcx, QWORD PTR [rsp+184]
	mov r8, QWORD PTR [rsp+192]
	mov r9, QWORD PTR [rsp+200]
	mov rax, QWORD PTR [rsp+456]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+464]
	mov QWORD PTR [rsp+120], rax
	call {vg_rsa_private_checked_precomputed_adx}
	mov r11, QWORD PTR [rsp+424]
	mov QWORD PTR [rsp+112], r11
	mov r11, QWORD PTR [rsp+440]
	mov QWORD PTR [rsp+280], r11
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+48]
	mov QWORD PTR [rsp+104], r11
	mov eax, eax
	mov QWORD PTR [rsp+240], rax
	mov rcx, QWORD PTR [rsp+104]
	add rcx, rcx
	add rcx, 2
	mov rax, QWORD PTR [rsp+184]
	cmp rax, rcx
	jb 20f
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+216]
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3392
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rax, QWORD PTR [rsp+112]
	add rax, 1
	mov rdx, QWORD PTR [rsp+104]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	add rcx, rdx
	mov r9, QWORD PTR [rsp+184]
	sub r9, rdx
	sub r9, 1
	mov QWORD PTR [rsp+136], rax
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+128], r9
	mov rax, QWORD PTR [rsp+448]
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+280]
	mov rax, QWORD PTR [rax+48]
	mov QWORD PTR [rsp+288], rax
	xor eax, eax
	mov QWORD PTR [rsp+152], rax
	mov QWORD PTR [rsp+160], rax
22:
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+128]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3456
	mov rax, QWORD PTR [rsp+152]
	mov BYTE PTR [rdx+3], al
	shr rax, 8
	mov BYTE PTR [rdx+2], al
	shr rax, 8
	mov BYTE PTR [rdx+1], al
	shr rax, 8
	mov BYTE PTR [rdx], al
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	mov ecx, 4
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	add rsi, 4
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3328
	mov rdx, QWORD PTR [rsp+160]
	mov rdi, QWORD PTR [rsp+136]
	add rdi, rdx
	mov rax, QWORD PTR [rsp+144]
	sub rax, rdx
	mov r10, QWORD PTR [rsp+288]
	cmp rax, r10
	jb 23f
	jmp 24f
23:
	mov r10, rax
24:
	xor r8d, r8d
25:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edx, BYTE PTR [rdi+r8*1]
	xor rdx, rax
	mov BYTE PTR [rdi+r8*1], dl
	add r8, 1
	cmp r8, r10
	jne 25b
	mov rax, QWORD PTR [rsp+152]
	add rax, 1
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+160]
	add rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+160], rax
	cmp rax, QWORD PTR [rsp+144]
	jb 22b
	mov rax, QWORD PTR [rsp+112]
	add rax, 1
	mov r9, QWORD PTR [rsp+104]
	add rax, r9
	mov rdx, QWORD PTR [rsp+184]
	sub rdx, r9
	sub rdx, 1
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	mov QWORD PTR [rsp+136], rax
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+128], r9
	mov rax, QWORD PTR [rsp+448]
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+280]
	mov rax, QWORD PTR [rax+48]
	mov QWORD PTR [rsp+288], rax
	xor eax, eax
	mov QWORD PTR [rsp+152], rax
	mov QWORD PTR [rsp+160], rax
26:
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+128]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3456
	mov rax, QWORD PTR [rsp+152]
	mov BYTE PTR [rdx+3], al
	shr rax, 8
	mov BYTE PTR [rdx+2], al
	shr rax, 8
	mov BYTE PTR [rdx+1], al
	shr rax, 8
	mov BYTE PTR [rdx], al
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	mov ecx, 4
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	add rsi, 4
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3328
	mov rdx, QWORD PTR [rsp+160]
	mov rdi, QWORD PTR [rsp+136]
	add rdi, rdx
	mov rax, QWORD PTR [rsp+144]
	sub rax, rdx
	mov r10, QWORD PTR [rsp+288]
	cmp rax, r10
	jb 27f
	jmp 28f
27:
	mov r10, rax
28:
	xor r8d, r8d
29:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edx, BYTE PTR [rdi+r8*1]
	xor rdx, rax
	mov BYTE PTR [rdi+r8*1], dl
	add r8, 1
	cmp r8, r10
	jne 29b
	mov rax, QWORD PTR [rsp+152]
	add rax, 1
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+160]
	add rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+160], rax
	cmp rax, QWORD PTR [rsp+144]
	jb 26b
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3392
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 1
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 0
	mov r10, QWORD PTR [rsp+104]
	add rdi, r10
	movzx edx, BYTE PTR [rsi]
	xor r8d, r8d
210:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx r9d, BYTE PTR [rdi+r8*1]
	xor rax, r9
	or rdx, rax
	add r8, 1
	cmp r8, r10
	jne 210b
	mov QWORD PTR [rsp+248], rdx
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 1
	mov r10, QWORD PTR [rsp+184]
	mov r11, QWORD PTR [rsp+104]
	sub r10, r11
	sub r10, r11
	sub r10, 1
	add rdi, r11
	add rdi, r11
	mov rdx, -1
	xor esi, esi
	mov rcx, QWORD PTR [rsp+248]
	xor r8d, r8d
211:
	movzx eax, BYTE PTR [rdi+r8*1]
	mov r9, rax
	cmp r9, 1
	sbb r9, r9
	mov r11, rax
	xor r11, 1
	cmp r11, 1
	sbb r11, r11
	mov rax, r9
	or rax, r11
	xor rax, -1
	and rax, rdx
	or rcx, rax
	mov rax, r8
	and rax, rdx
	and rax, r11
	or rsi, rax
	xor r11, -1
	and rdx, r11
	add r8, 1
	cmp r8, r10
	jne 211b
	or rcx, rdx
	mov QWORD PTR [rsp+248], rcx
	mov QWORD PTR [rsp+256], rsi
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 1
	mov r10, QWORD PTR [rsp+184]
	mov r11, QWORD PTR [rsp+104]
	sub r10, r11
	sub r10, r11
	sub r10, 1
	add rsi, r11
	add rsi, r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1024
	xor eax, eax
	xor r8d, r8d
212:
	mov QWORD PTR [rcx+r8*1], rax
	add r8, 8
	cmp r8, 2048
	jne 212b
	xor r8d, r8d
213:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rcx+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 213b
	mov rax, QWORD PTR [rsp+256]
	add rax, 1
	mov QWORD PTR [rsp+272], rax
	mov edx, 1
	mov r10d, 10
214:
	mov rsi, rdx
	add rsi, rcx
	mov r11, QWORD PTR [rsp+272]
	and r11, 1
	xor r9d, r9d
	sub r9, r11
	xor r8d, r8d
215:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edi, BYTE PTR [rsi+r8*1]
	xor rdi, rax
	and rdi, r9
	xor rax, rdi
	mov BYTE PTR [rcx+r8*1], al
	add r8, 1
	cmp r8, 1024
	jne 215b
	mov rax, QWORD PTR [rsp+272]
	shr rax, 1
	mov QWORD PTR [rsp+272], rax
	add rdx, rdx
	sub r10, 1
	jne 214b
	mov rax, QWORD PTR [rsp+240]
	xor rax, 1
	cmp rax, 1
	sbb rax, rax
	mov r11, QWORD PTR [rsp+248]
	cmp r11, 1
	sbb r11, r11
	and r11, rax
	mov QWORD PTR [rsp+264], r11
	mov rdi, QWORD PTR [rsp+168]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1024
	mov r10, QWORD PTR [rsp+184]
	mov r11, QWORD PTR [rsp+264]
	xor r8d, r8d
216:
	movzx eax, BYTE PTR [rcx+r8*1]
	and rax, r11
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 216b
	mov r11, QWORD PTR [rsp+264]
	mov rax, QWORD PTR [rsp+184]
	sub rax, QWORD PTR [rsp+104]
	sub rax, QWORD PTR [rsp+104]
	sub rax, 2
	sub rax, QWORD PTR [rsp+256]
	and rax, r11
	mov rdi, QWORD PTR [rsp+232]
	mov QWORD PTR [rdi], rax
	and r11, 1
	mov rax, QWORD PTR [rsp+240]
	xor rax, 2
	cmp rax, 1
	sbb rax, rax
	and rax, 2
	or rax, r11
	jmp 21f
20:
	mov rdi, QWORD PTR [rsp+168]
	mov r10, QWORD PTR [rsp+184]
	xor eax, eax
	xor r8d, r8d
217:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 217b
	mov rdi, QWORD PTR [rsp+232]
	mov QWORD PTR [rdi], rax
	mov rax, QWORD PTR [rsp+240]
	xor rax, 2
	cmp rax, 1
	sbb rax, rax
	and rax, 2
21:
	add rsp, 296
	.cfi_def_cfa_offset 200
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
	.cfi_def_cfa_offset 208
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 208
	mov QWORD PTR [rsp], r11
	sub rsp, 1520
	.cfi_def_cfa_offset 1728
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1728
	mov ecx, 1408
218:
	vmovdqu YMMWORD PTR [rsp+rcx*1+80], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	add ecx, -128
	jne 218b
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1520
	.cfi_def_cfa_offset 208
	add rsp, 8
	.cfi_def_cfa_offset 200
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
	mov QWORD PTR [rsp+168], r11
	add rsp, 184
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_oaep_decrypt_precomputed:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 184
	.cfi_def_cfa_offset 200
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 200
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+144], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+160], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+168], rax
	xor eax, eax
	sub rsp, 296
	.cfi_def_cfa_offset 496
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 496
	mov QWORD PTR [rsp+168], rdi
	mov QWORD PTR [rsp+232], rdx
	mov QWORD PTR [rsp+176], rcx
	mov QWORD PTR [rsp+184], r8
	mov QWORD PTR [rsp+192], r9
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+200], rax
	mov rax, QWORD PTR [rsp+392]
	mov QWORD PTR [rsp+216], rax
	mov rax, QWORD PTR [rsp+400]
	mov QWORD PTR [rsp+224], rax
	mov rax, QWORD PTR [rsp+424]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+432]
	mov QWORD PTR [rsp+208], rax
	mov rax, QWORD PTR [rsp+408]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+376]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+384]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+112]
	add rax, 8192
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+208]
	sub rax, 1024
	mov QWORD PTR [rsp+104], rax
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	mov rdx, QWORD PTR [rsp+176]
	mov rcx, QWORD PTR [rsp+184]
	mov r8, QWORD PTR [rsp+192]
	mov r9, QWORD PTR [rsp+200]
	mov rax, QWORD PTR [rsp+456]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+464]
	mov QWORD PTR [rsp+120], rax
	call {vg_rsa_private_checked_precomputed}
	mov r11, QWORD PTR [rsp+424]
	mov QWORD PTR [rsp+112], r11
	mov r11, QWORD PTR [rsp+440]
	mov QWORD PTR [rsp+280], r11
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+48]
	mov QWORD PTR [rsp+104], r11
	mov eax, eax
	mov QWORD PTR [rsp+240], rax
	mov rcx, QWORD PTR [rsp+104]
	add rcx, rcx
	add rcx, 2
	mov rax, QWORD PTR [rsp+184]
	cmp rax, rcx
	jb 20f
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+216]
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3392
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rax, QWORD PTR [rsp+112]
	add rax, 1
	mov rdx, QWORD PTR [rsp+104]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	add rcx, rdx
	mov r9, QWORD PTR [rsp+184]
	sub r9, rdx
	sub r9, 1
	mov QWORD PTR [rsp+136], rax
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+128], r9
	mov rax, QWORD PTR [rsp+448]
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+280]
	mov rax, QWORD PTR [rax+48]
	mov QWORD PTR [rsp+288], rax
	xor eax, eax
	mov QWORD PTR [rsp+152], rax
	mov QWORD PTR [rsp+160], rax
22:
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+128]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3456
	mov rax, QWORD PTR [rsp+152]
	mov BYTE PTR [rdx+3], al
	shr rax, 8
	mov BYTE PTR [rdx+2], al
	shr rax, 8
	mov BYTE PTR [rdx+1], al
	shr rax, 8
	mov BYTE PTR [rdx], al
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	mov ecx, 4
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	add rsi, 4
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3328
	mov rdx, QWORD PTR [rsp+160]
	mov rdi, QWORD PTR [rsp+136]
	add rdi, rdx
	mov rax, QWORD PTR [rsp+144]
	sub rax, rdx
	mov r10, QWORD PTR [rsp+288]
	cmp rax, r10
	jb 23f
	jmp 24f
23:
	mov r10, rax
24:
	xor r8d, r8d
25:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edx, BYTE PTR [rdi+r8*1]
	xor rdx, rax
	mov BYTE PTR [rdi+r8*1], dl
	add r8, 1
	cmp r8, r10
	jne 25b
	mov rax, QWORD PTR [rsp+152]
	add rax, 1
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+160]
	add rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+160], rax
	cmp rax, QWORD PTR [rsp+144]
	jb 22b
	mov rax, QWORD PTR [rsp+112]
	add rax, 1
	mov r9, QWORD PTR [rsp+104]
	add rax, r9
	mov rdx, QWORD PTR [rsp+184]
	sub rdx, r9
	sub rdx, 1
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	mov QWORD PTR [rsp+136], rax
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+128], r9
	mov rax, QWORD PTR [rsp+448]
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+280]
	mov rax, QWORD PTR [rax+48]
	mov QWORD PTR [rsp+288], rax
	xor eax, eax
	mov QWORD PTR [rsp+152], rax
	mov QWORD PTR [rsp+160], rax
26:
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+128]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3456
	mov rax, QWORD PTR [rsp+152]
	mov BYTE PTR [rdx+3], al
	shr rax, 8
	mov BYTE PTR [rdx+2], al
	shr rax, 8
	mov BYTE PTR [rdx+1], al
	shr rax, 8
	mov BYTE PTR [rdx], al
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	mov ecx, 4
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	add rsi, 4
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3328
	mov rdx, QWORD PTR [rsp+160]
	mov rdi, QWORD PTR [rsp+136]
	add rdi, rdx
	mov rax, QWORD PTR [rsp+144]
	sub rax, rdx
	mov r10, QWORD PTR [rsp+288]
	cmp rax, r10
	jb 27f
	jmp 28f
27:
	mov r10, rax
28:
	xor r8d, r8d
29:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edx, BYTE PTR [rdi+r8*1]
	xor rdx, rax
	mov BYTE PTR [rdi+r8*1], dl
	add r8, 1
	cmp r8, r10
	jne 29b
	mov rax, QWORD PTR [rsp+152]
	add rax, 1
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+160]
	add rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+160], rax
	cmp rax, QWORD PTR [rsp+144]
	jb 26b
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3392
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 1
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 0
	mov r10, QWORD PTR [rsp+104]
	add rdi, r10
	movzx edx, BYTE PTR [rsi]
	xor r8d, r8d
210:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx r9d, BYTE PTR [rdi+r8*1]
	xor rax, r9
	or rdx, rax
	add r8, 1
	cmp r8, r10
	jne 210b
	mov QWORD PTR [rsp+248], rdx
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 1
	mov r10, QWORD PTR [rsp+184]
	mov r11, QWORD PTR [rsp+104]
	sub r10, r11
	sub r10, r11
	sub r10, 1
	add rdi, r11
	add rdi, r11
	mov rdx, -1
	xor esi, esi
	mov rcx, QWORD PTR [rsp+248]
	xor r8d, r8d
211:
	movzx eax, BYTE PTR [rdi+r8*1]
	mov r9, rax
	cmp r9, 1
	sbb r9, r9
	mov r11, rax
	xor r11, 1
	cmp r11, 1
	sbb r11, r11
	mov rax, r9
	or rax, r11
	xor rax, -1
	and rax, rdx
	or rcx, rax
	mov rax, r8
	and rax, rdx
	and rax, r11
	or rsi, rax
	xor r11, -1
	and rdx, r11
	add r8, 1
	cmp r8, r10
	jne 211b
	or rcx, rdx
	mov QWORD PTR [rsp+248], rcx
	mov QWORD PTR [rsp+256], rsi
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 1
	mov r10, QWORD PTR [rsp+184]
	mov r11, QWORD PTR [rsp+104]
	sub r10, r11
	sub r10, r11
	sub r10, 1
	add rsi, r11
	add rsi, r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1024
	xor eax, eax
	xor r8d, r8d
212:
	mov QWORD PTR [rcx+r8*1], rax
	add r8, 8
	cmp r8, 2048
	jne 212b
	xor r8d, r8d
213:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rcx+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 213b
	mov rax, QWORD PTR [rsp+256]
	add rax, 1
	mov QWORD PTR [rsp+272], rax
	mov edx, 1
	mov r10d, 10
214:
	mov rsi, rdx
	add rsi, rcx
	mov r11, QWORD PTR [rsp+272]
	and r11, 1
	xor r9d, r9d
	sub r9, r11
	xor r8d, r8d
215:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edi, BYTE PTR [rsi+r8*1]
	xor rdi, rax
	and rdi, r9
	xor rax, rdi
	mov BYTE PTR [rcx+r8*1], al
	add r8, 1
	cmp r8, 1024
	jne 215b
	mov rax, QWORD PTR [rsp+272]
	shr rax, 1
	mov QWORD PTR [rsp+272], rax
	add rdx, rdx
	sub r10, 1
	jne 214b
	mov rax, QWORD PTR [rsp+240]
	xor rax, 1
	cmp rax, 1
	sbb rax, rax
	mov r11, QWORD PTR [rsp+248]
	cmp r11, 1
	sbb r11, r11
	and r11, rax
	mov QWORD PTR [rsp+264], r11
	mov rdi, QWORD PTR [rsp+168]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1024
	mov r10, QWORD PTR [rsp+184]
	mov r11, QWORD PTR [rsp+264]
	xor r8d, r8d
216:
	movzx eax, BYTE PTR [rcx+r8*1]
	and rax, r11
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 216b
	mov r11, QWORD PTR [rsp+264]
	mov rax, QWORD PTR [rsp+184]
	sub rax, QWORD PTR [rsp+104]
	sub rax, QWORD PTR [rsp+104]
	sub rax, 2
	sub rax, QWORD PTR [rsp+256]
	and rax, r11
	mov rdi, QWORD PTR [rsp+232]
	mov QWORD PTR [rdi], rax
	and r11, 1
	mov rax, QWORD PTR [rsp+240]
	xor rax, 2
	cmp rax, 1
	sbb rax, rax
	and rax, 2
	or rax, r11
	jmp 21f
20:
	mov rdi, QWORD PTR [rsp+168]
	mov r10, QWORD PTR [rsp+184]
	xor eax, eax
	xor r8d, r8d
217:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 217b
	mov rdi, QWORD PTR [rsp+232]
	mov QWORD PTR [rdi], rax
	mov rax, QWORD PTR [rsp+240]
	xor rax, 2
	cmp rax, 1
	sbb rax, rax
	and rax, 2
21:
	add rsp, 296
	.cfi_def_cfa_offset 200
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
	.cfi_def_cfa_offset 208
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 208
	mov QWORD PTR [rsp], r11
	sub rsp, 1520
	.cfi_def_cfa_offset 1728
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1728
	mov ecx, 1472
218:
	movdqu XMMWORD PTR [rsp+rcx*1+32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	sub ecx, 64
	jne 218b
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1520
	.cfi_def_cfa_offset 208
	add rsp, 8
	.cfi_def_cfa_offset 200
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
	mov QWORD PTR [rsp+168], r11
	add rsp, 184
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_oaep_encrypt_precomputed_rsa_ifma:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 104
	.cfi_def_cfa_offset 120
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 120
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+96], rax
	xor eax, eax
	sub rsp, 296
	.cfi_def_cfa_offset 416
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 416
	mov QWORD PTR [rsp+168], rdi
	mov QWORD PTR [rsp+176], rdx
	mov QWORD PTR [rsp+184], rcx
	mov QWORD PTR [rsp+192], r8
	mov QWORD PTR [rsp+200], r9
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+216], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+224], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+232], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+240], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+248], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+208], rax
	mov r11, QWORD PTR [rsp+384]
	mov QWORD PTR [rsp+280], r11
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+48]
	mov QWORD PTR [rsp+104], r11
	mov rcx, QWORD PTR [rsp+104]
	add rcx, rcx
	add rcx, 2
	mov rax, QWORD PTR [rsp+184]
	cmp rax, rcx
	jb 20f
	mov rcx, QWORD PTR [rsp+104]
	add rcx, rcx
	add rcx, 2
	sub rax, rcx
	cmp rax, QWORD PTR [rsp+240]
	jb 22f
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 0
	xor eax, eax
	xor r8d, r8d
24:
	mov QWORD PTR [rcx+r8*1], rax
	add r8, 8
	cmp r8, 1024
	jne 24b
	mov rsi, QWORD PTR [rsp+248]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 0
	mov r10, QWORD PTR [rsp+104]
	xor r8d, r8d
25:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rcx+r8*1+1], al
	add r8, 1
	cmp r8, r10
	jne 25b
	mov r11, QWORD PTR [rsp+384]
	mov QWORD PTR [rsp+280], r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+216]
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	mov r10, QWORD PTR [rsp+104]
	add rcx, r10
	xor r8d, r8d
26:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rcx+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 26b
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 0
	mov rax, QWORD PTR [rsp+184]
	add rdi, rax
	mov rax, QWORD PTR [rsp+240]
	sub rdi, rax
	sub rdi, 1
	mov eax, 1
	mov BYTE PTR [rdi], al
	mov rsi, QWORD PTR [rsp+232]
	mov r10, QWORD PTR [rsp+240]
	xor r8d, r8d
	test r10, r10
	je 27f
28:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1+1], al
	add r8, 1
	cmp r8, r10
	jne 28b
27:
	mov rax, QWORD PTR [rsp+112]
	add rax, 1
	mov r9, QWORD PTR [rsp+104]
	add rax, r9
	mov rdx, QWORD PTR [rsp+184]
	sub rdx, r9
	sub rdx, 1
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	mov QWORD PTR [rsp+136], rax
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+128], r9
	mov rax, QWORD PTR [rsp+392]
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+280]
	mov rax, QWORD PTR [rax+48]
	mov QWORD PTR [rsp+288], rax
	xor eax, eax
	mov QWORD PTR [rsp+152], rax
	mov QWORD PTR [rsp+160], rax
29:
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+128]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3456
	mov rax, QWORD PTR [rsp+152]
	mov BYTE PTR [rdx+3], al
	shr rax, 8
	mov BYTE PTR [rdx+2], al
	shr rax, 8
	mov BYTE PTR [rdx+1], al
	shr rax, 8
	mov BYTE PTR [rdx], al
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	mov ecx, 4
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	add rsi, 4
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3328
	mov rdx, QWORD PTR [rsp+160]
	mov rdi, QWORD PTR [rsp+136]
	add rdi, rdx
	mov rax, QWORD PTR [rsp+144]
	sub rax, rdx
	mov r10, QWORD PTR [rsp+288]
	cmp rax, r10
	jb 210f
	jmp 211f
210:
	mov r10, rax
211:
	xor r8d, r8d
212:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edx, BYTE PTR [rdi+r8*1]
	xor rdx, rax
	mov BYTE PTR [rdi+r8*1], dl
	add r8, 1
	cmp r8, r10
	jne 212b
	mov rax, QWORD PTR [rsp+152]
	add rax, 1
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+160]
	add rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+160], rax
	cmp rax, QWORD PTR [rsp+144]
	jb 29b
	mov rax, QWORD PTR [rsp+112]
	add rax, 1
	mov rdx, QWORD PTR [rsp+104]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	add rcx, rdx
	mov r9, QWORD PTR [rsp+184]
	sub r9, rdx
	sub r9, 1
	mov QWORD PTR [rsp+136], rax
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+128], r9
	mov rax, QWORD PTR [rsp+392]
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+280]
	mov rax, QWORD PTR [rax+48]
	mov QWORD PTR [rsp+288], rax
	xor eax, eax
	mov QWORD PTR [rsp+152], rax
	mov QWORD PTR [rsp+160], rax
213:
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+128]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3456
	mov rax, QWORD PTR [rsp+152]
	mov BYTE PTR [rdx+3], al
	shr rax, 8
	mov BYTE PTR [rdx+2], al
	shr rax, 8
	mov BYTE PTR [rdx+1], al
	shr rax, 8
	mov BYTE PTR [rdx], al
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	mov ecx, 4
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	add rsi, 4
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3328
	mov rdx, QWORD PTR [rsp+160]
	mov rdi, QWORD PTR [rsp+136]
	add rdi, rdx
	mov rax, QWORD PTR [rsp+144]
	sub rax, rdx
	mov r10, QWORD PTR [rsp+288]
	cmp rax, r10
	jb 214f
	jmp 215f
214:
	mov r10, rax
215:
	xor r8d, r8d
216:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edx, BYTE PTR [rdi+r8*1]
	xor rdx, rax
	mov BYTE PTR [rdi+r8*1], dl
	add r8, 1
	cmp r8, r10
	jne 216b
	mov rax, QWORD PTR [rsp+152]
	add rax, 1
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+160]
	add rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+160], rax
	cmp rax, QWORD PTR [rsp+144]
	jb 213b
	mov rax, QWORD PTR [rsp+112]
	add rax, 0
	mov rdx, QWORD PTR [rsp+184]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 8192
	mov r9, QWORD PTR [rsp+208]
	sub r9, 1024
	mov QWORD PTR [rsp], rax
	mov QWORD PTR [rsp+8], rdx
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+24], r9
	mov rdi, QWORD PTR [rsp+168]
	mov rsi, QWORD PTR [rsp+184]
	mov rdx, QWORD PTR [rsp+176]
	mov rcx, QWORD PTR [rsp+184]
	mov r8, QWORD PTR [rsp+192]
	mov r9, QWORD PTR [rsp+200]
	mov rdx, QWORD PTR [rsp+368]
	mov rcx, QWORD PTR [rsp+376]
	call {vg_rsa_public_precomputed_checked_ifma}
	jmp 23f
22:
	mov rdi, QWORD PTR [rsp+168]
	mov r10, QWORD PTR [rsp+184]
	xor eax, eax
	xor r8d, r8d
217:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 217b
23:
	jmp 21f
20:
	mov rdi, QWORD PTR [rsp+168]
	mov r10, QWORD PTR [rsp+184]
	xor eax, eax
	xor r8d, r8d
218:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 218b
21:
	add rsp, 296
	.cfi_def_cfa_offset 120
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
	.cfi_def_cfa_offset 128
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 128
	mov QWORD PTR [rsp], r11
	sub rsp, 304
	.cfi_def_cfa_offset 432
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 432
	vmovdqu YMMWORD PTR [rsp+272], ymm0
	vmovdqu YMMWORD PTR [rsp+240], ymm0
	vmovdqu YMMWORD PTR [rsp+208], ymm0
	vmovdqu YMMWORD PTR [rsp+176], ymm0
	vmovdqu YMMWORD PTR [rsp+144], ymm0
	vmovdqu YMMWORD PTR [rsp+112], ymm0
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 304
	.cfi_def_cfa_offset 128
	add rsp, 8
	.cfi_def_cfa_offset 120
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
	add rsp, 104
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_oaep_encrypt_precomputed_rsa_adx:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 104
	.cfi_def_cfa_offset 120
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 120
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+96], rax
	xor eax, eax
	sub rsp, 296
	.cfi_def_cfa_offset 416
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 416
	mov QWORD PTR [rsp+168], rdi
	mov QWORD PTR [rsp+176], rdx
	mov QWORD PTR [rsp+184], rcx
	mov QWORD PTR [rsp+192], r8
	mov QWORD PTR [rsp+200], r9
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+216], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+224], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+232], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+240], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+248], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+208], rax
	mov r11, QWORD PTR [rsp+384]
	mov QWORD PTR [rsp+280], r11
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+48]
	mov QWORD PTR [rsp+104], r11
	mov rcx, QWORD PTR [rsp+104]
	add rcx, rcx
	add rcx, 2
	mov rax, QWORD PTR [rsp+184]
	cmp rax, rcx
	jb 20f
	mov rcx, QWORD PTR [rsp+104]
	add rcx, rcx
	add rcx, 2
	sub rax, rcx
	cmp rax, QWORD PTR [rsp+240]
	jb 22f
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 0
	xor eax, eax
	xor r8d, r8d
24:
	mov QWORD PTR [rcx+r8*1], rax
	add r8, 8
	cmp r8, 1024
	jne 24b
	mov rsi, QWORD PTR [rsp+248]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 0
	mov r10, QWORD PTR [rsp+104]
	xor r8d, r8d
25:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rcx+r8*1+1], al
	add r8, 1
	cmp r8, r10
	jne 25b
	mov r11, QWORD PTR [rsp+384]
	mov QWORD PTR [rsp+280], r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+216]
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	mov r10, QWORD PTR [rsp+104]
	add rcx, r10
	xor r8d, r8d
26:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rcx+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 26b
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 0
	mov rax, QWORD PTR [rsp+184]
	add rdi, rax
	mov rax, QWORD PTR [rsp+240]
	sub rdi, rax
	sub rdi, 1
	mov eax, 1
	mov BYTE PTR [rdi], al
	mov rsi, QWORD PTR [rsp+232]
	mov r10, QWORD PTR [rsp+240]
	xor r8d, r8d
	test r10, r10
	je 27f
28:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1+1], al
	add r8, 1
	cmp r8, r10
	jne 28b
27:
	mov rax, QWORD PTR [rsp+112]
	add rax, 1
	mov r9, QWORD PTR [rsp+104]
	add rax, r9
	mov rdx, QWORD PTR [rsp+184]
	sub rdx, r9
	sub rdx, 1
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	mov QWORD PTR [rsp+136], rax
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+128], r9
	mov rax, QWORD PTR [rsp+392]
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+280]
	mov rax, QWORD PTR [rax+48]
	mov QWORD PTR [rsp+288], rax
	xor eax, eax
	mov QWORD PTR [rsp+152], rax
	mov QWORD PTR [rsp+160], rax
29:
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+128]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3456
	mov rax, QWORD PTR [rsp+152]
	mov BYTE PTR [rdx+3], al
	shr rax, 8
	mov BYTE PTR [rdx+2], al
	shr rax, 8
	mov BYTE PTR [rdx+1], al
	shr rax, 8
	mov BYTE PTR [rdx], al
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	mov ecx, 4
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	add rsi, 4
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3328
	mov rdx, QWORD PTR [rsp+160]
	mov rdi, QWORD PTR [rsp+136]
	add rdi, rdx
	mov rax, QWORD PTR [rsp+144]
	sub rax, rdx
	mov r10, QWORD PTR [rsp+288]
	cmp rax, r10
	jb 210f
	jmp 211f
210:
	mov r10, rax
211:
	xor r8d, r8d
212:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edx, BYTE PTR [rdi+r8*1]
	xor rdx, rax
	mov BYTE PTR [rdi+r8*1], dl
	add r8, 1
	cmp r8, r10
	jne 212b
	mov rax, QWORD PTR [rsp+152]
	add rax, 1
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+160]
	add rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+160], rax
	cmp rax, QWORD PTR [rsp+144]
	jb 29b
	mov rax, QWORD PTR [rsp+112]
	add rax, 1
	mov rdx, QWORD PTR [rsp+104]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	add rcx, rdx
	mov r9, QWORD PTR [rsp+184]
	sub r9, rdx
	sub r9, 1
	mov QWORD PTR [rsp+136], rax
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+128], r9
	mov rax, QWORD PTR [rsp+392]
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+280]
	mov rax, QWORD PTR [rax+48]
	mov QWORD PTR [rsp+288], rax
	xor eax, eax
	mov QWORD PTR [rsp+152], rax
	mov QWORD PTR [rsp+160], rax
213:
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+128]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3456
	mov rax, QWORD PTR [rsp+152]
	mov BYTE PTR [rdx+3], al
	shr rax, 8
	mov BYTE PTR [rdx+2], al
	shr rax, 8
	mov BYTE PTR [rdx+1], al
	shr rax, 8
	mov BYTE PTR [rdx], al
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	mov ecx, 4
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	add rsi, 4
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3328
	mov rdx, QWORD PTR [rsp+160]
	mov rdi, QWORD PTR [rsp+136]
	add rdi, rdx
	mov rax, QWORD PTR [rsp+144]
	sub rax, rdx
	mov r10, QWORD PTR [rsp+288]
	cmp rax, r10
	jb 214f
	jmp 215f
214:
	mov r10, rax
215:
	xor r8d, r8d
216:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edx, BYTE PTR [rdi+r8*1]
	xor rdx, rax
	mov BYTE PTR [rdi+r8*1], dl
	add r8, 1
	cmp r8, r10
	jne 216b
	mov rax, QWORD PTR [rsp+152]
	add rax, 1
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+160]
	add rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+160], rax
	cmp rax, QWORD PTR [rsp+144]
	jb 213b
	mov rax, QWORD PTR [rsp+112]
	add rax, 0
	mov rdx, QWORD PTR [rsp+184]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 8192
	mov r9, QWORD PTR [rsp+208]
	sub r9, 1024
	mov QWORD PTR [rsp], rax
	mov QWORD PTR [rsp+8], rdx
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+24], r9
	mov rdi, QWORD PTR [rsp+168]
	mov rsi, QWORD PTR [rsp+184]
	mov rdx, QWORD PTR [rsp+176]
	mov rcx, QWORD PTR [rsp+184]
	mov r8, QWORD PTR [rsp+192]
	mov r9, QWORD PTR [rsp+200]
	mov rdx, QWORD PTR [rsp+368]
	mov rcx, QWORD PTR [rsp+376]
	call {vg_rsa_public_precomputed_checked_adx}
	jmp 23f
22:
	mov rdi, QWORD PTR [rsp+168]
	mov r10, QWORD PTR [rsp+184]
	xor eax, eax
	xor r8d, r8d
217:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 217b
23:
	jmp 21f
20:
	mov rdi, QWORD PTR [rsp+168]
	mov r10, QWORD PTR [rsp+184]
	xor eax, eax
	xor r8d, r8d
218:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 218b
21:
	add rsp, 296
	.cfi_def_cfa_offset 120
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
	.cfi_def_cfa_offset 128
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 128
	mov QWORD PTR [rsp], r11
	sub rsp, 304
	.cfi_def_cfa_offset 432
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 432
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
	add rsp, 304
	.cfi_def_cfa_offset 128
	add rsp, 8
	.cfi_def_cfa_offset 120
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
	add rsp, 104
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_oaep_encrypt_precomputed:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 104
	.cfi_def_cfa_offset 120
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 120
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+96], rax
	xor eax, eax
	sub rsp, 296
	.cfi_def_cfa_offset 416
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 416
	mov QWORD PTR [rsp+168], rdi
	mov QWORD PTR [rsp+176], rdx
	mov QWORD PTR [rsp+184], rcx
	mov QWORD PTR [rsp+192], r8
	mov QWORD PTR [rsp+200], r9
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+216], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+224], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+232], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+240], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+248], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+208], rax
	mov r11, QWORD PTR [rsp+384]
	mov QWORD PTR [rsp+280], r11
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+48]
	mov QWORD PTR [rsp+104], r11
	mov rcx, QWORD PTR [rsp+104]
	add rcx, rcx
	add rcx, 2
	mov rax, QWORD PTR [rsp+184]
	cmp rax, rcx
	jb 20f
	mov rcx, QWORD PTR [rsp+104]
	add rcx, rcx
	add rcx, 2
	sub rax, rcx
	cmp rax, QWORD PTR [rsp+240]
	jb 22f
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 0
	xor eax, eax
	xor r8d, r8d
24:
	mov QWORD PTR [rcx+r8*1], rax
	add r8, 8
	cmp r8, 1024
	jne 24b
	mov rsi, QWORD PTR [rsp+248]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 0
	mov r10, QWORD PTR [rsp+104]
	xor r8d, r8d
25:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rcx+r8*1+1], al
	add r8, 1
	cmp r8, r10
	jne 25b
	mov r11, QWORD PTR [rsp+384]
	mov QWORD PTR [rsp+280], r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+216]
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	mov r10, QWORD PTR [rsp+104]
	add rcx, r10
	xor r8d, r8d
26:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rcx+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 26b
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 0
	mov rax, QWORD PTR [rsp+184]
	add rdi, rax
	mov rax, QWORD PTR [rsp+240]
	sub rdi, rax
	sub rdi, 1
	mov eax, 1
	mov BYTE PTR [rdi], al
	mov rsi, QWORD PTR [rsp+232]
	mov r10, QWORD PTR [rsp+240]
	xor r8d, r8d
	test r10, r10
	je 27f
28:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1+1], al
	add r8, 1
	cmp r8, r10
	jne 28b
27:
	mov rax, QWORD PTR [rsp+112]
	add rax, 1
	mov r9, QWORD PTR [rsp+104]
	add rax, r9
	mov rdx, QWORD PTR [rsp+184]
	sub rdx, r9
	sub rdx, 1
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	mov QWORD PTR [rsp+136], rax
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+128], r9
	mov rax, QWORD PTR [rsp+392]
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+280]
	mov rax, QWORD PTR [rax+48]
	mov QWORD PTR [rsp+288], rax
	xor eax, eax
	mov QWORD PTR [rsp+152], rax
	mov QWORD PTR [rsp+160], rax
29:
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+128]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3456
	mov rax, QWORD PTR [rsp+152]
	mov BYTE PTR [rdx+3], al
	shr rax, 8
	mov BYTE PTR [rdx+2], al
	shr rax, 8
	mov BYTE PTR [rdx+1], al
	shr rax, 8
	mov BYTE PTR [rdx], al
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	mov ecx, 4
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	add rsi, 4
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3328
	mov rdx, QWORD PTR [rsp+160]
	mov rdi, QWORD PTR [rsp+136]
	add rdi, rdx
	mov rax, QWORD PTR [rsp+144]
	sub rax, rdx
	mov r10, QWORD PTR [rsp+288]
	cmp rax, r10
	jb 210f
	jmp 211f
210:
	mov r10, rax
211:
	xor r8d, r8d
212:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edx, BYTE PTR [rdi+r8*1]
	xor rdx, rax
	mov BYTE PTR [rdi+r8*1], dl
	add r8, 1
	cmp r8, r10
	jne 212b
	mov rax, QWORD PTR [rsp+152]
	add rax, 1
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+160]
	add rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+160], rax
	cmp rax, QWORD PTR [rsp+144]
	jb 29b
	mov rax, QWORD PTR [rsp+112]
	add rax, 1
	mov rdx, QWORD PTR [rsp+104]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	add rcx, rdx
	mov r9, QWORD PTR [rsp+184]
	sub r9, rdx
	sub r9, 1
	mov QWORD PTR [rsp+136], rax
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+128], r9
	mov rax, QWORD PTR [rsp+392]
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+280]
	mov rax, QWORD PTR [rax+48]
	mov QWORD PTR [rsp+288], rax
	xor eax, eax
	mov QWORD PTR [rsp+152], rax
	mov QWORD PTR [rsp+160], rax
213:
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+128]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3456
	mov rax, QWORD PTR [rsp+152]
	mov BYTE PTR [rdx+3], al
	shr rax, 8
	mov BYTE PTR [rdx+2], al
	shr rax, 8
	mov BYTE PTR [rdx+1], al
	shr rax, 8
	mov BYTE PTR [rdx], al
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	mov ecx, 4
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	add rsi, 4
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3328
	mov rdx, QWORD PTR [rsp+160]
	mov rdi, QWORD PTR [rsp+136]
	add rdi, rdx
	mov rax, QWORD PTR [rsp+144]
	sub rax, rdx
	mov r10, QWORD PTR [rsp+288]
	cmp rax, r10
	jb 214f
	jmp 215f
214:
	mov r10, rax
215:
	xor r8d, r8d
216:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edx, BYTE PTR [rdi+r8*1]
	xor rdx, rax
	mov BYTE PTR [rdi+r8*1], dl
	add r8, 1
	cmp r8, r10
	jne 216b
	mov rax, QWORD PTR [rsp+152]
	add rax, 1
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+160]
	add rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+160], rax
	cmp rax, QWORD PTR [rsp+144]
	jb 213b
	mov rax, QWORD PTR [rsp+112]
	add rax, 0
	mov rdx, QWORD PTR [rsp+184]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 8192
	mov r9, QWORD PTR [rsp+208]
	sub r9, 1024
	mov QWORD PTR [rsp], rax
	mov QWORD PTR [rsp+8], rdx
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+24], r9
	mov rdi, QWORD PTR [rsp+168]
	mov rsi, QWORD PTR [rsp+184]
	mov rdx, QWORD PTR [rsp+176]
	mov rcx, QWORD PTR [rsp+184]
	mov r8, QWORD PTR [rsp+192]
	mov r9, QWORD PTR [rsp+200]
	mov rdx, QWORD PTR [rsp+368]
	mov rcx, QWORD PTR [rsp+376]
	call {vg_rsa_public_precomputed_checked}
	jmp 23f
22:
	mov rdi, QWORD PTR [rsp+168]
	mov r10, QWORD PTR [rsp+184]
	xor eax, eax
	xor r8d, r8d
217:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 217b
23:
	jmp 21f
20:
	mov rdi, QWORD PTR [rsp+168]
	mov r10, QWORD PTR [rsp+184]
	xor eax, eax
	xor r8d, r8d
218:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 218b
21:
	add rsp, 296
	.cfi_def_cfa_offset 120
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
	.cfi_def_cfa_offset 128
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 128
	mov QWORD PTR [rsp], r11
	sub rsp, 304
	.cfi_def_cfa_offset 432
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 432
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
	add rsp, 304
	.cfi_def_cfa_offset 128
	add rsp, 8
	.cfi_def_cfa_offset 120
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
	add rsp, 104
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6
