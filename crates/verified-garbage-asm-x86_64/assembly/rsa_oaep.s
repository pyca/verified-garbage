// The functions of `src/rsa_oaep.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_oaep_decrypt_precomputed_crt_ifma512:
	lea rsp, [rsp-296]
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
	lea rsp, [rsp+296]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-3552]
	vmovdqu YMMWORD PTR [rsp+3520], ymm0
	vmovdqu YMMWORD PTR [rsp+3488], ymm0
	vmovdqu YMMWORD PTR [rsp+3456], ymm0
	vmovdqu YMMWORD PTR [rsp+3424], ymm0
	vmovdqu YMMWORD PTR [rsp+3392], ymm0
	vmovdqu YMMWORD PTR [rsp+3360], ymm0
	vmovdqu YMMWORD PTR [rsp+3328], ymm0
	vmovdqu YMMWORD PTR [rsp+3296], ymm0
	vmovdqu YMMWORD PTR [rsp+3264], ymm0
	vmovdqu YMMWORD PTR [rsp+3232], ymm0
	vmovdqu YMMWORD PTR [rsp+3200], ymm0
	vmovdqu YMMWORD PTR [rsp+3168], ymm0
	vmovdqu YMMWORD PTR [rsp+3136], ymm0
	vmovdqu YMMWORD PTR [rsp+3104], ymm0
	vmovdqu YMMWORD PTR [rsp+3072], ymm0
	vmovdqu YMMWORD PTR [rsp+3040], ymm0
	vmovdqu YMMWORD PTR [rsp+3008], ymm0
	vmovdqu YMMWORD PTR [rsp+2976], ymm0
	vmovdqu YMMWORD PTR [rsp+2944], ymm0
	vmovdqu YMMWORD PTR [rsp+2912], ymm0
	vmovdqu YMMWORD PTR [rsp+2880], ymm0
	vmovdqu YMMWORD PTR [rsp+2848], ymm0
	vmovdqu YMMWORD PTR [rsp+2816], ymm0
	vmovdqu YMMWORD PTR [rsp+2784], ymm0
	vmovdqu YMMWORD PTR [rsp+2752], ymm0
	vmovdqu YMMWORD PTR [rsp+2720], ymm0
	vmovdqu YMMWORD PTR [rsp+2688], ymm0
	vmovdqu YMMWORD PTR [rsp+2656], ymm0
	vmovdqu YMMWORD PTR [rsp+2624], ymm0
	vmovdqu YMMWORD PTR [rsp+2592], ymm0
	vmovdqu YMMWORD PTR [rsp+2560], ymm0
	vmovdqu YMMWORD PTR [rsp+2528], ymm0
	vmovdqu YMMWORD PTR [rsp+2496], ymm0
	vmovdqu YMMWORD PTR [rsp+2464], ymm0
	vmovdqu YMMWORD PTR [rsp+2432], ymm0
	vmovdqu YMMWORD PTR [rsp+2400], ymm0
	vmovdqu YMMWORD PTR [rsp+2368], ymm0
	vmovdqu YMMWORD PTR [rsp+2336], ymm0
	vmovdqu YMMWORD PTR [rsp+2304], ymm0
	vmovdqu YMMWORD PTR [rsp+2272], ymm0
	vmovdqu YMMWORD PTR [rsp+2240], ymm0
	vmovdqu YMMWORD PTR [rsp+2208], ymm0
	vmovdqu YMMWORD PTR [rsp+2176], ymm0
	vmovdqu YMMWORD PTR [rsp+2144], ymm0
	vmovdqu YMMWORD PTR [rsp+2112], ymm0
	vmovdqu YMMWORD PTR [rsp+2080], ymm0
	vmovdqu YMMWORD PTR [rsp+2048], ymm0
	vmovdqu YMMWORD PTR [rsp+2016], ymm0
	vmovdqu YMMWORD PTR [rsp+1984], ymm0
	vmovdqu YMMWORD PTR [rsp+1952], ymm0
	vmovdqu YMMWORD PTR [rsp+1920], ymm0
	vmovdqu YMMWORD PTR [rsp+1888], ymm0
	vmovdqu YMMWORD PTR [rsp+1856], ymm0
	vmovdqu YMMWORD PTR [rsp+1824], ymm0
	vmovdqu YMMWORD PTR [rsp+1792], ymm0
	vmovdqu YMMWORD PTR [rsp+1760], ymm0
	vmovdqu YMMWORD PTR [rsp+1728], ymm0
	vmovdqu YMMWORD PTR [rsp+1696], ymm0
	vmovdqu YMMWORD PTR [rsp+1664], ymm0
	vmovdqu YMMWORD PTR [rsp+1632], ymm0
	vmovdqu YMMWORD PTR [rsp+1600], ymm0
	vmovdqu YMMWORD PTR [rsp+1568], ymm0
	vmovdqu YMMWORD PTR [rsp+1536], ymm0
	vmovdqu YMMWORD PTR [rsp+1504], ymm0
	vmovdqu YMMWORD PTR [rsp+1472], ymm0
	vmovdqu YMMWORD PTR [rsp+1440], ymm0
	vmovdqu YMMWORD PTR [rsp+1408], ymm0
	vmovdqu YMMWORD PTR [rsp+1376], ymm0
	vmovdqu YMMWORD PTR [rsp+1344], ymm0
	vmovdqu YMMWORD PTR [rsp+1312], ymm0
	vmovdqu YMMWORD PTR [rsp+1280], ymm0
	vmovdqu YMMWORD PTR [rsp+1248], ymm0
	vmovdqu YMMWORD PTR [rsp+1216], ymm0
	vmovdqu YMMWORD PTR [rsp+1184], ymm0
	vmovdqu YMMWORD PTR [rsp+1152], ymm0
	vmovdqu YMMWORD PTR [rsp+1120], ymm0
	vmovdqu YMMWORD PTR [rsp+1088], ymm0
	vmovdqu YMMWORD PTR [rsp+1056], ymm0
	vmovdqu YMMWORD PTR [rsp+1024], ymm0
	vmovdqu YMMWORD PTR [rsp+992], ymm0
	vmovdqu YMMWORD PTR [rsp+960], ymm0
	vmovdqu YMMWORD PTR [rsp+928], ymm0
	vmovdqu YMMWORD PTR [rsp+896], ymm0
	vmovdqu YMMWORD PTR [rsp+864], ymm0
	vmovdqu YMMWORD PTR [rsp+832], ymm0
	vmovdqu YMMWORD PTR [rsp+800], ymm0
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
	lea rsp, [rsp+3552]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_oaep_decrypt_precomputed_crt_ifma:
	lea rsp, [rsp-296]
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
	lea rsp, [rsp+296]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-3552]
	vmovdqu YMMWORD PTR [rsp+3520], ymm0
	vmovdqu YMMWORD PTR [rsp+3488], ymm0
	vmovdqu YMMWORD PTR [rsp+3456], ymm0
	vmovdqu YMMWORD PTR [rsp+3424], ymm0
	vmovdqu YMMWORD PTR [rsp+3392], ymm0
	vmovdqu YMMWORD PTR [rsp+3360], ymm0
	vmovdqu YMMWORD PTR [rsp+3328], ymm0
	vmovdqu YMMWORD PTR [rsp+3296], ymm0
	vmovdqu YMMWORD PTR [rsp+3264], ymm0
	vmovdqu YMMWORD PTR [rsp+3232], ymm0
	vmovdqu YMMWORD PTR [rsp+3200], ymm0
	vmovdqu YMMWORD PTR [rsp+3168], ymm0
	vmovdqu YMMWORD PTR [rsp+3136], ymm0
	vmovdqu YMMWORD PTR [rsp+3104], ymm0
	vmovdqu YMMWORD PTR [rsp+3072], ymm0
	vmovdqu YMMWORD PTR [rsp+3040], ymm0
	vmovdqu YMMWORD PTR [rsp+3008], ymm0
	vmovdqu YMMWORD PTR [rsp+2976], ymm0
	vmovdqu YMMWORD PTR [rsp+2944], ymm0
	vmovdqu YMMWORD PTR [rsp+2912], ymm0
	vmovdqu YMMWORD PTR [rsp+2880], ymm0
	vmovdqu YMMWORD PTR [rsp+2848], ymm0
	vmovdqu YMMWORD PTR [rsp+2816], ymm0
	vmovdqu YMMWORD PTR [rsp+2784], ymm0
	vmovdqu YMMWORD PTR [rsp+2752], ymm0
	vmovdqu YMMWORD PTR [rsp+2720], ymm0
	vmovdqu YMMWORD PTR [rsp+2688], ymm0
	vmovdqu YMMWORD PTR [rsp+2656], ymm0
	vmovdqu YMMWORD PTR [rsp+2624], ymm0
	vmovdqu YMMWORD PTR [rsp+2592], ymm0
	vmovdqu YMMWORD PTR [rsp+2560], ymm0
	vmovdqu YMMWORD PTR [rsp+2528], ymm0
	vmovdqu YMMWORD PTR [rsp+2496], ymm0
	vmovdqu YMMWORD PTR [rsp+2464], ymm0
	vmovdqu YMMWORD PTR [rsp+2432], ymm0
	vmovdqu YMMWORD PTR [rsp+2400], ymm0
	vmovdqu YMMWORD PTR [rsp+2368], ymm0
	vmovdqu YMMWORD PTR [rsp+2336], ymm0
	vmovdqu YMMWORD PTR [rsp+2304], ymm0
	vmovdqu YMMWORD PTR [rsp+2272], ymm0
	vmovdqu YMMWORD PTR [rsp+2240], ymm0
	vmovdqu YMMWORD PTR [rsp+2208], ymm0
	vmovdqu YMMWORD PTR [rsp+2176], ymm0
	vmovdqu YMMWORD PTR [rsp+2144], ymm0
	vmovdqu YMMWORD PTR [rsp+2112], ymm0
	vmovdqu YMMWORD PTR [rsp+2080], ymm0
	vmovdqu YMMWORD PTR [rsp+2048], ymm0
	vmovdqu YMMWORD PTR [rsp+2016], ymm0
	vmovdqu YMMWORD PTR [rsp+1984], ymm0
	vmovdqu YMMWORD PTR [rsp+1952], ymm0
	vmovdqu YMMWORD PTR [rsp+1920], ymm0
	vmovdqu YMMWORD PTR [rsp+1888], ymm0
	vmovdqu YMMWORD PTR [rsp+1856], ymm0
	vmovdqu YMMWORD PTR [rsp+1824], ymm0
	vmovdqu YMMWORD PTR [rsp+1792], ymm0
	vmovdqu YMMWORD PTR [rsp+1760], ymm0
	vmovdqu YMMWORD PTR [rsp+1728], ymm0
	vmovdqu YMMWORD PTR [rsp+1696], ymm0
	vmovdqu YMMWORD PTR [rsp+1664], ymm0
	vmovdqu YMMWORD PTR [rsp+1632], ymm0
	vmovdqu YMMWORD PTR [rsp+1600], ymm0
	vmovdqu YMMWORD PTR [rsp+1568], ymm0
	vmovdqu YMMWORD PTR [rsp+1536], ymm0
	vmovdqu YMMWORD PTR [rsp+1504], ymm0
	vmovdqu YMMWORD PTR [rsp+1472], ymm0
	vmovdqu YMMWORD PTR [rsp+1440], ymm0
	vmovdqu YMMWORD PTR [rsp+1408], ymm0
	vmovdqu YMMWORD PTR [rsp+1376], ymm0
	vmovdqu YMMWORD PTR [rsp+1344], ymm0
	vmovdqu YMMWORD PTR [rsp+1312], ymm0
	vmovdqu YMMWORD PTR [rsp+1280], ymm0
	vmovdqu YMMWORD PTR [rsp+1248], ymm0
	vmovdqu YMMWORD PTR [rsp+1216], ymm0
	vmovdqu YMMWORD PTR [rsp+1184], ymm0
	vmovdqu YMMWORD PTR [rsp+1152], ymm0
	vmovdqu YMMWORD PTR [rsp+1120], ymm0
	vmovdqu YMMWORD PTR [rsp+1088], ymm0
	vmovdqu YMMWORD PTR [rsp+1056], ymm0
	vmovdqu YMMWORD PTR [rsp+1024], ymm0
	vmovdqu YMMWORD PTR [rsp+992], ymm0
	vmovdqu YMMWORD PTR [rsp+960], ymm0
	vmovdqu YMMWORD PTR [rsp+928], ymm0
	vmovdqu YMMWORD PTR [rsp+896], ymm0
	vmovdqu YMMWORD PTR [rsp+864], ymm0
	vmovdqu YMMWORD PTR [rsp+832], ymm0
	vmovdqu YMMWORD PTR [rsp+800], ymm0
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
	lea rsp, [rsp+3552]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_oaep_decrypt_precomputed_crt_adx:
	lea rsp, [rsp-296]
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
	lea rsp, [rsp+296]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-3552]
	vmovdqu YMMWORD PTR [rsp+3520], ymm0
	vmovdqu YMMWORD PTR [rsp+3488], ymm0
	vmovdqu YMMWORD PTR [rsp+3456], ymm0
	vmovdqu YMMWORD PTR [rsp+3424], ymm0
	vmovdqu YMMWORD PTR [rsp+3392], ymm0
	vmovdqu YMMWORD PTR [rsp+3360], ymm0
	vmovdqu YMMWORD PTR [rsp+3328], ymm0
	vmovdqu YMMWORD PTR [rsp+3296], ymm0
	vmovdqu YMMWORD PTR [rsp+3264], ymm0
	vmovdqu YMMWORD PTR [rsp+3232], ymm0
	vmovdqu YMMWORD PTR [rsp+3200], ymm0
	vmovdqu YMMWORD PTR [rsp+3168], ymm0
	vmovdqu YMMWORD PTR [rsp+3136], ymm0
	vmovdqu YMMWORD PTR [rsp+3104], ymm0
	vmovdqu YMMWORD PTR [rsp+3072], ymm0
	vmovdqu YMMWORD PTR [rsp+3040], ymm0
	vmovdqu YMMWORD PTR [rsp+3008], ymm0
	vmovdqu YMMWORD PTR [rsp+2976], ymm0
	vmovdqu YMMWORD PTR [rsp+2944], ymm0
	vmovdqu YMMWORD PTR [rsp+2912], ymm0
	vmovdqu YMMWORD PTR [rsp+2880], ymm0
	vmovdqu YMMWORD PTR [rsp+2848], ymm0
	vmovdqu YMMWORD PTR [rsp+2816], ymm0
	vmovdqu YMMWORD PTR [rsp+2784], ymm0
	vmovdqu YMMWORD PTR [rsp+2752], ymm0
	vmovdqu YMMWORD PTR [rsp+2720], ymm0
	vmovdqu YMMWORD PTR [rsp+2688], ymm0
	vmovdqu YMMWORD PTR [rsp+2656], ymm0
	vmovdqu YMMWORD PTR [rsp+2624], ymm0
	vmovdqu YMMWORD PTR [rsp+2592], ymm0
	vmovdqu YMMWORD PTR [rsp+2560], ymm0
	vmovdqu YMMWORD PTR [rsp+2528], ymm0
	vmovdqu YMMWORD PTR [rsp+2496], ymm0
	vmovdqu YMMWORD PTR [rsp+2464], ymm0
	vmovdqu YMMWORD PTR [rsp+2432], ymm0
	vmovdqu YMMWORD PTR [rsp+2400], ymm0
	vmovdqu YMMWORD PTR [rsp+2368], ymm0
	vmovdqu YMMWORD PTR [rsp+2336], ymm0
	vmovdqu YMMWORD PTR [rsp+2304], ymm0
	vmovdqu YMMWORD PTR [rsp+2272], ymm0
	vmovdqu YMMWORD PTR [rsp+2240], ymm0
	vmovdqu YMMWORD PTR [rsp+2208], ymm0
	vmovdqu YMMWORD PTR [rsp+2176], ymm0
	vmovdqu YMMWORD PTR [rsp+2144], ymm0
	vmovdqu YMMWORD PTR [rsp+2112], ymm0
	vmovdqu YMMWORD PTR [rsp+2080], ymm0
	vmovdqu YMMWORD PTR [rsp+2048], ymm0
	vmovdqu YMMWORD PTR [rsp+2016], ymm0
	vmovdqu YMMWORD PTR [rsp+1984], ymm0
	vmovdqu YMMWORD PTR [rsp+1952], ymm0
	vmovdqu YMMWORD PTR [rsp+1920], ymm0
	vmovdqu YMMWORD PTR [rsp+1888], ymm0
	vmovdqu YMMWORD PTR [rsp+1856], ymm0
	vmovdqu YMMWORD PTR [rsp+1824], ymm0
	vmovdqu YMMWORD PTR [rsp+1792], ymm0
	vmovdqu YMMWORD PTR [rsp+1760], ymm0
	vmovdqu YMMWORD PTR [rsp+1728], ymm0
	vmovdqu YMMWORD PTR [rsp+1696], ymm0
	vmovdqu YMMWORD PTR [rsp+1664], ymm0
	vmovdqu YMMWORD PTR [rsp+1632], ymm0
	vmovdqu YMMWORD PTR [rsp+1600], ymm0
	vmovdqu YMMWORD PTR [rsp+1568], ymm0
	vmovdqu YMMWORD PTR [rsp+1536], ymm0
	vmovdqu YMMWORD PTR [rsp+1504], ymm0
	vmovdqu YMMWORD PTR [rsp+1472], ymm0
	vmovdqu YMMWORD PTR [rsp+1440], ymm0
	vmovdqu YMMWORD PTR [rsp+1408], ymm0
	vmovdqu YMMWORD PTR [rsp+1376], ymm0
	vmovdqu YMMWORD PTR [rsp+1344], ymm0
	vmovdqu YMMWORD PTR [rsp+1312], ymm0
	vmovdqu YMMWORD PTR [rsp+1280], ymm0
	vmovdqu YMMWORD PTR [rsp+1248], ymm0
	vmovdqu YMMWORD PTR [rsp+1216], ymm0
	vmovdqu YMMWORD PTR [rsp+1184], ymm0
	vmovdqu YMMWORD PTR [rsp+1152], ymm0
	vmovdqu YMMWORD PTR [rsp+1120], ymm0
	vmovdqu YMMWORD PTR [rsp+1088], ymm0
	vmovdqu YMMWORD PTR [rsp+1056], ymm0
	vmovdqu YMMWORD PTR [rsp+1024], ymm0
	vmovdqu YMMWORD PTR [rsp+992], ymm0
	vmovdqu YMMWORD PTR [rsp+960], ymm0
	vmovdqu YMMWORD PTR [rsp+928], ymm0
	vmovdqu YMMWORD PTR [rsp+896], ymm0
	vmovdqu YMMWORD PTR [rsp+864], ymm0
	vmovdqu YMMWORD PTR [rsp+832], ymm0
	vmovdqu YMMWORD PTR [rsp+800], ymm0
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
	lea rsp, [rsp+3552]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_oaep_decrypt_precomputed:
	lea rsp, [rsp-296]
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
	lea rsp, [rsp+296]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-3552]
	movdqu XMMWORD PTR [rsp+3536], xmm0
	movdqu XMMWORD PTR [rsp+3520], xmm0
	movdqu XMMWORD PTR [rsp+3504], xmm0
	movdqu XMMWORD PTR [rsp+3488], xmm0
	movdqu XMMWORD PTR [rsp+3472], xmm0
	movdqu XMMWORD PTR [rsp+3456], xmm0
	movdqu XMMWORD PTR [rsp+3440], xmm0
	movdqu XMMWORD PTR [rsp+3424], xmm0
	movdqu XMMWORD PTR [rsp+3408], xmm0
	movdqu XMMWORD PTR [rsp+3392], xmm0
	movdqu XMMWORD PTR [rsp+3376], xmm0
	movdqu XMMWORD PTR [rsp+3360], xmm0
	movdqu XMMWORD PTR [rsp+3344], xmm0
	movdqu XMMWORD PTR [rsp+3328], xmm0
	movdqu XMMWORD PTR [rsp+3312], xmm0
	movdqu XMMWORD PTR [rsp+3296], xmm0
	movdqu XMMWORD PTR [rsp+3280], xmm0
	movdqu XMMWORD PTR [rsp+3264], xmm0
	movdqu XMMWORD PTR [rsp+3248], xmm0
	movdqu XMMWORD PTR [rsp+3232], xmm0
	movdqu XMMWORD PTR [rsp+3216], xmm0
	movdqu XMMWORD PTR [rsp+3200], xmm0
	movdqu XMMWORD PTR [rsp+3184], xmm0
	movdqu XMMWORD PTR [rsp+3168], xmm0
	movdqu XMMWORD PTR [rsp+3152], xmm0
	movdqu XMMWORD PTR [rsp+3136], xmm0
	movdqu XMMWORD PTR [rsp+3120], xmm0
	movdqu XMMWORD PTR [rsp+3104], xmm0
	movdqu XMMWORD PTR [rsp+3088], xmm0
	movdqu XMMWORD PTR [rsp+3072], xmm0
	movdqu XMMWORD PTR [rsp+3056], xmm0
	movdqu XMMWORD PTR [rsp+3040], xmm0
	movdqu XMMWORD PTR [rsp+3024], xmm0
	movdqu XMMWORD PTR [rsp+3008], xmm0
	movdqu XMMWORD PTR [rsp+2992], xmm0
	movdqu XMMWORD PTR [rsp+2976], xmm0
	movdqu XMMWORD PTR [rsp+2960], xmm0
	movdqu XMMWORD PTR [rsp+2944], xmm0
	movdqu XMMWORD PTR [rsp+2928], xmm0
	movdqu XMMWORD PTR [rsp+2912], xmm0
	movdqu XMMWORD PTR [rsp+2896], xmm0
	movdqu XMMWORD PTR [rsp+2880], xmm0
	movdqu XMMWORD PTR [rsp+2864], xmm0
	movdqu XMMWORD PTR [rsp+2848], xmm0
	movdqu XMMWORD PTR [rsp+2832], xmm0
	movdqu XMMWORD PTR [rsp+2816], xmm0
	movdqu XMMWORD PTR [rsp+2800], xmm0
	movdqu XMMWORD PTR [rsp+2784], xmm0
	movdqu XMMWORD PTR [rsp+2768], xmm0
	movdqu XMMWORD PTR [rsp+2752], xmm0
	movdqu XMMWORD PTR [rsp+2736], xmm0
	movdqu XMMWORD PTR [rsp+2720], xmm0
	movdqu XMMWORD PTR [rsp+2704], xmm0
	movdqu XMMWORD PTR [rsp+2688], xmm0
	movdqu XMMWORD PTR [rsp+2672], xmm0
	movdqu XMMWORD PTR [rsp+2656], xmm0
	movdqu XMMWORD PTR [rsp+2640], xmm0
	movdqu XMMWORD PTR [rsp+2624], xmm0
	movdqu XMMWORD PTR [rsp+2608], xmm0
	movdqu XMMWORD PTR [rsp+2592], xmm0
	movdqu XMMWORD PTR [rsp+2576], xmm0
	movdqu XMMWORD PTR [rsp+2560], xmm0
	movdqu XMMWORD PTR [rsp+2544], xmm0
	movdqu XMMWORD PTR [rsp+2528], xmm0
	movdqu XMMWORD PTR [rsp+2512], xmm0
	movdqu XMMWORD PTR [rsp+2496], xmm0
	movdqu XMMWORD PTR [rsp+2480], xmm0
	movdqu XMMWORD PTR [rsp+2464], xmm0
	movdqu XMMWORD PTR [rsp+2448], xmm0
	movdqu XMMWORD PTR [rsp+2432], xmm0
	movdqu XMMWORD PTR [rsp+2416], xmm0
	movdqu XMMWORD PTR [rsp+2400], xmm0
	movdqu XMMWORD PTR [rsp+2384], xmm0
	movdqu XMMWORD PTR [rsp+2368], xmm0
	movdqu XMMWORD PTR [rsp+2352], xmm0
	movdqu XMMWORD PTR [rsp+2336], xmm0
	movdqu XMMWORD PTR [rsp+2320], xmm0
	movdqu XMMWORD PTR [rsp+2304], xmm0
	movdqu XMMWORD PTR [rsp+2288], xmm0
	movdqu XMMWORD PTR [rsp+2272], xmm0
	movdqu XMMWORD PTR [rsp+2256], xmm0
	movdqu XMMWORD PTR [rsp+2240], xmm0
	movdqu XMMWORD PTR [rsp+2224], xmm0
	movdqu XMMWORD PTR [rsp+2208], xmm0
	movdqu XMMWORD PTR [rsp+2192], xmm0
	movdqu XMMWORD PTR [rsp+2176], xmm0
	movdqu XMMWORD PTR [rsp+2160], xmm0
	movdqu XMMWORD PTR [rsp+2144], xmm0
	movdqu XMMWORD PTR [rsp+2128], xmm0
	movdqu XMMWORD PTR [rsp+2112], xmm0
	movdqu XMMWORD PTR [rsp+2096], xmm0
	movdqu XMMWORD PTR [rsp+2080], xmm0
	movdqu XMMWORD PTR [rsp+2064], xmm0
	movdqu XMMWORD PTR [rsp+2048], xmm0
	movdqu XMMWORD PTR [rsp+2032], xmm0
	movdqu XMMWORD PTR [rsp+2016], xmm0
	movdqu XMMWORD PTR [rsp+2000], xmm0
	movdqu XMMWORD PTR [rsp+1984], xmm0
	movdqu XMMWORD PTR [rsp+1968], xmm0
	movdqu XMMWORD PTR [rsp+1952], xmm0
	movdqu XMMWORD PTR [rsp+1936], xmm0
	movdqu XMMWORD PTR [rsp+1920], xmm0
	movdqu XMMWORD PTR [rsp+1904], xmm0
	movdqu XMMWORD PTR [rsp+1888], xmm0
	movdqu XMMWORD PTR [rsp+1872], xmm0
	movdqu XMMWORD PTR [rsp+1856], xmm0
	movdqu XMMWORD PTR [rsp+1840], xmm0
	movdqu XMMWORD PTR [rsp+1824], xmm0
	movdqu XMMWORD PTR [rsp+1808], xmm0
	movdqu XMMWORD PTR [rsp+1792], xmm0
	movdqu XMMWORD PTR [rsp+1776], xmm0
	movdqu XMMWORD PTR [rsp+1760], xmm0
	movdqu XMMWORD PTR [rsp+1744], xmm0
	movdqu XMMWORD PTR [rsp+1728], xmm0
	movdqu XMMWORD PTR [rsp+1712], xmm0
	movdqu XMMWORD PTR [rsp+1696], xmm0
	movdqu XMMWORD PTR [rsp+1680], xmm0
	movdqu XMMWORD PTR [rsp+1664], xmm0
	movdqu XMMWORD PTR [rsp+1648], xmm0
	movdqu XMMWORD PTR [rsp+1632], xmm0
	movdqu XMMWORD PTR [rsp+1616], xmm0
	movdqu XMMWORD PTR [rsp+1600], xmm0
	movdqu XMMWORD PTR [rsp+1584], xmm0
	movdqu XMMWORD PTR [rsp+1568], xmm0
	movdqu XMMWORD PTR [rsp+1552], xmm0
	movdqu XMMWORD PTR [rsp+1536], xmm0
	movdqu XMMWORD PTR [rsp+1520], xmm0
	movdqu XMMWORD PTR [rsp+1504], xmm0
	movdqu XMMWORD PTR [rsp+1488], xmm0
	movdqu XMMWORD PTR [rsp+1472], xmm0
	movdqu XMMWORD PTR [rsp+1456], xmm0
	movdqu XMMWORD PTR [rsp+1440], xmm0
	movdqu XMMWORD PTR [rsp+1424], xmm0
	movdqu XMMWORD PTR [rsp+1408], xmm0
	movdqu XMMWORD PTR [rsp+1392], xmm0
	movdqu XMMWORD PTR [rsp+1376], xmm0
	movdqu XMMWORD PTR [rsp+1360], xmm0
	movdqu XMMWORD PTR [rsp+1344], xmm0
	movdqu XMMWORD PTR [rsp+1328], xmm0
	movdqu XMMWORD PTR [rsp+1312], xmm0
	movdqu XMMWORD PTR [rsp+1296], xmm0
	movdqu XMMWORD PTR [rsp+1280], xmm0
	movdqu XMMWORD PTR [rsp+1264], xmm0
	movdqu XMMWORD PTR [rsp+1248], xmm0
	movdqu XMMWORD PTR [rsp+1232], xmm0
	movdqu XMMWORD PTR [rsp+1216], xmm0
	movdqu XMMWORD PTR [rsp+1200], xmm0
	movdqu XMMWORD PTR [rsp+1184], xmm0
	movdqu XMMWORD PTR [rsp+1168], xmm0
	movdqu XMMWORD PTR [rsp+1152], xmm0
	movdqu XMMWORD PTR [rsp+1136], xmm0
	movdqu XMMWORD PTR [rsp+1120], xmm0
	movdqu XMMWORD PTR [rsp+1104], xmm0
	movdqu XMMWORD PTR [rsp+1088], xmm0
	movdqu XMMWORD PTR [rsp+1072], xmm0
	movdqu XMMWORD PTR [rsp+1056], xmm0
	movdqu XMMWORD PTR [rsp+1040], xmm0
	movdqu XMMWORD PTR [rsp+1024], xmm0
	movdqu XMMWORD PTR [rsp+1008], xmm0
	movdqu XMMWORD PTR [rsp+992], xmm0
	movdqu XMMWORD PTR [rsp+976], xmm0
	movdqu XMMWORD PTR [rsp+960], xmm0
	movdqu XMMWORD PTR [rsp+944], xmm0
	movdqu XMMWORD PTR [rsp+928], xmm0
	movdqu XMMWORD PTR [rsp+912], xmm0
	movdqu XMMWORD PTR [rsp+896], xmm0
	movdqu XMMWORD PTR [rsp+880], xmm0
	movdqu XMMWORD PTR [rsp+864], xmm0
	movdqu XMMWORD PTR [rsp+848], xmm0
	movdqu XMMWORD PTR [rsp+832], xmm0
	movdqu XMMWORD PTR [rsp+816], xmm0
	movdqu XMMWORD PTR [rsp+800], xmm0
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
	lea rsp, [rsp+3552]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_oaep_encrypt_precomputed_rsa_ifma:
	lea rsp, [rsp-296]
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
	lea rsp, [rsp+296]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-304]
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
	lea rsp, [rsp+304]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_oaep_encrypt_precomputed_rsa_adx:
	lea rsp, [rsp-296]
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
	lea rsp, [rsp+296]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-304]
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
	lea rsp, [rsp+304]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_oaep_encrypt_precomputed:
	lea rsp, [rsp-296]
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
	lea rsp, [rsp+296]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-304]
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
	lea rsp, [rsp+304]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6
