// The functions of `src/aes_ccm.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_ccm_seal_aesni:
	lea rsp, [rsp-2608]
	mov rax, QWORD PTR [rsp+2616]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+2624]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+2632]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+2640]
	mov QWORD PTR [rsp+32], rax
	mov rax, rsp
	add rax, 48
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+40]
	mov r10, QWORD PTR [rsp+8]
	mov r11, QWORD PTR [rsp+16]
	mov QWORD PTR [rax+112], rbx
	mov QWORD PTR [rax+120], rbp
	mov QWORD PTR [rax+128], r12
	mov QWORD PTR [rax+136], r13
	mov QWORD PTR [rax+144], r14
	mov QWORD PTR [rax+152], r15
	mov r15, rax
	mov r13, rdi
	mov QWORD PTR [r15+232], rsi
	mov QWORD PTR [r15+160], rdx
	mov QWORD PTR [r15+168], rcx
	mov QWORD PTR [r15+176], r8
	mov QWORD PTR [r15+184], r9
	mov QWORD PTR [r15+192], r10
	mov QWORD PTR [r15+200], r11
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [r15+208], rax
	mov rsi, QWORD PTR [r15+160]
	mov rcx, QWORD PTR [r15+168]
	xor eax, eax
	mov QWORD PTR [r15+48], rax
	mov QWORD PTR [r15+56], rax
	mov eax, 14
	sub rax, rcx
	mov BYTE PTR [r15+48], al
	mov rdi, r15
	add rdi, 49
	xor r10d, r10d
20:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 20b
	mov rax, QWORD PTR [r15+208]
	sub rax, 2
	add rax, rax
	add rax, rax
	mov ecx, 14
	sub rcx, QWORD PTR [r15+168]
	add rax, rcx
	mov rcx, QWORD PTR [r15+184]
	test rcx, rcx
	je 21f
	add rax, 64
21:
	mov rcx, QWORD PTR [r15+48]
	mov rdx, QWORD PTR [r15+56]
	mov rsi, QWORD PTR [r15+200]
	mov QWORD PTR [r15+32], rcx
	mov BYTE PTR [r15+32], al
	bswap rsi
	or rsi, rdx
	mov QWORD PTR [r15+40], rsi
	xor eax, eax
	mov QWORD PTR [r15], rax
	mov QWORD PTR [r15+8], rax
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 0
	mov r9, r15
	add r9, 384
	mov rcx, r15
	add rcx, 32
	mov r8d, 1
	call {vg_cmac_aes_update_aesni}
	mov r12, QWORD PTR [r15+176]
	mov rbp, QWORD PTR [r15+184]
	test rbp, rbp
	je 22f
	xor eax, eax
	mov QWORD PTR [r15+32], rax
	mov QWORD PTR [r15+40], rax
	mov eax, 65280
	cmp rbp, rax
	jb 23f
	movabs rax, 4294967296
	cmp rbp, rax
	jb 25f
	mov eax, 65535
	mov QWORD PTR [r15+32], rax
	mov rax, rbp
	bswap rax
	mov QWORD PTR [r15+34], rax
	mov ebx, 10
	jmp 26f
25:
	mov rax, rbp
	bswap rax
	shr rax, 16
	or rax, 65279
	mov QWORD PTR [r15+32], rax
	mov ebx, 6
26:
	jmp 24f
23:
	mov rax, rbp
	bswap rax
	shr rax, 48
	mov QWORD PTR [r15+32], rax
	mov ebx, 2
24:
	mov ecx, 16
	sub rcx, rbx
	cmp rbp, rcx
	jb 27f
	jmp 28f
27:
	mov rcx, rbp
28:
	mov rsi, r12
	mov rdi, r15
	add rdi, rbx
	add rdi, 32
	add r12, rcx
	sub rbp, rcx
	xor r10d, r10d
29:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 29b
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 0
	mov r9, r15
	add r9, 384
	mov rcx, r15
	add rcx, 32
	mov r8d, 1
	call {vg_cmac_aes_update_aesni}
	mov r8, rbp
	shr r8, 4
	test r8, r8
	je 210f
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 0
	mov r9, r15
	add r9, 384
	mov rcx, r12
	call {vg_cmac_aes_update_aesni}
210:
	mov rcx, rbp
	and rcx, 15
	test rcx, rcx
	je 211f
	xor eax, eax
	mov QWORD PTR [r15+32], rax
	mov QWORD PTR [r15+40], rax
	mov rsi, rbp
	sub rsi, rcx
	add rsi, r12
	mov rdi, r15
	add rdi, 32
	xor r10d, r10d
212:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 212b
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 0
	mov r9, r15
	add r9, 384
	mov rcx, r15
	add rcx, 32
	mov r8d, 1
	call {vg_cmac_aes_update_aesni}
211:
22:
	mov r12, QWORD PTR [r15+192]
	mov rbp, QWORD PTR [r15+200]
	mov r8, rbp
	shr r8, 4
	test r8, r8
	je 213f
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 0
	mov r9, r15
	add r9, 384
	mov rcx, r12
	call {vg_cmac_aes_update_aesni}
213:
	mov rcx, rbp
	and rcx, 15
	test rcx, rcx
	je 214f
	xor eax, eax
	mov QWORD PTR [r15+32], rax
	mov QWORD PTR [r15+40], rax
	mov rsi, rbp
	sub rsi, rcx
	add rsi, r12
	mov rdi, r15
	add rdi, 32
	xor r10d, r10d
215:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 215b
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 0
	mov r9, r15
	add r9, 384
	mov rcx, r15
	add rcx, 32
	mov r8d, 1
	call {vg_cmac_aes_update_aesni}
214:
	mov rsi, QWORD PTR [r15+232]
	xor eax, eax
	mov rcx, QWORD PTR [r15+48]
	mov rdx, QWORD PTR [r15+56]
	mov QWORD PTR [r15+64], rcx
	bswap rax
	or rax, rdx
	mov QWORD PTR [r15+72], rax
	mov rdi, r13
	mov rdx, r15
	add rdx, 64
	mov rcx, r15
	add rcx, 0
	mov r8d, 1
	mov r9, r15
	add r9, 384
	call {vg_aes_ctr32_aesni}
	mov r12, QWORD PTR [r15+192]
	mov rbx, QWORD PTR [r15+200]
	shr rbx, 4
	mov r14d, 1
	test rbx, rbx
	je 216f
217:
	mov r8d, r14d
	movabs rcx, 4294967296
	sub rcx, r8
	mov r8, rbx
	cmp rbx, rcx
	jb 218f
	mov r8, rcx
218:
	mov rsi, QWORD PTR [r15+232]
	mov rax, r14
	mov rcx, QWORD PTR [r15+48]
	mov rdx, QWORD PTR [r15+56]
	mov QWORD PTR [r15+64], rcx
	bswap rax
	or rax, rdx
	mov QWORD PTR [r15+72], rax
	mov QWORD PTR [r15+216], r8
	mov rdi, r13
	mov rdx, r15
	add rdx, 64
	mov rcx, r12
	mov r9, r15
	add r9, 384
	call {vg_aes_ctr32_aesni}
	mov rax, QWORD PTR [r15+216]
	sub rbx, rax
	add r14, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add r12, rax
	test rbx, rbx
	jne 217b
216:
	mov rbp, QWORD PTR [r15+200]
	and rbp, 15
	test rbp, rbp
	je 219f
	mov rsi, QWORD PTR [r15+232]
	mov rax, r14
	mov rcx, QWORD PTR [r15+48]
	mov rdx, QWORD PTR [r15+56]
	mov QWORD PTR [r15+64], rcx
	bswap rax
	or rax, rdx
	mov QWORD PTR [r15+72], rax
	xor eax, eax
	mov QWORD PTR [r15+80], rax
	mov QWORD PTR [r15+88], rax
	mov rdi, r13
	mov rdx, r15
	add rdx, 64
	mov rcx, r15
	add rcx, 80
	mov r8d, 1
	mov r9, r15
	add r9, 384
	call {vg_aes_ctr32_aesni}
	mov rdi, r12
	mov rsi, r15
	add rsi, 80
	mov rcx, rbp
	xor r10d, r10d
220:
	movzx eax, BYTE PTR [rdi+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 220b
219:
	mov rdi, QWORD PTR [rsp+24]
	mov rsi, r15
	mov rcx, QWORD PTR [r15+208]
	cmp rcx, 16
	je 221f
	xor r10d, r10d
223:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 223b
	jmp 222f
221:
	mov rax, QWORD PTR [rsi]
	mov r10, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], r10
222:
	mov rbx, QWORD PTR [r15+112]
	mov rbp, QWORD PTR [r15+120]
	mov r12, QWORD PTR [r15+128]
	mov r13, QWORD PTR [r15+136]
	mov r14, QWORD PTR [r15+144]
	mov r15, QWORD PTR [r15+152]
	lea rsp, [rsp+2608]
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
	lea rsp, [rsp-2616]
	movdqu XMMWORD PTR [rsp+2600], xmm0
	movdqu XMMWORD PTR [rsp+2584], xmm0
	movdqu XMMWORD PTR [rsp+2568], xmm0
	movdqu XMMWORD PTR [rsp+2552], xmm0
	movdqu XMMWORD PTR [rsp+2536], xmm0
	movdqu XMMWORD PTR [rsp+2520], xmm0
	movdqu XMMWORD PTR [rsp+2504], xmm0
	movdqu XMMWORD PTR [rsp+2488], xmm0
	movdqu XMMWORD PTR [rsp+2472], xmm0
	movdqu XMMWORD PTR [rsp+2456], xmm0
	movdqu XMMWORD PTR [rsp+2440], xmm0
	movdqu XMMWORD PTR [rsp+2424], xmm0
	movdqu XMMWORD PTR [rsp+2408], xmm0
	movdqu XMMWORD PTR [rsp+2392], xmm0
	movdqu XMMWORD PTR [rsp+2376], xmm0
	movdqu XMMWORD PTR [rsp+2360], xmm0
	movdqu XMMWORD PTR [rsp+2344], xmm0
	movdqu XMMWORD PTR [rsp+2328], xmm0
	movdqu XMMWORD PTR [rsp+2312], xmm0
	movdqu XMMWORD PTR [rsp+2296], xmm0
	movdqu XMMWORD PTR [rsp+2280], xmm0
	movdqu XMMWORD PTR [rsp+2264], xmm0
	movdqu XMMWORD PTR [rsp+2248], xmm0
	movdqu XMMWORD PTR [rsp+2232], xmm0
	movdqu XMMWORD PTR [rsp+2216], xmm0
	movdqu XMMWORD PTR [rsp+2200], xmm0
	movdqu XMMWORD PTR [rsp+2184], xmm0
	movdqu XMMWORD PTR [rsp+2168], xmm0
	movdqu XMMWORD PTR [rsp+2152], xmm0
	movdqu XMMWORD PTR [rsp+2136], xmm0
	movdqu XMMWORD PTR [rsp+2120], xmm0
	movdqu XMMWORD PTR [rsp+2104], xmm0
	movdqu XMMWORD PTR [rsp+2088], xmm0
	movdqu XMMWORD PTR [rsp+2072], xmm0
	movdqu XMMWORD PTR [rsp+2056], xmm0
	movdqu XMMWORD PTR [rsp+2040], xmm0
	movdqu XMMWORD PTR [rsp+2024], xmm0
	movdqu XMMWORD PTR [rsp+2008], xmm0
	movdqu XMMWORD PTR [rsp+1992], xmm0
	movdqu XMMWORD PTR [rsp+1976], xmm0
	movdqu XMMWORD PTR [rsp+1960], xmm0
	movdqu XMMWORD PTR [rsp+1944], xmm0
	movdqu XMMWORD PTR [rsp+1928], xmm0
	movdqu XMMWORD PTR [rsp+1912], xmm0
	movdqu XMMWORD PTR [rsp+1896], xmm0
	movdqu XMMWORD PTR [rsp+1880], xmm0
	movdqu XMMWORD PTR [rsp+1864], xmm0
	movdqu XMMWORD PTR [rsp+1848], xmm0
	movdqu XMMWORD PTR [rsp+1832], xmm0
	movdqu XMMWORD PTR [rsp+1816], xmm0
	movdqu XMMWORD PTR [rsp+1800], xmm0
	movdqu XMMWORD PTR [rsp+1784], xmm0
	movdqu XMMWORD PTR [rsp+1768], xmm0
	movdqu XMMWORD PTR [rsp+1752], xmm0
	movdqu XMMWORD PTR [rsp+1736], xmm0
	movdqu XMMWORD PTR [rsp+1720], xmm0
	movdqu XMMWORD PTR [rsp+1704], xmm0
	movdqu XMMWORD PTR [rsp+1688], xmm0
	movdqu XMMWORD PTR [rsp+1672], xmm0
	movdqu XMMWORD PTR [rsp+1656], xmm0
	movdqu XMMWORD PTR [rsp+1640], xmm0
	movdqu XMMWORD PTR [rsp+1624], xmm0
	movdqu XMMWORD PTR [rsp+1608], xmm0
	movdqu XMMWORD PTR [rsp+1592], xmm0
	movdqu XMMWORD PTR [rsp+1576], xmm0
	movdqu XMMWORD PTR [rsp+1560], xmm0
	movdqu XMMWORD PTR [rsp+1544], xmm0
	movdqu XMMWORD PTR [rsp+1528], xmm0
	movdqu XMMWORD PTR [rsp+1512], xmm0
	movdqu XMMWORD PTR [rsp+1496], xmm0
	movdqu XMMWORD PTR [rsp+1480], xmm0
	movdqu XMMWORD PTR [rsp+1464], xmm0
	movdqu XMMWORD PTR [rsp+1448], xmm0
	movdqu XMMWORD PTR [rsp+1432], xmm0
	movdqu XMMWORD PTR [rsp+1416], xmm0
	movdqu XMMWORD PTR [rsp+1400], xmm0
	movdqu XMMWORD PTR [rsp+1384], xmm0
	movdqu XMMWORD PTR [rsp+1368], xmm0
	movdqu XMMWORD PTR [rsp+1352], xmm0
	movdqu XMMWORD PTR [rsp+1336], xmm0
	movdqu XMMWORD PTR [rsp+1320], xmm0
	movdqu XMMWORD PTR [rsp+1304], xmm0
	movdqu XMMWORD PTR [rsp+1288], xmm0
	movdqu XMMWORD PTR [rsp+1272], xmm0
	movdqu XMMWORD PTR [rsp+1256], xmm0
	movdqu XMMWORD PTR [rsp+1240], xmm0
	movdqu XMMWORD PTR [rsp+1224], xmm0
	movdqu XMMWORD PTR [rsp+1208], xmm0
	movdqu XMMWORD PTR [rsp+1192], xmm0
	movdqu XMMWORD PTR [rsp+1176], xmm0
	movdqu XMMWORD PTR [rsp+1160], xmm0
	movdqu XMMWORD PTR [rsp+1144], xmm0
	movdqu XMMWORD PTR [rsp+1128], xmm0
	movdqu XMMWORD PTR [rsp+1112], xmm0
	movdqu XMMWORD PTR [rsp+1096], xmm0
	movdqu XMMWORD PTR [rsp+1080], xmm0
	movdqu XMMWORD PTR [rsp+1064], xmm0
	movdqu XMMWORD PTR [rsp+1048], xmm0
	movdqu XMMWORD PTR [rsp+1032], xmm0
	movdqu XMMWORD PTR [rsp+1016], xmm0
	movdqu XMMWORD PTR [rsp+1000], xmm0
	movdqu XMMWORD PTR [rsp+984], xmm0
	movdqu XMMWORD PTR [rsp+968], xmm0
	movdqu XMMWORD PTR [rsp+952], xmm0
	movdqu XMMWORD PTR [rsp+936], xmm0
	movdqu XMMWORD PTR [rsp+920], xmm0
	movdqu XMMWORD PTR [rsp+904], xmm0
	movdqu XMMWORD PTR [rsp+888], xmm0
	movdqu XMMWORD PTR [rsp+872], xmm0
	movdqu XMMWORD PTR [rsp+856], xmm0
	movdqu XMMWORD PTR [rsp+840], xmm0
	movdqu XMMWORD PTR [rsp+824], xmm0
	movdqu XMMWORD PTR [rsp+808], xmm0
	movdqu XMMWORD PTR [rsp+792], xmm0
	movdqu XMMWORD PTR [rsp+776], xmm0
	movdqu XMMWORD PTR [rsp+760], xmm0
	movdqu XMMWORD PTR [rsp+744], xmm0
	movdqu XMMWORD PTR [rsp+728], xmm0
	movdqu XMMWORD PTR [rsp+712], xmm0
	movdqu XMMWORD PTR [rsp+696], xmm0
	movdqu XMMWORD PTR [rsp+680], xmm0
	movdqu XMMWORD PTR [rsp+664], xmm0
	movdqu XMMWORD PTR [rsp+648], xmm0
	movdqu XMMWORD PTR [rsp+632], xmm0
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+2616]
	lea rsp, [rsp+8]
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_aes_ccm_open_aesni:
	lea rsp, [rsp-2608]
	mov rax, QWORD PTR [rsp+2616]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+2624]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+2632]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+2640]
	mov QWORD PTR [rsp+32], rax
	mov rax, rsp
	add rax, 48
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+40]
	mov r10, QWORD PTR [rsp+8]
	mov r11, QWORD PTR [rsp+16]
	mov QWORD PTR [rax+112], rbx
	mov QWORD PTR [rax+120], rbp
	mov QWORD PTR [rax+128], r12
	mov QWORD PTR [rax+136], r13
	mov QWORD PTR [rax+144], r14
	mov QWORD PTR [rax+152], r15
	mov r15, rax
	mov r13, rdi
	mov QWORD PTR [r15+232], rsi
	mov QWORD PTR [r15+160], rdx
	mov QWORD PTR [r15+168], rcx
	mov QWORD PTR [r15+176], r8
	mov QWORD PTR [r15+184], r9
	mov QWORD PTR [r15+192], r10
	mov QWORD PTR [r15+200], r11
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [r15+208], rax
	mov rsi, QWORD PTR [r15+160]
	mov rcx, QWORD PTR [r15+168]
	xor eax, eax
	mov QWORD PTR [r15+48], rax
	mov QWORD PTR [r15+56], rax
	mov eax, 14
	sub rax, rcx
	mov BYTE PTR [r15+48], al
	mov rdi, r15
	add rdi, 49
	xor r10d, r10d
20:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 20b
	mov r12, QWORD PTR [r15+192]
	mov rbx, QWORD PTR [r15+200]
	shr rbx, 4
	mov r14d, 1
	test rbx, rbx
	je 21f
22:
	mov r8d, r14d
	movabs rcx, 4294967296
	sub rcx, r8
	mov r8, rbx
	cmp rbx, rcx
	jb 23f
	mov r8, rcx
23:
	mov rsi, QWORD PTR [r15+232]
	mov rax, r14
	mov rcx, QWORD PTR [r15+48]
	mov rdx, QWORD PTR [r15+56]
	mov QWORD PTR [r15+64], rcx
	bswap rax
	or rax, rdx
	mov QWORD PTR [r15+72], rax
	mov QWORD PTR [r15+216], r8
	mov rdi, r13
	mov rdx, r15
	add rdx, 64
	mov rcx, r12
	mov r9, r15
	add r9, 384
	call {vg_aes_ctr32_aesni}
	mov rax, QWORD PTR [r15+216]
	sub rbx, rax
	add r14, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add r12, rax
	test rbx, rbx
	jne 22b
21:
	mov rbp, QWORD PTR [r15+200]
	and rbp, 15
	test rbp, rbp
	je 24f
	mov rsi, QWORD PTR [r15+232]
	mov rax, r14
	mov rcx, QWORD PTR [r15+48]
	mov rdx, QWORD PTR [r15+56]
	mov QWORD PTR [r15+64], rcx
	bswap rax
	or rax, rdx
	mov QWORD PTR [r15+72], rax
	xor eax, eax
	mov QWORD PTR [r15+80], rax
	mov QWORD PTR [r15+88], rax
	mov rdi, r13
	mov rdx, r15
	add rdx, 64
	mov rcx, r15
	add rcx, 80
	mov r8d, 1
	mov r9, r15
	add r9, 384
	call {vg_aes_ctr32_aesni}
	mov rdi, r12
	mov rsi, r15
	add rsi, 80
	mov rcx, rbp
	xor r10d, r10d
25:
	movzx eax, BYTE PTR [rdi+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 25b
24:
	mov rax, QWORD PTR [r15+208]
	sub rax, 2
	add rax, rax
	add rax, rax
	mov ecx, 14
	sub rcx, QWORD PTR [r15+168]
	add rax, rcx
	mov rcx, QWORD PTR [r15+184]
	test rcx, rcx
	je 26f
	add rax, 64
26:
	mov rcx, QWORD PTR [r15+48]
	mov rdx, QWORD PTR [r15+56]
	mov rsi, QWORD PTR [r15+200]
	mov QWORD PTR [r15+32], rcx
	mov BYTE PTR [r15+32], al
	bswap rsi
	or rsi, rdx
	mov QWORD PTR [r15+40], rsi
	xor eax, eax
	mov QWORD PTR [r15+96], rax
	mov QWORD PTR [r15+104], rax
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 96
	mov r9, r15
	add r9, 384
	mov rcx, r15
	add rcx, 32
	mov r8d, 1
	call {vg_cmac_aes_update_aesni}
	mov r12, QWORD PTR [r15+176]
	mov rbp, QWORD PTR [r15+184]
	test rbp, rbp
	je 27f
	xor eax, eax
	mov QWORD PTR [r15+32], rax
	mov QWORD PTR [r15+40], rax
	mov eax, 65280
	cmp rbp, rax
	jb 28f
	movabs rax, 4294967296
	cmp rbp, rax
	jb 210f
	mov eax, 65535
	mov QWORD PTR [r15+32], rax
	mov rax, rbp
	bswap rax
	mov QWORD PTR [r15+34], rax
	mov ebx, 10
	jmp 211f
210:
	mov rax, rbp
	bswap rax
	shr rax, 16
	or rax, 65279
	mov QWORD PTR [r15+32], rax
	mov ebx, 6
211:
	jmp 29f
28:
	mov rax, rbp
	bswap rax
	shr rax, 48
	mov QWORD PTR [r15+32], rax
	mov ebx, 2
29:
	mov ecx, 16
	sub rcx, rbx
	cmp rbp, rcx
	jb 212f
	jmp 213f
212:
	mov rcx, rbp
213:
	mov rsi, r12
	mov rdi, r15
	add rdi, rbx
	add rdi, 32
	add r12, rcx
	sub rbp, rcx
	xor r10d, r10d
214:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 214b
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 96
	mov r9, r15
	add r9, 384
	mov rcx, r15
	add rcx, 32
	mov r8d, 1
	call {vg_cmac_aes_update_aesni}
	mov r8, rbp
	shr r8, 4
	test r8, r8
	je 215f
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 96
	mov r9, r15
	add r9, 384
	mov rcx, r12
	call {vg_cmac_aes_update_aesni}
215:
	mov rcx, rbp
	and rcx, 15
	test rcx, rcx
	je 216f
	xor eax, eax
	mov QWORD PTR [r15+32], rax
	mov QWORD PTR [r15+40], rax
	mov rsi, rbp
	sub rsi, rcx
	add rsi, r12
	mov rdi, r15
	add rdi, 32
	xor r10d, r10d
217:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 217b
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 96
	mov r9, r15
	add r9, 384
	mov rcx, r15
	add rcx, 32
	mov r8d, 1
	call {vg_cmac_aes_update_aesni}
216:
27:
	mov r12, QWORD PTR [r15+192]
	mov rbp, QWORD PTR [r15+200]
	mov r8, rbp
	shr r8, 4
	test r8, r8
	je 218f
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 96
	mov r9, r15
	add r9, 384
	mov rcx, r12
	call {vg_cmac_aes_update_aesni}
218:
	mov rcx, rbp
	and rcx, 15
	test rcx, rcx
	je 219f
	xor eax, eax
	mov QWORD PTR [r15+32], rax
	mov QWORD PTR [r15+40], rax
	mov rsi, rbp
	sub rsi, rcx
	add rsi, r12
	mov rdi, r15
	add rdi, 32
	xor r10d, r10d
220:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 220b
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 96
	mov r9, r15
	add r9, 384
	mov rcx, r15
	add rcx, 32
	mov r8d, 1
	call {vg_cmac_aes_update_aesni}
219:
	mov rsi, QWORD PTR [r15+232]
	xor eax, eax
	mov rcx, QWORD PTR [r15+48]
	mov rdx, QWORD PTR [r15+56]
	mov QWORD PTR [r15+64], rcx
	bswap rax
	or rax, rdx
	mov QWORD PTR [r15+72], rax
	mov rdi, r13
	mov rdx, r15
	add rdx, 64
	mov rcx, r15
	add rcx, 96
	mov r8d, 1
	mov r9, r15
	add r9, 384
	call {vg_aes_ctr32_aesni}
	mov rbx, QWORD PTR [r15+208]
	mov rsi, QWORD PTR [rsp+24]
	xor eax, eax
	mov QWORD PTR [r15+256], rax
	mov QWORD PTR [r15+264], rax
	mov rdi, r15
	add rdi, 256
	mov rcx, rbx
	cmp rcx, 16
	je 221f
	xor r10d, r10d
223:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 223b
	jmp 222f
221:
	mov rax, QWORD PTR [rsi]
	mov r10, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], r10
222:
	xor eax, eax
	mov QWORD PTR [r15+240], rax
	mov QWORD PTR [r15+248], rax
	mov rdi, r15
	add rdi, 240
	mov rsi, r15
	add rsi, 96
	mov rcx, rbx
	cmp rcx, 16
	je 224f
	xor r10d, r10d
226:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 226b
	jmp 225f
224:
	mov rax, QWORD PTR [rsi]
	mov r10, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], r10
225:
	mov rax, QWORD PTR [r15+240]
	xor rax, QWORD PTR [r15+256]
	mov rdx, QWORD PTR [r15+248]
	xor rdx, QWORD PTR [r15+264]
	or rax, rdx
	cmp rax, 1
	mov eax, 0
	adc eax, 0
	mov QWORD PTR [r15+224], rax
	mov r12, QWORD PTR [r15+192]
	mov rbp, QWORD PTR [r15+200]
	xor r11d, r11d
	sub r11, QWORD PTR [r15+224]
	xor r10d, r10d
	mov rcx, rbp
	shr rcx, 4
	test rcx, rcx
	je 227f
	movq xmm0, r11
	punpcklqdq xmm0, xmm0
228:
	movdqu xmm1, XMMWORD PTR [r12+r10*1]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [r12+r10*1], xmm1
	add r10, 16
	sub rcx, 1
	jne 228b
227:
	cmp r10, rbp
	je 229f
230:
	movzx eax, BYTE PTR [r12+r10*1]
	and rax, r11
	mov BYTE PTR [r12+r10*1], al
	add r10, 1
	cmp r10, rbp
	jne 230b
229:
	mov rax, QWORD PTR [r15+224]
	mov rbx, QWORD PTR [r15+112]
	mov rbp, QWORD PTR [r15+120]
	mov r12, QWORD PTR [r15+128]
	mov r13, QWORD PTR [r15+136]
	mov r14, QWORD PTR [r15+144]
	mov r15, QWORD PTR [r15+152]
	lea rsp, [rsp+2608]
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
	lea rsp, [rsp-2616]
	movdqu XMMWORD PTR [rsp+2600], xmm0
	movdqu XMMWORD PTR [rsp+2584], xmm0
	movdqu XMMWORD PTR [rsp+2568], xmm0
	movdqu XMMWORD PTR [rsp+2552], xmm0
	movdqu XMMWORD PTR [rsp+2536], xmm0
	movdqu XMMWORD PTR [rsp+2520], xmm0
	movdqu XMMWORD PTR [rsp+2504], xmm0
	movdqu XMMWORD PTR [rsp+2488], xmm0
	movdqu XMMWORD PTR [rsp+2472], xmm0
	movdqu XMMWORD PTR [rsp+2456], xmm0
	movdqu XMMWORD PTR [rsp+2440], xmm0
	movdqu XMMWORD PTR [rsp+2424], xmm0
	movdqu XMMWORD PTR [rsp+2408], xmm0
	movdqu XMMWORD PTR [rsp+2392], xmm0
	movdqu XMMWORD PTR [rsp+2376], xmm0
	movdqu XMMWORD PTR [rsp+2360], xmm0
	movdqu XMMWORD PTR [rsp+2344], xmm0
	movdqu XMMWORD PTR [rsp+2328], xmm0
	movdqu XMMWORD PTR [rsp+2312], xmm0
	movdqu XMMWORD PTR [rsp+2296], xmm0
	movdqu XMMWORD PTR [rsp+2280], xmm0
	movdqu XMMWORD PTR [rsp+2264], xmm0
	movdqu XMMWORD PTR [rsp+2248], xmm0
	movdqu XMMWORD PTR [rsp+2232], xmm0
	movdqu XMMWORD PTR [rsp+2216], xmm0
	movdqu XMMWORD PTR [rsp+2200], xmm0
	movdqu XMMWORD PTR [rsp+2184], xmm0
	movdqu XMMWORD PTR [rsp+2168], xmm0
	movdqu XMMWORD PTR [rsp+2152], xmm0
	movdqu XMMWORD PTR [rsp+2136], xmm0
	movdqu XMMWORD PTR [rsp+2120], xmm0
	movdqu XMMWORD PTR [rsp+2104], xmm0
	movdqu XMMWORD PTR [rsp+2088], xmm0
	movdqu XMMWORD PTR [rsp+2072], xmm0
	movdqu XMMWORD PTR [rsp+2056], xmm0
	movdqu XMMWORD PTR [rsp+2040], xmm0
	movdqu XMMWORD PTR [rsp+2024], xmm0
	movdqu XMMWORD PTR [rsp+2008], xmm0
	movdqu XMMWORD PTR [rsp+1992], xmm0
	movdqu XMMWORD PTR [rsp+1976], xmm0
	movdqu XMMWORD PTR [rsp+1960], xmm0
	movdqu XMMWORD PTR [rsp+1944], xmm0
	movdqu XMMWORD PTR [rsp+1928], xmm0
	movdqu XMMWORD PTR [rsp+1912], xmm0
	movdqu XMMWORD PTR [rsp+1896], xmm0
	movdqu XMMWORD PTR [rsp+1880], xmm0
	movdqu XMMWORD PTR [rsp+1864], xmm0
	movdqu XMMWORD PTR [rsp+1848], xmm0
	movdqu XMMWORD PTR [rsp+1832], xmm0
	movdqu XMMWORD PTR [rsp+1816], xmm0
	movdqu XMMWORD PTR [rsp+1800], xmm0
	movdqu XMMWORD PTR [rsp+1784], xmm0
	movdqu XMMWORD PTR [rsp+1768], xmm0
	movdqu XMMWORD PTR [rsp+1752], xmm0
	movdqu XMMWORD PTR [rsp+1736], xmm0
	movdqu XMMWORD PTR [rsp+1720], xmm0
	movdqu XMMWORD PTR [rsp+1704], xmm0
	movdqu XMMWORD PTR [rsp+1688], xmm0
	movdqu XMMWORD PTR [rsp+1672], xmm0
	movdqu XMMWORD PTR [rsp+1656], xmm0
	movdqu XMMWORD PTR [rsp+1640], xmm0
	movdqu XMMWORD PTR [rsp+1624], xmm0
	movdqu XMMWORD PTR [rsp+1608], xmm0
	movdqu XMMWORD PTR [rsp+1592], xmm0
	movdqu XMMWORD PTR [rsp+1576], xmm0
	movdqu XMMWORD PTR [rsp+1560], xmm0
	movdqu XMMWORD PTR [rsp+1544], xmm0
	movdqu XMMWORD PTR [rsp+1528], xmm0
	movdqu XMMWORD PTR [rsp+1512], xmm0
	movdqu XMMWORD PTR [rsp+1496], xmm0
	movdqu XMMWORD PTR [rsp+1480], xmm0
	movdqu XMMWORD PTR [rsp+1464], xmm0
	movdqu XMMWORD PTR [rsp+1448], xmm0
	movdqu XMMWORD PTR [rsp+1432], xmm0
	movdqu XMMWORD PTR [rsp+1416], xmm0
	movdqu XMMWORD PTR [rsp+1400], xmm0
	movdqu XMMWORD PTR [rsp+1384], xmm0
	movdqu XMMWORD PTR [rsp+1368], xmm0
	movdqu XMMWORD PTR [rsp+1352], xmm0
	movdqu XMMWORD PTR [rsp+1336], xmm0
	movdqu XMMWORD PTR [rsp+1320], xmm0
	movdqu XMMWORD PTR [rsp+1304], xmm0
	movdqu XMMWORD PTR [rsp+1288], xmm0
	movdqu XMMWORD PTR [rsp+1272], xmm0
	movdqu XMMWORD PTR [rsp+1256], xmm0
	movdqu XMMWORD PTR [rsp+1240], xmm0
	movdqu XMMWORD PTR [rsp+1224], xmm0
	movdqu XMMWORD PTR [rsp+1208], xmm0
	movdqu XMMWORD PTR [rsp+1192], xmm0
	movdqu XMMWORD PTR [rsp+1176], xmm0
	movdqu XMMWORD PTR [rsp+1160], xmm0
	movdqu XMMWORD PTR [rsp+1144], xmm0
	movdqu XMMWORD PTR [rsp+1128], xmm0
	movdqu XMMWORD PTR [rsp+1112], xmm0
	movdqu XMMWORD PTR [rsp+1096], xmm0
	movdqu XMMWORD PTR [rsp+1080], xmm0
	movdqu XMMWORD PTR [rsp+1064], xmm0
	movdqu XMMWORD PTR [rsp+1048], xmm0
	movdqu XMMWORD PTR [rsp+1032], xmm0
	movdqu XMMWORD PTR [rsp+1016], xmm0
	movdqu XMMWORD PTR [rsp+1000], xmm0
	movdqu XMMWORD PTR [rsp+984], xmm0
	movdqu XMMWORD PTR [rsp+968], xmm0
	movdqu XMMWORD PTR [rsp+952], xmm0
	movdqu XMMWORD PTR [rsp+936], xmm0
	movdqu XMMWORD PTR [rsp+920], xmm0
	movdqu XMMWORD PTR [rsp+904], xmm0
	movdqu XMMWORD PTR [rsp+888], xmm0
	movdqu XMMWORD PTR [rsp+872], xmm0
	movdqu XMMWORD PTR [rsp+856], xmm0
	movdqu XMMWORD PTR [rsp+840], xmm0
	movdqu XMMWORD PTR [rsp+824], xmm0
	movdqu XMMWORD PTR [rsp+808], xmm0
	movdqu XMMWORD PTR [rsp+792], xmm0
	movdqu XMMWORD PTR [rsp+776], xmm0
	movdqu XMMWORD PTR [rsp+760], xmm0
	movdqu XMMWORD PTR [rsp+744], xmm0
	movdqu XMMWORD PTR [rsp+728], xmm0
	movdqu XMMWORD PTR [rsp+712], xmm0
	movdqu XMMWORD PTR [rsp+696], xmm0
	movdqu XMMWORD PTR [rsp+680], xmm0
	movdqu XMMWORD PTR [rsp+664], xmm0
	movdqu XMMWORD PTR [rsp+648], xmm0
	movdqu XMMWORD PTR [rsp+632], xmm0
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+2616]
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

vg_aes_ccm_seal:
	lea rsp, [rsp-2608]
	mov rax, QWORD PTR [rsp+2616]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+2624]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+2632]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+2640]
	mov QWORD PTR [rsp+32], rax
	mov rax, rsp
	add rax, 48
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+40]
	mov r10, QWORD PTR [rsp+8]
	mov r11, QWORD PTR [rsp+16]
	mov QWORD PTR [rax+112], rbx
	mov QWORD PTR [rax+120], rbp
	mov QWORD PTR [rax+128], r12
	mov QWORD PTR [rax+136], r13
	mov QWORD PTR [rax+144], r14
	mov QWORD PTR [rax+152], r15
	mov r15, rax
	mov r13, rdi
	mov QWORD PTR [r15+232], rsi
	mov QWORD PTR [r15+160], rdx
	mov QWORD PTR [r15+168], rcx
	mov QWORD PTR [r15+176], r8
	mov QWORD PTR [r15+184], r9
	mov QWORD PTR [r15+192], r10
	mov QWORD PTR [r15+200], r11
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [r15+208], rax
	mov rsi, QWORD PTR [r15+160]
	mov rcx, QWORD PTR [r15+168]
	xor eax, eax
	mov QWORD PTR [r15+48], rax
	mov QWORD PTR [r15+56], rax
	mov eax, 14
	sub rax, rcx
	mov BYTE PTR [r15+48], al
	mov rdi, r15
	add rdi, 49
	xor r10d, r10d
20:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 20b
	mov rax, QWORD PTR [r15+208]
	sub rax, 2
	add rax, rax
	add rax, rax
	mov ecx, 14
	sub rcx, QWORD PTR [r15+168]
	add rax, rcx
	mov rcx, QWORD PTR [r15+184]
	test rcx, rcx
	je 21f
	add rax, 64
21:
	mov rcx, QWORD PTR [r15+48]
	mov rdx, QWORD PTR [r15+56]
	mov rsi, QWORD PTR [r15+200]
	mov QWORD PTR [r15+32], rcx
	mov BYTE PTR [r15+32], al
	bswap rsi
	or rsi, rdx
	mov QWORD PTR [r15+40], rsi
	xor eax, eax
	mov QWORD PTR [r15], rax
	mov QWORD PTR [r15+8], rax
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 0
	mov r9, r15
	add r9, 384
	mov rcx, r15
	add rcx, 32
	mov r8d, 1
	call {vg_cmac_aes_update}
	mov r12, QWORD PTR [r15+176]
	mov rbp, QWORD PTR [r15+184]
	test rbp, rbp
	je 22f
	xor eax, eax
	mov QWORD PTR [r15+32], rax
	mov QWORD PTR [r15+40], rax
	mov eax, 65280
	cmp rbp, rax
	jb 23f
	movabs rax, 4294967296
	cmp rbp, rax
	jb 25f
	mov eax, 65535
	mov QWORD PTR [r15+32], rax
	mov rax, rbp
	bswap rax
	mov QWORD PTR [r15+34], rax
	mov ebx, 10
	jmp 26f
25:
	mov rax, rbp
	bswap rax
	shr rax, 16
	or rax, 65279
	mov QWORD PTR [r15+32], rax
	mov ebx, 6
26:
	jmp 24f
23:
	mov rax, rbp
	bswap rax
	shr rax, 48
	mov QWORD PTR [r15+32], rax
	mov ebx, 2
24:
	mov ecx, 16
	sub rcx, rbx
	cmp rbp, rcx
	jb 27f
	jmp 28f
27:
	mov rcx, rbp
28:
	mov rsi, r12
	mov rdi, r15
	add rdi, rbx
	add rdi, 32
	add r12, rcx
	sub rbp, rcx
	xor r10d, r10d
29:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 29b
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 0
	mov r9, r15
	add r9, 384
	mov rcx, r15
	add rcx, 32
	mov r8d, 1
	call {vg_cmac_aes_update}
	mov r8, rbp
	shr r8, 4
	test r8, r8
	je 210f
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 0
	mov r9, r15
	add r9, 384
	mov rcx, r12
	call {vg_cmac_aes_update}
210:
	mov rcx, rbp
	and rcx, 15
	test rcx, rcx
	je 211f
	xor eax, eax
	mov QWORD PTR [r15+32], rax
	mov QWORD PTR [r15+40], rax
	mov rsi, rbp
	sub rsi, rcx
	add rsi, r12
	mov rdi, r15
	add rdi, 32
	xor r10d, r10d
212:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 212b
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 0
	mov r9, r15
	add r9, 384
	mov rcx, r15
	add rcx, 32
	mov r8d, 1
	call {vg_cmac_aes_update}
211:
22:
	mov r12, QWORD PTR [r15+192]
	mov rbp, QWORD PTR [r15+200]
	mov r8, rbp
	shr r8, 4
	test r8, r8
	je 213f
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 0
	mov r9, r15
	add r9, 384
	mov rcx, r12
	call {vg_cmac_aes_update}
213:
	mov rcx, rbp
	and rcx, 15
	test rcx, rcx
	je 214f
	xor eax, eax
	mov QWORD PTR [r15+32], rax
	mov QWORD PTR [r15+40], rax
	mov rsi, rbp
	sub rsi, rcx
	add rsi, r12
	mov rdi, r15
	add rdi, 32
	xor r10d, r10d
215:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 215b
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 0
	mov r9, r15
	add r9, 384
	mov rcx, r15
	add rcx, 32
	mov r8d, 1
	call {vg_cmac_aes_update}
214:
	mov rsi, QWORD PTR [r15+232]
	xor eax, eax
	mov rcx, QWORD PTR [r15+48]
	mov rdx, QWORD PTR [r15+56]
	mov QWORD PTR [r15+64], rcx
	bswap rax
	or rax, rdx
	mov QWORD PTR [r15+72], rax
	mov rdi, r13
	mov rdx, r15
	add rdx, 64
	mov rcx, r15
	add rcx, 0
	mov r8d, 1
	mov r9, r15
	add r9, 384
	call {vg_aes_ctr32}
	mov r12, QWORD PTR [r15+192]
	mov rbx, QWORD PTR [r15+200]
	shr rbx, 4
	mov r14d, 1
	test rbx, rbx
	je 216f
217:
	mov r8d, r14d
	movabs rcx, 4294967296
	sub rcx, r8
	mov r8, rbx
	cmp rbx, rcx
	jb 218f
	mov r8, rcx
218:
	mov rsi, QWORD PTR [r15+232]
	mov rax, r14
	mov rcx, QWORD PTR [r15+48]
	mov rdx, QWORD PTR [r15+56]
	mov QWORD PTR [r15+64], rcx
	bswap rax
	or rax, rdx
	mov QWORD PTR [r15+72], rax
	mov QWORD PTR [r15+216], r8
	mov rdi, r13
	mov rdx, r15
	add rdx, 64
	mov rcx, r12
	mov r9, r15
	add r9, 384
	call {vg_aes_ctr32}
	mov rax, QWORD PTR [r15+216]
	sub rbx, rax
	add r14, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add r12, rax
	test rbx, rbx
	jne 217b
216:
	mov rbp, QWORD PTR [r15+200]
	and rbp, 15
	test rbp, rbp
	je 219f
	mov rsi, QWORD PTR [r15+232]
	mov rax, r14
	mov rcx, QWORD PTR [r15+48]
	mov rdx, QWORD PTR [r15+56]
	mov QWORD PTR [r15+64], rcx
	bswap rax
	or rax, rdx
	mov QWORD PTR [r15+72], rax
	xor eax, eax
	mov QWORD PTR [r15+80], rax
	mov QWORD PTR [r15+88], rax
	mov rdi, r13
	mov rdx, r15
	add rdx, 64
	mov rcx, r15
	add rcx, 80
	mov r8d, 1
	mov r9, r15
	add r9, 384
	call {vg_aes_ctr32}
	mov rdi, r12
	mov rsi, r15
	add rsi, 80
	mov rcx, rbp
	xor r10d, r10d
220:
	movzx eax, BYTE PTR [rdi+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 220b
219:
	mov rdi, QWORD PTR [rsp+24]
	mov rsi, r15
	mov rcx, QWORD PTR [r15+208]
	cmp rcx, 16
	je 221f
	xor r10d, r10d
223:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 223b
	jmp 222f
221:
	mov rax, QWORD PTR [rsi]
	mov r10, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], r10
222:
	mov rbx, QWORD PTR [r15+112]
	mov rbp, QWORD PTR [r15+120]
	mov r12, QWORD PTR [r15+128]
	mov r13, QWORD PTR [r15+136]
	mov r14, QWORD PTR [r15+144]
	mov r15, QWORD PTR [r15+152]
	lea rsp, [rsp+2608]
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
	lea rsp, [rsp-2616]
	movdqu XMMWORD PTR [rsp+2600], xmm0
	movdqu XMMWORD PTR [rsp+2584], xmm0
	movdqu XMMWORD PTR [rsp+2568], xmm0
	movdqu XMMWORD PTR [rsp+2552], xmm0
	movdqu XMMWORD PTR [rsp+2536], xmm0
	movdqu XMMWORD PTR [rsp+2520], xmm0
	movdqu XMMWORD PTR [rsp+2504], xmm0
	movdqu XMMWORD PTR [rsp+2488], xmm0
	movdqu XMMWORD PTR [rsp+2472], xmm0
	movdqu XMMWORD PTR [rsp+2456], xmm0
	movdqu XMMWORD PTR [rsp+2440], xmm0
	movdqu XMMWORD PTR [rsp+2424], xmm0
	movdqu XMMWORD PTR [rsp+2408], xmm0
	movdqu XMMWORD PTR [rsp+2392], xmm0
	movdqu XMMWORD PTR [rsp+2376], xmm0
	movdqu XMMWORD PTR [rsp+2360], xmm0
	movdqu XMMWORD PTR [rsp+2344], xmm0
	movdqu XMMWORD PTR [rsp+2328], xmm0
	movdqu XMMWORD PTR [rsp+2312], xmm0
	movdqu XMMWORD PTR [rsp+2296], xmm0
	movdqu XMMWORD PTR [rsp+2280], xmm0
	movdqu XMMWORD PTR [rsp+2264], xmm0
	movdqu XMMWORD PTR [rsp+2248], xmm0
	movdqu XMMWORD PTR [rsp+2232], xmm0
	movdqu XMMWORD PTR [rsp+2216], xmm0
	movdqu XMMWORD PTR [rsp+2200], xmm0
	movdqu XMMWORD PTR [rsp+2184], xmm0
	movdqu XMMWORD PTR [rsp+2168], xmm0
	movdqu XMMWORD PTR [rsp+2152], xmm0
	movdqu XMMWORD PTR [rsp+2136], xmm0
	movdqu XMMWORD PTR [rsp+2120], xmm0
	movdqu XMMWORD PTR [rsp+2104], xmm0
	movdqu XMMWORD PTR [rsp+2088], xmm0
	movdqu XMMWORD PTR [rsp+2072], xmm0
	movdqu XMMWORD PTR [rsp+2056], xmm0
	movdqu XMMWORD PTR [rsp+2040], xmm0
	movdqu XMMWORD PTR [rsp+2024], xmm0
	movdqu XMMWORD PTR [rsp+2008], xmm0
	movdqu XMMWORD PTR [rsp+1992], xmm0
	movdqu XMMWORD PTR [rsp+1976], xmm0
	movdqu XMMWORD PTR [rsp+1960], xmm0
	movdqu XMMWORD PTR [rsp+1944], xmm0
	movdqu XMMWORD PTR [rsp+1928], xmm0
	movdqu XMMWORD PTR [rsp+1912], xmm0
	movdqu XMMWORD PTR [rsp+1896], xmm0
	movdqu XMMWORD PTR [rsp+1880], xmm0
	movdqu XMMWORD PTR [rsp+1864], xmm0
	movdqu XMMWORD PTR [rsp+1848], xmm0
	movdqu XMMWORD PTR [rsp+1832], xmm0
	movdqu XMMWORD PTR [rsp+1816], xmm0
	movdqu XMMWORD PTR [rsp+1800], xmm0
	movdqu XMMWORD PTR [rsp+1784], xmm0
	movdqu XMMWORD PTR [rsp+1768], xmm0
	movdqu XMMWORD PTR [rsp+1752], xmm0
	movdqu XMMWORD PTR [rsp+1736], xmm0
	movdqu XMMWORD PTR [rsp+1720], xmm0
	movdqu XMMWORD PTR [rsp+1704], xmm0
	movdqu XMMWORD PTR [rsp+1688], xmm0
	movdqu XMMWORD PTR [rsp+1672], xmm0
	movdqu XMMWORD PTR [rsp+1656], xmm0
	movdqu XMMWORD PTR [rsp+1640], xmm0
	movdqu XMMWORD PTR [rsp+1624], xmm0
	movdqu XMMWORD PTR [rsp+1608], xmm0
	movdqu XMMWORD PTR [rsp+1592], xmm0
	movdqu XMMWORD PTR [rsp+1576], xmm0
	movdqu XMMWORD PTR [rsp+1560], xmm0
	movdqu XMMWORD PTR [rsp+1544], xmm0
	movdqu XMMWORD PTR [rsp+1528], xmm0
	movdqu XMMWORD PTR [rsp+1512], xmm0
	movdqu XMMWORD PTR [rsp+1496], xmm0
	movdqu XMMWORD PTR [rsp+1480], xmm0
	movdqu XMMWORD PTR [rsp+1464], xmm0
	movdqu XMMWORD PTR [rsp+1448], xmm0
	movdqu XMMWORD PTR [rsp+1432], xmm0
	movdqu XMMWORD PTR [rsp+1416], xmm0
	movdqu XMMWORD PTR [rsp+1400], xmm0
	movdqu XMMWORD PTR [rsp+1384], xmm0
	movdqu XMMWORD PTR [rsp+1368], xmm0
	movdqu XMMWORD PTR [rsp+1352], xmm0
	movdqu XMMWORD PTR [rsp+1336], xmm0
	movdqu XMMWORD PTR [rsp+1320], xmm0
	movdqu XMMWORD PTR [rsp+1304], xmm0
	movdqu XMMWORD PTR [rsp+1288], xmm0
	movdqu XMMWORD PTR [rsp+1272], xmm0
	movdqu XMMWORD PTR [rsp+1256], xmm0
	movdqu XMMWORD PTR [rsp+1240], xmm0
	movdqu XMMWORD PTR [rsp+1224], xmm0
	movdqu XMMWORD PTR [rsp+1208], xmm0
	movdqu XMMWORD PTR [rsp+1192], xmm0
	movdqu XMMWORD PTR [rsp+1176], xmm0
	movdqu XMMWORD PTR [rsp+1160], xmm0
	movdqu XMMWORD PTR [rsp+1144], xmm0
	movdqu XMMWORD PTR [rsp+1128], xmm0
	movdqu XMMWORD PTR [rsp+1112], xmm0
	movdqu XMMWORD PTR [rsp+1096], xmm0
	movdqu XMMWORD PTR [rsp+1080], xmm0
	movdqu XMMWORD PTR [rsp+1064], xmm0
	movdqu XMMWORD PTR [rsp+1048], xmm0
	movdqu XMMWORD PTR [rsp+1032], xmm0
	movdqu XMMWORD PTR [rsp+1016], xmm0
	movdqu XMMWORD PTR [rsp+1000], xmm0
	movdqu XMMWORD PTR [rsp+984], xmm0
	movdqu XMMWORD PTR [rsp+968], xmm0
	movdqu XMMWORD PTR [rsp+952], xmm0
	movdqu XMMWORD PTR [rsp+936], xmm0
	movdqu XMMWORD PTR [rsp+920], xmm0
	movdqu XMMWORD PTR [rsp+904], xmm0
	movdqu XMMWORD PTR [rsp+888], xmm0
	movdqu XMMWORD PTR [rsp+872], xmm0
	movdqu XMMWORD PTR [rsp+856], xmm0
	movdqu XMMWORD PTR [rsp+840], xmm0
	movdqu XMMWORD PTR [rsp+824], xmm0
	movdqu XMMWORD PTR [rsp+808], xmm0
	movdqu XMMWORD PTR [rsp+792], xmm0
	movdqu XMMWORD PTR [rsp+776], xmm0
	movdqu XMMWORD PTR [rsp+760], xmm0
	movdqu XMMWORD PTR [rsp+744], xmm0
	movdqu XMMWORD PTR [rsp+728], xmm0
	movdqu XMMWORD PTR [rsp+712], xmm0
	movdqu XMMWORD PTR [rsp+696], xmm0
	movdqu XMMWORD PTR [rsp+680], xmm0
	movdqu XMMWORD PTR [rsp+664], xmm0
	movdqu XMMWORD PTR [rsp+648], xmm0
	movdqu XMMWORD PTR [rsp+632], xmm0
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+2616]
	lea rsp, [rsp+8]
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_aes_ccm_open:
	lea rsp, [rsp-2608]
	mov rax, QWORD PTR [rsp+2616]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+2624]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+2632]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+2640]
	mov QWORD PTR [rsp+32], rax
	mov rax, rsp
	add rax, 48
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+40]
	mov r10, QWORD PTR [rsp+8]
	mov r11, QWORD PTR [rsp+16]
	mov QWORD PTR [rax+112], rbx
	mov QWORD PTR [rax+120], rbp
	mov QWORD PTR [rax+128], r12
	mov QWORD PTR [rax+136], r13
	mov QWORD PTR [rax+144], r14
	mov QWORD PTR [rax+152], r15
	mov r15, rax
	mov r13, rdi
	mov QWORD PTR [r15+232], rsi
	mov QWORD PTR [r15+160], rdx
	mov QWORD PTR [r15+168], rcx
	mov QWORD PTR [r15+176], r8
	mov QWORD PTR [r15+184], r9
	mov QWORD PTR [r15+192], r10
	mov QWORD PTR [r15+200], r11
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [r15+208], rax
	mov rsi, QWORD PTR [r15+160]
	mov rcx, QWORD PTR [r15+168]
	xor eax, eax
	mov QWORD PTR [r15+48], rax
	mov QWORD PTR [r15+56], rax
	mov eax, 14
	sub rax, rcx
	mov BYTE PTR [r15+48], al
	mov rdi, r15
	add rdi, 49
	xor r10d, r10d
20:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 20b
	mov r12, QWORD PTR [r15+192]
	mov rbx, QWORD PTR [r15+200]
	shr rbx, 4
	mov r14d, 1
	test rbx, rbx
	je 21f
22:
	mov r8d, r14d
	movabs rcx, 4294967296
	sub rcx, r8
	mov r8, rbx
	cmp rbx, rcx
	jb 23f
	mov r8, rcx
23:
	mov rsi, QWORD PTR [r15+232]
	mov rax, r14
	mov rcx, QWORD PTR [r15+48]
	mov rdx, QWORD PTR [r15+56]
	mov QWORD PTR [r15+64], rcx
	bswap rax
	or rax, rdx
	mov QWORD PTR [r15+72], rax
	mov QWORD PTR [r15+216], r8
	mov rdi, r13
	mov rdx, r15
	add rdx, 64
	mov rcx, r12
	mov r9, r15
	add r9, 384
	call {vg_aes_ctr32}
	mov rax, QWORD PTR [r15+216]
	sub rbx, rax
	add r14, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add r12, rax
	test rbx, rbx
	jne 22b
21:
	mov rbp, QWORD PTR [r15+200]
	and rbp, 15
	test rbp, rbp
	je 24f
	mov rsi, QWORD PTR [r15+232]
	mov rax, r14
	mov rcx, QWORD PTR [r15+48]
	mov rdx, QWORD PTR [r15+56]
	mov QWORD PTR [r15+64], rcx
	bswap rax
	or rax, rdx
	mov QWORD PTR [r15+72], rax
	xor eax, eax
	mov QWORD PTR [r15+80], rax
	mov QWORD PTR [r15+88], rax
	mov rdi, r13
	mov rdx, r15
	add rdx, 64
	mov rcx, r15
	add rcx, 80
	mov r8d, 1
	mov r9, r15
	add r9, 384
	call {vg_aes_ctr32}
	mov rdi, r12
	mov rsi, r15
	add rsi, 80
	mov rcx, rbp
	xor r10d, r10d
25:
	movzx eax, BYTE PTR [rdi+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 25b
24:
	mov rax, QWORD PTR [r15+208]
	sub rax, 2
	add rax, rax
	add rax, rax
	mov ecx, 14
	sub rcx, QWORD PTR [r15+168]
	add rax, rcx
	mov rcx, QWORD PTR [r15+184]
	test rcx, rcx
	je 26f
	add rax, 64
26:
	mov rcx, QWORD PTR [r15+48]
	mov rdx, QWORD PTR [r15+56]
	mov rsi, QWORD PTR [r15+200]
	mov QWORD PTR [r15+32], rcx
	mov BYTE PTR [r15+32], al
	bswap rsi
	or rsi, rdx
	mov QWORD PTR [r15+40], rsi
	xor eax, eax
	mov QWORD PTR [r15+96], rax
	mov QWORD PTR [r15+104], rax
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 96
	mov r9, r15
	add r9, 384
	mov rcx, r15
	add rcx, 32
	mov r8d, 1
	call {vg_cmac_aes_update}
	mov r12, QWORD PTR [r15+176]
	mov rbp, QWORD PTR [r15+184]
	test rbp, rbp
	je 27f
	xor eax, eax
	mov QWORD PTR [r15+32], rax
	mov QWORD PTR [r15+40], rax
	mov eax, 65280
	cmp rbp, rax
	jb 28f
	movabs rax, 4294967296
	cmp rbp, rax
	jb 210f
	mov eax, 65535
	mov QWORD PTR [r15+32], rax
	mov rax, rbp
	bswap rax
	mov QWORD PTR [r15+34], rax
	mov ebx, 10
	jmp 211f
210:
	mov rax, rbp
	bswap rax
	shr rax, 16
	or rax, 65279
	mov QWORD PTR [r15+32], rax
	mov ebx, 6
211:
	jmp 29f
28:
	mov rax, rbp
	bswap rax
	shr rax, 48
	mov QWORD PTR [r15+32], rax
	mov ebx, 2
29:
	mov ecx, 16
	sub rcx, rbx
	cmp rbp, rcx
	jb 212f
	jmp 213f
212:
	mov rcx, rbp
213:
	mov rsi, r12
	mov rdi, r15
	add rdi, rbx
	add rdi, 32
	add r12, rcx
	sub rbp, rcx
	xor r10d, r10d
214:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 214b
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 96
	mov r9, r15
	add r9, 384
	mov rcx, r15
	add rcx, 32
	mov r8d, 1
	call {vg_cmac_aes_update}
	mov r8, rbp
	shr r8, 4
	test r8, r8
	je 215f
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 96
	mov r9, r15
	add r9, 384
	mov rcx, r12
	call {vg_cmac_aes_update}
215:
	mov rcx, rbp
	and rcx, 15
	test rcx, rcx
	je 216f
	xor eax, eax
	mov QWORD PTR [r15+32], rax
	mov QWORD PTR [r15+40], rax
	mov rsi, rbp
	sub rsi, rcx
	add rsi, r12
	mov rdi, r15
	add rdi, 32
	xor r10d, r10d
217:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 217b
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 96
	mov r9, r15
	add r9, 384
	mov rcx, r15
	add rcx, 32
	mov r8d, 1
	call {vg_cmac_aes_update}
216:
27:
	mov r12, QWORD PTR [r15+192]
	mov rbp, QWORD PTR [r15+200]
	mov r8, rbp
	shr r8, 4
	test r8, r8
	je 218f
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 96
	mov r9, r15
	add r9, 384
	mov rcx, r12
	call {vg_cmac_aes_update}
218:
	mov rcx, rbp
	and rcx, 15
	test rcx, rcx
	je 219f
	xor eax, eax
	mov QWORD PTR [r15+32], rax
	mov QWORD PTR [r15+40], rax
	mov rsi, rbp
	sub rsi, rcx
	add rsi, r12
	mov rdi, r15
	add rdi, 32
	xor r10d, r10d
220:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 220b
	mov rdi, r13
	mov rsi, QWORD PTR [r15+232]
	mov rdx, r15
	add rdx, 96
	mov r9, r15
	add r9, 384
	mov rcx, r15
	add rcx, 32
	mov r8d, 1
	call {vg_cmac_aes_update}
219:
	mov rsi, QWORD PTR [r15+232]
	xor eax, eax
	mov rcx, QWORD PTR [r15+48]
	mov rdx, QWORD PTR [r15+56]
	mov QWORD PTR [r15+64], rcx
	bswap rax
	or rax, rdx
	mov QWORD PTR [r15+72], rax
	mov rdi, r13
	mov rdx, r15
	add rdx, 64
	mov rcx, r15
	add rcx, 96
	mov r8d, 1
	mov r9, r15
	add r9, 384
	call {vg_aes_ctr32}
	mov rbx, QWORD PTR [r15+208]
	mov rsi, QWORD PTR [rsp+24]
	xor eax, eax
	mov QWORD PTR [r15+256], rax
	mov QWORD PTR [r15+264], rax
	mov rdi, r15
	add rdi, 256
	mov rcx, rbx
	cmp rcx, 16
	je 221f
	xor r10d, r10d
223:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 223b
	jmp 222f
221:
	mov rax, QWORD PTR [rsi]
	mov r10, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], r10
222:
	xor eax, eax
	mov QWORD PTR [r15+240], rax
	mov QWORD PTR [r15+248], rax
	mov rdi, r15
	add rdi, 240
	mov rsi, r15
	add rsi, 96
	mov rcx, rbx
	cmp rcx, 16
	je 224f
	xor r10d, r10d
226:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 226b
	jmp 225f
224:
	mov rax, QWORD PTR [rsi]
	mov r10, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], r10
225:
	mov rax, QWORD PTR [r15+240]
	xor rax, QWORD PTR [r15+256]
	mov rdx, QWORD PTR [r15+248]
	xor rdx, QWORD PTR [r15+264]
	or rax, rdx
	cmp rax, 1
	mov eax, 0
	adc eax, 0
	mov QWORD PTR [r15+224], rax
	mov r12, QWORD PTR [r15+192]
	mov rbp, QWORD PTR [r15+200]
	xor r11d, r11d
	sub r11, QWORD PTR [r15+224]
	xor r10d, r10d
	mov rcx, rbp
	shr rcx, 4
	test rcx, rcx
	je 227f
	movq xmm0, r11
	punpcklqdq xmm0, xmm0
228:
	movdqu xmm1, XMMWORD PTR [r12+r10*1]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [r12+r10*1], xmm1
	add r10, 16
	sub rcx, 1
	jne 228b
227:
	cmp r10, rbp
	je 229f
230:
	movzx eax, BYTE PTR [r12+r10*1]
	and rax, r11
	mov BYTE PTR [r12+r10*1], al
	add r10, 1
	cmp r10, rbp
	jne 230b
229:
	mov rax, QWORD PTR [r15+224]
	mov rbx, QWORD PTR [r15+112]
	mov rbp, QWORD PTR [r15+120]
	mov r12, QWORD PTR [r15+128]
	mov r13, QWORD PTR [r15+136]
	mov r14, QWORD PTR [r15+144]
	mov r15, QWORD PTR [r15+152]
	lea rsp, [rsp+2608]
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
	lea rsp, [rsp-2616]
	movdqu XMMWORD PTR [rsp+2600], xmm0
	movdqu XMMWORD PTR [rsp+2584], xmm0
	movdqu XMMWORD PTR [rsp+2568], xmm0
	movdqu XMMWORD PTR [rsp+2552], xmm0
	movdqu XMMWORD PTR [rsp+2536], xmm0
	movdqu XMMWORD PTR [rsp+2520], xmm0
	movdqu XMMWORD PTR [rsp+2504], xmm0
	movdqu XMMWORD PTR [rsp+2488], xmm0
	movdqu XMMWORD PTR [rsp+2472], xmm0
	movdqu XMMWORD PTR [rsp+2456], xmm0
	movdqu XMMWORD PTR [rsp+2440], xmm0
	movdqu XMMWORD PTR [rsp+2424], xmm0
	movdqu XMMWORD PTR [rsp+2408], xmm0
	movdqu XMMWORD PTR [rsp+2392], xmm0
	movdqu XMMWORD PTR [rsp+2376], xmm0
	movdqu XMMWORD PTR [rsp+2360], xmm0
	movdqu XMMWORD PTR [rsp+2344], xmm0
	movdqu XMMWORD PTR [rsp+2328], xmm0
	movdqu XMMWORD PTR [rsp+2312], xmm0
	movdqu XMMWORD PTR [rsp+2296], xmm0
	movdqu XMMWORD PTR [rsp+2280], xmm0
	movdqu XMMWORD PTR [rsp+2264], xmm0
	movdqu XMMWORD PTR [rsp+2248], xmm0
	movdqu XMMWORD PTR [rsp+2232], xmm0
	movdqu XMMWORD PTR [rsp+2216], xmm0
	movdqu XMMWORD PTR [rsp+2200], xmm0
	movdqu XMMWORD PTR [rsp+2184], xmm0
	movdqu XMMWORD PTR [rsp+2168], xmm0
	movdqu XMMWORD PTR [rsp+2152], xmm0
	movdqu XMMWORD PTR [rsp+2136], xmm0
	movdqu XMMWORD PTR [rsp+2120], xmm0
	movdqu XMMWORD PTR [rsp+2104], xmm0
	movdqu XMMWORD PTR [rsp+2088], xmm0
	movdqu XMMWORD PTR [rsp+2072], xmm0
	movdqu XMMWORD PTR [rsp+2056], xmm0
	movdqu XMMWORD PTR [rsp+2040], xmm0
	movdqu XMMWORD PTR [rsp+2024], xmm0
	movdqu XMMWORD PTR [rsp+2008], xmm0
	movdqu XMMWORD PTR [rsp+1992], xmm0
	movdqu XMMWORD PTR [rsp+1976], xmm0
	movdqu XMMWORD PTR [rsp+1960], xmm0
	movdqu XMMWORD PTR [rsp+1944], xmm0
	movdqu XMMWORD PTR [rsp+1928], xmm0
	movdqu XMMWORD PTR [rsp+1912], xmm0
	movdqu XMMWORD PTR [rsp+1896], xmm0
	movdqu XMMWORD PTR [rsp+1880], xmm0
	movdqu XMMWORD PTR [rsp+1864], xmm0
	movdqu XMMWORD PTR [rsp+1848], xmm0
	movdqu XMMWORD PTR [rsp+1832], xmm0
	movdqu XMMWORD PTR [rsp+1816], xmm0
	movdqu XMMWORD PTR [rsp+1800], xmm0
	movdqu XMMWORD PTR [rsp+1784], xmm0
	movdqu XMMWORD PTR [rsp+1768], xmm0
	movdqu XMMWORD PTR [rsp+1752], xmm0
	movdqu XMMWORD PTR [rsp+1736], xmm0
	movdqu XMMWORD PTR [rsp+1720], xmm0
	movdqu XMMWORD PTR [rsp+1704], xmm0
	movdqu XMMWORD PTR [rsp+1688], xmm0
	movdqu XMMWORD PTR [rsp+1672], xmm0
	movdqu XMMWORD PTR [rsp+1656], xmm0
	movdqu XMMWORD PTR [rsp+1640], xmm0
	movdqu XMMWORD PTR [rsp+1624], xmm0
	movdqu XMMWORD PTR [rsp+1608], xmm0
	movdqu XMMWORD PTR [rsp+1592], xmm0
	movdqu XMMWORD PTR [rsp+1576], xmm0
	movdqu XMMWORD PTR [rsp+1560], xmm0
	movdqu XMMWORD PTR [rsp+1544], xmm0
	movdqu XMMWORD PTR [rsp+1528], xmm0
	movdqu XMMWORD PTR [rsp+1512], xmm0
	movdqu XMMWORD PTR [rsp+1496], xmm0
	movdqu XMMWORD PTR [rsp+1480], xmm0
	movdqu XMMWORD PTR [rsp+1464], xmm0
	movdqu XMMWORD PTR [rsp+1448], xmm0
	movdqu XMMWORD PTR [rsp+1432], xmm0
	movdqu XMMWORD PTR [rsp+1416], xmm0
	movdqu XMMWORD PTR [rsp+1400], xmm0
	movdqu XMMWORD PTR [rsp+1384], xmm0
	movdqu XMMWORD PTR [rsp+1368], xmm0
	movdqu XMMWORD PTR [rsp+1352], xmm0
	movdqu XMMWORD PTR [rsp+1336], xmm0
	movdqu XMMWORD PTR [rsp+1320], xmm0
	movdqu XMMWORD PTR [rsp+1304], xmm0
	movdqu XMMWORD PTR [rsp+1288], xmm0
	movdqu XMMWORD PTR [rsp+1272], xmm0
	movdqu XMMWORD PTR [rsp+1256], xmm0
	movdqu XMMWORD PTR [rsp+1240], xmm0
	movdqu XMMWORD PTR [rsp+1224], xmm0
	movdqu XMMWORD PTR [rsp+1208], xmm0
	movdqu XMMWORD PTR [rsp+1192], xmm0
	movdqu XMMWORD PTR [rsp+1176], xmm0
	movdqu XMMWORD PTR [rsp+1160], xmm0
	movdqu XMMWORD PTR [rsp+1144], xmm0
	movdqu XMMWORD PTR [rsp+1128], xmm0
	movdqu XMMWORD PTR [rsp+1112], xmm0
	movdqu XMMWORD PTR [rsp+1096], xmm0
	movdqu XMMWORD PTR [rsp+1080], xmm0
	movdqu XMMWORD PTR [rsp+1064], xmm0
	movdqu XMMWORD PTR [rsp+1048], xmm0
	movdqu XMMWORD PTR [rsp+1032], xmm0
	movdqu XMMWORD PTR [rsp+1016], xmm0
	movdqu XMMWORD PTR [rsp+1000], xmm0
	movdqu XMMWORD PTR [rsp+984], xmm0
	movdqu XMMWORD PTR [rsp+968], xmm0
	movdqu XMMWORD PTR [rsp+952], xmm0
	movdqu XMMWORD PTR [rsp+936], xmm0
	movdqu XMMWORD PTR [rsp+920], xmm0
	movdqu XMMWORD PTR [rsp+904], xmm0
	movdqu XMMWORD PTR [rsp+888], xmm0
	movdqu XMMWORD PTR [rsp+872], xmm0
	movdqu XMMWORD PTR [rsp+856], xmm0
	movdqu XMMWORD PTR [rsp+840], xmm0
	movdqu XMMWORD PTR [rsp+824], xmm0
	movdqu XMMWORD PTR [rsp+808], xmm0
	movdqu XMMWORD PTR [rsp+792], xmm0
	movdqu XMMWORD PTR [rsp+776], xmm0
	movdqu XMMWORD PTR [rsp+760], xmm0
	movdqu XMMWORD PTR [rsp+744], xmm0
	movdqu XMMWORD PTR [rsp+728], xmm0
	movdqu XMMWORD PTR [rsp+712], xmm0
	movdqu XMMWORD PTR [rsp+696], xmm0
	movdqu XMMWORD PTR [rsp+680], xmm0
	movdqu XMMWORD PTR [rsp+664], xmm0
	movdqu XMMWORD PTR [rsp+648], xmm0
	movdqu XMMWORD PTR [rsp+632], xmm0
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+2616]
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
