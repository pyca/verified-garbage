// The functions of `src/seed.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_expand_key:
	push rbp
	mov rbp, rsp
	push rbx
	sub rsp, 1064
	test byte ptr [rsp], 0
	mov rdx, rsp
	add rdx, 8
	mov r9, rdx
	mov QWORD PTR [r9+1000], rbx
	mov QWORD PTR [r9+1008], r12
	mov QWORD PTR [r9+1016], r13
	mov QWORD PTR [r9+1024], r14
	mov QWORD PTR [r9+1032], r15
	movabs r14, 6148914691236517205
	mov QWORD PTR [r9+384], r14
	movabs r14, 3689348814741910323
	mov QWORD PTR [r9+392], r14
	movabs r14, 1085102592571150095
	mov QWORD PTR [r9+400], r14
	movabs r14, -71777214294589696
	mov QWORD PTR [r9+408], r14
	movabs r14, 1095216660735
	mov QWORD PTR [r9+416], r14
	movabs r14, 280375465148160
	mov QWORD PTR [r9+424], r14
	movabs r14, 71777214294589695
	mov QWORD PTR [r9+432], r14
	movabs r14, 281470681808895
	mov QWORD PTR [r9+440], r14
	movabs r14, -1789082251201616085
	mov QWORD PTR [r9+448], r14
	mov eax, DWORD PTR [rdi]
	bswap eax
	shl rax, 32
	mov r10d, DWORD PTR [rdi+4]
	bswap r10d
	or r10, rax
	mov eax, DWORD PTR [rdi+8]
	bswap eax
	shl rax, 32
	mov r11d, DWORD PTR [rdi+12]
	bswap r11d
	or r11, rax
	mov rax, r10
	shr rax, 32
	mov rcx, r11
	shr rcx, 32
	add eax, ecx
	sub eax, -1640531527
	mov DWORD PTR [r9+488], eax
	mov rax, r10
	sub eax, r11d
	add eax, -1640531527
	mov DWORD PTR [r9+492], eax
	ror r10, 8
	mov rax, r10
	shr rax, 32
	mov rcx, r11
	shr rcx, 32
	add eax, ecx
	sub eax, 1013904243
	mov DWORD PTR [r9+496], eax
	mov rax, r10
	sub eax, r11d
	add eax, 1013904243
	mov DWORD PTR [r9+500], eax
	ror r11, 56
	mov rax, r10
	shr rax, 32
	mov rcx, r11
	shr rcx, 32
	add eax, ecx
	sub eax, 2027808486
	mov DWORD PTR [r9+504], eax
	mov rax, r10
	sub eax, r11d
	add eax, 2027808486
	mov DWORD PTR [r9+508], eax
	ror r10, 8
	mov rax, r10
	shr rax, 32
	mov rcx, r11
	shr rcx, 32
	add eax, ecx
	sub eax, -239350324
	mov DWORD PTR [r9+512], eax
	mov rax, r10
	sub eax, r11d
	add eax, -239350324
	mov DWORD PTR [r9+516], eax
	ror r11, 56
	mov rax, r10
	shr rax, 32
	mov rcx, r11
	shr rcx, 32
	add eax, ecx
	sub eax, -478700647
	mov DWORD PTR [r9+520], eax
	mov rax, r10
	sub eax, r11d
	add eax, -478700647
	mov DWORD PTR [r9+524], eax
	ror r10, 8
	mov rax, r10
	shr rax, 32
	mov rcx, r11
	shr rcx, 32
	add eax, ecx
	sub eax, -957401293
	mov DWORD PTR [r9+528], eax
	mov rax, r10
	sub eax, r11d
	add eax, -957401293
	mov DWORD PTR [r9+532], eax
	ror r11, 56
	mov rax, r10
	shr rax, 32
	mov rcx, r11
	shr rcx, 32
	add eax, ecx
	sub eax, -1914802585
	mov DWORD PTR [r9+536], eax
	mov rax, r10
	sub eax, r11d
	add eax, -1914802585
	mov DWORD PTR [r9+540], eax
	ror r10, 8
	mov rax, r10
	shr rax, 32
	mov rcx, r11
	shr rcx, 32
	add eax, ecx
	sub eax, 465362127
	mov DWORD PTR [r9+544], eax
	mov rax, r10
	sub eax, r11d
	add eax, 465362127
	mov DWORD PTR [r9+548], eax
	ror r11, 56
	mov rax, r10
	shr rax, 32
	mov rcx, r11
	shr rcx, 32
	add eax, ecx
	sub eax, 930724254
	mov DWORD PTR [r9+552], eax
	mov rax, r10
	sub eax, r11d
	add eax, 930724254
	mov DWORD PTR [r9+556], eax
	ror r10, 8
	mov rax, r10
	shr rax, 32
	mov rcx, r11
	shr rcx, 32
	add eax, ecx
	sub eax, 1861448508
	mov DWORD PTR [r9+560], eax
	mov rax, r10
	sub eax, r11d
	add eax, 1861448508
	mov DWORD PTR [r9+564], eax
	ror r11, 56
	mov rax, r10
	shr rax, 32
	mov rcx, r11
	shr rcx, 32
	add eax, ecx
	sub eax, -572070280
	mov DWORD PTR [r9+568], eax
	mov rax, r10
	sub eax, r11d
	add eax, -572070280
	mov DWORD PTR [r9+572], eax
	ror r10, 8
	mov rax, r10
	shr rax, 32
	mov rcx, r11
	shr rcx, 32
	add eax, ecx
	sub eax, -1144140559
	mov DWORD PTR [r9+576], eax
	mov rax, r10
	sub eax, r11d
	add eax, -1144140559
	mov DWORD PTR [r9+580], eax
	ror r11, 56
	mov rax, r10
	shr rax, 32
	mov rcx, r11
	shr rcx, 32
	add eax, ecx
	sub eax, 2006686179
	mov DWORD PTR [r9+584], eax
	mov rax, r10
	sub eax, r11d
	add eax, 2006686179
	mov DWORD PTR [r9+588], eax
	ror r10, 8
	mov rax, r10
	shr rax, 32
	mov rcx, r11
	shr rcx, 32
	add eax, ecx
	sub eax, -281594938
	mov DWORD PTR [r9+592], eax
	mov rax, r10
	sub eax, r11d
	add eax, -281594938
	mov DWORD PTR [r9+596], eax
	ror r11, 56
	mov rax, r10
	shr rax, 32
	mov rcx, r11
	shr rcx, 32
	add eax, ecx
	sub eax, -563189875
	mov DWORD PTR [r9+600], eax
	mov rax, r10
	sub eax, r11d
	add eax, -563189875
	mov DWORD PTR [r9+604], eax
	ror r10, 8
	mov rax, r10
	shr rax, 32
	mov rcx, r11
	shr rcx, 32
	add eax, ecx
	sub eax, -1126379749
	mov DWORD PTR [r9+608], eax
	mov rax, r10
	sub eax, r11d
	add eax, -1126379749
	mov DWORD PTR [r9+612], eax
	ror r11, 56
	mov rdx, rsi
	add rdx, 128
20:
	call {vg_seed_g16}
	mov eax, DWORD PTR [r9+488]
	mov DWORD PTR [rsi], eax
	mov eax, DWORD PTR [r9+492]
	mov DWORD PTR [rsi+4], eax
	mov eax, DWORD PTR [r9+496]
	mov DWORD PTR [rsi+8], eax
	mov eax, DWORD PTR [r9+500]
	mov DWORD PTR [rsi+12], eax
	mov eax, DWORD PTR [r9+504]
	mov DWORD PTR [rsi+16], eax
	mov eax, DWORD PTR [r9+508]
	mov DWORD PTR [rsi+20], eax
	mov eax, DWORD PTR [r9+512]
	mov DWORD PTR [rsi+24], eax
	mov eax, DWORD PTR [r9+516]
	mov DWORD PTR [rsi+28], eax
	mov eax, DWORD PTR [r9+520]
	mov DWORD PTR [rsi+32], eax
	mov eax, DWORD PTR [r9+524]
	mov DWORD PTR [rsi+36], eax
	mov eax, DWORD PTR [r9+528]
	mov DWORD PTR [rsi+40], eax
	mov eax, DWORD PTR [r9+532]
	mov DWORD PTR [rsi+44], eax
	mov eax, DWORD PTR [r9+536]
	mov DWORD PTR [rsi+48], eax
	mov eax, DWORD PTR [r9+540]
	mov DWORD PTR [rsi+52], eax
	mov eax, DWORD PTR [r9+544]
	mov DWORD PTR [rsi+56], eax
	mov eax, DWORD PTR [r9+548]
	mov DWORD PTR [rsi+60], eax
	add rsi, 64
	cmp rsi, rdx
	jne 21f
	jmp 22f
21:
	mov eax, DWORD PTR [r9+552]
	mov DWORD PTR [r9+488], eax
	mov eax, DWORD PTR [r9+556]
	mov DWORD PTR [r9+492], eax
	mov eax, DWORD PTR [r9+560]
	mov DWORD PTR [r9+496], eax
	mov eax, DWORD PTR [r9+564]
	mov DWORD PTR [r9+500], eax
	mov eax, DWORD PTR [r9+568]
	mov DWORD PTR [r9+504], eax
	mov eax, DWORD PTR [r9+572]
	mov DWORD PTR [r9+508], eax
	mov eax, DWORD PTR [r9+576]
	mov DWORD PTR [r9+512], eax
	mov eax, DWORD PTR [r9+580]
	mov DWORD PTR [r9+516], eax
	mov eax, DWORD PTR [r9+584]
	mov DWORD PTR [r9+520], eax
	mov eax, DWORD PTR [r9+588]
	mov DWORD PTR [r9+524], eax
	mov eax, DWORD PTR [r9+592]
	mov DWORD PTR [r9+528], eax
	mov eax, DWORD PTR [r9+596]
	mov DWORD PTR [r9+532], eax
	mov eax, DWORD PTR [r9+600]
	mov DWORD PTR [r9+536], eax
	mov eax, DWORD PTR [r9+604]
	mov DWORD PTR [r9+540], eax
	mov eax, DWORD PTR [r9+608]
	mov DWORD PTR [r9+544], eax
	mov eax, DWORD PTR [r9+612]
	mov DWORD PTR [r9+548], eax
	cmp rsi, rdx
22:
	jne 20b
	mov rbx, QWORD PTR [r9+1000]
	mov r12, QWORD PTR [r9+1008]
	mov r13, QWORD PTR [r9+1016]
	mov r14, QWORD PTR [r9+1024]
	mov r15, QWORD PTR [r9+1032]
	add rsp, 1064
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
	sub rsp, 1064
	test byte ptr [rsp], 0
	mov ecx, 1024
23:
	movdqu XMMWORD PTR [rsp+rcx*1+24], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1+8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-24], xmm0
	sub ecx, 64
	jne 23b
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 1064
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbx
	pop rbp
	ret
	.p2align 6

vg_seed_ecb_encrypt:
	push rbp
	mov rbp, rsp
	push rbx
	sub rsp, 1096
	test byte ptr [rsp], 0
	mov rcx, rsp
	add rcx, 8
	call {vg_seed_encrypt_blocks}
	add rsp, 1096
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
	sub rsp, 1112
	test byte ptr [rsp], 0
	mov ecx, 1088
20:
	movdqu XMMWORD PTR [rsp+rcx*1+8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-24], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-40], xmm0
	sub ecx, 64
	jne 20b
	add rsp, 1112
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbx
	pop rbp
	ret
	.p2align 6

vg_seed_ecb_decrypt:
	push rbp
	mov rbp, rsp
	push rbx
	sub rsp, 1096
	test byte ptr [rsp], 0
	mov rcx, rsp
	add rcx, 8
	call {vg_seed_decrypt_blocks}
	add rsp, 1096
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
	sub rsp, 1112
	test byte ptr [rsp], 0
	mov ecx, 1088
20:
	movdqu XMMWORD PTR [rsp+rcx*1+8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-24], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-40], xmm0
	sub ecx, 64
	jne 20b
	add rsp, 1112
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbx
	pop rbp
	ret
	.p2align 6
