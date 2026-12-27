// The functions of `src/internal/vg_aes_cfb128_decrypt_ssse3_core.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_cfb128_decrypt_ssse3_core:
	lea esp, [esp-1084]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+1088]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+1092]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+1096]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+1100]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+1104]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+1108]
	mov DWORD PTR [esp+24], eax
	mov eax, esp
	add eax, 32
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+1024], ebx
	mov DWORD PTR [eax+1028], esi
	mov DWORD PTR [eax+1032], edi
	mov DWORD PTR [eax+1036], ebp
	mov esi, DWORD PTR [esp+16]
	mov edi, DWORD PTR [esp+20]
	test edi, edi
	je 20f
21:
	mov ebx, 64
	cmp edi, 64
	jb 22f
	jmp 23f
22:
	mov ebx, edi
23:
	mov eax, DWORD PTR [esp+12]
	movdqu xmm0, XMMWORD PTR [eax]
	mov eax, esi
	mov edx, DWORD PTR [esp+28]
	mov ecx, ebx
24:
	movdqu XMMWORD PTR [edx], xmm0
	movdqu xmm0, XMMWORD PTR [eax]
	add eax, 16
	add edx, 16
	sub ecx, 1
	jne 24b
	mov eax, DWORD PTR [esp+12]
	movdqu XMMWORD PTR [eax], xmm0
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+28]
	mov edi, DWORD PTR [esp+24]
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+28]
	mov ecx, ebx
25:
	movdqu xmm0, XMMWORD PTR [esi]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [esi], xmm0
	add esi, 16
	add edx, 16
	sub ecx, 1
	jne 25b
	mov edi, DWORD PTR [esp+20]
	add edi, edi
	add edi, edi
	add edi, edi
	add edi, edi
	add edi, DWORD PTR [esp+16]
	sub edi, esi
	shr edi, 4
	test edi, edi
	jne 21b
20:
	mov eax, DWORD PTR [esp+28]
	mov ebx, DWORD PTR [eax+1024]
	mov esi, DWORD PTR [eax+1028]
	mov edi, DWORD PTR [eax+1032]
	mov ebp, DWORD PTR [eax+1036]
	lea esp, [esp+1084]
	ret
	.p2align 6
