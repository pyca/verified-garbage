// The functions of `src/internal/vg_slhdsa_sha2_thash4_n16_s136.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_thash4_n16_s136:
	push ebx
	push esi
	push edi
	push ebp
	mov esi, DWORD PTR [esp+20]
	mov ebp, DWORD PTR [esp+28]
20:
	mov ecx, ebp
	add ecx, 46
	shr ecx, 6
	imul ecx, ecx, 4
	mov edx, ebx
	pxor xmm0, xmm0
21:
	movdqu XMMWORD PTR [edx], xmm0
	add edx, 16
	sub ecx, 1
	jne 21b
	movdqu xmm1, XMMWORD PTR [ebx+1600]
	movdqu XMMWORD PTR [ebx+640], xmm1
	movdqu xmm1, XMMWORD PTR [ebx+1616]
	movdqu XMMWORD PTR [ebx+656], xmm1
	movzx eax, BYTE PTR [esi+19]
	mov BYTE PTR [ebx], al
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+1], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+5], eax
	movzx eax, BYTE PTR [esi+35]
	mov BYTE PTR [ebx+9], al
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [ebx+10], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [ebx+14], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [ebx+18], eax
	mov ecx, ebp
	sub ecx, 48
	shr ecx, 4
	mov edi, esi
	add edi, 48
	mov edx, ebx
	add edx, 22
22:
	movdqu xmm1, XMMWORD PTR [edi]
	movdqu XMMWORD PTR [edx], xmm1
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 22b
	mov eax, 128
	mov BYTE PTR [edx], al
	mov eax, ebp
	add eax, 38
	imul eax, eax, 8
	bswap eax
	mov ecx, ebp
	add ecx, 46
	shr ecx, 6
	imul ecx, ecx, 64
	add ecx, ebx
	sub ecx, 4
	mov DWORD PTR [ecx], eax
	mov eax, ebx
	add eax, 640
	mov ecx, ebx
	mov edx, ebp
	add edx, 46
	shr edx, 6
	mov edi, ebx
	add edi, 672
	push edi
	push edx
	push ecx
	push eax
	mov eax, DWORD PTR [esp+168]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebx+640]
	bswap eax
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [ebx+644]
	bswap eax
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [ebx+648]
	bswap eax
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [ebx+652]
	bswap eax
	mov DWORD PTR [esi+60], eax
	add esi, DWORD PTR [esp+24]
	mov eax, DWORD PTR [esp+24]
	imul eax, eax, 4
	add eax, DWORD PTR [esp+20]
	cmp esi, eax
	jne 20b
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
