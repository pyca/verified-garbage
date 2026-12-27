// The functions of `src/internal/vg_blake2b_update_scratch.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blake2b_update_scratch:
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [eax+512], ebx
	mov DWORD PTR [eax+516], esi
	mov DWORD PTR [eax+520], edi
	mov DWORD PTR [eax+524], ebp
	mov ebx, eax
	mov esi, DWORD PTR [esp+16]
	mov edi, DWORD PTR [esp+20]
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [ebx+528], eax
	mov ecx, DWORD PTR [esp+12]
	mov DWORD PTR [ebx+532], ecx
	or ecx, eax
	je 20f
	sub eax, 1
	and eax, 127
	add eax, 1
	jmp 21f
20:
	mov eax, 0
21:
	test edi, edi
	je 22f
	test eax, eax
	je 23f
	mov ecx, 128
	sub ecx, eax
	cmp edi, ecx
	jb 24f
	jmp 25f
24:
	mov ecx, edi
25:
	sub edi, ecx
	mov edx, DWORD PTR [esp+4]
	add edx, eax
	mov eax, DWORD PTR [ebx+528]
	add eax, ecx
	mov DWORD PTR [ebx+528], eax
	mov eax, DWORD PTR [ebx+532]
	adc eax, 0
	mov DWORD PTR [ebx+532], eax
	test ecx, ecx
	je 26f
27:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edx+64], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 27b
26:
	test edi, edi
	je 28f
	mov DWORD PTR [ebx+536], esi
	mov DWORD PTR [ebx+540], edi
	mov esi, DWORD PTR [esp+4]
	add esi, 64
	mov edi, 1
	mov ecx, DWORD PTR [ebx+528]
	mov edx, DWORD PTR [ebx+532]
	mov eax, 0
	push ebx
	push eax
	push edx
	push ecx
	push edi
	push esi
	push ebx
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esp], eax
	call {vg_blake2b_compress}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [ebx+536]
	mov edi, DWORD PTR [ebx+540]
28:
23:
	test edi, edi
	je 29f
	mov eax, edi
	sub eax, 1
	mov ecx, eax
	and ecx, 127
	sub eax, ecx
	je 210f
	mov DWORD PTR [ebx+540], edi
	mov DWORD PTR [ebx+544], eax
	mov edi, eax
	shr edi, 7
	mov ecx, DWORD PTR [ebx+528]
	add ecx, 128
	mov edx, DWORD PTR [ebx+532]
	adc edx, 0
	mov eax, 0
	push ebx
	push eax
	push edx
	push ecx
	push edi
	push esi
	push ebx
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esp], eax
	call {vg_blake2b_compress}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebx+544]
	add esi, eax
	mov edi, DWORD PTR [ebx+540]
	sub edi, eax
210:
	mov ecx, edi
	mov edx, DWORD PTR [esp+4]
211:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edx+64], al
	add esi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
29:
22:
	mov eax, ebx
	mov ebx, DWORD PTR [eax+512]
	mov esi, DWORD PTR [eax+516]
	mov edi, DWORD PTR [eax+520]
	mov ebp, DWORD PTR [eax+524]
	ret
	.p2align 6
