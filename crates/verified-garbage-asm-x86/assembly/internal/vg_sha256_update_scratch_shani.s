// The functions of `src/internal/vg_sha256_update_scratch_shani.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha256_update_scratch_shani:
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [eax+112], ebx
	mov DWORD PTR [eax+116], esi
	mov DWORD PTR [eax+120], edi
	mov DWORD PTR [eax+124], ebp
	mov ebx, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+16]
	mov esi, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+8]
	and edi, 63
20:
	test edi, edi
	je 21f
	mov eax, 64
	sub eax, edi
	cmp esi, eax
	jb 23f
	jmp 24f
23:
	mov eax, esi
24:
	sub esi, eax
	add edi, ebx
	test eax, eax
	je 25f
26:
	movzx ecx, BYTE PTR [edx]
	mov BYTE PTR [edi+32], cl
	add edx, 1
	add edi, 1
	sub eax, 1
	jne 26b
25:
	sub edi, ebx
	mov ecx, 0
	cmp edi, 64
	je 27f
	jmp 28f
27:
	mov eax, ebx
	add eax, 32
	mov edi, 0
	mov ecx, 1
28:
	jmp 22f
21:
	cmp esi, 64
	jae 29f
	mov eax, 64
	sub eax, edi
	cmp esi, eax
	jb 211f
	jmp 212f
211:
	mov eax, esi
212:
	sub esi, eax
	add edi, ebx
	test eax, eax
	je 213f
214:
	movzx ecx, BYTE PTR [edx]
	mov BYTE PTR [edi+32], cl
	add edx, 1
	add edi, 1
	sub eax, 1
	jne 214b
213:
	sub edi, ebx
	mov ecx, 0
	cmp edi, 64
	je 215f
	jmp 216f
215:
	mov eax, ebx
	add eax, 32
	mov edi, 0
	mov ecx, 1
216:
	jmp 210f
29:
	mov eax, edx
	mov ecx, esi
	and ecx, 63
	mov edi, esi
	sub edi, ecx
	add edx, edi
	mov esi, ecx
	mov ecx, edi
	shr ecx, 6
	mov edi, 0
210:
22:
	test ecx, ecx
	jne 217f
	jmp 218f
217:
	mov edi, edx
	mov edx, DWORD PTR [esp+24]
	push edx
	push ecx
	push eax
	push ebx
	call {vg_sha256_compress_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, edi
	mov edi, 0
	mov ecx, 1
	test ecx, ecx
218:
	jne 20b
	mov eax, DWORD PTR [esp+24]
	mov ebx, DWORD PTR [eax+112]
	mov esi, DWORD PTR [eax+116]
	mov edi, DWORD PTR [eax+120]
	mov ebp, DWORD PTR [eax+124]
	ret
	.p2align 6
