// The functions of `src/internal/vg_pbkdf2_hmac_sha256_scratch_shani.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_pbkdf2_hmac_sha256_scratch_shani:
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+832], ebx
	mov DWORD PTR [eax+836], esi
	mov DWORD PTR [eax+840], edi
	mov DWORD PTR [eax+844], ebp
	mov ebx, eax
	mov ecx, DWORD PTR [esp+8]
	cmp ecx, 65
	jae 20f
	mov edx, DWORD PTR [esp+4]
	jmp 21f
20:
	mov edi, ebx
	add edi, 1136
	push edi
	call {vg_sha256_init_core}
	pop eax
	mov eax, 0
	mov esi, 0
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+4]
	push ebx
	push ecx
	push edx
	push eax
	push esi
	push edi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+8]
	mov ecx, 0
	mov edx, ebx
	add edx, 1296
	push ebx
	push edx
	push ecx
	push eax
	push edi
	call {vg_sha256_finalize_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, ebx
	add edx, 1296
	mov ecx, 32
21:
	mov edi, ebx
	add edi, 848
	mov esi, ebx
	add esi, 944
	push ebx
	push ecx
	push edx
	push esi
	push edi
	call {vg_hmac_sha256_init_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, 0
22:
	mov eax, ebx
	add eax, ecx
	movzx edx, BYTE PTR [eax+848]
	mov eax, ebx
	add eax, ecx
	mov BYTE PTR [eax+1040], dl
	add ecx, 1
	cmp ecx, 96
	jne 22b
	mov edi, ebx
	add edi, 1040
	mov eax, 0
	mov esi, 64
	mov ecx, DWORD PTR [esp+16]
	mov edx, DWORD PTR [esp+12]
	push ebx
	push ecx
	push edx
	push eax
	push esi
	push edi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1
	bswap eax
	mov DWORD PTR [ebx+1328], eax
	mov eax, 0
	mov DWORD PTR [ebx+1332], eax
	mov ecx, DWORD PTR [esp+28]
	test ecx, ecx
	je 23f
24:
	mov ecx, 0
25:
	mov eax, ebx
	add eax, ecx
	movzx edx, BYTE PTR [eax+1040]
	mov eax, ebx
	add eax, ecx
	mov BYTE PTR [eax+1136], dl
	add ecx, 1
	cmp ecx, 96
	jne 25b
	mov edi, ebx
	add edi, 1136
	mov esi, DWORD PTR [esp+16]
	add esi, 64
	mov eax, 0
	mov ecx, 4
	mov edx, ebx
	add edx, 1328
	push ebx
	push ecx
	push edx
	push eax
	push esi
	push edi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, ebx
	add edx, 1136
	mov esi, ebx
	add esi, 944
	mov eax, DWORD PTR [esp+16]
	add eax, 68
	mov ecx, 0
	mov edi, ebx
	add edi, 1232
	push ebx
	push edi
	push ecx
	push eax
	push esi
	push edx
	call {vg_hmac_sha256_finalize_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, 0
26:
	mov eax, ebx
	add eax, ecx
	movzx edx, BYTE PTR [eax+1232]
	mov eax, ebx
	add eax, ecx
	mov BYTE PTR [eax+1264], dl
	add ecx, 1
	cmp ecx, 32
	jne 26b
	mov esi, ebx
	add esi, 848
	mov eax, ebx
	add eax, 1232
	mov ecx, DWORD PTR [esp+20]
	sub ecx, 1
	mov edx, ebx
	add edx, 1264
	push ebx
	push edx
	push ecx
	push eax
	push esi
	call {vg_pbkdf2_hmac_sha256_iterate_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebx+1332]
	mov ecx, DWORD PTR [esp+28]
	sub ecx, eax
	cmp ecx, 32
	jb 27f
	mov ecx, 32
27:
	mov esi, ecx
	mov edi, DWORD PTR [esp+24]
	add edi, eax
	mov ecx, 0
28:
	mov eax, ebx
	add eax, ecx
	movzx edx, BYTE PTR [eax+1264]
	mov eax, edi
	add eax, ecx
	mov BYTE PTR [eax], dl
	add ecx, 1
	cmp ecx, esi
	jne 28b
	mov ecx, DWORD PTR [ebx+1332]
	add ecx, esi
	mov DWORD PTR [ebx+1332], ecx
	mov eax, DWORD PTR [ebx+1328]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [ebx+1328], eax
	mov eax, DWORD PTR [esp+28]
	cmp ecx, eax
	jne 24b
23:
	mov eax, ebx
	mov ebx, DWORD PTR [eax+832]
	mov esi, DWORD PTR [eax+836]
	mov edi, DWORD PTR [eax+840]
	mov ebp, DWORD PTR [eax+844]
	ret
	.p2align 6
