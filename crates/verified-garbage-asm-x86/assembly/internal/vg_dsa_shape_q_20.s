// The functions of `src/internal/vg_dsa_shape_q_20.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_shape_q_20:
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
20:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 20b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov ebp, edi
21:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 21b
	mov eax, -2147483648
	mov DWORD PTR [edi+528], eax
	mov ecx, 0
	mov ebp, edi
22:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 22b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov ebp, edi
23:
	mov DWORD PTR [ebp+512], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 23b
	mov eax, 1
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov ebp, edi
24:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+512]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 24b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+44], edx
	mov edx, 0
	mov DWORD PTR [edi+48], edx
	mov edx, 0
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+64]
	and edx, DWORD PTR [edi+56]
	and edx, 1
	mov eax, 0
	sub eax, edx
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+44]
	mov ebx, DWORD PTR [edi+48]
	or ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+52]
	and ebx, DWORD PTR [edi+36]
	or eax, ebx
	mov ebx, DWORD PTR [edi+40]
	and ebx, DWORD PTR [edi+52]
	or eax, ebx
	and eax, DWORD PTR [edi+56]
	mov DWORD PTR [edi+8244], eax
	mov eax, DWORD PTR [edi+44]
	and eax, 20
	mov edx, DWORD PTR [edi+48]
	and edx, 28
	or edx, eax
	mov eax, DWORD PTR [edi+52]
	and eax, 32
	or edx, eax
	mov eax, DWORD PTR [edi+8236]
	cmp eax, edx
	sbb ebx, ebx
	xor eax, edx
	and eax, ebx
	xor edx, eax
	mov DWORD PTR [edi+8240], edx
	mov eax, DWORD PTR [edi+8244]
	cmp eax, 0
	ret
	.p2align 6
