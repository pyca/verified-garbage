// The functions of `src/internal/vg_dsa_sign_start_20.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_sign_start_20:
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
20:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+84], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 20b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, 0
	mov edx, edi
	sub edx, 24
21:
	mov DWORD PTR [edx+480], eax
	add edx, 4
	cmp edx, edi
	jne 21b
	mov eax, 2
	mov DWORD PTR [edi+456], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
22:
	mov eax, DWORD PTR [edx+88]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+480]
	mov DWORD PTR [edx+424], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 22b
	mov esi, edi
	add esi, 14912
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
23:
	mov eax, DWORD PTR [edx+420]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 23b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
24:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+84], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 24b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
25:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+364], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 25b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
26:
	mov eax, DWORD PTR [edx+368]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+88]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 26b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
27:
	or ecx, DWORD PTR [edx+368]
	add edx, 4
	cmp edx, edi
	jne 27b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	ret
	.p2align 6
