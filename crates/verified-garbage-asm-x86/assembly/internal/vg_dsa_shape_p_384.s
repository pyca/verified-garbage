// The functions of `src/internal/vg_dsa_shape_p_384.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_shape_p_384:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 380
	mov edx, edi
	sub edx, 384
20:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+448], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 20b
	mov eax, 0
	mov edx, edi
	sub edx, 384
21:
	mov DWORD PTR [edx+6656], eax
	add edx, 4
	cmp edx, edi
	jne 21b
	mov eax, -2147483648
	mov DWORD PTR [edi+6396], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 384
22:
	mov eax, DWORD PTR [edx+448]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+6656]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 22b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov edx, edi
	sub edx, 384
23:
	mov DWORD PTR [edx+6656], eax
	add edx, 4
	cmp edx, edi
	jne 23b
	mov eax, 1
	mov DWORD PTR [edi+6400], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 384
24:
	mov eax, DWORD PTR [edx+448]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+6656]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 24b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+32], edx
	mov eax, 0
	mov edx, edi
	sub edx, 384
25:
	mov DWORD PTR [edx+6656], eax
	add edx, 4
	cmp edx, edi
	jne 25b
	mov eax, -2147483648
	mov DWORD PTR [edi+6524], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 384
26:
	mov eax, DWORD PTR [edx+448]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+6656]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 26b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov edx, edi
	sub edx, 384
27:
	mov DWORD PTR [edx+6656], eax
	add edx, 4
	cmp edx, edi
	jne 27b
	mov eax, 1
	mov DWORD PTR [edi+6528], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 384
28:
	mov eax, DWORD PTR [edx+448]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+6656]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 28b
	mov eax, ecx
	and eax, ebx
	mov edx, eax
	mov DWORD PTR [edi+36], edx
	mov eax, 0
	mov edx, edi
	sub edx, 384
29:
	mov DWORD PTR [edx+6656], eax
	add edx, 4
	cmp edx, edi
	jne 29b
	mov eax, -2147483648
	mov DWORD PTR [edi+6652], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 384
210:
	mov eax, DWORD PTR [edx+448]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+6656]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 210b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	ret
	.p2align 6
