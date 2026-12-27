// The functions of `src/internal/vg_dsa_shape_p_256.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_shape_p_256:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 252
	mov edx, edi
	sub edx, 256
20:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+320], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 20b
	mov eax, 0
	mov edx, edi
	sub edx, 256
21:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 21b
	mov eax, -2147483648
	mov DWORD PTR [edi+4348], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
22:
	mov eax, DWORD PTR [edx+320]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+4480]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 22b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov eax, 0
	mov edx, edi
	sub edx, 256
23:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 23b
	mov eax, 1
	mov DWORD PTR [edi+4352], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
24:
	mov eax, DWORD PTR [edx+320]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+4480]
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
	sub edx, 256
25:
	mov DWORD PTR [edx+4480], eax
	add edx, 4
	cmp edx, edi
	jne 25b
	mov eax, -2147483648
	mov DWORD PTR [edi+4476], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
26:
	mov eax, DWORD PTR [edx+320]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+4480]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 26b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	ret
	.p2align 6
