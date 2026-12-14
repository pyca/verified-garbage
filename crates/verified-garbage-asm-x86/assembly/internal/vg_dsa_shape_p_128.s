// The functions of `src/internal/vg_dsa_shape_p_128.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_shape_p_128:
	mov esi, DWORD PTR [edi+8192]
	mov ebx, esi
	add ebx, 124
	mov ebp, edi
20:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 20b
	mov eax, 0
	mov ebp, edi
21:
	mov DWORD PTR [ebp+2176], eax
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 21b
	mov eax, -2147483648
	mov DWORD PTR [edi+2300], eax
	mov ecx, 0
	mov ebp, edi
22:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+2176]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 128
	cmp ebp, edx
	jne 22b
	mov eax, ecx
	xor eax, -1
	mov ebx, eax
	mov edx, ebx
	mov DWORD PTR [edi+32], edx
	mov edx, 0
	mov DWORD PTR [edi+36], edx
	mov edx, 0
	mov DWORD PTR [edi+40], edx
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+56], eax
	ret
	.p2align 6
