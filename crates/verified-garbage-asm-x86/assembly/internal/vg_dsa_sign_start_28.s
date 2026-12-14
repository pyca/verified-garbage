// The functions of `src/internal/vg_dsa_sign_start_28.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_sign_start_28:
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
20:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 20b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov eax, 0
	mov ebp, edi
21:
	mov DWORD PTR [ebp+568], eax
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 21b
	mov eax, 2
	mov DWORD PTR [edi+568], eax
	mov ecx, 0
	mov ebp, edi
22:
	mov eax, DWORD PTR [ebp+64]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+568]
	mov DWORD PTR [ebp+496], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 22b
	mov esi, edi
	add esi, 14912
	mov ecx, -1
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
23:
	mov eax, DWORD PTR [ebp+496]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 23b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
24:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 24b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 24
	mov ebp, edi
25:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+424], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 28
	cmp ebp, edx
	jne 25b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov ecx, 0
	mov ebp, edi
26:
	mov eax, DWORD PTR [ebp+424]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
	jne 26b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov ebp, edi
27:
	or ecx, DWORD PTR [ebp+424]
	add ebp, 4
	mov edx, edi
	add edx, 32
	cmp ebp, edx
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
