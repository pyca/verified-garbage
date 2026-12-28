// The functions of `src/internal/vg_rsa_chain_adc_i.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_chain_adc_i:
20:
	cmp edx, 32
	jae 21f
	add edi, edi
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [ebx], eax
	sbb edi, edi
	add ebx, 4
	add ecx, 4
	sub edx, 4
	jmp 22f
21:
	add edi, edi
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [ebx+4]
	adc eax, DWORD PTR [ecx+4]
	mov DWORD PTR [ebx+4], eax
	mov eax, DWORD PTR [ebx+8]
	adc eax, DWORD PTR [ecx+8]
	mov DWORD PTR [ebx+8], eax
	mov eax, DWORD PTR [ebx+12]
	adc eax, DWORD PTR [ecx+12]
	mov DWORD PTR [ebx+12], eax
	mov eax, DWORD PTR [ebx+16]
	adc eax, DWORD PTR [ecx+16]
	mov DWORD PTR [ebx+16], eax
	mov eax, DWORD PTR [ebx+20]
	adc eax, DWORD PTR [ecx+20]
	mov DWORD PTR [ebx+20], eax
	mov eax, DWORD PTR [ebx+24]
	adc eax, DWORD PTR [ecx+24]
	mov DWORD PTR [ebx+24], eax
	mov eax, DWORD PTR [ebx+28]
	adc eax, DWORD PTR [ecx+28]
	mov DWORD PTR [ebx+28], eax
	sbb edi, edi
	add ebx, 32
	add ecx, 32
	sub edx, 32
22:
	cmp edx, 0
	jne 20b
	mov ecx, edi
	ret
	.p2align 6
