// The functions of `src/internal/vg_rsa_chain_adc_s.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_chain_adc_s:
	mov DWORD PTR [edi], eax
20:
	cmp edx, 32
	jae 21f
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	sbb eax, eax
	add ebx, 4
	add ecx, 4
	add edi, 4
	sub edx, 4
	jmp 22f
21:
	mov eax, DWORD PTR [edi]
	add eax, eax
	mov eax, DWORD PTR [ebx]
	adc eax, DWORD PTR [ecx]
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [ebx+4]
	adc eax, DWORD PTR [ecx+4]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [ebx+8]
	adc eax, DWORD PTR [ecx+8]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [ebx+12]
	adc eax, DWORD PTR [ecx+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [ebx+16]
	adc eax, DWORD PTR [ecx+16]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [ebx+20]
	adc eax, DWORD PTR [ecx+20]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [ebx+24]
	adc eax, DWORD PTR [ecx+24]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [ebx+28]
	adc eax, DWORD PTR [ecx+28]
	mov DWORD PTR [edi+28], eax
	sbb eax, eax
	add ebx, 32
	add ecx, 32
	add edi, 32
	sub edx, 32
22:
	cmp edx, 0
	jne 23f
	jmp 24f
23:
	mov DWORD PTR [edi], eax
24:
	jne 20b
	mov ecx, eax
	ret
	.p2align 6
