// The functions of `src/internal/vg_gf448_r32_mul_a24.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_gf448_r32_mul_a24:
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [eax+4080], ebx
	mov DWORD PTR [eax+4084], esi
	mov DWORD PTR [eax+4088], edi
	mov DWORD PTR [eax+4092], ebp
	mov edi, eax
	mov esi, DWORD PTR [esp+12]
	add esi, edi
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+3584], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+3588], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+3592], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+3596], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [edi+3600], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [edi+3604], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [edi+3608], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [edi+3612], eax
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [edi+3616], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [edi+3620], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [edi+3624], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [edi+3628], eax
	mov eax, DWORD PTR [esi+48]
	mov DWORD PTR [edi+3632], eax
	mov eax, DWORD PTR [esi+52]
	mov DWORD PTR [edi+3636], eax
	mov esi, DWORD PTR [esp+8]
	add esi, edi
	mov ebx, 39081
	mov ecx, 0
	mov eax, DWORD PTR [edi+3584]
	mul ebx
	add eax, ecx
	adc edx, 0
	mov DWORD PTR [esi], eax
	mov ecx, edx
	mov eax, DWORD PTR [edi+3588]
	mul ebx
	add eax, ecx
	adc edx, 0
	mov DWORD PTR [esi+4], eax
	mov ecx, edx
	mov eax, DWORD PTR [edi+3592]
	mul ebx
	add eax, ecx
	adc edx, 0
	mov DWORD PTR [esi+8], eax
	mov ecx, edx
	mov eax, DWORD PTR [edi+3596]
	mul ebx
	add eax, ecx
	adc edx, 0
	mov DWORD PTR [esi+12], eax
	mov ecx, edx
	mov eax, DWORD PTR [edi+3600]
	mul ebx
	add eax, ecx
	adc edx, 0
	mov DWORD PTR [esi+16], eax
	mov ecx, edx
	mov eax, DWORD PTR [edi+3604]
	mul ebx
	add eax, ecx
	adc edx, 0
	mov DWORD PTR [esi+20], eax
	mov ecx, edx
	mov eax, DWORD PTR [edi+3608]
	mul ebx
	add eax, ecx
	adc edx, 0
	mov DWORD PTR [esi+24], eax
	mov ecx, edx
	mov eax, DWORD PTR [edi+3612]
	mul ebx
	add eax, ecx
	adc edx, 0
	mov DWORD PTR [esi+28], eax
	mov ecx, edx
	mov eax, DWORD PTR [edi+3616]
	mul ebx
	add eax, ecx
	adc edx, 0
	mov DWORD PTR [esi+32], eax
	mov ecx, edx
	mov eax, DWORD PTR [edi+3620]
	mul ebx
	add eax, ecx
	adc edx, 0
	mov DWORD PTR [esi+36], eax
	mov ecx, edx
	mov eax, DWORD PTR [edi+3624]
	mul ebx
	add eax, ecx
	adc edx, 0
	mov DWORD PTR [esi+40], eax
	mov ecx, edx
	mov eax, DWORD PTR [edi+3628]
	mul ebx
	add eax, ecx
	adc edx, 0
	mov DWORD PTR [esi+44], eax
	mov ecx, edx
	mov eax, DWORD PTR [edi+3632]
	mul ebx
	add eax, ecx
	adc edx, 0
	mov DWORD PTR [esi+48], eax
	mov ecx, edx
	mov eax, DWORD PTR [edi+3636]
	mul ebx
	add eax, ecx
	adc edx, 0
	mov DWORD PTR [esi+52], eax
	mov ecx, edx
	test ecx, ecx
	mov eax, DWORD PTR [esi]
	adc eax, ecx
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	adc eax, 0
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	adc eax, 0
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	adc eax, 0
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+16]
	adc eax, 0
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	adc eax, 0
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	adc eax, 0
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	adc eax, ecx
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+32]
	adc eax, 0
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [esi+36]
	adc eax, 0
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [esi+40]
	adc eax, 0
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [esi+44]
	adc eax, 0
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [esi+48]
	adc eax, 0
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+52]
	adc eax, 0
	mov DWORD PTR [esi+52], eax
	sbb ecx, ecx
	and ecx, 1
	mov eax, DWORD PTR [esi]
	adc eax, ecx
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	adc eax, 0
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	adc eax, 0
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	adc eax, 0
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+16]
	adc eax, 0
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	adc eax, 0
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	adc eax, 0
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	adc eax, ecx
	mov DWORD PTR [esi+28], eax
	mov ebx, DWORD PTR [edi+4080]
	mov esi, DWORD PTR [edi+4084]
	mov ebp, DWORD PTR [edi+4092]
	mov edi, DWORD PTR [edi+4088]
	ret
	.p2align 6
