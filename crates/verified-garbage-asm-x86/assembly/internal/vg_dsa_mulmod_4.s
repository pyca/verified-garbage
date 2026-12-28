// The functions of `src/internal/vg_dsa_mulmod_4.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_mulmod_4:
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [eax+8], ebx
	mov DWORD PTR [eax+12], esi
	mov DWORD PTR [eax+16], ebp
	mov DWORD PTR [eax+20], edi
	mov edi, eax
	mov ebx, DWORD PTR [edi+64]
	mov ecx, ebx
	mov eax, ebx
	mul ecx
	mov edx, 2
	sub edx, eax
	mov eax, ecx
	mul edx
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov edx, 2
	sub edx, eax
	mov eax, ecx
	mul edx
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov edx, 2
	sub edx, eax
	mov eax, ecx
	mul edx
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov edx, 2
	sub edx, eax
	mov eax, ecx
	mul edx
	mov ecx, eax
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi], eax
	mov eax, 0
	mov edx, edi
	sub edx, 32
20:
	mov DWORD PTR [edx+312], eax
	add edx, 4
	cmp edx, edi
	jne 20b
	mov eax, 1
	mov DWORD PTR [edi+280], eax
	mov eax, 0
	mov edx, edi
	sub edx, 32
21:
	mov DWORD PTR [edx+384], eax
	add edx, 4
	cmp edx, edi
	jne 21b
	mov eax, 1
	mov DWORD PTR [edi+352], eax
	mov esi, 512
22:
	mov ecx, 0
	mov edx, edi
	sub edx, 32
23:
	mov eax, DWORD PTR [edx+384]
	add ecx, ecx
	adc eax, DWORD PTR [edx+384]
	mov DWORD PTR [edx+240], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 23b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+240], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
24:
	mov eax, DWORD PTR [edx+240]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+96]
	mov DWORD PTR [edx+168], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 24b
	mov eax, DWORD PTR [edi+240]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 32
25:
	mov eax, DWORD PTR [edx+168]
	xor eax, DWORD PTR [edx+240]
	and eax, ecx
	xor eax, DWORD PTR [edx+240]
	mov DWORD PTR [edx+384], eax
	add edx, 4
	cmp edx, edi
	jne 25b
	sub esi, 1
	cmp esi, 0
	jne 22b
	mov eax, 0
	mov edx, edi
	sub edx, 68
26:
	mov DWORD PTR [edx+276], eax
	add edx, 4
	cmp edx, edi
	jne 26b
	mov ebx, edi
27:
	mov eax, DWORD PTR [ebx+424]
	mov DWORD PTR [edi+136], eax
	mov eax, 0
	mov DWORD PTR [edi+140], eax
	mov ecx, edi
28:
	mov eax, DWORD PTR [edi+136]
	mov edx, DWORD PTR [ecx+352]
	mul edx
	add eax, DWORD PTR [ebx+208]
	adc edx, 0
	add eax, DWORD PTR [edi+140]
	adc edx, 0
	mov DWORD PTR [ebx+208], eax
	mov DWORD PTR [edi+140], edx
	mov eax, DWORD PTR [edi+136]
	mov edx, DWORD PTR [ecx+356]
	mul edx
	add eax, DWORD PTR [ebx+212]
	adc edx, 0
	add eax, DWORD PTR [edi+140]
	adc edx, 0
	mov DWORD PTR [ebx+212], eax
	mov DWORD PTR [edi+140], edx
	add ecx, 8
	add ebx, 8
	mov eax, edi
	add eax, 32
	cmp ecx, eax
	jne 28b
	sub ebx, 32
	mov eax, DWORD PTR [ebx+240]
	add eax, DWORD PTR [edi+140]
	mov DWORD PTR [ebx+240], eax
	mov eax, DWORD PTR [ebx+244]
	adc eax, 0
	mov DWORD PTR [ebx+244], eax
	mov eax, DWORD PTR [ebx+208]
	mov edx, DWORD PTR [edi]
	mul edx
	mov DWORD PTR [edi+136], eax
	mov eax, 0
	mov DWORD PTR [edi+140], eax
	mov ecx, edi
29:
	mov eax, DWORD PTR [edi+136]
	mov edx, DWORD PTR [ecx+64]
	mul edx
	add eax, DWORD PTR [ebx+208]
	adc edx, 0
	add eax, DWORD PTR [edi+140]
	adc edx, 0
	mov DWORD PTR [ebx+208], eax
	mov DWORD PTR [edi+140], edx
	mov eax, DWORD PTR [edi+136]
	mov edx, DWORD PTR [ecx+68]
	mul edx
	add eax, DWORD PTR [ebx+212]
	adc edx, 0
	add eax, DWORD PTR [edi+140]
	adc edx, 0
	mov DWORD PTR [ebx+212], eax
	mov DWORD PTR [edi+140], edx
	add ecx, 8
	add ebx, 8
	mov eax, edi
	add eax, 32
	cmp ecx, eax
	jne 29b
	sub ebx, 32
	mov eax, DWORD PTR [ebx+240]
	add eax, DWORD PTR [edi+140]
	mov DWORD PTR [ebx+240], eax
	mov eax, DWORD PTR [ebx+244]
	adc eax, 0
	mov DWORD PTR [ebx+244], eax
	add ebx, 4
	mov edx, edi
	add edx, 32
	cmp ebx, edx
	jne 27b
	mov ecx, 0
	mov edx, edi
	sub edx, 32
210:
	mov eax, DWORD PTR [edx+272]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+96]
	mov DWORD PTR [edx+168], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 210b
	mov eax, DWORD PTR [edi+272]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 32
211:
	mov eax, DWORD PTR [edx+168]
	xor eax, DWORD PTR [edx+272]
	and eax, ecx
	xor eax, DWORD PTR [edx+272]
	mov DWORD PTR [edx+600], eax
	add edx, 4
	cmp edx, edi
	jne 211b
	mov eax, 0
	mov edx, edi
	sub edx, 68
212:
	mov DWORD PTR [edx+276], eax
	add edx, 4
	cmp edx, edi
	jne 212b
	mov ebx, edi
213:
	mov eax, DWORD PTR [ebx+640]
	mov DWORD PTR [edi+136], eax
	mov eax, 0
	mov DWORD PTR [edi+140], eax
	mov ecx, edi
214:
	mov eax, DWORD PTR [edi+136]
	mov edx, DWORD PTR [ecx+568]
	mul edx
	add eax, DWORD PTR [ebx+208]
	adc edx, 0
	add eax, DWORD PTR [edi+140]
	adc edx, 0
	mov DWORD PTR [ebx+208], eax
	mov DWORD PTR [edi+140], edx
	mov eax, DWORD PTR [edi+136]
	mov edx, DWORD PTR [ecx+572]
	mul edx
	add eax, DWORD PTR [ebx+212]
	adc edx, 0
	add eax, DWORD PTR [edi+140]
	adc edx, 0
	mov DWORD PTR [ebx+212], eax
	mov DWORD PTR [edi+140], edx
	add ecx, 8
	add ebx, 8
	mov eax, edi
	add eax, 32
	cmp ecx, eax
	jne 214b
	sub ebx, 32
	mov eax, DWORD PTR [ebx+240]
	add eax, DWORD PTR [edi+140]
	mov DWORD PTR [ebx+240], eax
	mov eax, DWORD PTR [ebx+244]
	adc eax, 0
	mov DWORD PTR [ebx+244], eax
	mov eax, DWORD PTR [ebx+208]
	mov edx, DWORD PTR [edi]
	mul edx
	mov DWORD PTR [edi+136], eax
	mov eax, 0
	mov DWORD PTR [edi+140], eax
	mov ecx, edi
215:
	mov eax, DWORD PTR [edi+136]
	mov edx, DWORD PTR [ecx+64]
	mul edx
	add eax, DWORD PTR [ebx+208]
	adc edx, 0
	add eax, DWORD PTR [edi+140]
	adc edx, 0
	mov DWORD PTR [ebx+208], eax
	mov DWORD PTR [edi+140], edx
	mov eax, DWORD PTR [edi+136]
	mov edx, DWORD PTR [ecx+68]
	mul edx
	add eax, DWORD PTR [ebx+212]
	adc edx, 0
	add eax, DWORD PTR [edi+140]
	adc edx, 0
	mov DWORD PTR [ebx+212], eax
	mov DWORD PTR [edi+140], edx
	add ecx, 8
	add ebx, 8
	mov eax, edi
	add eax, 32
	cmp ecx, eax
	jne 215b
	sub ebx, 32
	mov eax, DWORD PTR [ebx+240]
	add eax, DWORD PTR [edi+140]
	mov DWORD PTR [ebx+240], eax
	mov eax, DWORD PTR [ebx+244]
	adc eax, 0
	mov DWORD PTR [ebx+244], eax
	add ebx, 4
	mov edx, edi
	add edx, 32
	cmp ebx, edx
	jne 213b
	mov ecx, 0
	mov edx, edi
	sub edx, 32
216:
	mov eax, DWORD PTR [edx+272]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+96]
	mov DWORD PTR [edx+168], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 216b
	mov eax, DWORD PTR [edi+272]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 32
217:
	mov eax, DWORD PTR [edx+168]
	xor eax, DWORD PTR [edx+272]
	and eax, ecx
	xor eax, DWORD PTR [edx+272]
	mov DWORD PTR [edx+528], eax
	add edx, 4
	cmp edx, edi
	jne 217b
	mov ebx, DWORD PTR [edi+8]
	mov esi, DWORD PTR [edi+12]
	mov ebp, DWORD PTR [edi+16]
	mov edi, DWORD PTR [edi+20]
	ret
	.p2align 6
