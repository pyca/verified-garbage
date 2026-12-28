// The functions of `src/internal/vg_dsa_mulmod_3.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_mulmod_3:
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
	sub edx, 24
20:
	mov DWORD PTR [edx+256], eax
	add edx, 4
	cmp edx, edi
	jne 20b
	mov eax, 1
	mov DWORD PTR [edi+232], eax
	mov eax, 0
	mov edx, edi
	sub edx, 24
21:
	mov DWORD PTR [edx+312], eax
	add edx, 4
	cmp edx, edi
	jne 21b
	mov eax, 1
	mov DWORD PTR [edi+288], eax
	mov esi, 384
22:
	mov ecx, 0
	mov edx, edi
	sub edx, 24
23:
	mov eax, DWORD PTR [edx+312]
	add ecx, ecx
	adc eax, DWORD PTR [edx+312]
	mov DWORD PTR [edx+200], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 23b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+200], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
24:
	mov eax, DWORD PTR [edx+200]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+88]
	mov DWORD PTR [edx+144], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 24b
	mov eax, DWORD PTR [edi+200]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 24
25:
	mov eax, DWORD PTR [edx+144]
	xor eax, DWORD PTR [edx+200]
	and eax, ecx
	xor eax, DWORD PTR [edx+200]
	mov DWORD PTR [edx+312], eax
	add edx, 4
	cmp edx, edi
	jne 25b
	sub esi, 1
	cmp esi, 0
	jne 22b
	mov eax, 0
	mov edx, edi
	sub edx, 52
26:
	mov DWORD PTR [edx+228], eax
	add edx, 4
	cmp edx, edi
	jne 26b
	mov ebx, edi
27:
	mov eax, DWORD PTR [ebx+344]
	mov DWORD PTR [edi+120], eax
	mov eax, 0
	mov DWORD PTR [edi+124], eax
	mov ecx, edi
28:
	mov eax, DWORD PTR [edi+120]
	mov edx, DWORD PTR [ecx+288]
	mul edx
	add eax, DWORD PTR [ebx+176]
	adc edx, 0
	add eax, DWORD PTR [edi+124]
	adc edx, 0
	mov DWORD PTR [ebx+176], eax
	mov DWORD PTR [edi+124], edx
	mov eax, DWORD PTR [edi+120]
	mov edx, DWORD PTR [ecx+292]
	mul edx
	add eax, DWORD PTR [ebx+180]
	adc edx, 0
	add eax, DWORD PTR [edi+124]
	adc edx, 0
	mov DWORD PTR [ebx+180], eax
	mov DWORD PTR [edi+124], edx
	add ecx, 8
	add ebx, 8
	mov eax, edi
	add eax, 24
	cmp ecx, eax
	jne 28b
	sub ebx, 24
	mov eax, DWORD PTR [ebx+200]
	add eax, DWORD PTR [edi+124]
	mov DWORD PTR [ebx+200], eax
	mov eax, DWORD PTR [ebx+204]
	adc eax, 0
	mov DWORD PTR [ebx+204], eax
	mov eax, DWORD PTR [ebx+176]
	mov edx, DWORD PTR [edi]
	mul edx
	mov DWORD PTR [edi+120], eax
	mov eax, 0
	mov DWORD PTR [edi+124], eax
	mov ecx, edi
29:
	mov eax, DWORD PTR [edi+120]
	mov edx, DWORD PTR [ecx+64]
	mul edx
	add eax, DWORD PTR [ebx+176]
	adc edx, 0
	add eax, DWORD PTR [edi+124]
	adc edx, 0
	mov DWORD PTR [ebx+176], eax
	mov DWORD PTR [edi+124], edx
	mov eax, DWORD PTR [edi+120]
	mov edx, DWORD PTR [ecx+68]
	mul edx
	add eax, DWORD PTR [ebx+180]
	adc edx, 0
	add eax, DWORD PTR [edi+124]
	adc edx, 0
	mov DWORD PTR [ebx+180], eax
	mov DWORD PTR [edi+124], edx
	add ecx, 8
	add ebx, 8
	mov eax, edi
	add eax, 24
	cmp ecx, eax
	jne 29b
	sub ebx, 24
	mov eax, DWORD PTR [ebx+200]
	add eax, DWORD PTR [edi+124]
	mov DWORD PTR [ebx+200], eax
	mov eax, DWORD PTR [ebx+204]
	adc eax, 0
	mov DWORD PTR [ebx+204], eax
	add ebx, 4
	mov edx, edi
	add edx, 24
	cmp ebx, edx
	jne 27b
	mov ecx, 0
	mov edx, edi
	sub edx, 24
210:
	mov eax, DWORD PTR [edx+224]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+88]
	mov DWORD PTR [edx+144], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 210b
	mov eax, DWORD PTR [edi+224]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 24
211:
	mov eax, DWORD PTR [edx+144]
	xor eax, DWORD PTR [edx+224]
	and eax, ecx
	xor eax, DWORD PTR [edx+224]
	mov DWORD PTR [edx+480], eax
	add edx, 4
	cmp edx, edi
	jne 211b
	mov eax, 0
	mov edx, edi
	sub edx, 52
212:
	mov DWORD PTR [edx+228], eax
	add edx, 4
	cmp edx, edi
	jne 212b
	mov ebx, edi
213:
	mov eax, DWORD PTR [ebx+512]
	mov DWORD PTR [edi+120], eax
	mov eax, 0
	mov DWORD PTR [edi+124], eax
	mov ecx, edi
214:
	mov eax, DWORD PTR [edi+120]
	mov edx, DWORD PTR [ecx+456]
	mul edx
	add eax, DWORD PTR [ebx+176]
	adc edx, 0
	add eax, DWORD PTR [edi+124]
	adc edx, 0
	mov DWORD PTR [ebx+176], eax
	mov DWORD PTR [edi+124], edx
	mov eax, DWORD PTR [edi+120]
	mov edx, DWORD PTR [ecx+460]
	mul edx
	add eax, DWORD PTR [ebx+180]
	adc edx, 0
	add eax, DWORD PTR [edi+124]
	adc edx, 0
	mov DWORD PTR [ebx+180], eax
	mov DWORD PTR [edi+124], edx
	add ecx, 8
	add ebx, 8
	mov eax, edi
	add eax, 24
	cmp ecx, eax
	jne 214b
	sub ebx, 24
	mov eax, DWORD PTR [ebx+200]
	add eax, DWORD PTR [edi+124]
	mov DWORD PTR [ebx+200], eax
	mov eax, DWORD PTR [ebx+204]
	adc eax, 0
	mov DWORD PTR [ebx+204], eax
	mov eax, DWORD PTR [ebx+176]
	mov edx, DWORD PTR [edi]
	mul edx
	mov DWORD PTR [edi+120], eax
	mov eax, 0
	mov DWORD PTR [edi+124], eax
	mov ecx, edi
215:
	mov eax, DWORD PTR [edi+120]
	mov edx, DWORD PTR [ecx+64]
	mul edx
	add eax, DWORD PTR [ebx+176]
	adc edx, 0
	add eax, DWORD PTR [edi+124]
	adc edx, 0
	mov DWORD PTR [ebx+176], eax
	mov DWORD PTR [edi+124], edx
	mov eax, DWORD PTR [edi+120]
	mov edx, DWORD PTR [ecx+68]
	mul edx
	add eax, DWORD PTR [ebx+180]
	adc edx, 0
	add eax, DWORD PTR [edi+124]
	adc edx, 0
	mov DWORD PTR [ebx+180], eax
	mov DWORD PTR [edi+124], edx
	add ecx, 8
	add ebx, 8
	mov eax, edi
	add eax, 24
	cmp ecx, eax
	jne 215b
	sub ebx, 24
	mov eax, DWORD PTR [ebx+200]
	add eax, DWORD PTR [edi+124]
	mov DWORD PTR [ebx+200], eax
	mov eax, DWORD PTR [ebx+204]
	adc eax, 0
	mov DWORD PTR [ebx+204], eax
	add ebx, 4
	mov edx, edi
	add edx, 24
	cmp ebx, edx
	jne 213b
	mov ecx, 0
	mov edx, edi
	sub edx, 24
216:
	mov eax, DWORD PTR [edx+224]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+88]
	mov DWORD PTR [edx+144], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 216b
	mov eax, DWORD PTR [edi+224]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 24
217:
	mov eax, DWORD PTR [edx+144]
	xor eax, DWORD PTR [edx+224]
	and eax, ecx
	xor eax, DWORD PTR [edx+224]
	mov DWORD PTR [edx+424], eax
	add edx, 4
	cmp edx, edi
	jne 217b
	mov ebx, DWORD PTR [edi+8]
	mov esi, DWORD PTR [edi+12]
	mov ebp, DWORD PTR [edi+16]
	mov edi, DWORD PTR [edi+20]
	ret
	.p2align 6
