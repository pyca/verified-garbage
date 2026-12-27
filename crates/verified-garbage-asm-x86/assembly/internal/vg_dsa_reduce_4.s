// The functions of `src/internal/vg_dsa_reduce_4.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_reduce_4:
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [eax+8], ebx
	mov DWORD PTR [eax+12], esi
	mov DWORD PTR [eax+16], ebp
	mov DWORD PTR [eax+20], edi
	mov edi, eax
	mov eax, DWORD PTR [esp+16]
	mov ecx, DWORD PTR [esp+12]
	mov DWORD PTR [edi+24], eax
	mov DWORD PTR [edi+28], ecx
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
	mov esi, DWORD PTR [edi+28]
	mov eax, 0
	mov edx, edi
	sub edx, 32
21:
	mov DWORD PTR [edx+528], eax
	add edx, 4
	cmp edx, edi
	jne 21b
	mov eax, 0
	mov edx, edi
	sub edx, 32
22:
	mov DWORD PTR [edx+600], eax
	add edx, 4
	cmp edx, edi
	jne 22b
	mov ebx, DWORD PTR [edi+24]
	add ebx, esi
	cmp esi, ebx
	je 23f
24:
	movzx eax, BYTE PTR [esi]
	mov DWORD PTR [edi+568], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
25:
	mov eax, DWORD PTR [edx+528]
	add ecx, ecx
	adc eax, DWORD PTR [edx+528]
	mov DWORD PTR [edx+240], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 25b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+240], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
26:
	mov eax, DWORD PTR [edx+240]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+96]
	mov DWORD PTR [edx+168], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 26b
	mov eax, DWORD PTR [edi+240]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 32
27:
	mov eax, DWORD PTR [edx+168]
	xor eax, DWORD PTR [edx+240]
	and eax, ecx
	xor eax, DWORD PTR [edx+240]
	mov DWORD PTR [edx+528], eax
	add edx, 4
	cmp edx, edi
	jne 27b
	mov ecx, 0
	mov edx, edi
	sub edx, 32
28:
	mov eax, DWORD PTR [edx+528]
	add ecx, ecx
	adc eax, DWORD PTR [edx+528]
	mov DWORD PTR [edx+240], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 28b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+240], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
29:
	mov eax, DWORD PTR [edx+240]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+96]
	mov DWORD PTR [edx+168], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 29b
	mov eax, DWORD PTR [edi+240]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 32
210:
	mov eax, DWORD PTR [edx+168]
	xor eax, DWORD PTR [edx+240]
	and eax, ecx
	xor eax, DWORD PTR [edx+240]
	mov DWORD PTR [edx+528], eax
	add edx, 4
	cmp edx, edi
	jne 210b
	mov ecx, 0
	mov edx, edi
	sub edx, 32
211:
	mov eax, DWORD PTR [edx+528]
	add ecx, ecx
	adc eax, DWORD PTR [edx+528]
	mov DWORD PTR [edx+240], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 211b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+240], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
212:
	mov eax, DWORD PTR [edx+240]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+96]
	mov DWORD PTR [edx+168], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 212b
	mov eax, DWORD PTR [edi+240]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 32
213:
	mov eax, DWORD PTR [edx+168]
	xor eax, DWORD PTR [edx+240]
	and eax, ecx
	xor eax, DWORD PTR [edx+240]
	mov DWORD PTR [edx+528], eax
	add edx, 4
	cmp edx, edi
	jne 213b
	mov ecx, 0
	mov edx, edi
	sub edx, 32
214:
	mov eax, DWORD PTR [edx+528]
	add ecx, ecx
	adc eax, DWORD PTR [edx+528]
	mov DWORD PTR [edx+240], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 214b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+240], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
215:
	mov eax, DWORD PTR [edx+240]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+96]
	mov DWORD PTR [edx+168], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 215b
	mov eax, DWORD PTR [edi+240]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 32
216:
	mov eax, DWORD PTR [edx+168]
	xor eax, DWORD PTR [edx+240]
	and eax, ecx
	xor eax, DWORD PTR [edx+240]
	mov DWORD PTR [edx+528], eax
	add edx, 4
	cmp edx, edi
	jne 216b
	mov ecx, 0
	mov edx, edi
	sub edx, 32
217:
	mov eax, DWORD PTR [edx+528]
	add ecx, ecx
	adc eax, DWORD PTR [edx+528]
	mov DWORD PTR [edx+240], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 217b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+240], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
218:
	mov eax, DWORD PTR [edx+240]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+96]
	mov DWORD PTR [edx+168], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 218b
	mov eax, DWORD PTR [edi+240]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 32
219:
	mov eax, DWORD PTR [edx+168]
	xor eax, DWORD PTR [edx+240]
	and eax, ecx
	xor eax, DWORD PTR [edx+240]
	mov DWORD PTR [edx+528], eax
	add edx, 4
	cmp edx, edi
	jne 219b
	mov ecx, 0
	mov edx, edi
	sub edx, 32
220:
	mov eax, DWORD PTR [edx+528]
	add ecx, ecx
	adc eax, DWORD PTR [edx+528]
	mov DWORD PTR [edx+240], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 220b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+240], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
221:
	mov eax, DWORD PTR [edx+240]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+96]
	mov DWORD PTR [edx+168], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 221b
	mov eax, DWORD PTR [edi+240]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 32
222:
	mov eax, DWORD PTR [edx+168]
	xor eax, DWORD PTR [edx+240]
	and eax, ecx
	xor eax, DWORD PTR [edx+240]
	mov DWORD PTR [edx+528], eax
	add edx, 4
	cmp edx, edi
	jne 222b
	mov ecx, 0
	mov edx, edi
	sub edx, 32
223:
	mov eax, DWORD PTR [edx+528]
	add ecx, ecx
	adc eax, DWORD PTR [edx+528]
	mov DWORD PTR [edx+240], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 223b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+240], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
224:
	mov eax, DWORD PTR [edx+240]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+96]
	mov DWORD PTR [edx+168], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 224b
	mov eax, DWORD PTR [edi+240]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 32
225:
	mov eax, DWORD PTR [edx+168]
	xor eax, DWORD PTR [edx+240]
	and eax, ecx
	xor eax, DWORD PTR [edx+240]
	mov DWORD PTR [edx+528], eax
	add edx, 4
	cmp edx, edi
	jne 225b
	mov ecx, 0
	mov edx, edi
	sub edx, 32
226:
	mov eax, DWORD PTR [edx+528]
	add ecx, ecx
	adc eax, DWORD PTR [edx+528]
	mov DWORD PTR [edx+240], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 226b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+240], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
227:
	mov eax, DWORD PTR [edx+240]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+96]
	mov DWORD PTR [edx+168], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 227b
	mov eax, DWORD PTR [edi+240]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 32
228:
	mov eax, DWORD PTR [edx+168]
	xor eax, DWORD PTR [edx+240]
	and eax, ecx
	xor eax, DWORD PTR [edx+240]
	mov DWORD PTR [edx+528], eax
	add edx, 4
	cmp edx, edi
	jne 228b
	mov ecx, 0
	mov edx, edi
	sub edx, 32
229:
	mov eax, DWORD PTR [edx+528]
	add ecx, ecx
	adc eax, DWORD PTR [edx+600]
	mov DWORD PTR [edx+240], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 229b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+240], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
230:
	mov eax, DWORD PTR [edx+240]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+96]
	mov DWORD PTR [edx+168], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 230b
	mov eax, DWORD PTR [edi+240]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 32
231:
	mov eax, DWORD PTR [edx+168]
	xor eax, DWORD PTR [edx+240]
	and eax, ecx
	xor eax, DWORD PTR [edx+240]
	mov DWORD PTR [edx+528], eax
	add edx, 4
	cmp edx, edi
	jne 231b
	add esi, 1
	cmp esi, ebx
	jne 24b
23:
	mov ebx, DWORD PTR [edi+8]
	mov esi, DWORD PTR [edi+12]
	mov ebp, DWORD PTR [edi+16]
	mov edi, DWORD PTR [edi+20]
	ret
	.p2align 6
