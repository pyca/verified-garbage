// The functions of `src/internal/vg_dsa_sign_finish_32.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_sign_finish_32:
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
20:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+96], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 20b
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
21:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+456], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 21b
	mov esi, edi
	add esi, 14912
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
22:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+672], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 22b
	mov eax, 89
	push eax
	push edi
	call {vg_dsa_pow_4_8}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14784
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
23:
	mov eax, DWORD PTR [edx+528]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 23b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
24:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+96], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 24b
	mov esi, DWORD PTR [edi+8208]
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
25:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+456], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 25b
	mov esi, edi
	add esi, 14720
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
26:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+672], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 26b
	mov eax, 89
	push eax
	push edi
	call {vg_dsa_mulmod_4}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
27:
	mov eax, DWORD PTR [edx+528]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 27b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
28:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+96], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 28b
	mov esi, DWORD PTR [edi+8220]
	mov ebx, DWORD PTR [edi+8240]
	mov eax, 89
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_4}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14880
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
29:
	mov eax, DWORD PTR [edx+528]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 29b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
210:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+96], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 210b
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
211:
	mov DWORD PTR [edx+312], eax
	add edx, 4
	cmp edx, edi
	jne 211b
	mov eax, 1
	mov DWORD PTR [edi+280], eax
	mov eax, 0
	mov edx, edi
	sub edx, 32
212:
	mov DWORD PTR [edx+384], eax
	add edx, 4
	cmp edx, edi
	jne 212b
	mov eax, 1
	mov DWORD PTR [edi+352], eax
	mov esi, 512
213:
	mov ecx, 0
	mov edx, edi
	sub edx, 32
214:
	mov eax, DWORD PTR [edx+384]
	add ecx, ecx
	adc eax, DWORD PTR [edx+384]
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
	mov DWORD PTR [edx+384], eax
	add edx, 4
	cmp edx, edi
	jne 216b
	sub esi, 1
	cmp esi, 0
	jne 213b
	mov esi, edi
	add esi, 14880
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
217:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+456], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 217b
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
218:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+672], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 218b
	mov ecx, 0
	mov edx, edi
	sub edx, 32
219:
	mov eax, DWORD PTR [edx+456]
	add ecx, ecx
	adc eax, DWORD PTR [edx+672]
	mov DWORD PTR [edx+240], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 219b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+240], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
220:
	mov eax, DWORD PTR [edx+240]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+96]
	mov DWORD PTR [edx+168], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 220b
	mov eax, DWORD PTR [edi+240]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 32
221:
	mov eax, DWORD PTR [edx+168]
	xor eax, DWORD PTR [edx+240]
	and eax, ecx
	xor eax, DWORD PTR [edx+240]
	mov DWORD PTR [edx+528], eax
	add edx, 4
	cmp edx, edi
	jne 221b
	mov esi, edi
	add esi, 14848
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
222:
	mov eax, DWORD PTR [edx+528]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 222b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
223:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+96], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 223b
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
224:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+456], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 224b
	mov esi, edi
	add esi, 14848
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
225:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+672], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 225b
	mov eax, 89
	push eax
	push edi
	call {vg_dsa_mulmod_4}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14752
	mov ecx, -1
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
226:
	mov eax, DWORD PTR [edx+528]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 226b
	mov esi, edi
	add esi, 14720
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
227:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+456], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 227b
	mov ecx, 0
	mov edx, edi
	sub edx, 32
228:
	or ecx, DWORD PTR [edx+456]
	add edx, 4
	cmp edx, edi
	jne 228b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, edi
	add esi, 14752
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
229:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+456], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 229b
	mov ecx, 0
	mov edx, edi
	sub edx, 32
230:
	or ecx, DWORD PTR [edx+456]
	add edx, 4
	cmp edx, edi
	jne 230b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, edi
	add esi, 14720
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
231:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+456], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 231b
	mov esi, DWORD PTR [edi+8224]
	mov ecx, DWORD PTR [edi+8244]
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
232:
	mov eax, DWORD PTR [edx+456]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 232b
	mov esi, edi
	add esi, 14752
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
233:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+456], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 233b
	mov esi, DWORD PTR [edi+8224]
	add esi, 32
	mov ecx, DWORD PTR [edi+8244]
	mov ebx, esi
	add ebx, 28
	mov edx, edi
	sub edx, 32
234:
	mov eax, DWORD PTR [edx+456]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 234b
	ret
	.p2align 6
