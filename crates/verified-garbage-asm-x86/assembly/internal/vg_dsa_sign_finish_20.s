// The functions of `src/internal/vg_dsa_sign_finish_20.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_sign_finish_20:
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
20:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+84], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 20b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
21:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+364], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 21b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, edi
	add esi, 14912
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
22:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+532], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 22b
	mov eax, 0
	mov DWORD PTR [edi+532], eax
	mov eax, 71
	push eax
	push edi
	call {vg_dsa_pow_3_5}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14784
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
23:
	mov eax, DWORD PTR [edx+420]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 23b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
24:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+84], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 24b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8208]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
25:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+364], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 25b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, edi
	add esi, 14720
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
26:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+532], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 26b
	mov eax, 0
	mov DWORD PTR [edi+532], eax
	mov eax, 71
	push eax
	push edi
	call {vg_dsa_mulmod_3}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14816
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
27:
	mov eax, DWORD PTR [edx+420]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 27b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
28:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+84], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 28b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8220]
	mov ebx, DWORD PTR [edi+8240]
	mov eax, 71
	push ebx
	push esi
	push eax
	push edi
	call {vg_dsa_reduce_3}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, edi
	add esi, 14880
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
29:
	mov eax, DWORD PTR [edx+420]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 29b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
210:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+84], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 210b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov ebx, DWORD PTR [edi+64]
	mov ecx, ebx
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi], eax
	mov eax, 0
	mov edx, edi
	sub edx, 24
211:
	mov DWORD PTR [edx+256], eax
	add edx, 4
	cmp edx, edi
	jne 211b
	mov eax, 1
	mov DWORD PTR [edi+232], eax
	mov eax, 0
	mov edx, edi
	sub edx, 24
212:
	mov DWORD PTR [edx+312], eax
	add edx, 4
	cmp edx, edi
	jne 212b
	mov eax, 1
	mov DWORD PTR [edi+288], eax
	mov esi, 384
213:
	mov ecx, 0
	mov edx, edi
	sub edx, 24
214:
	mov eax, DWORD PTR [edx+312]
	add ecx, ecx
	adc eax, DWORD PTR [edx+312]
	mov DWORD PTR [edx+200], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 214b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+200], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
215:
	mov eax, DWORD PTR [edx+200]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+88]
	mov DWORD PTR [edx+144], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 215b
	mov eax, DWORD PTR [edi+200]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 24
216:
	mov eax, DWORD PTR [edx+144]
	xor eax, DWORD PTR [edx+200]
	and eax, ecx
	xor eax, DWORD PTR [edx+200]
	mov DWORD PTR [edx+312], eax
	add edx, 4
	cmp edx, edi
	jne 216b
	sub esi, 1
	cmp esi, 0
	jne 213b
	mov esi, edi
	add esi, 14880
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
217:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+364], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 217b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
218:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+532], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 218b
	mov eax, 0
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
219:
	mov eax, DWORD PTR [edx+368]
	add ecx, ecx
	adc eax, DWORD PTR [edx+536]
	mov DWORD PTR [edx+200], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 219b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+200], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
220:
	mov eax, DWORD PTR [edx+200]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+88]
	mov DWORD PTR [edx+144], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 220b
	mov eax, DWORD PTR [edi+200]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 24
221:
	mov eax, DWORD PTR [edx+144]
	xor eax, DWORD PTR [edx+200]
	and eax, ecx
	xor eax, DWORD PTR [edx+200]
	mov DWORD PTR [edx+424], eax
	add edx, 4
	cmp edx, edi
	jne 221b
	mov esi, edi
	add esi, 14848
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
222:
	mov eax, DWORD PTR [edx+420]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 222b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
223:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+84], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 223b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
224:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+364], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 224b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, edi
	add esi, 14848
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
225:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+532], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 225b
	mov eax, 0
	mov DWORD PTR [edi+532], eax
	mov eax, 71
	push eax
	push edi
	call {vg_dsa_mulmod_3}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14752
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
226:
	mov eax, DWORD PTR [edx+420]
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
	add ebx, 16
	mov edx, edi
	sub edx, 20
227:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+364], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 227b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
228:
	or ecx, DWORD PTR [edx+368]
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
	add ebx, 16
	mov edx, edi
	sub edx, 20
229:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+364], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 229b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
230:
	or ecx, DWORD PTR [edx+368]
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
	add ebx, 16
	mov edx, edi
	sub edx, 20
231:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+364], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 231b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, DWORD PTR [edi+8224]
	mov ecx, DWORD PTR [edi+8244]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
232:
	mov eax, DWORD PTR [edx+364]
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
	add ebx, 16
	mov edx, edi
	sub edx, 20
233:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+364], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 233b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, DWORD PTR [edi+8224]
	add esi, 20
	mov ecx, DWORD PTR [edi+8244]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
234:
	mov eax, DWORD PTR [edx+364]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 234b
	ret
	.p2align 6
