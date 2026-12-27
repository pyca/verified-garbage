// The functions of `src/internal/vg_dsa_sign_finish_28.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_sign_finish_28:
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
20:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+92], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 20b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
21:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+452], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 21b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov esi, edi
	add esi, 14912
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
22:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+668], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 22b
	mov eax, 0
	mov DWORD PTR [edi+668], eax
	mov eax, 89
	push eax
	push edi
	call {vg_dsa_pow_4_7}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14784
	mov ecx, -1
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
23:
	mov eax, DWORD PTR [edx+524]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 23b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
24:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+92], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 24b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, DWORD PTR [edi+8208]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
25:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+452], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 25b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov esi, edi
	add esi, 14720
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
26:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+668], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 26b
	mov eax, 0
	mov DWORD PTR [edi+668], eax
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
	add ebx, 24
	mov edx, edi
	sub edx, 28
27:
	mov eax, DWORD PTR [edx+524]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 27b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
28:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+92], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 28b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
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
	add ebx, 24
	mov edx, edi
	sub edx, 28
29:
	mov eax, DWORD PTR [edx+524]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 29b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
210:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+92], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 210b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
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
	add ebx, 24
	mov edx, edi
	sub edx, 28
217:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+452], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 217b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
218:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+668], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 218b
	mov eax, 0
	mov DWORD PTR [edi+668], eax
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
	add ebx, 24
	mov edx, edi
	sub edx, 28
222:
	mov eax, DWORD PTR [edx+524]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 222b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
223:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+92], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 223b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
224:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+452], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 224b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov esi, edi
	add esi, 14848
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
225:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+668], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 225b
	mov eax, 0
	mov DWORD PTR [edi+668], eax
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
	add ebx, 24
	mov edx, edi
	sub edx, 28
226:
	mov eax, DWORD PTR [edx+524]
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
	add ebx, 24
	mov edx, edi
	sub edx, 28
227:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+452], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 227b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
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
	add ebx, 24
	mov edx, edi
	sub edx, 28
229:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+452], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 229b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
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
	add ebx, 24
	mov edx, edi
	sub edx, 28
231:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+452], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 231b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov esi, DWORD PTR [edi+8224]
	mov ecx, DWORD PTR [edi+8244]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
232:
	mov eax, DWORD PTR [edx+452]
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
	add ebx, 24
	mov edx, edi
	sub edx, 28
233:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+452], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 233b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov esi, DWORD PTR [edi+8224]
	add esi, 28
	mov ecx, DWORD PTR [edi+8244]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
234:
	mov eax, DWORD PTR [edx+452]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 234b
	ret
	.p2align 6
