// The functions of `src/internal/vg_dsa_verify_scalars_20.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_verify_scalars_20:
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
	mov eax, 0
	mov edx, edi
	sub edx, 24
21:
	mov DWORD PTR [edx+480], eax
	add edx, 4
	cmp edx, edi
	jne 21b
	mov eax, 2
	mov DWORD PTR [edi+456], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
22:
	mov eax, DWORD PTR [edx+88]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+480]
	mov DWORD PTR [edx+424], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 22b
	mov esi, edi
	add esi, 14912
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
	mov esi, DWORD PTR [edi+8212]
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
	mov ecx, 0
	mov edx, edi
	sub edx, 24
26:
	mov eax, DWORD PTR [edx+368]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+88]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 26b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
27:
	or ecx, DWORD PTR [edx+368]
	add edx, 4
	cmp edx, edi
	jne 27b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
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
	mov esi, DWORD PTR [edi+8212]
	add esi, DWORD PTR [edi+8232]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
29:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+364], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 29b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
210:
	mov eax, DWORD PTR [edx+368]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+88]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 210b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
211:
	or ecx, DWORD PTR [edx+368]
	add edx, 4
	cmp edx, edi
	jne 211b
	mov edx, ecx
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+8244]
	and eax, edx
	mov DWORD PTR [edi+8244], eax
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
212:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+84], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 212b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8212]
	add esi, DWORD PTR [edi+8232]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
213:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+364], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 213b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, edi
	add esi, 14912
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
214:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+532], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 214b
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
215:
	mov eax, DWORD PTR [edx+420]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 215b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
216:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+84], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 216b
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
217:
	mov eax, DWORD PTR [edx+420]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 217b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
218:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+84], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 218b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, edi
	add esi, 14880
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
219:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+364], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 219b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
220:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+532], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 220b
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
221:
	mov eax, DWORD PTR [edx+420]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 221b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
222:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+84], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 222b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8212]
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
223:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+364], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 223b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
224:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+532], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 224b
	mov eax, 0
	mov DWORD PTR [edi+532], eax
	mov eax, 71
	push eax
	push edi
	call {vg_dsa_mulmod_3}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14848
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov edx, edi
	sub edx, 20
225:
	mov eax, DWORD PTR [edx+420]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 225b
	ret
	.p2align 6
