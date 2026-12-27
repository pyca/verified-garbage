// The functions of `src/internal/vg_dsa_verify_scalars_28.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_verify_scalars_28:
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
	mov eax, 0
	mov edx, edi
	sub edx, 32
21:
	mov DWORD PTR [edx+600], eax
	add edx, 4
	cmp edx, edi
	jne 21b
	mov eax, 2
	mov DWORD PTR [edi+568], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
22:
	mov eax, DWORD PTR [edx+96]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+600]
	mov DWORD PTR [edx+528], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 22b
	mov esi, edi
	add esi, 14912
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
	mov esi, DWORD PTR [edi+8212]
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
	mov ecx, 0
	mov edx, edi
	sub edx, 32
26:
	mov eax, DWORD PTR [edx+456]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+96]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 26b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
27:
	or ecx, DWORD PTR [edx+456]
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
	mov esi, DWORD PTR [edi+8212]
	add esi, DWORD PTR [edi+8232]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
29:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+452], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 29b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
210:
	mov eax, DWORD PTR [edx+456]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+96]
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 210b
	mov eax, ecx
	mov ebx, eax
	mov ecx, 0
	mov edx, edi
	sub edx, 32
211:
	or ecx, DWORD PTR [edx+456]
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
	add ebx, 24
	mov edx, edi
	sub edx, 28
212:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+92], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 212b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, DWORD PTR [edi+8212]
	add esi, DWORD PTR [edi+8232]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
213:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+452], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 213b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov esi, edi
	add esi, 14912
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
214:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+668], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 214b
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
215:
	mov eax, DWORD PTR [edx+524]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 215b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
216:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+92], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 216b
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
217:
	mov eax, DWORD PTR [edx+524]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 217b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
218:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+92], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 218b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, edi
	add esi, 14880
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
219:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+452], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 219b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
220:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+668], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 220b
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
221:
	mov eax, DWORD PTR [edx+524]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 221b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
222:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+92], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 222b
	mov eax, 0
	mov DWORD PTR [edi+92], eax
	mov esi, DWORD PTR [edi+8212]
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
223:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+452], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 223b
	mov eax, 0
	mov DWORD PTR [edi+452], eax
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
224:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edx+668], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 224b
	mov eax, 0
	mov DWORD PTR [edi+668], eax
	mov eax, 89
	push eax
	push edi
	call {vg_dsa_mulmod_4}
	pop eax
	pop eax
	mov esi, edi
	add esi, 14848
	mov ecx, -1
	mov ebx, esi
	add ebx, 24
	mov edx, edi
	sub edx, 28
225:
	mov eax, DWORD PTR [edx+524]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add edx, 4
	cmp edx, edi
	jne 225b
	ret
	.p2align 6
