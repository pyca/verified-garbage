// The functions of `src/internal/vg_dsa_sign_finish_20.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_sign_finish_20:
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
20:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 20b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8216]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
21:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 21b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, edi
	add esi, 14912
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
22:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+512], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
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
	mov ebp, edi
23:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 23b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
24:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 24b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, DWORD PTR [edi+8208]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
25:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 25b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, edi
	add esi, 14720
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
26:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+512], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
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
	mov ebp, edi
27:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 27b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
28:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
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
	mov ebp, edi
29:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 29b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
210:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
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
	mov ebp, edi
211:
	mov DWORD PTR [ebp+232], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 211b
	mov eax, 1
	mov DWORD PTR [edi+232], eax
	mov eax, 0
	mov ebp, edi
212:
	mov DWORD PTR [ebp+288], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 212b
	mov eax, 1
	mov DWORD PTR [edi+288], eax
	mov esi, 384
213:
	mov ecx, 0
	mov ebp, edi
214:
	mov eax, DWORD PTR [ebp+288]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+288]
	mov DWORD PTR [ebp+176], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 214b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+200], eax
	mov ecx, 0
	mov ebp, edi
215:
	mov eax, DWORD PTR [ebp+176]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	mov DWORD PTR [ebp+120], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 215b
	mov eax, DWORD PTR [edi+200]
	mov edx, 0
	cmp edx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov ebp, edi
216:
	mov eax, DWORD PTR [ebp+176]
	mov edx, DWORD PTR [ebp+120]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+288], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 216b
	sub esi, 1
	cmp esi, 0
	jne 213b
	mov esi, edi
	add esi, 14880
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
217:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 217b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, edi
	add esi, 14816
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
218:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+512], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 218b
	mov eax, 0
	mov DWORD PTR [edi+532], eax
	mov ecx, 0
	mov ebp, edi
219:
	mov eax, DWORD PTR [ebp+344]
	mov edx, 0
	cmp edx, ecx
	adc eax, DWORD PTR [ebp+512]
	mov DWORD PTR [ebp+176], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 219b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+200], eax
	mov ecx, 0
	mov ebp, edi
220:
	mov eax, DWORD PTR [ebp+176]
	mov edx, 0
	cmp edx, ecx
	sbb eax, DWORD PTR [ebp+64]
	mov DWORD PTR [ebp+120], eax
	sbb ecx, ecx
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 220b
	mov eax, DWORD PTR [edi+200]
	mov edx, 0
	cmp edx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov ebp, edi
221:
	mov eax, DWORD PTR [ebp+176]
	mov edx, DWORD PTR [ebp+120]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [ebp+400], eax
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
	jne 221b
	mov esi, edi
	add esi, 14848
	mov ecx, -1
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
222:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 222b
	mov esi, DWORD PTR [edi+8196]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
223:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+64], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 223b
	mov eax, 0
	mov DWORD PTR [edi+84], eax
	mov esi, edi
	add esi, 14784
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
224:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 224b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, edi
	add esi, 14848
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
225:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+512], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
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
	mov ebp, edi
226:
	mov eax, DWORD PTR [ebp+400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 226b
	mov esi, edi
	add esi, 14720
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
227:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 227b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
228:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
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
	mov ebp, edi
229:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 229b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov ecx, 0
	mov ebp, edi
230:
	or ecx, DWORD PTR [ebp+344]
	add ebp, 4
	mov edx, edi
	add edx, 24
	cmp ebp, edx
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
	mov ebp, edi
231:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 231b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, DWORD PTR [edi+8224]
	mov ecx, DWORD PTR [edi+8244]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
232:
	mov eax, DWORD PTR [ebp+344]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 232b
	mov esi, edi
	add esi, 14752
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
233:
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+344], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 233b
	mov eax, 0
	mov DWORD PTR [edi+364], eax
	mov esi, DWORD PTR [edi+8224]
	add esi, 20
	mov ecx, DWORD PTR [edi+8244]
	mov ebx, esi
	add ebx, 16
	mov ebp, edi
234:
	mov eax, DWORD PTR [ebp+344]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	sub ebx, 4
	add ebp, 4
	mov edx, edi
	add edx, 20
	cmp ebp, edx
	jne 234b
	ret
	.p2align 6
