// The functions of `src/internal/vg_rsa_keygen_inverse.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_keygen_inverse:
	push ebx
	push ebp
	push esi
	push edi
	mov edi, DWORD PTR [esp+20]
	mov esi, DWORD PTR [esp+28]
	add esi, 7
	and esi, -8
	add esi, esi
	add esi, esi
	add esi, esi
20:
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	mov eax, edi
	add eax, 160
	mov eax, DWORD PTR [eax]
	and eax, 1
	mov DWORD PTR [edi+100], eax
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ecx, edi
	add ecx, 160
	add ecx, edx
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+20]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+104], ebx
	mov eax, DWORD PTR [edi+100]
	and eax, DWORD PTR [edi+104]
	mov DWORD PTR [edi+108], eax
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	add ebx, edx
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+20]
	mov ebx, ecx
	and ebx, 1
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	add ebp, edx
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 5
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 21f
	jmp 22f
21:
23:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 23b
22:
	and edx, 15
	jne 24f
	jmp 25f
24:
26:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 26b
25:
	mov edi, DWORD PTR [esp+20]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 12
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 13
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 27f
	jmp 28f
27:
29:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 29b
28:
	and edx, 15
	jne 210f
	jmp 211f
210:
212:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 212b
211:
	mov edi, DWORD PTR [esp+20]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+100]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	mov ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 4
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 213f
	jmp 214f
213:
215:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 215b
214:
	and edx, 15
	jne 216f
	jmp 217f
216:
218:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 218b
217:
	mov edi, DWORD PTR [esp+20]
	mov ebx, 0
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 4
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add eax, edx
	mov DWORD PTR [eax], ebx
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 4
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
219:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 219b
	mov eax, DWORD PTR [edi]
	shr eax, 1
	mov DWORD PTR [edi], eax
	mov edi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 3
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+20]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+104], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+104]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 14
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 220f
	jmp 221f
220:
222:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 222b
221:
	and edx, 15
	jne 223f
	jmp 224f
223:
225:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 225b
224:
	mov edi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 11
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 13
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+20]
	mov ebx, ecx
	and ebx, 1
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 3
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 2
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+20]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+104], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+104]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 14
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 226f
	jmp 227f
226:
228:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 228b
227:
	and edx, 15
	jne 229f
	jmp 230f
229:
231:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 231b
230:
	mov edi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 11
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+20]
	mov ebx, ecx
	and ebx, 1
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 3
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 2
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 7
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 232f
	jmp 233f
232:
234:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 234b
233:
	and edx, 15
	jne 235f
	jmp 236f
235:
237:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 237b
236:
	mov edi, DWORD PTR [esp+20]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 12
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 238f
	jmp 239f
238:
240:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 240b
239:
	and edx, 15
	jne 241f
	jmp 242f
241:
243:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 243b
242:
	mov edi, DWORD PTR [esp+20]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+100]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 2
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 11
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 13
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 244f
	jmp 245f
244:
246:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 246b
245:
	and edx, 15
	jne 247f
	jmp 248f
247:
249:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 249b
248:
	mov edi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 13
	add eax, edi
	add eax, 160
	mov eax, DWORD PTR [eax]
	and eax, 1
	mov DWORD PTR [edi+104], eax
	mov ecx, 0
	sub ecx, DWORD PTR [edi+104]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 14
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 250f
	jmp 251f
250:
252:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 252b
251:
	and edx, 15
	jne 253f
	jmp 254f
253:
255:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 255b
254:
	mov edi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 6
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+20]
	mov ebx, ecx
	and ebx, 1
	xor ebx, DWORD PTR [edi+104]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 6
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add eax, edx
	mov DWORD PTR [eax], ebx
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 6
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
256:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 256b
	mov eax, DWORD PTR [edi]
	shr eax, 1
	mov DWORD PTR [edi], eax
	mov edi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 4
	add eax, edi
	add eax, 160
	mov eax, DWORD PTR [eax]
	and eax, 1
	mov DWORD PTR [edi+100], eax
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 5
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+20]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+104], ebx
	mov eax, DWORD PTR [edi+100]
	and eax, DWORD PTR [edi+104]
	mov DWORD PTR [edi+108], eax
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 5
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 4
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+20]
	mov ebx, ecx
	and ebx, 1
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 5
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 4
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	mov edi, edi
	add edi, 160
	add edi, edx
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 257f
	jmp 258f
257:
259:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 259b
258:
	and edx, 15
	jne 260f
	jmp 261f
260:
262:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 262b
261:
	mov edi, DWORD PTR [esp+20]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 11
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 12
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 13
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 263f
	jmp 264f
263:
265:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 265b
264:
	and edx, 15
	jne 266f
	jmp 267f
266:
268:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 268b
267:
	mov edi, DWORD PTR [esp+20]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+100]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 4
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	mov edi, edi
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 269f
	jmp 270f
269:
271:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 271b
270:
	and edx, 15
	jne 272f
	jmp 273f
272:
274:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 274b
273:
	mov edi, DWORD PTR [esp+20]
	mov ebx, 0
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	mov eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add eax, edx
	mov DWORD PTR [eax], ebx
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	mov edi, edi
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
275:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 275b
	mov eax, DWORD PTR [edi]
	shr eax, 1
	mov DWORD PTR [edi], eax
	mov edi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 6
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 7
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+20]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+104], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+104]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 14
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 276f
	jmp 277f
276:
278:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 278b
277:
	and edx, 15
	jne 279f
	jmp 280f
279:
281:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 281b
280:
	mov edi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 11
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 13
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+20]
	mov ebx, ecx
	and ebx, 1
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 7
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 6
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+20]
	mov ebx, ecx
	and ebx, 1
	mov DWORD PTR [edi+104], ebx
	mov ecx, 0
	sub ecx, DWORD PTR [edi+104]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 14
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 282f
	jmp 283f
282:
284:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 284b
283:
	and edx, 15
	jne 285f
	jmp 286f
285:
287:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 287b
286:
	mov edi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 11
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 12
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+20]
	mov ebx, ecx
	and ebx, 1
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 7
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 6
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 3
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 288f
	jmp 289f
288:
290:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 290b
289:
	and edx, 15
	jne 291f
	jmp 292f
291:
293:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 293b
292:
	mov edi, DWORD PTR [esp+20]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 13
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 12
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 11
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 294f
	jmp 295f
294:
296:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 296b
295:
	and edx, 15
	jne 297f
	jmp 298f
297:
299:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 299b
298:
	mov edi, DWORD PTR [esp+20]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+100]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 6
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 11
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 13
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2100f
	jmp 2101f
2100:
2102:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 2102b
2101:
	and edx, 15
	jne 2103f
	jmp 2104f
2103:
2105:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 2105b
2104:
	mov edi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 13
	add eax, edi
	add eax, 160
	mov eax, DWORD PTR [eax]
	and eax, 1
	mov DWORD PTR [edi+104], eax
	mov ecx, 0
	sub ecx, DWORD PTR [edi+104]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebp, edx, 10
	add ebp, edi
	add ebp, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 9
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 14
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, edx
	shr eax, 4
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	jne 2106f
	jmp 2107f
2106:
2108:
	movdqu xmm0, XMMWORD PTR [ebp]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ebp, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 2108b
2107:
	and edx, 15
	jne 2109f
	jmp 2110f
2109:
2111:
	mov eax, DWORD PTR [ebp]
	xor eax, DWORD PTR [ebx]
	and eax, ecx
	xor eax, DWORD PTR [ebp]
	mov DWORD PTR [edi], eax
	add ebp, 4
	add ebx, 4
	add edi, 4
	sub edx, 4
	jne 2111b
2110:
	mov edi, DWORD PTR [esp+20]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ebx, edx, 13
	add ebx, edi
	add ebx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul ecx, edx, 14
	add ecx, edi
	add ecx, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 2
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	mov eax, 0
	call {vg_rsa_chain_sbb_s}
	mov edi, DWORD PTR [esp+20]
	mov ebx, ecx
	and ebx, 1
	xor ebx, DWORD PTR [edi+104]
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul eax, edx, 2
	add eax, edi
	add eax, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add eax, edx
	mov DWORD PTR [eax], ebx
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
	add edx, 8
	imul edx, edx, 2
	add edi, edx
	add edi, 160
	mov edx, DWORD PTR [esp+28]
	add edx, 7
	and edx, -8
2112:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 2112b
	mov eax, DWORD PTR [edi]
	shr eax, 1
	mov DWORD PTR [edi], eax
	mov edi, DWORD PTR [esp+20]
	sub esi, 1
	cmp esi, 0
	jne 20b
	mov edi, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	mov ebp, DWORD PTR [esp+8]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	ret
	.p2align 6
