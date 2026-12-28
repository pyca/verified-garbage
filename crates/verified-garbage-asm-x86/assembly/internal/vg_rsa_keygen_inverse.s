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
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	mov edx, edi
	add edx, 160
	add edx, eax
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	mov ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 5
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 21f
	jmp 22f
21:
23:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 23b
22:
	and edx, 15
	jne 24f
	jmp 25f
24:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
25:
	mov edi, DWORD PTR [esp+20]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 11
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 12
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 13
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 26f
	jmp 27f
26:
28:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 28b
27:
	and edx, 15
	jne 29f
	jmp 210f
29:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
210:
	mov edi, DWORD PTR [esp+20]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+100]
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	mov edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 13
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 4
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 211f
	jmp 212f
211:
213:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 213b
212:
	and edx, 15
	jne 214f
	jmp 215f
214:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
215:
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
216:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 216b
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
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 9
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 14
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 217f
	jmp 218f
217:
219:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 219b
218:
	and edx, 15
	jne 220f
	jmp 221f
220:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
221:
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
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 9
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 14
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 222f
	jmp 223f
222:
224:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 224b
223:
	and edx, 15
	jne 225f
	jmp 226f
225:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
226:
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
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 3
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 2
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 7
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 227f
	jmp 228f
227:
229:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 229b
228:
	and edx, 15
	jne 230f
	jmp 231f
230:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
231:
	mov edi, DWORD PTR [esp+20]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 13
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 12
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 11
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 232f
	jmp 233f
232:
234:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 234b
233:
	and edx, 15
	jne 235f
	jmp 236f
235:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
236:
	mov edi, DWORD PTR [esp+20]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+100]
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 2
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 11
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 13
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 237f
	jmp 238f
237:
239:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 239b
238:
	and edx, 15
	jne 240f
	jmp 241f
240:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
241:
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
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 9
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 14
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 242f
	jmp 243f
242:
244:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 244b
243:
	and edx, 15
	jne 245f
	jmp 246f
245:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
246:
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
247:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 247b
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
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 5
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 4
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	mov edi, edi
	add edi, 160
	add edi, eax
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 248f
	jmp 249f
248:
250:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 250b
249:
	and edx, 15
	jne 251f
	jmp 252f
251:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
252:
	mov edi, DWORD PTR [esp+20]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 11
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 12
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 13
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 253f
	jmp 254f
253:
255:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 255b
254:
	and edx, 15
	jne 256f
	jmp 257f
256:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
257:
	mov edi, DWORD PTR [esp+20]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+100]
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 4
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 13
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	mov edi, edi
	add edi, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 258f
	jmp 259f
258:
260:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 260b
259:
	and edx, 15
	jne 261f
	jmp 262f
261:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
262:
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
263:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 263b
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
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 9
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 14
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 264f
	jmp 265f
264:
266:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 266b
265:
	and edx, 15
	jne 267f
	jmp 268f
267:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
268:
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
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 9
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 14
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 269f
	jmp 270f
269:
271:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 271b
270:
	and edx, 15
	jne 272f
	jmp 273f
272:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
273:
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
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 7
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 6
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 3
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 274f
	jmp 275f
274:
276:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 276b
275:
	and edx, 15
	jne 277f
	jmp 278f
277:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
278:
	mov edi, DWORD PTR [esp+20]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+108]
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 13
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 12
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 11
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 279f
	jmp 280f
279:
281:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 281b
280:
	and edx, 15
	jne 282f
	jmp 283f
282:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
283:
	mov edi, DWORD PTR [esp+20]
	mov ecx, 0
	sub ecx, DWORD PTR [edi+100]
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 6
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 11
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 13
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 284f
	jmp 285f
284:
286:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 286b
285:
	and edx, 15
	jne 287f
	jmp 288f
287:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
288:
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
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul edx, eax, 10
	add edx, edi
	add edx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul ebx, eax, 9
	add ebx, edi
	add ebx, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	add eax, 8
	imul eax, eax, 14
	add edi, eax
	add edi, 160
	mov eax, DWORD PTR [esp+28]
	add eax, 7
	and eax, -8
	movd xmm7, ecx
	pshufd xmm7, xmm7, 0
	mov ecx, edx
	mov edx, eax
	shr eax, 4
	jne 289f
	jmp 290f
289:
291:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi], xmm0
	add ecx, 16
	add ebx, 16
	add edi, 16
	sub eax, 1
	jne 291b
290:
	and edx, 15
	jne 292f
	jmp 293f
292:
	movq xmm0, QWORD PTR [ecx]
	movq xmm1, QWORD PTR [ebx]
	pxor xmm1, xmm0
	pand xmm1, xmm7
	pxor xmm0, xmm1
	movq QWORD PTR [edi], xmm0
293:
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
294:
	mov eax, DWORD PTR [edi+4]
	and eax, 1
	ror eax, 1
	mov ecx, DWORD PTR [edi]
	shr ecx, 1
	add ecx, eax
	mov DWORD PTR [edi], ecx
	add edi, 4
	sub edx, 4
	jne 294b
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
