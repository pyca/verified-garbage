// The functions of `src/internal/vg_chacha20_xor_ssse3.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_xor_ssse3:
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+256], ebx
	mov DWORD PTR [eax+260], esi
	mov DWORD PTR [eax+264], edi
	mov DWORD PTR [eax+268], ebp
	mov edx, esi
	mov edi, eax
	mov ebx, DWORD PTR [esp+4]
	mov esi, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	mov eax, 16777986
	mov DWORD PTR [edi+288], eax
	mov eax, 84150022
	mov DWORD PTR [edi+292], eax
	mov eax, 151522058
	mov DWORD PTR [edi+296], eax
	mov eax, 218894094
	mov DWORD PTR [edi+300], eax
	mov eax, 33619971
	mov DWORD PTR [edi+304], eax
	mov eax, 100992007
	mov DWORD PTR [edi+308], eax
	mov eax, 168364043
	mov DWORD PTR [edi+312], eax
	mov eax, 235736079
	mov DWORD PTR [edi+316], eax
	cmp ecx, 65
	jb 20f
21:
	movdqu xmm4, XMMWORD PTR [ebx]
	pshufd xmm0, xmm4, 0
	movdqu XMMWORD PTR [edi], xmm0
	pshufd xmm0, xmm4, 85
	movdqu XMMWORD PTR [edi+16], xmm0
	pshufd xmm0, xmm4, 170
	movdqu XMMWORD PTR [edi+32], xmm0
	pshufd xmm0, xmm4, 255
	movdqu XMMWORD PTR [edi+48], xmm0
	movdqu xmm4, XMMWORD PTR [ebx+16]
	pshufd xmm0, xmm4, 0
	movdqu XMMWORD PTR [edi+64], xmm0
	pshufd xmm0, xmm4, 85
	movdqu XMMWORD PTR [edi+80], xmm0
	pshufd xmm0, xmm4, 170
	movdqu XMMWORD PTR [edi+96], xmm0
	pshufd xmm0, xmm4, 255
	movdqu XMMWORD PTR [edi+112], xmm0
	movdqu xmm4, XMMWORD PTR [ebx+32]
	pshufd xmm0, xmm4, 0
	movdqu XMMWORD PTR [edi+128], xmm0
	pshufd xmm0, xmm4, 85
	movdqu XMMWORD PTR [edi+144], xmm0
	pshufd xmm0, xmm4, 170
	movdqu XMMWORD PTR [edi+160], xmm0
	pshufd xmm0, xmm4, 255
	movdqu XMMWORD PTR [edi+176], xmm0
	movdqu xmm4, XMMWORD PTR [ebx+48]
	pshufd xmm0, xmm4, 0
	movdqu XMMWORD PTR [edi+192], xmm0
	pshufd xmm0, xmm4, 85
	movdqu XMMWORD PTR [edi+208], xmm0
	pshufd xmm0, xmm4, 170
	movdqu XMMWORD PTR [edi+224], xmm0
	pshufd xmm0, xmm4, 255
	movdqu XMMWORD PTR [edi+240], xmm0
	mov eax, DWORD PTR [ebx+48]
	mov DWORD PTR [edi+192], eax
	mov DWORD PTR [edi+272], eax
	add eax, 1
	mov DWORD PTR [edi+196], eax
	mov DWORD PTR [edi+276], eax
	add eax, 1
	mov DWORD PTR [edi+200], eax
	mov DWORD PTR [edi+280], eax
	add eax, 1
	mov DWORD PTR [edi+204], eax
	mov DWORD PTR [edi+284], eax
	add eax, 1
	movdqu xmm7, XMMWORD PTR [edi]
	movdqu xmm4, XMMWORD PTR [edi+32]
	movdqu xmm2, XMMWORD PTR [edi+64]
	movdqu xmm6, XMMWORD PTR [edi+112]
	movdqu xmm3, XMMWORD PTR [edi+128]
	movdqu xmm1, XMMWORD PTR [edi+160]
	mov eax, 10
22:
	movdqu xmm0, XMMWORD PTR [edi+192]
	paddd xmm7, xmm2
	pxor xmm0, xmm7
	movdqu xmm5, XMMWORD PTR [edi+288]
	pshufb xmm0, xmm5
	paddd xmm3, xmm0
	pxor xmm2, xmm3
	movdqa xmm5, xmm2
	pslld xmm2, 12
	psrld xmm5, 20
	por xmm2, xmm5
	paddd xmm7, xmm2
	pxor xmm0, xmm7
	movdqu xmm5, XMMWORD PTR [edi+304]
	pshufb xmm0, xmm5
	paddd xmm3, xmm0
	pxor xmm2, xmm3
	movdqa xmm5, xmm2
	pslld xmm2, 7
	psrld xmm5, 25
	por xmm2, xmm5
	movdqu XMMWORD PTR [edi], xmm7
	movdqu XMMWORD PTR [edi+192], xmm0
	movdqu XMMWORD PTR [edi+128], xmm3
	movdqu XMMWORD PTR [edi+64], xmm2
	movdqu xmm7, XMMWORD PTR [edi+96]
	movdqu xmm0, XMMWORD PTR [edi+224]
	paddd xmm4, xmm7
	pxor xmm0, xmm4
	movdqu xmm3, XMMWORD PTR [edi+288]
	pshufb xmm0, xmm3
	paddd xmm1, xmm0
	pxor xmm7, xmm1
	movdqa xmm3, xmm7
	pslld xmm7, 12
	psrld xmm3, 20
	por xmm7, xmm3
	paddd xmm4, xmm7
	pxor xmm0, xmm4
	movdqu xmm3, XMMWORD PTR [edi+304]
	pshufb xmm0, xmm3
	paddd xmm1, xmm0
	pxor xmm7, xmm1
	movdqa xmm3, xmm7
	pslld xmm7, 7
	psrld xmm3, 25
	por xmm7, xmm3
	movdqu XMMWORD PTR [edi+32], xmm4
	movdqu XMMWORD PTR [edi+224], xmm0
	movdqu XMMWORD PTR [edi+160], xmm1
	movdqu xmm5, XMMWORD PTR [edi+48]
	movdqu xmm2, XMMWORD PTR [edi+240]
	movdqu xmm4, XMMWORD PTR [edi+176]
	paddd xmm5, xmm6
	pxor xmm2, xmm5
	movdqu xmm0, XMMWORD PTR [edi+288]
	pshufb xmm2, xmm0
	paddd xmm4, xmm2
	pxor xmm6, xmm4
	movdqa xmm0, xmm6
	pslld xmm6, 12
	psrld xmm0, 20
	por xmm6, xmm0
	paddd xmm5, xmm6
	pxor xmm2, xmm5
	movdqu xmm0, XMMWORD PTR [edi+304]
	pshufb xmm2, xmm0
	paddd xmm4, xmm2
	pxor xmm6, xmm4
	movdqa xmm0, xmm6
	pslld xmm6, 7
	psrld xmm0, 25
	por xmm6, xmm0
	movdqu XMMWORD PTR [edi+240], xmm2
	movdqu XMMWORD PTR [edi+112], xmm6
	movdqu xmm1, XMMWORD PTR [edi+16]
	movdqu xmm3, XMMWORD PTR [edi+80]
	movdqu xmm2, XMMWORD PTR [edi+208]
	movdqu xmm0, XMMWORD PTR [edi+144]
	paddd xmm1, xmm3
	pxor xmm2, xmm1
	movdqu xmm6, XMMWORD PTR [edi+288]
	pshufb xmm2, xmm6
	paddd xmm0, xmm2
	pxor xmm3, xmm0
	movdqa xmm6, xmm3
	pslld xmm3, 12
	psrld xmm6, 20
	por xmm3, xmm6
	paddd xmm1, xmm3
	pxor xmm2, xmm1
	movdqu xmm6, XMMWORD PTR [edi+304]
	pshufb xmm2, xmm6
	paddd xmm0, xmm2
	pxor xmm3, xmm0
	movdqa xmm6, xmm3
	pslld xmm3, 7
	psrld xmm6, 25
	por xmm3, xmm6
	movdqu XMMWORD PTR [edi+208], xmm2
	movdqu xmm2, XMMWORD PTR [edi+192]
	paddd xmm1, xmm7
	pxor xmm2, xmm1
	movdqu xmm6, XMMWORD PTR [edi+288]
	pshufb xmm2, xmm6
	paddd xmm4, xmm2
	pxor xmm7, xmm4
	movdqa xmm6, xmm7
	pslld xmm7, 12
	psrld xmm6, 20
	por xmm7, xmm6
	paddd xmm1, xmm7
	pxor xmm2, xmm1
	movdqu xmm6, XMMWORD PTR [edi+304]
	pshufb xmm2, xmm6
	paddd xmm4, xmm2
	pxor xmm7, xmm4
	movdqa xmm6, xmm7
	pslld xmm7, 7
	psrld xmm6, 25
	por xmm7, xmm6
	movdqu XMMWORD PTR [edi+16], xmm1
	movdqu XMMWORD PTR [edi+192], xmm2
	movdqu XMMWORD PTR [edi+176], xmm4
	movdqu XMMWORD PTR [edi+96], xmm7
	movdqu xmm2, XMMWORD PTR [edi+64]
	movdqu xmm1, XMMWORD PTR [edi+224]
	paddd xmm5, xmm2
	pxor xmm1, xmm5
	movdqu xmm4, XMMWORD PTR [edi+288]
	pshufb xmm1, xmm4
	paddd xmm0, xmm1
	pxor xmm2, xmm0
	movdqa xmm4, xmm2
	pslld xmm2, 12
	psrld xmm4, 20
	por xmm2, xmm4
	paddd xmm5, xmm2
	pxor xmm1, xmm5
	movdqu xmm4, XMMWORD PTR [edi+304]
	pshufb xmm1, xmm4
	paddd xmm0, xmm1
	pxor xmm2, xmm0
	movdqa xmm4, xmm2
	pslld xmm2, 7
	psrld xmm4, 25
	por xmm2, xmm4
	movdqu XMMWORD PTR [edi+48], xmm5
	movdqu XMMWORD PTR [edi+224], xmm1
	movdqu XMMWORD PTR [edi+144], xmm0
	movdqu xmm7, XMMWORD PTR [edi]
	movdqu xmm6, XMMWORD PTR [edi+240]
	movdqu xmm1, XMMWORD PTR [edi+160]
	paddd xmm7, xmm3
	pxor xmm6, xmm7
	movdqu xmm5, XMMWORD PTR [edi+288]
	pshufb xmm6, xmm5
	paddd xmm1, xmm6
	pxor xmm3, xmm1
	movdqa xmm5, xmm3
	pslld xmm3, 12
	psrld xmm5, 20
	por xmm3, xmm5
	paddd xmm7, xmm3
	pxor xmm6, xmm7
	movdqu xmm5, XMMWORD PTR [edi+304]
	pshufb xmm6, xmm5
	paddd xmm1, xmm6
	pxor xmm3, xmm1
	movdqa xmm5, xmm3
	pslld xmm3, 7
	psrld xmm5, 25
	por xmm3, xmm5
	movdqu XMMWORD PTR [edi+240], xmm6
	movdqu XMMWORD PTR [edi+80], xmm3
	movdqu xmm4, XMMWORD PTR [edi+32]
	movdqu xmm6, XMMWORD PTR [edi+112]
	movdqu xmm0, XMMWORD PTR [edi+208]
	movdqu xmm3, XMMWORD PTR [edi+128]
	paddd xmm4, xmm6
	pxor xmm0, xmm4
	movdqu xmm5, XMMWORD PTR [edi+288]
	pshufb xmm0, xmm5
	paddd xmm3, xmm0
	pxor xmm6, xmm3
	movdqa xmm5, xmm6
	pslld xmm6, 12
	psrld xmm5, 20
	por xmm6, xmm5
	paddd xmm4, xmm6
	pxor xmm0, xmm4
	movdqu xmm5, XMMWORD PTR [edi+304]
	pshufb xmm0, xmm5
	paddd xmm3, xmm0
	pxor xmm6, xmm3
	movdqa xmm5, xmm6
	pslld xmm6, 7
	psrld xmm5, 25
	por xmm6, xmm5
	movdqu XMMWORD PTR [edi+208], xmm0
	sub eax, 1
	jne 22b
	movdqu XMMWORD PTR [edi], xmm7
	movdqu XMMWORD PTR [edi+32], xmm4
	movdqu XMMWORD PTR [edi+64], xmm2
	movdqu XMMWORD PTR [edi+112], xmm6
	movdqu XMMWORD PTR [edi+128], xmm3
	movdqu XMMWORD PTR [edi+160], xmm1
	movdqu xmm0, XMMWORD PTR [edi]
	movdqu xmm1, XMMWORD PTR [edi+16]
	movdqu xmm2, XMMWORD PTR [edi+32]
	movdqu xmm3, XMMWORD PTR [edi+48]
	movdqu xmm4, XMMWORD PTR [ebx]
	pshufd xmm5, xmm4, 0
	paddd xmm0, xmm5
	pshufd xmm5, xmm4, 85
	paddd xmm1, xmm5
	pshufd xmm5, xmm4, 170
	paddd xmm2, xmm5
	pshufd xmm5, xmm4, 255
	paddd xmm3, xmm5
	movdqa xmm4, xmm0
	punpckldq xmm4, xmm1
	punpckhdq xmm0, xmm1
	movdqa xmm5, xmm2
	punpckldq xmm5, xmm3
	punpckhdq xmm2, xmm3
	movdqa xmm1, xmm4
	punpcklqdq xmm1, xmm5
	punpckhqdq xmm4, xmm5
	movdqa xmm3, xmm0
	punpcklqdq xmm3, xmm2
	punpckhqdq xmm0, xmm2
	cmp ecx, 16
	jb 23f
	movdqu xmm6, XMMWORD PTR [esi]
	pxor xmm6, xmm1
	movdqu XMMWORD PTR [edx], xmm6
	jmp 24f
23:
	cmp ecx, 1
	jb 25f
	movdqu XMMWORD PTR [edi], xmm1
25:
24:
	cmp ecx, 80
	jb 26f
	movdqu xmm6, XMMWORD PTR [esi+64]
	pxor xmm6, xmm4
	movdqu XMMWORD PTR [edx+64], xmm6
	jmp 27f
26:
	cmp ecx, 65
	jb 28f
	movdqu XMMWORD PTR [edi], xmm4
28:
27:
	cmp ecx, 144
	jb 29f
	movdqu xmm6, XMMWORD PTR [esi+128]
	pxor xmm6, xmm3
	movdqu XMMWORD PTR [edx+128], xmm6
	jmp 210f
29:
	cmp ecx, 129
	jb 211f
	movdqu XMMWORD PTR [edi], xmm3
211:
210:
	cmp ecx, 208
	jb 212f
	movdqu xmm6, XMMWORD PTR [esi+192]
	pxor xmm6, xmm0
	movdqu XMMWORD PTR [edx+192], xmm6
	jmp 213f
212:
	cmp ecx, 193
	jb 214f
	movdqu XMMWORD PTR [edi], xmm0
214:
213:
	movdqu xmm0, XMMWORD PTR [edi+64]
	movdqu xmm1, XMMWORD PTR [edi+80]
	movdqu xmm2, XMMWORD PTR [edi+96]
	movdqu xmm3, XMMWORD PTR [edi+112]
	movdqu xmm4, XMMWORD PTR [ebx+16]
	pshufd xmm5, xmm4, 0
	paddd xmm0, xmm5
	pshufd xmm5, xmm4, 85
	paddd xmm1, xmm5
	pshufd xmm5, xmm4, 170
	paddd xmm2, xmm5
	pshufd xmm5, xmm4, 255
	paddd xmm3, xmm5
	movdqa xmm4, xmm0
	punpckldq xmm4, xmm1
	punpckhdq xmm0, xmm1
	movdqa xmm5, xmm2
	punpckldq xmm5, xmm3
	punpckhdq xmm2, xmm3
	movdqa xmm1, xmm4
	punpcklqdq xmm1, xmm5
	punpckhqdq xmm4, xmm5
	movdqa xmm3, xmm0
	punpcklqdq xmm3, xmm2
	punpckhqdq xmm0, xmm2
	cmp ecx, 32
	jb 215f
	movdqu xmm6, XMMWORD PTR [esi+16]
	pxor xmm6, xmm1
	movdqu XMMWORD PTR [edx+16], xmm6
	jmp 216f
215:
	cmp ecx, 17
	jb 217f
	movdqu XMMWORD PTR [edi], xmm1
217:
216:
	cmp ecx, 96
	jb 218f
	movdqu xmm6, XMMWORD PTR [esi+80]
	pxor xmm6, xmm4
	movdqu XMMWORD PTR [edx+80], xmm6
	jmp 219f
218:
	cmp ecx, 81
	jb 220f
	movdqu XMMWORD PTR [edi], xmm4
220:
219:
	cmp ecx, 160
	jb 221f
	movdqu xmm6, XMMWORD PTR [esi+144]
	pxor xmm6, xmm3
	movdqu XMMWORD PTR [edx+144], xmm6
	jmp 222f
221:
	cmp ecx, 145
	jb 223f
	movdqu XMMWORD PTR [edi], xmm3
223:
222:
	cmp ecx, 224
	jb 224f
	movdqu xmm6, XMMWORD PTR [esi+208]
	pxor xmm6, xmm0
	movdqu XMMWORD PTR [edx+208], xmm6
	jmp 225f
224:
	cmp ecx, 209
	jb 226f
	movdqu XMMWORD PTR [edi], xmm0
226:
225:
	movdqu xmm0, XMMWORD PTR [edi+128]
	movdqu xmm1, XMMWORD PTR [edi+144]
	movdqu xmm2, XMMWORD PTR [edi+160]
	movdqu xmm3, XMMWORD PTR [edi+176]
	movdqu xmm4, XMMWORD PTR [ebx+32]
	pshufd xmm5, xmm4, 0
	paddd xmm0, xmm5
	pshufd xmm5, xmm4, 85
	paddd xmm1, xmm5
	pshufd xmm5, xmm4, 170
	paddd xmm2, xmm5
	pshufd xmm5, xmm4, 255
	paddd xmm3, xmm5
	movdqa xmm4, xmm0
	punpckldq xmm4, xmm1
	punpckhdq xmm0, xmm1
	movdqa xmm5, xmm2
	punpckldq xmm5, xmm3
	punpckhdq xmm2, xmm3
	movdqa xmm1, xmm4
	punpcklqdq xmm1, xmm5
	punpckhqdq xmm4, xmm5
	movdqa xmm3, xmm0
	punpcklqdq xmm3, xmm2
	punpckhqdq xmm0, xmm2
	cmp ecx, 48
	jb 227f
	movdqu xmm6, XMMWORD PTR [esi+32]
	pxor xmm6, xmm1
	movdqu XMMWORD PTR [edx+32], xmm6
	jmp 228f
227:
	cmp ecx, 33
	jb 229f
	movdqu XMMWORD PTR [edi], xmm1
229:
228:
	cmp ecx, 112
	jb 230f
	movdqu xmm6, XMMWORD PTR [esi+96]
	pxor xmm6, xmm4
	movdqu XMMWORD PTR [edx+96], xmm6
	jmp 231f
230:
	cmp ecx, 97
	jb 232f
	movdqu XMMWORD PTR [edi], xmm4
232:
231:
	cmp ecx, 176
	jb 233f
	movdqu xmm6, XMMWORD PTR [esi+160]
	pxor xmm6, xmm3
	movdqu XMMWORD PTR [edx+160], xmm6
	jmp 234f
233:
	cmp ecx, 161
	jb 235f
	movdqu XMMWORD PTR [edi], xmm3
235:
234:
	cmp ecx, 240
	jb 236f
	movdqu xmm6, XMMWORD PTR [esi+224]
	pxor xmm6, xmm0
	movdqu XMMWORD PTR [edx+224], xmm6
	jmp 237f
236:
	cmp ecx, 225
	jb 238f
	movdqu XMMWORD PTR [edi], xmm0
238:
237:
	movdqu xmm0, XMMWORD PTR [edi+192]
	movdqu xmm1, XMMWORD PTR [edi+208]
	movdqu xmm2, XMMWORD PTR [edi+224]
	movdqu xmm3, XMMWORD PTR [edi+240]
	movdqu xmm4, XMMWORD PTR [ebx+48]
	movdqu xmm5, XMMWORD PTR [edi+272]
	paddd xmm0, xmm5
	pshufd xmm5, xmm4, 85
	paddd xmm1, xmm5
	pshufd xmm5, xmm4, 170
	paddd xmm2, xmm5
	pshufd xmm5, xmm4, 255
	paddd xmm3, xmm5
	movdqa xmm4, xmm0
	punpckldq xmm4, xmm1
	punpckhdq xmm0, xmm1
	movdqa xmm5, xmm2
	punpckldq xmm5, xmm3
	punpckhdq xmm2, xmm3
	movdqa xmm1, xmm4
	punpcklqdq xmm1, xmm5
	punpckhqdq xmm4, xmm5
	movdqa xmm3, xmm0
	punpcklqdq xmm3, xmm2
	punpckhqdq xmm0, xmm2
	cmp ecx, 64
	jb 239f
	movdqu xmm6, XMMWORD PTR [esi+48]
	pxor xmm6, xmm1
	movdqu XMMWORD PTR [edx+48], xmm6
	jmp 240f
239:
	cmp ecx, 49
	jb 241f
	movdqu XMMWORD PTR [edi], xmm1
241:
240:
	cmp ecx, 128
	jb 242f
	movdqu xmm6, XMMWORD PTR [esi+112]
	pxor xmm6, xmm4
	movdqu XMMWORD PTR [edx+112], xmm6
	jmp 243f
242:
	cmp ecx, 113
	jb 244f
	movdqu XMMWORD PTR [edi], xmm4
244:
243:
	cmp ecx, 192
	jb 245f
	movdqu xmm6, XMMWORD PTR [esi+176]
	pxor xmm6, xmm3
	movdqu XMMWORD PTR [edx+176], xmm6
	jmp 246f
245:
	cmp ecx, 177
	jb 247f
	movdqu XMMWORD PTR [edi], xmm3
247:
246:
	cmp ecx, 256
	jb 248f
	movdqu xmm6, XMMWORD PTR [esi+240]
	pxor xmm6, xmm0
	movdqu XMMWORD PTR [edx+240], xmm6
	jmp 249f
248:
	cmp ecx, 241
	jb 250f
	movdqu XMMWORD PTR [edi], xmm0
250:
249:
	cmp ecx, 257
	jb 251f
	mov eax, DWORD PTR [ebx+48]
	add eax, 4
	mov DWORD PTR [ebx+48], eax
	add esi, 256
	add edx, 256
	sub ecx, 256
	cmp ecx, 65
251:
	jae 21b
	cmp ecx, 65
20:
	jb 252f
	mov eax, ecx
	and ecx, 15
	and eax, -16
	add esi, eax
	add edx, eax
	mov ebx, edi
	test ecx, ecx
	je 254f
255:
	movzx eax, BYTE PTR [esi]
	xor eax, DWORD PTR [ebx]
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	add ebx, 1
	sub ecx, 1
	jne 255b
254:
	jmp 253f
252:
	test ecx, ecx
	je 256f
	mov DWORD PTR [edi+272], ecx
	mov eax, ebx
	mov ebx, edx
	push edi
	push eax
	call {vg_chacha20_block}
	pop eax
	pop eax
	mov ecx, DWORD PTR [edi+272]
	mov edx, ebx
	mov ebx, edi
	cmp ecx, 16
	jb 257f
258:
	movdqu xmm4, XMMWORD PTR [esi]
	movdqu xmm5, XMMWORD PTR [ebx]
	pxor xmm4, xmm5
	movdqu XMMWORD PTR [edx], xmm4
	add esi, 16
	add edx, 16
	add ebx, 16
	sub ecx, 16
	cmp ecx, 16
	jae 258b
257:
	test ecx, ecx
	je 259f
260:
	movzx eax, BYTE PTR [esi]
	xor eax, DWORD PTR [ebx]
	mov BYTE PTR [edx], al
	add esi, 1
	add edx, 1
	add ebx, 1
	sub ecx, 1
	jne 260b
259:
256:
253:
	mov eax, edi
	mov ebx, DWORD PTR [eax+256]
	mov esi, DWORD PTR [eax+260]
	mov edi, DWORD PTR [eax+264]
	mov ebp, DWORD PTR [eax+268]
	ret
	.p2align 6
