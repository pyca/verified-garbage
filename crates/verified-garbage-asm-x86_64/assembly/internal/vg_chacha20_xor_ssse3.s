// The functions of `src/internal/vg_chacha20_xor_ssse3.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_xor_ssse3:
	movabs rax, 361421592464458498
	mov QWORD PTR [rcx+272], rax
	movabs rax, 940142975169071882
	mov QWORD PTR [rcx+280], rax
	movabs rax, 433757367256023043
	mov QWORD PTR [rcx+288], rax
	movabs rax, 1012478749960636427
	mov QWORD PTR [rcx+296], rax
	mov r11, r8
	sub r11, rsi
	cmp rdx, 65
	jb 20f
22:
	movdqu xmm4, XMMWORD PTR [rdi]
	pshufd xmm0, xmm4, 0
	movdqu XMMWORD PTR [rcx], xmm0
	pshufd xmm0, xmm4, 85
	movdqu XMMWORD PTR [rcx+16], xmm0
	pshufd xmm0, xmm4, 170
	movdqu XMMWORD PTR [rcx+32], xmm0
	pshufd xmm0, xmm4, 255
	movdqu XMMWORD PTR [rcx+48], xmm0
	movdqu xmm4, XMMWORD PTR [rdi+16]
	pshufd xmm0, xmm4, 0
	movdqu XMMWORD PTR [rcx+64], xmm0
	pshufd xmm0, xmm4, 85
	movdqu XMMWORD PTR [rcx+80], xmm0
	pshufd xmm0, xmm4, 170
	movdqu XMMWORD PTR [rcx+96], xmm0
	pshufd xmm0, xmm4, 255
	movdqu XMMWORD PTR [rcx+112], xmm0
	movdqu xmm4, XMMWORD PTR [rdi+32]
	pshufd xmm0, xmm4, 0
	movdqu XMMWORD PTR [rcx+128], xmm0
	pshufd xmm0, xmm4, 85
	movdqu XMMWORD PTR [rcx+144], xmm0
	pshufd xmm0, xmm4, 170
	movdqu XMMWORD PTR [rcx+160], xmm0
	pshufd xmm0, xmm4, 255
	movdqu XMMWORD PTR [rcx+176], xmm0
	movdqu xmm4, XMMWORD PTR [rdi+48]
	pshufd xmm0, xmm4, 0
	movdqu XMMWORD PTR [rcx+192], xmm0
	pshufd xmm0, xmm4, 85
	movdqu XMMWORD PTR [rcx+208], xmm0
	pshufd xmm0, xmm4, 170
	movdqu XMMWORD PTR [rcx+224], xmm0
	pshufd xmm0, xmm4, 255
	movdqu XMMWORD PTR [rcx+240], xmm0
	mov eax, DWORD PTR [rdi+48]
	mov DWORD PTR [rcx+192], eax
	mov DWORD PTR [rcx+256], eax
	add eax, 1
	mov DWORD PTR [rcx+196], eax
	mov DWORD PTR [rcx+260], eax
	add eax, 1
	mov DWORD PTR [rcx+200], eax
	mov DWORD PTR [rcx+264], eax
	add eax, 1
	mov DWORD PTR [rcx+204], eax
	mov DWORD PTR [rcx+268], eax
	add eax, 1
	movdqu xmm0, XMMWORD PTR [rcx]
	movdqu xmm1, XMMWORD PTR [rcx+16]
	movdqu xmm2, XMMWORD PTR [rcx+32]
	movdqu xmm3, XMMWORD PTR [rcx+48]
	movdqu xmm4, XMMWORD PTR [rcx+64]
	movdqu xmm5, XMMWORD PTR [rcx+80]
	movdqu xmm6, XMMWORD PTR [rcx+96]
	movdqu xmm7, XMMWORD PTR [rcx+112]
	movdqu xmm8, XMMWORD PTR [rcx+128]
	movdqu xmm9, XMMWORD PTR [rcx+144]
	movdqu xmm10, XMMWORD PTR [rcx+160]
	movdqu xmm11, XMMWORD PTR [rcx+176]
	movdqu xmm12, XMMWORD PTR [rcx+192]
	movdqu xmm13, XMMWORD PTR [rcx+208]
	movdqu xmm14, XMMWORD PTR [rcx+224]
	mov eax, 10
23:
	paddd xmm0, xmm4
	pxor xmm12, xmm0
	movdqu xmm15, XMMWORD PTR [rcx+272]
	pshufb xmm12, xmm15
	paddd xmm8, xmm12
	pxor xmm4, xmm8
	movdqa xmm15, xmm4
	pslld xmm4, 12
	psrld xmm15, 20
	por xmm4, xmm15
	paddd xmm0, xmm4
	pxor xmm12, xmm0
	movdqu xmm15, XMMWORD PTR [rcx+288]
	pshufb xmm12, xmm15
	paddd xmm8, xmm12
	pxor xmm4, xmm8
	movdqa xmm15, xmm4
	pslld xmm4, 7
	psrld xmm15, 25
	por xmm4, xmm15
	paddd xmm1, xmm5
	pxor xmm13, xmm1
	movdqu xmm15, XMMWORD PTR [rcx+272]
	pshufb xmm13, xmm15
	paddd xmm9, xmm13
	pxor xmm5, xmm9
	movdqa xmm15, xmm5
	pslld xmm5, 12
	psrld xmm15, 20
	por xmm5, xmm15
	paddd xmm1, xmm5
	pxor xmm13, xmm1
	movdqu xmm15, XMMWORD PTR [rcx+288]
	pshufb xmm13, xmm15
	paddd xmm9, xmm13
	pxor xmm5, xmm9
	movdqa xmm15, xmm5
	pslld xmm5, 7
	psrld xmm15, 25
	por xmm5, xmm15
	paddd xmm2, xmm6
	pxor xmm14, xmm2
	movdqu xmm15, XMMWORD PTR [rcx+272]
	pshufb xmm14, xmm15
	paddd xmm10, xmm14
	pxor xmm6, xmm10
	movdqa xmm15, xmm6
	pslld xmm6, 12
	psrld xmm15, 20
	por xmm6, xmm15
	paddd xmm2, xmm6
	pxor xmm14, xmm2
	movdqu xmm15, XMMWORD PTR [rcx+288]
	pshufb xmm14, xmm15
	paddd xmm10, xmm14
	pxor xmm6, xmm10
	movdqa xmm15, xmm6
	pslld xmm6, 7
	psrld xmm15, 25
	por xmm6, xmm15
	movdqu XMMWORD PTR [rcx+64], xmm4
	movdqu xmm4, XMMWORD PTR [rcx+240]
	paddd xmm3, xmm7
	pxor xmm4, xmm3
	movdqu xmm15, XMMWORD PTR [rcx+272]
	pshufb xmm4, xmm15
	paddd xmm11, xmm4
	pxor xmm7, xmm11
	movdqa xmm15, xmm7
	pslld xmm7, 12
	psrld xmm15, 20
	por xmm7, xmm15
	paddd xmm3, xmm7
	pxor xmm4, xmm3
	movdqu xmm15, XMMWORD PTR [rcx+288]
	pshufb xmm4, xmm15
	paddd xmm11, xmm4
	pxor xmm7, xmm11
	movdqa xmm15, xmm7
	pslld xmm7, 7
	psrld xmm15, 25
	por xmm7, xmm15
	paddd xmm0, xmm5
	pxor xmm4, xmm0
	movdqu xmm15, XMMWORD PTR [rcx+272]
	pshufb xmm4, xmm15
	paddd xmm10, xmm4
	pxor xmm5, xmm10
	movdqa xmm15, xmm5
	pslld xmm5, 12
	psrld xmm15, 20
	por xmm5, xmm15
	paddd xmm0, xmm5
	pxor xmm4, xmm0
	movdqu xmm15, XMMWORD PTR [rcx+288]
	pshufb xmm4, xmm15
	paddd xmm10, xmm4
	pxor xmm5, xmm10
	movdqa xmm15, xmm5
	pslld xmm5, 7
	psrld xmm15, 25
	por xmm5, xmm15
	paddd xmm1, xmm6
	pxor xmm12, xmm1
	movdqu xmm15, XMMWORD PTR [rcx+272]
	pshufb xmm12, xmm15
	paddd xmm11, xmm12
	pxor xmm6, xmm11
	movdqa xmm15, xmm6
	pslld xmm6, 12
	psrld xmm15, 20
	por xmm6, xmm15
	paddd xmm1, xmm6
	pxor xmm12, xmm1
	movdqu xmm15, XMMWORD PTR [rcx+288]
	pshufb xmm12, xmm15
	paddd xmm11, xmm12
	pxor xmm6, xmm11
	movdqa xmm15, xmm6
	pslld xmm6, 7
	psrld xmm15, 25
	por xmm6, xmm15
	paddd xmm2, xmm7
	pxor xmm13, xmm2
	movdqu xmm15, XMMWORD PTR [rcx+272]
	pshufb xmm13, xmm15
	paddd xmm8, xmm13
	pxor xmm7, xmm8
	movdqa xmm15, xmm7
	pslld xmm7, 12
	psrld xmm15, 20
	por xmm7, xmm15
	paddd xmm2, xmm7
	pxor xmm13, xmm2
	movdqu xmm15, XMMWORD PTR [rcx+288]
	pshufb xmm13, xmm15
	paddd xmm8, xmm13
	pxor xmm7, xmm8
	movdqa xmm15, xmm7
	pslld xmm7, 7
	psrld xmm15, 25
	por xmm7, xmm15
	movdqu XMMWORD PTR [rcx+240], xmm4
	movdqu xmm4, XMMWORD PTR [rcx+64]
	paddd xmm3, xmm4
	pxor xmm14, xmm3
	movdqu xmm15, XMMWORD PTR [rcx+272]
	pshufb xmm14, xmm15
	paddd xmm9, xmm14
	pxor xmm4, xmm9
	movdqa xmm15, xmm4
	pslld xmm4, 12
	psrld xmm15, 20
	por xmm4, xmm15
	paddd xmm3, xmm4
	pxor xmm14, xmm3
	movdqu xmm15, XMMWORD PTR [rcx+288]
	pshufb xmm14, xmm15
	paddd xmm9, xmm14
	pxor xmm4, xmm9
	movdqa xmm15, xmm4
	pslld xmm4, 7
	psrld xmm15, 25
	por xmm4, xmm15
	sub eax, 1
	jne 23b
	movdqu XMMWORD PTR [rcx], xmm0
	movdqu XMMWORD PTR [rcx+16], xmm1
	movdqu XMMWORD PTR [rcx+32], xmm2
	movdqu XMMWORD PTR [rcx+48], xmm3
	movdqu XMMWORD PTR [rcx+64], xmm4
	movdqu XMMWORD PTR [rcx+80], xmm5
	movdqu XMMWORD PTR [rcx+96], xmm6
	movdqu XMMWORD PTR [rcx+112], xmm7
	movdqu XMMWORD PTR [rcx+128], xmm8
	movdqu XMMWORD PTR [rcx+144], xmm9
	movdqu XMMWORD PTR [rcx+160], xmm10
	movdqu XMMWORD PTR [rcx+176], xmm11
	movdqu XMMWORD PTR [rcx+192], xmm12
	movdqu XMMWORD PTR [rcx+208], xmm13
	movdqu XMMWORD PTR [rcx+224], xmm14
	movdqu xmm0, XMMWORD PTR [rcx]
	movdqu xmm1, XMMWORD PTR [rcx+16]
	movdqu xmm2, XMMWORD PTR [rcx+32]
	movdqu xmm3, XMMWORD PTR [rcx+48]
	movdqu xmm4, XMMWORD PTR [rdi]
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
	cmp rdx, 16
	jb 24f
	movdqu xmm6, XMMWORD PTR [rsi]
	pxor xmm6, xmm1
	movdqu XMMWORD PTR [rsi+r11*1], xmm6
	jmp 25f
24:
	cmp rdx, 1
	jb 26f
	movdqu XMMWORD PTR [rcx], xmm1
	jmp 27f
26:
27:
25:
	cmp rdx, 80
	jb 28f
	movdqu xmm6, XMMWORD PTR [rsi+64]
	pxor xmm6, xmm4
	movdqu XMMWORD PTR [rsi+r11*1+64], xmm6
	jmp 29f
28:
	cmp rdx, 65
	jb 210f
	movdqu XMMWORD PTR [rcx], xmm4
	jmp 211f
210:
211:
29:
	cmp rdx, 144
	jb 212f
	movdqu xmm6, XMMWORD PTR [rsi+128]
	pxor xmm6, xmm3
	movdqu XMMWORD PTR [rsi+r11*1+128], xmm6
	jmp 213f
212:
	cmp rdx, 129
	jb 214f
	movdqu XMMWORD PTR [rcx], xmm3
	jmp 215f
214:
215:
213:
	cmp rdx, 208
	jb 216f
	movdqu xmm6, XMMWORD PTR [rsi+192]
	pxor xmm6, xmm0
	movdqu XMMWORD PTR [rsi+r11*1+192], xmm6
	jmp 217f
216:
	cmp rdx, 193
	jb 218f
	movdqu XMMWORD PTR [rcx], xmm0
	jmp 219f
218:
219:
217:
	movdqu xmm0, XMMWORD PTR [rcx+64]
	movdqu xmm1, XMMWORD PTR [rcx+80]
	movdqu xmm2, XMMWORD PTR [rcx+96]
	movdqu xmm3, XMMWORD PTR [rcx+112]
	movdqu xmm4, XMMWORD PTR [rdi+16]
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
	cmp rdx, 32
	jb 220f
	movdqu xmm6, XMMWORD PTR [rsi+16]
	pxor xmm6, xmm1
	movdqu XMMWORD PTR [rsi+r11*1+16], xmm6
	jmp 221f
220:
	cmp rdx, 17
	jb 222f
	movdqu XMMWORD PTR [rcx], xmm1
	jmp 223f
222:
223:
221:
	cmp rdx, 96
	jb 224f
	movdqu xmm6, XMMWORD PTR [rsi+80]
	pxor xmm6, xmm4
	movdqu XMMWORD PTR [rsi+r11*1+80], xmm6
	jmp 225f
224:
	cmp rdx, 81
	jb 226f
	movdqu XMMWORD PTR [rcx], xmm4
	jmp 227f
226:
227:
225:
	cmp rdx, 160
	jb 228f
	movdqu xmm6, XMMWORD PTR [rsi+144]
	pxor xmm6, xmm3
	movdqu XMMWORD PTR [rsi+r11*1+144], xmm6
	jmp 229f
228:
	cmp rdx, 145
	jb 230f
	movdqu XMMWORD PTR [rcx], xmm3
	jmp 231f
230:
231:
229:
	cmp rdx, 224
	jb 232f
	movdqu xmm6, XMMWORD PTR [rsi+208]
	pxor xmm6, xmm0
	movdqu XMMWORD PTR [rsi+r11*1+208], xmm6
	jmp 233f
232:
	cmp rdx, 209
	jb 234f
	movdqu XMMWORD PTR [rcx], xmm0
	jmp 235f
234:
235:
233:
	movdqu xmm0, XMMWORD PTR [rcx+128]
	movdqu xmm1, XMMWORD PTR [rcx+144]
	movdqu xmm2, XMMWORD PTR [rcx+160]
	movdqu xmm3, XMMWORD PTR [rcx+176]
	movdqu xmm4, XMMWORD PTR [rdi+32]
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
	cmp rdx, 48
	jb 236f
	movdqu xmm6, XMMWORD PTR [rsi+32]
	pxor xmm6, xmm1
	movdqu XMMWORD PTR [rsi+r11*1+32], xmm6
	jmp 237f
236:
	cmp rdx, 33
	jb 238f
	movdqu XMMWORD PTR [rcx], xmm1
	jmp 239f
238:
239:
237:
	cmp rdx, 112
	jb 240f
	movdqu xmm6, XMMWORD PTR [rsi+96]
	pxor xmm6, xmm4
	movdqu XMMWORD PTR [rsi+r11*1+96], xmm6
	jmp 241f
240:
	cmp rdx, 97
	jb 242f
	movdqu XMMWORD PTR [rcx], xmm4
	jmp 243f
242:
243:
241:
	cmp rdx, 176
	jb 244f
	movdqu xmm6, XMMWORD PTR [rsi+160]
	pxor xmm6, xmm3
	movdqu XMMWORD PTR [rsi+r11*1+160], xmm6
	jmp 245f
244:
	cmp rdx, 161
	jb 246f
	movdqu XMMWORD PTR [rcx], xmm3
	jmp 247f
246:
247:
245:
	cmp rdx, 240
	jb 248f
	movdqu xmm6, XMMWORD PTR [rsi+224]
	pxor xmm6, xmm0
	movdqu XMMWORD PTR [rsi+r11*1+224], xmm6
	jmp 249f
248:
	cmp rdx, 225
	jb 250f
	movdqu XMMWORD PTR [rcx], xmm0
	jmp 251f
250:
251:
249:
	movdqu xmm0, XMMWORD PTR [rcx+192]
	movdqu xmm1, XMMWORD PTR [rcx+208]
	movdqu xmm2, XMMWORD PTR [rcx+224]
	movdqu xmm3, XMMWORD PTR [rcx+240]
	movdqu xmm4, XMMWORD PTR [rdi+48]
	movdqu xmm5, XMMWORD PTR [rcx+256]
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
	cmp rdx, 64
	jb 252f
	movdqu xmm6, XMMWORD PTR [rsi+48]
	pxor xmm6, xmm1
	movdqu XMMWORD PTR [rsi+r11*1+48], xmm6
	jmp 253f
252:
	cmp rdx, 49
	jb 254f
	movdqu XMMWORD PTR [rcx], xmm1
	jmp 255f
254:
255:
253:
	cmp rdx, 128
	jb 256f
	movdqu xmm6, XMMWORD PTR [rsi+112]
	pxor xmm6, xmm4
	movdqu XMMWORD PTR [rsi+r11*1+112], xmm6
	jmp 257f
256:
	cmp rdx, 113
	jb 258f
	movdqu XMMWORD PTR [rcx], xmm4
	jmp 259f
258:
259:
257:
	cmp rdx, 192
	jb 260f
	movdqu xmm6, XMMWORD PTR [rsi+176]
	pxor xmm6, xmm3
	movdqu XMMWORD PTR [rsi+r11*1+176], xmm6
	jmp 261f
260:
	cmp rdx, 177
	jb 262f
	movdqu XMMWORD PTR [rcx], xmm3
	jmp 263f
262:
263:
261:
	cmp rdx, 256
	jb 264f
	movdqu xmm6, XMMWORD PTR [rsi+240]
	pxor xmm6, xmm0
	movdqu XMMWORD PTR [rsi+r11*1+240], xmm6
	jmp 265f
264:
	cmp rdx, 241
	jb 266f
	movdqu XMMWORD PTR [rcx], xmm0
	jmp 267f
266:
267:
265:
	cmp rdx, 257
	jb 268f
	mov eax, DWORD PTR [rdi+48]
	add eax, 4
	mov DWORD PTR [rdi+48], eax
	add rsi, 256
	sub rdx, 256
	jmp 269f
268:
	mov r9, rcx
	mov rax, rdx
	and rax, -16
	add rsi, rax
	and rdx, 15
	mov r10, r11
	add r10, rsi
	mov ecx, 0
	mov rax, rdx
	shr rax, 3
	je 270f
272:
	mov r8, QWORD PTR [rsi+rcx*1]
	xor r8, QWORD PTR [r9+rcx*1]
	mov QWORD PTR [r10+rcx*1], r8
	add rcx, 8
	sub rax, 1
	jne 272b
	jmp 271f
270:
271:
	cmp rcx, rdx
	je 273f
275:
	movzx eax, BYTE PTR [rsi+rcx*1]
	movzx r8d, BYTE PTR [r9+rcx*1]
	xor rax, r8
	mov BYTE PTR [r10+rcx*1], al
	add rcx, 1
	cmp rcx, rdx
	jne 275b
	jmp 274f
273:
274:
	mov rcx, r9
	add rsi, rdx
	mov edx, 0
269:
	cmp rdx, 65
	jae 22b
	jmp 21f
20:
21:
	test rdx, rdx
	je 276f
	mov r8, r11
	add r8, rsi
	call {vg_chacha20_xor}
	jmp 277f
276:
	mov rsi, rcx
277:
	ret
	.p2align 6
