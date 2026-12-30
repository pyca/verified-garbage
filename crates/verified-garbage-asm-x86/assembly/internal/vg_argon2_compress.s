// The functions of `src/internal/vg_argon2_compress.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_argon2_compress:
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+2048], esi
	mov esi, eax
	mov ecx, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+8]
	mov eax, 64
20:
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm1, XMMWORD PTR [edx]
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [esi], xmm0
	movdqu XMMWORD PTR [esi+1024], xmm0
	add ecx, 16
	add edx, 16
	add esi, 16
	sub eax, 1
	jne 20b
	lea esp, [esp-12]
	stmxcsr DWORD PTR [esp+4]
	mov eax, 8127
	mov DWORD PTR [esp], eax
	ldmxcsr DWORD PTR [esp]
	lfence
	mov eax, 8
21:
	movdqu xmm0, XMMWORD PTR [esi]
	movdqu xmm1, XMMWORD PTR [esi+32]
	movdqu xmm2, XMMWORD PTR [esi+64]
	movdqu xmm3, XMMWORD PTR [esi+96]
	movdqa xmm4, xmm0
	pmuludq xmm4, xmm1
	paddq xmm0, xmm1
	paddq xmm4, xmm4
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	movdqa xmm4, xmm2
	pmuludq xmm4, xmm3
	paddq xmm2, xmm3
	paddq xmm4, xmm4
	paddq xmm2, xmm4
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movdqa xmm4, xmm0
	pmuludq xmm4, xmm1
	paddq xmm0, xmm1
	paddq xmm4, xmm4
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	movdqa xmm4, xmm2
	pmuludq xmm4, xmm3
	paddq xmm2, xmm3
	paddq xmm4, xmm4
	paddq xmm2, xmm4
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu XMMWORD PTR [esi+32], xmm1
	movdqu XMMWORD PTR [esi+96], xmm3
	movdqu xmm6, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+48]
	movdqu xmm7, XMMWORD PTR [esi+80]
	movdqu xmm3, XMMWORD PTR [esi+112]
	movdqa xmm4, xmm6
	pmuludq xmm4, xmm1
	paddq xmm6, xmm1
	paddq xmm4, xmm4
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	movdqa xmm4, xmm7
	pmuludq xmm4, xmm3
	paddq xmm7, xmm3
	paddq xmm4, xmm4
	paddq xmm7, xmm4
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movdqa xmm4, xmm6
	pmuludq xmm4, xmm1
	paddq xmm6, xmm1
	paddq xmm4, xmm4
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	movdqa xmm4, xmm7
	pmuludq xmm4, xmm3
	paddq xmm7, xmm3
	paddq xmm4, xmm4
	paddq xmm7, xmm4
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu XMMWORD PTR [esi+16], xmm6
	movdqu xmm6, XMMWORD PTR [esi+32]
	pshufd xmm6, xmm6, 78
	movdqa xmm5, xmm6
	punpcklqdq xmm5, xmm1
	punpckhqdq xmm1, xmm6
	movdqa xmm6, xmm5
	movdqu XMMWORD PTR [esi+32], xmm1
	movdqa xmm1, xmm6
	movdqu xmm6, XMMWORD PTR [esi+96]
	pshufd xmm6, xmm6, 78
	movdqa xmm5, xmm6
	punpcklqdq xmm5, xmm3
	punpckhqdq xmm3, xmm6
	movdqa xmm6, xmm5
	movdqu XMMWORD PTR [esi+96], xmm6
	movdqa xmm4, xmm0
	pmuludq xmm4, xmm1
	paddq xmm0, xmm1
	paddq xmm4, xmm4
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	movdqa xmm4, xmm7
	pmuludq xmm4, xmm3
	paddq xmm7, xmm3
	paddq xmm4, xmm4
	paddq xmm7, xmm4
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movdqa xmm4, xmm0
	pmuludq xmm4, xmm1
	paddq xmm0, xmm1
	paddq xmm4, xmm4
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	movdqa xmm4, xmm7
	pmuludq xmm4, xmm3
	paddq xmm7, xmm3
	paddq xmm4, xmm4
	paddq xmm7, xmm4
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm0
	movdqu XMMWORD PTR [esi+80], xmm7
	movdqa xmm0, xmm1
	movdqa xmm7, xmm3
	movdqu xmm6, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	movdqu xmm3, XMMWORD PTR [esi+96]
	movdqa xmm4, xmm6
	pmuludq xmm4, xmm1
	paddq xmm6, xmm1
	paddq xmm4, xmm4
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	movdqa xmm4, xmm2
	pmuludq xmm4, xmm3
	paddq xmm2, xmm3
	paddq xmm4, xmm4
	paddq xmm2, xmm4
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movdqa xmm4, xmm6
	pmuludq xmm4, xmm1
	paddq xmm6, xmm1
	paddq xmm4, xmm4
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	movdqa xmm4, xmm2
	pmuludq xmm4, xmm3
	paddq xmm2, xmm3
	paddq xmm4, xmm4
	paddq xmm2, xmm4
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu XMMWORD PTR [esi+16], xmm6
	movdqu XMMWORD PTR [esi+64], xmm2
	pshufd xmm1, xmm1, 78
	movdqa xmm5, xmm1
	punpcklqdq xmm5, xmm0
	punpckhqdq xmm0, xmm1
	movdqa xmm1, xmm5
	movdqu XMMWORD PTR [esi+32], xmm1
	movdqu XMMWORD PTR [esi+48], xmm0
	pshufd xmm7, xmm7, 78
	movdqa xmm5, xmm7
	punpcklqdq xmm5, xmm3
	punpckhqdq xmm3, xmm7
	movdqa xmm7, xmm5
	movdqu XMMWORD PTR [esi+96], xmm7
	movdqu XMMWORD PTR [esi+112], xmm3
	add esi, 128
	sub eax, 1
	jne 21b
	sub esi, 1024
	mov eax, 8
22:
	movdqu xmm0, XMMWORD PTR [esi]
	movdqu xmm1, XMMWORD PTR [esi+256]
	movdqu xmm2, XMMWORD PTR [esi+512]
	movdqu xmm3, XMMWORD PTR [esi+768]
	movdqa xmm4, xmm0
	pmuludq xmm4, xmm1
	paddq xmm0, xmm1
	paddq xmm4, xmm4
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	movdqa xmm4, xmm2
	pmuludq xmm4, xmm3
	paddq xmm2, xmm3
	paddq xmm4, xmm4
	paddq xmm2, xmm4
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movdqa xmm4, xmm0
	pmuludq xmm4, xmm1
	paddq xmm0, xmm1
	paddq xmm4, xmm4
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	movdqa xmm4, xmm2
	pmuludq xmm4, xmm3
	paddq xmm2, xmm3
	paddq xmm4, xmm4
	paddq xmm2, xmm4
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu XMMWORD PTR [esi+256], xmm1
	movdqu XMMWORD PTR [esi+768], xmm3
	movdqu xmm6, XMMWORD PTR [esi+128]
	movdqu xmm1, XMMWORD PTR [esi+384]
	movdqu xmm7, XMMWORD PTR [esi+640]
	movdqu xmm3, XMMWORD PTR [esi+896]
	movdqa xmm4, xmm6
	pmuludq xmm4, xmm1
	paddq xmm6, xmm1
	paddq xmm4, xmm4
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	movdqa xmm4, xmm7
	pmuludq xmm4, xmm3
	paddq xmm7, xmm3
	paddq xmm4, xmm4
	paddq xmm7, xmm4
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movdqa xmm4, xmm6
	pmuludq xmm4, xmm1
	paddq xmm6, xmm1
	paddq xmm4, xmm4
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	movdqa xmm4, xmm7
	pmuludq xmm4, xmm3
	paddq xmm7, xmm3
	paddq xmm4, xmm4
	paddq xmm7, xmm4
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu XMMWORD PTR [esi+128], xmm6
	movdqu xmm6, XMMWORD PTR [esi+256]
	pshufd xmm6, xmm6, 78
	movdqa xmm5, xmm6
	punpcklqdq xmm5, xmm1
	punpckhqdq xmm1, xmm6
	movdqa xmm6, xmm5
	movdqu XMMWORD PTR [esi+256], xmm1
	movdqa xmm1, xmm6
	movdqu xmm6, XMMWORD PTR [esi+768]
	pshufd xmm6, xmm6, 78
	movdqa xmm5, xmm6
	punpcklqdq xmm5, xmm3
	punpckhqdq xmm3, xmm6
	movdqa xmm6, xmm5
	movdqu XMMWORD PTR [esi+768], xmm6
	movdqa xmm4, xmm0
	pmuludq xmm4, xmm1
	paddq xmm0, xmm1
	paddq xmm4, xmm4
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	movdqa xmm4, xmm7
	pmuludq xmm4, xmm3
	paddq xmm7, xmm3
	paddq xmm4, xmm4
	paddq xmm7, xmm4
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movdqa xmm4, xmm0
	pmuludq xmm4, xmm1
	paddq xmm0, xmm1
	paddq xmm4, xmm4
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	movdqa xmm4, xmm7
	pmuludq xmm4, xmm3
	paddq xmm7, xmm3
	paddq xmm4, xmm4
	paddq xmm7, xmm4
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm0
	movdqu XMMWORD PTR [esi+640], xmm7
	movdqa xmm0, xmm1
	movdqa xmm7, xmm3
	movdqu xmm6, XMMWORD PTR [esi+128]
	movdqu xmm1, XMMWORD PTR [esi+256]
	movdqu xmm3, XMMWORD PTR [esi+768]
	movdqa xmm4, xmm6
	pmuludq xmm4, xmm1
	paddq xmm6, xmm1
	paddq xmm4, xmm4
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	movdqa xmm4, xmm2
	pmuludq xmm4, xmm3
	paddq xmm2, xmm3
	paddq xmm4, xmm4
	paddq xmm2, xmm4
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movdqa xmm4, xmm6
	pmuludq xmm4, xmm1
	paddq xmm6, xmm1
	paddq xmm4, xmm4
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	movdqa xmm4, xmm2
	pmuludq xmm4, xmm3
	paddq xmm2, xmm3
	paddq xmm4, xmm4
	paddq xmm2, xmm4
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu XMMWORD PTR [esi+128], xmm6
	movdqu XMMWORD PTR [esi+512], xmm2
	pshufd xmm1, xmm1, 78
	movdqa xmm5, xmm1
	punpcklqdq xmm5, xmm0
	punpckhqdq xmm0, xmm1
	movdqa xmm1, xmm5
	movdqu XMMWORD PTR [esi+256], xmm1
	movdqu XMMWORD PTR [esi+384], xmm0
	pshufd xmm7, xmm7, 78
	movdqa xmm5, xmm7
	punpcklqdq xmm5, xmm3
	punpckhqdq xmm3, xmm7
	movdqa xmm7, xmm5
	movdqu XMMWORD PTR [esi+768], xmm7
	movdqu XMMWORD PTR [esi+896], xmm3
	add esi, 16
	sub eax, 1
	jne 22b
	lfence
	ldmxcsr DWORD PTR [esp+4]
	lea esp, [esp+12]
	sub esi, 1152
	mov ecx, DWORD PTR [esp+12]
	mov eax, 64
23:
	movdqu xmm0, XMMWORD PTR [esi+1024]
	movdqu xmm1, XMMWORD PTR [esi]
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [ecx], xmm0
	add ecx, 16
	add esi, 16
	sub eax, 1
	jne 23b
	mov esi, DWORD PTR [esi+1024]
	ret
	.p2align 6
