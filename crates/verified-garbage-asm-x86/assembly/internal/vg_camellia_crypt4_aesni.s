// The functions of `src/internal/vg_camellia_crypt4_aesni.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_crypt4_aesni:
	movdqu xmm0, XMMWORD PTR [edi+592]
	movdqu xmm1, XMMWORD PTR [edi+576]
	movdqu xmm2, XMMWORD PTR [ebx+16]
	pshufb xmm1, xmm2
	pshufb xmm0, xmm2
	movdqa xmm3, xmm1
	punpckhqdq xmm3, xmm0
	punpcklqdq xmm1, xmm0
	movdqa xmm4, xmm7
	pand xmm4, xmm1
	psrld xmm1, 4
	pand xmm1, xmm7
	movdqu xmm5, XMMWORD PTR [ebx+48]
	pshufb xmm5, xmm4
	movdqu xmm6, XMMWORD PTR [ebx+32]
	pand xmm4, xmm6
	pand xmm6, xmm1
	movdqu xmm2, XMMWORD PTR [ebx+64]
	pshufb xmm2, xmm1
	pxor xmm5, xmm2
	movdqu xmm0, XMMWORD PTR [ebx+80]
	pshufb xmm0, xmm4
	pxor xmm5, xmm0
	movdqu xmm1, XMMWORD PTR [ebx+96]
	pshufb xmm1, xmm6
	pxor xmm5, xmm1
	movq xmm4, QWORD PTR [esi]
	punpcklqdq xmm4, xmm4
	pxor xmm5, xmm4
	movdqu XMMWORD PTR [edi+512], xmm5
	movdqa xmm0, xmm7
	pand xmm0, xmm3
	psrld xmm3, 4
	pand xmm3, xmm7
	movdqu xmm2, XMMWORD PTR [ebx+48]
	pshufb xmm2, xmm0
	movdqu xmm6, XMMWORD PTR [ebx+32]
	pand xmm0, xmm6
	pand xmm6, xmm3
	movdqu xmm1, XMMWORD PTR [edi+608]
	movdqu xmm4, XMMWORD PTR [edi+624]
	movdqu xmm5, XMMWORD PTR [ebx+64]
	pshufb xmm5, xmm3
	pxor xmm2, xmm5
	movdqu xmm3, XMMWORD PTR [ebx+16]
	pshufb xmm1, xmm3
	pshufb xmm4, xmm3
	movdqu xmm3, XMMWORD PTR [ebx+80]
	pshufb xmm3, xmm0
	pxor xmm2, xmm3
	movdqu xmm0, XMMWORD PTR [ebx+96]
	pshufb xmm0, xmm6
	pxor xmm2, xmm0
	movq xmm6, QWORD PTR [esi+8]
	punpcklqdq xmm6, xmm6
	pxor xmm2, xmm6
	movdqu XMMWORD PTR [edi+528], xmm2
	movdqa xmm3, xmm1
	punpckhqdq xmm3, xmm4
	punpcklqdq xmm1, xmm4
	movdqa xmm4, xmm7
	pand xmm4, xmm1
	psrld xmm1, 4
	pand xmm1, xmm7
	movdqu xmm6, XMMWORD PTR [ebx+48]
	pshufb xmm6, xmm4
	movdqu xmm0, XMMWORD PTR [ebx+32]
	pand xmm4, xmm0
	pand xmm0, xmm1
	movdqu xmm5, XMMWORD PTR [ebx+64]
	pshufb xmm5, xmm1
	pxor xmm6, xmm5
	movdqu xmm1, XMMWORD PTR [ebx+80]
	pshufb xmm1, xmm4
	pxor xmm6, xmm1
	movdqu xmm4, XMMWORD PTR [ebx+96]
	pshufb xmm4, xmm0
	pxor xmm6, xmm4
	movq xmm0, QWORD PTR [esi]
	punpcklqdq xmm0, xmm0
	pxor xmm6, xmm0
	movdqu XMMWORD PTR [edi+544], xmm6
	movdqa xmm1, xmm7
	pand xmm1, xmm3
	psrld xmm3, 4
	pand xmm3, xmm7
	movdqu xmm5, XMMWORD PTR [ebx+48]
	pshufb xmm5, xmm1
	movdqu xmm0, XMMWORD PTR [ebx+32]
	pand xmm1, xmm0
	pand xmm0, xmm3
	movdqu xmm4, XMMWORD PTR [ebx+64]
	pshufb xmm4, xmm3
	pxor xmm5, xmm4
	movdqu xmm3, XMMWORD PTR [ebx+80]
	pshufb xmm3, xmm1
	pxor xmm5, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+96]
	pshufb xmm2, xmm0
	pxor xmm5, xmm2
	movq xmm0, QWORD PTR [esi+8]
	punpcklqdq xmm0, xmm0
	pxor xmm5, xmm0
	movdqu XMMWORD PTR [edi+560], xmm5
20:
	movdqu xmm0, XMMWORD PTR [edi+512]
	aesenclast xmm0, xmm7
	movdqu xmm1, XMMWORD PTR [edi+528]
	movdqa xmm2, xmm7
	pand xmm2, xmm0
	psrld xmm0, 4
	pand xmm0, xmm7
	movdqu xmm3, XMMWORD PTR [ebx+272]
	pshufb xmm3, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+240]
	pshufb xmm4, xmm2
	movdqu xmm5, XMMWORD PTR [ebx+288]
	pshufb xmm5, xmm0
	pxor xmm3, xmm5
	movdqu xmm6, XMMWORD PTR [ebx+256]
	pshufb xmm6, xmm0
	pxor xmm4, xmm6
	movdqu xmm5, XMMWORD PTR [ebx+432]
	movdqa xmm6, xmm3
	pshufb xmm6, xmm5
	pxor xmm1, xmm6
	movdqu xmm5, XMMWORD PTR [ebx+448]
	pshufb xmm3, xmm5
	pxor xmm1, xmm3
	movdqu xmm5, XMMWORD PTR [ebx+208]
	pshufb xmm5, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+176]
	pshufb xmm3, xmm2
	movdqu xmm2, XMMWORD PTR [ebx+224]
	pshufb xmm2, xmm0
	pxor xmm5, xmm2
	movdqu xmm2, XMMWORD PTR [ebx+192]
	pshufb xmm2, xmm0
	pxor xmm3, xmm2
	movdqu xmm0, XMMWORD PTR [ebx+400]
	movdqa xmm2, xmm4
	pshufb xmm2, xmm0
	pxor xmm1, xmm2
	movdqu xmm0, XMMWORD PTR [ebx+416]
	pshufb xmm4, xmm0
	pxor xmm1, xmm4
	movdqu xmm0, XMMWORD PTR [ebx+368]
	movdqa xmm4, xmm5
	pshufb xmm4, xmm0
	pxor xmm1, xmm4
	movdqu xmm0, XMMWORD PTR [ebx+384]
	pshufb xmm5, xmm0
	pxor xmm1, xmm5
	movdqu xmm0, XMMWORD PTR [edi+544]
	movdqu xmm6, XMMWORD PTR [ebx+304]
	movdqa xmm2, xmm3
	pshufb xmm2, xmm6
	pxor xmm1, xmm2
	movdqu xmm6, XMMWORD PTR [ebx+320]
	movdqa xmm5, xmm3
	pshufb xmm5, xmm6
	pxor xmm1, xmm5
	movdqu xmm6, XMMWORD PTR [ebx+336]
	movdqa xmm4, xmm3
	pshufb xmm4, xmm6
	pxor xmm1, xmm4
	movdqu xmm6, XMMWORD PTR [ebx+352]
	pshufb xmm3, xmm6
	pxor xmm1, xmm3
	aesenclast xmm0, xmm7
	movdqu xmm6, XMMWORD PTR [edi+560]
	movdqa xmm2, xmm7
	pand xmm2, xmm0
	psrld xmm0, 4
	pand xmm0, xmm7
	movdqu xmm3, XMMWORD PTR [ebx+272]
	pshufb xmm3, xmm2
	movdqu xmm5, XMMWORD PTR [ebx+288]
	pshufb xmm5, xmm0
	pxor xmm3, xmm5
	movdqu xmm4, XMMWORD PTR [ebx+432]
	movdqa xmm5, xmm3
	pshufb xmm5, xmm4
	pxor xmm6, xmm5
	movdqu xmm4, XMMWORD PTR [ebx+448]
	pshufb xmm3, xmm4
	pxor xmm6, xmm3
	movdqu xmm4, XMMWORD PTR [ebx+240]
	pshufb xmm4, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+256]
	pshufb xmm3, xmm0
	pxor xmm4, xmm3
	movdqu xmm5, XMMWORD PTR [ebx+400]
	movdqa xmm3, xmm4
	pshufb xmm3, xmm5
	pxor xmm6, xmm3
	movdqu xmm5, XMMWORD PTR [ebx+416]
	pshufb xmm4, xmm5
	pxor xmm6, xmm4
	movdqu xmm5, XMMWORD PTR [ebx+208]
	pshufb xmm5, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+224]
	pshufb xmm4, xmm0
	pxor xmm5, xmm4
	movdqu xmm3, XMMWORD PTR [ebx+176]
	pshufb xmm3, xmm2
	movdqu xmm2, XMMWORD PTR [ebx+192]
	pshufb xmm2, xmm0
	pxor xmm3, xmm2
	movdqu xmm0, XMMWORD PTR [ebx+368]
	movdqa xmm2, xmm5
	pshufb xmm2, xmm0
	pxor xmm6, xmm2
	movdqu xmm0, XMMWORD PTR [ebx+384]
	pshufb xmm5, xmm0
	pxor xmm6, xmm5
	movdqu xmm0, XMMWORD PTR [ebx+304]
	movdqa xmm4, xmm3
	pshufb xmm4, xmm0
	pxor xmm6, xmm4
	movdqu xmm0, XMMWORD PTR [ebx+320]
	movdqa xmm5, xmm3
	pshufb xmm5, xmm0
	pxor xmm6, xmm5
	movdqu xmm0, XMMWORD PTR [ebx+336]
	movdqa xmm2, xmm3
	pshufb xmm2, xmm0
	pxor xmm6, xmm2
	movdqu xmm0, XMMWORD PTR [ebx+352]
	pshufb xmm3, xmm0
	pxor xmm6, xmm3
	movdqu XMMWORD PTR [edi+528], xmm1
	movdqu XMMWORD PTR [edi+560], xmm6
	aesenclast xmm1, xmm7
	movdqu xmm0, XMMWORD PTR [edi+512]
	movq xmm3, QWORD PTR [esi+16]
	punpcklqdq xmm3, xmm3
	pxor xmm0, xmm3
	movdqa xmm4, xmm7
	pand xmm4, xmm1
	psrld xmm1, 4
	pand xmm1, xmm7
	movdqu xmm5, XMMWORD PTR [ebx+272]
	pshufb xmm5, xmm4
	movdqu xmm2, XMMWORD PTR [ebx+288]
	pshufb xmm2, xmm1
	pxor xmm5, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+432]
	movdqa xmm2, xmm5
	pshufb xmm2, xmm3
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+448]
	pshufb xmm5, xmm3
	pxor xmm0, xmm5
	movdqu xmm3, XMMWORD PTR [ebx+240]
	pshufb xmm3, xmm4
	movdqu xmm5, XMMWORD PTR [ebx+256]
	pshufb xmm5, xmm1
	pxor xmm3, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+400]
	movdqa xmm5, xmm3
	pshufb xmm5, xmm2
	pxor xmm0, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+416]
	pshufb xmm3, xmm2
	pxor xmm0, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+176]
	pshufb xmm2, xmm4
	movdqu xmm3, XMMWORD PTR [ebx+208]
	pshufb xmm3, xmm4
	movdqu xmm4, XMMWORD PTR [ebx+224]
	pshufb xmm4, xmm1
	pxor xmm3, xmm4
	movdqu xmm4, XMMWORD PTR [ebx+192]
	pshufb xmm4, xmm1
	pxor xmm2, xmm4
	movdqu xmm1, XMMWORD PTR [ebx+368]
	movdqa xmm4, xmm3
	pshufb xmm4, xmm1
	pxor xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [ebx+384]
	pshufb xmm3, xmm1
	pxor xmm0, xmm3
	movdqu xmm1, XMMWORD PTR [ebx+304]
	movdqa xmm5, xmm2
	pshufb xmm5, xmm1
	pxor xmm0, xmm5
	movdqu xmm1, XMMWORD PTR [ebx+320]
	movdqa xmm3, xmm2
	pshufb xmm3, xmm1
	pxor xmm0, xmm3
	movdqu xmm1, XMMWORD PTR [ebx+336]
	movdqa xmm5, xmm2
	pshufb xmm5, xmm1
	pxor xmm0, xmm5
	movdqu xmm1, XMMWORD PTR [ebx+352]
	pshufb xmm2, xmm1
	pxor xmm0, xmm2
	aesenclast xmm6, xmm7
	movdqu xmm1, XMMWORD PTR [edi+544]
	movq xmm2, QWORD PTR [esi+16]
	punpcklqdq xmm2, xmm2
	pxor xmm1, xmm2
	movdqa xmm2, xmm7
	pand xmm2, xmm6
	psrld xmm6, 4
	pand xmm6, xmm7
	movdqu xmm4, XMMWORD PTR [ebx+272]
	pshufb xmm4, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+288]
	pshufb xmm3, xmm6
	pxor xmm4, xmm3
	movdqu xmm5, XMMWORD PTR [ebx+432]
	movdqa xmm3, xmm4
	pshufb xmm3, xmm5
	pxor xmm1, xmm3
	movdqu xmm5, XMMWORD PTR [ebx+448]
	pshufb xmm4, xmm5
	pxor xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [ebx+240]
	pshufb xmm5, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+256]
	pshufb xmm4, xmm6
	pxor xmm5, xmm4
	movdqu xmm3, XMMWORD PTR [ebx+400]
	movdqa xmm4, xmm5
	pshufb xmm4, xmm3
	pxor xmm1, xmm4
	movdqu xmm3, XMMWORD PTR [ebx+416]
	pshufb xmm5, xmm3
	pxor xmm1, xmm5
	movdqu xmm3, XMMWORD PTR [ebx+208]
	pshufb xmm3, xmm2
	movdqu xmm5, XMMWORD PTR [ebx+176]
	pshufb xmm5, xmm2
	movdqu xmm2, XMMWORD PTR [ebx+224]
	pshufb xmm2, xmm6
	pxor xmm3, xmm2
	movdqu xmm2, XMMWORD PTR [ebx+192]
	pshufb xmm2, xmm6
	pxor xmm5, xmm2
	movdqu xmm6, XMMWORD PTR [ebx+368]
	movdqa xmm2, xmm3
	pshufb xmm2, xmm6
	pxor xmm1, xmm2
	movdqu xmm6, XMMWORD PTR [ebx+384]
	pshufb xmm3, xmm6
	pxor xmm1, xmm3
	movdqu xmm6, XMMWORD PTR [ebx+304]
	movdqa xmm4, xmm5
	pshufb xmm4, xmm6
	pxor xmm1, xmm4
	movdqu xmm6, XMMWORD PTR [ebx+320]
	movdqa xmm3, xmm5
	pshufb xmm3, xmm6
	pxor xmm1, xmm3
	movdqu xmm6, XMMWORD PTR [ebx+336]
	movdqa xmm2, xmm5
	pshufb xmm2, xmm6
	pxor xmm1, xmm2
	movdqu xmm6, XMMWORD PTR [ebx+352]
	pshufb xmm5, xmm6
	pxor xmm1, xmm5
	movdqu XMMWORD PTR [edi+512], xmm0
	movdqu XMMWORD PTR [edi+544], xmm1
	movdqu xmm6, XMMWORD PTR [edi+528]
	aesenclast xmm0, xmm7
	movdqa xmm5, xmm7
	pand xmm5, xmm0
	psrld xmm0, 4
	pand xmm0, xmm7
	movq xmm3, QWORD PTR [esi+24]
	punpcklqdq xmm3, xmm3
	pxor xmm6, xmm3
	movdqu xmm4, XMMWORD PTR [ebx+272]
	pshufb xmm4, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+288]
	pshufb xmm2, xmm0
	pxor xmm4, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+432]
	movdqa xmm2, xmm4
	pshufb xmm2, xmm3
	pxor xmm6, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+448]
	pshufb xmm4, xmm3
	pxor xmm6, xmm4
	movdqu xmm3, XMMWORD PTR [ebx+240]
	pshufb xmm3, xmm5
	movdqu xmm4, XMMWORD PTR [ebx+256]
	pshufb xmm4, xmm0
	pxor xmm3, xmm4
	movdqu xmm2, XMMWORD PTR [ebx+400]
	movdqa xmm4, xmm3
	pshufb xmm4, xmm2
	pxor xmm6, xmm4
	movdqu xmm2, XMMWORD PTR [ebx+416]
	pshufb xmm3, xmm2
	pxor xmm6, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+176]
	pshufb xmm2, xmm5
	movdqu xmm3, XMMWORD PTR [ebx+208]
	pshufb xmm3, xmm5
	movdqu xmm5, XMMWORD PTR [ebx+224]
	pshufb xmm5, xmm0
	pxor xmm3, xmm5
	movdqu xmm5, XMMWORD PTR [ebx+192]
	pshufb xmm5, xmm0
	pxor xmm2, xmm5
	movdqu xmm0, XMMWORD PTR [ebx+368]
	movdqa xmm5, xmm3
	pshufb xmm5, xmm0
	pxor xmm6, xmm5
	movdqu xmm0, XMMWORD PTR [ebx+384]
	pshufb xmm3, xmm0
	pxor xmm6, xmm3
	movdqu xmm0, XMMWORD PTR [ebx+304]
	movdqa xmm4, xmm2
	pshufb xmm4, xmm0
	pxor xmm6, xmm4
	movdqu xmm0, XMMWORD PTR [ebx+320]
	movdqa xmm3, xmm2
	pshufb xmm3, xmm0
	pxor xmm6, xmm3
	movdqu xmm0, XMMWORD PTR [ebx+336]
	movdqa xmm4, xmm2
	pshufb xmm4, xmm0
	pxor xmm6, xmm4
	movdqu xmm0, XMMWORD PTR [ebx+352]
	pshufb xmm2, xmm0
	pxor xmm6, xmm2
	aesenclast xmm1, xmm7
	movdqu xmm0, XMMWORD PTR [edi+560]
	movdqa xmm2, xmm7
	pand xmm2, xmm1
	psrld xmm1, 4
	pand xmm1, xmm7
	movq xmm5, QWORD PTR [esi+24]
	punpcklqdq xmm5, xmm5
	pxor xmm0, xmm5
	movdqu xmm3, XMMWORD PTR [ebx+272]
	pshufb xmm3, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+288]
	pshufb xmm4, xmm1
	pxor xmm3, xmm4
	movdqu xmm5, XMMWORD PTR [ebx+432]
	movdqa xmm4, xmm3
	pshufb xmm4, xmm5
	pxor xmm0, xmm4
	movdqu xmm5, XMMWORD PTR [ebx+448]
	pshufb xmm3, xmm5
	pxor xmm0, xmm3
	movdqu xmm5, XMMWORD PTR [ebx+240]
	pshufb xmm5, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+256]
	pshufb xmm3, xmm1
	pxor xmm5, xmm3
	movdqu xmm4, XMMWORD PTR [ebx+400]
	movdqa xmm3, xmm5
	pshufb xmm3, xmm4
	pxor xmm0, xmm3
	movdqu xmm4, XMMWORD PTR [ebx+416]
	pshufb xmm5, xmm4
	pxor xmm0, xmm5
	movdqu xmm4, XMMWORD PTR [ebx+208]
	pshufb xmm4, xmm2
	movdqu xmm5, XMMWORD PTR [ebx+224]
	pshufb xmm5, xmm1
	pxor xmm4, xmm5
	movdqu xmm3, XMMWORD PTR [ebx+176]
	pshufb xmm3, xmm2
	movdqu xmm2, XMMWORD PTR [ebx+192]
	pshufb xmm2, xmm1
	pxor xmm3, xmm2
	movdqu xmm1, XMMWORD PTR [ebx+368]
	movdqa xmm2, xmm4
	pshufb xmm2, xmm1
	pxor xmm0, xmm2
	movdqu xmm1, XMMWORD PTR [ebx+384]
	pshufb xmm4, xmm1
	pxor xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [ebx+304]
	movdqa xmm5, xmm3
	pshufb xmm5, xmm1
	pxor xmm0, xmm5
	movdqu xmm1, XMMWORD PTR [ebx+320]
	movdqa xmm4, xmm3
	pshufb xmm4, xmm1
	pxor xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [ebx+336]
	movdqa xmm2, xmm3
	pshufb xmm2, xmm1
	pxor xmm0, xmm2
	movdqu xmm1, XMMWORD PTR [ebx+352]
	pshufb xmm3, xmm1
	pxor xmm0, xmm3
	movdqu XMMWORD PTR [edi+528], xmm6
	movdqu XMMWORD PTR [edi+560], xmm0
	aesenclast xmm6, xmm7
	movdqu xmm1, XMMWORD PTR [edi+512]
	movq xmm3, QWORD PTR [esi+32]
	punpcklqdq xmm3, xmm3
	pxor xmm1, xmm3
	movdqa xmm4, xmm7
	pand xmm4, xmm6
	psrld xmm6, 4
	pand xmm6, xmm7
	movdqu xmm5, XMMWORD PTR [ebx+272]
	pshufb xmm5, xmm4
	movdqu xmm2, XMMWORD PTR [ebx+288]
	pshufb xmm2, xmm6
	pxor xmm5, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+432]
	movdqa xmm2, xmm5
	pshufb xmm2, xmm3
	pxor xmm1, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+448]
	pshufb xmm5, xmm3
	pxor xmm1, xmm5
	movdqu xmm3, XMMWORD PTR [ebx+240]
	pshufb xmm3, xmm4
	movdqu xmm5, XMMWORD PTR [ebx+256]
	pshufb xmm5, xmm6
	pxor xmm3, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+400]
	movdqa xmm5, xmm3
	pshufb xmm5, xmm2
	pxor xmm1, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+416]
	pshufb xmm3, xmm2
	pxor xmm1, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+208]
	pshufb xmm2, xmm4
	movdqu xmm3, XMMWORD PTR [ebx+224]
	pshufb xmm3, xmm6
	pxor xmm2, xmm3
	movdqu xmm5, XMMWORD PTR [ebx+176]
	pshufb xmm5, xmm4
	movdqu xmm4, XMMWORD PTR [ebx+192]
	pshufb xmm4, xmm6
	pxor xmm5, xmm4
	movdqu xmm6, XMMWORD PTR [ebx+368]
	movdqa xmm4, xmm2
	pshufb xmm4, xmm6
	pxor xmm1, xmm4
	movdqu xmm6, XMMWORD PTR [ebx+384]
	pshufb xmm2, xmm6
	pxor xmm1, xmm2
	movdqu xmm6, XMMWORD PTR [ebx+304]
	movdqa xmm3, xmm5
	pshufb xmm3, xmm6
	pxor xmm1, xmm3
	movdqu xmm6, XMMWORD PTR [ebx+320]
	movdqa xmm2, xmm5
	pshufb xmm2, xmm6
	pxor xmm1, xmm2
	movdqu xmm6, XMMWORD PTR [ebx+336]
	movdqa xmm4, xmm5
	pshufb xmm4, xmm6
	pxor xmm1, xmm4
	movdqu xmm6, XMMWORD PTR [ebx+352]
	pshufb xmm5, xmm6
	pxor xmm1, xmm5
	aesenclast xmm0, xmm7
	movdqu xmm6, XMMWORD PTR [edi+544]
	movdqa xmm5, xmm7
	pand xmm5, xmm0
	psrld xmm0, 4
	pand xmm0, xmm7
	movq xmm2, QWORD PTR [esi+32]
	punpcklqdq xmm2, xmm2
	pxor xmm6, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+272]
	pshufb xmm3, xmm5
	movdqu xmm4, XMMWORD PTR [ebx+288]
	pshufb xmm4, xmm0
	pxor xmm3, xmm4
	movdqu xmm2, XMMWORD PTR [ebx+432]
	movdqa xmm4, xmm3
	pshufb xmm4, xmm2
	pxor xmm6, xmm4
	movdqu xmm2, XMMWORD PTR [ebx+448]
	pshufb xmm3, xmm2
	pxor xmm6, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+240]
	pshufb xmm2, xmm5
	movdqu xmm3, XMMWORD PTR [ebx+256]
	pshufb xmm3, xmm0
	pxor xmm2, xmm3
	movdqu xmm4, XMMWORD PTR [ebx+400]
	movdqa xmm3, xmm2
	pshufb xmm3, xmm4
	pxor xmm6, xmm3
	movdqu xmm4, XMMWORD PTR [ebx+416]
	pshufb xmm2, xmm4
	pxor xmm6, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+208]
	pshufb xmm4, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+224]
	pshufb xmm2, xmm0
	pxor xmm4, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+176]
	pshufb xmm3, xmm5
	movdqu xmm5, XMMWORD PTR [ebx+192]
	pshufb xmm5, xmm0
	pxor xmm3, xmm5
	movdqu xmm0, XMMWORD PTR [ebx+368]
	movdqa xmm5, xmm4
	pshufb xmm5, xmm0
	pxor xmm6, xmm5
	movdqu xmm0, XMMWORD PTR [ebx+384]
	pshufb xmm4, xmm0
	pxor xmm6, xmm4
	movdqu xmm0, XMMWORD PTR [ebx+304]
	movdqa xmm2, xmm3
	pshufb xmm2, xmm0
	pxor xmm6, xmm2
	movdqu xmm0, XMMWORD PTR [ebx+320]
	movdqa xmm4, xmm3
	pshufb xmm4, xmm0
	pxor xmm6, xmm4
	movdqu xmm0, XMMWORD PTR [ebx+336]
	movdqa xmm5, xmm3
	pshufb xmm5, xmm0
	pxor xmm6, xmm5
	movdqu xmm0, XMMWORD PTR [ebx+352]
	pshufb xmm3, xmm0
	pxor xmm6, xmm3
	movdqu XMMWORD PTR [edi+512], xmm1
	movdqu XMMWORD PTR [edi+544], xmm6
	aesenclast xmm1, xmm7
	movdqu xmm0, XMMWORD PTR [edi+528]
	movq xmm3, QWORD PTR [esi+40]
	punpcklqdq xmm3, xmm3
	pxor xmm0, xmm3
	movdqa xmm2, xmm7
	pand xmm2, xmm1
	psrld xmm1, 4
	pand xmm1, xmm7
	movdqu xmm4, XMMWORD PTR [ebx+272]
	pshufb xmm4, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+288]
	pshufb xmm3, xmm1
	pxor xmm4, xmm3
	movdqu xmm5, XMMWORD PTR [ebx+432]
	movdqa xmm3, xmm4
	pshufb xmm3, xmm5
	pxor xmm0, xmm3
	movdqu xmm5, XMMWORD PTR [ebx+448]
	pshufb xmm4, xmm5
	pxor xmm0, xmm4
	movdqu xmm5, XMMWORD PTR [ebx+240]
	pshufb xmm5, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+256]
	pshufb xmm4, xmm1
	pxor xmm5, xmm4
	movdqu xmm3, XMMWORD PTR [ebx+400]
	movdqa xmm4, xmm5
	pshufb xmm4, xmm3
	pxor xmm0, xmm4
	movdqu xmm3, XMMWORD PTR [ebx+416]
	pshufb xmm5, xmm3
	pxor xmm0, xmm5
	movdqu xmm3, XMMWORD PTR [ebx+208]
	pshufb xmm3, xmm2
	movdqu xmm5, XMMWORD PTR [ebx+224]
	pshufb xmm5, xmm1
	pxor xmm3, xmm5
	movdqu xmm4, XMMWORD PTR [ebx+176]
	pshufb xmm4, xmm2
	movdqu xmm2, XMMWORD PTR [ebx+192]
	pshufb xmm2, xmm1
	pxor xmm4, xmm2
	movdqu xmm1, XMMWORD PTR [ebx+368]
	movdqa xmm2, xmm3
	pshufb xmm2, xmm1
	pxor xmm0, xmm2
	movdqu xmm1, XMMWORD PTR [ebx+384]
	pshufb xmm3, xmm1
	pxor xmm0, xmm3
	movdqu xmm1, XMMWORD PTR [ebx+304]
	movdqa xmm5, xmm4
	pshufb xmm5, xmm1
	pxor xmm0, xmm5
	movdqu xmm1, XMMWORD PTR [ebx+320]
	movdqa xmm3, xmm4
	pshufb xmm3, xmm1
	pxor xmm0, xmm3
	movdqu xmm1, XMMWORD PTR [ebx+336]
	movdqa xmm2, xmm4
	pshufb xmm2, xmm1
	pxor xmm0, xmm2
	movdqu xmm1, XMMWORD PTR [ebx+352]
	pshufb xmm4, xmm1
	pxor xmm0, xmm4
	aesenclast xmm6, xmm7
	movdqu xmm1, XMMWORD PTR [edi+560]
	movq xmm4, QWORD PTR [esi+40]
	punpcklqdq xmm4, xmm4
	pxor xmm1, xmm4
	movdqa xmm3, xmm7
	pand xmm3, xmm6
	psrld xmm6, 4
	pand xmm6, xmm7
	movdqu xmm5, XMMWORD PTR [ebx+272]
	pshufb xmm5, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+288]
	pshufb xmm2, xmm6
	pxor xmm5, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+432]
	movdqa xmm2, xmm5
	pshufb xmm2, xmm4
	pxor xmm1, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+448]
	pshufb xmm5, xmm4
	pxor xmm1, xmm5
	movdqu xmm4, XMMWORD PTR [ebx+240]
	pshufb xmm4, xmm3
	movdqu xmm5, XMMWORD PTR [ebx+256]
	pshufb xmm5, xmm6
	pxor xmm4, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+400]
	movdqa xmm5, xmm4
	pshufb xmm5, xmm2
	pxor xmm1, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+416]
	pshufb xmm4, xmm2
	pxor xmm1, xmm4
	movdqu xmm2, XMMWORD PTR [ebx+208]
	pshufb xmm2, xmm3
	movdqu xmm4, XMMWORD PTR [ebx+224]
	pshufb xmm4, xmm6
	pxor xmm2, xmm4
	movdqu xmm5, XMMWORD PTR [ebx+176]
	pshufb xmm5, xmm3
	movdqu xmm3, XMMWORD PTR [ebx+192]
	pshufb xmm3, xmm6
	pxor xmm5, xmm3
	movdqu xmm6, XMMWORD PTR [ebx+368]
	movdqa xmm3, xmm2
	pshufb xmm3, xmm6
	pxor xmm1, xmm3
	movdqu xmm6, XMMWORD PTR [ebx+384]
	pshufb xmm2, xmm6
	pxor xmm1, xmm2
	movdqu xmm6, XMMWORD PTR [ebx+304]
	movdqa xmm4, xmm5
	pshufb xmm4, xmm6
	pxor xmm1, xmm4
	movdqu xmm6, XMMWORD PTR [ebx+320]
	movdqa xmm2, xmm5
	pshufb xmm2, xmm6
	pxor xmm1, xmm2
	movdqu xmm6, XMMWORD PTR [ebx+336]
	movdqa xmm3, xmm5
	pshufb xmm3, xmm6
	pxor xmm1, xmm3
	movdqu xmm6, XMMWORD PTR [ebx+352]
	pshufb xmm5, xmm6
	pxor xmm1, xmm5
	movdqu XMMWORD PTR [edi+528], xmm0
	movdqu XMMWORD PTR [edi+560], xmm1
	movdqu xmm6, XMMWORD PTR [edi+512]
	aesenclast xmm0, xmm7
	movdqa xmm5, xmm7
	pand xmm5, xmm0
	psrld xmm0, 4
	pand xmm0, xmm7
	movdqu xmm2, XMMWORD PTR [ebx+272]
	pshufb xmm2, xmm5
	movq xmm4, QWORD PTR [esi+48]
	punpcklqdq xmm4, xmm4
	pxor xmm6, xmm4
	movdqu xmm3, XMMWORD PTR [ebx+288]
	pshufb xmm3, xmm0
	pxor xmm2, xmm3
	movdqu xmm4, XMMWORD PTR [ebx+432]
	movdqa xmm3, xmm2
	pshufb xmm3, xmm4
	pxor xmm6, xmm3
	movdqu xmm4, XMMWORD PTR [ebx+448]
	pshufb xmm2, xmm4
	pxor xmm6, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+240]
	pshufb xmm4, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+256]
	pshufb xmm2, xmm0
	pxor xmm4, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+400]
	movdqa xmm2, xmm4
	pshufb xmm2, xmm3
	pxor xmm6, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+416]
	pshufb xmm4, xmm3
	pxor xmm6, xmm4
	movdqu xmm3, XMMWORD PTR [ebx+176]
	pshufb xmm3, xmm5
	movdqu xmm4, XMMWORD PTR [ebx+208]
	pshufb xmm4, xmm5
	movdqu xmm5, XMMWORD PTR [ebx+224]
	pshufb xmm5, xmm0
	pxor xmm4, xmm5
	movdqu xmm5, XMMWORD PTR [ebx+192]
	pshufb xmm5, xmm0
	pxor xmm3, xmm5
	movdqu xmm0, XMMWORD PTR [ebx+368]
	movdqa xmm5, xmm4
	pshufb xmm5, xmm0
	pxor xmm6, xmm5
	movdqu xmm0, XMMWORD PTR [ebx+384]
	pshufb xmm4, xmm0
	pxor xmm6, xmm4
	movdqu xmm0, XMMWORD PTR [ebx+304]
	movdqa xmm2, xmm3
	pshufb xmm2, xmm0
	pxor xmm6, xmm2
	movdqu xmm0, XMMWORD PTR [ebx+320]
	movdqa xmm2, xmm3
	pshufb xmm2, xmm0
	pxor xmm6, xmm2
	movdqu xmm0, XMMWORD PTR [ebx+336]
	movdqa xmm4, xmm3
	pshufb xmm4, xmm0
	pxor xmm6, xmm4
	movdqu xmm0, XMMWORD PTR [ebx+352]
	pshufb xmm3, xmm0
	pxor xmm6, xmm3
	aesenclast xmm1, xmm7
	movdqu xmm0, XMMWORD PTR [edi+544]
	movdqa xmm3, xmm7
	pand xmm3, xmm1
	psrld xmm1, 4
	pand xmm1, xmm7
	movq xmm5, QWORD PTR [esi+48]
	punpcklqdq xmm5, xmm5
	pxor xmm0, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+272]
	pshufb xmm2, xmm3
	movdqu xmm4, XMMWORD PTR [ebx+288]
	pshufb xmm4, xmm1
	pxor xmm2, xmm4
	movdqu xmm5, XMMWORD PTR [ebx+432]
	movdqa xmm4, xmm2
	pshufb xmm4, xmm5
	pxor xmm0, xmm4
	movdqu xmm5, XMMWORD PTR [ebx+448]
	pshufb xmm2, xmm5
	pxor xmm0, xmm2
	movdqu xmm5, XMMWORD PTR [ebx+240]
	pshufb xmm5, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+256]
	pshufb xmm2, xmm1
	pxor xmm5, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+400]
	movdqa xmm2, xmm5
	pshufb xmm2, xmm4
	pxor xmm0, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+416]
	pshufb xmm5, xmm4
	pxor xmm0, xmm5
	movdqu xmm4, XMMWORD PTR [ebx+208]
	pshufb xmm4, xmm3
	movdqu xmm5, XMMWORD PTR [ebx+224]
	pshufb xmm5, xmm1
	pxor xmm4, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+176]
	pshufb xmm2, xmm3
	movdqu xmm3, XMMWORD PTR [ebx+192]
	pshufb xmm3, xmm1
	pxor xmm2, xmm3
	movdqu xmm1, XMMWORD PTR [ebx+368]
	movdqa xmm3, xmm4
	pshufb xmm3, xmm1
	pxor xmm0, xmm3
	movdqu xmm1, XMMWORD PTR [ebx+384]
	pshufb xmm4, xmm1
	pxor xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [ebx+304]
	movdqa xmm5, xmm2
	pshufb xmm5, xmm1
	pxor xmm0, xmm5
	movdqu xmm1, XMMWORD PTR [ebx+320]
	movdqa xmm4, xmm2
	pshufb xmm4, xmm1
	pxor xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [ebx+336]
	movdqa xmm3, xmm2
	pshufb xmm3, xmm1
	pxor xmm0, xmm3
	movdqu xmm1, XMMWORD PTR [ebx+352]
	pshufb xmm2, xmm1
	pxor xmm0, xmm2
	movdqu XMMWORD PTR [edi+512], xmm6
	movdqu XMMWORD PTR [edi+544], xmm0
	sub ecx, 1
	je 21f
	movdqu xmm0, XMMWORD PTR [edi+512]
	movdqa xmm1, xmm7
	pand xmm1, xmm0
	psrld xmm0, 4
	pand xmm0, xmm7
	movdqu xmm2, XMMWORD PTR [ebx+112]
	pshufb xmm2, xmm1
	movdqu xmm3, XMMWORD PTR [ebx+32]
	pand xmm1, xmm3
	pand xmm3, xmm0
	movdqu xmm4, XMMWORD PTR [ebx+128]
	pshufb xmm4, xmm0
	pxor xmm2, xmm4
	movdqu xmm5, XMMWORD PTR [ebx+144]
	pshufb xmm5, xmm1
	pxor xmm2, xmm5
	movdqu xmm6, XMMWORD PTR [ebx+160]
	pshufb xmm6, xmm3
	pxor xmm2, xmm6
	movq xmm0, QWORD PTR [esi+64]
	punpcklqdq xmm0, xmm0
	pand xmm0, xmm2
	psrld xmm0, 31
	movq xmm1, QWORD PTR [esi+64]
	punpcklqdq xmm1, xmm1
	pand xmm1, xmm2
	psrlq xmm1, 32
	movq xmm3, QWORD PTR [esi+64]
	punpcklqdq xmm3, xmm3
	pand xmm3, xmm2
	pslld xmm3, 1
	por xmm3, xmm0
	psllq xmm3, 32
	pxor xmm2, xmm3
	pxor xmm2, xmm1
	movq xmm4, QWORD PTR [esi+96]
	punpcklqdq xmm4, xmm4
	pxor xmm2, xmm4
	movdqu xmm5, XMMWORD PTR [edi+560]
	movq xmm6, QWORD PTR [esi+56]
	punpcklqdq xmm6, xmm6
	pxor xmm5, xmm6
	movdqa xmm4, xmm7
	pand xmm4, xmm5
	psrld xmm5, 4
	pand xmm5, xmm7
	movdqu xmm6, XMMWORD PTR [ebx+112]
	pshufb xmm6, xmm4
	movdqu xmm0, XMMWORD PTR [ebx+32]
	pand xmm4, xmm0
	pand xmm0, xmm5
	movdqu xmm1, XMMWORD PTR [ebx+128]
	pshufb xmm1, xmm5
	pxor xmm6, xmm1
	movdqu xmm5, XMMWORD PTR [ebx+144]
	pshufb xmm5, xmm4
	pxor xmm6, xmm5
	movdqu xmm1, XMMWORD PTR [ebx+160]
	pshufb xmm1, xmm0
	pxor xmm6, xmm1
	movq xmm0, QWORD PTR [esi+80]
	punpcklqdq xmm0, xmm0
	pand xmm0, xmm2
	psrld xmm0, 31
	movq xmm3, QWORD PTR [esi+80]
	punpcklqdq xmm3, xmm3
	pand xmm3, xmm2
	psrlq xmm3, 32
	movq xmm4, QWORD PTR [esi+80]
	punpcklqdq xmm4, xmm4
	pand xmm4, xmm2
	pslld xmm4, 1
	por xmm4, xmm0
	psllq xmm4, 32
	pxor xmm2, xmm4
	pxor xmm2, xmm3
	movdqa xmm5, xmm7
	pand xmm5, xmm2
	psrld xmm2, 4
	pand xmm2, xmm7
	movq xmm1, QWORD PTR [esi+72]
	punpcklqdq xmm1, xmm1
	pand xmm1, xmm6
	psrld xmm1, 31
	movq xmm0, QWORD PTR [esi+72]
	punpcklqdq xmm0, xmm0
	pand xmm0, xmm6
	psrlq xmm0, 32
	movq xmm3, QWORD PTR [esi+72]
	punpcklqdq xmm3, xmm3
	pand xmm3, xmm6
	pslld xmm3, 1
	por xmm3, xmm1
	psllq xmm3, 32
	pxor xmm6, xmm3
	pxor xmm6, xmm0
	movdqu xmm1, XMMWORD PTR [ebx+48]
	pshufb xmm1, xmm5
	movdqu xmm4, XMMWORD PTR [ebx+32]
	pand xmm5, xmm4
	pand xmm4, xmm2
	movdqu xmm0, XMMWORD PTR [ebx+64]
	pshufb xmm0, xmm2
	pxor xmm1, xmm0
	movq xmm2, QWORD PTR [esi+104]
	punpcklqdq xmm2, xmm2
	pxor xmm6, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+80]
	pshufb xmm3, xmm5
	pxor xmm1, xmm3
	movdqu xmm5, XMMWORD PTR [ebx+96]
	pshufb xmm5, xmm4
	pxor xmm1, xmm5
	movdqu xmm0, XMMWORD PTR [edi+528]
	movq xmm4, QWORD PTR [esi+112]
	punpcklqdq xmm4, xmm4
	pxor xmm1, xmm4
	movdqu XMMWORD PTR [edi+512], xmm1
	movq xmm2, QWORD PTR [esi+56]
	punpcklqdq xmm2, xmm2
	pxor xmm0, xmm2
	movq xmm3, QWORD PTR [esi+88]
	punpcklqdq xmm3, xmm3
	pand xmm3, xmm6
	psrld xmm3, 31
	movq xmm5, QWORD PTR [esi+88]
	punpcklqdq xmm5, xmm5
	pand xmm5, xmm6
	psrlq xmm5, 32
	movq xmm4, QWORD PTR [esi+88]
	punpcklqdq xmm4, xmm4
	pand xmm4, xmm6
	pslld xmm4, 1
	por xmm4, xmm3
	psllq xmm4, 32
	pxor xmm6, xmm4
	pxor xmm6, xmm5
	movdqa xmm2, xmm7
	pand xmm2, xmm0
	psrld xmm0, 4
	pand xmm0, xmm7
	movdqu xmm1, XMMWORD PTR [ebx+112]
	pshufb xmm1, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+32]
	pand xmm2, xmm3
	pand xmm3, xmm0
	movdqu xmm5, XMMWORD PTR [ebx+128]
	pshufb xmm5, xmm0
	pxor xmm1, xmm5
	movdqu xmm0, XMMWORD PTR [ebx+144]
	pshufb xmm0, xmm2
	pxor xmm1, xmm0
	movdqu xmm2, XMMWORD PTR [ebx+160]
	pshufb xmm2, xmm3
	pxor xmm1, xmm2
	movq xmm3, QWORD PTR [esi+72]
	punpcklqdq xmm3, xmm3
	pand xmm3, xmm1
	psrld xmm3, 31
	movq xmm5, QWORD PTR [esi+72]
	punpcklqdq xmm5, xmm5
	pand xmm5, xmm1
	psrlq xmm5, 32
	movdqa xmm0, xmm7
	pand xmm0, xmm6
	psrld xmm6, 4
	pand xmm6, xmm7
	movq xmm4, QWORD PTR [esi+72]
	punpcklqdq xmm4, xmm4
	pand xmm4, xmm1
	pslld xmm4, 1
	por xmm4, xmm3
	psllq xmm4, 32
	pxor xmm1, xmm4
	pxor xmm1, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+48]
	pshufb xmm2, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+32]
	pand xmm0, xmm3
	pand xmm3, xmm6
	movdqu xmm5, XMMWORD PTR [ebx+64]
	pshufb xmm5, xmm6
	pxor xmm2, xmm5
	movdqu xmm6, XMMWORD PTR [ebx+80]
	pshufb xmm6, xmm0
	pxor xmm2, xmm6
	movdqu xmm0, XMMWORD PTR [ebx+96]
	pshufb xmm0, xmm3
	pxor xmm2, xmm0
	movdqu xmm3, XMMWORD PTR [edi+544]
	movq xmm4, QWORD PTR [esi+104]
	punpcklqdq xmm4, xmm4
	pxor xmm1, xmm4
	movq xmm5, QWORD PTR [esi+88]
	punpcklqdq xmm5, xmm5
	pand xmm5, xmm1
	psrld xmm5, 31
	movq xmm6, QWORD PTR [esi+120]
	punpcklqdq xmm6, xmm6
	pxor xmm2, xmm6
	movdqu XMMWORD PTR [edi+560], xmm2
	movdqa xmm0, xmm7
	pand xmm0, xmm3
	psrld xmm3, 4
	pand xmm3, xmm7
	movdqu xmm4, XMMWORD PTR [ebx+112]
	pshufb xmm4, xmm0
	movdqu xmm6, XMMWORD PTR [ebx+32]
	pand xmm0, xmm6
	pand xmm6, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+128]
	pshufb xmm2, xmm3
	pxor xmm4, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+144]
	pshufb xmm3, xmm0
	pxor xmm4, xmm3
	movq xmm0, QWORD PTR [esi+88]
	punpcklqdq xmm0, xmm0
	pand xmm0, xmm1
	psrlq xmm0, 32
	movdqu xmm2, XMMWORD PTR [ebx+160]
	pshufb xmm2, xmm6
	pxor xmm4, xmm2
	movq xmm6, QWORD PTR [esi+88]
	punpcklqdq xmm6, xmm6
	pand xmm6, xmm1
	pslld xmm6, 1
	por xmm6, xmm5
	psllq xmm6, 32
	pxor xmm1, xmm6
	pxor xmm1, xmm0
	movq xmm5, QWORD PTR [esi+64]
	punpcklqdq xmm5, xmm5
	pand xmm5, xmm4
	psrld xmm5, 31
	movq xmm3, QWORD PTR [esi+64]
	punpcklqdq xmm3, xmm3
	pand xmm3, xmm4
	psrlq xmm3, 32
	movq xmm2, QWORD PTR [esi+64]
	punpcklqdq xmm2, xmm2
	pand xmm2, xmm4
	pslld xmm2, 1
	por xmm2, xmm5
	psllq xmm2, 32
	movdqa xmm0, xmm7
	pand xmm0, xmm1
	psrld xmm1, 4
	pand xmm1, xmm7
	pxor xmm4, xmm2
	pxor xmm4, xmm3
	movdqu xmm3, XMMWORD PTR [ebx+48]
	pshufb xmm3, xmm0
	movq xmm5, QWORD PTR [esi+96]
	punpcklqdq xmm5, xmm5
	pxor xmm4, xmm5
	movdqu xmm6, XMMWORD PTR [ebx+32]
	pand xmm0, xmm6
	pand xmm6, xmm1
	movdqu xmm5, XMMWORD PTR [ebx+64]
	pshufb xmm5, xmm1
	pxor xmm3, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+80]
	pshufb xmm2, xmm0
	pxor xmm3, xmm2
	movdqu xmm0, XMMWORD PTR [ebx+96]
	pshufb xmm0, xmm6
	pxor xmm3, xmm0
	movq xmm1, QWORD PTR [esi+120]
	punpcklqdq xmm1, xmm1
	pxor xmm3, xmm1
	movdqu XMMWORD PTR [edi+528], xmm3
	movq xmm2, QWORD PTR [esi+80]
	punpcklqdq xmm2, xmm2
	pand xmm2, xmm4
	psrld xmm2, 31
	movq xmm5, QWORD PTR [esi+80]
	punpcklqdq xmm5, xmm5
	pand xmm5, xmm4
	psrlq xmm5, 32
	movq xmm6, QWORD PTR [esi+80]
	punpcklqdq xmm6, xmm6
	pand xmm6, xmm4
	pslld xmm6, 1
	por xmm6, xmm2
	psllq xmm6, 32
	pxor xmm4, xmm6
	pxor xmm4, xmm5
	movdqa xmm0, xmm7
	pand xmm0, xmm4
	psrld xmm4, 4
	pand xmm4, xmm7
	movdqu xmm1, XMMWORD PTR [ebx+48]
	pshufb xmm1, xmm0
	movdqu xmm2, XMMWORD PTR [ebx+32]
	pand xmm0, xmm2
	pand xmm2, xmm4
	movdqu xmm3, XMMWORD PTR [ebx+64]
	pshufb xmm3, xmm4
	pxor xmm1, xmm3
	movdqu xmm5, XMMWORD PTR [ebx+80]
	pshufb xmm5, xmm0
	pxor xmm1, xmm5
	movdqu xmm6, XMMWORD PTR [ebx+96]
	pshufb xmm6, xmm2
	pxor xmm1, xmm6
	movq xmm0, QWORD PTR [esi+112]
	punpcklqdq xmm0, xmm0
	pxor xmm1, xmm0
	movdqu XMMWORD PTR [edi+544], xmm1
	add esi, 112
	test ecx, ecx
21:
	jne 20b
	movdqu xmm0, XMMWORD PTR [edi+512]
	movdqa xmm1, xmm7
	pand xmm1, xmm0
	psrld xmm0, 4
	pand xmm0, xmm7
	movdqu xmm2, XMMWORD PTR [ebx+112]
	pshufb xmm2, xmm1
	movdqu xmm3, XMMWORD PTR [ebx+32]
	pand xmm1, xmm3
	pand xmm3, xmm0
	movdqu xmm4, XMMWORD PTR [ebx+128]
	pshufb xmm4, xmm0
	pxor xmm2, xmm4
	movdqu xmm5, XMMWORD PTR [ebx+144]
	pshufb xmm5, xmm1
	pxor xmm2, xmm5
	movdqu xmm6, XMMWORD PTR [ebx+160]
	pshufb xmm6, xmm3
	pxor xmm2, xmm6
	movdqu xmm0, XMMWORD PTR [edi+528]
	movq xmm1, QWORD PTR [esi+56]
	punpcklqdq xmm1, xmm1
	pxor xmm0, xmm1
	movdqu xmm3, XMMWORD PTR [edi+544]
	movdqa xmm4, xmm7
	pand xmm4, xmm0
	psrld xmm0, 4
	pand xmm0, xmm7
	movdqu xmm5, XMMWORD PTR [ebx+112]
	pshufb xmm5, xmm4
	movdqu xmm1, XMMWORD PTR [ebx+32]
	pand xmm4, xmm1
	pand xmm1, xmm0
	movdqu xmm6, XMMWORD PTR [ebx+128]
	pshufb xmm6, xmm0
	pxor xmm5, xmm6
	movdqu xmm0, XMMWORD PTR [ebx+144]
	pshufb xmm0, xmm4
	pxor xmm5, xmm0
	movdqu xmm4, XMMWORD PTR [ebx+160]
	pshufb xmm4, xmm1
	pxor xmm5, xmm4
	movdqa xmm1, xmm7
	pand xmm1, xmm3
	psrld xmm3, 4
	pand xmm3, xmm7
	movdqu xmm6, XMMWORD PTR [ebx+112]
	pshufb xmm6, xmm1
	movdqu xmm0, XMMWORD PTR [ebx+32]
	pand xmm1, xmm0
	pand xmm0, xmm3
	movdqu xmm4, XMMWORD PTR [ebx+128]
	pshufb xmm4, xmm3
	pxor xmm6, xmm4
	movdqu xmm3, XMMWORD PTR [ebx+144]
	pshufb xmm3, xmm1
	pxor xmm6, xmm3
	movdqu xmm1, XMMWORD PTR [ebx+160]
	pshufb xmm1, xmm0
	pxor xmm6, xmm1
	movdqu xmm0, XMMWORD PTR [edi+560]
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm2
	punpckhqdq xmm5, xmm2
	movq xmm2, QWORD PTR [esi+56]
	punpcklqdq xmm2, xmm2
	pxor xmm0, xmm2
	movdqu xmm2, XMMWORD PTR [ebx+16]
	pshufb xmm4, xmm2
	pshufb xmm5, xmm2
	movdqu xmm2, XMMWORD PTR [esi+64]
	pxor xmm4, xmm2
	pxor xmm5, xmm2
	movdqu XMMWORD PTR [edi+576], xmm4
	movdqu XMMWORD PTR [edi+592], xmm5
	movdqa xmm2, xmm7
	pand xmm2, xmm0
	psrld xmm0, 4
	pand xmm0, xmm7
	movdqu xmm3, XMMWORD PTR [ebx+112]
	pshufb xmm3, xmm2
	movdqu xmm1, XMMWORD PTR [ebx+32]
	pand xmm2, xmm1
	pand xmm1, xmm0
	movdqu xmm5, XMMWORD PTR [ebx+128]
	pshufb xmm5, xmm0
	pxor xmm3, xmm5
	movdqu xmm0, XMMWORD PTR [ebx+144]
	pshufb xmm0, xmm2
	pxor xmm3, xmm0
	movdqu xmm2, XMMWORD PTR [ebx+160]
	pshufb xmm2, xmm1
	pxor xmm3, xmm2
	movdqa xmm4, xmm3
	punpcklqdq xmm4, xmm6
	punpckhqdq xmm3, xmm6
	movdqu xmm6, XMMWORD PTR [ebx+16]
	pshufb xmm4, xmm6
	pshufb xmm3, xmm6
	movdqu xmm6, XMMWORD PTR [esi+64]
	pxor xmm4, xmm6
	pxor xmm3, xmm6
	movdqu XMMWORD PTR [edi+608], xmm4
	movdqu XMMWORD PTR [edi+624], xmm3
	ret
	.p2align 6
