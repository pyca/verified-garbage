.text
.globl vgps_sse2_old
.p2align 5
vgps_sse2_old:
mov QWORD PTR [r8+64], rbx
mov QWORD PTR [r8+80], r12
mov QWORD PTR [r8+88], r14
mov QWORD PTR [r8+96], r15
mov QWORD PTR [r8+104], r13
mov r14, rsi
mov rbx, rdi
mov r13, r8
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
mov r12, rdx
add r12, rsi
mov r15, rdi
add r15, rsi
add r15, rsi
sub r15, 64
movdqu xmm4, XMMWORD PTR [r15]
movdqu xmm5, XMMWORD PTR [r15+16]
movdqu xmm6, XMMWORD PTR [r15+32]
movdqu xmm7, XMMWORD PTR [r15+48]
pshufd xmm5, xmm5, 57
pshufd xmm6, xmm6, 78
pshufd xmm7, xmm7, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm7, xmm7, 57
pshufd xmm4, xmm4, 78
pshufd xmm5, xmm5, 147
movdqa xmm0, xmm12
movdqa xmm1, xmm7
movdqa xmm2, xmm4
movdqa xmm3, xmm5
20:
movdqu xmm4, XMMWORD PTR [rbx]
movdqu xmm5, XMMWORD PTR [rbx+16]
movdqu xmm6, XMMWORD PTR [rbx+32]
movdqu xmm7, XMMWORD PTR [rbx+48]
pshufd xmm5, xmm5, 57
pshufd xmm6, xmm6, 78
pshufd xmm7, xmm7, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm7, xmm7, 57
pshufd xmm4, xmm4, 78
pshufd xmm5, xmm5, 147
pxor xmm0, xmm12
pxor xmm1, xmm7
pxor xmm2, xmm4
pxor xmm3, xmm5
movdqa xmm8, xmm0
movdqa xmm9, xmm1
movdqa xmm10, xmm2
movdqa xmm11, xmm3
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
paddd xmm0, xmm8
paddd xmm1, xmm9
paddd xmm2, xmm10
paddd xmm3, xmm11
movdqa xmm4, xmm0
pshufd xmm5, xmm3, 57
pshufd xmm6, xmm2, 78
pshufd xmm7, xmm1, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm5, xmm5, 147
pshufd xmm4, xmm4, 78
pshufd xmm7, xmm7, 57
movdqu XMMWORD PTR [rdx], xmm12
movdqu XMMWORD PTR [rdx+16], xmm5
movdqu XMMWORD PTR [rdx+32], xmm4
movdqu XMMWORD PTR [rdx+48], xmm7
movdqu xmm4, XMMWORD PTR [rbx+64]
movdqu xmm5, XMMWORD PTR [rbx+80]
movdqu xmm6, XMMWORD PTR [rbx+96]
movdqu xmm7, XMMWORD PTR [rbx+112]
pshufd xmm5, xmm5, 57
pshufd xmm6, xmm6, 78
pshufd xmm7, xmm7, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm7, xmm7, 57
pshufd xmm4, xmm4, 78
pshufd xmm5, xmm5, 147
pxor xmm0, xmm12
pxor xmm1, xmm7
pxor xmm2, xmm4
pxor xmm3, xmm5
movdqa xmm8, xmm0
movdqa xmm9, xmm1
movdqa xmm10, xmm2
movdqa xmm11, xmm3
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
paddd xmm0, xmm8
paddd xmm1, xmm9
paddd xmm2, xmm10
paddd xmm3, xmm11
movdqa xmm4, xmm0
pshufd xmm5, xmm3, 57
pshufd xmm6, xmm2, 78
pshufd xmm7, xmm1, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm5, xmm5, 147
pshufd xmm4, xmm4, 78
pshufd xmm7, xmm7, 57
movdqu XMMWORD PTR [r12], xmm12
movdqu XMMWORD PTR [r12+16], xmm5
movdqu XMMWORD PTR [r12+32], xmm4
movdqu XMMWORD PTR [r12+48], xmm7
mov r15, r12
add rbx, 128
add rdx, 64
add r12, 64
sub r14, 1
jne 20b
mov rbx, QWORD PTR [r13+64]
mov r12, QWORD PTR [r13+80]
mov r14, QWORD PTR [r13+88]
mov r15, QWORD PTR [r13+96]
mov r13, QWORD PTR [r13+104]
ret
.globl vgps_sse2_old_end
vgps_sse2_old_end:
.globl vgps_sse2_new
.p2align 5
vgps_sse2_new:
mov QWORD PTR [r8+64], rbx
mov QWORD PTR [r8+80], r12
mov QWORD PTR [r8+88], r14
mov QWORD PTR [r8+96], r15
mov QWORD PTR [r8+104], r13
mov r14, rsi
mov rbx, rdi
mov r13, r8
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
mov r12, rdx
add r12, rsi
mov r15, rdi
add r15, rsi
add r15, rsi
sub r15, 64
movdqu xmm4, XMMWORD PTR [r15]
movdqu xmm5, XMMWORD PTR [r15+16]
movdqu xmm6, XMMWORD PTR [r15+32]
movdqu xmm7, XMMWORD PTR [r15+48]
pshufd xmm5, xmm5, 57
pshufd xmm6, xmm6, 78
pshufd xmm7, xmm7, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm7, xmm7, 57
pshufd xmm4, xmm4, 78
pshufd xmm5, xmm5, 147
movdqa xmm0, xmm12
movdqa xmm1, xmm7
movdqa xmm2, xmm4
movdqa xmm3, xmm5
20:
movdqu xmm4, XMMWORD PTR [rbx]
movdqu xmm5, XMMWORD PTR [rbx+16]
movdqu xmm6, XMMWORD PTR [rbx+32]
movdqu xmm7, XMMWORD PTR [rbx+48]
pshufd xmm5, xmm5, 57
pshufd xmm6, xmm6, 78
pshufd xmm7, xmm7, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm7, xmm7, 57
pshufd xmm4, xmm4, 78
pshufd xmm5, xmm5, 147
pxor xmm0, xmm12
pxor xmm1, xmm7
pxor xmm2, xmm4
pxor xmm3, xmm5
movdqa xmm8, xmm0
movdqa xmm9, xmm1
movdqa xmm10, xmm2
movdqa xmm11, xmm3
mov eax,4
90:
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
sub rax,1
jne 90b
paddd xmm0, xmm8
paddd xmm1, xmm9
paddd xmm2, xmm10
paddd xmm3, xmm11
movdqa xmm4, xmm0
pshufd xmm5, xmm3, 57
pshufd xmm6, xmm2, 78
pshufd xmm7, xmm1, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm5, xmm5, 147
pshufd xmm4, xmm4, 78
pshufd xmm7, xmm7, 57
movdqu XMMWORD PTR [rdx], xmm12
movdqu XMMWORD PTR [rdx+16], xmm5
movdqu XMMWORD PTR [rdx+32], xmm4
movdqu XMMWORD PTR [rdx+48], xmm7
movdqu xmm4, XMMWORD PTR [rbx+64]
movdqu xmm5, XMMWORD PTR [rbx+80]
movdqu xmm6, XMMWORD PTR [rbx+96]
movdqu xmm7, XMMWORD PTR [rbx+112]
pshufd xmm5, xmm5, 57
pshufd xmm6, xmm6, 78
pshufd xmm7, xmm7, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm7, xmm7, 57
pshufd xmm4, xmm4, 78
pshufd xmm5, xmm5, 147
pxor xmm0, xmm12
pxor xmm1, xmm7
pxor xmm2, xmm4
pxor xmm3, xmm5
movdqa xmm8, xmm0
movdqa xmm9, xmm1
movdqa xmm10, xmm2
movdqa xmm11, xmm3
mov eax,4
91:
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
sub rax,1
jne 91b
paddd xmm0, xmm8
paddd xmm1, xmm9
paddd xmm2, xmm10
paddd xmm3, xmm11
movdqa xmm4, xmm0
pshufd xmm5, xmm3, 57
pshufd xmm6, xmm2, 78
pshufd xmm7, xmm1, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm5, xmm5, 147
pshufd xmm4, xmm4, 78
pshufd xmm7, xmm7, 57
movdqu XMMWORD PTR [r12], xmm12
movdqu XMMWORD PTR [r12+16], xmm5
movdqu XMMWORD PTR [r12+32], xmm4
movdqu XMMWORD PTR [r12+48], xmm7
mov r15, r12
add rbx, 128
add rdx, 64
add r12, 64
sub r14, 1
jne 20b
mov rbx, QWORD PTR [r13+64]
mov r12, QWORD PTR [r13+80]
mov r14, QWORD PTR [r13+88]
mov r15, QWORD PTR [r13+96]
mov r13, QWORD PTR [r13+104]
ret
.globl vgps_sse2_new_end
vgps_sse2_new_end:
.globl vgps_sse2_two
.p2align 5
vgps_sse2_two:
mov QWORD PTR [r8+64], rbx
mov QWORD PTR [r8+80], r12
mov QWORD PTR [r8+88], r14
mov QWORD PTR [r8+96], r15
mov QWORD PTR [r8+104], r13
mov r14, rsi
mov rbx, rdi
mov r13, r8
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
mov r12, rdx
add r12, rsi
mov r15, rdi
add r15, rsi
add r15, rsi
sub r15, 64
movdqu xmm4, XMMWORD PTR [r15]
movdqu xmm5, XMMWORD PTR [r15+16]
movdqu xmm6, XMMWORD PTR [r15+32]
movdqu xmm7, XMMWORD PTR [r15+48]
pshufd xmm5, xmm5, 57
pshufd xmm6, xmm6, 78
pshufd xmm7, xmm7, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm7, xmm7, 57
pshufd xmm4, xmm4, 78
pshufd xmm5, xmm5, 147
movdqa xmm0, xmm12
movdqa xmm1, xmm7
movdqa xmm2, xmm4
movdqa xmm3, xmm5
20:
movdqu xmm4, XMMWORD PTR [rbx]
movdqu xmm5, XMMWORD PTR [rbx+16]
movdqu xmm6, XMMWORD PTR [rbx+32]
movdqu xmm7, XMMWORD PTR [rbx+48]
pshufd xmm5, xmm5, 57
pshufd xmm6, xmm6, 78
pshufd xmm7, xmm7, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm7, xmm7, 57
pshufd xmm4, xmm4, 78
pshufd xmm5, xmm5, 147
pxor xmm0, xmm12
pxor xmm1, xmm7
pxor xmm2, xmm4
pxor xmm3, xmm5
movdqa xmm8, xmm0
movdqa xmm9, xmm1
movdqa xmm10, xmm2
movdqa xmm11, xmm3
mov eax,2
90:
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
sub rax,1
jne 90b
paddd xmm0, xmm8
paddd xmm1, xmm9
paddd xmm2, xmm10
paddd xmm3, xmm11
movdqa xmm4, xmm0
pshufd xmm5, xmm3, 57
pshufd xmm6, xmm2, 78
pshufd xmm7, xmm1, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm5, xmm5, 147
pshufd xmm4, xmm4, 78
pshufd xmm7, xmm7, 57
movdqu XMMWORD PTR [rdx], xmm12
movdqu XMMWORD PTR [rdx+16], xmm5
movdqu XMMWORD PTR [rdx+32], xmm4
movdqu XMMWORD PTR [rdx+48], xmm7
movdqu xmm4, XMMWORD PTR [rbx+64]
movdqu xmm5, XMMWORD PTR [rbx+80]
movdqu xmm6, XMMWORD PTR [rbx+96]
movdqu xmm7, XMMWORD PTR [rbx+112]
pshufd xmm5, xmm5, 57
pshufd xmm6, xmm6, 78
pshufd xmm7, xmm7, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm7, xmm7, 57
pshufd xmm4, xmm4, 78
pshufd xmm5, xmm5, 147
pxor xmm0, xmm12
pxor xmm1, xmm7
pxor xmm2, xmm4
pxor xmm3, xmm5
movdqa xmm8, xmm0
movdqa xmm9, xmm1
movdqa xmm10, xmm2
movdqa xmm11, xmm3
mov eax,2
91:
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
sub rax,1
jne 91b
paddd xmm0, xmm8
paddd xmm1, xmm9
paddd xmm2, xmm10
paddd xmm3, xmm11
movdqa xmm4, xmm0
pshufd xmm5, xmm3, 57
pshufd xmm6, xmm2, 78
pshufd xmm7, xmm1, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm5, xmm5, 147
pshufd xmm4, xmm4, 78
pshufd xmm7, xmm7, 57
movdqu XMMWORD PTR [r12], xmm12
movdqu XMMWORD PTR [r12+16], xmm5
movdqu XMMWORD PTR [r12+32], xmm4
movdqu XMMWORD PTR [r12+48], xmm7
mov r15, r12
add rbx, 128
add rdx, 64
add r12, 64
sub r14, 1
jne 20b
mov rbx, QWORD PTR [r13+64]
mov r12, QWORD PTR [r13+80]
mov r14, QWORD PTR [r13+88]
mov r15, QWORD PTR [r13+96]
mov r13, QWORD PTR [r13+104]
ret
.globl vgps_sse2_two_end
vgps_sse2_two_end:
.globl vgps_sse2_early
.p2align 5
vgps_sse2_early:
mov QWORD PTR [r8+64], rbx
mov QWORD PTR [r8+80], r12
mov QWORD PTR [r8+88], r14
mov QWORD PTR [r8+96], r15
mov QWORD PTR [r8+104], r13
mov r14, rsi
mov rbx, rdi
mov r13, r8
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
mov r12, rdx
add r12, rsi
mov r15, rdi
add r15, rsi
add r15, rsi
sub r15, 64
movdqu xmm4, XMMWORD PTR [r15]
movdqu xmm5, XMMWORD PTR [r15+16]
movdqu xmm6, XMMWORD PTR [r15+32]
movdqu xmm7, XMMWORD PTR [r15+48]
pshufd xmm5, xmm5, 57
pshufd xmm6, xmm6, 78
pshufd xmm7, xmm7, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm7, xmm7, 57
pshufd xmm4, xmm4, 78
pshufd xmm5, xmm5, 147
movdqa xmm0, xmm12
movdqa xmm1, xmm7
movdqa xmm2, xmm4
movdqa xmm3, xmm5
20:
movdqu xmm4, XMMWORD PTR [rbx]
movdqu xmm5, XMMWORD PTR [rbx+16]
movdqu xmm6, XMMWORD PTR [rbx+32]
movdqu xmm7, XMMWORD PTR [rbx+48]
pshufd xmm5, xmm5, 57
pshufd xmm6, xmm6, 78
pshufd xmm7, xmm7, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm7, xmm7, 57
pshufd xmm4, xmm4, 78
pshufd xmm5, xmm5, 147
pxor xmm0, xmm12
pxor xmm1, xmm7
pxor xmm2, xmm4
pxor xmm3, xmm5
movdqa xmm8, xmm0
movdqa xmm9, xmm1
movdqa xmm10, xmm2
movdqa xmm11, xmm3
mov eax,4
90:
sub rax,1
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
jne 90b
paddd xmm0, xmm8
paddd xmm1, xmm9
paddd xmm2, xmm10
paddd xmm3, xmm11
movdqa xmm4, xmm0
pshufd xmm5, xmm3, 57
pshufd xmm6, xmm2, 78
pshufd xmm7, xmm1, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm5, xmm5, 147
pshufd xmm4, xmm4, 78
pshufd xmm7, xmm7, 57
movdqu XMMWORD PTR [rdx], xmm12
movdqu XMMWORD PTR [rdx+16], xmm5
movdqu XMMWORD PTR [rdx+32], xmm4
movdqu XMMWORD PTR [rdx+48], xmm7
movdqu xmm4, XMMWORD PTR [rbx+64]
movdqu xmm5, XMMWORD PTR [rbx+80]
movdqu xmm6, XMMWORD PTR [rbx+96]
movdqu xmm7, XMMWORD PTR [rbx+112]
pshufd xmm5, xmm5, 57
pshufd xmm6, xmm6, 78
pshufd xmm7, xmm7, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm7, xmm7, 57
pshufd xmm4, xmm4, 78
pshufd xmm5, xmm5, 147
pxor xmm0, xmm12
pxor xmm1, xmm7
pxor xmm2, xmm4
pxor xmm3, xmm5
movdqa xmm8, xmm0
movdqa xmm9, xmm1
movdqa xmm10, xmm2
movdqa xmm11, xmm3
mov eax,4
91:
sub rax,1
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
jne 91b
paddd xmm0, xmm8
paddd xmm1, xmm9
paddd xmm2, xmm10
paddd xmm3, xmm11
movdqa xmm4, xmm0
pshufd xmm5, xmm3, 57
pshufd xmm6, xmm2, 78
pshufd xmm7, xmm1, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm5, xmm5, 147
pshufd xmm4, xmm4, 78
pshufd xmm7, xmm7, 57
movdqu XMMWORD PTR [r12], xmm12
movdqu XMMWORD PTR [r12+16], xmm5
movdqu XMMWORD PTR [r12+32], xmm4
movdqu XMMWORD PTR [r12+48], xmm7
mov r15, r12
add rbx, 128
add rdx, 64
add r12, 64
sub r14, 1
jne 20b
mov rbx, QWORD PTR [r13+64]
mov r12, QWORD PTR [r13+80]
mov r14, QWORD PTR [r13+88]
mov r15, QWORD PTR [r13+96]
mov r13, QWORD PTR [r13+104]
ret
.globl vgps_sse2_early_end
vgps_sse2_early_end:
.globl vgps_sse2_align
.p2align 5
vgps_sse2_align:
mov QWORD PTR [r8+64], rbx
mov QWORD PTR [r8+80], r12
mov QWORD PTR [r8+88], r14
mov QWORD PTR [r8+96], r15
mov QWORD PTR [r8+104], r13
mov r14, rsi
mov rbx, rdi
mov r13, r8
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
mov r12, rdx
add r12, rsi
mov r15, rdi
add r15, rsi
add r15, rsi
sub r15, 64
movdqu xmm4, XMMWORD PTR [r15]
movdqu xmm5, XMMWORD PTR [r15+16]
movdqu xmm6, XMMWORD PTR [r15+32]
movdqu xmm7, XMMWORD PTR [r15+48]
pshufd xmm5, xmm5, 57
pshufd xmm6, xmm6, 78
pshufd xmm7, xmm7, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm7, xmm7, 57
pshufd xmm4, xmm4, 78
pshufd xmm5, xmm5, 147
movdqa xmm0, xmm12
movdqa xmm1, xmm7
movdqa xmm2, xmm4
movdqa xmm3, xmm5
20:
movdqu xmm4, XMMWORD PTR [rbx]
movdqu xmm5, XMMWORD PTR [rbx+16]
movdqu xmm6, XMMWORD PTR [rbx+32]
movdqu xmm7, XMMWORD PTR [rbx+48]
pshufd xmm5, xmm5, 57
pshufd xmm6, xmm6, 78
pshufd xmm7, xmm7, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm7, xmm7, 57
pshufd xmm4, xmm4, 78
pshufd xmm5, xmm5, 147
pxor xmm0, xmm12
pxor xmm1, xmm7
pxor xmm2, xmm4
pxor xmm3, xmm5
movdqa xmm8, xmm0
movdqa xmm9, xmm1
movdqa xmm10, xmm2
movdqa xmm11, xmm3
mov eax,4
.p2align 6
90:
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
sub rax,1
jne 90b
paddd xmm0, xmm8
paddd xmm1, xmm9
paddd xmm2, xmm10
paddd xmm3, xmm11
movdqa xmm4, xmm0
pshufd xmm5, xmm3, 57
pshufd xmm6, xmm2, 78
pshufd xmm7, xmm1, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm5, xmm5, 147
pshufd xmm4, xmm4, 78
pshufd xmm7, xmm7, 57
movdqu XMMWORD PTR [rdx], xmm12
movdqu XMMWORD PTR [rdx+16], xmm5
movdqu XMMWORD PTR [rdx+32], xmm4
movdqu XMMWORD PTR [rdx+48], xmm7
movdqu xmm4, XMMWORD PTR [rbx+64]
movdqu xmm5, XMMWORD PTR [rbx+80]
movdqu xmm6, XMMWORD PTR [rbx+96]
movdqu xmm7, XMMWORD PTR [rbx+112]
pshufd xmm5, xmm5, 57
pshufd xmm6, xmm6, 78
pshufd xmm7, xmm7, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm7, xmm7, 57
pshufd xmm4, xmm4, 78
pshufd xmm5, xmm5, 147
pxor xmm0, xmm12
pxor xmm1, xmm7
pxor xmm2, xmm4
pxor xmm3, xmm5
movdqa xmm8, xmm0
movdqa xmm9, xmm1
movdqa xmm10, xmm2
movdqa xmm11, xmm3
mov eax,4
.p2align 6
91:
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 57
pshufd xmm1, xmm1, 147
pshufd xmm2, xmm2, 78
movdqa xmm4, xmm1
movdqa xmm5, xmm1
paddd xmm4, xmm0
paddd xmm5, xmm0
pslld xmm4, 7
psrld xmm5, 25
por xmm4, xmm5
pxor xmm3, xmm4
movdqa xmm4, xmm0
movdqa xmm5, xmm0
paddd xmm4, xmm3
paddd xmm5, xmm3
pslld xmm4, 9
psrld xmm5, 23
por xmm4, xmm5
pxor xmm2, xmm4
movdqa xmm4, xmm3
movdqa xmm5, xmm3
paddd xmm4, xmm2
paddd xmm5, xmm2
pslld xmm4, 13
psrld xmm5, 19
por xmm4, xmm5
pxor xmm1, xmm4
movdqa xmm4, xmm2
movdqa xmm5, xmm2
paddd xmm4, xmm1
paddd xmm5, xmm1
pslld xmm4, 18
psrld xmm5, 14
por xmm4, xmm5
pxor xmm0, xmm4
pshufd xmm3, xmm3, 147
pshufd xmm1, xmm1, 57
pshufd xmm2, xmm2, 78
sub rax,1
jne 91b
paddd xmm0, xmm8
paddd xmm1, xmm9
paddd xmm2, xmm10
paddd xmm3, xmm11
movdqa xmm4, xmm0
pshufd xmm5, xmm3, 57
pshufd xmm6, xmm2, 78
pshufd xmm7, xmm1, 147
movdqa xmm12, xmm4
punpckldq xmm12, xmm5
punpckhdq xmm4, xmm5
movdqa xmm13, xmm6
punpckldq xmm13, xmm7
punpckhdq xmm6, xmm7
movdqa xmm5, xmm12
punpckhqdq xmm5, xmm13
punpcklqdq xmm12, xmm13
movdqa xmm7, xmm4
punpckhqdq xmm7, xmm6
punpcklqdq xmm4, xmm6
pshufd xmm5, xmm5, 147
pshufd xmm4, xmm4, 78
pshufd xmm7, xmm7, 57
movdqu XMMWORD PTR [r12], xmm12
movdqu XMMWORD PTR [r12+16], xmm5
movdqu XMMWORD PTR [r12+32], xmm4
movdqu XMMWORD PTR [r12+48], xmm7
mov r15, r12
add rbx, 128
add rdx, 64
add r12, 64
sub r14, 1
jne 20b
mov rbx, QWORD PTR [r13+64]
mov r12, QWORD PTR [r13+80]
mov r14, QWORD PTR [r13+88]
mov r15, QWORD PTR [r13+96]
mov r13, QWORD PTR [r13+104]
ret
.globl vgps_sse2_align_end
vgps_sse2_align_end:
.globl vgps_scalar_old
.p2align 5
vgps_scalar_old:
mov QWORD PTR [r8+64], rbx
mov QWORD PTR [r8+80], r12
mov QWORD PTR [r8+88], r14
mov QWORD PTR [r8+96], r15
mov QWORD PTR [r8+104], r13
mov r14, rsi
mov rbx, rdi
mov r13, r8
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
mov r12, rdx
add r12, rsi
mov r15, rdi
add r15, rsi
add r15, rsi
sub r15, 64
mov QWORD PTR [r13+24], rbx
mov QWORD PTR [r13+32], rdx
mov QWORD PTR [r13+40], r12
mov QWORD PTR [r13+48], r14
mov rsi, r13
mov rdi, r15
mov ecx, DWORD PTR [rdi]
mov edx, DWORD PTR [rdi+4]
mov r8d, DWORD PTR [rdi+8]
mov r9d, DWORD PTR [rdi+12]
mov r10d, DWORD PTR [rdi+16]
mov r11d, DWORD PTR [rdi+20]
mov ebx, DWORD PTR [rdi+24]
mov eax, DWORD PTR [rdi+28]
mov DWORD PTR [rsi+16], eax
mov r12d, DWORD PTR [rdi+32]
mov r13d, DWORD PTR [rdi+36]
mov r14d, DWORD PTR [rdi+40]
mov r15d, DWORD PTR [rdi+44]
mov eax, DWORD PTR [rdi+48]
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rdi+52]
mov DWORD PTR [rsi+4], eax
mov eax, DWORD PTR [rdi+56]
mov DWORD PTR [rsi+8], eax
mov eax, DWORD PTR [rdi+60]
mov DWORD PTR [rsi+12], eax
20:
mov rax, QWORD PTR [rsi+24]
add rax, 0
mov rdi, QWORD PTR [rsi+32]
xor ecx, DWORD PTR [rax]
mov DWORD PTR [rdi], ecx
xor edx, DWORD PTR [rax+4]
mov DWORD PTR [rdi+4], edx
xor r8d, DWORD PTR [rax+8]
mov DWORD PTR [rdi+8], r8d
xor r9d, DWORD PTR [rax+12]
mov DWORD PTR [rdi+12], r9d
xor r10d, DWORD PTR [rax+16]
mov DWORD PTR [rdi+16], r10d
xor r11d, DWORD PTR [rax+20]
mov DWORD PTR [rdi+20], r11d
xor ebx, DWORD PTR [rax+24]
mov DWORD PTR [rdi+24], ebx
xor r12d, DWORD PTR [rax+32]
mov DWORD PTR [rdi+32], r12d
xor r13d, DWORD PTR [rax+36]
mov DWORD PTR [rdi+36], r13d
xor r14d, DWORD PTR [rax+40]
mov DWORD PTR [rdi+40], r14d
xor r15d, DWORD PTR [rax+44]
mov DWORD PTR [rdi+44], r15d
mov QWORD PTR [rsi+56], rcx
mov ecx, DWORD PTR [rsi]
xor ecx, DWORD PTR [rax+48]
mov DWORD PTR [rdi+48], ecx
mov DWORD PTR [rsi], ecx
mov ecx, DWORD PTR [rsi+4]
xor ecx, DWORD PTR [rax+52]
mov DWORD PTR [rdi+52], ecx
mov DWORD PTR [rsi+4], ecx
mov ecx, DWORD PTR [rsi+8]
xor ecx, DWORD PTR [rax+56]
mov DWORD PTR [rdi+56], ecx
mov DWORD PTR [rsi+8], ecx
mov ecx, DWORD PTR [rsi+12]
xor ecx, DWORD PTR [rax+60]
mov DWORD PTR [rdi+60], ecx
mov DWORD PTR [rsi+12], ecx
mov ecx, DWORD PTR [rsi+16]
xor ecx, DWORD PTR [rax+28]
mov DWORD PTR [rdi+28], ecx
mov DWORD PTR [rsi+16], ecx
mov rcx, QWORD PTR [rsi+56]
movq xmm0, rdi
mov edi, DWORD PTR [rsi+16]
mov eax, ecx
add eax, DWORD PTR [rsi]
ror eax, 25
xor r10d, eax
mov eax, r11d
add eax, edx
ror eax, 25
xor r13d, eax
mov eax, DWORD PTR [rsi+12]
add eax, r15d
ror eax, 25
xor r9d, eax
mov eax, r14d
add eax, ebx
ror eax, 25
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r10d
add eax, ecx
ror eax, 23
xor r12d, eax
mov eax, r13d
add eax, r11d
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r9d
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi+8]
add eax, r14d
ror eax, 23
xor r8d, eax
mov eax, r12d
add eax, r10d
ror eax, 19
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, r13d
ror eax, 19
xor edx, eax
mov eax, edi
add eax, r9d
ror eax, 19
xor r15d, eax
mov eax, r8d
add eax, DWORD PTR [rsi+8]
ror eax, 19
xor ebx, eax
mov eax, DWORD PTR [rsi]
add eax, r12d
ror eax, 14
xor ecx, eax
mov eax, edx
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor r11d, eax
mov eax, r15d
add eax, edi
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, ebx
add eax, r8d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, r9d
ror eax, 25
xor edx, eax
mov eax, r11d
add eax, r10d
ror eax, 25
xor ebx, eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rsi+8]
ror eax, 25
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, r14d
add eax, r13d
ror eax, 25
xor r15d, eax
mov eax, edx
add eax, ecx
ror eax, 23
xor r8d, eax
mov eax, ebx
add eax, r11d
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r15d
add eax, r14d
ror eax, 23
xor r12d, eax
mov eax, r8d
add eax, edx
ror eax, 19
xor r9d, eax
mov eax, edi
add eax, ebx
ror eax, 19
xor r10d, eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rsi]
ror eax, 19
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r12d
add eax, r15d
ror eax, 19
xor r13d, eax
mov eax, r9d
add eax, r8d
ror eax, 14
xor ecx, eax
mov eax, r10d
add eax, edi
ror eax, 14
xor r11d, eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, r13d
add eax, r12d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, DWORD PTR [rsi]
ror eax, 25
xor r10d, eax
mov eax, r11d
add eax, edx
ror eax, 25
xor r13d, eax
mov eax, DWORD PTR [rsi+12]
add eax, r15d
ror eax, 25
xor r9d, eax
mov eax, r14d
add eax, ebx
ror eax, 25
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r10d
add eax, ecx
ror eax, 23
xor r12d, eax
mov eax, r13d
add eax, r11d
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r9d
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi+8]
add eax, r14d
ror eax, 23
xor r8d, eax
mov eax, r12d
add eax, r10d
ror eax, 19
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, r13d
ror eax, 19
xor edx, eax
mov eax, edi
add eax, r9d
ror eax, 19
xor r15d, eax
mov eax, r8d
add eax, DWORD PTR [rsi+8]
ror eax, 19
xor ebx, eax
mov eax, DWORD PTR [rsi]
add eax, r12d
ror eax, 14
xor ecx, eax
mov eax, edx
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor r11d, eax
mov eax, r15d
add eax, edi
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, ebx
add eax, r8d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, r9d
ror eax, 25
xor edx, eax
mov eax, r11d
add eax, r10d
ror eax, 25
xor ebx, eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rsi+8]
ror eax, 25
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, r14d
add eax, r13d
ror eax, 25
xor r15d, eax
mov eax, edx
add eax, ecx
ror eax, 23
xor r8d, eax
mov eax, ebx
add eax, r11d
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r15d
add eax, r14d
ror eax, 23
xor r12d, eax
mov eax, r8d
add eax, edx
ror eax, 19
xor r9d, eax
mov eax, edi
add eax, ebx
ror eax, 19
xor r10d, eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rsi]
ror eax, 19
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r12d
add eax, r15d
ror eax, 19
xor r13d, eax
mov eax, r9d
add eax, r8d
ror eax, 14
xor ecx, eax
mov eax, r10d
add eax, edi
ror eax, 14
xor r11d, eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, r13d
add eax, r12d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, DWORD PTR [rsi]
ror eax, 25
xor r10d, eax
mov eax, r11d
add eax, edx
ror eax, 25
xor r13d, eax
mov eax, DWORD PTR [rsi+12]
add eax, r15d
ror eax, 25
xor r9d, eax
mov eax, r14d
add eax, ebx
ror eax, 25
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r10d
add eax, ecx
ror eax, 23
xor r12d, eax
mov eax, r13d
add eax, r11d
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r9d
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi+8]
add eax, r14d
ror eax, 23
xor r8d, eax
mov eax, r12d
add eax, r10d
ror eax, 19
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, r13d
ror eax, 19
xor edx, eax
mov eax, edi
add eax, r9d
ror eax, 19
xor r15d, eax
mov eax, r8d
add eax, DWORD PTR [rsi+8]
ror eax, 19
xor ebx, eax
mov eax, DWORD PTR [rsi]
add eax, r12d
ror eax, 14
xor ecx, eax
mov eax, edx
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor r11d, eax
mov eax, r15d
add eax, edi
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, ebx
add eax, r8d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, r9d
ror eax, 25
xor edx, eax
mov eax, r11d
add eax, r10d
ror eax, 25
xor ebx, eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rsi+8]
ror eax, 25
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, r14d
add eax, r13d
ror eax, 25
xor r15d, eax
mov eax, edx
add eax, ecx
ror eax, 23
xor r8d, eax
mov eax, ebx
add eax, r11d
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r15d
add eax, r14d
ror eax, 23
xor r12d, eax
mov eax, r8d
add eax, edx
ror eax, 19
xor r9d, eax
mov eax, edi
add eax, ebx
ror eax, 19
xor r10d, eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rsi]
ror eax, 19
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r12d
add eax, r15d
ror eax, 19
xor r13d, eax
mov eax, r9d
add eax, r8d
ror eax, 14
xor ecx, eax
mov eax, r10d
add eax, edi
ror eax, 14
xor r11d, eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, r13d
add eax, r12d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, DWORD PTR [rsi]
ror eax, 25
xor r10d, eax
mov eax, r11d
add eax, edx
ror eax, 25
xor r13d, eax
mov eax, DWORD PTR [rsi+12]
add eax, r15d
ror eax, 25
xor r9d, eax
mov eax, r14d
add eax, ebx
ror eax, 25
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r10d
add eax, ecx
ror eax, 23
xor r12d, eax
mov eax, r13d
add eax, r11d
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r9d
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi+8]
add eax, r14d
ror eax, 23
xor r8d, eax
mov eax, r12d
add eax, r10d
ror eax, 19
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, r13d
ror eax, 19
xor edx, eax
mov eax, edi
add eax, r9d
ror eax, 19
xor r15d, eax
mov eax, r8d
add eax, DWORD PTR [rsi+8]
ror eax, 19
xor ebx, eax
mov eax, DWORD PTR [rsi]
add eax, r12d
ror eax, 14
xor ecx, eax
mov eax, edx
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor r11d, eax
mov eax, r15d
add eax, edi
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, ebx
add eax, r8d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, r9d
ror eax, 25
xor edx, eax
mov eax, r11d
add eax, r10d
ror eax, 25
xor ebx, eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rsi+8]
ror eax, 25
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, r14d
add eax, r13d
ror eax, 25
xor r15d, eax
mov eax, edx
add eax, ecx
ror eax, 23
xor r8d, eax
mov eax, ebx
add eax, r11d
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r15d
add eax, r14d
ror eax, 23
xor r12d, eax
mov eax, r8d
add eax, edx
ror eax, 19
xor r9d, eax
mov eax, edi
add eax, ebx
ror eax, 19
xor r10d, eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rsi]
ror eax, 19
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r12d
add eax, r15d
ror eax, 19
xor r13d, eax
mov eax, r9d
add eax, r8d
ror eax, 14
xor ecx, eax
mov eax, r10d
add eax, edi
ror eax, 14
xor r11d, eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, r13d
add eax, r12d
ror eax, 14
xor r14d, eax
mov DWORD PTR [rsi+16], edi
movq rdi, xmm0
add ecx, DWORD PTR [rdi]
mov DWORD PTR [rdi], ecx
add edx, DWORD PTR [rdi+4]
mov DWORD PTR [rdi+4], edx
add r8d, DWORD PTR [rdi+8]
mov DWORD PTR [rdi+8], r8d
add r9d, DWORD PTR [rdi+12]
mov DWORD PTR [rdi+12], r9d
add r10d, DWORD PTR [rdi+16]
mov DWORD PTR [rdi+16], r10d
add r11d, DWORD PTR [rdi+20]
mov DWORD PTR [rdi+20], r11d
add ebx, DWORD PTR [rdi+24]
mov DWORD PTR [rdi+24], ebx
mov eax, DWORD PTR [rsi+16]
add eax, DWORD PTR [rdi+28]
mov DWORD PTR [rdi+28], eax
mov DWORD PTR [rsi+16], eax
add r12d, DWORD PTR [rdi+32]
mov DWORD PTR [rdi+32], r12d
add r13d, DWORD PTR [rdi+36]
mov DWORD PTR [rdi+36], r13d
add r14d, DWORD PTR [rdi+40]
mov DWORD PTR [rdi+40], r14d
add r15d, DWORD PTR [rdi+44]
mov DWORD PTR [rdi+44], r15d
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rdi+48]
mov DWORD PTR [rdi+48], eax
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rdi+52]
mov DWORD PTR [rdi+52], eax
mov DWORD PTR [rsi+4], eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rdi+56]
mov DWORD PTR [rdi+56], eax
mov DWORD PTR [rsi+8], eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rdi+60]
mov DWORD PTR [rdi+60], eax
mov DWORD PTR [rsi+12], eax
mov rax, QWORD PTR [rsi+24]
add rax, 64
mov rdi, QWORD PTR [rsi+40]
xor ecx, DWORD PTR [rax]
mov DWORD PTR [rdi], ecx
xor edx, DWORD PTR [rax+4]
mov DWORD PTR [rdi+4], edx
xor r8d, DWORD PTR [rax+8]
mov DWORD PTR [rdi+8], r8d
xor r9d, DWORD PTR [rax+12]
mov DWORD PTR [rdi+12], r9d
xor r10d, DWORD PTR [rax+16]
mov DWORD PTR [rdi+16], r10d
xor r11d, DWORD PTR [rax+20]
mov DWORD PTR [rdi+20], r11d
xor ebx, DWORD PTR [rax+24]
mov DWORD PTR [rdi+24], ebx
xor r12d, DWORD PTR [rax+32]
mov DWORD PTR [rdi+32], r12d
xor r13d, DWORD PTR [rax+36]
mov DWORD PTR [rdi+36], r13d
xor r14d, DWORD PTR [rax+40]
mov DWORD PTR [rdi+40], r14d
xor r15d, DWORD PTR [rax+44]
mov DWORD PTR [rdi+44], r15d
mov QWORD PTR [rsi+56], rcx
mov ecx, DWORD PTR [rsi]
xor ecx, DWORD PTR [rax+48]
mov DWORD PTR [rdi+48], ecx
mov DWORD PTR [rsi], ecx
mov ecx, DWORD PTR [rsi+4]
xor ecx, DWORD PTR [rax+52]
mov DWORD PTR [rdi+52], ecx
mov DWORD PTR [rsi+4], ecx
mov ecx, DWORD PTR [rsi+8]
xor ecx, DWORD PTR [rax+56]
mov DWORD PTR [rdi+56], ecx
mov DWORD PTR [rsi+8], ecx
mov ecx, DWORD PTR [rsi+12]
xor ecx, DWORD PTR [rax+60]
mov DWORD PTR [rdi+60], ecx
mov DWORD PTR [rsi+12], ecx
mov ecx, DWORD PTR [rsi+16]
xor ecx, DWORD PTR [rax+28]
mov DWORD PTR [rdi+28], ecx
mov DWORD PTR [rsi+16], ecx
mov rcx, QWORD PTR [rsi+56]
movq xmm0, rdi
mov edi, DWORD PTR [rsi+16]
mov eax, ecx
add eax, DWORD PTR [rsi]
ror eax, 25
xor r10d, eax
mov eax, r11d
add eax, edx
ror eax, 25
xor r13d, eax
mov eax, DWORD PTR [rsi+12]
add eax, r15d
ror eax, 25
xor r9d, eax
mov eax, r14d
add eax, ebx
ror eax, 25
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r10d
add eax, ecx
ror eax, 23
xor r12d, eax
mov eax, r13d
add eax, r11d
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r9d
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi+8]
add eax, r14d
ror eax, 23
xor r8d, eax
mov eax, r12d
add eax, r10d
ror eax, 19
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, r13d
ror eax, 19
xor edx, eax
mov eax, edi
add eax, r9d
ror eax, 19
xor r15d, eax
mov eax, r8d
add eax, DWORD PTR [rsi+8]
ror eax, 19
xor ebx, eax
mov eax, DWORD PTR [rsi]
add eax, r12d
ror eax, 14
xor ecx, eax
mov eax, edx
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor r11d, eax
mov eax, r15d
add eax, edi
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, ebx
add eax, r8d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, r9d
ror eax, 25
xor edx, eax
mov eax, r11d
add eax, r10d
ror eax, 25
xor ebx, eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rsi+8]
ror eax, 25
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, r14d
add eax, r13d
ror eax, 25
xor r15d, eax
mov eax, edx
add eax, ecx
ror eax, 23
xor r8d, eax
mov eax, ebx
add eax, r11d
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r15d
add eax, r14d
ror eax, 23
xor r12d, eax
mov eax, r8d
add eax, edx
ror eax, 19
xor r9d, eax
mov eax, edi
add eax, ebx
ror eax, 19
xor r10d, eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rsi]
ror eax, 19
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r12d
add eax, r15d
ror eax, 19
xor r13d, eax
mov eax, r9d
add eax, r8d
ror eax, 14
xor ecx, eax
mov eax, r10d
add eax, edi
ror eax, 14
xor r11d, eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, r13d
add eax, r12d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, DWORD PTR [rsi]
ror eax, 25
xor r10d, eax
mov eax, r11d
add eax, edx
ror eax, 25
xor r13d, eax
mov eax, DWORD PTR [rsi+12]
add eax, r15d
ror eax, 25
xor r9d, eax
mov eax, r14d
add eax, ebx
ror eax, 25
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r10d
add eax, ecx
ror eax, 23
xor r12d, eax
mov eax, r13d
add eax, r11d
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r9d
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi+8]
add eax, r14d
ror eax, 23
xor r8d, eax
mov eax, r12d
add eax, r10d
ror eax, 19
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, r13d
ror eax, 19
xor edx, eax
mov eax, edi
add eax, r9d
ror eax, 19
xor r15d, eax
mov eax, r8d
add eax, DWORD PTR [rsi+8]
ror eax, 19
xor ebx, eax
mov eax, DWORD PTR [rsi]
add eax, r12d
ror eax, 14
xor ecx, eax
mov eax, edx
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor r11d, eax
mov eax, r15d
add eax, edi
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, ebx
add eax, r8d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, r9d
ror eax, 25
xor edx, eax
mov eax, r11d
add eax, r10d
ror eax, 25
xor ebx, eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rsi+8]
ror eax, 25
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, r14d
add eax, r13d
ror eax, 25
xor r15d, eax
mov eax, edx
add eax, ecx
ror eax, 23
xor r8d, eax
mov eax, ebx
add eax, r11d
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r15d
add eax, r14d
ror eax, 23
xor r12d, eax
mov eax, r8d
add eax, edx
ror eax, 19
xor r9d, eax
mov eax, edi
add eax, ebx
ror eax, 19
xor r10d, eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rsi]
ror eax, 19
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r12d
add eax, r15d
ror eax, 19
xor r13d, eax
mov eax, r9d
add eax, r8d
ror eax, 14
xor ecx, eax
mov eax, r10d
add eax, edi
ror eax, 14
xor r11d, eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, r13d
add eax, r12d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, DWORD PTR [rsi]
ror eax, 25
xor r10d, eax
mov eax, r11d
add eax, edx
ror eax, 25
xor r13d, eax
mov eax, DWORD PTR [rsi+12]
add eax, r15d
ror eax, 25
xor r9d, eax
mov eax, r14d
add eax, ebx
ror eax, 25
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r10d
add eax, ecx
ror eax, 23
xor r12d, eax
mov eax, r13d
add eax, r11d
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r9d
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi+8]
add eax, r14d
ror eax, 23
xor r8d, eax
mov eax, r12d
add eax, r10d
ror eax, 19
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, r13d
ror eax, 19
xor edx, eax
mov eax, edi
add eax, r9d
ror eax, 19
xor r15d, eax
mov eax, r8d
add eax, DWORD PTR [rsi+8]
ror eax, 19
xor ebx, eax
mov eax, DWORD PTR [rsi]
add eax, r12d
ror eax, 14
xor ecx, eax
mov eax, edx
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor r11d, eax
mov eax, r15d
add eax, edi
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, ebx
add eax, r8d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, r9d
ror eax, 25
xor edx, eax
mov eax, r11d
add eax, r10d
ror eax, 25
xor ebx, eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rsi+8]
ror eax, 25
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, r14d
add eax, r13d
ror eax, 25
xor r15d, eax
mov eax, edx
add eax, ecx
ror eax, 23
xor r8d, eax
mov eax, ebx
add eax, r11d
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r15d
add eax, r14d
ror eax, 23
xor r12d, eax
mov eax, r8d
add eax, edx
ror eax, 19
xor r9d, eax
mov eax, edi
add eax, ebx
ror eax, 19
xor r10d, eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rsi]
ror eax, 19
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r12d
add eax, r15d
ror eax, 19
xor r13d, eax
mov eax, r9d
add eax, r8d
ror eax, 14
xor ecx, eax
mov eax, r10d
add eax, edi
ror eax, 14
xor r11d, eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, r13d
add eax, r12d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, DWORD PTR [rsi]
ror eax, 25
xor r10d, eax
mov eax, r11d
add eax, edx
ror eax, 25
xor r13d, eax
mov eax, DWORD PTR [rsi+12]
add eax, r15d
ror eax, 25
xor r9d, eax
mov eax, r14d
add eax, ebx
ror eax, 25
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r10d
add eax, ecx
ror eax, 23
xor r12d, eax
mov eax, r13d
add eax, r11d
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r9d
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi+8]
add eax, r14d
ror eax, 23
xor r8d, eax
mov eax, r12d
add eax, r10d
ror eax, 19
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, r13d
ror eax, 19
xor edx, eax
mov eax, edi
add eax, r9d
ror eax, 19
xor r15d, eax
mov eax, r8d
add eax, DWORD PTR [rsi+8]
ror eax, 19
xor ebx, eax
mov eax, DWORD PTR [rsi]
add eax, r12d
ror eax, 14
xor ecx, eax
mov eax, edx
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor r11d, eax
mov eax, r15d
add eax, edi
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, ebx
add eax, r8d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, r9d
ror eax, 25
xor edx, eax
mov eax, r11d
add eax, r10d
ror eax, 25
xor ebx, eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rsi+8]
ror eax, 25
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, r14d
add eax, r13d
ror eax, 25
xor r15d, eax
mov eax, edx
add eax, ecx
ror eax, 23
xor r8d, eax
mov eax, ebx
add eax, r11d
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r15d
add eax, r14d
ror eax, 23
xor r12d, eax
mov eax, r8d
add eax, edx
ror eax, 19
xor r9d, eax
mov eax, edi
add eax, ebx
ror eax, 19
xor r10d, eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rsi]
ror eax, 19
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r12d
add eax, r15d
ror eax, 19
xor r13d, eax
mov eax, r9d
add eax, r8d
ror eax, 14
xor ecx, eax
mov eax, r10d
add eax, edi
ror eax, 14
xor r11d, eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, r13d
add eax, r12d
ror eax, 14
xor r14d, eax
mov DWORD PTR [rsi+16], edi
movq rdi, xmm0
add ecx, DWORD PTR [rdi]
mov DWORD PTR [rdi], ecx
add edx, DWORD PTR [rdi+4]
mov DWORD PTR [rdi+4], edx
add r8d, DWORD PTR [rdi+8]
mov DWORD PTR [rdi+8], r8d
add r9d, DWORD PTR [rdi+12]
mov DWORD PTR [rdi+12], r9d
add r10d, DWORD PTR [rdi+16]
mov DWORD PTR [rdi+16], r10d
add r11d, DWORD PTR [rdi+20]
mov DWORD PTR [rdi+20], r11d
add ebx, DWORD PTR [rdi+24]
mov DWORD PTR [rdi+24], ebx
mov eax, DWORD PTR [rsi+16]
add eax, DWORD PTR [rdi+28]
mov DWORD PTR [rdi+28], eax
mov DWORD PTR [rsi+16], eax
add r12d, DWORD PTR [rdi+32]
mov DWORD PTR [rdi+32], r12d
add r13d, DWORD PTR [rdi+36]
mov DWORD PTR [rdi+36], r13d
add r14d, DWORD PTR [rdi+40]
mov DWORD PTR [rdi+40], r14d
add r15d, DWORD PTR [rdi+44]
mov DWORD PTR [rdi+44], r15d
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rdi+48]
mov DWORD PTR [rdi+48], eax
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rdi+52]
mov DWORD PTR [rdi+52], eax
mov DWORD PTR [rsi+4], eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rdi+56]
mov DWORD PTR [rdi+56], eax
mov DWORD PTR [rsi+8], eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rdi+60]
mov DWORD PTR [rdi+60], eax
mov DWORD PTR [rsi+12], eax
mov rax, QWORD PTR [rsi+24]
add rax, 128
mov QWORD PTR [rsi+24], rax
mov rax, QWORD PTR [rsi+32]
add rax, 64
mov QWORD PTR [rsi+32], rax
mov rax, QWORD PTR [rsi+40]
add rax, 64
mov QWORD PTR [rsi+40], rax
mov rax, QWORD PTR [rsi+48]
sub rax, 1
mov QWORD PTR [rsi+48], rax
jne 20b
mov rbx, QWORD PTR [rsi+64]
mov r12, QWORD PTR [rsi+80]
mov r14, QWORD PTR [rsi+88]
mov r15, QWORD PTR [rsi+96]
mov r13, QWORD PTR [rsi+104]
ret
.globl vgps_scalar_old_end
vgps_scalar_old_end:
.globl vgps_scalar_new
.p2align 5
vgps_scalar_new:
mov QWORD PTR [r8+64], rbx
mov QWORD PTR [r8+80], r12
mov QWORD PTR [r8+88], r14
mov QWORD PTR [r8+96], r15
mov QWORD PTR [r8+104], r13
mov r14, rsi
mov rbx, rdi
mov r13, r8
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
mov r12, rdx
add r12, rsi
mov r15, rdi
add r15, rsi
add r15, rsi
sub r15, 64
mov QWORD PTR [r13+24], rbx
mov QWORD PTR [r13+32], rdx
mov QWORD PTR [r13+40], r12
mov QWORD PTR [r13+48], r14
mov rsi, r13
mov rdi, r15
mov ecx, DWORD PTR [rdi]
mov edx, DWORD PTR [rdi+4]
mov r8d, DWORD PTR [rdi+8]
mov r9d, DWORD PTR [rdi+12]
mov r10d, DWORD PTR [rdi+16]
mov r11d, DWORD PTR [rdi+20]
mov ebx, DWORD PTR [rdi+24]
mov eax, DWORD PTR [rdi+28]
mov DWORD PTR [rsi+16], eax
mov r12d, DWORD PTR [rdi+32]
mov r13d, DWORD PTR [rdi+36]
mov r14d, DWORD PTR [rdi+40]
mov r15d, DWORD PTR [rdi+44]
mov eax, DWORD PTR [rdi+48]
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rdi+52]
mov DWORD PTR [rsi+4], eax
mov eax, DWORD PTR [rdi+56]
mov DWORD PTR [rsi+8], eax
mov eax, DWORD PTR [rdi+60]
mov DWORD PTR [rsi+12], eax
20:
mov rax, QWORD PTR [rsi+24]
add rax, 0
mov rdi, QWORD PTR [rsi+32]
xor ecx, DWORD PTR [rax]
mov DWORD PTR [rdi], ecx
xor edx, DWORD PTR [rax+4]
mov DWORD PTR [rdi+4], edx
xor r8d, DWORD PTR [rax+8]
mov DWORD PTR [rdi+8], r8d
xor r9d, DWORD PTR [rax+12]
mov DWORD PTR [rdi+12], r9d
xor r10d, DWORD PTR [rax+16]
mov DWORD PTR [rdi+16], r10d
xor r11d, DWORD PTR [rax+20]
mov DWORD PTR [rdi+20], r11d
xor ebx, DWORD PTR [rax+24]
mov DWORD PTR [rdi+24], ebx
xor r12d, DWORD PTR [rax+32]
mov DWORD PTR [rdi+32], r12d
xor r13d, DWORD PTR [rax+36]
mov DWORD PTR [rdi+36], r13d
xor r14d, DWORD PTR [rax+40]
mov DWORD PTR [rdi+40], r14d
xor r15d, DWORD PTR [rax+44]
mov DWORD PTR [rdi+44], r15d
mov QWORD PTR [rsi+56], rcx
mov ecx, DWORD PTR [rsi]
xor ecx, DWORD PTR [rax+48]
mov DWORD PTR [rdi+48], ecx
mov DWORD PTR [rsi], ecx
mov ecx, DWORD PTR [rsi+4]
xor ecx, DWORD PTR [rax+52]
mov DWORD PTR [rdi+52], ecx
mov DWORD PTR [rsi+4], ecx
mov ecx, DWORD PTR [rsi+8]
xor ecx, DWORD PTR [rax+56]
mov DWORD PTR [rdi+56], ecx
mov DWORD PTR [rsi+8], ecx
mov ecx, DWORD PTR [rsi+12]
xor ecx, DWORD PTR [rax+60]
mov DWORD PTR [rdi+60], ecx
mov DWORD PTR [rsi+12], ecx
mov ecx, DWORD PTR [rsi+16]
xor ecx, DWORD PTR [rax+28]
mov DWORD PTR [rdi+28], ecx
mov DWORD PTR [rsi+16], ecx
mov rcx, QWORD PTR [rsi+56]
movq xmm0, rdi
mov edi, DWORD PTR [rsi+16]
mov eax,4
movq xmm1,rax
90:
mov eax, ecx
add eax, DWORD PTR [rsi]
ror eax, 25
xor r10d, eax
mov eax, r11d
add eax, edx
ror eax, 25
xor r13d, eax
mov eax, DWORD PTR [rsi+12]
add eax, r15d
ror eax, 25
xor r9d, eax
mov eax, r14d
add eax, ebx
ror eax, 25
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r10d
add eax, ecx
ror eax, 23
xor r12d, eax
mov eax, r13d
add eax, r11d
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r9d
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi+8]
add eax, r14d
ror eax, 23
xor r8d, eax
mov eax, r12d
add eax, r10d
ror eax, 19
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, r13d
ror eax, 19
xor edx, eax
mov eax, edi
add eax, r9d
ror eax, 19
xor r15d, eax
mov eax, r8d
add eax, DWORD PTR [rsi+8]
ror eax, 19
xor ebx, eax
mov eax, DWORD PTR [rsi]
add eax, r12d
ror eax, 14
xor ecx, eax
mov eax, edx
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor r11d, eax
mov eax, r15d
add eax, edi
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, ebx
add eax, r8d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, r9d
ror eax, 25
xor edx, eax
mov eax, r11d
add eax, r10d
ror eax, 25
xor ebx, eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rsi+8]
ror eax, 25
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, r14d
add eax, r13d
ror eax, 25
xor r15d, eax
mov eax, edx
add eax, ecx
ror eax, 23
xor r8d, eax
mov eax, ebx
add eax, r11d
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r15d
add eax, r14d
ror eax, 23
xor r12d, eax
mov eax, r8d
add eax, edx
ror eax, 19
xor r9d, eax
mov eax, edi
add eax, ebx
ror eax, 19
xor r10d, eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rsi]
ror eax, 19
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r12d
add eax, r15d
ror eax, 19
xor r13d, eax
mov eax, r9d
add eax, r8d
ror eax, 14
xor ecx, eax
mov eax, r10d
add eax, edi
ror eax, 14
xor r11d, eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, r13d
add eax, r12d
ror eax, 14
xor r14d, eax
movq rax,xmm1
sub rax,1
movq xmm1,rax
jne 90b
mov DWORD PTR [rsi+16], edi
movq rdi, xmm0
add ecx, DWORD PTR [rdi]
mov DWORD PTR [rdi], ecx
add edx, DWORD PTR [rdi+4]
mov DWORD PTR [rdi+4], edx
add r8d, DWORD PTR [rdi+8]
mov DWORD PTR [rdi+8], r8d
add r9d, DWORD PTR [rdi+12]
mov DWORD PTR [rdi+12], r9d
add r10d, DWORD PTR [rdi+16]
mov DWORD PTR [rdi+16], r10d
add r11d, DWORD PTR [rdi+20]
mov DWORD PTR [rdi+20], r11d
add ebx, DWORD PTR [rdi+24]
mov DWORD PTR [rdi+24], ebx
mov eax, DWORD PTR [rsi+16]
add eax, DWORD PTR [rdi+28]
mov DWORD PTR [rdi+28], eax
mov DWORD PTR [rsi+16], eax
add r12d, DWORD PTR [rdi+32]
mov DWORD PTR [rdi+32], r12d
add r13d, DWORD PTR [rdi+36]
mov DWORD PTR [rdi+36], r13d
add r14d, DWORD PTR [rdi+40]
mov DWORD PTR [rdi+40], r14d
add r15d, DWORD PTR [rdi+44]
mov DWORD PTR [rdi+44], r15d
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rdi+48]
mov DWORD PTR [rdi+48], eax
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rdi+52]
mov DWORD PTR [rdi+52], eax
mov DWORD PTR [rsi+4], eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rdi+56]
mov DWORD PTR [rdi+56], eax
mov DWORD PTR [rsi+8], eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rdi+60]
mov DWORD PTR [rdi+60], eax
mov DWORD PTR [rsi+12], eax
mov rax, QWORD PTR [rsi+24]
add rax, 64
mov rdi, QWORD PTR [rsi+40]
xor ecx, DWORD PTR [rax]
mov DWORD PTR [rdi], ecx
xor edx, DWORD PTR [rax+4]
mov DWORD PTR [rdi+4], edx
xor r8d, DWORD PTR [rax+8]
mov DWORD PTR [rdi+8], r8d
xor r9d, DWORD PTR [rax+12]
mov DWORD PTR [rdi+12], r9d
xor r10d, DWORD PTR [rax+16]
mov DWORD PTR [rdi+16], r10d
xor r11d, DWORD PTR [rax+20]
mov DWORD PTR [rdi+20], r11d
xor ebx, DWORD PTR [rax+24]
mov DWORD PTR [rdi+24], ebx
xor r12d, DWORD PTR [rax+32]
mov DWORD PTR [rdi+32], r12d
xor r13d, DWORD PTR [rax+36]
mov DWORD PTR [rdi+36], r13d
xor r14d, DWORD PTR [rax+40]
mov DWORD PTR [rdi+40], r14d
xor r15d, DWORD PTR [rax+44]
mov DWORD PTR [rdi+44], r15d
mov QWORD PTR [rsi+56], rcx
mov ecx, DWORD PTR [rsi]
xor ecx, DWORD PTR [rax+48]
mov DWORD PTR [rdi+48], ecx
mov DWORD PTR [rsi], ecx
mov ecx, DWORD PTR [rsi+4]
xor ecx, DWORD PTR [rax+52]
mov DWORD PTR [rdi+52], ecx
mov DWORD PTR [rsi+4], ecx
mov ecx, DWORD PTR [rsi+8]
xor ecx, DWORD PTR [rax+56]
mov DWORD PTR [rdi+56], ecx
mov DWORD PTR [rsi+8], ecx
mov ecx, DWORD PTR [rsi+12]
xor ecx, DWORD PTR [rax+60]
mov DWORD PTR [rdi+60], ecx
mov DWORD PTR [rsi+12], ecx
mov ecx, DWORD PTR [rsi+16]
xor ecx, DWORD PTR [rax+28]
mov DWORD PTR [rdi+28], ecx
mov DWORD PTR [rsi+16], ecx
mov rcx, QWORD PTR [rsi+56]
movq xmm0, rdi
mov edi, DWORD PTR [rsi+16]
mov eax,4
movq xmm1,rax
91:
mov eax, ecx
add eax, DWORD PTR [rsi]
ror eax, 25
xor r10d, eax
mov eax, r11d
add eax, edx
ror eax, 25
xor r13d, eax
mov eax, DWORD PTR [rsi+12]
add eax, r15d
ror eax, 25
xor r9d, eax
mov eax, r14d
add eax, ebx
ror eax, 25
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r10d
add eax, ecx
ror eax, 23
xor r12d, eax
mov eax, r13d
add eax, r11d
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r9d
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi+8]
add eax, r14d
ror eax, 23
xor r8d, eax
mov eax, r12d
add eax, r10d
ror eax, 19
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, r13d
ror eax, 19
xor edx, eax
mov eax, edi
add eax, r9d
ror eax, 19
xor r15d, eax
mov eax, r8d
add eax, DWORD PTR [rsi+8]
ror eax, 19
xor ebx, eax
mov eax, DWORD PTR [rsi]
add eax, r12d
ror eax, 14
xor ecx, eax
mov eax, edx
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor r11d, eax
mov eax, r15d
add eax, edi
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, ebx
add eax, r8d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, r9d
ror eax, 25
xor edx, eax
mov eax, r11d
add eax, r10d
ror eax, 25
xor ebx, eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rsi+8]
ror eax, 25
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, r14d
add eax, r13d
ror eax, 25
xor r15d, eax
mov eax, edx
add eax, ecx
ror eax, 23
xor r8d, eax
mov eax, ebx
add eax, r11d
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r15d
add eax, r14d
ror eax, 23
xor r12d, eax
mov eax, r8d
add eax, edx
ror eax, 19
xor r9d, eax
mov eax, edi
add eax, ebx
ror eax, 19
xor r10d, eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rsi]
ror eax, 19
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r12d
add eax, r15d
ror eax, 19
xor r13d, eax
mov eax, r9d
add eax, r8d
ror eax, 14
xor ecx, eax
mov eax, r10d
add eax, edi
ror eax, 14
xor r11d, eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, r13d
add eax, r12d
ror eax, 14
xor r14d, eax
movq rax,xmm1
sub rax,1
movq xmm1,rax
jne 91b
mov DWORD PTR [rsi+16], edi
movq rdi, xmm0
add ecx, DWORD PTR [rdi]
mov DWORD PTR [rdi], ecx
add edx, DWORD PTR [rdi+4]
mov DWORD PTR [rdi+4], edx
add r8d, DWORD PTR [rdi+8]
mov DWORD PTR [rdi+8], r8d
add r9d, DWORD PTR [rdi+12]
mov DWORD PTR [rdi+12], r9d
add r10d, DWORD PTR [rdi+16]
mov DWORD PTR [rdi+16], r10d
add r11d, DWORD PTR [rdi+20]
mov DWORD PTR [rdi+20], r11d
add ebx, DWORD PTR [rdi+24]
mov DWORD PTR [rdi+24], ebx
mov eax, DWORD PTR [rsi+16]
add eax, DWORD PTR [rdi+28]
mov DWORD PTR [rdi+28], eax
mov DWORD PTR [rsi+16], eax
add r12d, DWORD PTR [rdi+32]
mov DWORD PTR [rdi+32], r12d
add r13d, DWORD PTR [rdi+36]
mov DWORD PTR [rdi+36], r13d
add r14d, DWORD PTR [rdi+40]
mov DWORD PTR [rdi+40], r14d
add r15d, DWORD PTR [rdi+44]
mov DWORD PTR [rdi+44], r15d
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rdi+48]
mov DWORD PTR [rdi+48], eax
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rdi+52]
mov DWORD PTR [rdi+52], eax
mov DWORD PTR [rsi+4], eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rdi+56]
mov DWORD PTR [rdi+56], eax
mov DWORD PTR [rsi+8], eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rdi+60]
mov DWORD PTR [rdi+60], eax
mov DWORD PTR [rsi+12], eax
mov rax, QWORD PTR [rsi+24]
add rax, 128
mov QWORD PTR [rsi+24], rax
mov rax, QWORD PTR [rsi+32]
add rax, 64
mov QWORD PTR [rsi+32], rax
mov rax, QWORD PTR [rsi+40]
add rax, 64
mov QWORD PTR [rsi+40], rax
mov rax, QWORD PTR [rsi+48]
sub rax, 1
mov QWORD PTR [rsi+48], rax
jne 20b
mov rbx, QWORD PTR [rsi+64]
mov r12, QWORD PTR [rsi+80]
mov r14, QWORD PTR [rsi+88]
mov r15, QWORD PTR [rsi+96]
mov r13, QWORD PTR [rsi+104]
ret
.globl vgps_scalar_new_end
vgps_scalar_new_end:
.globl vgps_scalar_two
.p2align 5
vgps_scalar_two:
mov QWORD PTR [r8+64], rbx
mov QWORD PTR [r8+80], r12
mov QWORD PTR [r8+88], r14
mov QWORD PTR [r8+96], r15
mov QWORD PTR [r8+104], r13
mov r14, rsi
mov rbx, rdi
mov r13, r8
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
add rsi, rsi
mov r12, rdx
add r12, rsi
mov r15, rdi
add r15, rsi
add r15, rsi
sub r15, 64
mov QWORD PTR [r13+24], rbx
mov QWORD PTR [r13+32], rdx
mov QWORD PTR [r13+40], r12
mov QWORD PTR [r13+48], r14
mov rsi, r13
mov rdi, r15
mov ecx, DWORD PTR [rdi]
mov edx, DWORD PTR [rdi+4]
mov r8d, DWORD PTR [rdi+8]
mov r9d, DWORD PTR [rdi+12]
mov r10d, DWORD PTR [rdi+16]
mov r11d, DWORD PTR [rdi+20]
mov ebx, DWORD PTR [rdi+24]
mov eax, DWORD PTR [rdi+28]
mov DWORD PTR [rsi+16], eax
mov r12d, DWORD PTR [rdi+32]
mov r13d, DWORD PTR [rdi+36]
mov r14d, DWORD PTR [rdi+40]
mov r15d, DWORD PTR [rdi+44]
mov eax, DWORD PTR [rdi+48]
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rdi+52]
mov DWORD PTR [rsi+4], eax
mov eax, DWORD PTR [rdi+56]
mov DWORD PTR [rsi+8], eax
mov eax, DWORD PTR [rdi+60]
mov DWORD PTR [rsi+12], eax
20:
mov rax, QWORD PTR [rsi+24]
add rax, 0
mov rdi, QWORD PTR [rsi+32]
xor ecx, DWORD PTR [rax]
mov DWORD PTR [rdi], ecx
xor edx, DWORD PTR [rax+4]
mov DWORD PTR [rdi+4], edx
xor r8d, DWORD PTR [rax+8]
mov DWORD PTR [rdi+8], r8d
xor r9d, DWORD PTR [rax+12]
mov DWORD PTR [rdi+12], r9d
xor r10d, DWORD PTR [rax+16]
mov DWORD PTR [rdi+16], r10d
xor r11d, DWORD PTR [rax+20]
mov DWORD PTR [rdi+20], r11d
xor ebx, DWORD PTR [rax+24]
mov DWORD PTR [rdi+24], ebx
xor r12d, DWORD PTR [rax+32]
mov DWORD PTR [rdi+32], r12d
xor r13d, DWORD PTR [rax+36]
mov DWORD PTR [rdi+36], r13d
xor r14d, DWORD PTR [rax+40]
mov DWORD PTR [rdi+40], r14d
xor r15d, DWORD PTR [rax+44]
mov DWORD PTR [rdi+44], r15d
mov QWORD PTR [rsi+56], rcx
mov ecx, DWORD PTR [rsi]
xor ecx, DWORD PTR [rax+48]
mov DWORD PTR [rdi+48], ecx
mov DWORD PTR [rsi], ecx
mov ecx, DWORD PTR [rsi+4]
xor ecx, DWORD PTR [rax+52]
mov DWORD PTR [rdi+52], ecx
mov DWORD PTR [rsi+4], ecx
mov ecx, DWORD PTR [rsi+8]
xor ecx, DWORD PTR [rax+56]
mov DWORD PTR [rdi+56], ecx
mov DWORD PTR [rsi+8], ecx
mov ecx, DWORD PTR [rsi+12]
xor ecx, DWORD PTR [rax+60]
mov DWORD PTR [rdi+60], ecx
mov DWORD PTR [rsi+12], ecx
mov ecx, DWORD PTR [rsi+16]
xor ecx, DWORD PTR [rax+28]
mov DWORD PTR [rdi+28], ecx
mov DWORD PTR [rsi+16], ecx
mov rcx, QWORD PTR [rsi+56]
movq xmm0, rdi
mov edi, DWORD PTR [rsi+16]
mov eax,2
movq xmm1,rax
90:
mov eax, ecx
add eax, DWORD PTR [rsi]
ror eax, 25
xor r10d, eax
mov eax, r11d
add eax, edx
ror eax, 25
xor r13d, eax
mov eax, DWORD PTR [rsi+12]
add eax, r15d
ror eax, 25
xor r9d, eax
mov eax, r14d
add eax, ebx
ror eax, 25
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r10d
add eax, ecx
ror eax, 23
xor r12d, eax
mov eax, r13d
add eax, r11d
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r9d
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi+8]
add eax, r14d
ror eax, 23
xor r8d, eax
mov eax, r12d
add eax, r10d
ror eax, 19
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, r13d
ror eax, 19
xor edx, eax
mov eax, edi
add eax, r9d
ror eax, 19
xor r15d, eax
mov eax, r8d
add eax, DWORD PTR [rsi+8]
ror eax, 19
xor ebx, eax
mov eax, DWORD PTR [rsi]
add eax, r12d
ror eax, 14
xor ecx, eax
mov eax, edx
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor r11d, eax
mov eax, r15d
add eax, edi
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, ebx
add eax, r8d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, r9d
ror eax, 25
xor edx, eax
mov eax, r11d
add eax, r10d
ror eax, 25
xor ebx, eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rsi+8]
ror eax, 25
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, r14d
add eax, r13d
ror eax, 25
xor r15d, eax
mov eax, edx
add eax, ecx
ror eax, 23
xor r8d, eax
mov eax, ebx
add eax, r11d
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r15d
add eax, r14d
ror eax, 23
xor r12d, eax
mov eax, r8d
add eax, edx
ror eax, 19
xor r9d, eax
mov eax, edi
add eax, ebx
ror eax, 19
xor r10d, eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rsi]
ror eax, 19
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r12d
add eax, r15d
ror eax, 19
xor r13d, eax
mov eax, r9d
add eax, r8d
ror eax, 14
xor ecx, eax
mov eax, r10d
add eax, edi
ror eax, 14
xor r11d, eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, r13d
add eax, r12d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, DWORD PTR [rsi]
ror eax, 25
xor r10d, eax
mov eax, r11d
add eax, edx
ror eax, 25
xor r13d, eax
mov eax, DWORD PTR [rsi+12]
add eax, r15d
ror eax, 25
xor r9d, eax
mov eax, r14d
add eax, ebx
ror eax, 25
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r10d
add eax, ecx
ror eax, 23
xor r12d, eax
mov eax, r13d
add eax, r11d
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r9d
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi+8]
add eax, r14d
ror eax, 23
xor r8d, eax
mov eax, r12d
add eax, r10d
ror eax, 19
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, r13d
ror eax, 19
xor edx, eax
mov eax, edi
add eax, r9d
ror eax, 19
xor r15d, eax
mov eax, r8d
add eax, DWORD PTR [rsi+8]
ror eax, 19
xor ebx, eax
mov eax, DWORD PTR [rsi]
add eax, r12d
ror eax, 14
xor ecx, eax
mov eax, edx
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor r11d, eax
mov eax, r15d
add eax, edi
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, ebx
add eax, r8d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, r9d
ror eax, 25
xor edx, eax
mov eax, r11d
add eax, r10d
ror eax, 25
xor ebx, eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rsi+8]
ror eax, 25
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, r14d
add eax, r13d
ror eax, 25
xor r15d, eax
mov eax, edx
add eax, ecx
ror eax, 23
xor r8d, eax
mov eax, ebx
add eax, r11d
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r15d
add eax, r14d
ror eax, 23
xor r12d, eax
mov eax, r8d
add eax, edx
ror eax, 19
xor r9d, eax
mov eax, edi
add eax, ebx
ror eax, 19
xor r10d, eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rsi]
ror eax, 19
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r12d
add eax, r15d
ror eax, 19
xor r13d, eax
mov eax, r9d
add eax, r8d
ror eax, 14
xor ecx, eax
mov eax, r10d
add eax, edi
ror eax, 14
xor r11d, eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, r13d
add eax, r12d
ror eax, 14
xor r14d, eax
movq rax,xmm1
sub rax,1
movq xmm1,rax
jne 90b
mov DWORD PTR [rsi+16], edi
movq rdi, xmm0
add ecx, DWORD PTR [rdi]
mov DWORD PTR [rdi], ecx
add edx, DWORD PTR [rdi+4]
mov DWORD PTR [rdi+4], edx
add r8d, DWORD PTR [rdi+8]
mov DWORD PTR [rdi+8], r8d
add r9d, DWORD PTR [rdi+12]
mov DWORD PTR [rdi+12], r9d
add r10d, DWORD PTR [rdi+16]
mov DWORD PTR [rdi+16], r10d
add r11d, DWORD PTR [rdi+20]
mov DWORD PTR [rdi+20], r11d
add ebx, DWORD PTR [rdi+24]
mov DWORD PTR [rdi+24], ebx
mov eax, DWORD PTR [rsi+16]
add eax, DWORD PTR [rdi+28]
mov DWORD PTR [rdi+28], eax
mov DWORD PTR [rsi+16], eax
add r12d, DWORD PTR [rdi+32]
mov DWORD PTR [rdi+32], r12d
add r13d, DWORD PTR [rdi+36]
mov DWORD PTR [rdi+36], r13d
add r14d, DWORD PTR [rdi+40]
mov DWORD PTR [rdi+40], r14d
add r15d, DWORD PTR [rdi+44]
mov DWORD PTR [rdi+44], r15d
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rdi+48]
mov DWORD PTR [rdi+48], eax
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rdi+52]
mov DWORD PTR [rdi+52], eax
mov DWORD PTR [rsi+4], eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rdi+56]
mov DWORD PTR [rdi+56], eax
mov DWORD PTR [rsi+8], eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rdi+60]
mov DWORD PTR [rdi+60], eax
mov DWORD PTR [rsi+12], eax
mov rax, QWORD PTR [rsi+24]
add rax, 64
mov rdi, QWORD PTR [rsi+40]
xor ecx, DWORD PTR [rax]
mov DWORD PTR [rdi], ecx
xor edx, DWORD PTR [rax+4]
mov DWORD PTR [rdi+4], edx
xor r8d, DWORD PTR [rax+8]
mov DWORD PTR [rdi+8], r8d
xor r9d, DWORD PTR [rax+12]
mov DWORD PTR [rdi+12], r9d
xor r10d, DWORD PTR [rax+16]
mov DWORD PTR [rdi+16], r10d
xor r11d, DWORD PTR [rax+20]
mov DWORD PTR [rdi+20], r11d
xor ebx, DWORD PTR [rax+24]
mov DWORD PTR [rdi+24], ebx
xor r12d, DWORD PTR [rax+32]
mov DWORD PTR [rdi+32], r12d
xor r13d, DWORD PTR [rax+36]
mov DWORD PTR [rdi+36], r13d
xor r14d, DWORD PTR [rax+40]
mov DWORD PTR [rdi+40], r14d
xor r15d, DWORD PTR [rax+44]
mov DWORD PTR [rdi+44], r15d
mov QWORD PTR [rsi+56], rcx
mov ecx, DWORD PTR [rsi]
xor ecx, DWORD PTR [rax+48]
mov DWORD PTR [rdi+48], ecx
mov DWORD PTR [rsi], ecx
mov ecx, DWORD PTR [rsi+4]
xor ecx, DWORD PTR [rax+52]
mov DWORD PTR [rdi+52], ecx
mov DWORD PTR [rsi+4], ecx
mov ecx, DWORD PTR [rsi+8]
xor ecx, DWORD PTR [rax+56]
mov DWORD PTR [rdi+56], ecx
mov DWORD PTR [rsi+8], ecx
mov ecx, DWORD PTR [rsi+12]
xor ecx, DWORD PTR [rax+60]
mov DWORD PTR [rdi+60], ecx
mov DWORD PTR [rsi+12], ecx
mov ecx, DWORD PTR [rsi+16]
xor ecx, DWORD PTR [rax+28]
mov DWORD PTR [rdi+28], ecx
mov DWORD PTR [rsi+16], ecx
mov rcx, QWORD PTR [rsi+56]
movq xmm0, rdi
mov edi, DWORD PTR [rsi+16]
mov eax,2
movq xmm1,rax
91:
mov eax, ecx
add eax, DWORD PTR [rsi]
ror eax, 25
xor r10d, eax
mov eax, r11d
add eax, edx
ror eax, 25
xor r13d, eax
mov eax, DWORD PTR [rsi+12]
add eax, r15d
ror eax, 25
xor r9d, eax
mov eax, r14d
add eax, ebx
ror eax, 25
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r10d
add eax, ecx
ror eax, 23
xor r12d, eax
mov eax, r13d
add eax, r11d
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r9d
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi+8]
add eax, r14d
ror eax, 23
xor r8d, eax
mov eax, r12d
add eax, r10d
ror eax, 19
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, r13d
ror eax, 19
xor edx, eax
mov eax, edi
add eax, r9d
ror eax, 19
xor r15d, eax
mov eax, r8d
add eax, DWORD PTR [rsi+8]
ror eax, 19
xor ebx, eax
mov eax, DWORD PTR [rsi]
add eax, r12d
ror eax, 14
xor ecx, eax
mov eax, edx
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor r11d, eax
mov eax, r15d
add eax, edi
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, ebx
add eax, r8d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, r9d
ror eax, 25
xor edx, eax
mov eax, r11d
add eax, r10d
ror eax, 25
xor ebx, eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rsi+8]
ror eax, 25
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, r14d
add eax, r13d
ror eax, 25
xor r15d, eax
mov eax, edx
add eax, ecx
ror eax, 23
xor r8d, eax
mov eax, ebx
add eax, r11d
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r15d
add eax, r14d
ror eax, 23
xor r12d, eax
mov eax, r8d
add eax, edx
ror eax, 19
xor r9d, eax
mov eax, edi
add eax, ebx
ror eax, 19
xor r10d, eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rsi]
ror eax, 19
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r12d
add eax, r15d
ror eax, 19
xor r13d, eax
mov eax, r9d
add eax, r8d
ror eax, 14
xor ecx, eax
mov eax, r10d
add eax, edi
ror eax, 14
xor r11d, eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, r13d
add eax, r12d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, DWORD PTR [rsi]
ror eax, 25
xor r10d, eax
mov eax, r11d
add eax, edx
ror eax, 25
xor r13d, eax
mov eax, DWORD PTR [rsi+12]
add eax, r15d
ror eax, 25
xor r9d, eax
mov eax, r14d
add eax, ebx
ror eax, 25
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r10d
add eax, ecx
ror eax, 23
xor r12d, eax
mov eax, r13d
add eax, r11d
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r9d
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi+8]
add eax, r14d
ror eax, 23
xor r8d, eax
mov eax, r12d
add eax, r10d
ror eax, 19
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, r13d
ror eax, 19
xor edx, eax
mov eax, edi
add eax, r9d
ror eax, 19
xor r15d, eax
mov eax, r8d
add eax, DWORD PTR [rsi+8]
ror eax, 19
xor ebx, eax
mov eax, DWORD PTR [rsi]
add eax, r12d
ror eax, 14
xor ecx, eax
mov eax, edx
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor r11d, eax
mov eax, r15d
add eax, edi
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, ebx
add eax, r8d
ror eax, 14
xor r14d, eax
mov eax, ecx
add eax, r9d
ror eax, 25
xor edx, eax
mov eax, r11d
add eax, r10d
ror eax, 25
xor ebx, eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rsi+8]
ror eax, 25
xor eax, DWORD PTR [rsi]
mov DWORD PTR [rsi], eax
mov eax, r14d
add eax, r13d
ror eax, 25
xor r15d, eax
mov eax, edx
add eax, ecx
ror eax, 23
xor r8d, eax
mov eax, ebx
add eax, r11d
ror eax, 23
xor edi, eax
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rsi+12]
ror eax, 23
xor eax, DWORD PTR [rsi+4]
mov DWORD PTR [rsi+4], eax
mov eax, r15d
add eax, r14d
ror eax, 23
xor r12d, eax
mov eax, r8d
add eax, edx
ror eax, 19
xor r9d, eax
mov eax, edi
add eax, ebx
ror eax, 19
xor r10d, eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rsi]
ror eax, 19
xor eax, DWORD PTR [rsi+8]
mov DWORD PTR [rsi+8], eax
mov eax, r12d
add eax, r15d
ror eax, 19
xor r13d, eax
mov eax, r9d
add eax, r8d
ror eax, 14
xor ecx, eax
mov eax, r10d
add eax, edi
ror eax, 14
xor r11d, eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rsi+4]
ror eax, 14
xor eax, DWORD PTR [rsi+12]
mov DWORD PTR [rsi+12], eax
mov eax, r13d
add eax, r12d
ror eax, 14
xor r14d, eax
movq rax,xmm1
sub rax,1
movq xmm1,rax
jne 91b
mov DWORD PTR [rsi+16], edi
movq rdi, xmm0
add ecx, DWORD PTR [rdi]
mov DWORD PTR [rdi], ecx
add edx, DWORD PTR [rdi+4]
mov DWORD PTR [rdi+4], edx
add r8d, DWORD PTR [rdi+8]
mov DWORD PTR [rdi+8], r8d
add r9d, DWORD PTR [rdi+12]
mov DWORD PTR [rdi+12], r9d
add r10d, DWORD PTR [rdi+16]
mov DWORD PTR [rdi+16], r10d
add r11d, DWORD PTR [rdi+20]
mov DWORD PTR [rdi+20], r11d
add ebx, DWORD PTR [rdi+24]
mov DWORD PTR [rdi+24], ebx
mov eax, DWORD PTR [rsi+16]
add eax, DWORD PTR [rdi+28]
mov DWORD PTR [rdi+28], eax
mov DWORD PTR [rsi+16], eax
add r12d, DWORD PTR [rdi+32]
mov DWORD PTR [rdi+32], r12d
add r13d, DWORD PTR [rdi+36]
mov DWORD PTR [rdi+36], r13d
add r14d, DWORD PTR [rdi+40]
mov DWORD PTR [rdi+40], r14d
add r15d, DWORD PTR [rdi+44]
mov DWORD PTR [rdi+44], r15d
mov eax, DWORD PTR [rsi]
add eax, DWORD PTR [rdi+48]
mov DWORD PTR [rdi+48], eax
mov DWORD PTR [rsi], eax
mov eax, DWORD PTR [rsi+4]
add eax, DWORD PTR [rdi+52]
mov DWORD PTR [rdi+52], eax
mov DWORD PTR [rsi+4], eax
mov eax, DWORD PTR [rsi+8]
add eax, DWORD PTR [rdi+56]
mov DWORD PTR [rdi+56], eax
mov DWORD PTR [rsi+8], eax
mov eax, DWORD PTR [rsi+12]
add eax, DWORD PTR [rdi+60]
mov DWORD PTR [rdi+60], eax
mov DWORD PTR [rsi+12], eax
mov rax, QWORD PTR [rsi+24]
add rax, 128
mov QWORD PTR [rsi+24], rax
mov rax, QWORD PTR [rsi+32]
add rax, 64
mov QWORD PTR [rsi+32], rax
mov rax, QWORD PTR [rsi+40]
add rax, 64
mov QWORD PTR [rsi+40], rax
mov rax, QWORD PTR [rsi+48]
sub rax, 1
mov QWORD PTR [rsi+48], rax
jne 20b
mov rbx, QWORD PTR [rsi+64]
mov r12, QWORD PTR [rsi+80]
mov r14, QWORD PTR [rsi+88]
mov r15, QWORD PTR [rsi+96]
mov r13, QWORD PTR [rsi+104]
ret
.globl vgps_scalar_two_end
vgps_scalar_two_end:
