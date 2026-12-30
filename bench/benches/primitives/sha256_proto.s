.globl vgp_old
.p2align 6
vgp_old:
	mov QWORD PTR [rcx+512], rbx
	mov QWORD PTR [rcx+528], r12
	mov QWORD PTR [rcx+536], r13
	mov QWORD PTR [rcx+544], r14
	mov QWORD PTR [rcx+552], r15
	movabs rax, 289644378169868803
	vmovq xmm10, rax
	movabs rax, 868365760874482187
	vmovq xmm11, rax
	vpunpcklqdq xmm10, xmm10, xmm11
	vinserti128 ymm10, ymm10, xmm10, 1
	movabs rax, 795458214199165184
	vmovq xmm8, rax
	mov rax, -1
	vmovq xmm11, rax
	vpunpcklqdq xmm8, xmm8, xmm11
	vinserti128 ymm8, ymm8, xmm8, 1
	mov rax, -1
	vmovq xmm9, rax
	movabs rax, 795458214199165184
	vmovq xmm11, rax
	vpunpcklqdq xmm9, xmm9, xmm11
	vinserti128 ymm9, ymm9, xmm9, 1
	mov QWORD PTR [rcx+520], rdx
	test rdx, rdx
	je .Lvgp_old_20
.Lvgp_old_21:
	mov r15, rsi
	mov rdx, QWORD PTR [rcx+520]
	cmp rdx, 1
	je .Lvgp_old_22
	add r15, 64
.Lvgp_old_22:
	vmovdqu xmm0, XMMWORD PTR [rsi]
	vmovdqu xmm11, XMMWORD PTR [r15]
	vinserti128 ymm0, ymm0, xmm11, 1
	vpshufb ymm0, ymm0, ymm10
	vmovdqu YMMWORD PTR [rcx], ymm0
	vmovdqu xmm1, XMMWORD PTR [rsi+16]
	vmovdqu xmm11, XMMWORD PTR [r15+16]
	vinserti128 ymm1, ymm1, xmm11, 1
	vpshufb ymm1, ymm1, ymm10
	vmovdqu YMMWORD PTR [rcx+32], ymm1
	vmovdqu xmm2, XMMWORD PTR [rsi+32]
	vmovdqu xmm11, XMMWORD PTR [r15+32]
	vinserti128 ymm2, ymm2, xmm11, 1
	vpshufb ymm2, ymm2, ymm10
	vmovdqu YMMWORD PTR [rcx+64], ymm2
	vmovdqu xmm3, XMMWORD PTR [rsi+48]
	vmovdqu xmm11, XMMWORD PTR [r15+48]
	vinserti128 ymm3, ymm3, xmm11, 1
	vpshufb ymm3, ymm3, ymm10
	vmovdqu YMMWORD PTR [rcx+96], ymm3
	mov eax, DWORD PTR [rdi]
	mov ebx, DWORD PTR [rdi+4]
	mov edx, DWORD PTR [rdi+8]
	mov r8d, DWORD PTR [rdi+12]
	mov r9d, DWORD PTR [rdi+16]
	mov r10d, DWORD PTR [rdi+20]
	mov r11d, DWORD PTR [rdi+24]
	mov r12d, DWORD PTR [rdi+28]
	mov r13d, ebx
	xor r13d, edx
	vpalignr ymm4, ymm1, ymm0, 4
	vpalignr ymm7, ymm3, ymm2, 4
	vpsrld ymm6, ymm4, 7
	vpaddd ymm0, ymm0, ymm7
	vpsrld ymm7, ymm4, 3
	vpslld ymm5, ymm4, 14
	vpxor ymm4, ymm7, ymm6
	vpshufd ymm7, ymm3, 250
	vpsrld ymm6, ymm6, 11
	vpxor ymm4, ymm4, ymm5
	vpslld ymm5, ymm5, 11
	vpxor ymm4, ymm4, ymm6
	vpsrld ymm6, ymm7, 10
	vpxor ymm4, ymm4, ymm5
	vpsrlq ymm7, ymm7, 17
	vpaddd ymm0, ymm0, ymm4
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm8
	vpaddd ymm0, ymm0, ymm6
	vpshufd ymm7, ymm0, 80
	vpsrld ymm6, ymm7, 10
	vpsrlq ymm7, ymm7, 17
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm9
	vpaddd ymm0, ymm0, ymm6
	vmovdqu YMMWORD PTR [rcx+128], ymm0
	add r12d, 1116352408
	add r12d, DWORD PTR [rcx]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, 1899447441
	add r11d, DWORD PTR [rcx+4]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, -1245643825
	add r10d, DWORD PTR [rcx+8]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, -373957723
	add r9d, DWORD PTR [rcx+12]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	vpalignr ymm4, ymm2, ymm1, 4
	vpalignr ymm7, ymm0, ymm3, 4
	vpsrld ymm6, ymm4, 7
	vpaddd ymm1, ymm1, ymm7
	vpsrld ymm7, ymm4, 3
	vpslld ymm5, ymm4, 14
	vpxor ymm4, ymm7, ymm6
	vpshufd ymm7, ymm0, 250
	vpsrld ymm6, ymm6, 11
	vpxor ymm4, ymm4, ymm5
	vpslld ymm5, ymm5, 11
	vpxor ymm4, ymm4, ymm6
	vpsrld ymm6, ymm7, 10
	vpxor ymm4, ymm4, ymm5
	vpsrlq ymm7, ymm7, 17
	vpaddd ymm1, ymm1, ymm4
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm8
	vpaddd ymm1, ymm1, ymm6
	vpshufd ymm7, ymm1, 80
	vpsrld ymm6, ymm7, 10
	vpsrlq ymm7, ymm7, 17
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm9
	vpaddd ymm1, ymm1, ymm6
	vmovdqu YMMWORD PTR [rcx+160], ymm1
	add r8d, 961987163
	add r8d, DWORD PTR [rcx+32]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, 1508970993
	add edx, DWORD PTR [rcx+36]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, -1841331548
	add ebx, DWORD PTR [rcx+40]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, -1424204075
	add eax, DWORD PTR [rcx+44]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	vpalignr ymm4, ymm3, ymm2, 4
	vpalignr ymm7, ymm1, ymm0, 4
	vpsrld ymm6, ymm4, 7
	vpaddd ymm2, ymm2, ymm7
	vpsrld ymm7, ymm4, 3
	vpslld ymm5, ymm4, 14
	vpxor ymm4, ymm7, ymm6
	vpshufd ymm7, ymm1, 250
	vpsrld ymm6, ymm6, 11
	vpxor ymm4, ymm4, ymm5
	vpslld ymm5, ymm5, 11
	vpxor ymm4, ymm4, ymm6
	vpsrld ymm6, ymm7, 10
	vpxor ymm4, ymm4, ymm5
	vpsrlq ymm7, ymm7, 17
	vpaddd ymm2, ymm2, ymm4
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm8
	vpaddd ymm2, ymm2, ymm6
	vpshufd ymm7, ymm2, 80
	vpsrld ymm6, ymm7, 10
	vpsrlq ymm7, ymm7, 17
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm9
	vpaddd ymm2, ymm2, ymm6
	vmovdqu YMMWORD PTR [rcx+192], ymm2
	add r12d, -670586216
	add r12d, DWORD PTR [rcx+64]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, 310598401
	add r11d, DWORD PTR [rcx+68]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, 607225278
	add r10d, DWORD PTR [rcx+72]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, 1426881987
	add r9d, DWORD PTR [rcx+76]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	vpalignr ymm4, ymm0, ymm3, 4
	vpalignr ymm7, ymm2, ymm1, 4
	vpsrld ymm6, ymm4, 7
	vpaddd ymm3, ymm3, ymm7
	vpsrld ymm7, ymm4, 3
	vpslld ymm5, ymm4, 14
	vpxor ymm4, ymm7, ymm6
	vpshufd ymm7, ymm2, 250
	vpsrld ymm6, ymm6, 11
	vpxor ymm4, ymm4, ymm5
	vpslld ymm5, ymm5, 11
	vpxor ymm4, ymm4, ymm6
	vpsrld ymm6, ymm7, 10
	vpxor ymm4, ymm4, ymm5
	vpsrlq ymm7, ymm7, 17
	vpaddd ymm3, ymm3, ymm4
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm8
	vpaddd ymm3, ymm3, ymm6
	vpshufd ymm7, ymm3, 80
	vpsrld ymm6, ymm7, 10
	vpsrlq ymm7, ymm7, 17
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm9
	vpaddd ymm3, ymm3, ymm6
	vmovdqu YMMWORD PTR [rcx+224], ymm3
	add r8d, 1925078388
	add r8d, DWORD PTR [rcx+96]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, -2132889090
	add edx, DWORD PTR [rcx+100]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, -1680079193
	add ebx, DWORD PTR [rcx+104]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, -1046744716
	add eax, DWORD PTR [rcx+108]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	vpalignr ymm4, ymm1, ymm0, 4
	vpalignr ymm7, ymm3, ymm2, 4
	vpsrld ymm6, ymm4, 7
	vpaddd ymm0, ymm0, ymm7
	vpsrld ymm7, ymm4, 3
	vpslld ymm5, ymm4, 14
	vpxor ymm4, ymm7, ymm6
	vpshufd ymm7, ymm3, 250
	vpsrld ymm6, ymm6, 11
	vpxor ymm4, ymm4, ymm5
	vpslld ymm5, ymm5, 11
	vpxor ymm4, ymm4, ymm6
	vpsrld ymm6, ymm7, 10
	vpxor ymm4, ymm4, ymm5
	vpsrlq ymm7, ymm7, 17
	vpaddd ymm0, ymm0, ymm4
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm8
	vpaddd ymm0, ymm0, ymm6
	vpshufd ymm7, ymm0, 80
	vpsrld ymm6, ymm7, 10
	vpsrlq ymm7, ymm7, 17
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm9
	vpaddd ymm0, ymm0, ymm6
	vmovdqu YMMWORD PTR [rcx+256], ymm0
	add r12d, -459576895
	add r12d, DWORD PTR [rcx+128]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, -272742522
	add r11d, DWORD PTR [rcx+132]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, 264347078
	add r10d, DWORD PTR [rcx+136]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, 604807628
	add r9d, DWORD PTR [rcx+140]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	vpalignr ymm4, ymm2, ymm1, 4
	vpalignr ymm7, ymm0, ymm3, 4
	vpsrld ymm6, ymm4, 7
	vpaddd ymm1, ymm1, ymm7
	vpsrld ymm7, ymm4, 3
	vpslld ymm5, ymm4, 14
	vpxor ymm4, ymm7, ymm6
	vpshufd ymm7, ymm0, 250
	vpsrld ymm6, ymm6, 11
	vpxor ymm4, ymm4, ymm5
	vpslld ymm5, ymm5, 11
	vpxor ymm4, ymm4, ymm6
	vpsrld ymm6, ymm7, 10
	vpxor ymm4, ymm4, ymm5
	vpsrlq ymm7, ymm7, 17
	vpaddd ymm1, ymm1, ymm4
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm8
	vpaddd ymm1, ymm1, ymm6
	vpshufd ymm7, ymm1, 80
	vpsrld ymm6, ymm7, 10
	vpsrlq ymm7, ymm7, 17
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm9
	vpaddd ymm1, ymm1, ymm6
	vmovdqu YMMWORD PTR [rcx+288], ymm1
	add r8d, 770255983
	add r8d, DWORD PTR [rcx+160]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, 1249150122
	add edx, DWORD PTR [rcx+164]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, 1555081692
	add ebx, DWORD PTR [rcx+168]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, 1996064986
	add eax, DWORD PTR [rcx+172]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	vpalignr ymm4, ymm3, ymm2, 4
	vpalignr ymm7, ymm1, ymm0, 4
	vpsrld ymm6, ymm4, 7
	vpaddd ymm2, ymm2, ymm7
	vpsrld ymm7, ymm4, 3
	vpslld ymm5, ymm4, 14
	vpxor ymm4, ymm7, ymm6
	vpshufd ymm7, ymm1, 250
	vpsrld ymm6, ymm6, 11
	vpxor ymm4, ymm4, ymm5
	vpslld ymm5, ymm5, 11
	vpxor ymm4, ymm4, ymm6
	vpsrld ymm6, ymm7, 10
	vpxor ymm4, ymm4, ymm5
	vpsrlq ymm7, ymm7, 17
	vpaddd ymm2, ymm2, ymm4
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm8
	vpaddd ymm2, ymm2, ymm6
	vpshufd ymm7, ymm2, 80
	vpsrld ymm6, ymm7, 10
	vpsrlq ymm7, ymm7, 17
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm9
	vpaddd ymm2, ymm2, ymm6
	vmovdqu YMMWORD PTR [rcx+320], ymm2
	add r12d, -1740746414
	add r12d, DWORD PTR [rcx+192]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, -1473132947
	add r11d, DWORD PTR [rcx+196]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, -1341970488
	add r10d, DWORD PTR [rcx+200]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, -1084653625
	add r9d, DWORD PTR [rcx+204]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	vpalignr ymm4, ymm0, ymm3, 4
	vpalignr ymm7, ymm2, ymm1, 4
	vpsrld ymm6, ymm4, 7
	vpaddd ymm3, ymm3, ymm7
	vpsrld ymm7, ymm4, 3
	vpslld ymm5, ymm4, 14
	vpxor ymm4, ymm7, ymm6
	vpshufd ymm7, ymm2, 250
	vpsrld ymm6, ymm6, 11
	vpxor ymm4, ymm4, ymm5
	vpslld ymm5, ymm5, 11
	vpxor ymm4, ymm4, ymm6
	vpsrld ymm6, ymm7, 10
	vpxor ymm4, ymm4, ymm5
	vpsrlq ymm7, ymm7, 17
	vpaddd ymm3, ymm3, ymm4
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm8
	vpaddd ymm3, ymm3, ymm6
	vpshufd ymm7, ymm3, 80
	vpsrld ymm6, ymm7, 10
	vpsrlq ymm7, ymm7, 17
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm9
	vpaddd ymm3, ymm3, ymm6
	vmovdqu YMMWORD PTR [rcx+352], ymm3
	add r8d, -958395405
	add r8d, DWORD PTR [rcx+224]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, -710438585
	add edx, DWORD PTR [rcx+228]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, 113926993
	add ebx, DWORD PTR [rcx+232]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, 338241895
	add eax, DWORD PTR [rcx+236]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	vpalignr ymm4, ymm1, ymm0, 4
	vpalignr ymm7, ymm3, ymm2, 4
	vpsrld ymm6, ymm4, 7
	vpaddd ymm0, ymm0, ymm7
	vpsrld ymm7, ymm4, 3
	vpslld ymm5, ymm4, 14
	vpxor ymm4, ymm7, ymm6
	vpshufd ymm7, ymm3, 250
	vpsrld ymm6, ymm6, 11
	vpxor ymm4, ymm4, ymm5
	vpslld ymm5, ymm5, 11
	vpxor ymm4, ymm4, ymm6
	vpsrld ymm6, ymm7, 10
	vpxor ymm4, ymm4, ymm5
	vpsrlq ymm7, ymm7, 17
	vpaddd ymm0, ymm0, ymm4
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm8
	vpaddd ymm0, ymm0, ymm6
	vpshufd ymm7, ymm0, 80
	vpsrld ymm6, ymm7, 10
	vpsrlq ymm7, ymm7, 17
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm9
	vpaddd ymm0, ymm0, ymm6
	vmovdqu YMMWORD PTR [rcx+384], ymm0
	add r12d, 666307205
	add r12d, DWORD PTR [rcx+256]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, 773529912
	add r11d, DWORD PTR [rcx+260]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, 1294757372
	add r10d, DWORD PTR [rcx+264]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, 1396182291
	add r9d, DWORD PTR [rcx+268]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	vpalignr ymm4, ymm2, ymm1, 4
	vpalignr ymm7, ymm0, ymm3, 4
	vpsrld ymm6, ymm4, 7
	vpaddd ymm1, ymm1, ymm7
	vpsrld ymm7, ymm4, 3
	vpslld ymm5, ymm4, 14
	vpxor ymm4, ymm7, ymm6
	vpshufd ymm7, ymm0, 250
	vpsrld ymm6, ymm6, 11
	vpxor ymm4, ymm4, ymm5
	vpslld ymm5, ymm5, 11
	vpxor ymm4, ymm4, ymm6
	vpsrld ymm6, ymm7, 10
	vpxor ymm4, ymm4, ymm5
	vpsrlq ymm7, ymm7, 17
	vpaddd ymm1, ymm1, ymm4
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm8
	vpaddd ymm1, ymm1, ymm6
	vpshufd ymm7, ymm1, 80
	vpsrld ymm6, ymm7, 10
	vpsrlq ymm7, ymm7, 17
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm9
	vpaddd ymm1, ymm1, ymm6
	vmovdqu YMMWORD PTR [rcx+416], ymm1
	add r8d, 1695183700
	add r8d, DWORD PTR [rcx+288]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, 1986661051
	add edx, DWORD PTR [rcx+292]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, -2117940946
	add ebx, DWORD PTR [rcx+296]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, -1838011259
	add eax, DWORD PTR [rcx+300]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	vpalignr ymm4, ymm3, ymm2, 4
	vpalignr ymm7, ymm1, ymm0, 4
	vpsrld ymm6, ymm4, 7
	vpaddd ymm2, ymm2, ymm7
	vpsrld ymm7, ymm4, 3
	vpslld ymm5, ymm4, 14
	vpxor ymm4, ymm7, ymm6
	vpshufd ymm7, ymm1, 250
	vpsrld ymm6, ymm6, 11
	vpxor ymm4, ymm4, ymm5
	vpslld ymm5, ymm5, 11
	vpxor ymm4, ymm4, ymm6
	vpsrld ymm6, ymm7, 10
	vpxor ymm4, ymm4, ymm5
	vpsrlq ymm7, ymm7, 17
	vpaddd ymm2, ymm2, ymm4
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm8
	vpaddd ymm2, ymm2, ymm6
	vpshufd ymm7, ymm2, 80
	vpsrld ymm6, ymm7, 10
	vpsrlq ymm7, ymm7, 17
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm9
	vpaddd ymm2, ymm2, ymm6
	vmovdqu YMMWORD PTR [rcx+448], ymm2
	add r12d, -1564481375
	add r12d, DWORD PTR [rcx+320]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, -1474664885
	add r11d, DWORD PTR [rcx+324]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, -1035236496
	add r10d, DWORD PTR [rcx+328]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, -949202525
	add r9d, DWORD PTR [rcx+332]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	vpalignr ymm4, ymm0, ymm3, 4
	vpalignr ymm7, ymm2, ymm1, 4
	vpsrld ymm6, ymm4, 7
	vpaddd ymm3, ymm3, ymm7
	vpsrld ymm7, ymm4, 3
	vpslld ymm5, ymm4, 14
	vpxor ymm4, ymm7, ymm6
	vpshufd ymm7, ymm2, 250
	vpsrld ymm6, ymm6, 11
	vpxor ymm4, ymm4, ymm5
	vpslld ymm5, ymm5, 11
	vpxor ymm4, ymm4, ymm6
	vpsrld ymm6, ymm7, 10
	vpxor ymm4, ymm4, ymm5
	vpsrlq ymm7, ymm7, 17
	vpaddd ymm3, ymm3, ymm4
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm8
	vpaddd ymm3, ymm3, ymm6
	vpshufd ymm7, ymm3, 80
	vpsrld ymm6, ymm7, 10
	vpsrlq ymm7, ymm7, 17
	vpxor ymm6, ymm6, ymm7
	vpsrlq ymm7, ymm7, 2
	vpxor ymm6, ymm6, ymm7
	vpshufb ymm6, ymm6, ymm9
	vpaddd ymm3, ymm3, ymm6
	vmovdqu YMMWORD PTR [rcx+480], ymm3
	add r8d, -778901479
	add r8d, DWORD PTR [rcx+352]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, -694614492
	add edx, DWORD PTR [rcx+356]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, -200395387
	add ebx, DWORD PTR [rcx+360]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, 275423344
	add eax, DWORD PTR [rcx+364]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add r12d, 430227734
	add r12d, DWORD PTR [rcx+384]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, 506948616
	add r11d, DWORD PTR [rcx+388]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, 659060556
	add r10d, DWORD PTR [rcx+392]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, 883997877
	add r9d, DWORD PTR [rcx+396]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, 958139571
	add r8d, DWORD PTR [rcx+416]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, 1322822218
	add edx, DWORD PTR [rcx+420]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, 1537002063
	add ebx, DWORD PTR [rcx+424]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, 1747873779
	add eax, DWORD PTR [rcx+428]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add r12d, 1955562222
	add r12d, DWORD PTR [rcx+448]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, 2024104815
	add r11d, DWORD PTR [rcx+452]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, -2067236844
	add r10d, DWORD PTR [rcx+456]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, -1933114872
	add r9d, DWORD PTR [rcx+460]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, -1866530822
	add r8d, DWORD PTR [rcx+480]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, -1538233109
	add edx, DWORD PTR [rcx+484]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, -1090935817
	add ebx, DWORD PTR [rcx+488]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, -965641998
	add eax, DWORD PTR [rcx+492]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add eax, DWORD PTR [rdi]
	add ebx, DWORD PTR [rdi+4]
	add edx, DWORD PTR [rdi+8]
	add r8d, DWORD PTR [rdi+12]
	add r9d, DWORD PTR [rdi+16]
	add r10d, DWORD PTR [rdi+20]
	add r11d, DWORD PTR [rdi+24]
	add r12d, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+4], ebx
	mov DWORD PTR [rdi+8], edx
	mov DWORD PTR [rdi+12], r8d
	mov DWORD PTR [rdi+16], r9d
	mov DWORD PTR [rdi+20], r10d
	mov DWORD PTR [rdi+24], r11d
	mov DWORD PTR [rdi+28], r12d
	mov r15, QWORD PTR [rcx+520]
	cmp r15, 1
	je .Lvgp_old_23
	mov r13d, ebx
	xor r13d, edx
	add r12d, 1116352408
	add r12d, DWORD PTR [rcx+16]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, 1899447441
	add r11d, DWORD PTR [rcx+20]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, -1245643825
	add r10d, DWORD PTR [rcx+24]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, -373957723
	add r9d, DWORD PTR [rcx+28]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, 961987163
	add r8d, DWORD PTR [rcx+48]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, 1508970993
	add edx, DWORD PTR [rcx+52]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, -1841331548
	add ebx, DWORD PTR [rcx+56]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, -1424204075
	add eax, DWORD PTR [rcx+60]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add r12d, -670586216
	add r12d, DWORD PTR [rcx+80]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, 310598401
	add r11d, DWORD PTR [rcx+84]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, 607225278
	add r10d, DWORD PTR [rcx+88]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, 1426881987
	add r9d, DWORD PTR [rcx+92]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, 1925078388
	add r8d, DWORD PTR [rcx+112]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, -2132889090
	add edx, DWORD PTR [rcx+116]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, -1680079193
	add ebx, DWORD PTR [rcx+120]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, -1046744716
	add eax, DWORD PTR [rcx+124]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add r12d, -459576895
	add r12d, DWORD PTR [rcx+144]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, -272742522
	add r11d, DWORD PTR [rcx+148]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, 264347078
	add r10d, DWORD PTR [rcx+152]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, 604807628
	add r9d, DWORD PTR [rcx+156]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, 770255983
	add r8d, DWORD PTR [rcx+176]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, 1249150122
	add edx, DWORD PTR [rcx+180]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, 1555081692
	add ebx, DWORD PTR [rcx+184]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, 1996064986
	add eax, DWORD PTR [rcx+188]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add r12d, -1740746414
	add r12d, DWORD PTR [rcx+208]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, -1473132947
	add r11d, DWORD PTR [rcx+212]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, -1341970488
	add r10d, DWORD PTR [rcx+216]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, -1084653625
	add r9d, DWORD PTR [rcx+220]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, -958395405
	add r8d, DWORD PTR [rcx+240]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, -710438585
	add edx, DWORD PTR [rcx+244]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, 113926993
	add ebx, DWORD PTR [rcx+248]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, 338241895
	add eax, DWORD PTR [rcx+252]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add r12d, 666307205
	add r12d, DWORD PTR [rcx+272]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, 773529912
	add r11d, DWORD PTR [rcx+276]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, 1294757372
	add r10d, DWORD PTR [rcx+280]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, 1396182291
	add r9d, DWORD PTR [rcx+284]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, 1695183700
	add r8d, DWORD PTR [rcx+304]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, 1986661051
	add edx, DWORD PTR [rcx+308]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, -2117940946
	add ebx, DWORD PTR [rcx+312]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, -1838011259
	add eax, DWORD PTR [rcx+316]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add r12d, -1564481375
	add r12d, DWORD PTR [rcx+336]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, -1474664885
	add r11d, DWORD PTR [rcx+340]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, -1035236496
	add r10d, DWORD PTR [rcx+344]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, -949202525
	add r9d, DWORD PTR [rcx+348]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, -778901479
	add r8d, DWORD PTR [rcx+368]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, -694614492
	add edx, DWORD PTR [rcx+372]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, -200395387
	add ebx, DWORD PTR [rcx+376]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, 275423344
	add eax, DWORD PTR [rcx+380]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add r12d, 430227734
	add r12d, DWORD PTR [rcx+400]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, 506948616
	add r11d, DWORD PTR [rcx+404]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, 659060556
	add r10d, DWORD PTR [rcx+408]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, 883997877
	add r9d, DWORD PTR [rcx+412]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, 958139571
	add r8d, DWORD PTR [rcx+432]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, 1322822218
	add edx, DWORD PTR [rcx+436]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, 1537002063
	add ebx, DWORD PTR [rcx+440]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, 1747873779
	add eax, DWORD PTR [rcx+444]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add r12d, 1955562222
	add r12d, DWORD PTR [rcx+464]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, 2024104815
	add r11d, DWORD PTR [rcx+468]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, -2067236844
	add r10d, DWORD PTR [rcx+472]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, -1933114872
	add r9d, DWORD PTR [rcx+476]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, -1866530822
	add r8d, DWORD PTR [rcx+496]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, -1538233109
	add edx, DWORD PTR [rcx+500]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, -1090935817
	add ebx, DWORD PTR [rcx+504]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, -965641998
	add eax, DWORD PTR [rcx+508]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add eax, DWORD PTR [rdi]
	add ebx, DWORD PTR [rdi+4]
	add edx, DWORD PTR [rdi+8]
	add r8d, DWORD PTR [rdi+12]
	add r9d, DWORD PTR [rdi+16]
	add r10d, DWORD PTR [rdi+20]
	add r11d, DWORD PTR [rdi+24]
	add r12d, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+4], ebx
	mov DWORD PTR [rdi+8], edx
	mov DWORD PTR [rdi+12], r8d
	mov DWORD PTR [rdi+16], r9d
	mov DWORD PTR [rdi+20], r10d
	mov DWORD PTR [rdi+24], r11d
	mov DWORD PTR [rdi+28], r12d
	add rsi, 128
	mov r15, QWORD PTR [rcx+520]
	sub r15, 2
	mov QWORD PTR [rcx+520], r15
	jmp .Lvgp_old_24
.Lvgp_old_23:
	add rsi, 64
	mov r15, QWORD PTR [rcx+520]
	sub r15, 1
	mov QWORD PTR [rcx+520], r15
.Lvgp_old_24:
	jne .Lvgp_old_21
.Lvgp_old_20:
	mov rbx, QWORD PTR [rcx+512]
	mov r12, QWORD PTR [rcx+528]
	mov r13, QWORD PTR [rcx+536]
	mov r14, QWORD PTR [rcx+544]
	mov r15, QWORD PTR [rcx+552]
	vzeroupper
	ret
	.p2align 6
.globl vgp_new
.p2align 6
vgp_new:
	mov QWORD PTR [rcx+512], rbx
	mov QWORD PTR [rcx+528], r12
	mov QWORD PTR [rcx+536], r13
	mov QWORD PTR [rcx+544], r14
	mov QWORD PTR [rcx+552], r15
	movabs rax, 289644378169868803
	vmovq xmm10, rax
	movabs rax, 868365760874482187
	vmovq xmm11, rax
	vpunpcklqdq xmm10, xmm10, xmm11
	vinserti128 ymm10, ymm10, xmm10, 1
	movabs rax, 795458214199165184
	vmovq xmm8, rax
	mov rax, -1
	vmovq xmm11, rax
	vpunpcklqdq xmm8, xmm8, xmm11
	vinserti128 ymm8, ymm8, xmm8, 1
	mov rax, -1
	vmovq xmm9, rax
	movabs rax, 795458214199165184
	vmovq xmm11, rax
	vpunpcklqdq xmm9, xmm9, xmm11
	vinserti128 ymm9, ymm9, xmm9, 1
	mov QWORD PTR [rcx+520], rdx
	test rdx, rdx
	je .Lvgp_new_20
.Lvgp_new_21:
	mov r15, rsi
	cmp rdx, 1
	je .Lvgp_new_22
	add r15, 64
.Lvgp_new_22:
	vmovdqu xmm0, XMMWORD PTR [r15]
	vmovdqu xmm11, XMMWORD PTR [rsi]
	vinserti128 ymm0, ymm0, xmm11, 1
	vpshufb ymm0, ymm0, ymm10
	vmovdqu xmm1, XMMWORD PTR [r15+16]
	vmovdqu xmm11, XMMWORD PTR [rsi+16]
	vinserti128 ymm1, ymm1, xmm11, 1
	vpshufb ymm1, ymm1, ymm10
	vmovdqu xmm2, XMMWORD PTR [r15+32]
	vmovdqu xmm11, XMMWORD PTR [rsi+32]
	vinserti128 ymm2, ymm2, xmm11, 1
	vpshufb ymm2, ymm2, ymm10
	vmovdqu xmm3, XMMWORD PTR [r15+48]
	vmovdqu xmm11, XMMWORD PTR [rsi+48]
	vinserti128 ymm3, ymm3, xmm11, 1
	vpshufb ymm3, ymm3, ymm10
	mov eax, DWORD PTR [rdi]
	mov ebx, DWORD PTR [rdi+4]
	mov edx, DWORD PTR [rdi+8]
	mov r8d, DWORD PTR [rdi+12]
	mov r9d, DWORD PTR [rdi+16]
	mov r10d, DWORD PTR [rdi+20]
	mov r11d, DWORD PTR [rdi+24]
	mov r12d, DWORD PTR [rdi+28]
	mov r13d, ebx
	xor r13d, edx
	mov QWORD PTR [rcx+504], rsi
	xor esi, esi
.Lvgp_new_23:
	and rsi, 192
	lea r15, [rip+vgp_k4x2]
	vmovdqu ymm4, YMMWORD PTR [r15+rsi*2]
	vpaddd ymm4, ymm4, ymm0
	vmovdqu YMMWORD PTR [rcx+rsi*1], ymm4
	vpalignr ymm4, ymm1, ymm0, 4
	add r12d, DWORD PTR [rcx+rsi*1+16]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	vpalignr ymm7, ymm3, ymm2, 4
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	vpaddd ymm0, ymm0, ymm7
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	vpxor ymm4, ymm7, ymm6
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	vpshufd ymm7, ymm3, 250
	add r11d, DWORD PTR [rcx+rsi*1+20]
	andn r15d, r8d, r10d
	add r11d, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	vpxor ymm4, ymm4, ymm5
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	vpsrlq ymm7, ymm7, 17
	add r11d, r14d
	add r10d, DWORD PTR [rcx+rsi*1+24]
	andn r15d, edx, r9d
	vpaddd ymm0, ymm0, ymm4
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	vpxor ymm6, ymm6, ymm7
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	vpxor ymm6, ymm6, ymm7
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	vpaddd ymm0, ymm0, ymm6
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	vpshufd ymm7, ymm0, 80
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+rsi*1+28]
	vpsrld ymm6, ymm7, 10
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	vpsrlq ymm7, ymm7, 17
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	vpaddd ymm0, ymm0, ymm6
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	lea r15, [rip+vgp_k4x2]
	vmovdqu ymm4, YMMWORD PTR [r15+rsi*2+32]
	vpaddd ymm4, ymm4, ymm1
	vmovdqu YMMWORD PTR [rcx+rsi*1+16], ymm4
	vpalignr ymm4, ymm2, ymm1, 4
	add r8d, DWORD PTR [rcx+rsi*1+32]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	vpalignr ymm7, ymm0, ymm3, 4
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	vpaddd ymm1, ymm1, ymm7
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	vpxor ymm4, ymm7, ymm6
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	vpshufd ymm7, ymm0, 250
	add edx, DWORD PTR [rcx+rsi*1+36]
	andn r15d, r12d, ebx
	add edx, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	vpxor ymm4, ymm4, ymm5
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	vpsrlq ymm7, ymm7, 17
	add edx, r14d
	add ebx, DWORD PTR [rcx+rsi*1+40]
	andn r15d, r11d, eax
	vpaddd ymm1, ymm1, ymm4
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	vpxor ymm6, ymm6, ymm7
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	vpxor ymm6, ymm6, ymm7
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	vpaddd ymm1, ymm1, ymm6
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	vpshufd ymm7, ymm1, 80
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+rsi*1+44]
	vpsrld ymm6, ymm7, 10
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	vpsrlq ymm7, ymm7, 17
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	vpaddd ymm1, ymm1, ymm6
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	lea r15, [rip+vgp_k4x2]
	vmovdqu ymm4, YMMWORD PTR [r15+rsi*2+64]
	vpaddd ymm4, ymm4, ymm2
	vmovdqu YMMWORD PTR [rcx+rsi*1+32], ymm4
	vpalignr ymm4, ymm3, ymm2, 4
	add r12d, DWORD PTR [rcx+rsi*1+48]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	vpalignr ymm7, ymm1, ymm0, 4
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	vpaddd ymm2, ymm2, ymm7
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	vpxor ymm4, ymm7, ymm6
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	vpshufd ymm7, ymm1, 250
	add r11d, DWORD PTR [rcx+rsi*1+52]
	andn r15d, r8d, r10d
	add r11d, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	vpxor ymm4, ymm4, ymm5
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	vpsrlq ymm7, ymm7, 17
	add r11d, r14d
	add r10d, DWORD PTR [rcx+rsi*1+56]
	andn r15d, edx, r9d
	vpaddd ymm2, ymm2, ymm4
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	vpxor ymm6, ymm6, ymm7
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	vpxor ymm6, ymm6, ymm7
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	vpaddd ymm2, ymm2, ymm6
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	vpshufd ymm7, ymm2, 80
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+rsi*1+60]
	vpsrld ymm6, ymm7, 10
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	vpsrlq ymm7, ymm7, 17
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	vpaddd ymm2, ymm2, ymm6
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	lea r15, [rip+vgp_k4x2]
	vmovdqu ymm4, YMMWORD PTR [r15+rsi*2+96]
	vpaddd ymm4, ymm4, ymm3
	vmovdqu YMMWORD PTR [rcx+rsi*1+48], ymm4
	vpalignr ymm4, ymm0, ymm3, 4
	add r8d, DWORD PTR [rcx+rsi*1+64]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	vpalignr ymm7, ymm2, ymm1, 4
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	vpaddd ymm3, ymm3, ymm7
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	vpxor ymm4, ymm7, ymm6
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	vpshufd ymm7, ymm2, 250
	add edx, DWORD PTR [rcx+rsi*1+68]
	andn r15d, r12d, ebx
	add edx, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	vpxor ymm4, ymm4, ymm5
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	vpsrlq ymm7, ymm7, 17
	add edx, r14d
	add ebx, DWORD PTR [rcx+rsi*1+72]
	andn r15d, r11d, eax
	vpaddd ymm3, ymm3, ymm4
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	vpxor ymm6, ymm6, ymm7
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	vpxor ymm6, ymm6, ymm7
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	vpaddd ymm3, ymm3, ymm6
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	vpshufd ymm7, ymm3, 80
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+rsi*1+76]
	vpsrld ymm6, ymm7, 10
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	vpsrlq ymm7, ymm7, 17
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	vpaddd ymm3, ymm3, ymm6
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add rsi, 64
	cmp rsi, 256
	jne .Lvgp_new_23
	add eax, DWORD PTR [rdi]
	add ebx, DWORD PTR [rdi+4]
	add edx, DWORD PTR [rdi+8]
	add r8d, DWORD PTR [rdi+12]
	add r9d, DWORD PTR [rdi+16]
	add r10d, DWORD PTR [rdi+20]
	add r11d, DWORD PTR [rdi+24]
	add r12d, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+4], ebx
	mov DWORD PTR [rdi+8], edx
	mov DWORD PTR [rdi+12], r8d
	mov DWORD PTR [rdi+16], r9d
	mov DWORD PTR [rdi+20], r10d
	mov DWORD PTR [rdi+24], r11d
	mov DWORD PTR [rdi+28], r12d
	mov rsi, QWORD PTR [rcx+504]
	mov r15, QWORD PTR [rcx+520]
	cmp r15, 1
	je .Lvgp_new_24
	mov r13d, ebx
	xor r13d, edx
	mov QWORD PTR [rcx+504], rsi
	xor esi, esi
.Lvgp_new_26:
	add r12d, DWORD PTR [rcx+rsi*1]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, DWORD PTR [rcx+rsi*1+4]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, DWORD PTR [rcx+rsi*1+8]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+rsi*1+12]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, DWORD PTR [rcx+rsi*1+16]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, DWORD PTR [rcx+rsi*1+20]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, DWORD PTR [rcx+rsi*1+24]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+rsi*1+28]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add rsi, 32
	cmp rsi, 256
	jne .Lvgp_new_26
	add eax, DWORD PTR [rdi]
	add ebx, DWORD PTR [rdi+4]
	add edx, DWORD PTR [rdi+8]
	add r8d, DWORD PTR [rdi+12]
	add r9d, DWORD PTR [rdi+16]
	add r10d, DWORD PTR [rdi+20]
	add r11d, DWORD PTR [rdi+24]
	add r12d, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+4], ebx
	mov DWORD PTR [rdi+8], edx
	mov DWORD PTR [rdi+12], r8d
	mov DWORD PTR [rdi+16], r9d
	mov DWORD PTR [rdi+20], r10d
	mov DWORD PTR [rdi+24], r11d
	mov DWORD PTR [rdi+28], r12d
	mov rsi, QWORD PTR [rcx+504]
	add rsi, 128
	mov rdx, QWORD PTR [rcx+520]
	sub rdx, 2
	mov QWORD PTR [rcx+520], rdx
	jmp .Lvgp_new_25
.Lvgp_new_24:
	add rsi, 64
	mov rdx, QWORD PTR [rcx+520]
	sub rdx, 1
	mov QWORD PTR [rcx+520], rdx
.Lvgp_new_25:
	jne .Lvgp_new_21
.Lvgp_new_20:
	mov rbx, QWORD PTR [rcx+512]
	mov r12, QWORD PTR [rcx+528]
	mov r13, QWORD PTR [rcx+536]
	mov r14, QWORD PTR [rcx+544]
	mov r15, QWORD PTR [rcx+552]
	vzeroupper
	ret
	.p2align 6
.globl vgp_b
.p2align 6
vgp_b:
	mov QWORD PTR [rcx+512], rbx
	mov QWORD PTR [rcx+528], r12
	mov QWORD PTR [rcx+536], r13
	mov QWORD PTR [rcx+544], r14
	mov QWORD PTR [rcx+552], r15
	movabs rax, 289644378169868803
	vmovq xmm10, rax
	movabs rax, 868365760874482187
	vmovq xmm11, rax
	vpunpcklqdq xmm10, xmm10, xmm11
	vinserti128 ymm10, ymm10, xmm10, 1
	movabs rax, 795458214199165184
	vmovq xmm8, rax
	mov rax, -1
	vmovq xmm11, rax
	vpunpcklqdq xmm8, xmm8, xmm11
	vinserti128 ymm8, ymm8, xmm8, 1
	mov rax, -1
	vmovq xmm9, rax
	movabs rax, 795458214199165184
	vmovq xmm11, rax
	vpunpcklqdq xmm9, xmm9, xmm11
	vinserti128 ymm9, ymm9, xmm9, 1
	mov QWORD PTR [rcx+520], rdx
	test rdx, rdx
	je .Lvgp_b_20
.Lvgp_b_21:
	mov r15, rsi
	cmp rdx, 1
	je .Lvgp_b_22
	add r15, 64
.Lvgp_b_22:
	vmovdqu xmm0, XMMWORD PTR [r15]
	vmovdqu xmm11, XMMWORD PTR [rsi]
	vinserti128 ymm0, ymm0, xmm11, 1
	vpshufb ymm0, ymm0, ymm10
	vmovdqu xmm1, XMMWORD PTR [r15+16]
	vmovdqu xmm11, XMMWORD PTR [rsi+16]
	vinserti128 ymm1, ymm1, xmm11, 1
	vpshufb ymm1, ymm1, ymm10
	vmovdqu xmm2, XMMWORD PTR [r15+32]
	vmovdqu xmm11, XMMWORD PTR [rsi+32]
	vinserti128 ymm2, ymm2, xmm11, 1
	vpshufb ymm2, ymm2, ymm10
	vmovdqu xmm3, XMMWORD PTR [r15+48]
	vmovdqu xmm11, XMMWORD PTR [rsi+48]
	vinserti128 ymm3, ymm3, xmm11, 1
	vpshufb ymm3, ymm3, ymm10
	mov eax, DWORD PTR [rdi]
	mov ebx, DWORD PTR [rdi+4]
	mov edx, DWORD PTR [rdi+8]
	mov r8d, DWORD PTR [rdi+12]
	mov r9d, DWORD PTR [rdi+16]
	mov r10d, DWORD PTR [rdi+20]
	mov r11d, DWORD PTR [rdi+24]
	mov r12d, DWORD PTR [rdi+28]
	mov r13d, ebx
	xor r13d, edx
	mov QWORD PTR [rcx+576], rsi
	xor esi, esi
.Lvgp_b_23:
	and rsi, 192
	lea r15, [rip+vgp_k4x2]
	vmovdqu ymm4, YMMWORD PTR [r15+rsi*2]
	vpaddd ymm4, ymm4, ymm0
	vmovdqu YMMWORD PTR [rcx+rsi*2+0], ymm4
	vpalignr ymm4, ymm1, ymm0, 4
	add r12d, DWORD PTR [rcx+rsi*2+16]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	vpalignr ymm7, ymm3, ymm2, 4
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	vpaddd ymm0, ymm0, ymm7
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	vpxor ymm4, ymm7, ymm6
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	vpshufd ymm7, ymm3, 250
	add r11d, DWORD PTR [rcx+rsi*2+20]
	andn r15d, r8d, r10d
	add r11d, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	vpxor ymm4, ymm4, ymm5
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	vpsrlq ymm7, ymm7, 17
	add r11d, r14d
	add r10d, DWORD PTR [rcx+rsi*2+24]
	andn r15d, edx, r9d
	vpaddd ymm0, ymm0, ymm4
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	vpxor ymm6, ymm6, ymm7
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	vpxor ymm6, ymm6, ymm7
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	vpaddd ymm0, ymm0, ymm6
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	vpshufd ymm7, ymm0, 80
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+rsi*2+28]
	vpsrld ymm6, ymm7, 10
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	vpsrlq ymm7, ymm7, 17
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	vpaddd ymm0, ymm0, ymm6
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	lea r15, [rip+vgp_k4x2]
	vmovdqu ymm4, YMMWORD PTR [r15+rsi*2+32]
	vpaddd ymm4, ymm4, ymm1
	vmovdqu YMMWORD PTR [rcx+rsi*2+32], ymm4
	vpalignr ymm4, ymm2, ymm1, 4
	add r8d, DWORD PTR [rcx+rsi*2+48]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	vpalignr ymm7, ymm0, ymm3, 4
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	vpaddd ymm1, ymm1, ymm7
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	vpxor ymm4, ymm7, ymm6
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	vpshufd ymm7, ymm0, 250
	add edx, DWORD PTR [rcx+rsi*2+52]
	andn r15d, r12d, ebx
	add edx, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	vpxor ymm4, ymm4, ymm5
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	vpsrlq ymm7, ymm7, 17
	add edx, r14d
	add ebx, DWORD PTR [rcx+rsi*2+56]
	andn r15d, r11d, eax
	vpaddd ymm1, ymm1, ymm4
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	vpxor ymm6, ymm6, ymm7
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	vpxor ymm6, ymm6, ymm7
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	vpaddd ymm1, ymm1, ymm6
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	vpshufd ymm7, ymm1, 80
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+rsi*2+60]
	vpsrld ymm6, ymm7, 10
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	vpsrlq ymm7, ymm7, 17
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	vpaddd ymm1, ymm1, ymm6
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	lea r15, [rip+vgp_k4x2]
	vmovdqu ymm4, YMMWORD PTR [r15+rsi*2+64]
	vpaddd ymm4, ymm4, ymm2
	vmovdqu YMMWORD PTR [rcx+rsi*2+64], ymm4
	vpalignr ymm4, ymm3, ymm2, 4
	add r12d, DWORD PTR [rcx+rsi*2+80]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	vpalignr ymm7, ymm1, ymm0, 4
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	vpaddd ymm2, ymm2, ymm7
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	vpxor ymm4, ymm7, ymm6
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	vpshufd ymm7, ymm1, 250
	add r11d, DWORD PTR [rcx+rsi*2+84]
	andn r15d, r8d, r10d
	add r11d, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	vpxor ymm4, ymm4, ymm5
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	vpsrlq ymm7, ymm7, 17
	add r11d, r14d
	add r10d, DWORD PTR [rcx+rsi*2+88]
	andn r15d, edx, r9d
	vpaddd ymm2, ymm2, ymm4
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	vpxor ymm6, ymm6, ymm7
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	vpxor ymm6, ymm6, ymm7
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	vpaddd ymm2, ymm2, ymm6
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	vpshufd ymm7, ymm2, 80
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+rsi*2+92]
	vpsrld ymm6, ymm7, 10
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	vpsrlq ymm7, ymm7, 17
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	vpaddd ymm2, ymm2, ymm6
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	lea r15, [rip+vgp_k4x2]
	vmovdqu ymm4, YMMWORD PTR [r15+rsi*2+96]
	vpaddd ymm4, ymm4, ymm3
	vmovdqu YMMWORD PTR [rcx+rsi*2+96], ymm4
	vpalignr ymm4, ymm0, ymm3, 4
	add r8d, DWORD PTR [rcx+rsi*2+112]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	vpalignr ymm7, ymm2, ymm1, 4
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	vpaddd ymm3, ymm3, ymm7
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	vpxor ymm4, ymm7, ymm6
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	vpshufd ymm7, ymm2, 250
	add edx, DWORD PTR [rcx+rsi*2+116]
	andn r15d, r12d, ebx
	add edx, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	vpxor ymm4, ymm4, ymm5
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	vpsrlq ymm7, ymm7, 17
	add edx, r14d
	add ebx, DWORD PTR [rcx+rsi*2+120]
	andn r15d, r11d, eax
	vpaddd ymm3, ymm3, ymm4
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	vpxor ymm6, ymm6, ymm7
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	vpxor ymm6, ymm6, ymm7
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	vpaddd ymm3, ymm3, ymm6
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	vpshufd ymm7, ymm3, 80
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+rsi*2+124]
	vpsrld ymm6, ymm7, 10
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	vpsrlq ymm7, ymm7, 17
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	vpaddd ymm3, ymm3, ymm6
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add rsi, 64
	cmp rsi, 256
	jne .Lvgp_b_23
	add eax, DWORD PTR [rdi]
	add ebx, DWORD PTR [rdi+4]
	add edx, DWORD PTR [rdi+8]
	add r8d, DWORD PTR [rdi+12]
	add r9d, DWORD PTR [rdi+16]
	add r10d, DWORD PTR [rdi+20]
	add r11d, DWORD PTR [rdi+24]
	add r12d, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+4], ebx
	mov DWORD PTR [rdi+8], edx
	mov DWORD PTR [rdi+12], r8d
	mov DWORD PTR [rdi+16], r9d
	mov DWORD PTR [rdi+20], r10d
	mov DWORD PTR [rdi+24], r11d
	mov DWORD PTR [rdi+28], r12d
	mov rsi, QWORD PTR [rcx+576]
	mov r15, QWORD PTR [rcx+520]
	cmp r15, 1
	je .Lvgp_b_24
	mov r13d, ebx
	xor r13d, edx
	mov QWORD PTR [rcx+576], rsi
	xor esi, esi
.Lvgp_b_26:
	add r12d, DWORD PTR [rcx+rsi*2+0]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, DWORD PTR [rcx+rsi*2+4]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, DWORD PTR [rcx+rsi*2+8]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+rsi*2+12]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, DWORD PTR [rcx+rsi*2+32]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, DWORD PTR [rcx+rsi*2+36]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, DWORD PTR [rcx+rsi*2+40]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+rsi*2+44]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add rsi, 32
	cmp rsi, 256
	jne .Lvgp_b_26
	add eax, DWORD PTR [rdi]
	add ebx, DWORD PTR [rdi+4]
	add edx, DWORD PTR [rdi+8]
	add r8d, DWORD PTR [rdi+12]
	add r9d, DWORD PTR [rdi+16]
	add r10d, DWORD PTR [rdi+20]
	add r11d, DWORD PTR [rdi+24]
	add r12d, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+4], ebx
	mov DWORD PTR [rdi+8], edx
	mov DWORD PTR [rdi+12], r8d
	mov DWORD PTR [rdi+16], r9d
	mov DWORD PTR [rdi+20], r10d
	mov DWORD PTR [rdi+24], r11d
	mov DWORD PTR [rdi+28], r12d
	mov rsi, QWORD PTR [rcx+576]
	add rsi, 128
	mov rdx, QWORD PTR [rcx+520]
	sub rdx, 2
	mov QWORD PTR [rcx+520], rdx
	jmp .Lvgp_b_25
.Lvgp_b_24:
	add rsi, 64
	mov rdx, QWORD PTR [rcx+520]
	sub rdx, 1
	mov QWORD PTR [rcx+520], rdx
.Lvgp_b_25:
	jne .Lvgp_b_21
.Lvgp_b_20:
	mov rbx, QWORD PTR [rcx+512]
	mov r12, QWORD PTR [rcx+528]
	mov r13, QWORD PTR [rcx+536]
	mov r14, QWORD PTR [rcx+544]
	mov r15, QWORD PTR [rcx+552]
	vzeroupper
	ret
	.p2align 6
.globl vgp_c
.p2align 6
vgp_c:
	mov QWORD PTR [rcx+512], rbx
	mov QWORD PTR [rcx+528], r12
	mov QWORD PTR [rcx+536], r13
	mov QWORD PTR [rcx+544], r14
	mov QWORD PTR [rcx+552], r15
	movabs rax, 289644378169868803
	vmovq xmm10, rax
	movabs rax, 868365760874482187
	vmovq xmm11, rax
	vpunpcklqdq xmm10, xmm10, xmm11
	vinserti128 ymm10, ymm10, xmm10, 1
	movabs rax, 795458214199165184
	vmovq xmm8, rax
	mov rax, -1
	vmovq xmm11, rax
	vpunpcklqdq xmm8, xmm8, xmm11
	vinserti128 ymm8, ymm8, xmm8, 1
	mov rax, -1
	vmovq xmm9, rax
	movabs rax, 795458214199165184
	vmovq xmm11, rax
	vpunpcklqdq xmm9, xmm9, xmm11
	vinserti128 ymm9, ymm9, xmm9, 1
	mov QWORD PTR [rcx+520], rdx
	test rdx, rdx
	je .Lvgp_c_20
.Lvgp_c_21:
	mov r15, rsi
	cmp rdx, 1
	je .Lvgp_c_22
	add r15, 64
.Lvgp_c_22:
	vmovdqu xmm0, XMMWORD PTR [r15]
	vmovdqu xmm11, XMMWORD PTR [rsi]
	vinserti128 ymm0, ymm0, xmm11, 1
	vpshufb ymm0, ymm0, ymm10
	vmovdqu xmm1, XMMWORD PTR [r15+16]
	vmovdqu xmm11, XMMWORD PTR [rsi+16]
	vinserti128 ymm1, ymm1, xmm11, 1
	vpshufb ymm1, ymm1, ymm10
	vmovdqu xmm2, XMMWORD PTR [r15+32]
	vmovdqu xmm11, XMMWORD PTR [rsi+32]
	vinserti128 ymm2, ymm2, xmm11, 1
	vpshufb ymm2, ymm2, ymm10
	vmovdqu xmm3, XMMWORD PTR [r15+48]
	vmovdqu xmm11, XMMWORD PTR [rsi+48]
	vinserti128 ymm3, ymm3, xmm11, 1
	vpshufb ymm3, ymm3, ymm10
	mov eax, DWORD PTR [rdi]
	mov ebx, DWORD PTR [rdi+4]
	mov edx, DWORD PTR [rdi+8]
	mov r8d, DWORD PTR [rdi+12]
	mov r9d, DWORD PTR [rdi+16]
	mov r10d, DWORD PTR [rdi+20]
	mov r11d, DWORD PTR [rdi+24]
	mov r12d, DWORD PTR [rdi+28]
	mov r13d, ebx
	xor r13d, edx
	mov QWORD PTR [rcx+576], rsi
	xor esi, esi
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm0, YMMWORD PTR [r15+rsi*2+0]
	vmovdqu YMMWORD PTR [rcx+rsi*2+0], ymm4
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm1, YMMWORD PTR [r15+rsi*2+32]
	vmovdqu YMMWORD PTR [rcx+rsi*2+32], ymm4
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm2, YMMWORD PTR [r15+rsi*2+64]
	vmovdqu YMMWORD PTR [rcx+rsi*2+64], ymm4
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm3, YMMWORD PTR [r15+rsi*2+96]
	vmovdqu YMMWORD PTR [rcx+rsi*2+96], ymm4
.Lvgp_c_23:
	and rsi, 192
	vpalignr ymm4, ymm1, ymm0, 4
	add r12d, DWORD PTR [rcx+rsi*2+16]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	vpalignr ymm7, ymm3, ymm2, 4
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	vpaddd ymm0, ymm0, ymm7
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	vpxor ymm4, ymm7, ymm6
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	vpshufd ymm7, ymm3, 250
	add r11d, DWORD PTR [rcx+rsi*2+20]
	andn r15d, r8d, r10d
	add r11d, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	vpxor ymm4, ymm4, ymm5
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	vpsrlq ymm7, ymm7, 17
	add r11d, r14d
	add r10d, DWORD PTR [rcx+rsi*2+24]
	andn r15d, edx, r9d
	vpaddd ymm0, ymm0, ymm4
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	vpxor ymm6, ymm6, ymm7
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	vpxor ymm6, ymm6, ymm7
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	vpaddd ymm0, ymm0, ymm6
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	vpshufd ymm7, ymm0, 80
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+rsi*2+28]
	vpsrld ymm6, ymm7, 10
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	vpsrlq ymm7, ymm7, 17
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	vpaddd ymm0, ymm0, ymm6
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm0, YMMWORD PTR [r15+rsi*2+128]
	vmovdqu YMMWORD PTR [rcx+rsi*2+128], ymm4
	vpalignr ymm4, ymm2, ymm1, 4
	add r8d, DWORD PTR [rcx+rsi*2+48]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	vpalignr ymm7, ymm0, ymm3, 4
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	vpaddd ymm1, ymm1, ymm7
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	vpxor ymm4, ymm7, ymm6
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	vpshufd ymm7, ymm0, 250
	add edx, DWORD PTR [rcx+rsi*2+52]
	andn r15d, r12d, ebx
	add edx, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	vpxor ymm4, ymm4, ymm5
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	vpsrlq ymm7, ymm7, 17
	add edx, r14d
	add ebx, DWORD PTR [rcx+rsi*2+56]
	andn r15d, r11d, eax
	vpaddd ymm1, ymm1, ymm4
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	vpxor ymm6, ymm6, ymm7
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	vpxor ymm6, ymm6, ymm7
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	vpaddd ymm1, ymm1, ymm6
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	vpshufd ymm7, ymm1, 80
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+rsi*2+60]
	vpsrld ymm6, ymm7, 10
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	vpsrlq ymm7, ymm7, 17
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	vpaddd ymm1, ymm1, ymm6
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm1, YMMWORD PTR [r15+rsi*2+160]
	vmovdqu YMMWORD PTR [rcx+rsi*2+160], ymm4
	vpalignr ymm4, ymm3, ymm2, 4
	add r12d, DWORD PTR [rcx+rsi*2+80]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	vpalignr ymm7, ymm1, ymm0, 4
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	vpaddd ymm2, ymm2, ymm7
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	vpxor ymm4, ymm7, ymm6
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	vpshufd ymm7, ymm1, 250
	add r11d, DWORD PTR [rcx+rsi*2+84]
	andn r15d, r8d, r10d
	add r11d, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	vpxor ymm4, ymm4, ymm5
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	vpsrlq ymm7, ymm7, 17
	add r11d, r14d
	add r10d, DWORD PTR [rcx+rsi*2+88]
	andn r15d, edx, r9d
	vpaddd ymm2, ymm2, ymm4
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	vpxor ymm6, ymm6, ymm7
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	vpxor ymm6, ymm6, ymm7
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	vpaddd ymm2, ymm2, ymm6
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	vpshufd ymm7, ymm2, 80
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+rsi*2+92]
	vpsrld ymm6, ymm7, 10
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	vpsrlq ymm7, ymm7, 17
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	vpaddd ymm2, ymm2, ymm6
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm2, YMMWORD PTR [r15+rsi*2+192]
	vmovdqu YMMWORD PTR [rcx+rsi*2+192], ymm4
	vpalignr ymm4, ymm0, ymm3, 4
	add r8d, DWORD PTR [rcx+rsi*2+112]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	vpalignr ymm7, ymm2, ymm1, 4
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	vpaddd ymm3, ymm3, ymm7
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	vpxor ymm4, ymm7, ymm6
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	vpshufd ymm7, ymm2, 250
	add edx, DWORD PTR [rcx+rsi*2+116]
	andn r15d, r12d, ebx
	add edx, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	vpxor ymm4, ymm4, ymm5
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	vpsrlq ymm7, ymm7, 17
	add edx, r14d
	add ebx, DWORD PTR [rcx+rsi*2+120]
	andn r15d, r11d, eax
	vpaddd ymm3, ymm3, ymm4
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	vpxor ymm6, ymm6, ymm7
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	vpxor ymm6, ymm6, ymm7
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	vpaddd ymm3, ymm3, ymm6
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	vpshufd ymm7, ymm3, 80
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+rsi*2+124]
	vpsrld ymm6, ymm7, 10
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	vpsrlq ymm7, ymm7, 17
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	vpaddd ymm3, ymm3, ymm6
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm3, YMMWORD PTR [r15+rsi*2+224]
	vmovdqu YMMWORD PTR [rcx+rsi*2+224], ymm4
	add rsi, 64
	cmp rsi, 192
	jne .Lvgp_c_23
	add r12d, DWORD PTR [rcx+rsi*2+16]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, DWORD PTR [rcx+rsi*2+20]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, DWORD PTR [rcx+rsi*2+24]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+rsi*2+28]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, DWORD PTR [rcx+rsi*2+48]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, DWORD PTR [rcx+rsi*2+52]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, DWORD PTR [rcx+rsi*2+56]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+rsi*2+60]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add r12d, DWORD PTR [rcx+rsi*2+80]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, DWORD PTR [rcx+rsi*2+84]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, DWORD PTR [rcx+rsi*2+88]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+rsi*2+92]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, DWORD PTR [rcx+rsi*2+112]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, DWORD PTR [rcx+rsi*2+116]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, DWORD PTR [rcx+rsi*2+120]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+rsi*2+124]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add eax, DWORD PTR [rdi]
	add ebx, DWORD PTR [rdi+4]
	add edx, DWORD PTR [rdi+8]
	add r8d, DWORD PTR [rdi+12]
	add r9d, DWORD PTR [rdi+16]
	add r10d, DWORD PTR [rdi+20]
	add r11d, DWORD PTR [rdi+24]
	add r12d, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+4], ebx
	mov DWORD PTR [rdi+8], edx
	mov DWORD PTR [rdi+12], r8d
	mov DWORD PTR [rdi+16], r9d
	mov DWORD PTR [rdi+20], r10d
	mov DWORD PTR [rdi+24], r11d
	mov DWORD PTR [rdi+28], r12d
	mov rsi, QWORD PTR [rcx+576]
	mov r15, QWORD PTR [rcx+520]
	cmp r15, 1
	je .Lvgp_c_24
	mov r13d, ebx
	xor r13d, edx
	mov QWORD PTR [rcx+576], rsi
	xor esi, esi
.Lvgp_c_26:
	add r12d, DWORD PTR [rcx+rsi*2+0]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, DWORD PTR [rcx+rsi*2+4]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, DWORD PTR [rcx+rsi*2+8]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+rsi*2+12]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, DWORD PTR [rcx+rsi*2+32]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, DWORD PTR [rcx+rsi*2+36]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, DWORD PTR [rcx+rsi*2+40]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+rsi*2+44]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add rsi, 32
	cmp rsi, 256
	jne .Lvgp_c_26
	add eax, DWORD PTR [rdi]
	add ebx, DWORD PTR [rdi+4]
	add edx, DWORD PTR [rdi+8]
	add r8d, DWORD PTR [rdi+12]
	add r9d, DWORD PTR [rdi+16]
	add r10d, DWORD PTR [rdi+20]
	add r11d, DWORD PTR [rdi+24]
	add r12d, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+4], ebx
	mov DWORD PTR [rdi+8], edx
	mov DWORD PTR [rdi+12], r8d
	mov DWORD PTR [rdi+16], r9d
	mov DWORD PTR [rdi+20], r10d
	mov DWORD PTR [rdi+24], r11d
	mov DWORD PTR [rdi+28], r12d
	mov rsi, QWORD PTR [rcx+576]
	add rsi, 128
	mov rdx, QWORD PTR [rcx+520]
	sub rdx, 2
	mov QWORD PTR [rcx+520], rdx
	jmp .Lvgp_c_25
.Lvgp_c_24:
	add rsi, 64
	mov rdx, QWORD PTR [rcx+520]
	sub rdx, 1
	mov QWORD PTR [rcx+520], rdx
.Lvgp_c_25:
	jne .Lvgp_c_21
.Lvgp_c_20:
	mov rbx, QWORD PTR [rcx+512]
	mov r12, QWORD PTR [rcx+528]
	mov r13, QWORD PTR [rcx+536]
	mov r14, QWORD PTR [rcx+544]
	mov r15, QWORD PTR [rcx+552]
	vzeroupper
	ret
	.p2align 6
.globl vgp_d
.p2align 6
vgp_d:
	mov QWORD PTR [rcx+704], rbx
	mov QWORD PTR [rcx+720], r12
	mov QWORD PTR [rcx+728], r13
	mov QWORD PTR [rcx+736], r14
	mov QWORD PTR [rcx+744], r15
	movabs rax, 289644378169868803
	vmovq xmm10, rax
	movabs rax, 868365760874482187
	vmovq xmm11, rax
	vpunpcklqdq xmm10, xmm10, xmm11
	vinserti128 ymm10, ymm10, xmm10, 1
	movabs rax, 795458214199165184
	vmovq xmm8, rax
	mov rax, -1
	vmovq xmm11, rax
	vpunpcklqdq xmm8, xmm8, xmm11
	vinserti128 ymm8, ymm8, xmm8, 1
	mov rax, -1
	vmovq xmm9, rax
	movabs rax, 795458214199165184
	vmovq xmm11, rax
	vpunpcklqdq xmm9, xmm9, xmm11
	vinserti128 ymm9, ymm9, xmm9, 1
	mov QWORD PTR [rcx+712], rdx
	test rdx, rdx
	je .Lvgp_d_20
.Lvgp_d_21:
	mov r15, rsi
	cmp rdx, 1
	je .Lvgp_d_22
	add r15, 64
.Lvgp_d_22:
	vmovdqu xmm0, XMMWORD PTR [r15]
	vmovdqu xmm11, XMMWORD PTR [rsi]
	vinserti128 ymm0, ymm0, xmm11, 1
	vpshufb ymm0, ymm0, ymm10
	vmovdqu xmm1, XMMWORD PTR [r15+16]
	vmovdqu xmm11, XMMWORD PTR [rsi+16]
	vinserti128 ymm1, ymm1, xmm11, 1
	vpshufb ymm1, ymm1, ymm10
	vmovdqu xmm2, XMMWORD PTR [r15+32]
	vmovdqu xmm11, XMMWORD PTR [rsi+32]
	vinserti128 ymm2, ymm2, xmm11, 1
	vpshufb ymm2, ymm2, ymm10
	vmovdqu xmm3, XMMWORD PTR [r15+48]
	vmovdqu xmm11, XMMWORD PTR [rsi+48]
	vinserti128 ymm3, ymm3, xmm11, 1
	vpshufb ymm3, ymm3, ymm10
	mov eax, DWORD PTR [rdi]
	mov ebx, DWORD PTR [rdi+4]
	mov edx, DWORD PTR [rdi+8]
	mov r8d, DWORD PTR [rdi+12]
	mov r9d, DWORD PTR [rdi+16]
	mov r10d, DWORD PTR [rdi+20]
	mov r11d, DWORD PTR [rdi+24]
	mov r12d, DWORD PTR [rdi+28]
	mov r13d, ebx
	xor r13d, edx
	mov QWORD PTR [rcx+768], rsi
	xor esi, esi
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm0, YMMWORD PTR [r15+rsi*2+0]
	vmovdqu YMMWORD PTR [rcx+rsi*2+0], ymm4
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm1, YMMWORD PTR [r15+rsi*2+32]
	vmovdqu YMMWORD PTR [rcx+rsi*2+32], ymm4
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm2, YMMWORD PTR [r15+rsi*2+64]
	vmovdqu YMMWORD PTR [rcx+rsi*2+64], ymm4
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm3, YMMWORD PTR [r15+rsi*2+96]
	vmovdqu YMMWORD PTR [rcx+rsi*2+96], ymm4
.Lvgp_d_23:
	and rsi, 192
	vpalignr ymm4, ymm1, ymm0, 4
	add r12d, DWORD PTR [rcx+rsi*2+16]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	vpalignr ymm7, ymm3, ymm2, 4
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	vpaddd ymm0, ymm0, ymm7
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	vpxor ymm4, ymm7, ymm6
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	vpshufd ymm7, ymm3, 250
	add r11d, DWORD PTR [rcx+rsi*2+20]
	andn r15d, r8d, r10d
	add r11d, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	vpxor ymm4, ymm4, ymm5
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	vpsrlq ymm7, ymm7, 17
	add r11d, r14d
	add r10d, DWORD PTR [rcx+rsi*2+24]
	andn r15d, edx, r9d
	vpaddd ymm0, ymm0, ymm4
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	vpxor ymm6, ymm6, ymm7
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	vpxor ymm6, ymm6, ymm7
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	vpaddd ymm0, ymm0, ymm6
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	vpshufd ymm7, ymm0, 80
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+rsi*2+28]
	vpsrld ymm6, ymm7, 10
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	vpsrlq ymm7, ymm7, 17
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	vpaddd ymm0, ymm0, ymm6
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm0, YMMWORD PTR [r15+rsi*2+128]
	vmovdqu YMMWORD PTR [rcx+rsi*2+128], ymm4
	vpalignr ymm4, ymm2, ymm1, 4
	add r8d, DWORD PTR [rcx+rsi*2+48]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	vpalignr ymm7, ymm0, ymm3, 4
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	vpaddd ymm1, ymm1, ymm7
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	vpxor ymm4, ymm7, ymm6
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	vpshufd ymm7, ymm0, 250
	add edx, DWORD PTR [rcx+rsi*2+52]
	andn r15d, r12d, ebx
	add edx, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	vpxor ymm4, ymm4, ymm5
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	vpsrlq ymm7, ymm7, 17
	add edx, r14d
	add ebx, DWORD PTR [rcx+rsi*2+56]
	andn r15d, r11d, eax
	vpaddd ymm1, ymm1, ymm4
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	vpxor ymm6, ymm6, ymm7
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	vpxor ymm6, ymm6, ymm7
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	vpaddd ymm1, ymm1, ymm6
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	vpshufd ymm7, ymm1, 80
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+rsi*2+60]
	vpsrld ymm6, ymm7, 10
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	vpsrlq ymm7, ymm7, 17
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	vpaddd ymm1, ymm1, ymm6
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm1, YMMWORD PTR [r15+rsi*2+160]
	vmovdqu YMMWORD PTR [rcx+rsi*2+160], ymm4
	vpalignr ymm4, ymm3, ymm2, 4
	add r12d, DWORD PTR [rcx+rsi*2+80]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	vpalignr ymm7, ymm1, ymm0, 4
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	vpaddd ymm2, ymm2, ymm7
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	vpxor ymm4, ymm7, ymm6
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	vpshufd ymm7, ymm1, 250
	add r11d, DWORD PTR [rcx+rsi*2+84]
	andn r15d, r8d, r10d
	add r11d, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	vpxor ymm4, ymm4, ymm5
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	vpsrlq ymm7, ymm7, 17
	add r11d, r14d
	add r10d, DWORD PTR [rcx+rsi*2+88]
	andn r15d, edx, r9d
	vpaddd ymm2, ymm2, ymm4
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	vpxor ymm6, ymm6, ymm7
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	vpxor ymm6, ymm6, ymm7
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	vpaddd ymm2, ymm2, ymm6
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	vpshufd ymm7, ymm2, 80
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+rsi*2+92]
	vpsrld ymm6, ymm7, 10
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	vpsrlq ymm7, ymm7, 17
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	vpaddd ymm2, ymm2, ymm6
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm2, YMMWORD PTR [r15+rsi*2+192]
	vmovdqu YMMWORD PTR [rcx+rsi*2+192], ymm4
	vpalignr ymm4, ymm0, ymm3, 4
	add r8d, DWORD PTR [rcx+rsi*2+112]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	vpalignr ymm7, ymm2, ymm1, 4
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	vpaddd ymm3, ymm3, ymm7
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	vpxor ymm4, ymm7, ymm6
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	vpshufd ymm7, ymm2, 250
	add edx, DWORD PTR [rcx+rsi*2+116]
	andn r15d, r12d, ebx
	add edx, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	vpxor ymm4, ymm4, ymm5
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	vpsrlq ymm7, ymm7, 17
	add edx, r14d
	add ebx, DWORD PTR [rcx+rsi*2+120]
	andn r15d, r11d, eax
	vpaddd ymm3, ymm3, ymm4
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	vpxor ymm6, ymm6, ymm7
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	vpxor ymm6, ymm6, ymm7
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	vpaddd ymm3, ymm3, ymm6
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	vpshufd ymm7, ymm3, 80
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+rsi*2+124]
	vpsrld ymm6, ymm7, 10
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	vpsrlq ymm7, ymm7, 17
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	vpaddd ymm3, ymm3, ymm6
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm3, YMMWORD PTR [r15+rsi*2+224]
	vmovdqu YMMWORD PTR [rcx+rsi*2+224], ymm4
	add rsi, 64
	cmp rsi, 256
	jne .Lvgp_d_23
	add eax, DWORD PTR [rdi]
	add ebx, DWORD PTR [rdi+4]
	add edx, DWORD PTR [rdi+8]
	add r8d, DWORD PTR [rdi+12]
	add r9d, DWORD PTR [rdi+16]
	add r10d, DWORD PTR [rdi+20]
	add r11d, DWORD PTR [rdi+24]
	add r12d, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+4], ebx
	mov DWORD PTR [rdi+8], edx
	mov DWORD PTR [rdi+12], r8d
	mov DWORD PTR [rdi+16], r9d
	mov DWORD PTR [rdi+20], r10d
	mov DWORD PTR [rdi+24], r11d
	mov DWORD PTR [rdi+28], r12d
	mov rsi, QWORD PTR [rcx+768]
	mov r15, QWORD PTR [rcx+712]
	cmp r15, 1
	je .Lvgp_d_24
	mov r13d, ebx
	xor r13d, edx
	mov QWORD PTR [rcx+768], rsi
	xor esi, esi
.Lvgp_d_26:
	add r12d, DWORD PTR [rcx+rsi*2+0]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, DWORD PTR [rcx+rsi*2+4]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, DWORD PTR [rcx+rsi*2+8]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+rsi*2+12]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, DWORD PTR [rcx+rsi*2+32]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, DWORD PTR [rcx+rsi*2+36]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, DWORD PTR [rcx+rsi*2+40]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+rsi*2+44]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add rsi, 32
	cmp rsi, 256
	jne .Lvgp_d_26
	add eax, DWORD PTR [rdi]
	add ebx, DWORD PTR [rdi+4]
	add edx, DWORD PTR [rdi+8]
	add r8d, DWORD PTR [rdi+12]
	add r9d, DWORD PTR [rdi+16]
	add r10d, DWORD PTR [rdi+20]
	add r11d, DWORD PTR [rdi+24]
	add r12d, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+4], ebx
	mov DWORD PTR [rdi+8], edx
	mov DWORD PTR [rdi+12], r8d
	mov DWORD PTR [rdi+16], r9d
	mov DWORD PTR [rdi+20], r10d
	mov DWORD PTR [rdi+24], r11d
	mov DWORD PTR [rdi+28], r12d
	mov rsi, QWORD PTR [rcx+768]
	add rsi, 128
	mov rdx, QWORD PTR [rcx+712]
	sub rdx, 2
	mov QWORD PTR [rcx+712], rdx
	jmp .Lvgp_d_25
.Lvgp_d_24:
	add rsi, 64
	mov rdx, QWORD PTR [rcx+712]
	sub rdx, 1
	mov QWORD PTR [rcx+712], rdx
.Lvgp_d_25:
	jne .Lvgp_d_21
.Lvgp_d_20:
	mov rbx, QWORD PTR [rcx+704]
	mov r12, QWORD PTR [rcx+720]
	mov r13, QWORD PTR [rcx+728]
	mov r14, QWORD PTR [rcx+736]
	mov r15, QWORD PTR [rcx+744]
	vzeroupper
	ret
	.p2align 6
.globl vgp_e
.p2align 6
vgp_e:
	mov QWORD PTR [rcx+512], rbx
	mov QWORD PTR [rcx+528], r12
	mov QWORD PTR [rcx+536], r13
	mov QWORD PTR [rcx+544], r14
	mov QWORD PTR [rcx+552], r15
	movabs rax, 289644378169868803
	vmovq xmm10, rax
	movabs rax, 868365760874482187
	vmovq xmm11, rax
	vpunpcklqdq xmm10, xmm10, xmm11
	vinserti128 ymm10, ymm10, xmm10, 1
	movabs rax, 795458214199165184
	vmovq xmm8, rax
	mov rax, -1
	vmovq xmm11, rax
	vpunpcklqdq xmm8, xmm8, xmm11
	vinserti128 ymm8, ymm8, xmm8, 1
	mov rax, -1
	vmovq xmm9, rax
	movabs rax, 795458214199165184
	vmovq xmm11, rax
	vpunpcklqdq xmm9, xmm9, xmm11
	vinserti128 ymm9, ymm9, xmm9, 1
	mov QWORD PTR [rcx+520], rdx
	test rdx, rdx
	je .Lvgp_e_20
.Lvgp_e_21:
	mov r15, rsi
	cmp rdx, 1
	je .Lvgp_e_22
	add r15, 64
.Lvgp_e_22:
	vmovdqu xmm0, XMMWORD PTR [r15]
	vmovdqu xmm11, XMMWORD PTR [rsi]
	vinserti128 ymm0, ymm0, xmm11, 1
	vpshufb ymm0, ymm0, ymm10
	vmovdqu xmm1, XMMWORD PTR [r15+16]
	vmovdqu xmm11, XMMWORD PTR [rsi+16]
	vinserti128 ymm1, ymm1, xmm11, 1
	vpshufb ymm1, ymm1, ymm10
	vmovdqu xmm2, XMMWORD PTR [r15+32]
	vmovdqu xmm11, XMMWORD PTR [rsi+32]
	vinserti128 ymm2, ymm2, xmm11, 1
	vpshufb ymm2, ymm2, ymm10
	vmovdqu xmm3, XMMWORD PTR [r15+48]
	vmovdqu xmm11, XMMWORD PTR [rsi+48]
	vinserti128 ymm3, ymm3, xmm11, 1
	vpshufb ymm3, ymm3, ymm10
	mov eax, DWORD PTR [rdi]
	mov ebx, DWORD PTR [rdi+4]
	mov edx, DWORD PTR [rdi+8]
	mov r8d, DWORD PTR [rdi+12]
	mov r9d, DWORD PTR [rdi+16]
	mov r10d, DWORD PTR [rdi+20]
	mov r11d, DWORD PTR [rdi+24]
	mov r12d, DWORD PTR [rdi+28]
	mov r13d, ebx
	xor r13d, edx
	mov QWORD PTR [rcx+504], rsi
	xor esi, esi
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm0, YMMWORD PTR [r15+rsi*2+0]
	vmovdqu XMMWORD PTR [rcx+rsi*1+0], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+256], xmm4
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm1, YMMWORD PTR [r15+rsi*2+32]
	vmovdqu XMMWORD PTR [rcx+rsi*1+16], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+272], xmm4
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm2, YMMWORD PTR [r15+rsi*2+64]
	vmovdqu XMMWORD PTR [rcx+rsi*1+32], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+288], xmm4
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm3, YMMWORD PTR [r15+rsi*2+96]
	vmovdqu XMMWORD PTR [rcx+rsi*1+48], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+304], xmm4
.Lvgp_e_23:
	and rsi, 192
	vpalignr ymm4, ymm1, ymm0, 4
	add r12d, DWORD PTR [rcx+256]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	vpalignr ymm7, ymm3, ymm2, 4
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	vpaddd ymm0, ymm0, ymm7
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	vpxor ymm4, ymm7, ymm6
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	vpshufd ymm7, ymm3, 250
	add r11d, DWORD PTR [rcx+260]
	andn r15d, r8d, r10d
	add r11d, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	vpxor ymm4, ymm4, ymm5
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	vpsrlq ymm7, ymm7, 17
	add r11d, r14d
	add r10d, DWORD PTR [rcx+264]
	andn r15d, edx, r9d
	vpaddd ymm0, ymm0, ymm4
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	vpxor ymm6, ymm6, ymm7
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	vpxor ymm6, ymm6, ymm7
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	vpaddd ymm0, ymm0, ymm6
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	vpshufd ymm7, ymm0, 80
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+268]
	vpsrld ymm6, ymm7, 10
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	vpsrlq ymm7, ymm7, 17
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	vpaddd ymm0, ymm0, ymm6
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm0, YMMWORD PTR [r15+rsi*2+128]
	vmovdqu XMMWORD PTR [rcx+rsi*1+64], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+256], xmm4
	vpalignr ymm4, ymm2, ymm1, 4
	add r8d, DWORD PTR [rcx+272]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	vpalignr ymm7, ymm0, ymm3, 4
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	vpaddd ymm1, ymm1, ymm7
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	vpxor ymm4, ymm7, ymm6
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	vpshufd ymm7, ymm0, 250
	add edx, DWORD PTR [rcx+276]
	andn r15d, r12d, ebx
	add edx, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	vpxor ymm4, ymm4, ymm5
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	vpsrlq ymm7, ymm7, 17
	add edx, r14d
	add ebx, DWORD PTR [rcx+280]
	andn r15d, r11d, eax
	vpaddd ymm1, ymm1, ymm4
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	vpxor ymm6, ymm6, ymm7
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	vpxor ymm6, ymm6, ymm7
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	vpaddd ymm1, ymm1, ymm6
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	vpshufd ymm7, ymm1, 80
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+284]
	vpsrld ymm6, ymm7, 10
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	vpsrlq ymm7, ymm7, 17
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	vpaddd ymm1, ymm1, ymm6
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm1, YMMWORD PTR [r15+rsi*2+160]
	vmovdqu XMMWORD PTR [rcx+rsi*1+80], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+272], xmm4
	vpalignr ymm4, ymm3, ymm2, 4
	add r12d, DWORD PTR [rcx+288]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	vpalignr ymm7, ymm1, ymm0, 4
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	vpaddd ymm2, ymm2, ymm7
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	vpxor ymm4, ymm7, ymm6
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	vpshufd ymm7, ymm1, 250
	add r11d, DWORD PTR [rcx+292]
	andn r15d, r8d, r10d
	add r11d, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	vpxor ymm4, ymm4, ymm5
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	vpsrlq ymm7, ymm7, 17
	add r11d, r14d
	add r10d, DWORD PTR [rcx+296]
	andn r15d, edx, r9d
	vpaddd ymm2, ymm2, ymm4
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	vpxor ymm6, ymm6, ymm7
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	vpxor ymm6, ymm6, ymm7
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	vpaddd ymm2, ymm2, ymm6
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	vpshufd ymm7, ymm2, 80
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+300]
	vpsrld ymm6, ymm7, 10
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	vpsrlq ymm7, ymm7, 17
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	vpaddd ymm2, ymm2, ymm6
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm2, YMMWORD PTR [r15+rsi*2+192]
	vmovdqu XMMWORD PTR [rcx+rsi*1+96], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+288], xmm4
	vpalignr ymm4, ymm0, ymm3, 4
	add r8d, DWORD PTR [rcx+304]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	vpalignr ymm7, ymm2, ymm1, 4
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	vpaddd ymm3, ymm3, ymm7
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	vpxor ymm4, ymm7, ymm6
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	vpshufd ymm7, ymm2, 250
	add edx, DWORD PTR [rcx+308]
	andn r15d, r12d, ebx
	add edx, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	vpxor ymm4, ymm4, ymm5
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	vpsrlq ymm7, ymm7, 17
	add edx, r14d
	add ebx, DWORD PTR [rcx+312]
	andn r15d, r11d, eax
	vpaddd ymm3, ymm3, ymm4
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	vpxor ymm6, ymm6, ymm7
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	vpxor ymm6, ymm6, ymm7
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	vpaddd ymm3, ymm3, ymm6
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	vpshufd ymm7, ymm3, 80
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+316]
	vpsrld ymm6, ymm7, 10
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	vpsrlq ymm7, ymm7, 17
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	vpaddd ymm3, ymm3, ymm6
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm3, YMMWORD PTR [r15+rsi*2+224]
	vmovdqu XMMWORD PTR [rcx+rsi*1+112], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+304], xmm4
	add rsi, 64
	cmp rsi, 192
	jne .Lvgp_e_23
	add r12d, DWORD PTR [rcx+256]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, DWORD PTR [rcx+260]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, DWORD PTR [rcx+264]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+268]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, DWORD PTR [rcx+272]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, DWORD PTR [rcx+276]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, DWORD PTR [rcx+280]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+284]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add r12d, DWORD PTR [rcx+288]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, DWORD PTR [rcx+292]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, DWORD PTR [rcx+296]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+300]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, DWORD PTR [rcx+304]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, DWORD PTR [rcx+308]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, DWORD PTR [rcx+312]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+316]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add eax, DWORD PTR [rdi]
	add ebx, DWORD PTR [rdi+4]
	add edx, DWORD PTR [rdi+8]
	add r8d, DWORD PTR [rdi+12]
	add r9d, DWORD PTR [rdi+16]
	add r10d, DWORD PTR [rdi+20]
	add r11d, DWORD PTR [rdi+24]
	add r12d, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+4], ebx
	mov DWORD PTR [rdi+8], edx
	mov DWORD PTR [rdi+12], r8d
	mov DWORD PTR [rdi+16], r9d
	mov DWORD PTR [rdi+20], r10d
	mov DWORD PTR [rdi+24], r11d
	mov DWORD PTR [rdi+28], r12d
	mov rsi, QWORD PTR [rcx+504]
	mov r15, QWORD PTR [rcx+520]
	cmp r15, 1
	je .Lvgp_e_24
	mov r13d, ebx
	xor r13d, edx
	mov QWORD PTR [rcx+504], rsi
	xor esi, esi
.Lvgp_e_26:
	add r12d, DWORD PTR [rcx+rsi*1]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, DWORD PTR [rcx+rsi*1+4]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, DWORD PTR [rcx+rsi*1+8]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+rsi*1+12]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, DWORD PTR [rcx+rsi*1+16]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, DWORD PTR [rcx+rsi*1+20]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, DWORD PTR [rcx+rsi*1+24]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+rsi*1+28]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add rsi, 32
	cmp rsi, 256
	jne .Lvgp_e_26
	add eax, DWORD PTR [rdi]
	add ebx, DWORD PTR [rdi+4]
	add edx, DWORD PTR [rdi+8]
	add r8d, DWORD PTR [rdi+12]
	add r9d, DWORD PTR [rdi+16]
	add r10d, DWORD PTR [rdi+20]
	add r11d, DWORD PTR [rdi+24]
	add r12d, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+4], ebx
	mov DWORD PTR [rdi+8], edx
	mov DWORD PTR [rdi+12], r8d
	mov DWORD PTR [rdi+16], r9d
	mov DWORD PTR [rdi+20], r10d
	mov DWORD PTR [rdi+24], r11d
	mov DWORD PTR [rdi+28], r12d
	mov rsi, QWORD PTR [rcx+504]
	add rsi, 128
	mov rdx, QWORD PTR [rcx+520]
	sub rdx, 2
	mov QWORD PTR [rcx+520], rdx
	jmp .Lvgp_e_25
.Lvgp_e_24:
	add rsi, 64
	mov rdx, QWORD PTR [rcx+520]
	sub rdx, 1
	mov QWORD PTR [rcx+520], rdx
.Lvgp_e_25:
	jne .Lvgp_e_21
.Lvgp_e_20:
	mov rbx, QWORD PTR [rcx+512]
	mov r12, QWORD PTR [rcx+528]
	mov r13, QWORD PTR [rcx+536]
	mov r14, QWORD PTR [rcx+544]
	mov r15, QWORD PTR [rcx+552]
	vzeroupper
	ret
	.p2align 6
.globl vgp_f
.p2align 6
vgp_f:
	mov QWORD PTR [rcx+512], rbx
	mov QWORD PTR [rcx+528], r12
	mov QWORD PTR [rcx+536], r13
	mov QWORD PTR [rcx+544], r14
	mov QWORD PTR [rcx+552], r15
	movabs rax, 289644378169868803
	vmovq xmm10, rax
	movabs rax, 868365760874482187
	vmovq xmm11, rax
	vpunpcklqdq xmm10, xmm10, xmm11
	vinserti128 ymm10, ymm10, xmm10, 1
	movabs rax, 795458214199165184
	vmovq xmm8, rax
	mov rax, -1
	vmovq xmm11, rax
	vpunpcklqdq xmm8, xmm8, xmm11
	vinserti128 ymm8, ymm8, xmm8, 1
	mov rax, -1
	vmovq xmm9, rax
	movabs rax, 795458214199165184
	vmovq xmm11, rax
	vpunpcklqdq xmm9, xmm9, xmm11
	vinserti128 ymm9, ymm9, xmm9, 1
	mov QWORD PTR [rcx+520], rdx
	test rdx, rdx
	je .Lvgp_f_20
.Lvgp_f_21:
	mov r15, rsi
	cmp rdx, 1
	je .Lvgp_f_22
	add r15, 64
.Lvgp_f_22:
	vmovdqu xmm0, XMMWORD PTR [r15]
	vmovdqu xmm11, XMMWORD PTR [rsi]
	vinserti128 ymm0, ymm0, xmm11, 1
	vpshufb ymm0, ymm0, ymm10
	vmovdqu xmm1, XMMWORD PTR [r15+16]
	vmovdqu xmm11, XMMWORD PTR [rsi+16]
	vinserti128 ymm1, ymm1, xmm11, 1
	vpshufb ymm1, ymm1, ymm10
	vmovdqu xmm2, XMMWORD PTR [r15+32]
	vmovdqu xmm11, XMMWORD PTR [rsi+32]
	vinserti128 ymm2, ymm2, xmm11, 1
	vpshufb ymm2, ymm2, ymm10
	vmovdqu xmm3, XMMWORD PTR [r15+48]
	vmovdqu xmm11, XMMWORD PTR [rsi+48]
	vinserti128 ymm3, ymm3, xmm11, 1
	vpshufb ymm3, ymm3, ymm10
	mov eax, DWORD PTR [rdi]
	mov ebx, DWORD PTR [rdi+4]
	mov edx, DWORD PTR [rdi+8]
	mov r8d, DWORD PTR [rdi+12]
	mov r9d, DWORD PTR [rdi+16]
	mov r10d, DWORD PTR [rdi+20]
	mov r11d, DWORD PTR [rdi+24]
	mov r12d, DWORD PTR [rdi+28]
	mov r13d, ebx
	xor r13d, edx
	mov QWORD PTR [rcx+504], rsi
	xor esi, esi
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm0, YMMWORD PTR [r15+rsi*2+0]
	vmovdqu XMMWORD PTR [rcx+rsi*1+0], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+320], xmm4
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm1, YMMWORD PTR [r15+rsi*2+32]
	vmovdqu XMMWORD PTR [rcx+rsi*1+16], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+336], xmm4
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm2, YMMWORD PTR [r15+rsi*2+64]
	vmovdqu XMMWORD PTR [rcx+rsi*1+32], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+352], xmm4
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm3, YMMWORD PTR [r15+rsi*2+96]
	vmovdqu XMMWORD PTR [rcx+rsi*1+48], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+368], xmm4
.Lvgp_f_23:
	and rsi, 192
	vpalignr ymm4, ymm1, ymm0, 4
	add r12d, DWORD PTR [rcx+320]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	vpalignr ymm7, ymm3, ymm2, 4
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	vpaddd ymm0, ymm0, ymm7
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	vpxor ymm4, ymm7, ymm6
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	vpshufd ymm7, ymm3, 250
	add r11d, DWORD PTR [rcx+324]
	andn r15d, r8d, r10d
	add r11d, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	vpxor ymm4, ymm4, ymm5
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	vpsrlq ymm7, ymm7, 17
	add r11d, r14d
	add r10d, DWORD PTR [rcx+328]
	andn r15d, edx, r9d
	vpaddd ymm0, ymm0, ymm4
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	vpxor ymm6, ymm6, ymm7
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	vpxor ymm6, ymm6, ymm7
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	vpaddd ymm0, ymm0, ymm6
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	vpshufd ymm7, ymm0, 80
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+332]
	vpsrld ymm6, ymm7, 10
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	vpsrlq ymm7, ymm7, 17
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	vpaddd ymm0, ymm0, ymm6
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm0, YMMWORD PTR [r15+rsi*2+128]
	vmovdqu XMMWORD PTR [rcx+rsi*1+64], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+320], xmm4
	vpalignr ymm4, ymm2, ymm1, 4
	add r8d, DWORD PTR [rcx+336]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	vpalignr ymm7, ymm0, ymm3, 4
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	vpaddd ymm1, ymm1, ymm7
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	vpxor ymm4, ymm7, ymm6
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	vpshufd ymm7, ymm0, 250
	add edx, DWORD PTR [rcx+340]
	andn r15d, r12d, ebx
	add edx, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	vpxor ymm4, ymm4, ymm5
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	vpsrlq ymm7, ymm7, 17
	add edx, r14d
	add ebx, DWORD PTR [rcx+344]
	andn r15d, r11d, eax
	vpaddd ymm1, ymm1, ymm4
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	vpxor ymm6, ymm6, ymm7
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	vpxor ymm6, ymm6, ymm7
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	vpaddd ymm1, ymm1, ymm6
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	vpshufd ymm7, ymm1, 80
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+348]
	vpsrld ymm6, ymm7, 10
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	vpsrlq ymm7, ymm7, 17
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	vpaddd ymm1, ymm1, ymm6
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm1, YMMWORD PTR [r15+rsi*2+160]
	vmovdqu XMMWORD PTR [rcx+rsi*1+80], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+336], xmm4
	vpalignr ymm4, ymm3, ymm2, 4
	add r12d, DWORD PTR [rcx+352]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	vpalignr ymm7, ymm1, ymm0, 4
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	vpaddd ymm2, ymm2, ymm7
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	vpxor ymm4, ymm7, ymm6
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	vpshufd ymm7, ymm1, 250
	add r11d, DWORD PTR [rcx+356]
	andn r15d, r8d, r10d
	add r11d, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	vpxor ymm4, ymm4, ymm5
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	vpsrlq ymm7, ymm7, 17
	add r11d, r14d
	add r10d, DWORD PTR [rcx+360]
	andn r15d, edx, r9d
	vpaddd ymm2, ymm2, ymm4
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	vpxor ymm6, ymm6, ymm7
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	vpxor ymm6, ymm6, ymm7
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	vpaddd ymm2, ymm2, ymm6
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	vpshufd ymm7, ymm2, 80
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+364]
	vpsrld ymm6, ymm7, 10
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	vpsrlq ymm7, ymm7, 17
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	vpaddd ymm2, ymm2, ymm6
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm2, YMMWORD PTR [r15+rsi*2+192]
	vmovdqu XMMWORD PTR [rcx+rsi*1+96], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+352], xmm4
	vpalignr ymm4, ymm0, ymm3, 4
	add r8d, DWORD PTR [rcx+368]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	vpalignr ymm7, ymm2, ymm1, 4
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	vpsrld ymm6, ymm4, 7
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	vpaddd ymm3, ymm3, ymm7
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	vpsrld ymm7, ymm4, 3
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	vpslld ymm5, ymm4, 14
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	vpxor ymm4, ymm7, ymm6
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	vpshufd ymm7, ymm2, 250
	add edx, DWORD PTR [rcx+372]
	andn r15d, r12d, ebx
	add edx, r15d
	vpsrld ymm6, ymm6, 11
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	vpxor ymm4, ymm4, ymm5
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	vpslld ymm5, ymm5, 11
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	vpxor ymm4, ymm4, ymm6
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	vpsrld ymm6, ymm7, 10
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	vpxor ymm4, ymm4, ymm5
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	vpsrlq ymm7, ymm7, 17
	add edx, r14d
	add ebx, DWORD PTR [rcx+376]
	andn r15d, r11d, eax
	vpaddd ymm3, ymm3, ymm4
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	vpxor ymm6, ymm6, ymm7
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	vpsrlq ymm7, ymm7, 2
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	vpxor ymm6, ymm6, ymm7
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	vpshufb ymm6, ymm6, ymm8
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	vpaddd ymm3, ymm3, ymm6
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	vpshufd ymm7, ymm3, 80
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+380]
	vpsrld ymm6, ymm7, 10
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	vpsrlq ymm7, ymm7, 17
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	vpsrlq ymm7, ymm7, 2
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	vpxor ymm6, ymm6, ymm7
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	vpshufb ymm6, ymm6, ymm9
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	vpaddd ymm3, ymm3, ymm6
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	lea r15, [rip+vgp_k4x2]
	vpaddd ymm4, ymm3, YMMWORD PTR [r15+rsi*2+224]
	vmovdqu XMMWORD PTR [rcx+rsi*1+112], xmm4
	vextracti128 xmm4, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+368], xmm4
	add rsi, 64
	cmp rsi, 256
	jne .Lvgp_f_23
	add eax, DWORD PTR [rdi]
	add ebx, DWORD PTR [rdi+4]
	add edx, DWORD PTR [rdi+8]
	add r8d, DWORD PTR [rdi+12]
	add r9d, DWORD PTR [rdi+16]
	add r10d, DWORD PTR [rdi+20]
	add r11d, DWORD PTR [rdi+24]
	add r12d, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+4], ebx
	mov DWORD PTR [rdi+8], edx
	mov DWORD PTR [rdi+12], r8d
	mov DWORD PTR [rdi+16], r9d
	mov DWORD PTR [rdi+20], r10d
	mov DWORD PTR [rdi+24], r11d
	mov DWORD PTR [rdi+28], r12d
	mov rsi, QWORD PTR [rcx+504]
	mov r15, QWORD PTR [rcx+520]
	cmp r15, 1
	je .Lvgp_f_24
	mov r13d, ebx
	xor r13d, edx
	mov QWORD PTR [rcx+504], rsi
	xor esi, esi
.Lvgp_f_26:
	add r12d, DWORD PTR [rcx+rsi*1]
	andn r15d, r9d, r11d
	add r12d, r15d
	mov r14d, r9d
	and r14d, r10d
	add r12d, r14d
	rorx r14d, r9d, 6
	rorx r15d, r9d, 11
	xor r14d, r15d
	rorx r15d, r9d, 25
	xor r14d, r15d
	add r12d, r14d
	add r8d, r12d
	rorx r14d, eax, 2
	rorx r15d, eax, 13
	xor r14d, r15d
	rorx r15d, eax, 22
	xor r14d, r15d
	add r12d, r14d
	mov r14d, eax
	xor r14d, ebx
	and r13d, r14d
	xor r13d, ebx
	add r12d, r13d
	add r11d, DWORD PTR [rcx+rsi*1+4]
	andn r15d, r8d, r10d
	add r11d, r15d
	mov r13d, r8d
	and r13d, r9d
	add r11d, r13d
	rorx r13d, r8d, 6
	rorx r15d, r8d, 11
	xor r13d, r15d
	rorx r15d, r8d, 25
	xor r13d, r15d
	add r11d, r13d
	add edx, r11d
	rorx r13d, r12d, 2
	rorx r15d, r12d, 13
	xor r13d, r15d
	rorx r15d, r12d, 22
	xor r13d, r15d
	add r11d, r13d
	mov r13d, r12d
	xor r13d, eax
	and r14d, r13d
	xor r14d, eax
	add r11d, r14d
	add r10d, DWORD PTR [rcx+rsi*1+8]
	andn r15d, edx, r9d
	add r10d, r15d
	mov r14d, edx
	and r14d, r8d
	add r10d, r14d
	rorx r14d, edx, 6
	rorx r15d, edx, 11
	xor r14d, r15d
	rorx r15d, edx, 25
	xor r14d, r15d
	add r10d, r14d
	add ebx, r10d
	rorx r14d, r11d, 2
	rorx r15d, r11d, 13
	xor r14d, r15d
	rorx r15d, r11d, 22
	xor r14d, r15d
	add r10d, r14d
	mov r14d, r11d
	xor r14d, r12d
	and r13d, r14d
	xor r13d, r12d
	add r10d, r13d
	add r9d, DWORD PTR [rcx+rsi*1+12]
	andn r15d, ebx, r8d
	add r9d, r15d
	mov r13d, ebx
	and r13d, edx
	add r9d, r13d
	rorx r13d, ebx, 6
	rorx r15d, ebx, 11
	xor r13d, r15d
	rorx r15d, ebx, 25
	xor r13d, r15d
	add r9d, r13d
	add eax, r9d
	rorx r13d, r10d, 2
	rorx r15d, r10d, 13
	xor r13d, r15d
	rorx r15d, r10d, 22
	xor r13d, r15d
	add r9d, r13d
	mov r13d, r10d
	xor r13d, r11d
	and r14d, r13d
	xor r14d, r11d
	add r9d, r14d
	add r8d, DWORD PTR [rcx+rsi*1+16]
	andn r15d, eax, edx
	add r8d, r15d
	mov r14d, eax
	and r14d, ebx
	add r8d, r14d
	rorx r14d, eax, 6
	rorx r15d, eax, 11
	xor r14d, r15d
	rorx r15d, eax, 25
	xor r14d, r15d
	add r8d, r14d
	add r12d, r8d
	rorx r14d, r9d, 2
	rorx r15d, r9d, 13
	xor r14d, r15d
	rorx r15d, r9d, 22
	xor r14d, r15d
	add r8d, r14d
	mov r14d, r9d
	xor r14d, r10d
	and r13d, r14d
	xor r13d, r10d
	add r8d, r13d
	add edx, DWORD PTR [rcx+rsi*1+20]
	andn r15d, r12d, ebx
	add edx, r15d
	mov r13d, r12d
	and r13d, eax
	add edx, r13d
	rorx r13d, r12d, 6
	rorx r15d, r12d, 11
	xor r13d, r15d
	rorx r15d, r12d, 25
	xor r13d, r15d
	add edx, r13d
	add r11d, edx
	rorx r13d, r8d, 2
	rorx r15d, r8d, 13
	xor r13d, r15d
	rorx r15d, r8d, 22
	xor r13d, r15d
	add edx, r13d
	mov r13d, r8d
	xor r13d, r9d
	and r14d, r13d
	xor r14d, r9d
	add edx, r14d
	add ebx, DWORD PTR [rcx+rsi*1+24]
	andn r15d, r11d, eax
	add ebx, r15d
	mov r14d, r11d
	and r14d, r12d
	add ebx, r14d
	rorx r14d, r11d, 6
	rorx r15d, r11d, 11
	xor r14d, r15d
	rorx r15d, r11d, 25
	xor r14d, r15d
	add ebx, r14d
	add r10d, ebx
	rorx r14d, edx, 2
	rorx r15d, edx, 13
	xor r14d, r15d
	rorx r15d, edx, 22
	xor r14d, r15d
	add ebx, r14d
	mov r14d, edx
	xor r14d, r8d
	and r13d, r14d
	xor r13d, r8d
	add ebx, r13d
	add eax, DWORD PTR [rcx+rsi*1+28]
	andn r15d, r10d, r12d
	add eax, r15d
	mov r13d, r10d
	and r13d, r11d
	add eax, r13d
	rorx r13d, r10d, 6
	rorx r15d, r10d, 11
	xor r13d, r15d
	rorx r15d, r10d, 25
	xor r13d, r15d
	add eax, r13d
	add r9d, eax
	rorx r13d, ebx, 2
	rorx r15d, ebx, 13
	xor r13d, r15d
	rorx r15d, ebx, 22
	xor r13d, r15d
	add eax, r13d
	mov r13d, ebx
	xor r13d, edx
	and r14d, r13d
	xor r14d, edx
	add eax, r14d
	add rsi, 32
	cmp rsi, 256
	jne .Lvgp_f_26
	add eax, DWORD PTR [rdi]
	add ebx, DWORD PTR [rdi+4]
	add edx, DWORD PTR [rdi+8]
	add r8d, DWORD PTR [rdi+12]
	add r9d, DWORD PTR [rdi+16]
	add r10d, DWORD PTR [rdi+20]
	add r11d, DWORD PTR [rdi+24]
	add r12d, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+4], ebx
	mov DWORD PTR [rdi+8], edx
	mov DWORD PTR [rdi+12], r8d
	mov DWORD PTR [rdi+16], r9d
	mov DWORD PTR [rdi+20], r10d
	mov DWORD PTR [rdi+24], r11d
	mov DWORD PTR [rdi+28], r12d
	mov rsi, QWORD PTR [rcx+504]
	add rsi, 128
	mov rdx, QWORD PTR [rcx+520]
	sub rdx, 2
	mov QWORD PTR [rcx+520], rdx
	jmp .Lvgp_f_25
.Lvgp_f_24:
	add rsi, 64
	mov rdx, QWORD PTR [rcx+520]
	sub rdx, 1
	mov QWORD PTR [rcx+520], rdx
.Lvgp_f_25:
	jne .Lvgp_f_21
.Lvgp_f_20:
	mov rbx, QWORD PTR [rcx+512]
	mov r12, QWORD PTR [rcx+528]
	mov r13, QWORD PTR [rcx+536]
	mov r14, QWORD PTR [rcx+544]
	mov r15, QWORD PTR [rcx+552]
	vzeroupper
	ret
	.p2align 6
.p2align 6
vgp_k4x2:
.long 1116352408,1899447441,3049323471,3921009573,1116352408,1899447441,3049323471,3921009573
.long 961987163,1508970993,2453635748,2870763221,961987163,1508970993,2453635748,2870763221
.long 3624381080,310598401,607225278,1426881987,3624381080,310598401,607225278,1426881987
.long 1925078388,2162078206,2614888103,3248222580,1925078388,2162078206,2614888103,3248222580
.long 3835390401,4022224774,264347078,604807628,3835390401,4022224774,264347078,604807628
.long 770255983,1249150122,1555081692,1996064986,770255983,1249150122,1555081692,1996064986
.long 2554220882,2821834349,2952996808,3210313671,2554220882,2821834349,2952996808,3210313671
.long 3336571891,3584528711,113926993,338241895,3336571891,3584528711,113926993,338241895
.long 666307205,773529912,1294757372,1396182291,666307205,773529912,1294757372,1396182291
.long 1695183700,1986661051,2177026350,2456956037,1695183700,1986661051,2177026350,2456956037
.long 2730485921,2820302411,3259730800,3345764771,2730485921,2820302411,3259730800,3345764771
.long 3516065817,3600352804,4094571909,275423344,3516065817,3600352804,4094571909,275423344
.long 430227734,506948616,659060556,883997877,430227734,506948616,659060556,883997877
.long 958139571,1322822218,1537002063,1747873779,958139571,1322822218,1537002063,1747873779
.long 1955562222,2024104815,2227730452,2361852424,1955562222,2024104815,2227730452,2361852424
.long 2428436474,2756734187,3204031479,3329325298,2428436474,2756734187,3204031479,3329325298
.long 0,0,0,0,0,0,0,0
.long 0,0,0,0,0,0,0,0
.long 0,0,0,0,0,0,0,0
.long 0,0,0,0,0,0,0,0
.text
