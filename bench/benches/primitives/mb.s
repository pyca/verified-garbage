.text
.globl vg_mldsa_add_windows
.p2align 4
vg_mldsa_add_windows:
	movq xmm14, r9
	pshufd xmm14, xmm14, 0
	mov eax, 8380417
	movq xmm15, rax
	pshufd xmm15, xmm15, 0
	mov eax, 16711935
	movq xmm12, rax
	pshufd xmm12, xmm12, 0
	mov r9d, 4
20:
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	mov r10, rcx
21:
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	mov r11, r8
	cmp r10, r8
	jb 22f
	jmp 23f
22:
	mov r11, r10
23:
	sub r10, r11
24:
	mov eax, DWORD PTR [rsi]
	add rsi, 4
	add rax, rdx
	movdqu xmm13, XMMWORD PTR [rax]
	paddw xmm0, xmm13
	movdqu xmm13, XMMWORD PTR [rax+16]
	paddw xmm1, xmm13
	movdqu xmm13, XMMWORD PTR [rax+32]
	paddw xmm2, xmm13
	movdqu xmm13, XMMWORD PTR [rax+48]
	paddw xmm3, xmm13
	sub r11, 1
	jne 24b
	movdqa xmm13, xmm0
	pand xmm13, xmm12
	paddw xmm4, xmm13
	psrlw xmm0, 8
	paddw xmm8, xmm0
	movdqa xmm13, xmm1
	pand xmm13, xmm12
	paddw xmm5, xmm13
	psrlw xmm1, 8
	paddw xmm9, xmm1
	movdqa xmm13, xmm2
	pand xmm13, xmm12
	paddw xmm6, xmm13
	psrlw xmm2, 8
	paddw xmm10, xmm2
	movdqa xmm13, xmm3
	pand xmm13, xmm12
	paddw xmm7, xmm13
	psrlw xmm3, 8
	paddw xmm11, xmm3
	test r10, r10
	jne 21b
	movdqa xmm0, xmm4
	punpcklwd xmm0, xmm8
	punpckhwd xmm4, xmm8
	pxor xmm8, xmm8
	movdqa xmm1, xmm0
	punpcklwd xmm0, xmm8
	punpckhwd xmm1, xmm8
	movdqa xmm2, xmm4
	punpcklwd xmm2, xmm8
	punpckhwd xmm4, xmm8
	movdqu xmm13, XMMWORD PTR [rdi]
	paddd xmm0, xmm13
	psubd xmm0, xmm14
	movdqa xmm13, xmm0
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm0, xmm13
	psubd xmm0, xmm15
	movdqa xmm13, xmm0
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm0, xmm13
	movdqu XMMWORD PTR [rdi], xmm0
	movdqu xmm13, XMMWORD PTR [rdi+16]
	paddd xmm1, xmm13
	psubd xmm1, xmm14
	movdqa xmm13, xmm1
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm1, xmm13
	psubd xmm1, xmm15
	movdqa xmm13, xmm1
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm1, xmm13
	movdqu XMMWORD PTR [rdi+16], xmm1
	movdqu xmm13, XMMWORD PTR [rdi+32]
	paddd xmm2, xmm13
	psubd xmm2, xmm14
	movdqa xmm13, xmm2
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm2, xmm13
	psubd xmm2, xmm15
	movdqa xmm13, xmm2
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm2, xmm13
	movdqu XMMWORD PTR [rdi+32], xmm2
	movdqu xmm13, XMMWORD PTR [rdi+48]
	paddd xmm4, xmm13
	psubd xmm4, xmm14
	movdqa xmm13, xmm4
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm4, xmm13
	psubd xmm4, xmm15
	movdqa xmm13, xmm4
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm4, xmm13
	movdqu XMMWORD PTR [rdi+48], xmm4
	movdqa xmm0, xmm5
	punpcklwd xmm0, xmm9
	punpckhwd xmm5, xmm9
	pxor xmm9, xmm9
	movdqa xmm1, xmm0
	punpcklwd xmm0, xmm9
	punpckhwd xmm1, xmm9
	movdqa xmm2, xmm5
	punpcklwd xmm2, xmm9
	punpckhwd xmm5, xmm9
	movdqu xmm13, XMMWORD PTR [rdi+64]
	paddd xmm0, xmm13
	psubd xmm0, xmm14
	movdqa xmm13, xmm0
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm0, xmm13
	psubd xmm0, xmm15
	movdqa xmm13, xmm0
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm0, xmm13
	movdqu XMMWORD PTR [rdi+64], xmm0
	movdqu xmm13, XMMWORD PTR [rdi+80]
	paddd xmm1, xmm13
	psubd xmm1, xmm14
	movdqa xmm13, xmm1
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm1, xmm13
	psubd xmm1, xmm15
	movdqa xmm13, xmm1
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm1, xmm13
	movdqu XMMWORD PTR [rdi+80], xmm1
	movdqu xmm13, XMMWORD PTR [rdi+96]
	paddd xmm2, xmm13
	psubd xmm2, xmm14
	movdqa xmm13, xmm2
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm2, xmm13
	psubd xmm2, xmm15
	movdqa xmm13, xmm2
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm2, xmm13
	movdqu XMMWORD PTR [rdi+96], xmm2
	movdqu xmm13, XMMWORD PTR [rdi+112]
	paddd xmm5, xmm13
	psubd xmm5, xmm14
	movdqa xmm13, xmm5
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm5, xmm13
	psubd xmm5, xmm15
	movdqa xmm13, xmm5
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm5, xmm13
	movdqu XMMWORD PTR [rdi+112], xmm5
	movdqa xmm0, xmm6
	punpcklwd xmm0, xmm10
	punpckhwd xmm6, xmm10
	pxor xmm10, xmm10
	movdqa xmm1, xmm0
	punpcklwd xmm0, xmm10
	punpckhwd xmm1, xmm10
	movdqa xmm2, xmm6
	punpcklwd xmm2, xmm10
	punpckhwd xmm6, xmm10
	movdqu xmm13, XMMWORD PTR [rdi+128]
	paddd xmm0, xmm13
	psubd xmm0, xmm14
	movdqa xmm13, xmm0
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm0, xmm13
	psubd xmm0, xmm15
	movdqa xmm13, xmm0
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm0, xmm13
	movdqu XMMWORD PTR [rdi+128], xmm0
	movdqu xmm13, XMMWORD PTR [rdi+144]
	paddd xmm1, xmm13
	psubd xmm1, xmm14
	movdqa xmm13, xmm1
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm1, xmm13
	psubd xmm1, xmm15
	movdqa xmm13, xmm1
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm1, xmm13
	movdqu XMMWORD PTR [rdi+144], xmm1
	movdqu xmm13, XMMWORD PTR [rdi+160]
	paddd xmm2, xmm13
	psubd xmm2, xmm14
	movdqa xmm13, xmm2
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm2, xmm13
	psubd xmm2, xmm15
	movdqa xmm13, xmm2
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm2, xmm13
	movdqu XMMWORD PTR [rdi+160], xmm2
	movdqu xmm13, XMMWORD PTR [rdi+176]
	paddd xmm6, xmm13
	psubd xmm6, xmm14
	movdqa xmm13, xmm6
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm6, xmm13
	psubd xmm6, xmm15
	movdqa xmm13, xmm6
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm6, xmm13
	movdqu XMMWORD PTR [rdi+176], xmm6
	movdqa xmm0, xmm7
	punpcklwd xmm0, xmm11
	punpckhwd xmm7, xmm11
	pxor xmm11, xmm11
	movdqa xmm1, xmm0
	punpcklwd xmm0, xmm11
	punpckhwd xmm1, xmm11
	movdqa xmm2, xmm7
	punpcklwd xmm2, xmm11
	punpckhwd xmm7, xmm11
	movdqu xmm13, XMMWORD PTR [rdi+192]
	paddd xmm0, xmm13
	psubd xmm0, xmm14
	movdqa xmm13, xmm0
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm0, xmm13
	psubd xmm0, xmm15
	movdqa xmm13, xmm0
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm0, xmm13
	movdqu XMMWORD PTR [rdi+192], xmm0
	movdqu xmm13, XMMWORD PTR [rdi+208]
	paddd xmm1, xmm13
	psubd xmm1, xmm14
	movdqa xmm13, xmm1
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm1, xmm13
	psubd xmm1, xmm15
	movdqa xmm13, xmm1
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm1, xmm13
	movdqu XMMWORD PTR [rdi+208], xmm1
	movdqu xmm13, XMMWORD PTR [rdi+224]
	paddd xmm2, xmm13
	psubd xmm2, xmm14
	movdqa xmm13, xmm2
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm2, xmm13
	psubd xmm2, xmm15
	movdqa xmm13, xmm2
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm2, xmm13
	movdqu XMMWORD PTR [rdi+224], xmm2
	movdqu xmm13, XMMWORD PTR [rdi+240]
	paddd xmm7, xmm13
	psubd xmm7, xmm14
	movdqa xmm13, xmm7
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm7, xmm13
	psubd xmm7, xmm15
	movdqa xmm13, xmm7
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm7, xmm13
	movdqu XMMWORD PTR [rdi+240], xmm7
	mov rax, rcx
	shl rax, 2
	sub rsi, rax
	add rdx, 64
	add rdi, 256
	sub r9, 1
	jne 20b
	ret
	.p2align 6

.globl vg_mldsa_add_windows_avx2
.p2align 4
vg_mldsa_add_windows_avx2:
	vmovq xmm14, r9
	vpbroadcastd ymm14, xmm14
	mov eax, 8380417
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	mov eax, 16711935
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	mov r9d, 2
20:
	vpxor ymm4, ymm4, ymm4
	vpxor ymm5, ymm5, ymm5
	vpxor ymm6, ymm6, ymm6
	vpxor ymm7, ymm7, ymm7
	vpxor ymm8, ymm8, ymm8
	vpxor ymm9, ymm9, ymm9
	vpxor ymm10, ymm10, ymm10
	vpxor ymm11, ymm11, ymm11
	mov r10, rcx
21:
	vpxor ymm0, ymm0, ymm0
	vpxor ymm1, ymm1, ymm1
	vpxor ymm2, ymm2, ymm2
	vpxor ymm3, ymm3, ymm3
	mov r11, r8
	cmp r10, r8
	jb 22f
	jmp 23f
22:
	mov r11, r10
23:
	sub r10, r11
24:
	mov eax, DWORD PTR [rsi]
	add rsi, 4
	add rax, rdx
	vpaddw ymm0, ymm0, YMMWORD PTR [rax]
	vpaddw ymm1, ymm1, YMMWORD PTR [rax+32]
	vpaddw ymm2, ymm2, YMMWORD PTR [rax+64]
	vpaddw ymm3, ymm3, YMMWORD PTR [rax+96]
	sub r11, 1
	jne 24b
	vpand ymm13, ymm0, ymm12
	vpaddw ymm4, ymm4, ymm13
	vpsrlw ymm0, ymm0, 8
	vpaddw ymm8, ymm8, ymm0
	vpand ymm13, ymm1, ymm12
	vpaddw ymm5, ymm5, ymm13
	vpsrlw ymm1, ymm1, 8
	vpaddw ymm9, ymm9, ymm1
	vpand ymm13, ymm2, ymm12
	vpaddw ymm6, ymm6, ymm13
	vpsrlw ymm2, ymm2, 8
	vpaddw ymm10, ymm10, ymm2
	vpand ymm13, ymm3, ymm12
	vpaddw ymm7, ymm7, ymm13
	vpsrlw ymm3, ymm3, 8
	vpaddw ymm11, ymm11, ymm3
	test r10, r10
	jne 21b
	vpunpcklwd ymm0, ymm4, ymm8
	vpunpckhwd ymm4, ymm4, ymm8
	vpxor ymm8, ymm8, ymm8
	vmovdqa ymm1, ymm0
	vpunpcklwd ymm0, ymm0, ymm8
	vpunpckhwd ymm1, ymm1, ymm8
	vpunpcklwd ymm2, ymm4, ymm8
	vpunpckhwd ymm4, ymm4, ymm8
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vperm2i128 ymm1, ymm2, ymm4, 32
	vperm2i128 ymm2, ymm2, ymm4, 49
	vpaddd ymm3, ymm3, YMMWORD PTR [rdi]
	vpsubd ymm3, ymm3, ymm14
	vpaddd ymm13, ymm3, ymm15
	vpminud ymm3, ymm3, ymm13
	vpsubd ymm13, ymm3, ymm15
	vpminud ymm3, ymm3, ymm13
	vmovdqu YMMWORD PTR [rdi], ymm3
	vpaddd ymm1, ymm1, YMMWORD PTR [rdi+32]
	vpsubd ymm1, ymm1, ymm14
	vpaddd ymm13, ymm1, ymm15
	vpminud ymm1, ymm1, ymm13
	vpsubd ymm13, ymm1, ymm15
	vpminud ymm1, ymm1, ymm13
	vmovdqu YMMWORD PTR [rdi+32], ymm1
	vpaddd ymm0, ymm0, YMMWORD PTR [rdi+64]
	vpsubd ymm0, ymm0, ymm14
	vpaddd ymm13, ymm0, ymm15
	vpminud ymm0, ymm0, ymm13
	vpsubd ymm13, ymm0, ymm15
	vpminud ymm0, ymm0, ymm13
	vmovdqu YMMWORD PTR [rdi+64], ymm0
	vpaddd ymm2, ymm2, YMMWORD PTR [rdi+96]
	vpsubd ymm2, ymm2, ymm14
	vpaddd ymm13, ymm2, ymm15
	vpminud ymm2, ymm2, ymm13
	vpsubd ymm13, ymm2, ymm15
	vpminud ymm2, ymm2, ymm13
	vmovdqu YMMWORD PTR [rdi+96], ymm2
	vpunpcklwd ymm0, ymm5, ymm9
	vpunpckhwd ymm5, ymm5, ymm9
	vpxor ymm9, ymm9, ymm9
	vmovdqa ymm1, ymm0
	vpunpcklwd ymm0, ymm0, ymm9
	vpunpckhwd ymm1, ymm1, ymm9
	vpunpcklwd ymm2, ymm5, ymm9
	vpunpckhwd ymm5, ymm5, ymm9
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vperm2i128 ymm1, ymm2, ymm5, 32
	vperm2i128 ymm2, ymm2, ymm5, 49
	vpaddd ymm3, ymm3, YMMWORD PTR [rdi+128]
	vpsubd ymm3, ymm3, ymm14
	vpaddd ymm13, ymm3, ymm15
	vpminud ymm3, ymm3, ymm13
	vpsubd ymm13, ymm3, ymm15
	vpminud ymm3, ymm3, ymm13
	vmovdqu YMMWORD PTR [rdi+128], ymm3
	vpaddd ymm1, ymm1, YMMWORD PTR [rdi+160]
	vpsubd ymm1, ymm1, ymm14
	vpaddd ymm13, ymm1, ymm15
	vpminud ymm1, ymm1, ymm13
	vpsubd ymm13, ymm1, ymm15
	vpminud ymm1, ymm1, ymm13
	vmovdqu YMMWORD PTR [rdi+160], ymm1
	vpaddd ymm0, ymm0, YMMWORD PTR [rdi+192]
	vpsubd ymm0, ymm0, ymm14
	vpaddd ymm13, ymm0, ymm15
	vpminud ymm0, ymm0, ymm13
	vpsubd ymm13, ymm0, ymm15
	vpminud ymm0, ymm0, ymm13
	vmovdqu YMMWORD PTR [rdi+192], ymm0
	vpaddd ymm2, ymm2, YMMWORD PTR [rdi+224]
	vpsubd ymm2, ymm2, ymm14
	vpaddd ymm13, ymm2, ymm15
	vpminud ymm2, ymm2, ymm13
	vpsubd ymm13, ymm2, ymm15
	vpminud ymm2, ymm2, ymm13
	vmovdqu YMMWORD PTR [rdi+224], ymm2
	vpunpcklwd ymm0, ymm6, ymm10
	vpunpckhwd ymm6, ymm6, ymm10
	vpxor ymm10, ymm10, ymm10
	vmovdqa ymm1, ymm0
	vpunpcklwd ymm0, ymm0, ymm10
	vpunpckhwd ymm1, ymm1, ymm10
	vpunpcklwd ymm2, ymm6, ymm10
	vpunpckhwd ymm6, ymm6, ymm10
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vperm2i128 ymm1, ymm2, ymm6, 32
	vperm2i128 ymm2, ymm2, ymm6, 49
	vpaddd ymm3, ymm3, YMMWORD PTR [rdi+256]
	vpsubd ymm3, ymm3, ymm14
	vpaddd ymm13, ymm3, ymm15
	vpminud ymm3, ymm3, ymm13
	vpsubd ymm13, ymm3, ymm15
	vpminud ymm3, ymm3, ymm13
	vmovdqu YMMWORD PTR [rdi+256], ymm3
	vpaddd ymm1, ymm1, YMMWORD PTR [rdi+288]
	vpsubd ymm1, ymm1, ymm14
	vpaddd ymm13, ymm1, ymm15
	vpminud ymm1, ymm1, ymm13
	vpsubd ymm13, ymm1, ymm15
	vpminud ymm1, ymm1, ymm13
	vmovdqu YMMWORD PTR [rdi+288], ymm1
	vpaddd ymm0, ymm0, YMMWORD PTR [rdi+320]
	vpsubd ymm0, ymm0, ymm14
	vpaddd ymm13, ymm0, ymm15
	vpminud ymm0, ymm0, ymm13
	vpsubd ymm13, ymm0, ymm15
	vpminud ymm0, ymm0, ymm13
	vmovdqu YMMWORD PTR [rdi+320], ymm0
	vpaddd ymm2, ymm2, YMMWORD PTR [rdi+352]
	vpsubd ymm2, ymm2, ymm14
	vpaddd ymm13, ymm2, ymm15
	vpminud ymm2, ymm2, ymm13
	vpsubd ymm13, ymm2, ymm15
	vpminud ymm2, ymm2, ymm13
	vmovdqu YMMWORD PTR [rdi+352], ymm2
	vpunpcklwd ymm0, ymm7, ymm11
	vpunpckhwd ymm7, ymm7, ymm11
	vpxor ymm11, ymm11, ymm11
	vmovdqa ymm1, ymm0
	vpunpcklwd ymm0, ymm0, ymm11
	vpunpckhwd ymm1, ymm1, ymm11
	vpunpcklwd ymm2, ymm7, ymm11
	vpunpckhwd ymm7, ymm7, ymm11
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vperm2i128 ymm1, ymm2, ymm7, 32
	vperm2i128 ymm2, ymm2, ymm7, 49
	vpaddd ymm3, ymm3, YMMWORD PTR [rdi+384]
	vpsubd ymm3, ymm3, ymm14
	vpaddd ymm13, ymm3, ymm15
	vpminud ymm3, ymm3, ymm13
	vpsubd ymm13, ymm3, ymm15
	vpminud ymm3, ymm3, ymm13
	vmovdqu YMMWORD PTR [rdi+384], ymm3
	vpaddd ymm1, ymm1, YMMWORD PTR [rdi+416]
	vpsubd ymm1, ymm1, ymm14
	vpaddd ymm13, ymm1, ymm15
	vpminud ymm1, ymm1, ymm13
	vpsubd ymm13, ymm1, ymm15
	vpminud ymm1, ymm1, ymm13
	vmovdqu YMMWORD PTR [rdi+416], ymm1
	vpaddd ymm0, ymm0, YMMWORD PTR [rdi+448]
	vpsubd ymm0, ymm0, ymm14
	vpaddd ymm13, ymm0, ymm15
	vpminud ymm0, ymm0, ymm13
	vpsubd ymm13, ymm0, ymm15
	vpminud ymm0, ymm0, ymm13
	vmovdqu YMMWORD PTR [rdi+448], ymm0
	vpaddd ymm2, ymm2, YMMWORD PTR [rdi+480]
	vpsubd ymm2, ymm2, ymm14
	vpaddd ymm13, ymm2, ymm15
	vpminud ymm2, ymm2, ymm13
	vpsubd ymm13, ymm2, ymm15
	vpminud ymm2, ymm2, ymm13
	vmovdqu YMMWORD PTR [rdi+480], ymm2
	mov rax, rcx
	shl rax, 2
	sub rsi, rax
	add rdx, 128
	add rdi, 512
	sub r9, 1
	jne 20b
	vzeroupper
	ret
	.p2align 6

.globl vg_mldsa_add_windows_avx512
.p2align 4
vg_mldsa_add_windows_avx512:
	lea rax, [rip + VG_MLDSA_ADD_WINDOWS_AVX512]
	vmovdqu32 zmm12, ZMMWORD PTR [rax]
	vmovdqu32 zmm14, ZMMWORD PTR [rax+64]
	vpxord zmm4, zmm4, zmm4
	vpxord zmm5, zmm5, zmm5
	vpxord zmm6, zmm6, zmm6
	vpxord zmm7, zmm7, zmm7
	vpxord zmm8, zmm8, zmm8
	vpxord zmm9, zmm9, zmm9
	vpxord zmm10, zmm10, zmm10
	vpxord zmm11, zmm11, zmm11
	mov r10, rcx
20:
	vpxord zmm0, zmm0, zmm0
	vpxord zmm1, zmm1, zmm1
	vpxord zmm2, zmm2, zmm2
	vpxord zmm3, zmm3, zmm3
	mov r11, r8
	cmp r10, r8
	jb 21f
	jmp 22f
21:
	mov r11, r10
22:
	sub r10, r11
23:
	mov eax, DWORD PTR [rsi]
	add rsi, 4
	add rax, rdx
	vmovdqu32 zmm13, ZMMWORD PTR [rax]
	vpaddw zmm0, zmm0, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+64]
	vpaddw zmm1, zmm1, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+128]
	vpaddw zmm2, zmm2, zmm13
	vmovdqu32 zmm13, ZMMWORD PTR [rax+192]
	vpaddw zmm3, zmm3, zmm13
	sub r11, 1
	jne 23b
	vpandq zmm13, zmm0, zmm12
	vpaddw zmm4, zmm4, zmm13
	vpshufb zmm0, zmm0, zmm14
	vpaddw zmm8, zmm8, zmm0
	vpandq zmm13, zmm1, zmm12
	vpaddw zmm5, zmm5, zmm13
	vpshufb zmm1, zmm1, zmm14
	vpaddw zmm9, zmm9, zmm1
	vpandq zmm13, zmm2, zmm12
	vpaddw zmm6, zmm6, zmm13
	vpshufb zmm2, zmm2, zmm14
	vpaddw zmm10, zmm10, zmm2
	vpandq zmm13, zmm3, zmm12
	vpaddw zmm7, zmm7, zmm13
	vpshufb zmm3, zmm3, zmm14
	vpaddw zmm11, zmm11, zmm3
	test r10, r10
	jne 20b
	lea rax, [rip + VG_MLDSA_ADD_WINDOWS_AVX512]
	vmovdqu32 zmm12, ZMMWORD PTR [rax+128]
	vmovdqu32 zmm14, ZMMWORD PTR [rax+192]
	vmovdqu32 zmm15, ZMMWORD PTR [rax+256]
	vmovq xmm13, r9
	vpbroadcastq zmm13, xmm13
	vpshufd zmm13, zmm13, 0
	vpshufb zmm0, zmm4, zmm12
	vpshufb zmm1, zmm4, zmm14
	vpshufb zmm2, zmm8, zmm12
	vpshufb zmm3, zmm8, zmm14
	vpunpckldq zmm4, zmm0, zmm2
	vpunpckhdq zmm8, zmm0, zmm2
	vpunpckldq zmm0, zmm1, zmm3
	vpunpckhdq zmm1, zmm1, zmm3
	vshufi32x4 zmm2, zmm4, zmm8, 68
	vshufi32x4 zmm4, zmm4, zmm8, 238
	vshufi32x4 zmm3, zmm0, zmm1, 68
	vshufi32x4 zmm0, zmm0, zmm1, 238
	vshufi32x4 zmm1, zmm2, zmm3, 136
	vshufi32x4 zmm2, zmm2, zmm3, 221
	vshufi32x4 zmm3, zmm4, zmm0, 136
	vshufi32x4 zmm4, zmm4, zmm0, 221
	vmovdqu32 zmm8, ZMMWORD PTR [rdi]
	vpaddd zmm1, zmm1, zmm8
	vpsubd zmm1, zmm1, zmm13
	vpaddd zmm8, zmm1, zmm15
	vpminud zmm1, zmm1, zmm8
	vpsubd zmm8, zmm1, zmm15
	vpminud zmm1, zmm1, zmm8
	vmovdqu32 ZMMWORD PTR [rdi], zmm1
	vmovdqu32 zmm8, ZMMWORD PTR [rdi+64]
	vpaddd zmm2, zmm2, zmm8
	vpsubd zmm2, zmm2, zmm13
	vpaddd zmm8, zmm2, zmm15
	vpminud zmm2, zmm2, zmm8
	vpsubd zmm8, zmm2, zmm15
	vpminud zmm2, zmm2, zmm8
	vmovdqu32 ZMMWORD PTR [rdi+64], zmm2
	vmovdqu32 zmm8, ZMMWORD PTR [rdi+128]
	vpaddd zmm3, zmm3, zmm8
	vpsubd zmm3, zmm3, zmm13
	vpaddd zmm8, zmm3, zmm15
	vpminud zmm3, zmm3, zmm8
	vpsubd zmm8, zmm3, zmm15
	vpminud zmm3, zmm3, zmm8
	vmovdqu32 ZMMWORD PTR [rdi+128], zmm3
	vmovdqu32 zmm8, ZMMWORD PTR [rdi+192]
	vpaddd zmm4, zmm4, zmm8
	vpsubd zmm4, zmm4, zmm13
	vpaddd zmm8, zmm4, zmm15
	vpminud zmm4, zmm4, zmm8
	vpsubd zmm8, zmm4, zmm15
	vpminud zmm4, zmm4, zmm8
	vmovdqu32 ZMMWORD PTR [rdi+192], zmm4
	vpshufb zmm0, zmm5, zmm12
	vpshufb zmm1, zmm5, zmm14
	vpshufb zmm2, zmm9, zmm12
	vpshufb zmm3, zmm9, zmm14
	vpunpckldq zmm5, zmm0, zmm2
	vpunpckhdq zmm9, zmm0, zmm2
	vpunpckldq zmm0, zmm1, zmm3
	vpunpckhdq zmm1, zmm1, zmm3
	vshufi32x4 zmm2, zmm5, zmm9, 68
	vshufi32x4 zmm5, zmm5, zmm9, 238
	vshufi32x4 zmm3, zmm0, zmm1, 68
	vshufi32x4 zmm0, zmm0, zmm1, 238
	vshufi32x4 zmm1, zmm2, zmm3, 136
	vshufi32x4 zmm2, zmm2, zmm3, 221
	vshufi32x4 zmm3, zmm5, zmm0, 136
	vshufi32x4 zmm5, zmm5, zmm0, 221
	vmovdqu32 zmm9, ZMMWORD PTR [rdi+256]
	vpaddd zmm1, zmm1, zmm9
	vpsubd zmm1, zmm1, zmm13
	vpaddd zmm9, zmm1, zmm15
	vpminud zmm1, zmm1, zmm9
	vpsubd zmm9, zmm1, zmm15
	vpminud zmm1, zmm1, zmm9
	vmovdqu32 ZMMWORD PTR [rdi+256], zmm1
	vmovdqu32 zmm9, ZMMWORD PTR [rdi+320]
	vpaddd zmm2, zmm2, zmm9
	vpsubd zmm2, zmm2, zmm13
	vpaddd zmm9, zmm2, zmm15
	vpminud zmm2, zmm2, zmm9
	vpsubd zmm9, zmm2, zmm15
	vpminud zmm2, zmm2, zmm9
	vmovdqu32 ZMMWORD PTR [rdi+320], zmm2
	vmovdqu32 zmm9, ZMMWORD PTR [rdi+384]
	vpaddd zmm3, zmm3, zmm9
	vpsubd zmm3, zmm3, zmm13
	vpaddd zmm9, zmm3, zmm15
	vpminud zmm3, zmm3, zmm9
	vpsubd zmm9, zmm3, zmm15
	vpminud zmm3, zmm3, zmm9
	vmovdqu32 ZMMWORD PTR [rdi+384], zmm3
	vmovdqu32 zmm9, ZMMWORD PTR [rdi+448]
	vpaddd zmm5, zmm5, zmm9
	vpsubd zmm5, zmm5, zmm13
	vpaddd zmm9, zmm5, zmm15
	vpminud zmm5, zmm5, zmm9
	vpsubd zmm9, zmm5, zmm15
	vpminud zmm5, zmm5, zmm9
	vmovdqu32 ZMMWORD PTR [rdi+448], zmm5
	vpshufb zmm0, zmm6, zmm12
	vpshufb zmm1, zmm6, zmm14
	vpshufb zmm2, zmm10, zmm12
	vpshufb zmm3, zmm10, zmm14
	vpunpckldq zmm6, zmm0, zmm2
	vpunpckhdq zmm10, zmm0, zmm2
	vpunpckldq zmm0, zmm1, zmm3
	vpunpckhdq zmm1, zmm1, zmm3
	vshufi32x4 zmm2, zmm6, zmm10, 68
	vshufi32x4 zmm6, zmm6, zmm10, 238
	vshufi32x4 zmm3, zmm0, zmm1, 68
	vshufi32x4 zmm0, zmm0, zmm1, 238
	vshufi32x4 zmm1, zmm2, zmm3, 136
	vshufi32x4 zmm2, zmm2, zmm3, 221
	vshufi32x4 zmm3, zmm6, zmm0, 136
	vshufi32x4 zmm6, zmm6, zmm0, 221
	vmovdqu32 zmm10, ZMMWORD PTR [rdi+512]
	vpaddd zmm1, zmm1, zmm10
	vpsubd zmm1, zmm1, zmm13
	vpaddd zmm10, zmm1, zmm15
	vpminud zmm1, zmm1, zmm10
	vpsubd zmm10, zmm1, zmm15
	vpminud zmm1, zmm1, zmm10
	vmovdqu32 ZMMWORD PTR [rdi+512], zmm1
	vmovdqu32 zmm10, ZMMWORD PTR [rdi+576]
	vpaddd zmm2, zmm2, zmm10
	vpsubd zmm2, zmm2, zmm13
	vpaddd zmm10, zmm2, zmm15
	vpminud zmm2, zmm2, zmm10
	vpsubd zmm10, zmm2, zmm15
	vpminud zmm2, zmm2, zmm10
	vmovdqu32 ZMMWORD PTR [rdi+576], zmm2
	vmovdqu32 zmm10, ZMMWORD PTR [rdi+640]
	vpaddd zmm3, zmm3, zmm10
	vpsubd zmm3, zmm3, zmm13
	vpaddd zmm10, zmm3, zmm15
	vpminud zmm3, zmm3, zmm10
	vpsubd zmm10, zmm3, zmm15
	vpminud zmm3, zmm3, zmm10
	vmovdqu32 ZMMWORD PTR [rdi+640], zmm3
	vmovdqu32 zmm10, ZMMWORD PTR [rdi+704]
	vpaddd zmm6, zmm6, zmm10
	vpsubd zmm6, zmm6, zmm13
	vpaddd zmm10, zmm6, zmm15
	vpminud zmm6, zmm6, zmm10
	vpsubd zmm10, zmm6, zmm15
	vpminud zmm6, zmm6, zmm10
	vmovdqu32 ZMMWORD PTR [rdi+704], zmm6
	vpshufb zmm0, zmm7, zmm12
	vpshufb zmm1, zmm7, zmm14
	vpshufb zmm2, zmm11, zmm12
	vpshufb zmm3, zmm11, zmm14
	vpunpckldq zmm7, zmm0, zmm2
	vpunpckhdq zmm11, zmm0, zmm2
	vpunpckldq zmm0, zmm1, zmm3
	vpunpckhdq zmm1, zmm1, zmm3
	vshufi32x4 zmm2, zmm7, zmm11, 68
	vshufi32x4 zmm7, zmm7, zmm11, 238
	vshufi32x4 zmm3, zmm0, zmm1, 68
	vshufi32x4 zmm0, zmm0, zmm1, 238
	vshufi32x4 zmm1, zmm2, zmm3, 136
	vshufi32x4 zmm2, zmm2, zmm3, 221
	vshufi32x4 zmm3, zmm7, zmm0, 136
	vshufi32x4 zmm7, zmm7, zmm0, 221
	vmovdqu32 zmm11, ZMMWORD PTR [rdi+768]
	vpaddd zmm1, zmm1, zmm11
	vpsubd zmm1, zmm1, zmm13
	vpaddd zmm11, zmm1, zmm15
	vpminud zmm1, zmm1, zmm11
	vpsubd zmm11, zmm1, zmm15
	vpminud zmm1, zmm1, zmm11
	vmovdqu32 ZMMWORD PTR [rdi+768], zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [rdi+832]
	vpaddd zmm2, zmm2, zmm11
	vpsubd zmm2, zmm2, zmm13
	vpaddd zmm11, zmm2, zmm15
	vpminud zmm2, zmm2, zmm11
	vpsubd zmm11, zmm2, zmm15
	vpminud zmm2, zmm2, zmm11
	vmovdqu32 ZMMWORD PTR [rdi+832], zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [rdi+896]
	vpaddd zmm3, zmm3, zmm11
	vpsubd zmm3, zmm3, zmm13
	vpaddd zmm11, zmm3, zmm15
	vpminud zmm3, zmm3, zmm11
	vpsubd zmm11, zmm3, zmm15
	vpminud zmm3, zmm3, zmm11
	vmovdqu32 ZMMWORD PTR [rdi+896], zmm3
	vmovdqu32 zmm11, ZMMWORD PTR [rdi+960]
	vpaddd zmm7, zmm7, zmm11
	vpsubd zmm7, zmm7, zmm13
	vpaddd zmm11, zmm7, zmm15
	vpminud zmm7, zmm7, zmm11
	vpsubd zmm11, zmm7, zmm15
	vpminud zmm7, zmm7, zmm11
	vmovdqu32 ZMMWORD PTR [rdi+960], zmm7
	vzeroupper
	ret
	.p2align 6

.section .rodata
.globl VG_MLDSA_ADD_WINDOWS_AVX512
.p2align 6
VG_MLDSA_ADD_WINDOWS_AVX512:
.byte 0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00
.byte 0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00
.byte 0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00
.byte 0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00
.byte 0x01,0x80,0x03,0x80,0x05,0x80,0x07,0x80,0x09,0x80,0x0b,0x80,0x0d,0x80,0x0f,0x80
.byte 0x01,0x80,0x03,0x80,0x05,0x80,0x07,0x80,0x09,0x80,0x0b,0x80,0x0d,0x80,0x0f,0x80
.byte 0x01,0x80,0x03,0x80,0x05,0x80,0x07,0x80,0x09,0x80,0x0b,0x80,0x0d,0x80,0x0f,0x80
.byte 0x01,0x80,0x03,0x80,0x05,0x80,0x07,0x80,0x09,0x80,0x0b,0x80,0x0d,0x80,0x0f,0x80
.byte 0x00,0x01,0x80,0x80,0x02,0x03,0x80,0x80,0x04,0x05,0x80,0x80,0x06,0x07,0x80,0x80
.byte 0x00,0x01,0x80,0x80,0x02,0x03,0x80,0x80,0x04,0x05,0x80,0x80,0x06,0x07,0x80,0x80
.byte 0x00,0x01,0x80,0x80,0x02,0x03,0x80,0x80,0x04,0x05,0x80,0x80,0x06,0x07,0x80,0x80
.byte 0x00,0x01,0x80,0x80,0x02,0x03,0x80,0x80,0x04,0x05,0x80,0x80,0x06,0x07,0x80,0x80
.byte 0x08,0x09,0x80,0x80,0x0a,0x0b,0x80,0x80,0x0c,0x0d,0x80,0x80,0x0e,0x0f,0x80,0x80
.byte 0x08,0x09,0x80,0x80,0x0a,0x0b,0x80,0x80,0x0c,0x0d,0x80,0x80,0x0e,0x0f,0x80,0x80
.byte 0x08,0x09,0x80,0x80,0x0a,0x0b,0x80,0x80,0x0c,0x0d,0x80,0x80,0x0e,0x0f,0x80,0x80
.byte 0x08,0x09,0x80,0x80,0x0a,0x0b,0x80,0x80,0x0c,0x0d,0x80,0x80,0x0e,0x0f,0x80,0x80
.byte 0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00
.byte 0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00
.byte 0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00
.byte 0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00
.text
.section .rodata
.p2align 6
NEWTAB:
.quad 281470681808895
.quad 281470681808895
.quad 281470681808895
.quad 281470681808895
.quad 281470681808895
.quad 281470681808895
.quad 281470681808895
.quad 281470681808895
.quad 68719476736
.quad 73014444033
.quad 77309411330
.quad 81604378627
.quad 85899345924
.quad 90194313221
.quad 94489280518
.quad 98784247815
.quad 103079215112
.quad 107374182409
.quad 111669149706
.quad 115964117003
.quad 120259084300
.quad 124554051597
.quad 128849018894
.quad 133143986191
.quad 281479271677952
.quad 844437815164930
.quad 1407396358651908
.quad 1970354902138886
.quad 2533313445625864
.quad 3096271989112842
.quad 3659230532599820
.quad 4222189076086798
.quad 4785147619573776
.quad 5348106163060754
.quad 5911064706547732
.quad 6474023250034710
.quad 7036981793521688
.quad 7599940337008666
.quad 8162898880495644
.quad 8725857423982622
.quad 2251834173947912
.quad 2251834173947912
.quad 2251834173947912
.quad 2251834173947912
.quad 2251834173947912
.quad 2251834173947912
.quad 2251834173947912
.quad 2251834173947912
.quad 72058693566333184
.quad 72058693566333184
.quad 72058693566333184
.quad 72058693566333184
.quad 72058693566333184
.quad 72058693566333184
.quad 72058693566333184
.quad 72058693566333184
.text
.globl new_sse
.p2align 4
new_sse:
add r8, 16
20:
mov eax, -252645136
movq xmm12, rax
pshufd xmm12, xmm12, 0
pxor xmm4, xmm4
pxor xmm5, xmm5
pxor xmm6, xmm6
pxor xmm7, xmm7
pxor xmm8, xmm8
pxor xmm9, xmm9
pxor xmm10, xmm10
pxor xmm11, xmm11
mov r10, rcx
21:
mov eax, 269488144
movq xmm0, rax
pshufd xmm0, xmm0, 0
movdqa xmm1, xmm0
movdqa xmm2, xmm0
movdqa xmm3, xmm0
mov r11d, 17
cmp r10, 17
jb 22f
jmp 23f
22:
mov r11, r10
23:
sub r10, r11
test r8d, 1
jne 24f
26:
mov eax, DWORD PTR [rsi]
add rsi, 4
add rax, rdx
movdqu xmm13, XMMWORD PTR [rax]
movdqu xmm14, XMMWORD PTR [rax+16]
paddb xmm0, xmm13
psrld xmm13, 4
paddb xmm2, xmm13
paddb xmm1, xmm14
psrld xmm14, 4
paddb xmm3, xmm14
sub r11, 1
jne 26b
jmp 25f
24:
27:
mov eax, DWORD PTR [rsi]
add rsi, 4
add rax, rdx
movdqu xmm13, XMMWORD PTR [rax]
movdqu xmm14, XMMWORD PTR [rax+16]
mov eax, DWORD PTR [rsi]
add rsi, 4
add rax, rdx
movdqu xmm15, XMMWORD PTR [rax]
paddb xmm13, xmm15
movdqu xmm15, XMMWORD PTR [rax+16]
paddb xmm14, xmm15
paddb xmm0, xmm13
psrld xmm13, 4
paddb xmm2, xmm13
paddb xmm1, xmm14
psrld xmm14, 4
paddb xmm3, xmm14
sub r11, 1
jne 27b
25:
movdqa xmm13, xmm0
psrld xmm13, 4
pandn xmm13, xmm12
paddb xmm2, xmm13
movdqa xmm13, xmm2
pslld xmm13, 4
pandn xmm13, xmm12
paddb xmm0, xmm13
paddw xmm4, xmm0
psrlw xmm0, 8
paddw xmm8, xmm0
paddw xmm6, xmm2
psrlw xmm2, 8
paddw xmm10, xmm2
movdqa xmm13, xmm1
psrld xmm13, 4
pandn xmm13, xmm12
paddb xmm3, xmm13
movdqa xmm13, xmm3
pslld xmm13, 4
pandn xmm13, xmm12
paddb xmm1, xmm13
paddw xmm5, xmm1
psrlw xmm1, 8
paddw xmm9, xmm1
paddw xmm7, xmm3
psrlw xmm3, 8
paddw xmm11, xmm3
test r10, r10
jne 21b
mov rax, rcx
shl rax, 2
sub rsi, rax
mov r11, r8
and r11, 1
imul r11, rax
sub rsi, r11
mov r11, r8
shr r11, 1
shl r11, 5
mov eax, 256
sub rax, r11
add rax, rsi
movdqu xmm13, XMMWORD PTR [rax+352]
movdqu xmm14, XMMWORD PTR [rax+608]
movdqa xmm0, xmm8
psllw xmm0, 8
psubw xmm4, xmm0
paddw xmm4, xmm13
paddw xmm8, xmm14
movdqa xmm0, xmm10
psllw xmm0, 8
psubw xmm6, xmm0
paddw xmm6, xmm13
paddw xmm10, xmm14
movdqu xmm13, XMMWORD PTR [rax+368]
movdqu xmm14, XMMWORD PTR [rax+624]
movdqa xmm0, xmm9
psllw xmm0, 8
psubw xmm5, xmm0
paddw xmm5, xmm13
paddw xmm9, xmm14
movdqa xmm0, xmm11
psllw xmm0, 8
psubw xmm7, xmm0
paddw xmm7, xmm13
paddw xmm11, xmm14
mov rax, r9
movq xmm13, rax
pshufd xmm13, xmm13, 0
pxor xmm4, xmm13
pxor xmm8, xmm13
pxor xmm5, xmm13
pxor xmm9, xmm13
pxor xmm6, xmm13
pxor xmm10, xmm13
pxor xmm7, xmm13
pxor xmm11, xmm13
mov rax, r9
and eax, 65535
xor eax, 4096
movq xmm14, rax
pshufd xmm14, xmm14, 0
mov eax, 8380417
movq xmm15, rax
pshufd xmm15, xmm15, 0
movdqa xmm0, xmm4
punpcklwd xmm0, xmm8
punpckhwd xmm4, xmm8
pxor xmm8, xmm8
movdqa xmm1, xmm0
punpcklwd xmm0, xmm8
punpckhwd xmm1, xmm8
movdqa xmm2, xmm4
punpcklwd xmm2, xmm8
punpckhwd xmm4, xmm8
movdqu xmm13, XMMWORD PTR [rdi]
paddd xmm0, xmm13
psubd xmm0, xmm14
movdqa xmm13, xmm0
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm0, xmm13
psubd xmm0, xmm15
movdqa xmm13, xmm0
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm0, xmm13
movdqu XMMWORD PTR [rdi], xmm0
movdqu xmm13, XMMWORD PTR [rdi+16]
paddd xmm1, xmm13
psubd xmm1, xmm14
movdqa xmm13, xmm1
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm1, xmm13
psubd xmm1, xmm15
movdqa xmm13, xmm1
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm1, xmm13
movdqu XMMWORD PTR [rdi+16], xmm1
movdqu xmm13, XMMWORD PTR [rdi+32]
paddd xmm2, xmm13
psubd xmm2, xmm14
movdqa xmm13, xmm2
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm2, xmm13
psubd xmm2, xmm15
movdqa xmm13, xmm2
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm2, xmm13
movdqu XMMWORD PTR [rdi+32], xmm2
movdqu xmm13, XMMWORD PTR [rdi+48]
paddd xmm4, xmm13
psubd xmm4, xmm14
movdqa xmm13, xmm4
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm4, xmm13
psubd xmm4, xmm15
movdqa xmm13, xmm4
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm4, xmm13
movdqu XMMWORD PTR [rdi+48], xmm4
movdqa xmm0, xmm5
punpcklwd xmm0, xmm9
punpckhwd xmm5, xmm9
pxor xmm9, xmm9
movdqa xmm1, xmm0
punpcklwd xmm0, xmm9
punpckhwd xmm1, xmm9
movdqa xmm2, xmm5
punpcklwd xmm2, xmm9
punpckhwd xmm5, xmm9
movdqu xmm13, XMMWORD PTR [rdi+64]
paddd xmm0, xmm13
psubd xmm0, xmm14
movdqa xmm13, xmm0
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm0, xmm13
psubd xmm0, xmm15
movdqa xmm13, xmm0
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm0, xmm13
movdqu XMMWORD PTR [rdi+64], xmm0
movdqu xmm13, XMMWORD PTR [rdi+80]
paddd xmm1, xmm13
psubd xmm1, xmm14
movdqa xmm13, xmm1
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm1, xmm13
psubd xmm1, xmm15
movdqa xmm13, xmm1
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm1, xmm13
movdqu XMMWORD PTR [rdi+80], xmm1
movdqu xmm13, XMMWORD PTR [rdi+96]
paddd xmm2, xmm13
psubd xmm2, xmm14
movdqa xmm13, xmm2
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm2, xmm13
psubd xmm2, xmm15
movdqa xmm13, xmm2
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm2, xmm13
movdqu XMMWORD PTR [rdi+96], xmm2
movdqu xmm13, XMMWORD PTR [rdi+112]
paddd xmm5, xmm13
psubd xmm5, xmm14
movdqa xmm13, xmm5
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm5, xmm13
psubd xmm5, xmm15
movdqa xmm13, xmm5
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm5, xmm13
movdqu XMMWORD PTR [rdi+112], xmm5
movdqa xmm0, xmm6
punpcklwd xmm0, xmm10
punpckhwd xmm6, xmm10
pxor xmm10, xmm10
movdqa xmm1, xmm0
punpcklwd xmm0, xmm10
punpckhwd xmm1, xmm10
movdqa xmm2, xmm6
punpcklwd xmm2, xmm10
punpckhwd xmm6, xmm10
movdqu xmm13, XMMWORD PTR [rdi+1024]
paddd xmm0, xmm13
psubd xmm0, xmm14
movdqa xmm13, xmm0
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm0, xmm13
psubd xmm0, xmm15
movdqa xmm13, xmm0
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm0, xmm13
movdqu XMMWORD PTR [rdi+1024], xmm0
movdqu xmm13, XMMWORD PTR [rdi+1040]
paddd xmm1, xmm13
psubd xmm1, xmm14
movdqa xmm13, xmm1
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm1, xmm13
psubd xmm1, xmm15
movdqa xmm13, xmm1
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm1, xmm13
movdqu XMMWORD PTR [rdi+1040], xmm1
movdqu xmm13, XMMWORD PTR [rdi+1056]
paddd xmm2, xmm13
psubd xmm2, xmm14
movdqa xmm13, xmm2
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm2, xmm13
psubd xmm2, xmm15
movdqa xmm13, xmm2
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm2, xmm13
movdqu XMMWORD PTR [rdi+1056], xmm2
movdqu xmm13, XMMWORD PTR [rdi+1072]
paddd xmm6, xmm13
psubd xmm6, xmm14
movdqa xmm13, xmm6
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm6, xmm13
psubd xmm6, xmm15
movdqa xmm13, xmm6
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm6, xmm13
movdqu XMMWORD PTR [rdi+1072], xmm6
movdqa xmm0, xmm7
punpcklwd xmm0, xmm11
punpckhwd xmm7, xmm11
pxor xmm11, xmm11
movdqa xmm1, xmm0
punpcklwd xmm0, xmm11
punpckhwd xmm1, xmm11
movdqa xmm2, xmm7
punpcklwd xmm2, xmm11
punpckhwd xmm7, xmm11
movdqu xmm13, XMMWORD PTR [rdi+1088]
paddd xmm0, xmm13
psubd xmm0, xmm14
movdqa xmm13, xmm0
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm0, xmm13
psubd xmm0, xmm15
movdqa xmm13, xmm0
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm0, xmm13
movdqu XMMWORD PTR [rdi+1088], xmm0
movdqu xmm13, XMMWORD PTR [rdi+1104]
paddd xmm1, xmm13
psubd xmm1, xmm14
movdqa xmm13, xmm1
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm1, xmm13
psubd xmm1, xmm15
movdqa xmm13, xmm1
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm1, xmm13
movdqu XMMWORD PTR [rdi+1104], xmm1
movdqu xmm13, XMMWORD PTR [rdi+1120]
paddd xmm2, xmm13
psubd xmm2, xmm14
movdqa xmm13, xmm2
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm2, xmm13
psubd xmm2, xmm15
movdqa xmm13, xmm2
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm2, xmm13
movdqu XMMWORD PTR [rdi+1120], xmm2
movdqu xmm13, XMMWORD PTR [rdi+1136]
paddd xmm7, xmm13
psubd xmm7, xmm14
movdqa xmm13, xmm7
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm7, xmm13
psubd xmm7, xmm15
movdqa xmm13, xmm7
psrad xmm13, 31
pand xmm13, xmm15
paddd xmm7, xmm13
movdqu XMMWORD PTR [rdi+1136], xmm7
add rdi, 128
add rdx, 32
sub r8, 2
cmp r8, 2
jae 20b
ret
.globl new_avx2
.p2align 4
new_avx2:
add r8, 8
20:
mov eax, -252645136
vmovq xmm12, rax
vpbroadcastd ymm12, xmm12
vpxor ymm4, ymm4, ymm4
vpxor ymm5, ymm5, ymm5
vpxor ymm6, ymm6, ymm6
vpxor ymm7, ymm7, ymm7
vpxor ymm8, ymm8, ymm8
vpxor ymm9, ymm9, ymm9
vpxor ymm10, ymm10, ymm10
vpxor ymm11, ymm11, ymm11
mov r10, rcx
21:
mov eax, 269488144
vmovq xmm0, rax
vpbroadcastd ymm0, xmm0
vmovdqa ymm1, ymm0
vmovdqa ymm2, ymm0
vmovdqa ymm3, ymm0
mov r11d, 17
cmp r10, 17
jb 22f
jmp 23f
22:
mov r11, r10
23:
sub r10, r11
test r8d, 1
jne 24f
26:
mov eax, DWORD PTR [rsi]
add rsi, 4
add rax, rdx
vmovdqu ymm13, YMMWORD PTR [rax]
vmovdqu ymm14, YMMWORD PTR [rax+32]
vpaddb ymm0, ymm0, ymm13
vpsrld ymm13, ymm13, 4
vpaddb ymm2, ymm2, ymm13
vpaddb ymm1, ymm1, ymm14
vpsrld ymm14, ymm14, 4
vpaddb ymm3, ymm3, ymm14
sub r11, 1
jne 26b
jmp 25f
24:
27:
mov eax, DWORD PTR [rsi]
add rsi, 4
add rax, rdx
vmovdqu ymm13, YMMWORD PTR [rax]
vmovdqu ymm14, YMMWORD PTR [rax+32]
mov eax, DWORD PTR [rsi]
add rsi, 4
add rax, rdx
vpaddb ymm13, ymm13, YMMWORD PTR [rax]
vpaddb ymm14, ymm14, YMMWORD PTR [rax+32]
vpaddb ymm0, ymm0, ymm13
vpsrld ymm13, ymm13, 4
vpaddb ymm2, ymm2, ymm13
vpaddb ymm1, ymm1, ymm14
vpsrld ymm14, ymm14, 4
vpaddb ymm3, ymm3, ymm14
sub r11, 1
jne 27b
25:
vmovdqa ymm13, ymm0
vpsrld ymm13, ymm13, 4
vpandn ymm13, ymm13, ymm12
vpaddb ymm2, ymm2, ymm13
vmovdqa ymm13, ymm2
vpslld ymm13, ymm13, 4
vpandn ymm13, ymm13, ymm12
vpaddb ymm0, ymm0, ymm13
vpaddw ymm4, ymm4, ymm0
vpsrlw ymm0, ymm0, 8
vpaddw ymm8, ymm8, ymm0
vpaddw ymm6, ymm6, ymm2
vpsrlw ymm2, ymm2, 8
vpaddw ymm10, ymm10, ymm2
vmovdqa ymm13, ymm1
vpsrld ymm13, ymm13, 4
vpandn ymm13, ymm13, ymm12
vpaddb ymm3, ymm3, ymm13
vmovdqa ymm13, ymm3
vpslld ymm13, ymm13, 4
vpandn ymm13, ymm13, ymm12
vpaddb ymm1, ymm1, ymm13
vpaddw ymm5, ymm5, ymm1
vpsrlw ymm1, ymm1, 8
vpaddw ymm9, ymm9, ymm1
vpaddw ymm7, ymm7, ymm3
vpsrlw ymm3, ymm3, 8
vpaddw ymm11, ymm11, ymm3
test r10, r10
jne 21b
mov rax, rcx
shl rax, 2
sub rsi, rax
mov r11, r8
and r11, 1
imul r11, rax
sub rsi, r11
mov r11, r8
shr r11, 1
shl r11, 6
mov eax, 256
sub rax, r11
add rax, rsi
vmovdqu ymm13, YMMWORD PTR [rax+352]
vmovdqu ymm14, YMMWORD PTR [rax+608]
vmovdqa ymm0, ymm8
vpsllw ymm0, ymm0, 8
vpsubw ymm4, ymm4, ymm0
vpaddw ymm4, ymm4, ymm13
vpaddw ymm8, ymm8, ymm14
vmovdqa ymm0, ymm10
vpsllw ymm0, ymm0, 8
vpsubw ymm6, ymm6, ymm0
vpaddw ymm6, ymm6, ymm13
vpaddw ymm10, ymm10, ymm14
vmovdqu ymm13, YMMWORD PTR [rax+384]
vmovdqu ymm14, YMMWORD PTR [rax+640]
vmovdqa ymm0, ymm9
vpsllw ymm0, ymm0, 8
vpsubw ymm5, ymm5, ymm0
vpaddw ymm5, ymm5, ymm13
vpaddw ymm9, ymm9, ymm14
vmovdqa ymm0, ymm11
vpsllw ymm0, ymm0, 8
vpsubw ymm7, ymm7, ymm0
vpaddw ymm7, ymm7, ymm13
vpaddw ymm11, ymm11, ymm14
mov rax, r9
vmovq xmm13, rax
vpbroadcastd ymm13, xmm13
vpxor ymm4, ymm4, ymm13
vpxor ymm8, ymm8, ymm13
vpxor ymm5, ymm5, ymm13
vpxor ymm9, ymm9, ymm13
vpxor ymm6, ymm6, ymm13
vpxor ymm10, ymm10, ymm13
vpxor ymm7, ymm7, ymm13
vpxor ymm11, ymm11, ymm13
mov rax, r9
and eax, 65535
xor eax, 4096
vmovq xmm14, rax
vpbroadcastd ymm14, xmm14
mov eax, 8380417
vmovq xmm15, rax
vpbroadcastd ymm15, xmm15
vpunpcklwd ymm0, ymm4, ymm8
vpunpckhwd ymm4, ymm4, ymm8
vpxor ymm8, ymm8, ymm8
vmovdqa ymm1, ymm0
vpunpcklwd ymm0, ymm0, ymm8
vpunpckhwd ymm1, ymm1, ymm8
vpunpcklwd ymm2, ymm4, ymm8
vpunpckhwd ymm4, ymm4, ymm8
vperm2i128 ymm3, ymm0, ymm1, 32
vperm2i128 ymm0, ymm0, ymm1, 49
vperm2i128 ymm1, ymm2, ymm4, 32
vperm2i128 ymm2, ymm2, ymm4, 49
vmovdqu ymm13, YMMWORD PTR [rdi]
vpaddd ymm3, ymm3, ymm13
vpsubd ymm3, ymm3, ymm14
vpaddd ymm13, ymm3, ymm15
vpminud ymm3, ymm3, ymm13
vpsubd ymm13, ymm3, ymm15
vpminud ymm3, ymm3, ymm13
vmovdqu YMMWORD PTR [rdi], ymm3
vmovdqu ymm13, YMMWORD PTR [rdi+32]
vpaddd ymm1, ymm1, ymm13
vpsubd ymm1, ymm1, ymm14
vpaddd ymm13, ymm1, ymm15
vpminud ymm1, ymm1, ymm13
vpsubd ymm13, ymm1, ymm15
vpminud ymm1, ymm1, ymm13
vmovdqu YMMWORD PTR [rdi+32], ymm1
vmovdqu ymm13, YMMWORD PTR [rdi+64]
vpaddd ymm0, ymm0, ymm13
vpsubd ymm0, ymm0, ymm14
vpaddd ymm13, ymm0, ymm15
vpminud ymm0, ymm0, ymm13
vpsubd ymm13, ymm0, ymm15
vpminud ymm0, ymm0, ymm13
vmovdqu YMMWORD PTR [rdi+64], ymm0
vmovdqu ymm13, YMMWORD PTR [rdi+96]
vpaddd ymm2, ymm2, ymm13
vpsubd ymm2, ymm2, ymm14
vpaddd ymm13, ymm2, ymm15
vpminud ymm2, ymm2, ymm13
vpsubd ymm13, ymm2, ymm15
vpminud ymm2, ymm2, ymm13
vmovdqu YMMWORD PTR [rdi+96], ymm2
vpunpcklwd ymm0, ymm5, ymm9
vpunpckhwd ymm5, ymm5, ymm9
vpxor ymm9, ymm9, ymm9
vmovdqa ymm1, ymm0
vpunpcklwd ymm0, ymm0, ymm9
vpunpckhwd ymm1, ymm1, ymm9
vpunpcklwd ymm2, ymm5, ymm9
vpunpckhwd ymm5, ymm5, ymm9
vperm2i128 ymm3, ymm0, ymm1, 32
vperm2i128 ymm0, ymm0, ymm1, 49
vperm2i128 ymm1, ymm2, ymm5, 32
vperm2i128 ymm2, ymm2, ymm5, 49
vmovdqu ymm13, YMMWORD PTR [rdi+128]
vpaddd ymm3, ymm3, ymm13
vpsubd ymm3, ymm3, ymm14
vpaddd ymm13, ymm3, ymm15
vpminud ymm3, ymm3, ymm13
vpsubd ymm13, ymm3, ymm15
vpminud ymm3, ymm3, ymm13
vmovdqu YMMWORD PTR [rdi+128], ymm3
vmovdqu ymm13, YMMWORD PTR [rdi+160]
vpaddd ymm1, ymm1, ymm13
vpsubd ymm1, ymm1, ymm14
vpaddd ymm13, ymm1, ymm15
vpminud ymm1, ymm1, ymm13
vpsubd ymm13, ymm1, ymm15
vpminud ymm1, ymm1, ymm13
vmovdqu YMMWORD PTR [rdi+160], ymm1
vmovdqu ymm13, YMMWORD PTR [rdi+192]
vpaddd ymm0, ymm0, ymm13
vpsubd ymm0, ymm0, ymm14
vpaddd ymm13, ymm0, ymm15
vpminud ymm0, ymm0, ymm13
vpsubd ymm13, ymm0, ymm15
vpminud ymm0, ymm0, ymm13
vmovdqu YMMWORD PTR [rdi+192], ymm0
vmovdqu ymm13, YMMWORD PTR [rdi+224]
vpaddd ymm2, ymm2, ymm13
vpsubd ymm2, ymm2, ymm14
vpaddd ymm13, ymm2, ymm15
vpminud ymm2, ymm2, ymm13
vpsubd ymm13, ymm2, ymm15
vpminud ymm2, ymm2, ymm13
vmovdqu YMMWORD PTR [rdi+224], ymm2
vpunpcklwd ymm0, ymm6, ymm10
vpunpckhwd ymm6, ymm6, ymm10
vpxor ymm10, ymm10, ymm10
vmovdqa ymm1, ymm0
vpunpcklwd ymm0, ymm0, ymm10
vpunpckhwd ymm1, ymm1, ymm10
vpunpcklwd ymm2, ymm6, ymm10
vpunpckhwd ymm6, ymm6, ymm10
vperm2i128 ymm3, ymm0, ymm1, 32
vperm2i128 ymm0, ymm0, ymm1, 49
vperm2i128 ymm1, ymm2, ymm6, 32
vperm2i128 ymm2, ymm2, ymm6, 49
vmovdqu ymm13, YMMWORD PTR [rdi+1024]
vpaddd ymm3, ymm3, ymm13
vpsubd ymm3, ymm3, ymm14
vpaddd ymm13, ymm3, ymm15
vpminud ymm3, ymm3, ymm13
vpsubd ymm13, ymm3, ymm15
vpminud ymm3, ymm3, ymm13
vmovdqu YMMWORD PTR [rdi+1024], ymm3
vmovdqu ymm13, YMMWORD PTR [rdi+1056]
vpaddd ymm1, ymm1, ymm13
vpsubd ymm1, ymm1, ymm14
vpaddd ymm13, ymm1, ymm15
vpminud ymm1, ymm1, ymm13
vpsubd ymm13, ymm1, ymm15
vpminud ymm1, ymm1, ymm13
vmovdqu YMMWORD PTR [rdi+1056], ymm1
vmovdqu ymm13, YMMWORD PTR [rdi+1088]
vpaddd ymm0, ymm0, ymm13
vpsubd ymm0, ymm0, ymm14
vpaddd ymm13, ymm0, ymm15
vpminud ymm0, ymm0, ymm13
vpsubd ymm13, ymm0, ymm15
vpminud ymm0, ymm0, ymm13
vmovdqu YMMWORD PTR [rdi+1088], ymm0
vmovdqu ymm13, YMMWORD PTR [rdi+1120]
vpaddd ymm2, ymm2, ymm13
vpsubd ymm2, ymm2, ymm14
vpaddd ymm13, ymm2, ymm15
vpminud ymm2, ymm2, ymm13
vpsubd ymm13, ymm2, ymm15
vpminud ymm2, ymm2, ymm13
vmovdqu YMMWORD PTR [rdi+1120], ymm2
vpunpcklwd ymm0, ymm7, ymm11
vpunpckhwd ymm7, ymm7, ymm11
vpxor ymm11, ymm11, ymm11
vmovdqa ymm1, ymm0
vpunpcklwd ymm0, ymm0, ymm11
vpunpckhwd ymm1, ymm1, ymm11
vpunpcklwd ymm2, ymm7, ymm11
vpunpckhwd ymm7, ymm7, ymm11
vperm2i128 ymm3, ymm0, ymm1, 32
vperm2i128 ymm0, ymm0, ymm1, 49
vperm2i128 ymm1, ymm2, ymm7, 32
vperm2i128 ymm2, ymm2, ymm7, 49
vmovdqu ymm13, YMMWORD PTR [rdi+1152]
vpaddd ymm3, ymm3, ymm13
vpsubd ymm3, ymm3, ymm14
vpaddd ymm13, ymm3, ymm15
vpminud ymm3, ymm3, ymm13
vpsubd ymm13, ymm3, ymm15
vpminud ymm3, ymm3, ymm13
vmovdqu YMMWORD PTR [rdi+1152], ymm3
vmovdqu ymm13, YMMWORD PTR [rdi+1184]
vpaddd ymm1, ymm1, ymm13
vpsubd ymm1, ymm1, ymm14
vpaddd ymm13, ymm1, ymm15
vpminud ymm1, ymm1, ymm13
vpsubd ymm13, ymm1, ymm15
vpminud ymm1, ymm1, ymm13
vmovdqu YMMWORD PTR [rdi+1184], ymm1
vmovdqu ymm13, YMMWORD PTR [rdi+1216]
vpaddd ymm0, ymm0, ymm13
vpsubd ymm0, ymm0, ymm14
vpaddd ymm13, ymm0, ymm15
vpminud ymm0, ymm0, ymm13
vpsubd ymm13, ymm0, ymm15
vpminud ymm0, ymm0, ymm13
vmovdqu YMMWORD PTR [rdi+1216], ymm0
vmovdqu ymm13, YMMWORD PTR [rdi+1248]
vpaddd ymm2, ymm2, ymm13
vpsubd ymm2, ymm2, ymm14
vpaddd ymm13, ymm2, ymm15
vpminud ymm2, ymm2, ymm13
vpsubd ymm13, ymm2, ymm15
vpminud ymm2, ymm2, ymm13
vmovdqu YMMWORD PTR [rdi+1248], ymm2
add rdi, 256
add rdx, 64
sub r8, 2
cmp r8, 2
jae 20b
vzeroupper
ret
.globl new_avx512
.p2align 4
new_avx512:
add r8, 4
20:
mov eax, -252645136
vmovq xmm12, rax
vpbroadcastq zmm12, xmm12
vpshufd zmm12, zmm12, 0
vpxord zmm4, zmm4, zmm4
vpxord zmm5, zmm5, zmm5
vpxord zmm6, zmm6, zmm6
vpxord zmm7, zmm7, zmm7
vpxord zmm8, zmm8, zmm8
vpxord zmm9, zmm9, zmm9
vpxord zmm10, zmm10, zmm10
vpxord zmm11, zmm11, zmm11
mov r10, rcx
21:
mov eax, 269488144
vmovq xmm0, rax
vpbroadcastq zmm0, xmm0
vpshufd zmm0, zmm0, 0
vmovdqa64 zmm1, zmm0
vmovdqa64 zmm2, zmm0
vmovdqa64 zmm3, zmm0
mov r11d, 17
cmp r10, 17
jb 22f
jmp 23f
22:
mov r11, r10
23:
sub r10, r11
test r8d, 1
jne 24f
26:
mov eax, DWORD PTR [rsi]
add rsi, 4
add rax, rdx
vmovdqu32 zmm13, ZMMWORD PTR [rax]
vmovdqu32 zmm14, ZMMWORD PTR [rax+64]
vpaddb zmm0, zmm0, zmm13
vpsrld zmm13, zmm13, 4
vpaddb zmm2, zmm2, zmm13
vpaddb zmm1, zmm1, zmm14
vpsrld zmm14, zmm14, 4
vpaddb zmm3, zmm3, zmm14
sub r11, 1
jne 26b
jmp 25f
24:
27:
mov eax, DWORD PTR [rsi]
add rsi, 4
add rax, rdx
vmovdqu32 zmm13, ZMMWORD PTR [rax]
vmovdqu32 zmm14, ZMMWORD PTR [rax+64]
mov eax, DWORD PTR [rsi]
add rsi, 4
add rax, rdx
vmovdqu32 zmm15, ZMMWORD PTR [rax]
vpaddb zmm13, zmm13, zmm15
vmovdqu32 zmm15, ZMMWORD PTR [rax+64]
vpaddb zmm14, zmm14, zmm15
vpaddb zmm0, zmm0, zmm13
vpsrld zmm13, zmm13, 4
vpaddb zmm2, zmm2, zmm13
vpaddb zmm1, zmm1, zmm14
vpsrld zmm14, zmm14, 4
vpaddb zmm3, zmm3, zmm14
sub r11, 1
jne 27b
25:
lea rax, [rip + NEWTAB]
vmovdqu32 zmm15, ZMMWORD PTR [rax+320]
vmovdqa64 zmm13, zmm0
vpsrld zmm13, zmm13, 4
vpandnq zmm13, zmm13, zmm12
vpaddb zmm2, zmm2, zmm13
vmovdqa64 zmm13, zmm2
vpslld zmm13, zmm13, 4
vpandnq zmm13, zmm13, zmm12
vpaddb zmm0, zmm0, zmm13
vpaddw zmm4, zmm4, zmm0
vpsrlvw zmm0, zmm0, zmm15
vpaddw zmm8, zmm8, zmm0
vpaddw zmm6, zmm6, zmm2
vpsrlvw zmm2, zmm2, zmm15
vpaddw zmm10, zmm10, zmm2
vmovdqa64 zmm13, zmm1
vpsrld zmm13, zmm13, 4
vpandnq zmm13, zmm13, zmm12
vpaddb zmm3, zmm3, zmm13
vmovdqa64 zmm13, zmm3
vpslld zmm13, zmm13, 4
vpandnq zmm13, zmm13, zmm12
vpaddb zmm1, zmm1, zmm13
vpaddw zmm5, zmm5, zmm1
vpsrlvw zmm1, zmm1, zmm15
vpaddw zmm9, zmm9, zmm1
vpaddw zmm7, zmm7, zmm3
vpsrlvw zmm3, zmm3, zmm15
vpaddw zmm11, zmm11, zmm3
test r10, r10
jne 21b
mov rax, rcx
shl rax, 2
sub rsi, rax
mov r11, r8
and r11, 1
imul r11, rax
sub rsi, r11
lea rax, [rip + NEWTAB]
vmovdqu32 zmm15, ZMMWORD PTR [rax+384]
mov r11, r8
shr r11, 1
shl r11, 7
mov eax, 256
sub rax, r11
add rax, rsi
vmovdqu32 zmm13, ZMMWORD PTR [rax+352]
vmovdqu32 zmm14, ZMMWORD PTR [rax+608]
vmovdqa64 zmm0, zmm8
vpmullw zmm0, zmm0, zmm15
vpsubw zmm4, zmm4, zmm0
vpaddw zmm4, zmm4, zmm13
vpaddw zmm8, zmm8, zmm14
vmovdqa64 zmm0, zmm10
vpmullw zmm0, zmm0, zmm15
vpsubw zmm6, zmm6, zmm0
vpaddw zmm6, zmm6, zmm13
vpaddw zmm10, zmm10, zmm14
vmovdqu32 zmm13, ZMMWORD PTR [rax+416]
vmovdqu32 zmm14, ZMMWORD PTR [rax+672]
vmovdqa64 zmm0, zmm9
vpmullw zmm0, zmm0, zmm15
vpsubw zmm5, zmm5, zmm0
vpaddw zmm5, zmm5, zmm13
vpaddw zmm9, zmm9, zmm14
vmovdqa64 zmm0, zmm11
vpmullw zmm0, zmm0, zmm15
vpsubw zmm7, zmm7, zmm0
vpaddw zmm7, zmm7, zmm13
vpaddw zmm11, zmm11, zmm14
mov rax, r9
vmovq xmm13, rax
vpbroadcastq zmm13, xmm13
vpshufd zmm13, zmm13, 0
mov rax, r9
xor eax, 268439552
vmovq xmm14, rax
vpbroadcastq zmm14, xmm14
vpshufd zmm14, zmm14, 0
mov eax, 8380417
vmovq xmm15, rax
vpbroadcastq zmm15, xmm15
vpshufd zmm15, zmm15, 0
vpxord zmm4, zmm4, zmm13
vpsubw zmm4, zmm4, zmm14
vpxord zmm8, zmm8, zmm13
vpsubw zmm8, zmm8, zmm14
vpxord zmm5, zmm5, zmm13
vpsubw zmm5, zmm5, zmm14
vpxord zmm9, zmm9, zmm13
vpsubw zmm9, zmm9, zmm14
vpxord zmm6, zmm6, zmm13
vpsubw zmm6, zmm6, zmm14
vpxord zmm10, zmm10, zmm13
vpsubw zmm10, zmm10, zmm14
vpxord zmm7, zmm7, zmm13
vpsubw zmm7, zmm7, zmm14
vpxord zmm11, zmm11, zmm13
vpsubw zmm11, zmm11, zmm14
lea rax, [rip + NEWTAB]
vmovdqu32 zmm12, ZMMWORD PTR [rax]
vpslld zmm0, zmm8, 16
vpternlogd zmm0, zmm4, zmm12, 216
vpsrld zmm1, zmm4, 16
vpternlogd zmm1, zmm8, zmm12, 228
vmovdqa64 zmm4, zmm0
vmovdqu32 zmm2, ZMMWORD PTR [rax+64]
vmovdqu32 zmm3, ZMMWORD PTR [rax+128]
vpermt2d zmm4, zmm2, zmm1
vpermt2d zmm0, zmm3, zmm1
vmovdqu32 zmm2, ZMMWORD PTR [rax+192]
vmovdqu32 zmm3, ZMMWORD PTR [rax+256]
vpermw zmm8, zmm2, zmm4
vpermw zmm4, zmm3, zmm4
vpermw zmm1, zmm2, zmm0
vpermw zmm0, zmm3, zmm0
vmovdqu32 zmm2, ZMMWORD PTR [rdi]
vpsrad zmm8, zmm8, 16
vpaddd zmm8, zmm8, zmm2
vpaddd zmm3, zmm8, zmm15
vpminud zmm8, zmm8, zmm3
vpsubd zmm3, zmm8, zmm15
vpminud zmm8, zmm8, zmm3
vmovdqu32 ZMMWORD PTR [rdi], zmm8
vmovdqu32 zmm2, ZMMWORD PTR [rdi+64]
vpsrad zmm4, zmm4, 16
vpaddd zmm4, zmm4, zmm2
vpaddd zmm3, zmm4, zmm15
vpminud zmm4, zmm4, zmm3
vpsubd zmm3, zmm4, zmm15
vpminud zmm4, zmm4, zmm3
vmovdqu32 ZMMWORD PTR [rdi+64], zmm4
vmovdqu32 zmm2, ZMMWORD PTR [rdi+128]
vpsrad zmm1, zmm1, 16
vpaddd zmm1, zmm1, zmm2
vpaddd zmm3, zmm1, zmm15
vpminud zmm1, zmm1, zmm3
vpsubd zmm3, zmm1, zmm15
vpminud zmm1, zmm1, zmm3
vmovdqu32 ZMMWORD PTR [rdi+128], zmm1
vmovdqu32 zmm2, ZMMWORD PTR [rdi+192]
vpsrad zmm0, zmm0, 16
vpaddd zmm0, zmm0, zmm2
vpaddd zmm3, zmm0, zmm15
vpminud zmm0, zmm0, zmm3
vpsubd zmm3, zmm0, zmm15
vpminud zmm0, zmm0, zmm3
vmovdqu32 ZMMWORD PTR [rdi+192], zmm0
vpslld zmm0, zmm9, 16
vpternlogd zmm0, zmm5, zmm12, 216
vpsrld zmm1, zmm5, 16
vpternlogd zmm1, zmm9, zmm12, 228
vmovdqa64 zmm5, zmm0
vmovdqu32 zmm2, ZMMWORD PTR [rax+64]
vmovdqu32 zmm3, ZMMWORD PTR [rax+128]
vpermt2d zmm5, zmm2, zmm1
vpermt2d zmm0, zmm3, zmm1
vmovdqu32 zmm2, ZMMWORD PTR [rax+192]
vmovdqu32 zmm3, ZMMWORD PTR [rax+256]
vpermw zmm9, zmm2, zmm5
vpermw zmm5, zmm3, zmm5
vpermw zmm1, zmm2, zmm0
vpermw zmm0, zmm3, zmm0
vmovdqu32 zmm2, ZMMWORD PTR [rdi+256]
vpsrad zmm9, zmm9, 16
vpaddd zmm9, zmm9, zmm2
vpaddd zmm3, zmm9, zmm15
vpminud zmm9, zmm9, zmm3
vpsubd zmm3, zmm9, zmm15
vpminud zmm9, zmm9, zmm3
vmovdqu32 ZMMWORD PTR [rdi+256], zmm9
vmovdqu32 zmm2, ZMMWORD PTR [rdi+320]
vpsrad zmm5, zmm5, 16
vpaddd zmm5, zmm5, zmm2
vpaddd zmm3, zmm5, zmm15
vpminud zmm5, zmm5, zmm3
vpsubd zmm3, zmm5, zmm15
vpminud zmm5, zmm5, zmm3
vmovdqu32 ZMMWORD PTR [rdi+320], zmm5
vmovdqu32 zmm2, ZMMWORD PTR [rdi+384]
vpsrad zmm1, zmm1, 16
vpaddd zmm1, zmm1, zmm2
vpaddd zmm3, zmm1, zmm15
vpminud zmm1, zmm1, zmm3
vpsubd zmm3, zmm1, zmm15
vpminud zmm1, zmm1, zmm3
vmovdqu32 ZMMWORD PTR [rdi+384], zmm1
vmovdqu32 zmm2, ZMMWORD PTR [rdi+448]
vpsrad zmm0, zmm0, 16
vpaddd zmm0, zmm0, zmm2
vpaddd zmm3, zmm0, zmm15
vpminud zmm0, zmm0, zmm3
vpsubd zmm3, zmm0, zmm15
vpminud zmm0, zmm0, zmm3
vmovdqu32 ZMMWORD PTR [rdi+448], zmm0
vpslld zmm0, zmm10, 16
vpternlogd zmm0, zmm6, zmm12, 216
vpsrld zmm1, zmm6, 16
vpternlogd zmm1, zmm10, zmm12, 228
vmovdqa64 zmm6, zmm0
vmovdqu32 zmm2, ZMMWORD PTR [rax+64]
vmovdqu32 zmm3, ZMMWORD PTR [rax+128]
vpermt2d zmm6, zmm2, zmm1
vpermt2d zmm0, zmm3, zmm1
vmovdqu32 zmm2, ZMMWORD PTR [rax+192]
vmovdqu32 zmm3, ZMMWORD PTR [rax+256]
vpermw zmm10, zmm2, zmm6
vpermw zmm6, zmm3, zmm6
vpermw zmm1, zmm2, zmm0
vpermw zmm0, zmm3, zmm0
vmovdqu32 zmm2, ZMMWORD PTR [rdi+1024]
vpsrad zmm10, zmm10, 16
vpaddd zmm10, zmm10, zmm2
vpaddd zmm3, zmm10, zmm15
vpminud zmm10, zmm10, zmm3
vpsubd zmm3, zmm10, zmm15
vpminud zmm10, zmm10, zmm3
vmovdqu32 ZMMWORD PTR [rdi+1024], zmm10
vmovdqu32 zmm2, ZMMWORD PTR [rdi+1088]
vpsrad zmm6, zmm6, 16
vpaddd zmm6, zmm6, zmm2
vpaddd zmm3, zmm6, zmm15
vpminud zmm6, zmm6, zmm3
vpsubd zmm3, zmm6, zmm15
vpminud zmm6, zmm6, zmm3
vmovdqu32 ZMMWORD PTR [rdi+1088], zmm6
vmovdqu32 zmm2, ZMMWORD PTR [rdi+1152]
vpsrad zmm1, zmm1, 16
vpaddd zmm1, zmm1, zmm2
vpaddd zmm3, zmm1, zmm15
vpminud zmm1, zmm1, zmm3
vpsubd zmm3, zmm1, zmm15
vpminud zmm1, zmm1, zmm3
vmovdqu32 ZMMWORD PTR [rdi+1152], zmm1
vmovdqu32 zmm2, ZMMWORD PTR [rdi+1216]
vpsrad zmm0, zmm0, 16
vpaddd zmm0, zmm0, zmm2
vpaddd zmm3, zmm0, zmm15
vpminud zmm0, zmm0, zmm3
vpsubd zmm3, zmm0, zmm15
vpminud zmm0, zmm0, zmm3
vmovdqu32 ZMMWORD PTR [rdi+1216], zmm0
vpslld zmm0, zmm11, 16
vpternlogd zmm0, zmm7, zmm12, 216
vpsrld zmm1, zmm7, 16
vpternlogd zmm1, zmm11, zmm12, 228
vmovdqa64 zmm7, zmm0
vmovdqu32 zmm2, ZMMWORD PTR [rax+64]
vmovdqu32 zmm3, ZMMWORD PTR [rax+128]
vpermt2d zmm7, zmm2, zmm1
vpermt2d zmm0, zmm3, zmm1
vmovdqu32 zmm2, ZMMWORD PTR [rax+192]
vmovdqu32 zmm3, ZMMWORD PTR [rax+256]
vpermw zmm11, zmm2, zmm7
vpermw zmm7, zmm3, zmm7
vpermw zmm1, zmm2, zmm0
vpermw zmm0, zmm3, zmm0
vmovdqu32 zmm2, ZMMWORD PTR [rdi+1280]
vpsrad zmm11, zmm11, 16
vpaddd zmm11, zmm11, zmm2
vpaddd zmm3, zmm11, zmm15
vpminud zmm11, zmm11, zmm3
vpsubd zmm3, zmm11, zmm15
vpminud zmm11, zmm11, zmm3
vmovdqu32 ZMMWORD PTR [rdi+1280], zmm11
vmovdqu32 zmm2, ZMMWORD PTR [rdi+1344]
vpsrad zmm7, zmm7, 16
vpaddd zmm7, zmm7, zmm2
vpaddd zmm3, zmm7, zmm15
vpminud zmm7, zmm7, zmm3
vpsubd zmm3, zmm7, zmm15
vpminud zmm7, zmm7, zmm3
vmovdqu32 ZMMWORD PTR [rdi+1344], zmm7
vmovdqu32 zmm2, ZMMWORD PTR [rdi+1408]
vpsrad zmm1, zmm1, 16
vpaddd zmm1, zmm1, zmm2
vpaddd zmm3, zmm1, zmm15
vpminud zmm1, zmm1, zmm3
vpsubd zmm3, zmm1, zmm15
vpminud zmm1, zmm1, zmm3
vmovdqu32 ZMMWORD PTR [rdi+1408], zmm1
vmovdqu32 zmm2, ZMMWORD PTR [rdi+1472]
vpsrad zmm0, zmm0, 16
vpaddd zmm0, zmm0, zmm2
vpaddd zmm3, zmm0, zmm15
vpminud zmm0, zmm0, zmm3
vpsubd zmm3, zmm0, zmm15
vpminud zmm0, zmm0, zmm3
vmovdqu32 ZMMWORD PTR [rdi+1472], zmm0
add rdi, 512
add rdx, 128
sub r8, 2
cmp r8, 2
jae 20b
vzeroupper
ret
.text
