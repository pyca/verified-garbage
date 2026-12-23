.intel_syntax noprefix
.text
.globl mb_ntt_cur
.p2align 6
mb_ntt_cur:
	lea r9, [rip+OURZ]
	mov eax, 8380417
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	mov eax, -58728449
	vmovq xmm14, rax
	vpbroadcastd ymm14, xmm14
	mov eax, 75423753
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov rdx, rdi
	mov r8d, 8
	mov eax, 1
20:
	vmovdqu ymm13, YMMWORD PTR [r9+r8*1]
	vpermq ymm13, ymm13, 0
	vmovdqa ymm12, ymm13
	add r8, 8
	mov ecx, 16
21:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+512]
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm1, ymm1, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm1, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm1, ymm1, ymm2
	vpsrlq ymm1, ymm1, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm1, ymm1, ymm4
	vpsubd ymm3, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+512], ymm3
	add rdx, 32
	sub rcx, 1
	jne 21b
	add rdx, 512
	sub rax, 1
	jne 20b
	mov rdx, rdi
	mov r8d, 16
	mov eax, 2
22:
	vmovdqu ymm13, YMMWORD PTR [r9+r8*1]
	vpermq ymm13, ymm13, 0
	vmovdqa ymm12, ymm13
	add r8, 8
	mov ecx, 8
23:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+256]
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm1, ymm1, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm1, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm1, ymm1, ymm2
	vpsrlq ymm1, ymm1, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm1, ymm1, ymm4
	vpsubd ymm3, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+256], ymm3
	add rdx, 32
	sub rcx, 1
	jne 23b
	add rdx, 256
	sub rax, 1
	jne 22b
	mov rdx, rdi
	mov r8d, 32
	mov eax, 4
24:
	vmovdqu ymm13, YMMWORD PTR [r9+r8*1]
	vpermq ymm13, ymm13, 0
	vmovdqa ymm12, ymm13
	add r8, 8
	mov ecx, 4
25:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+128]
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm1, ymm1, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm1, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm1, ymm1, ymm2
	vpsrlq ymm1, ymm1, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm1, ymm1, ymm4
	vpsubd ymm3, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+128], ymm3
	add rdx, 32
	sub rcx, 1
	jne 25b
	add rdx, 128
	sub rax, 1
	jne 24b
	mov rdx, rdi
	mov r8d, 64
	mov eax, 8
26:
	vmovdqu ymm13, YMMWORD PTR [r9+r8*1]
	vpermq ymm13, ymm13, 0
	vmovdqa ymm12, ymm13
	add r8, 8
	mov ecx, 2
27:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+64]
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm1, ymm1, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm1, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm1, ymm1, ymm2
	vpsrlq ymm1, ymm1, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm1, ymm1, ymm4
	vpsubd ymm3, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+64], ymm3
	add rdx, 32
	sub rcx, 1
	jne 27b
	add rdx, 64
	sub rax, 1
	jne 26b
	mov rdx, rdi
	mov r8d, 128
	mov eax, 16
28:
	vmovdqu ymm13, YMMWORD PTR [r9+r8*1]
	vpermq ymm13, ymm13, 0
	vmovdqa ymm12, ymm13
	add r8, 8
	mov ecx, 1
29:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+32]
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm1, ymm1, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm1, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm1, ymm1, ymm2
	vpsrlq ymm1, ymm1, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm1, ymm1, ymm4
	vpsubd ymm3, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm3
	add rdx, 32
	sub rcx, 1
	jne 29b
	add rdx, 32
	sub rax, 1
	jne 28b
	mov rdx, rdi
	mov r8d, 256
	mov ecx, 16
210:
	vmovdqu ymm4, YMMWORD PTR [rdx]
	vmovdqu ymm5, YMMWORD PTR [rdx+32]
	vmovdqu ymm13, YMMWORD PTR [r9+r8*1]
	vmovdqa ymm12, ymm13
	add r8, 32
	vperm2i128 ymm0, ymm4, ymm5, 32
	vperm2i128 ymm1, ymm4, ymm5, 49
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm1, ymm1, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm1, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm1, ymm1, ymm2
	vpsrlq ymm1, ymm1, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm1, ymm1, ymm4
	vpsubd ymm3, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vperm2i128 ymm4, ymm0, ymm3, 32
	vperm2i128 ymm5, ymm0, ymm3, 49
	vmovdqu YMMWORD PTR [rdx], ymm4
	vmovdqu YMMWORD PTR [rdx+32], ymm5
	add rdx, 64
	sub rcx, 1
	jne 210b
	mov rdx, rdi
	mov r8d, 768
	mov ecx, 16
211:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+32]
	vmovdqu ymm13, YMMWORD PTR [r9+r8*1]
	vmovdqa ymm12, ymm13
	add r8, 32
	vmovdqa ymm2, ymm0
	vpunpcklqdq ymm0, ymm0, ymm1
	vpunpckhqdq ymm2, ymm2, ymm1
	vmovdqa ymm1, ymm2
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm1, ymm1, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm1, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm1, ymm1, ymm2
	vpsrlq ymm1, ymm1, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm1, ymm1, ymm4
	vpsubd ymm3, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vmovdqa ymm1, ymm0
	vpunpcklqdq ymm0, ymm0, ymm3
	vpunpckhqdq ymm1, ymm1, ymm3
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm1
	add rdx, 64
	sub rcx, 1
	jne 211b
	mov rdx, rdi
	mov r8d, 1280
	mov ecx, 16
212:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm2, YMMWORD PTR [rdx+32]
	vmovdqu ymm13, YMMWORD PTR [r9+r8*1]
	vpshufd ymm12, ymm13, 245
	add r8, 32
	vpshufd ymm0, ymm0, 216
	vpshufd ymm2, ymm2, 216
	vmovdqa ymm1, ymm0
	vpunpcklqdq ymm0, ymm0, ymm2
	vpunpckhqdq ymm1, ymm1, ymm2
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm1, ymm1, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm1, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm1, ymm1, ymm2
	vpsrlq ymm1, ymm1, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm1, ymm1, ymm4
	vpsubd ymm3, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm11
	vpsrld ymm1, ymm0, 23
	vpslld ymm2, ymm1, 23
	vpsubd ymm0, ymm0, ymm2
	vpmaddwd ymm1, ymm1, ymm15
	vpsubd ymm0, ymm0, ymm1
	vpsubd ymm1, ymm0, ymm15
	vpminud ymm0, ymm0, ymm1
	vpaddd ymm3, ymm3, ymm11
	vpsrld ymm1, ymm3, 23
	vpslld ymm2, ymm1, 23
	vpsubd ymm3, ymm3, ymm2
	vpmaddwd ymm1, ymm1, ymm15
	vpsubd ymm3, ymm3, ymm1
	vpsubd ymm1, ymm3, ymm15
	vpminud ymm3, ymm3, ymm1
	vmovdqa ymm1, ymm0
	vpunpckldq ymm0, ymm0, ymm3
	vpunpckhdq ymm1, ymm1, ymm3
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm1
	add rdx, 64
	sub rcx, 1
	jne 212b
	vzeroupper
	ret
	.p2align 6

.globl mb_inv_cur
.p2align 6
mb_inv_cur:
	lea r9, [rip+OURZ]
	mov eax, 8380417
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	mov eax, -58728449
	vmovq xmm14, rax
	vpbroadcastd ymm14, xmm14
	mov eax, 41978
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov rdx, rdi
	mov r8d, 1760
	mov ecx, 16
20:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm2, YMMWORD PTR [rdx+32]
	vmovdqu ymm13, YMMWORD PTR [r9+r8*1]
	vpermq ymm13, ymm13, 27
	vpshufd ymm13, ymm13, 177
	vpshufd ymm12, ymm13, 245
	add r8, -32
	vpshufd ymm0, ymm0, 216
	vpshufd ymm2, ymm2, 216
	vmovdqa ymm1, ymm0
	vpunpcklqdq ymm0, ymm0, ymm2
	vpunpckhqdq ymm1, ymm1, ymm2
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm3, ymm3, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm3, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm3, ymm3, ymm2
	vpsrlq ymm3, ymm3, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm3, ymm3, ymm4
	vmovdqa ymm1, ymm0
	vpunpckldq ymm0, ymm0, ymm3
	vpunpckhdq ymm1, ymm1, ymm3
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm1
	add rdx, 64
	sub rcx, 1
	jne 20b
	mov rdx, rdi
	mov r8d, 1248
	mov ecx, 16
21:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+32]
	vmovdqu ymm13, YMMWORD PTR [r9+r8*1]
	vpermq ymm13, ymm13, 27
	vmovdqa ymm12, ymm13
	add r8, -32
	vmovdqa ymm2, ymm0
	vpunpcklqdq ymm0, ymm0, ymm1
	vpunpckhqdq ymm2, ymm2, ymm1
	vmovdqa ymm1, ymm2
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm3, ymm3, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm3, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm3, ymm3, ymm2
	vpsrlq ymm3, ymm3, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm3, ymm3, ymm4
	vmovdqa ymm1, ymm0
	vpunpcklqdq ymm0, ymm0, ymm3
	vpunpckhqdq ymm1, ymm1, ymm3
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm1
	add rdx, 64
	sub rcx, 1
	jne 21b
	mov rdx, rdi
	mov r8d, 736
	mov ecx, 16
22:
	vmovdqu ymm4, YMMWORD PTR [rdx]
	vmovdqu ymm5, YMMWORD PTR [rdx+32]
	vmovdqu ymm13, YMMWORD PTR [r9+r8*1]
	vpermq ymm13, ymm13, 27
	vmovdqa ymm12, ymm13
	add r8, -32
	vperm2i128 ymm0, ymm4, ymm5, 32
	vperm2i128 ymm1, ymm4, ymm5, 49
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm3, ymm3, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm3, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm3, ymm3, ymm2
	vpsrlq ymm3, ymm3, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm3, ymm3, ymm4
	vperm2i128 ymm4, ymm0, ymm3, 32
	vperm2i128 ymm5, ymm0, ymm3, 49
	vmovdqu YMMWORD PTR [rdx], ymm4
	vmovdqu YMMWORD PTR [rdx+32], ymm5
	add rdx, 64
	sub rcx, 1
	jne 22b
	mov rdx, rdi
	mov r8d, 248
	mov eax, 16
23:
	vmovdqu ymm13, YMMWORD PTR [r9+r8*1]
	vpermq ymm13, ymm13, 0
	vmovdqa ymm12, ymm13
	add r8, -8
	mov ecx, 1
24:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+32]
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm3, ymm3, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm3, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm3, ymm3, ymm2
	vpsrlq ymm3, ymm3, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm3, ymm3, ymm4
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm3
	add rdx, 32
	sub rcx, 1
	jne 24b
	add rdx, 32
	sub rax, 1
	jne 23b
	mov rdx, rdi
	mov r8d, 120
	mov eax, 8
25:
	vmovdqu ymm13, YMMWORD PTR [r9+r8*1]
	vpermq ymm13, ymm13, 0
	vmovdqa ymm12, ymm13
	add r8, -8
	mov ecx, 2
26:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+64]
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm3, ymm3, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm3, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm3, ymm3, ymm2
	vpsrlq ymm3, ymm3, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm3, ymm3, ymm4
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+64], ymm3
	add rdx, 32
	sub rcx, 1
	jne 26b
	add rdx, 64
	sub rax, 1
	jne 25b
	mov rdx, rdi
	mov r8d, 56
	mov eax, 4
27:
	vmovdqu ymm13, YMMWORD PTR [r9+r8*1]
	vpermq ymm13, ymm13, 0
	vmovdqa ymm12, ymm13
	add r8, -8
	mov ecx, 4
28:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+128]
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm3, ymm3, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm3, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm3, ymm3, ymm2
	vpsrlq ymm3, ymm3, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm3, ymm3, ymm4
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+128], ymm3
	add rdx, 32
	sub rcx, 1
	jne 28b
	add rdx, 128
	sub rax, 1
	jne 27b
	mov rdx, rdi
	mov eax, 7861508
	vmovq xmm7, rax
	vpbroadcastd ymm7, xmm7
	mov eax, 5771523
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	mov eax, 4404704
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	mov ecx, 8
29:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+256]
	vmovdqu ymm5, YMMWORD PTR [rdx+512]
	vmovdqu ymm6, YMMWORD PTR [rdx+768]
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm3, ymm3, ymm7
	vpmuldq ymm4, ymm4, ymm7
	vpmuldq ymm2, ymm3, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm3, ymm3, ymm2
	vpsrlq ymm3, ymm3, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm3, ymm3, ymm4
	vpsubd ymm1, ymm6, ymm5
	vpaddd ymm5, ymm5, ymm6
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm1, ymm1, ymm8
	vpmuldq ymm4, ymm4, ymm8
	vpmuldq ymm2, ymm1, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm1, ymm1, ymm2
	vpsrlq ymm1, ymm1, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm1, ymm1, ymm4
	vpsubd ymm6, ymm5, ymm0
	vpaddd ymm0, ymm0, ymm5
	vpshufd ymm4, ymm6, 245
	vpmuldq ymm6, ymm6, ymm9
	vpmuldq ymm4, ymm4, ymm9
	vpmuldq ymm2, ymm6, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm6, ymm6, ymm2
	vpsrlq ymm6, ymm6, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm6, ymm6, ymm4
	vpsubd ymm5, ymm1, ymm3
	vpaddd ymm3, ymm3, ymm1
	vpshufd ymm4, ymm5, 245
	vpmuldq ymm5, ymm5, ymm9
	vpmuldq ymm4, ymm4, ymm9
	vpmuldq ymm2, ymm5, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm5, ymm5, ymm2
	vpsrlq ymm5, ymm5, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm5, ymm5, ymm4
	vpshufd ymm4, ymm0, 245
	vpmuldq ymm0, ymm0, ymm11
	vpmuldq ymm4, ymm4, ymm11
	vpmuldq ymm2, ymm0, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm0, ymm0, ymm2
	vpsrlq ymm0, ymm0, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm0, ymm0, ymm4
	vpaddd ymm2, ymm0, ymm15
	vpminud ymm0, ymm0, ymm2
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm3, ymm3, ymm11
	vpmuldq ymm4, ymm4, ymm11
	vpmuldq ymm2, ymm3, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm3, ymm3, ymm2
	vpsrlq ymm3, ymm3, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm3, ymm3, ymm4
	vpaddd ymm2, ymm3, ymm15
	vpminud ymm3, ymm3, ymm2
	vpaddd ymm2, ymm6, ymm15
	vpminud ymm6, ymm6, ymm2
	vpaddd ymm2, ymm5, ymm15
	vpminud ymm5, ymm5, ymm2
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+256], ymm3
	vmovdqu YMMWORD PTR [rdx+512], ymm6
	vmovdqu YMMWORD PTR [rdx+768], ymm5
	add rdx, 32
	sub rcx, 1
	jne 29b
	vzeroupper
	ret
	.p2align 6

.globl mb_dot5_cur
.p2align 6
mb_dot5_cur:
	mov eax, 8380417
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	mov eax, -58728449
	vmovq xmm14, rax
	vpbroadcastd ymm14, xmm14
	mov r8, rdi
	mov r10, rsi
	mov ecx, 32
20:
	vmovdqu ymm0, YMMWORD PTR [r10]
	vmovdqu ymm1, YMMWORD PTR [rdx]
	vpshufd ymm6, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuludq ymm6, ymm6, ymm3
	vpmuludq ymm0, ymm0, ymm1
	vmovdqa ymm5, ymm0
	vmovdqu ymm0, YMMWORD PTR [r10+1024]
	vmovdqu ymm1, YMMWORD PTR [rdx+1024]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuludq ymm2, ymm2, ymm3
	vpmuludq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+2048]
	vmovdqu ymm1, YMMWORD PTR [rdx+2048]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuludq ymm2, ymm2, ymm3
	vpmuludq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+3072]
	vmovdqu ymm1, YMMWORD PTR [rdx+3072]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuludq ymm2, ymm2, ymm3
	vpmuludq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+4096]
	vmovdqu ymm1, YMMWORD PTR [rdx+4096]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuludq ymm2, ymm2, ymm3
	vpmuludq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vpmuludq ymm2, ymm5, ymm14
	vpmuludq ymm2, ymm2, ymm15
	vpaddq ymm5, ymm5, ymm2
	vpsrlq ymm5, ymm5, 32
	vpmuludq ymm2, ymm6, ymm14
	vpmuludq ymm2, ymm2, ymm15
	vpaddq ymm6, ymm6, ymm2
	vpor ymm5, ymm5, ymm6
	vpsubd ymm2, ymm5, ymm15
	vpminud ymm5, ymm5, ymm2
	vmovdqu YMMWORD PTR [r8], ymm5
	add r8, 32
	add r10, 32
	add rdx, 32
	sub rcx, 1
	jne 20b
	vzeroupper
	ret
	.p2align 6

.globl mb_ntt_r4_mont
.p2align 6
mb_ntt_r4_mont:
lea r8,[rip+TB_mb_ntt_r4_mont]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov eax,75423753
vmovd xmm11,eax
vpbroadcastd ymm11,xmm11
mov eax,4236238847
vmovd xmm14,eax
vpbroadcastd ymm14,xmm14
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_ntt_r4_mont_0:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+768]
vmovshdup ymm13,ymm2
vpmuldq ymm2,ymm2,ymm5
vpmuldq ymm13,ymm13,ymm5
vpmuldq ymm12,ymm2,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm2,ymm2,ymm12
vpsrlq ymm2,ymm2,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm2,ymm2,ymm13
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm3,ymm3,ymm5
vpmuldq ymm13,ymm13,ymm5
vpmuldq ymm12,ymm3,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm3,ymm3,ymm12
vpsrlq ymm3,ymm3,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm3,ymm3,ymm13
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm1,ymm1,ymm7
vpmuldq ymm13,ymm13,ymm7
vpmuldq ymm12,ymm1,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm1,ymm1,ymm12
vpsrlq ymm1,ymm1,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm1,ymm1,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+256],ymm3
vmovshdup ymm13,ymm2
vpmuldq ymm2,ymm2,ymm9
vpmuldq ymm13,ymm13,ymm9
vpmuldq ymm12,ymm2,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm2,ymm2,ymm12
vpsrlq ymm2,ymm2,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm2,ymm2,ymm13
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+512],ymm4
vmovdqu YMMWORD PTR [rdx+768],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_r4_mont_0
add r8,192
mov rdx,rdi
mov eax,4
.p2align 4
mb_ntt_r4_mont_2:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_ntt_r4_mont_1:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vmovshdup ymm13,ymm2
vpmuldq ymm2,ymm2,ymm5
vpmuldq ymm13,ymm13,ymm5
vpmuldq ymm12,ymm2,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm2,ymm2,ymm12
vpsrlq ymm2,ymm2,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm2,ymm2,ymm13
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm3,ymm3,ymm5
vpmuldq ymm13,ymm13,ymm5
vpmuldq ymm12,ymm3,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm3,ymm3,ymm12
vpsrlq ymm3,ymm3,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm3,ymm3,ymm13
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm1,ymm1,ymm7
vpmuldq ymm13,ymm13,ymm7
vpmuldq ymm12,ymm1,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm1,ymm1,ymm12
vpsrlq ymm1,ymm1,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm1,ymm1,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+64],ymm3
vmovshdup ymm13,ymm2
vpmuldq ymm2,ymm2,ymm9
vpmuldq ymm13,ymm13,ymm9
vpmuldq ymm12,ymm2,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm2,ymm2,ymm12
vpsrlq ymm2,ymm2,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm2,ymm2,ymm13
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+128],ymm4
vmovdqu YMMWORD PTR [rdx+192],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_r4_mont_1
add rdx,192
add r8,192
sub eax,1
jne mb_ntt_r4_mont_2
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_r4_mont_3:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovshdup ymm13,ymm1
vpmuldq ymm1,ymm1,YMMWORD PTR [r8+0]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+0]
vpmuldq ymm12,ymm1,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm1,ymm1,ymm12
vpsrlq ymm1,ymm1,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm1,ymm1,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vmovshdup ymm13,ymm1
vpmuldq ymm1,ymm1,YMMWORD PTR [r8+64]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+64]
vpmuldq ymm12,ymm1,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm1,ymm1,ymm12
vpsrlq ymm1,ymm1,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm1,ymm1,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vmovshdup ymm13,ymm1
vpmuldq ymm1,ymm1,YMMWORD PTR [r8+128]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+128]
vpmuldq ymm12,ymm1,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm1,ymm1,ymm12
vpsrlq ymm1,ymm1,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm1,ymm1,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vmovshdup ymm13,ymm1
vpmuldq ymm1,ymm1,YMMWORD PTR [r8+192]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+192]
vpmuldq ymm12,ymm1,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm1,ymm1,ymm12
vpsrlq ymm1,ymm1,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm1,ymm1,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,256
sub eax,1
jne mb_ntt_r4_mont_3
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_r4_mont_4:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+32]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm1,ymm1,YMMWORD PTR [r8+0]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+0]
vpmuldq ymm12,ymm1,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm1,ymm1,ymm12
vpsrlq ymm1,ymm1,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm1,ymm1,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmuldq ymm1,ymm1,YMMWORD PTR [r8+64]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vpmuldq ymm12,ymm1,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm1,ymm1,ymm12
vpsrlq ymm1,ymm1,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm1,ymm1,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpslld ymm2,ymm1,23
vpsubd ymm0,ymm0,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpslld ymm2,ymm1,23
vpsubd ymm3,ymm3,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm1,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm1
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm1,ymm1,YMMWORD PTR [r8+192]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+192]
vpmuldq ymm12,ymm1,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm1,ymm1,ymm12
vpsrlq ymm1,ymm1,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm1,ymm1,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmuldq ymm1,ymm1,YMMWORD PTR [r8+256]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+288]
vpmuldq ymm12,ymm1,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm1,ymm1,ymm12
vpsrlq ymm1,ymm1,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm1,ymm1,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpslld ymm2,ymm1,23
vpsubd ymm0,ymm0,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpslld ymm2,ymm1,23
vpsubd ymm3,ymm3,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm1,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm1
add rdx,128
add r8,384
sub eax,1
jne mb_ntt_r4_mont_4
vzeroupper
ret
.globl mb_inv_r4_mont
.p2align 6
mb_inv_r4_mont:
lea r8,[rip+TB_mb_inv_r4_mont]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov eax,4236238847
vmovd xmm14,eax
vpbroadcastd ymm14,xmm14
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_r4_mont_5:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vperm2i128 ymm3,ymm0,ymm1,0x31
vperm2i128 ymm0,ymm0,ymm1,0x20
vshufps ymm1,ymm0,ymm3,0xDD
vshufps ymm0,ymm0,ymm3,0x88
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm3,ymm3,YMMWORD PTR [r8+0]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vpmuldq ymm12,ymm3,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm3,ymm3,ymm12
vpsrlq ymm3,ymm3,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm3,ymm3,ymm13
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm3,ymm3,YMMWORD PTR [r8+128]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+128]
vpmuldq ymm12,ymm3,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm3,ymm3,ymm12
vpsrlq ymm3,ymm3,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm3,ymm3,ymm13
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm1
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vperm2i128 ymm3,ymm0,ymm1,0x31
vperm2i128 ymm0,ymm0,ymm1,0x20
vshufps ymm1,ymm0,ymm3,0xDD
vshufps ymm0,ymm0,ymm3,0x88
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm3,ymm3,YMMWORD PTR [r8+192]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vpmuldq ymm12,ymm3,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm3,ymm3,ymm12
vpsrlq ymm3,ymm3,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm3,ymm3,ymm13
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm3,ymm3,YMMWORD PTR [r8+320]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+320]
vpmuldq ymm12,ymm3,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm3,ymm3,ymm12
vpsrlq ymm3,ymm3,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm3,ymm3,ymm13
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm1
add rdx,128
add r8,384
sub eax,1
jne mb_inv_r4_mont_5
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_r4_mont_6:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm3,ymm3,YMMWORD PTR [r8+0]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+0]
vpmuldq ymm12,ymm3,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm3,ymm3,ymm12
vpsrlq ymm3,ymm3,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm3,ymm3,ymm13
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm3,ymm3,YMMWORD PTR [r8+64]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+64]
vpmuldq ymm12,ymm3,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm3,ymm3,ymm12
vpsrlq ymm3,ymm3,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm3,ymm3,ymm13
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm3,ymm3,YMMWORD PTR [r8+128]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+128]
vpmuldq ymm12,ymm3,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm3,ymm3,ymm12
vpsrlq ymm3,ymm3,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm3,ymm3,ymm13
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm3,ymm3,YMMWORD PTR [r8+192]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+192]
vpmuldq ymm12,ymm3,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm3,ymm3,ymm12
vpsrlq ymm3,ymm3,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm3,ymm3,ymm13
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,256
sub eax,1
jne mb_inv_r4_mont_6
mov rdx,rdi
mov eax,4
.p2align 4
mb_inv_r4_mont_8:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_inv_r4_mont_7:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vpsubd ymm4,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm4
vpmuldq ymm4,ymm4,ymm5
vpmuldq ymm13,ymm13,ymm5
vpmuldq ymm12,ymm4,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm4,ymm4,ymm12
vpsrlq ymm4,ymm4,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm4,ymm4,ymm13
vpsubd ymm1,ymm3,ymm2
vpaddd ymm2,ymm2,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm1,ymm1,ymm7
vpmuldq ymm13,ymm13,ymm7
vpmuldq ymm12,ymm1,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm1,ymm1,ymm12
vpsrlq ymm1,ymm1,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm1,ymm1,ymm13
vpsubd ymm3,ymm2,ymm0
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm3,ymm3,ymm9
vpmuldq ymm13,ymm13,ymm9
vpmuldq ymm12,ymm3,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm3,ymm3,ymm12
vpsrlq ymm3,ymm3,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm3,ymm3,ymm13
vpsubd ymm2,ymm1,ymm4
vpaddd ymm4,ymm4,ymm1
vmovshdup ymm13,ymm2
vpmuldq ymm2,ymm2,ymm9
vpmuldq ymm13,ymm13,ymm9
vpmuldq ymm12,ymm2,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm2,ymm2,ymm12
vpsrlq ymm2,ymm2,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm2,ymm2,ymm13
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+64],ymm4
vmovdqu YMMWORD PTR [rdx+128],ymm3
vmovdqu YMMWORD PTR [rdx+192],ymm2
add rdx,32
sub ecx,1
jne mb_inv_r4_mont_7
add rdx,192
add r8,192
sub eax,1
jne mb_inv_r4_mont_8
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_inv_r4_mont_9:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+768]
vpsubd ymm4,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm4
vpmuldq ymm4,ymm4,ymm5
vpmuldq ymm13,ymm13,ymm5
vpmuldq ymm12,ymm4,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm4,ymm4,ymm12
vpsrlq ymm4,ymm4,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm4,ymm4,ymm13
vpsubd ymm1,ymm3,ymm2
vpaddd ymm2,ymm2,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm1,ymm1,ymm7
vpmuldq ymm13,ymm13,ymm7
vpmuldq ymm12,ymm1,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm1,ymm1,ymm12
vpsrlq ymm1,ymm1,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm1,ymm1,ymm13
vpsubd ymm3,ymm2,ymm0
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm3,ymm3,ymm9
vpmuldq ymm13,ymm13,ymm9
vpmuldq ymm12,ymm3,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm3,ymm3,ymm12
vpsrlq ymm3,ymm3,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm3,ymm3,ymm13
vpsubd ymm2,ymm1,ymm4
vpaddd ymm4,ymm4,ymm1
vmovshdup ymm13,ymm2
vpmuldq ymm2,ymm2,ymm9
vpmuldq ymm13,ymm13,ymm9
vpmuldq ymm12,ymm2,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm2,ymm2,ymm12
vpsrlq ymm2,ymm2,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm2,ymm2,ymm13
vmovshdup ymm13,ymm0
vpmuldq ymm0,ymm0,YMMWORD PTR [r8+192]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+192]
vpmuldq ymm12,ymm0,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm0,ymm0,ymm12
vpsrlq ymm0,ymm0,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm0,ymm0,ymm13
vmovshdup ymm13,ymm4
vpmuldq ymm4,ymm4,YMMWORD PTR [r8+192]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+192]
vpmuldq ymm12,ymm4,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm4,ymm4,ymm12
vpsrlq ymm4,ymm4,32
vpmuldq ymm12,ymm13,ymm14
vpmuldq ymm12,ymm12,ymm15
vpaddq ymm13,ymm13,ymm12
vpor ymm4,ymm4,ymm13
vpaddd ymm12,ymm0,ymm15
vpminud ymm0,ymm0,ymm12
vpaddd ymm12,ymm4,ymm15
vpminud ymm4,ymm4,ymm12
vpaddd ymm12,ymm3,ymm15
vpminud ymm3,ymm3,ymm12
vpaddd ymm12,ymm2,ymm15
vpminud ymm2,ymm2,ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+256],ymm4
vmovdqu YMMWORD PTR [rdx+512],ymm3
vmovdqu YMMWORD PTR [rdx+768],ymm2
add rdx,32
sub ecx,1
jne mb_inv_r4_mont_9
vzeroupper
ret
.globl mb_ntt_r4_shoup
.p2align 6
mb_ntt_r4_shoup:
lea r8,[rip+TB_mb_ntt_r4_shoup]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov eax,75423753
vmovd xmm11,eax
vpbroadcastd ymm11,xmm11
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_ntt_r4_shoup_10:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+768]
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+256],ymm3
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+512],ymm4
vmovdqu YMMWORD PTR [rdx+768],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_r4_shoup_10
add r8,192
mov rdx,rdi
mov eax,4
.p2align 4
mb_ntt_r4_shoup_12:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_ntt_r4_shoup_11:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+64],ymm3
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+128],ymm4
vmovdqu YMMWORD PTR [rdx+192],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_r4_shoup_11
add rdx,192
add r8,192
sub eax,1
jne mb_ntt_r4_shoup_12
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_r4_shoup_13:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+160]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+160]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+128]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+224]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+192]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,256
sub eax,1
jne mb_ntt_r4_shoup_13
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_r4_shoup_14:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+32]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+128]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpslld ymm2,ymm1,23
vpsubd ymm0,ymm0,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpslld ymm2,ymm1,23
vpsubd ymm3,ymm3,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm1,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm1
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+192]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+192]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+160]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+256]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+288]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+224]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpslld ymm2,ymm1,23
vpsubd ymm0,ymm0,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpslld ymm2,ymm1,23
vpsubd ymm3,ymm3,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm1,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm1
add rdx,128
add r8,320
sub eax,1
jne mb_ntt_r4_shoup_14
vzeroupper
ret
.globl mb_inv_r4_shoup
.p2align 6
mb_inv_r4_shoup:
lea r8,[rip+TB_mb_inv_r4_shoup]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_r4_shoup_15:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vperm2i128 ymm3,ymm0,ymm1,0x31
vperm2i128 ymm0,ymm0,ymm1,0x20
vshufps ymm1,ymm0,ymm3,0xDD
vshufps ymm0,ymm0,ymm3,0x88
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+64]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+128]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+128]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+96]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm1
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vperm2i128 ymm3,ymm0,ymm1,0x31
vperm2i128 ymm0,ymm0,ymm1,0x20
vshufps ymm1,ymm0,ymm3,0xDD
vshufps ymm0,ymm0,ymm3,0x88
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+192]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+160]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+288]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+288]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+256]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm1
add rdx,128
add r8,320
sub eax,1
jne mb_inv_r4_shoup_15
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_r4_shoup_16:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+160]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+160]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+128]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+224]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+192]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,256
sub eax,1
jne mb_inv_r4_shoup_16
mov rdx,rdi
mov eax,4
.p2align 4
mb_inv_r4_shoup_18:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_inv_r4_shoup_17:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vpsubd ymm4,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm4
vpmuldq ymm12,ymm4,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm4,ymm4,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm4,ymm4,ymm12
vpsubd ymm1,ymm3,ymm2
vpaddd ymm2,ymm2,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm2,ymm0
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm4
vpaddd ymm4,ymm4,ymm1
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+64],ymm4
vmovdqu YMMWORD PTR [rdx+128],ymm3
vmovdqu YMMWORD PTR [rdx+192],ymm2
add rdx,32
sub ecx,1
jne mb_inv_r4_shoup_17
add rdx,192
add r8,192
sub eax,1
jne mb_inv_r4_shoup_18
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_inv_r4_shoup_19:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+768]
vpsubd ymm4,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm4
vpmuldq ymm12,ymm4,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm4,ymm4,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm4,ymm4,ymm12
vpsubd ymm1,ymm3,ymm2
vpaddd ymm2,ymm2,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm2,ymm0
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm4
vpaddd ymm4,ymm4,ymm1
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vmovshdup ymm13,ymm0
vpmuldq ymm12,ymm0,YMMWORD PTR [r8+224]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm0,ymm0,YMMWORD PTR [r8+192]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm0,ymm0,ymm12
vmovshdup ymm13,ymm4
vpmuldq ymm12,ymm4,YMMWORD PTR [r8+224]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm4,ymm4,YMMWORD PTR [r8+192]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm4,ymm4,ymm12
vpaddd ymm12,ymm0,ymm15
vpminud ymm0,ymm0,ymm12
vpsubd ymm12,ymm0,ymm15
vpminud ymm0,ymm0,ymm12
vpaddd ymm12,ymm4,ymm15
vpminud ymm4,ymm4,ymm12
vpsubd ymm12,ymm4,ymm15
vpminud ymm4,ymm4,ymm12
vpaddd ymm12,ymm3,ymm15
vpminud ymm3,ymm3,ymm12
vpsubd ymm12,ymm3,ymm15
vpminud ymm3,ymm3,ymm12
vpaddd ymm12,ymm2,ymm15
vpminud ymm2,ymm2,ymm12
vpsubd ymm12,ymm2,ymm15
vpminud ymm2,ymm2,ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+256],ymm4
vmovdqu YMMWORD PTR [rdx+512],ymm3
vmovdqu YMMWORD PTR [rdx+768],ymm2
add rdx,32
sub ecx,1
jne mb_inv_r4_shoup_19
vzeroupper
ret
.globl mb_ntt_r4_hyb
.p2align 6
mb_ntt_r4_hyb:
lea r8,[rip+TB_mb_ntt_r4_hyb]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov eax,75423753
vmovd xmm11,eax
vpbroadcastd ymm11,xmm11
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_ntt_r4_hyb_20:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+768]
vmovshdup ymm13,ymm2
vpmulld ymm14,ymm2,ymm6
vpmuldq ymm12,ymm2,ymm5
vpmuldq ymm13,ymm13,ymm5
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm2,ymm12,ymm13
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmulld ymm14,ymm3,ymm6
vpmuldq ymm12,ymm3,ymm5
vpmuldq ymm13,ymm13,ymm5
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm3,ymm12,ymm13
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmulld ymm14,ymm1,ymm8
vpmuldq ymm12,ymm1,ymm7
vpmuldq ymm13,ymm13,ymm7
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm1,ymm12,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+256],ymm3
vmovshdup ymm13,ymm2
vpmulld ymm14,ymm2,ymm10
vpmuldq ymm12,ymm2,ymm9
vpmuldq ymm13,ymm13,ymm9
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm2,ymm12,ymm13
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+512],ymm4
vmovdqu YMMWORD PTR [rdx+768],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_r4_hyb_20
add r8,192
mov rdx,rdi
mov eax,4
.p2align 4
mb_ntt_r4_hyb_22:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_ntt_r4_hyb_21:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vmovshdup ymm13,ymm2
vpmulld ymm14,ymm2,ymm6
vpmuldq ymm12,ymm2,ymm5
vpmuldq ymm13,ymm13,ymm5
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm2,ymm12,ymm13
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmulld ymm14,ymm3,ymm6
vpmuldq ymm12,ymm3,ymm5
vpmuldq ymm13,ymm13,ymm5
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm3,ymm12,ymm13
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmulld ymm14,ymm1,ymm8
vpmuldq ymm12,ymm1,ymm7
vpmuldq ymm13,ymm13,ymm7
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm1,ymm12,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+64],ymm3
vmovshdup ymm13,ymm2
vpmulld ymm14,ymm2,ymm10
vpmuldq ymm12,ymm2,ymm9
vpmuldq ymm13,ymm13,ymm9
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm2,ymm12,ymm13
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+128],ymm4
vmovdqu YMMWORD PTR [rdx+192],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_r4_hyb_21
add rdx,192
add r8,192
sub eax,1
jne mb_ntt_r4_hyb_22
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_r4_hyb_23:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovshdup ymm13,ymm1
vpmulld ymm14,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+0]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+0]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm1,ymm12,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vmovshdup ymm13,ymm1
vpmulld ymm14,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+64]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+64]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm1,ymm12,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vmovshdup ymm13,ymm1
vpmulld ymm14,ymm1,YMMWORD PTR [r8+160]
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+128]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+128]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm1,ymm12,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vmovshdup ymm13,ymm1
vpmulld ymm14,ymm1,YMMWORD PTR [r8+224]
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+192]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+192]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm1,ymm12,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,256
sub eax,1
jne mb_ntt_r4_hyb_23
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_r4_hyb_24:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+32]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmulld ymm14,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+0]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+0]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm1,ymm12,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmulld ymm14,ymm1,YMMWORD PTR [r8+128]
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+64]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm1,ymm12,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpslld ymm2,ymm1,23
vpsubd ymm0,ymm0,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpslld ymm2,ymm1,23
vpsubd ymm3,ymm3,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm1,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm1
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmulld ymm14,ymm1,YMMWORD PTR [r8+224]
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+192]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+192]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm1,ymm12,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmulld ymm14,ymm1,YMMWORD PTR [r8+320]
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+256]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+288]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm1,ymm12,ymm13
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpslld ymm2,ymm1,23
vpsubd ymm0,ymm0,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpslld ymm2,ymm1,23
vpsubd ymm3,ymm3,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm1,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm1
add rdx,128
add r8,384
sub eax,1
jne mb_ntt_r4_hyb_24
vzeroupper
ret
.globl mb_inv_r4_hyb
.p2align 6
mb_inv_r4_hyb:
lea r8,[rip+TB_mb_inv_r4_hyb]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_r4_hyb_25:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vperm2i128 ymm3,ymm0,ymm1,0x31
vperm2i128 ymm0,ymm0,ymm1,0x20
vshufps ymm1,ymm0,ymm3,0xDD
vshufps ymm0,ymm0,ymm3,0x88
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmulld ymm14,ymm3,YMMWORD PTR [r8+64]
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+0]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm3,ymm12,ymm13
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmulld ymm14,ymm3,YMMWORD PTR [r8+160]
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+128]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+128]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm3,ymm12,ymm13
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm1
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vperm2i128 ymm3,ymm0,ymm1,0x31
vperm2i128 ymm0,ymm0,ymm1,0x20
vshufps ymm1,ymm0,ymm3,0xDD
vshufps ymm0,ymm0,ymm3,0x88
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmulld ymm14,ymm3,YMMWORD PTR [r8+256]
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+192]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm3,ymm12,ymm13
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmulld ymm14,ymm3,YMMWORD PTR [r8+352]
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+320]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+320]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm3,ymm12,ymm13
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm1
add rdx,128
add r8,384
sub eax,1
jne mb_inv_r4_hyb_25
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_r4_hyb_26:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmulld ymm14,ymm3,YMMWORD PTR [r8+32]
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+0]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+0]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm3,ymm12,ymm13
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmulld ymm14,ymm3,YMMWORD PTR [r8+96]
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+64]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+64]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm3,ymm12,ymm13
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmulld ymm14,ymm3,YMMWORD PTR [r8+160]
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+128]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+128]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm3,ymm12,ymm13
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmulld ymm14,ymm3,YMMWORD PTR [r8+224]
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+192]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+192]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm3,ymm12,ymm13
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,256
sub eax,1
jne mb_inv_r4_hyb_26
mov rdx,rdi
mov eax,4
.p2align 4
mb_inv_r4_hyb_28:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_inv_r4_hyb_27:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vpsubd ymm4,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm4
vpmulld ymm14,ymm4,ymm6
vpmuldq ymm12,ymm4,ymm5
vpmuldq ymm13,ymm13,ymm5
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm4,ymm12,ymm13
vpsubd ymm1,ymm3,ymm2
vpaddd ymm2,ymm2,ymm3
vmovshdup ymm13,ymm1
vpmulld ymm14,ymm1,ymm8
vpmuldq ymm12,ymm1,ymm7
vpmuldq ymm13,ymm13,ymm7
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm1,ymm12,ymm13
vpsubd ymm3,ymm2,ymm0
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmulld ymm14,ymm3,ymm10
vpmuldq ymm12,ymm3,ymm9
vpmuldq ymm13,ymm13,ymm9
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm3,ymm12,ymm13
vpsubd ymm2,ymm1,ymm4
vpaddd ymm4,ymm4,ymm1
vmovshdup ymm13,ymm2
vpmulld ymm14,ymm2,ymm10
vpmuldq ymm12,ymm2,ymm9
vpmuldq ymm13,ymm13,ymm9
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm2,ymm12,ymm13
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+64],ymm4
vmovdqu YMMWORD PTR [rdx+128],ymm3
vmovdqu YMMWORD PTR [rdx+192],ymm2
add rdx,32
sub ecx,1
jne mb_inv_r4_hyb_27
add rdx,192
add r8,192
sub eax,1
jne mb_inv_r4_hyb_28
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_inv_r4_hyb_29:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+768]
vpsubd ymm4,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm4
vpmulld ymm14,ymm4,ymm6
vpmuldq ymm12,ymm4,ymm5
vpmuldq ymm13,ymm13,ymm5
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm4,ymm12,ymm13
vpsubd ymm1,ymm3,ymm2
vpaddd ymm2,ymm2,ymm3
vmovshdup ymm13,ymm1
vpmulld ymm14,ymm1,ymm8
vpmuldq ymm12,ymm1,ymm7
vpmuldq ymm13,ymm13,ymm7
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm1,ymm12,ymm13
vpsubd ymm3,ymm2,ymm0
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmulld ymm14,ymm3,ymm10
vpmuldq ymm12,ymm3,ymm9
vpmuldq ymm13,ymm13,ymm9
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm3,ymm12,ymm13
vpsubd ymm2,ymm1,ymm4
vpaddd ymm4,ymm4,ymm1
vmovshdup ymm13,ymm2
vpmulld ymm14,ymm2,ymm10
vpmuldq ymm12,ymm2,ymm9
vpmuldq ymm13,ymm13,ymm9
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm2,ymm12,ymm13
vmovshdup ymm13,ymm0
vpmulld ymm14,ymm0,YMMWORD PTR [r8+224]
vpmuldq ymm12,ymm0,YMMWORD PTR [r8+192]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+192]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm0,ymm12,ymm13
vmovshdup ymm13,ymm4
vpmulld ymm14,ymm4,YMMWORD PTR [r8+224]
vpmuldq ymm12,ymm4,YMMWORD PTR [r8+192]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+192]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vmovshdup ymm13,ymm14
vpmuldq ymm14,ymm14,ymm15
vpmuldq ymm13,ymm13,ymm15
vmovshdup ymm14,ymm14
vpblendd ymm13,ymm14,ymm13,0xAA
vpsubd ymm4,ymm12,ymm13
vpaddd ymm12,ymm0,ymm15
vpminud ymm0,ymm0,ymm12
vpaddd ymm12,ymm4,ymm15
vpminud ymm4,ymm4,ymm12
vpaddd ymm12,ymm3,ymm15
vpminud ymm3,ymm3,ymm12
vpaddd ymm12,ymm2,ymm15
vpminud ymm2,ymm2,ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+256],ymm4
vmovdqu YMMWORD PTR [rdx+512],ymm3
vmovdqu YMMWORD PTR [rdx+768],ymm2
add rdx,32
sub ecx,1
jne mb_inv_r4_hyb_29
vzeroupper
ret
.globl mb_ntt_Sa0
.p2align 6
mb_ntt_Sa0:
lea r8,[rip+TB_mb_ntt_Sa0]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov eax,75423753
vmovd xmm11,eax
vpbroadcastd ymm11,xmm11
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_ntt_Sa0_30:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+768]
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+256],ymm3
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+512],ymm4
vmovdqu YMMWORD PTR [rdx+768],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_Sa0_30
add r8,192
mov rdx,rdi
mov eax,4
.p2align 4
mb_ntt_Sa0_32:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_ntt_Sa0_31:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+64],ymm3
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+128],ymm4
vmovdqu YMMWORD PTR [rdx+192],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_Sa0_31
add rdx,192
add r8,192
sub eax,1
jne mb_ntt_Sa0_32
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sa0_33:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+160]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+160]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+128]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+224]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+192]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,256
sub eax,1
jne mb_ntt_Sa0_33
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sa0_34:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+32]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+128]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpslld ymm2,ymm1,23
vpsubd ymm0,ymm0,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpslld ymm2,ymm1,23
vpsubd ymm3,ymm3,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm1,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm1
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+192]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+192]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+160]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+256]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+288]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+224]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpslld ymm2,ymm1,23
vpsubd ymm0,ymm0,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpslld ymm2,ymm1,23
vpsubd ymm3,ymm3,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm1,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm1
add rdx,128
add r8,320
sub eax,1
jne mb_ntt_Sa0_34
vzeroupper
ret
.globl mb_ntt_Sb0
.p2align 6
mb_ntt_Sb0:
lea r8,[rip+TB_mb_ntt_Sb0]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov eax,75423753
vmovd xmm11,eax
vpbroadcastd ymm11,xmm11
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_ntt_Sb0_35:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+768]
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+256],ymm3
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+512],ymm4
vmovdqu YMMWORD PTR [rdx+768],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_Sb0_35
add r8,192
mov rdx,rdi
mov eax,4
.p2align 4
mb_ntt_Sb0_37:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_ntt_Sb0_36:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+64],ymm3
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+128],ymm4
vmovdqu YMMWORD PTR [rdx+192],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_Sb0_36
add rdx,192
add r8,192
sub eax,1
jne mb_ntt_Sb0_37
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sb0_38:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,128
sub eax,1
jne mb_ntt_Sb0_38
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sb0_39:
vmovdqu ymm5,YMMWORD PTR [rdx+0]
vmovdqu ymm6,YMMWORD PTR [rdx+32]
vperm2i128 ymm1,ymm5,ymm6,0x31
vperm2i128 ymm0,ymm5,ymm6,0x20
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm5,YMMWORD PTR [rdx+64]
vmovdqu ymm6,YMMWORD PTR [rdx+96]
vperm2i128 ymm1,ymm5,ymm6,0x31
vperm2i128 ymm0,ymm5,ymm6,0x20
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,128
sub eax,1
jne mb_ntt_Sb0_39
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sb0_40:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+32]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,128
sub eax,1
jne mb_ntt_Sb0_40
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sb0_41:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+32]
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+64]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpslld ymm2,ymm1,23
vpsubd ymm0,ymm0,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpslld ymm2,ymm1,23
vpsubd ymm3,ymm3,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm3,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+128]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+160]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+96]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpslld ymm2,ymm1,23
vpsubd ymm0,ymm0,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpslld ymm2,ymm1,23
vpsubd ymm3,ymm3,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm3,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,192
sub eax,1
jne mb_ntt_Sb0_41
vzeroupper
ret
.globl mb_ntt_Sc0
.p2align 6
mb_ntt_Sc0:
lea r8,[rip+TB_mb_ntt_Sc0]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov eax,75423753
vmovd xmm11,eax
vpbroadcastd ymm11,xmm11
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_ntt_Sc0_42:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+768]
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+256],ymm3
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+512],ymm4
vmovdqu YMMWORD PTR [rdx+768],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_Sc0_42
add r8,192
mov rdx,rdi
mov eax,4
.p2align 4
mb_ntt_Sc0_44:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_ntt_Sc0_43:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+64],ymm3
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+128],ymm4
vmovdqu YMMWORD PTR [rdx+192],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_Sc0_43
add rdx,192
add r8,192
sub eax,1
jne mb_ntt_Sc0_44
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sc0_45:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+160]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+160]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+128]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+224]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+192]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,256
sub eax,1
jne mb_ntt_Sc0_45
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sc0_46:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+32]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,128
sub eax,1
jne mb_ntt_Sc0_46
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sc0_47:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+32]
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+64]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpslld ymm2,ymm1,23
vpsubd ymm0,ymm0,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpslld ymm2,ymm1,23
vpsubd ymm3,ymm3,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm3,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+128]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+160]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+96]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpslld ymm2,ymm1,23
vpsubd ymm0,ymm0,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpslld ymm2,ymm1,23
vpsubd ymm3,ymm3,ymm2
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm3,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,192
sub eax,1
jne mb_ntt_Sc0_47
vzeroupper
ret
.globl mb_ntt_Sa1
.p2align 6
mb_ntt_Sa1:
lea r8,[rip+TB_mb_ntt_Sa1]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov eax,75423753
vmovd xmm11,eax
vpbroadcastd ymm11,xmm11
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_ntt_Sa1_48:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+768]
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+256],ymm3
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+512],ymm4
vmovdqu YMMWORD PTR [rdx+768],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_Sa1_48
add r8,192
mov rdx,rdi
mov eax,4
.p2align 4
mb_ntt_Sa1_50:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_ntt_Sa1_49:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+64],ymm3
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+128],ymm4
vmovdqu YMMWORD PTR [rdx+192],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_Sa1_49
add rdx,192
add r8,192
sub eax,1
jne mb_ntt_Sa1_50
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sa1_51:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+160]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+160]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+128]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+224]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+192]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,256
sub eax,1
jne mb_ntt_Sa1_51
mov rdx,rdi
mov eax,8388607
vmovd xmm10,eax
vpbroadcastd ymm10,xmm10
mov eax,8
.p2align 4
mb_ntt_Sa1_52:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+32]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+128]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpand ymm0,ymm0,ymm10
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpand ymm3,ymm3,ymm10
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm1,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm1
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+192]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+192]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+160]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+256]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+288]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+224]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpand ymm0,ymm0,ymm10
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpand ymm3,ymm3,ymm10
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm1,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm1
add rdx,128
add r8,320
sub eax,1
jne mb_ntt_Sa1_52
vzeroupper
ret
.globl mb_ntt_Sb1
.p2align 6
mb_ntt_Sb1:
lea r8,[rip+TB_mb_ntt_Sb1]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov eax,75423753
vmovd xmm11,eax
vpbroadcastd ymm11,xmm11
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_ntt_Sb1_53:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+768]
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+256],ymm3
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+512],ymm4
vmovdqu YMMWORD PTR [rdx+768],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_Sb1_53
add r8,192
mov rdx,rdi
mov eax,4
.p2align 4
mb_ntt_Sb1_55:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_ntt_Sb1_54:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+64],ymm3
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+128],ymm4
vmovdqu YMMWORD PTR [rdx+192],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_Sb1_54
add rdx,192
add r8,192
sub eax,1
jne mb_ntt_Sb1_55
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sb1_56:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,128
sub eax,1
jne mb_ntt_Sb1_56
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sb1_57:
vmovdqu ymm5,YMMWORD PTR [rdx+0]
vmovdqu ymm6,YMMWORD PTR [rdx+32]
vperm2i128 ymm1,ymm5,ymm6,0x31
vperm2i128 ymm0,ymm5,ymm6,0x20
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm5,YMMWORD PTR [rdx+64]
vmovdqu ymm6,YMMWORD PTR [rdx+96]
vperm2i128 ymm1,ymm5,ymm6,0x31
vperm2i128 ymm0,ymm5,ymm6,0x20
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,128
sub eax,1
jne mb_ntt_Sb1_57
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sb1_58:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+32]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,128
sub eax,1
jne mb_ntt_Sb1_58
mov rdx,rdi
mov eax,8388607
vmovd xmm10,eax
vpbroadcastd ymm10,xmm10
mov eax,8
.p2align 4
mb_ntt_Sb1_59:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+32]
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+64]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpand ymm0,ymm0,ymm10
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpand ymm3,ymm3,ymm10
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm3,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+128]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+160]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+96]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpand ymm0,ymm0,ymm10
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpand ymm3,ymm3,ymm10
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm3,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,192
sub eax,1
jne mb_ntt_Sb1_59
vzeroupper
ret
.globl mb_ntt_Sc1
.p2align 6
mb_ntt_Sc1:
lea r8,[rip+TB_mb_ntt_Sc1]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov eax,75423753
vmovd xmm11,eax
vpbroadcastd ymm11,xmm11
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_ntt_Sc1_60:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+768]
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+256],ymm3
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+512],ymm4
vmovdqu YMMWORD PTR [rdx+768],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_Sc1_60
add r8,192
mov rdx,rdi
mov eax,4
.p2align 4
mb_ntt_Sc1_62:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_ntt_Sc1_61:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm4,ymm0,ymm2
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm3
vpaddd ymm1,ymm1,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+64],ymm3
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vpsubd ymm1,ymm4,ymm2
vpaddd ymm4,ymm4,ymm2
vmovdqu YMMWORD PTR [rdx+128],ymm4
vmovdqu YMMWORD PTR [rdx+192],ymm1
add rdx,32
sub ecx,1
jne mb_ntt_Sc1_61
add rdx,192
add r8,192
sub eax,1
jne mb_ntt_Sc1_62
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sc1_63:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+160]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+160]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+128]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+224]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+192]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,256
sub eax,1
jne mb_ntt_Sc1_63
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sc1_64:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+32]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,128
sub eax,1
jne mb_ntt_Sc1_64
mov rdx,rdi
mov eax,8388607
vmovd xmm10,eax
vpbroadcastd ymm10,xmm10
mov eax,8
.p2align 4
mb_ntt_Sc1_65:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+32]
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+64]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpand ymm0,ymm0,ymm10
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpand ymm3,ymm3,ymm10
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm3,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,YMMWORD PTR [r8+128]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+160]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,YMMWORD PTR [r8+96]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm0,ymm1
vpaddd ymm0,ymm0,ymm1
vpaddd ymm0,ymm0,ymm11
vpsrld ymm1,ymm0,23
vpand ymm0,ymm0,ymm10
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm0,ymm0,ymm1
vpsubd ymm1,ymm0,ymm15
vpminud ymm0,ymm0,ymm1
vpaddd ymm3,ymm3,ymm11
vpsrld ymm1,ymm3,23
vpand ymm3,ymm3,ymm10
vpmaddwd ymm1,ymm1,ymm15
vpsubd ymm3,ymm3,ymm1
vpsubd ymm1,ymm3,ymm15
vpminud ymm3,ymm3,ymm1
vpunpckldq ymm1,ymm0,ymm3
vpunpckhdq ymm2,ymm0,ymm3
vperm2i128 ymm0,ymm1,ymm2,0x20
vperm2i128 ymm3,ymm1,ymm2,0x31
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,192
sub eax,1
jne mb_ntt_Sc1_65
vzeroupper
ret
.globl mb_inv_Sb
.p2align 6
mb_inv_Sb:
lea r8,[rip+TB_mb_inv_Sb]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sb_66:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vperm2i128 ymm3,ymm0,ymm1,0x31
vperm2i128 ymm0,ymm0,ymm1,0x20
vshufps ymm1,ymm0,ymm3,0xDD
vshufps ymm0,ymm0,ymm3,0x88
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+64]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm1
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vperm2i128 ymm3,ymm0,ymm1,0x31
vperm2i128 ymm0,ymm0,ymm1,0x20
vshufps ymm1,ymm0,ymm3,0xDD
vshufps ymm0,ymm0,ymm3,0x88
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+128]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+160]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+96]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm1
add rdx,128
add r8,192
sub eax,1
jne mb_inv_Sb_66
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sb_67:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm1
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm1
add rdx,128
add r8,128
sub eax,1
jne mb_inv_Sb_67
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sb_68:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+160]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+160]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+128]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+224]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+192]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,256
sub eax,1
jne mb_inv_Sb_68
mov rdx,rdi
mov eax,4
.p2align 4
mb_inv_Sb_70:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_inv_Sb_69:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vpsubd ymm4,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm4
vpmuldq ymm12,ymm4,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm4,ymm4,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm4,ymm4,ymm12
vpsubd ymm1,ymm3,ymm2
vpaddd ymm2,ymm2,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm2,ymm0
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm4
vpaddd ymm4,ymm4,ymm1
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+64],ymm4
vmovdqu YMMWORD PTR [rdx+128],ymm3
vmovdqu YMMWORD PTR [rdx+192],ymm2
add rdx,32
sub ecx,1
jne mb_inv_Sb_69
add rdx,192
add r8,192
sub eax,1
jne mb_inv_Sb_70
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_inv_Sb_71:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+768]
vpsubd ymm4,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm4
vpmuldq ymm12,ymm4,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm4,ymm4,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm4,ymm4,ymm12
vpsubd ymm1,ymm3,ymm2
vpaddd ymm2,ymm2,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm2,ymm0
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm4
vpaddd ymm4,ymm4,ymm1
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vmovshdup ymm13,ymm0
vpmuldq ymm12,ymm0,YMMWORD PTR [r8+224]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm0,ymm0,YMMWORD PTR [r8+192]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm0,ymm0,ymm12
vmovshdup ymm13,ymm4
vpmuldq ymm12,ymm4,YMMWORD PTR [r8+224]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm4,ymm4,YMMWORD PTR [r8+192]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm4,ymm4,ymm12
vpaddd ymm12,ymm0,ymm15
vpminud ymm0,ymm0,ymm12
vpsubd ymm12,ymm0,ymm15
vpminud ymm0,ymm0,ymm12
vpaddd ymm12,ymm4,ymm15
vpminud ymm4,ymm4,ymm12
vpsubd ymm12,ymm4,ymm15
vpminud ymm4,ymm4,ymm12
vpaddd ymm12,ymm3,ymm15
vpminud ymm3,ymm3,ymm12
vpsubd ymm12,ymm3,ymm15
vpminud ymm3,ymm3,ymm12
vpaddd ymm12,ymm2,ymm15
vpminud ymm2,ymm2,ymm12
vpsubd ymm12,ymm2,ymm15
vpminud ymm2,ymm2,ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+256],ymm4
vmovdqu YMMWORD PTR [rdx+512],ymm3
vmovdqu YMMWORD PTR [rdx+768],ymm2
add rdx,32
sub ecx,1
jne mb_inv_Sb_71
vzeroupper
ret
.globl mb_inv_Sc
.p2align 6
mb_inv_Sc:
lea r8,[rip+TB_mb_inv_Sc]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sc_72:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vperm2i128 ymm3,ymm0,ymm1,0x31
vperm2i128 ymm0,ymm0,ymm1,0x20
vshufps ymm1,ymm0,ymm3,0xDD
vshufps ymm0,ymm0,ymm3,0x88
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+64]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm1
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vperm2i128 ymm3,ymm0,ymm1,0x31
vperm2i128 ymm0,ymm0,ymm1,0x20
vshufps ymm1,ymm0,ymm3,0xDD
vshufps ymm0,ymm0,ymm3,0x88
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+128]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+160]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+96]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpslldq ymm5,ymm3,4
vpsrldq ymm6,ymm0,4
vpblendd ymm0,ymm0,ymm5,0xAA
vpblendd ymm1,ymm6,ymm3,0xAA
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm1
add rdx,128
add r8,192
sub eax,1
jne mb_inv_Sc_72
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sc_73:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm1
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpunpckhqdq ymm1,ymm0,ymm3
vpunpcklqdq ymm0,ymm0,ymm3
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm1
add rdx,128
add r8,128
sub eax,1
jne mb_inv_Sc_73
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sc_74:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm1
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vperm2i128 ymm1,ymm0,ymm3,0x31
vperm2i128 ymm0,ymm0,ymm3,0x20
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm1
add rdx,128
add r8,128
sub eax,1
jne mb_inv_Sc_74
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sc_75:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+0]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vpsubd ymm3,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,128
sub eax,1
jne mb_inv_Sc_75
mov rdx,rdi
mov eax,4
.p2align 4
mb_inv_Sc_77:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_inv_Sc_76:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vpsubd ymm4,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm4
vpmuldq ymm12,ymm4,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm4,ymm4,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm4,ymm4,ymm12
vpsubd ymm1,ymm3,ymm2
vpaddd ymm2,ymm2,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm2,ymm0
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm4
vpaddd ymm4,ymm4,ymm1
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+64],ymm4
vmovdqu YMMWORD PTR [rdx+128],ymm3
vmovdqu YMMWORD PTR [rdx+192],ymm2
add rdx,32
sub ecx,1
jne mb_inv_Sc_76
add rdx,192
add r8,192
sub eax,1
jne mb_inv_Sc_77
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_inv_Sc_78:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+768]
vpsubd ymm4,ymm1,ymm0
vpaddd ymm0,ymm0,ymm1
vmovshdup ymm13,ymm4
vpmuldq ymm12,ymm4,ymm6
vpmuldq ymm13,ymm13,ymm6
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm4,ymm4,ymm5
vpmulld ymm12,ymm12,ymm15
vpsubd ymm4,ymm4,ymm12
vpsubd ymm1,ymm3,ymm2
vpaddd ymm2,ymm2,ymm3
vmovshdup ymm13,ymm1
vpmuldq ymm12,ymm1,ymm8
vpmuldq ymm13,ymm13,ymm8
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm1,ymm1,ymm7
vpmulld ymm12,ymm12,ymm15
vpsubd ymm1,ymm1,ymm12
vpsubd ymm3,ymm2,ymm0
vpaddd ymm0,ymm0,ymm2
vmovshdup ymm13,ymm3
vpmuldq ymm12,ymm3,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm3,ymm3,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm3,ymm3,ymm12
vpsubd ymm2,ymm1,ymm4
vpaddd ymm4,ymm4,ymm1
vmovshdup ymm13,ymm2
vpmuldq ymm12,ymm2,ymm10
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm2,ymm2,ymm9
vpmulld ymm12,ymm12,ymm15
vpsubd ymm2,ymm2,ymm12
vmovshdup ymm13,ymm0
vpmuldq ymm12,ymm0,YMMWORD PTR [r8+224]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm0,ymm0,YMMWORD PTR [r8+192]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm0,ymm0,ymm12
vmovshdup ymm13,ymm4
vpmuldq ymm12,ymm4,YMMWORD PTR [r8+224]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm13,0xAA
vpmulld ymm4,ymm4,YMMWORD PTR [r8+192]
vpmulld ymm12,ymm12,ymm15
vpsubd ymm4,ymm4,ymm12
vpaddd ymm12,ymm0,ymm15
vpminud ymm0,ymm0,ymm12
vpsubd ymm12,ymm0,ymm15
vpminud ymm0,ymm0,ymm12
vpaddd ymm12,ymm4,ymm15
vpminud ymm4,ymm4,ymm12
vpsubd ymm12,ymm4,ymm15
vpminud ymm4,ymm4,ymm12
vpaddd ymm12,ymm3,ymm15
vpminud ymm3,ymm3,ymm12
vpsubd ymm12,ymm3,ymm15
vpminud ymm3,ymm3,ymm12
vpaddd ymm12,ymm2,ymm15
vpminud ymm2,ymm2,ymm12
vpsubd ymm12,ymm2,ymm15
vpminud ymm2,ymm2,ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+256],ymm4
vmovdqu YMMWORD PTR [rdx+512],ymm3
vmovdqu YMMWORD PTR [rdx+768],ymm2
add rdx,32
sub ecx,1
jne mb_inv_Sc_78
vzeroupper
ret
.globl mb_ntt_Sa1_z
.p2align 6
mb_ntt_Sa1_z:
lea r8,[rip+TB_mb_ntt_Sa1]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov eax,75423753
vmovd xmm11,eax
vpbroadcastd ymm11,xmm11
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_ntt_Sa1_z_48:
vmovdqu ymm0,YMMWORD PTR [rdx+768]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vmovshdup ymm4,ymm0
vpmuldq ymm12,ymm0,ymm6
vpmulld ymm13,ymm0,ymm5
vmovshdup ymm14,ymm2
vpmuldq ymm0,ymm4,ymm6
vpmuldq ymm4,ymm2,ymm6
vpmuldq ymm14,ymm14,ymm6
vpmulld ymm2,ymm2,ymm5
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm0,0xAA
vmovshdup ymm0,ymm4
vpmulld ymm4,ymm12,ymm15
vpblendd ymm12,ymm0,ymm14,0xAA
vpmulld ymm0,ymm12,ymm15
vpsubd ymm14,ymm13,ymm4
vpsubd ymm12,ymm1,ymm14
vpaddd ymm13,ymm1,ymm14
vpsubd ymm4,ymm2,ymm0
vmovshdup ymm1,ymm13
vpmuldq ymm14,ymm13,ymm8
vmovshdup ymm2,ymm12
vpmuldq ymm0,ymm12,ymm10
vpmuldq ymm1,ymm1,ymm8
vpmuldq ymm2,ymm2,ymm10
vpmulld ymm13,ymm13,ymm7
vpmulld ymm12,ymm12,ymm9
vmovshdup ymm14,ymm14
vmovshdup ymm0,ymm0
vpblendd ymm14,ymm14,ymm1,0xAA
vpblendd ymm1,ymm0,ymm2,0xAA
vpsubd ymm0,ymm3,ymm4
vpaddd ymm2,ymm3,ymm4
vpmulld ymm3,ymm14,ymm15
vpmulld ymm4,ymm1,ymm15
vpsubd ymm14,ymm13,ymm3
vpsubd ymm1,ymm12,ymm4
vpsubd ymm13,ymm2,ymm14
vpaddd ymm3,ymm2,ymm14
vpsubd ymm12,ymm0,ymm1
vpaddd ymm4,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm3
vmovdqu YMMWORD PTR [rdx+256],ymm13
vmovdqu YMMWORD PTR [rdx+512],ymm4
vmovdqu YMMWORD PTR [rdx+768],ymm12
add rdx,32
sub ecx,1
jne mb_ntt_Sa1_z_48
add r8,192
mov rdx,rdi
mov eax,4
.p2align 4
mb_ntt_Sa1_z_50:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_ntt_Sa1_z_49:
vmovdqu ymm0,YMMWORD PTR [rdx+192]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vmovshdup ymm4,ymm0
vpmuldq ymm12,ymm0,ymm6
vpmulld ymm13,ymm0,ymm5
vmovshdup ymm14,ymm2
vpmuldq ymm0,ymm4,ymm6
vpmuldq ymm4,ymm2,ymm6
vpmuldq ymm14,ymm14,ymm6
vpmulld ymm2,ymm2,ymm5
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm0,0xAA
vmovshdup ymm0,ymm4
vpmulld ymm4,ymm12,ymm15
vpblendd ymm12,ymm0,ymm14,0xAA
vpmulld ymm0,ymm12,ymm15
vpsubd ymm14,ymm13,ymm4
vpsubd ymm12,ymm1,ymm14
vpaddd ymm13,ymm1,ymm14
vpsubd ymm4,ymm2,ymm0
vmovshdup ymm1,ymm13
vpmuldq ymm14,ymm13,ymm8
vmovshdup ymm2,ymm12
vpmuldq ymm0,ymm12,ymm10
vpmuldq ymm1,ymm1,ymm8
vpmuldq ymm2,ymm2,ymm10
vpmulld ymm13,ymm13,ymm7
vpmulld ymm12,ymm12,ymm9
vmovshdup ymm14,ymm14
vmovshdup ymm0,ymm0
vpblendd ymm14,ymm14,ymm1,0xAA
vpblendd ymm1,ymm0,ymm2,0xAA
vpsubd ymm0,ymm3,ymm4
vpaddd ymm2,ymm3,ymm4
vpmulld ymm3,ymm14,ymm15
vpmulld ymm4,ymm1,ymm15
vpsubd ymm14,ymm13,ymm3
vpsubd ymm1,ymm12,ymm4
vpsubd ymm13,ymm2,ymm14
vpaddd ymm3,ymm2,ymm14
vpsubd ymm12,ymm0,ymm1
vpaddd ymm4,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm3
vmovdqu YMMWORD PTR [rdx+64],ymm13
vmovdqu YMMWORD PTR [rdx+128],ymm4
vmovdqu YMMWORD PTR [rdx+192],ymm12
add rdx,32
sub ecx,1
jne mb_ntt_Sa1_z_49
add rdx,192
add r8,192
sub eax,1
jne mb_ntt_Sa1_z_50
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sa1_z_51:
vmovdqu ymm0,YMMWORD PTR [rdx+32]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vmovdqu ymm2,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+64]
vmovshdup ymm4,ymm0
vpmuldq ymm12,ymm0,YMMWORD PTR [r8+32]
vmovshdup ymm13,ymm1
vpmuldq ymm14,ymm1,YMMWORD PTR [r8+160]
vpmuldq ymm4,ymm4,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+160]
vpmulld ymm0,ymm0,YMMWORD PTR [r8+0]
vpmulld ymm1,ymm1,YMMWORD PTR [r8+128]
vmovshdup ymm12,ymm12
vmovshdup ymm14,ymm14
vpblendd ymm12,ymm12,ymm4,0xAA
vpblendd ymm4,ymm14,ymm13,0xAA
vpmulld ymm14,ymm12,ymm15
vpmulld ymm13,ymm4,ymm15
vpsubd ymm12,ymm0,ymm14
vpsubd ymm4,ymm1,ymm13
vpsubd ymm0,ymm2,ymm12
vpaddd ymm14,ymm2,ymm12
vpsubd ymm1,ymm3,ymm4
vpaddd ymm13,ymm3,ymm4
vperm2i128 ymm2,ymm14,ymm0,0x31
vperm2i128 ymm12,ymm13,ymm1,0x31
vperm2i128 ymm3,ymm14,ymm0,0x20
vperm2i128 ymm4,ymm13,ymm1,0x20
vmovshdup ymm14,ymm2
vpmuldq ymm0,ymm2,YMMWORD PTR [r8+96]
vmovshdup ymm13,ymm12
vpmuldq ymm1,ymm12,YMMWORD PTR [r8+224]
vpmuldq ymm14,ymm14,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vpmulld ymm2,ymm2,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,YMMWORD PTR [r8+192]
vmovshdup ymm0,ymm0
vmovshdup ymm1,ymm1
vpblendd ymm0,ymm0,ymm14,0xAA
vpblendd ymm14,ymm1,ymm13,0xAA
vpmulld ymm1,ymm0,ymm15
vpmulld ymm13,ymm14,ymm15
vpsubd ymm0,ymm2,ymm1
vpsubd ymm14,ymm12,ymm13
vpsubd ymm2,ymm3,ymm0
vpaddd ymm1,ymm3,ymm0
vpsubd ymm12,ymm4,ymm14
vpaddd ymm13,ymm4,ymm14
vmovdqu YMMWORD PTR [rdx+0],ymm1
vmovdqu YMMWORD PTR [rdx+32],ymm2
vmovdqu YMMWORD PTR [rdx+64],ymm13
vmovdqu YMMWORD PTR [rdx+96],ymm12
add rdx,128
add r8,256
sub eax,1
jne mb_ntt_Sa1_z_51
mov rdx,rdi
mov eax,8388607
vmovd xmm10,eax
vpbroadcastd ymm10,xmm10
mov eax,8
.p2align 4
mb_ntt_Sa1_z_52:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpunpckhqdq ymm4,ymm0,ymm1
vpunpckhqdq ymm5,ymm2,ymm3
vpunpcklqdq ymm6,ymm0,ymm1
vpunpcklqdq ymm7,ymm2,ymm3
vmovshdup ymm8,ymm4
vpmuldq ymm9,ymm4,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm5
vpmuldq ymm13,ymm5,YMMWORD PTR [r8+192]
vpmuldq ymm14,ymm8,YMMWORD PTR [r8+32]
vpmuldq ymm0,ymm12,YMMWORD PTR [r8+192]
vpmulld ymm1,ymm4,YMMWORD PTR [r8+0]
vpmulld ymm2,ymm5,YMMWORD PTR [r8+160]
vmovshdup ymm3,ymm9
vmovshdup ymm8,ymm13
vpblendd ymm12,ymm3,ymm14,0xAA
vpblendd ymm4,ymm8,ymm0,0xAA
vpmulld ymm5,ymm12,ymm15
vpmulld ymm9,ymm4,ymm15
vpsubd ymm13,ymm1,ymm5
vpsubd ymm3,ymm2,ymm9
vpaddd ymm14,ymm6,ymm13
vpaddd ymm8,ymm7,ymm3
vpsubd ymm0,ymm6,ymm13
vpsubd ymm12,ymm7,ymm3
vpsrldq ymm4,ymm14,4
vpsrldq ymm1,ymm8,4
vpslldq ymm5,ymm0,4
vpslldq ymm2,ymm12,4
vpblendd ymm9,ymm4,ymm0,0xAA
vpblendd ymm6,ymm1,ymm12,0xAA
vpblendd ymm13,ymm14,ymm5,0xAA
vpblendd ymm7,ymm8,ymm2,0xAA
vmovshdup ymm3,ymm9
vpmuldq ymm4,ymm9,YMMWORD PTR [r8+96]
vmovshdup ymm0,ymm6
vpmuldq ymm1,ymm6,YMMWORD PTR [r8+256]
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+128]
vpmuldq ymm14,ymm0,YMMWORD PTR [r8+288]
vpmulld ymm5,ymm9,YMMWORD PTR [r8+64]
vpmulld ymm8,ymm6,YMMWORD PTR [r8+224]
vmovshdup ymm2,ymm4
vmovshdup ymm3,ymm1
vpblendd ymm0,ymm2,ymm12,0xAA
vpblendd ymm9,ymm3,ymm14,0xAA
vpmulld ymm6,ymm0,ymm15
vpmulld ymm4,ymm9,ymm15
vpsubd ymm1,ymm5,ymm6
vpsubd ymm2,ymm8,ymm4
vpsubd ymm12,ymm13,ymm1
vpaddd ymm3,ymm13,ymm1
vpsubd ymm14,ymm7,ymm2
vpaddd ymm0,ymm7,ymm2
vpaddd ymm9,ymm3,ymm11
vpaddd ymm5,ymm12,ymm11
vpaddd ymm6,ymm0,ymm11
vpaddd ymm8,ymm14,ymm11
vpsrld ymm4,ymm9,23
vpsrld ymm13,ymm5,23
vpsrld ymm1,ymm6,23
vpsrld ymm7,ymm8,23
vpmaddwd ymm2,ymm4,ymm15
vpmaddwd ymm3,ymm13,ymm15
vpmaddwd ymm12,ymm1,ymm15
vpmaddwd ymm0,ymm7,ymm15
vpand ymm14,ymm9,ymm10
vpand ymm4,ymm5,ymm10
vpand ymm13,ymm6,ymm10
vpand ymm1,ymm8,ymm10
vpsubd ymm7,ymm14,ymm2
vpsubd ymm9,ymm4,ymm3
vpsubd ymm5,ymm13,ymm12
vpsubd ymm6,ymm1,ymm0
vpsubd ymm8,ymm7,ymm15
vpsubd ymm14,ymm9,ymm15
vpsubd ymm2,ymm5,ymm15
vpsubd ymm4,ymm6,ymm15
vpminud ymm3,ymm7,ymm8
vpminud ymm13,ymm9,ymm14
vpminud ymm12,ymm5,ymm2
vpminud ymm1,ymm6,ymm4
vpunpckldq ymm0,ymm3,ymm13
vpunpckhdq ymm7,ymm3,ymm13
vpunpckldq ymm8,ymm12,ymm1
vpunpckhdq ymm9,ymm12,ymm1
vperm2i128 ymm14,ymm0,ymm7,0x20
vperm2i128 ymm5,ymm0,ymm7,0x31
vperm2i128 ymm2,ymm8,ymm9,0x20
vperm2i128 ymm6,ymm8,ymm9,0x31
vmovdqu YMMWORD PTR [rdx+0],ymm14
vmovdqu YMMWORD PTR [rdx+32],ymm5
vmovdqu YMMWORD PTR [rdx+64],ymm2
vmovdqu YMMWORD PTR [rdx+96],ymm6
add rdx,128
add r8,320
sub eax,1
jne mb_ntt_Sa1_z_52
vzeroupper
ret
.globl mb_ntt_Sa1_m
.p2align 6
mb_ntt_Sa1_m:
lea r8,[rip+TB_mb_ntt_Sa1]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov eax,75423753
vmovd xmm11,eax
vpbroadcastd ymm11,xmm11
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_ntt_Sa1_m_48:
vmovdqu ymm0,YMMWORD PTR [rdx+768]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vpmuldq ymm4,ymm0,ymm6
vmovshdup ymm12,ymm0
vpmulld ymm13,ymm0,ymm5
vmovshdup ymm14,ymm2
vpmuldq ymm0,ymm12,ymm6
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm14,ymm14,ymm6
vpmulld ymm2,ymm2,ymm5
vmovshdup ymm4,ymm4
vpblendd ymm4,ymm4,ymm0,0xAA
vmovshdup ymm0,ymm12
vpmulld ymm12,ymm4,ymm15
vpblendd ymm4,ymm0,ymm14,0xAA
vpmulld ymm0,ymm4,ymm15
vpsubd ymm14,ymm13,ymm12
vpsubd ymm4,ymm1,ymm14
vpaddd ymm13,ymm1,ymm14
vpsubd ymm12,ymm2,ymm0
vmovshdup ymm1,ymm4
vpmuldq ymm14,ymm13,ymm8
vpmuldq ymm2,ymm4,ymm10
vmovshdup ymm0,ymm13
vpmuldq ymm1,ymm1,ymm10
vpmuldq ymm0,ymm0,ymm8
vpmulld ymm4,ymm4,ymm9
vpmulld ymm13,ymm13,ymm7
vmovshdup ymm2,ymm2
vmovshdup ymm14,ymm14
vpblendd ymm2,ymm2,ymm1,0xAA
vpblendd ymm1,ymm14,ymm0,0xAA
vpsubd ymm14,ymm3,ymm12
vpaddd ymm0,ymm3,ymm12
vpmulld ymm3,ymm2,ymm15
vpmulld ymm12,ymm1,ymm15
vpsubd ymm2,ymm4,ymm3
vpsubd ymm1,ymm13,ymm12
vpaddd ymm4,ymm0,ymm1
vpsubd ymm3,ymm14,ymm2
vpsubd ymm13,ymm0,ymm1
vpaddd ymm12,ymm14,ymm2
vmovdqu YMMWORD PTR [rdx+512],ymm12
vmovdqu YMMWORD PTR [rdx+768],ymm3
vmovdqu YMMWORD PTR [rdx+0],ymm4
vmovdqu YMMWORD PTR [rdx+256],ymm13
add rdx,32
sub ecx,1
jne mb_ntt_Sa1_m_48
add r8,192
mov rdx,rdi
mov eax,4
.p2align 4
mb_ntt_Sa1_m_50:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_ntt_Sa1_m_49:
vmovdqu ymm0,YMMWORD PTR [rdx+192]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vpmuldq ymm4,ymm0,ymm6
vmovshdup ymm12,ymm0
vpmulld ymm13,ymm0,ymm5
vmovshdup ymm14,ymm2
vpmuldq ymm0,ymm12,ymm6
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm14,ymm14,ymm6
vpmulld ymm2,ymm2,ymm5
vmovshdup ymm4,ymm4
vpblendd ymm4,ymm4,ymm0,0xAA
vmovshdup ymm0,ymm12
vpmulld ymm12,ymm4,ymm15
vpblendd ymm4,ymm0,ymm14,0xAA
vpmulld ymm0,ymm4,ymm15
vpsubd ymm14,ymm13,ymm12
vpsubd ymm4,ymm1,ymm14
vpaddd ymm13,ymm1,ymm14
vpsubd ymm12,ymm2,ymm0
vmovshdup ymm1,ymm4
vpmuldq ymm14,ymm13,ymm8
vpmuldq ymm2,ymm4,ymm10
vmovshdup ymm0,ymm13
vpmuldq ymm1,ymm1,ymm10
vpmuldq ymm0,ymm0,ymm8
vpmulld ymm4,ymm4,ymm9
vpmulld ymm13,ymm13,ymm7
vmovshdup ymm2,ymm2
vmovshdup ymm14,ymm14
vpblendd ymm2,ymm2,ymm1,0xAA
vpblendd ymm1,ymm14,ymm0,0xAA
vpsubd ymm14,ymm3,ymm12
vpaddd ymm0,ymm3,ymm12
vpmulld ymm3,ymm2,ymm15
vpmulld ymm12,ymm1,ymm15
vpsubd ymm2,ymm4,ymm3
vpsubd ymm1,ymm13,ymm12
vpaddd ymm4,ymm0,ymm1
vpsubd ymm3,ymm14,ymm2
vpsubd ymm13,ymm0,ymm1
vpaddd ymm12,ymm14,ymm2
vmovdqu YMMWORD PTR [rdx+128],ymm12
vmovdqu YMMWORD PTR [rdx+192],ymm3
vmovdqu YMMWORD PTR [rdx+0],ymm4
vmovdqu YMMWORD PTR [rdx+64],ymm13
add rdx,32
sub ecx,1
jne mb_ntt_Sa1_m_49
add rdx,192
add r8,192
sub eax,1
jne mb_ntt_Sa1_m_50
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sa1_m_51:
vmovdqu ymm0,YMMWORD PTR [rdx+32]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vmovdqu ymm2,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+64]
vmovshdup ymm4,ymm0
vpmuldq ymm12,ymm0,YMMWORD PTR [r8+32]
vmovshdup ymm13,ymm1
vpmuldq ymm14,ymm1,YMMWORD PTR [r8+160]
vpmuldq ymm4,ymm4,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+160]
vpmulld ymm0,ymm0,YMMWORD PTR [r8+0]
vpmulld ymm1,ymm1,YMMWORD PTR [r8+128]
vmovshdup ymm12,ymm12
vmovshdup ymm14,ymm14
vpblendd ymm12,ymm12,ymm4,0xAA
vpblendd ymm4,ymm14,ymm13,0xAA
vpmulld ymm14,ymm12,ymm15
vpmulld ymm13,ymm4,ymm15
vpsubd ymm12,ymm0,ymm14
vpsubd ymm4,ymm1,ymm13
vpsubd ymm0,ymm2,ymm12
vpaddd ymm14,ymm2,ymm12
vpsubd ymm1,ymm3,ymm4
vpaddd ymm13,ymm3,ymm4
vperm2i128 ymm2,ymm14,ymm0,0x31
vperm2i128 ymm12,ymm13,ymm1,0x31
vperm2i128 ymm3,ymm14,ymm0,0x20
vperm2i128 ymm4,ymm13,ymm1,0x20
vmovshdup ymm14,ymm2
vpmuldq ymm0,ymm2,YMMWORD PTR [r8+96]
vmovshdup ymm13,ymm12
vpmuldq ymm1,ymm12,YMMWORD PTR [r8+224]
vpmuldq ymm14,ymm14,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vpmulld ymm2,ymm2,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,YMMWORD PTR [r8+192]
vmovshdup ymm0,ymm0
vmovshdup ymm1,ymm1
vpblendd ymm0,ymm0,ymm14,0xAA
vpblendd ymm14,ymm1,ymm13,0xAA
vpmulld ymm1,ymm0,ymm15
vpmulld ymm13,ymm14,ymm15
vpsubd ymm0,ymm2,ymm1
vpsubd ymm14,ymm12,ymm13
vpsubd ymm2,ymm3,ymm0
vpaddd ymm1,ymm3,ymm0
vpsubd ymm12,ymm4,ymm14
vpaddd ymm13,ymm4,ymm14
vmovdqu YMMWORD PTR [rdx+0],ymm1
vmovdqu YMMWORD PTR [rdx+32],ymm2
vmovdqu YMMWORD PTR [rdx+64],ymm13
vmovdqu YMMWORD PTR [rdx+96],ymm12
add rdx,128
add r8,256
sub eax,1
jne mb_ntt_Sa1_m_51
mov rdx,rdi
mov eax,8388607
vmovd xmm10,eax
vpbroadcastd ymm10,xmm10
mov eax,8
.p2align 4
mb_ntt_Sa1_m_52:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpunpckhqdq ymm4,ymm0,ymm1
vpunpckhqdq ymm5,ymm2,ymm3
vpunpcklqdq ymm6,ymm0,ymm1
vpunpcklqdq ymm7,ymm2,ymm3
vmovshdup ymm8,ymm4
vpmuldq ymm9,ymm4,YMMWORD PTR [r8+32]
vmovshdup ymm12,ymm5
vpmuldq ymm13,ymm5,YMMWORD PTR [r8+192]
vpmuldq ymm14,ymm8,YMMWORD PTR [r8+32]
vpmuldq ymm0,ymm12,YMMWORD PTR [r8+192]
vpmulld ymm1,ymm4,YMMWORD PTR [r8+0]
vpmulld ymm2,ymm5,YMMWORD PTR [r8+160]
vmovshdup ymm3,ymm9
vmovshdup ymm8,ymm13
vpblendd ymm12,ymm3,ymm14,0xAA
vpblendd ymm4,ymm8,ymm0,0xAA
vpmulld ymm5,ymm12,ymm15
vpmulld ymm9,ymm4,ymm15
vpsubd ymm13,ymm1,ymm5
vpsubd ymm3,ymm2,ymm9
vpaddd ymm14,ymm6,ymm13
vpaddd ymm8,ymm7,ymm3
vpsubd ymm0,ymm6,ymm13
vpsubd ymm12,ymm7,ymm3
vpsrldq ymm4,ymm14,4
vpsrldq ymm1,ymm8,4
vpslldq ymm5,ymm0,4
vpslldq ymm2,ymm12,4
vpblendd ymm9,ymm4,ymm0,0xAA
vpblendd ymm6,ymm1,ymm12,0xAA
vpblendd ymm13,ymm14,ymm5,0xAA
vpblendd ymm7,ymm8,ymm2,0xAA
vmovshdup ymm3,ymm9
vpmuldq ymm4,ymm9,YMMWORD PTR [r8+96]
vmovshdup ymm0,ymm6
vpmuldq ymm1,ymm6,YMMWORD PTR [r8+256]
vpmuldq ymm12,ymm3,YMMWORD PTR [r8+128]
vpmuldq ymm14,ymm0,YMMWORD PTR [r8+288]
vpmulld ymm5,ymm9,YMMWORD PTR [r8+64]
vpmulld ymm8,ymm6,YMMWORD PTR [r8+224]
vmovshdup ymm2,ymm4
vmovshdup ymm3,ymm1
vpblendd ymm0,ymm2,ymm12,0xAA
vpblendd ymm9,ymm3,ymm14,0xAA
vpmulld ymm6,ymm0,ymm15
vpmulld ymm4,ymm9,ymm15
vpsubd ymm1,ymm5,ymm6
vpsubd ymm2,ymm8,ymm4
vpsubd ymm12,ymm13,ymm1
vpaddd ymm3,ymm13,ymm1
vpsubd ymm14,ymm7,ymm2
vpaddd ymm0,ymm7,ymm2
vpaddd ymm9,ymm3,ymm11
vpaddd ymm5,ymm12,ymm11
vpaddd ymm6,ymm0,ymm11
vpaddd ymm8,ymm14,ymm11
vpsrld ymm4,ymm9,23
vpsrld ymm13,ymm5,23
vpsrld ymm1,ymm6,23
vpsrld ymm7,ymm8,23
vpmaddwd ymm2,ymm4,ymm15
vpmaddwd ymm3,ymm13,ymm15
vpmaddwd ymm12,ymm1,ymm15
vpmaddwd ymm0,ymm7,ymm15
vpand ymm14,ymm9,ymm10
vpand ymm4,ymm5,ymm10
vpand ymm13,ymm6,ymm10
vpand ymm1,ymm8,ymm10
vpsubd ymm7,ymm14,ymm2
vpsubd ymm9,ymm4,ymm3
vpsubd ymm5,ymm13,ymm12
vpsubd ymm6,ymm1,ymm0
vpsubd ymm8,ymm7,ymm15
vpsubd ymm14,ymm9,ymm15
vpsubd ymm2,ymm5,ymm15
vpsubd ymm4,ymm6,ymm15
vpminud ymm3,ymm7,ymm8
vpminud ymm13,ymm9,ymm14
vpminud ymm12,ymm5,ymm2
vpminud ymm1,ymm6,ymm4
vpunpckldq ymm0,ymm3,ymm13
vpunpckhdq ymm7,ymm3,ymm13
vpunpckldq ymm8,ymm12,ymm1
vpunpckhdq ymm9,ymm12,ymm1
vperm2i128 ymm14,ymm0,ymm7,0x20
vperm2i128 ymm5,ymm0,ymm7,0x31
vperm2i128 ymm2,ymm8,ymm9,0x20
vperm2i128 ymm6,ymm8,ymm9,0x31
vmovdqu YMMWORD PTR [rdx+0],ymm14
vmovdqu YMMWORD PTR [rdx+32],ymm5
vmovdqu YMMWORD PTR [rdx+64],ymm2
vmovdqu YMMWORD PTR [rdx+96],ymm6
add rdx,128
add r8,320
sub eax,1
jne mb_ntt_Sa1_m_52
vzeroupper
ret
.globl mb_ntt_Sb1_z
.p2align 6
mb_ntt_Sb1_z:
lea r8,[rip+TB_mb_ntt_Sb1]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov eax,75423753
vmovd xmm11,eax
vpbroadcastd ymm11,xmm11
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_ntt_Sb1_z_53:
vmovdqu ymm0,YMMWORD PTR [rdx+768]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vmovshdup ymm4,ymm0
vpmuldq ymm12,ymm0,ymm6
vpmulld ymm13,ymm0,ymm5
vmovshdup ymm14,ymm2
vpmuldq ymm0,ymm4,ymm6
vpmuldq ymm4,ymm2,ymm6
vpmuldq ymm14,ymm14,ymm6
vpmulld ymm2,ymm2,ymm5
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm0,0xAA
vmovshdup ymm0,ymm4
vpmulld ymm4,ymm12,ymm15
vpblendd ymm12,ymm0,ymm14,0xAA
vpmulld ymm0,ymm12,ymm15
vpsubd ymm14,ymm13,ymm4
vpsubd ymm12,ymm1,ymm14
vpaddd ymm13,ymm1,ymm14
vpsubd ymm4,ymm2,ymm0
vmovshdup ymm1,ymm13
vpmuldq ymm14,ymm13,ymm8
vmovshdup ymm2,ymm12
vpmuldq ymm0,ymm12,ymm10
vpmuldq ymm1,ymm1,ymm8
vpmuldq ymm2,ymm2,ymm10
vpmulld ymm13,ymm13,ymm7
vpmulld ymm12,ymm12,ymm9
vmovshdup ymm14,ymm14
vmovshdup ymm0,ymm0
vpblendd ymm14,ymm14,ymm1,0xAA
vpblendd ymm1,ymm0,ymm2,0xAA
vpsubd ymm0,ymm3,ymm4
vpaddd ymm2,ymm3,ymm4
vpmulld ymm3,ymm14,ymm15
vpmulld ymm4,ymm1,ymm15
vpsubd ymm14,ymm13,ymm3
vpsubd ymm1,ymm12,ymm4
vpsubd ymm13,ymm2,ymm14
vpaddd ymm3,ymm2,ymm14
vpsubd ymm12,ymm0,ymm1
vpaddd ymm4,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm3
vmovdqu YMMWORD PTR [rdx+256],ymm13
vmovdqu YMMWORD PTR [rdx+512],ymm4
vmovdqu YMMWORD PTR [rdx+768],ymm12
add rdx,32
sub ecx,1
jne mb_ntt_Sb1_z_53
add r8,192
mov rdx,rdi
mov eax,4
.p2align 4
mb_ntt_Sb1_z_55:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_ntt_Sb1_z_54:
vmovdqu ymm0,YMMWORD PTR [rdx+192]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vmovshdup ymm4,ymm0
vpmuldq ymm12,ymm0,ymm6
vpmulld ymm13,ymm0,ymm5
vmovshdup ymm14,ymm2
vpmuldq ymm0,ymm4,ymm6
vpmuldq ymm4,ymm2,ymm6
vpmuldq ymm14,ymm14,ymm6
vpmulld ymm2,ymm2,ymm5
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm0,0xAA
vmovshdup ymm0,ymm4
vpmulld ymm4,ymm12,ymm15
vpblendd ymm12,ymm0,ymm14,0xAA
vpmulld ymm0,ymm12,ymm15
vpsubd ymm14,ymm13,ymm4
vpsubd ymm12,ymm1,ymm14
vpaddd ymm13,ymm1,ymm14
vpsubd ymm4,ymm2,ymm0
vmovshdup ymm1,ymm13
vpmuldq ymm14,ymm13,ymm8
vmovshdup ymm2,ymm12
vpmuldq ymm0,ymm12,ymm10
vpmuldq ymm1,ymm1,ymm8
vpmuldq ymm2,ymm2,ymm10
vpmulld ymm13,ymm13,ymm7
vpmulld ymm12,ymm12,ymm9
vmovshdup ymm14,ymm14
vmovshdup ymm0,ymm0
vpblendd ymm14,ymm14,ymm1,0xAA
vpblendd ymm1,ymm0,ymm2,0xAA
vpsubd ymm0,ymm3,ymm4
vpaddd ymm2,ymm3,ymm4
vpmulld ymm3,ymm14,ymm15
vpmulld ymm4,ymm1,ymm15
vpsubd ymm14,ymm13,ymm3
vpsubd ymm1,ymm12,ymm4
vpsubd ymm13,ymm2,ymm14
vpaddd ymm3,ymm2,ymm14
vpsubd ymm12,ymm0,ymm1
vpaddd ymm4,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm3
vmovdqu YMMWORD PTR [rdx+64],ymm13
vmovdqu YMMWORD PTR [rdx+128],ymm4
vmovdqu YMMWORD PTR [rdx+192],ymm12
add rdx,32
sub ecx,1
jne mb_ntt_Sb1_z_54
add rdx,192
add r8,192
sub eax,1
jne mb_ntt_Sb1_z_55
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sb1_z_56:
vmovdqu ymm0,YMMWORD PTR [rdx+32]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vmovdqu ymm2,YMMWORD PTR [rdx+0]
vpmuldq ymm3,ymm1,YMMWORD PTR [r8+96]
vmovshdup ymm4,ymm1
vmovshdup ymm12,ymm0
vpmuldq ymm13,ymm0,YMMWORD PTR [r8+32]
vpmuldq ymm14,ymm4,YMMWORD PTR [r8+96]
vpmuldq ymm4,ymm12,YMMWORD PTR [r8+32]
vpmulld ymm12,ymm1,YMMWORD PTR [r8+64]
vpmulld ymm1,ymm0,YMMWORD PTR [r8+0]
vmovshdup ymm0,ymm3
vmovshdup ymm3,ymm13
vpblendd ymm13,ymm3,ymm4,0xAA
vpblendd ymm3,ymm0,ymm14,0xAA
vpmulld ymm4,ymm3,ymm15
vpmulld ymm0,ymm13,ymm15
vpsubd ymm14,ymm12,ymm4
vpsubd ymm3,ymm1,ymm0
vpsubd ymm13,ymm2,ymm3
vpaddd ymm12,ymm2,ymm3
vmovdqu YMMWORD PTR [rdx+32],ymm13
vmovdqu YMMWORD PTR [rdx+0],ymm12
vmovdqu ymm4,YMMWORD PTR [rdx+64]
vpsubd ymm1,ymm4,ymm14
vpaddd ymm0,ymm4,ymm14
vmovdqu YMMWORD PTR [rdx+96],ymm1
vmovdqu YMMWORD PTR [rdx+64],ymm0
add rdx,128
add r8,128
sub eax,1
jne mb_ntt_Sb1_z_56
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sb1_z_57:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vperm2i128 ymm4,ymm0,ymm1,0x31
vperm2i128 ymm5,ymm2,ymm3,0x31
vperm2i128 ymm6,ymm0,ymm1,0x20
vperm2i128 ymm12,ymm2,ymm3,0x20
vmovshdup ymm13,ymm4
vpmuldq ymm14,ymm4,YMMWORD PTR [r8+32]
vmovshdup ymm0,ymm5
vpmuldq ymm1,ymm5,YMMWORD PTR [r8+96]
vpmuldq ymm2,ymm13,YMMWORD PTR [r8+32]
vpmuldq ymm3,ymm0,YMMWORD PTR [r8+96]
vpmulld ymm13,ymm4,YMMWORD PTR [r8+0]
vpmulld ymm0,ymm5,YMMWORD PTR [r8+64]
vmovshdup ymm4,ymm14
vmovshdup ymm5,ymm1
vpblendd ymm14,ymm4,ymm2,0xAA
vpblendd ymm1,ymm5,ymm3,0xAA
vpmulld ymm4,ymm14,ymm15
vpmulld ymm2,ymm1,ymm15
vpsubd ymm5,ymm13,ymm4
vpsubd ymm3,ymm0,ymm2
vpsubd ymm14,ymm6,ymm5
vpaddd ymm1,ymm6,ymm5
vpsubd ymm13,ymm12,ymm3
vpaddd ymm4,ymm12,ymm3
vmovdqu YMMWORD PTR [rdx+0],ymm1
vmovdqu YMMWORD PTR [rdx+32],ymm14
vmovdqu YMMWORD PTR [rdx+64],ymm4
vmovdqu YMMWORD PTR [rdx+96],ymm13
add rdx,128
add r8,128
sub eax,1
jne mb_ntt_Sb1_z_57
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sb1_z_58:
vmovdqu ymm0,YMMWORD PTR [rdx+96]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+32]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vpunpckhqdq ymm4,ymm1,ymm0
vpunpckhqdq ymm12,ymm3,ymm2
vpunpcklqdq ymm13,ymm1,ymm0
vpunpcklqdq ymm14,ymm3,ymm2
vmovshdup ymm1,ymm4
vmovshdup ymm0,ymm12
vpmuldq ymm3,ymm12,YMMWORD PTR [r8+32]
vpmuldq ymm2,ymm4,YMMWORD PTR [r8+96]
vpmuldq ymm1,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm0,ymm0,YMMWORD PTR [r8+32]
vpmulld ymm12,ymm12,YMMWORD PTR [r8+0]
vpmulld ymm4,ymm4,YMMWORD PTR [r8+64]
vmovshdup ymm3,ymm3
vmovshdup ymm2,ymm2
vpblendd ymm2,ymm2,ymm1,0xAA
vpblendd ymm1,ymm3,ymm0,0xAA
vpmulld ymm3,ymm1,ymm15
vpmulld ymm0,ymm2,ymm15
vpsubd ymm1,ymm4,ymm0
vpsubd ymm2,ymm12,ymm3
vpaddd ymm4,ymm13,ymm1
vpsubd ymm0,ymm14,ymm2
vpsubd ymm12,ymm13,ymm1
vpaddd ymm3,ymm14,ymm2
vmovdqu YMMWORD PTR [rdx+96],ymm12
vmovdqu YMMWORD PTR [rdx+64],ymm4
vmovdqu YMMWORD PTR [rdx+0],ymm3
vmovdqu YMMWORD PTR [rdx+32],ymm0
add rdx,128
add r8,128
sub eax,1
jne mb_ntt_Sb1_z_58
mov rdx,rdi
mov eax,8388607
vmovd xmm10,eax
vpbroadcastd ymm10,xmm10
mov eax,8
.p2align 4
mb_ntt_Sb1_z_59:
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+96]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vpsrldq ymm4,ymm3,4
vpsrldq ymm5,ymm0,4
vpslldq ymm6,ymm1,4
vpslldq ymm7,ymm2,4
vpblendd ymm8,ymm5,ymm2,0xAA
vpblendd ymm9,ymm4,ymm1,0xAA
vpblendd ymm12,ymm0,ymm7,0xAA
vpblendd ymm13,ymm3,ymm6,0xAA
vpmuldq ymm14,ymm9,YMMWORD PTR [r8+32]
vmovshdup ymm5,ymm9
vpmuldq ymm2,ymm8,YMMWORD PTR [r8+128]
vmovshdup ymm4,ymm8
vpmuldq ymm1,ymm4,YMMWORD PTR [r8+160]
vpmuldq ymm0,ymm5,YMMWORD PTR [r8+64]
vpmulld ymm7,ymm9,YMMWORD PTR [r8+0]
vpmulld ymm3,ymm8,YMMWORD PTR [r8+96]
vmovshdup ymm6,ymm2
vmovshdup ymm4,ymm14
vpblendd ymm5,ymm6,ymm1,0xAA
vpblendd ymm9,ymm4,ymm0,0xAA
vpmulld ymm8,ymm5,ymm15
vpmulld ymm2,ymm9,ymm15
vpsubd ymm14,ymm3,ymm8
vpsubd ymm6,ymm7,ymm2
vpaddd ymm1,ymm13,ymm6
vpaddd ymm4,ymm12,ymm14
vpsubd ymm0,ymm13,ymm6
vpsubd ymm5,ymm12,ymm14
vpaddd ymm9,ymm4,ymm11
vpaddd ymm3,ymm5,ymm11
vpaddd ymm8,ymm0,ymm11
vpaddd ymm7,ymm1,ymm11
vpsrld ymm2,ymm7,23
vpsrld ymm13,ymm9,23
vpsrld ymm6,ymm8,23
vpsrld ymm12,ymm3,23
vpmaddwd ymm14,ymm12,ymm15
vpmaddwd ymm4,ymm13,ymm15
vpand ymm5,ymm7,ymm10
vpmaddwd ymm0,ymm2,ymm15
vpmaddwd ymm1,ymm6,ymm15
vpand ymm12,ymm3,ymm10
vpand ymm13,ymm9,ymm10
vpand ymm7,ymm8,ymm10
vpsubd ymm2,ymm12,ymm14
vpsubd ymm6,ymm13,ymm4
vpsubd ymm3,ymm5,ymm0
vpsubd ymm9,ymm7,ymm1
vpsubd ymm8,ymm3,ymm15
vpsubd ymm12,ymm2,ymm15
vpsubd ymm14,ymm6,ymm15
vpminud ymm13,ymm3,ymm8
vpminud ymm4,ymm6,ymm14
vpsubd ymm5,ymm9,ymm15
vpminud ymm0,ymm2,ymm12
vpminud ymm7,ymm9,ymm5
vpunpckhdq ymm1,ymm4,ymm0
vpunpckldq ymm3,ymm4,ymm0
vpunpckldq ymm8,ymm13,ymm7
vpunpckhdq ymm6,ymm13,ymm7
vperm2i128 ymm14,ymm3,ymm1,0x20
vperm2i128 ymm2,ymm3,ymm1,0x31
vperm2i128 ymm12,ymm8,ymm6,0x31
vperm2i128 ymm9,ymm8,ymm6,0x20
vmovdqu YMMWORD PTR [rdx+64],ymm14
vmovdqu YMMWORD PTR [rdx+96],ymm2
vmovdqu YMMWORD PTR [rdx+0],ymm9
vmovdqu YMMWORD PTR [rdx+32],ymm12
add rdx,128
add r8,192
sub eax,1
jne mb_ntt_Sb1_z_59
vzeroupper
ret
.globl mb_ntt_Sb1_m
.p2align 6
mb_ntt_Sb1_m:
lea r8,[rip+TB_mb_ntt_Sb1]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov eax,75423753
vmovd xmm11,eax
vpbroadcastd ymm11,xmm11
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_ntt_Sb1_m_53:
vmovdqu ymm0,YMMWORD PTR [rdx+768]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vpmuldq ymm4,ymm0,ymm6
vmovshdup ymm12,ymm0
vpmulld ymm13,ymm0,ymm5
vmovshdup ymm14,ymm2
vpmuldq ymm0,ymm12,ymm6
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm14,ymm14,ymm6
vpmulld ymm2,ymm2,ymm5
vmovshdup ymm4,ymm4
vpblendd ymm4,ymm4,ymm0,0xAA
vmovshdup ymm0,ymm12
vpmulld ymm12,ymm4,ymm15
vpblendd ymm4,ymm0,ymm14,0xAA
vpmulld ymm0,ymm4,ymm15
vpsubd ymm14,ymm13,ymm12
vpsubd ymm4,ymm1,ymm14
vpaddd ymm13,ymm1,ymm14
vpsubd ymm12,ymm2,ymm0
vmovshdup ymm1,ymm4
vpmuldq ymm14,ymm13,ymm8
vpmuldq ymm2,ymm4,ymm10
vmovshdup ymm0,ymm13
vpmuldq ymm1,ymm1,ymm10
vpmuldq ymm0,ymm0,ymm8
vpmulld ymm4,ymm4,ymm9
vpmulld ymm13,ymm13,ymm7
vmovshdup ymm2,ymm2
vmovshdup ymm14,ymm14
vpblendd ymm2,ymm2,ymm1,0xAA
vpblendd ymm1,ymm14,ymm0,0xAA
vpsubd ymm14,ymm3,ymm12
vpaddd ymm0,ymm3,ymm12
vpmulld ymm3,ymm2,ymm15
vpmulld ymm12,ymm1,ymm15
vpsubd ymm2,ymm4,ymm3
vpsubd ymm1,ymm13,ymm12
vpaddd ymm4,ymm0,ymm1
vpsubd ymm3,ymm14,ymm2
vpsubd ymm13,ymm0,ymm1
vpaddd ymm12,ymm14,ymm2
vmovdqu YMMWORD PTR [rdx+512],ymm12
vmovdqu YMMWORD PTR [rdx+768],ymm3
vmovdqu YMMWORD PTR [rdx+0],ymm4
vmovdqu YMMWORD PTR [rdx+256],ymm13
add rdx,32
sub ecx,1
jne mb_ntt_Sb1_m_53
add r8,192
mov rdx,rdi
mov eax,4
.p2align 4
mb_ntt_Sb1_m_55:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_ntt_Sb1_m_54:
vmovdqu ymm0,YMMWORD PTR [rdx+192]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vpmuldq ymm4,ymm0,ymm6
vmovshdup ymm12,ymm0
vpmulld ymm13,ymm0,ymm5
vmovshdup ymm14,ymm2
vpmuldq ymm0,ymm12,ymm6
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm14,ymm14,ymm6
vpmulld ymm2,ymm2,ymm5
vmovshdup ymm4,ymm4
vpblendd ymm4,ymm4,ymm0,0xAA
vmovshdup ymm0,ymm12
vpmulld ymm12,ymm4,ymm15
vpblendd ymm4,ymm0,ymm14,0xAA
vpmulld ymm0,ymm4,ymm15
vpsubd ymm14,ymm13,ymm12
vpsubd ymm4,ymm1,ymm14
vpaddd ymm13,ymm1,ymm14
vpsubd ymm12,ymm2,ymm0
vmovshdup ymm1,ymm4
vpmuldq ymm14,ymm13,ymm8
vpmuldq ymm2,ymm4,ymm10
vmovshdup ymm0,ymm13
vpmuldq ymm1,ymm1,ymm10
vpmuldq ymm0,ymm0,ymm8
vpmulld ymm4,ymm4,ymm9
vpmulld ymm13,ymm13,ymm7
vmovshdup ymm2,ymm2
vmovshdup ymm14,ymm14
vpblendd ymm2,ymm2,ymm1,0xAA
vpblendd ymm1,ymm14,ymm0,0xAA
vpsubd ymm14,ymm3,ymm12
vpaddd ymm0,ymm3,ymm12
vpmulld ymm3,ymm2,ymm15
vpmulld ymm12,ymm1,ymm15
vpsubd ymm2,ymm4,ymm3
vpsubd ymm1,ymm13,ymm12
vpaddd ymm4,ymm0,ymm1
vpsubd ymm3,ymm14,ymm2
vpsubd ymm13,ymm0,ymm1
vpaddd ymm12,ymm14,ymm2
vmovdqu YMMWORD PTR [rdx+128],ymm12
vmovdqu YMMWORD PTR [rdx+192],ymm3
vmovdqu YMMWORD PTR [rdx+0],ymm4
vmovdqu YMMWORD PTR [rdx+64],ymm13
add rdx,32
sub ecx,1
jne mb_ntt_Sb1_m_54
add rdx,192
add r8,192
sub eax,1
jne mb_ntt_Sb1_m_55
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sb1_m_56:
vmovdqu ymm0,YMMWORD PTR [rdx+32]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vmovdqu ymm2,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vpmuldq ymm4,ymm1,YMMWORD PTR [r8+96]
vmovshdup ymm12,ymm0
vpmuldq ymm13,ymm0,YMMWORD PTR [r8+32]
vmovshdup ymm14,ymm1
vpmuldq ymm14,ymm14,YMMWORD PTR [r8+96]
vpmuldq ymm12,ymm12,YMMWORD PTR [r8+32]
vpmulld ymm0,ymm0,YMMWORD PTR [r8+0]
vpmulld ymm1,ymm1,YMMWORD PTR [r8+64]
vmovshdup ymm13,ymm13
vmovshdup ymm4,ymm4
vpblendd ymm13,ymm13,ymm12,0xAA
vpblendd ymm12,ymm4,ymm14,0xAA
vpmulld ymm4,ymm12,ymm15
vpmulld ymm14,ymm13,ymm15
vpsubd ymm12,ymm1,ymm4
vpsubd ymm13,ymm0,ymm14
vpsubd ymm1,ymm3,ymm13
vpaddd ymm4,ymm3,ymm13
vpaddd ymm0,ymm2,ymm12
vpsubd ymm14,ymm2,ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm4
vmovdqu YMMWORD PTR [rdx+96],ymm14
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm1
add rdx,128
add r8,128
sub eax,1
jne mb_ntt_Sb1_m_56
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sb1_m_57:
vmovdqu ymm0,YMMWORD PTR [rdx+96]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+32]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vperm2i128 ymm4,ymm1,ymm0,0x31
vperm2i128 ymm5,ymm3,ymm2,0x31
vperm2i128 ymm6,ymm1,ymm0,0x20
vperm2i128 ymm12,ymm3,ymm2,0x20
vmovshdup ymm13,ymm4
vmovshdup ymm14,ymm5
vpmuldq ymm1,ymm5,YMMWORD PTR [r8+32]
vpmuldq ymm0,ymm4,YMMWORD PTR [r8+96]
vpmuldq ymm3,ymm13,YMMWORD PTR [r8+96]
vpmuldq ymm2,ymm14,YMMWORD PTR [r8+32]
vpmulld ymm13,ymm5,YMMWORD PTR [r8+0]
vpmulld ymm14,ymm4,YMMWORD PTR [r8+64]
vmovshdup ymm5,ymm1
vmovshdup ymm4,ymm0
vpblendd ymm1,ymm4,ymm3,0xAA
vpblendd ymm0,ymm5,ymm2,0xAA
vpmulld ymm4,ymm0,ymm15
vpmulld ymm3,ymm1,ymm15
vpsubd ymm5,ymm14,ymm3
vpsubd ymm2,ymm13,ymm4
vpaddd ymm0,ymm6,ymm5
vpsubd ymm1,ymm12,ymm2
vpsubd ymm14,ymm6,ymm5
vpaddd ymm3,ymm12,ymm2
vmovdqu YMMWORD PTR [rdx+96],ymm14
vmovdqu YMMWORD PTR [rdx+64],ymm0
vmovdqu YMMWORD PTR [rdx+0],ymm3
vmovdqu YMMWORD PTR [rdx+32],ymm1
add rdx,128
add r8,128
sub eax,1
jne mb_ntt_Sb1_m_57
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sb1_m_58:
vmovdqu ymm0,YMMWORD PTR [rdx+96]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+32]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vpunpckhqdq ymm4,ymm1,ymm0
vpunpckhqdq ymm12,ymm3,ymm2
vpunpcklqdq ymm13,ymm1,ymm0
vpunpcklqdq ymm14,ymm3,ymm2
vmovshdup ymm1,ymm4
vmovshdup ymm0,ymm12
vpmuldq ymm3,ymm12,YMMWORD PTR [r8+32]
vpmuldq ymm2,ymm4,YMMWORD PTR [r8+96]
vpmuldq ymm1,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm0,ymm0,YMMWORD PTR [r8+32]
vpmulld ymm12,ymm12,YMMWORD PTR [r8+0]
vpmulld ymm4,ymm4,YMMWORD PTR [r8+64]
vmovshdup ymm3,ymm3
vmovshdup ymm2,ymm2
vpblendd ymm2,ymm2,ymm1,0xAA
vpblendd ymm1,ymm3,ymm0,0xAA
vpmulld ymm3,ymm1,ymm15
vpmulld ymm0,ymm2,ymm15
vpsubd ymm1,ymm4,ymm0
vpsubd ymm2,ymm12,ymm3
vpaddd ymm4,ymm13,ymm1
vpsubd ymm0,ymm14,ymm2
vpsubd ymm12,ymm13,ymm1
vpaddd ymm3,ymm14,ymm2
vmovdqu YMMWORD PTR [rdx+96],ymm12
vmovdqu YMMWORD PTR [rdx+64],ymm4
vmovdqu YMMWORD PTR [rdx+0],ymm3
vmovdqu YMMWORD PTR [rdx+32],ymm0
add rdx,128
add r8,128
sub eax,1
jne mb_ntt_Sb1_m_58
mov rdx,rdi
mov eax,8388607
vmovd xmm10,eax
vpbroadcastd ymm10,xmm10
mov eax,8
.p2align 4
mb_ntt_Sb1_m_59:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+32]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpsrldq ymm4,ymm0,4
vpsrldq ymm5,ymm1,4
vpslldq ymm6,ymm2,4
vpslldq ymm7,ymm3,4
vpblendd ymm8,ymm4,ymm2,0xAA
vpblendd ymm9,ymm5,ymm3,0xAA
vpblendd ymm12,ymm0,ymm6,0xAA
vpblendd ymm13,ymm1,ymm7,0xAA
vmovshdup ymm14,ymm8
vpmuldq ymm4,ymm8,YMMWORD PTR [r8+32]
vmovshdup ymm2,ymm9
vpmuldq ymm5,ymm9,YMMWORD PTR [r8+128]
vpmuldq ymm3,ymm14,YMMWORD PTR [r8+64]
vpmuldq ymm0,ymm2,YMMWORD PTR [r8+160]
vpmulld ymm6,ymm8,YMMWORD PTR [r8+0]
vpmulld ymm1,ymm9,YMMWORD PTR [r8+96]
vmovshdup ymm7,ymm4
vmovshdup ymm14,ymm5
vpblendd ymm2,ymm7,ymm3,0xAA
vpblendd ymm8,ymm14,ymm0,0xAA
vpmulld ymm9,ymm2,ymm15
vpmulld ymm4,ymm8,ymm15
vpsubd ymm5,ymm6,ymm9
vpsubd ymm7,ymm1,ymm4
vpsubd ymm3,ymm12,ymm5
vpaddd ymm14,ymm12,ymm5
vpsubd ymm0,ymm13,ymm7
vpaddd ymm2,ymm13,ymm7
vpaddd ymm8,ymm14,ymm11
vpaddd ymm6,ymm3,ymm11
vpaddd ymm9,ymm2,ymm11
vpaddd ymm1,ymm0,ymm11
vpsrld ymm4,ymm8,23
vpsrld ymm12,ymm6,23
vpsrld ymm5,ymm9,23
vpsrld ymm13,ymm1,23
vpmaddwd ymm7,ymm4,ymm15
vpmaddwd ymm14,ymm12,ymm15
vpmaddwd ymm3,ymm5,ymm15
vpmaddwd ymm2,ymm13,ymm15
vpand ymm0,ymm8,ymm10
vpand ymm4,ymm6,ymm10
vpand ymm12,ymm9,ymm10
vpand ymm5,ymm1,ymm10
vpsubd ymm13,ymm0,ymm7
vpsubd ymm8,ymm4,ymm14
vpsubd ymm6,ymm12,ymm3
vpsubd ymm9,ymm5,ymm2
vpsubd ymm1,ymm13,ymm15
vpsubd ymm0,ymm8,ymm15
vpsubd ymm7,ymm6,ymm15
vpsubd ymm4,ymm9,ymm15
vpminud ymm14,ymm13,ymm1
vpminud ymm12,ymm8,ymm0
vpminud ymm3,ymm6,ymm7
vpminud ymm5,ymm9,ymm4
vpunpckldq ymm2,ymm14,ymm12
vpunpckhdq ymm13,ymm14,ymm12
vpunpckldq ymm1,ymm3,ymm5
vpunpckhdq ymm8,ymm3,ymm5
vperm2i128 ymm0,ymm2,ymm13,0x20
vperm2i128 ymm6,ymm2,ymm13,0x31
vperm2i128 ymm7,ymm1,ymm8,0x20
vperm2i128 ymm9,ymm1,ymm8,0x31
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm6
vmovdqu YMMWORD PTR [rdx+64],ymm7
vmovdqu YMMWORD PTR [rdx+96],ymm9
add rdx,128
add r8,192
sub eax,1
jne mb_ntt_Sb1_m_59
vzeroupper
ret
.globl mb_ntt_Sc1_z
.p2align 6
mb_ntt_Sc1_z:
lea r8,[rip+TB_mb_ntt_Sc1]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov eax,75423753
vmovd xmm11,eax
vpbroadcastd ymm11,xmm11
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_ntt_Sc1_z_60:
vmovdqu ymm0,YMMWORD PTR [rdx+768]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vmovshdup ymm4,ymm0
vpmuldq ymm12,ymm0,ymm6
vpmulld ymm13,ymm0,ymm5
vmovshdup ymm14,ymm2
vpmuldq ymm0,ymm4,ymm6
vpmuldq ymm4,ymm2,ymm6
vpmuldq ymm14,ymm14,ymm6
vpmulld ymm2,ymm2,ymm5
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm0,0xAA
vmovshdup ymm0,ymm4
vpmulld ymm4,ymm12,ymm15
vpblendd ymm12,ymm0,ymm14,0xAA
vpmulld ymm0,ymm12,ymm15
vpsubd ymm14,ymm13,ymm4
vpsubd ymm12,ymm1,ymm14
vpaddd ymm13,ymm1,ymm14
vpsubd ymm4,ymm2,ymm0
vmovshdup ymm1,ymm13
vpmuldq ymm14,ymm13,ymm8
vmovshdup ymm2,ymm12
vpmuldq ymm0,ymm12,ymm10
vpmuldq ymm1,ymm1,ymm8
vpmuldq ymm2,ymm2,ymm10
vpmulld ymm13,ymm13,ymm7
vpmulld ymm12,ymm12,ymm9
vmovshdup ymm14,ymm14
vmovshdup ymm0,ymm0
vpblendd ymm14,ymm14,ymm1,0xAA
vpblendd ymm1,ymm0,ymm2,0xAA
vpsubd ymm0,ymm3,ymm4
vpaddd ymm2,ymm3,ymm4
vpmulld ymm3,ymm14,ymm15
vpmulld ymm4,ymm1,ymm15
vpsubd ymm14,ymm13,ymm3
vpsubd ymm1,ymm12,ymm4
vpsubd ymm13,ymm2,ymm14
vpaddd ymm3,ymm2,ymm14
vpsubd ymm12,ymm0,ymm1
vpaddd ymm4,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm3
vmovdqu YMMWORD PTR [rdx+256],ymm13
vmovdqu YMMWORD PTR [rdx+512],ymm4
vmovdqu YMMWORD PTR [rdx+768],ymm12
add rdx,32
sub ecx,1
jne mb_ntt_Sc1_z_60
add r8,192
mov rdx,rdi
mov eax,4
.p2align 4
mb_ntt_Sc1_z_62:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_ntt_Sc1_z_61:
vmovdqu ymm0,YMMWORD PTR [rdx+192]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vmovshdup ymm4,ymm0
vpmuldq ymm12,ymm0,ymm6
vpmulld ymm13,ymm0,ymm5
vmovshdup ymm14,ymm2
vpmuldq ymm0,ymm4,ymm6
vpmuldq ymm4,ymm2,ymm6
vpmuldq ymm14,ymm14,ymm6
vpmulld ymm2,ymm2,ymm5
vmovshdup ymm12,ymm12
vpblendd ymm12,ymm12,ymm0,0xAA
vmovshdup ymm0,ymm4
vpmulld ymm4,ymm12,ymm15
vpblendd ymm12,ymm0,ymm14,0xAA
vpmulld ymm0,ymm12,ymm15
vpsubd ymm14,ymm13,ymm4
vpsubd ymm12,ymm1,ymm14
vpaddd ymm13,ymm1,ymm14
vpsubd ymm4,ymm2,ymm0
vmovshdup ymm1,ymm13
vpmuldq ymm14,ymm13,ymm8
vmovshdup ymm2,ymm12
vpmuldq ymm0,ymm12,ymm10
vpmuldq ymm1,ymm1,ymm8
vpmuldq ymm2,ymm2,ymm10
vpmulld ymm13,ymm13,ymm7
vpmulld ymm12,ymm12,ymm9
vmovshdup ymm14,ymm14
vmovshdup ymm0,ymm0
vpblendd ymm14,ymm14,ymm1,0xAA
vpblendd ymm1,ymm0,ymm2,0xAA
vpsubd ymm0,ymm3,ymm4
vpaddd ymm2,ymm3,ymm4
vpmulld ymm3,ymm14,ymm15
vpmulld ymm4,ymm1,ymm15
vpsubd ymm14,ymm13,ymm3
vpsubd ymm1,ymm12,ymm4
vpsubd ymm13,ymm2,ymm14
vpaddd ymm3,ymm2,ymm14
vpsubd ymm12,ymm0,ymm1
vpaddd ymm4,ymm0,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm3
vmovdqu YMMWORD PTR [rdx+64],ymm13
vmovdqu YMMWORD PTR [rdx+128],ymm4
vmovdqu YMMWORD PTR [rdx+192],ymm12
add rdx,32
sub ecx,1
jne mb_ntt_Sc1_z_61
add rdx,192
add r8,192
sub eax,1
jne mb_ntt_Sc1_z_62
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sc1_z_63:
vmovdqu ymm0,YMMWORD PTR [rdx+32]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vmovdqu ymm2,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+64]
vmovshdup ymm4,ymm0
vpmuldq ymm12,ymm0,YMMWORD PTR [r8+32]
vmovshdup ymm13,ymm1
vpmuldq ymm14,ymm1,YMMWORD PTR [r8+160]
vpmuldq ymm4,ymm4,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+160]
vpmulld ymm0,ymm0,YMMWORD PTR [r8+0]
vpmulld ymm1,ymm1,YMMWORD PTR [r8+128]
vmovshdup ymm12,ymm12
vmovshdup ymm14,ymm14
vpblendd ymm12,ymm12,ymm4,0xAA
vpblendd ymm4,ymm14,ymm13,0xAA
vpmulld ymm14,ymm12,ymm15
vpmulld ymm13,ymm4,ymm15
vpsubd ymm12,ymm0,ymm14
vpsubd ymm4,ymm1,ymm13
vpsubd ymm0,ymm2,ymm12
vpaddd ymm14,ymm2,ymm12
vpsubd ymm1,ymm3,ymm4
vpaddd ymm13,ymm3,ymm4
vperm2i128 ymm2,ymm14,ymm0,0x31
vperm2i128 ymm12,ymm13,ymm1,0x31
vperm2i128 ymm3,ymm14,ymm0,0x20
vperm2i128 ymm4,ymm13,ymm1,0x20
vmovshdup ymm14,ymm2
vpmuldq ymm0,ymm2,YMMWORD PTR [r8+96]
vmovshdup ymm13,ymm12
vpmuldq ymm1,ymm12,YMMWORD PTR [r8+224]
vpmuldq ymm14,ymm14,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vpmulld ymm2,ymm2,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,YMMWORD PTR [r8+192]
vmovshdup ymm0,ymm0
vmovshdup ymm1,ymm1
vpblendd ymm0,ymm0,ymm14,0xAA
vpblendd ymm14,ymm1,ymm13,0xAA
vpmulld ymm1,ymm0,ymm15
vpmulld ymm13,ymm14,ymm15
vpsubd ymm0,ymm2,ymm1
vpsubd ymm14,ymm12,ymm13
vpsubd ymm2,ymm3,ymm0
vpaddd ymm1,ymm3,ymm0
vpsubd ymm12,ymm4,ymm14
vpaddd ymm13,ymm4,ymm14
vmovdqu YMMWORD PTR [rdx+0],ymm1
vmovdqu YMMWORD PTR [rdx+32],ymm2
vmovdqu YMMWORD PTR [rdx+64],ymm13
vmovdqu YMMWORD PTR [rdx+96],ymm12
add rdx,128
add r8,256
sub eax,1
jne mb_ntt_Sc1_z_63
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sc1_z_64:
vmovdqu ymm0,YMMWORD PTR [rdx+96]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+32]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vpunpckhqdq ymm4,ymm1,ymm0
vpunpckhqdq ymm12,ymm3,ymm2
vpunpcklqdq ymm13,ymm1,ymm0
vpunpcklqdq ymm14,ymm3,ymm2
vmovshdup ymm1,ymm4
vmovshdup ymm0,ymm12
vpmuldq ymm3,ymm12,YMMWORD PTR [r8+32]
vpmuldq ymm2,ymm4,YMMWORD PTR [r8+96]
vpmuldq ymm1,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm0,ymm0,YMMWORD PTR [r8+32]
vpmulld ymm12,ymm12,YMMWORD PTR [r8+0]
vpmulld ymm4,ymm4,YMMWORD PTR [r8+64]
vmovshdup ymm3,ymm3
vmovshdup ymm2,ymm2
vpblendd ymm2,ymm2,ymm1,0xAA
vpblendd ymm1,ymm3,ymm0,0xAA
vpmulld ymm3,ymm1,ymm15
vpmulld ymm0,ymm2,ymm15
vpsubd ymm1,ymm4,ymm0
vpsubd ymm2,ymm12,ymm3
vpaddd ymm4,ymm13,ymm1
vpsubd ymm0,ymm14,ymm2
vpsubd ymm12,ymm13,ymm1
vpaddd ymm3,ymm14,ymm2
vmovdqu YMMWORD PTR [rdx+96],ymm12
vmovdqu YMMWORD PTR [rdx+64],ymm4
vmovdqu YMMWORD PTR [rdx+0],ymm3
vmovdqu YMMWORD PTR [rdx+32],ymm0
add rdx,128
add r8,128
sub eax,1
jne mb_ntt_Sc1_z_64
mov rdx,rdi
mov eax,8388607
vmovd xmm10,eax
vpbroadcastd ymm10,xmm10
mov eax,8
.p2align 4
mb_ntt_Sc1_z_65:
vmovdqu ymm0,YMMWORD PTR [rdx+64]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+96]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vpsrldq ymm4,ymm3,4
vpsrldq ymm5,ymm0,4
vpslldq ymm6,ymm1,4
vpslldq ymm7,ymm2,4
vpblendd ymm8,ymm5,ymm2,0xAA
vpblendd ymm9,ymm4,ymm1,0xAA
vpblendd ymm12,ymm0,ymm7,0xAA
vpblendd ymm13,ymm3,ymm6,0xAA
vpmuldq ymm14,ymm9,YMMWORD PTR [r8+32]
vmovshdup ymm5,ymm9
vpmuldq ymm2,ymm8,YMMWORD PTR [r8+128]
vmovshdup ymm4,ymm8
vpmuldq ymm1,ymm4,YMMWORD PTR [r8+160]
vpmuldq ymm0,ymm5,YMMWORD PTR [r8+64]
vpmulld ymm7,ymm9,YMMWORD PTR [r8+0]
vpmulld ymm3,ymm8,YMMWORD PTR [r8+96]
vmovshdup ymm6,ymm2
vmovshdup ymm4,ymm14
vpblendd ymm5,ymm6,ymm1,0xAA
vpblendd ymm9,ymm4,ymm0,0xAA
vpmulld ymm8,ymm5,ymm15
vpmulld ymm2,ymm9,ymm15
vpsubd ymm14,ymm3,ymm8
vpsubd ymm6,ymm7,ymm2
vpaddd ymm1,ymm13,ymm6
vpaddd ymm4,ymm12,ymm14
vpsubd ymm0,ymm13,ymm6
vpsubd ymm5,ymm12,ymm14
vpaddd ymm9,ymm4,ymm11
vpaddd ymm3,ymm5,ymm11
vpaddd ymm8,ymm0,ymm11
vpaddd ymm7,ymm1,ymm11
vpsrld ymm2,ymm7,23
vpsrld ymm13,ymm9,23
vpsrld ymm6,ymm8,23
vpsrld ymm12,ymm3,23
vpmaddwd ymm14,ymm12,ymm15
vpmaddwd ymm4,ymm13,ymm15
vpand ymm5,ymm7,ymm10
vpmaddwd ymm0,ymm2,ymm15
vpmaddwd ymm1,ymm6,ymm15
vpand ymm12,ymm3,ymm10
vpand ymm13,ymm9,ymm10
vpand ymm7,ymm8,ymm10
vpsubd ymm2,ymm12,ymm14
vpsubd ymm6,ymm13,ymm4
vpsubd ymm3,ymm5,ymm0
vpsubd ymm9,ymm7,ymm1
vpsubd ymm8,ymm3,ymm15
vpsubd ymm12,ymm2,ymm15
vpsubd ymm14,ymm6,ymm15
vpminud ymm13,ymm3,ymm8
vpminud ymm4,ymm6,ymm14
vpsubd ymm5,ymm9,ymm15
vpminud ymm0,ymm2,ymm12
vpminud ymm7,ymm9,ymm5
vpunpckhdq ymm1,ymm4,ymm0
vpunpckldq ymm3,ymm4,ymm0
vpunpckldq ymm8,ymm13,ymm7
vpunpckhdq ymm6,ymm13,ymm7
vperm2i128 ymm14,ymm3,ymm1,0x20
vperm2i128 ymm2,ymm3,ymm1,0x31
vperm2i128 ymm12,ymm8,ymm6,0x31
vperm2i128 ymm9,ymm8,ymm6,0x20
vmovdqu YMMWORD PTR [rdx+64],ymm14
vmovdqu YMMWORD PTR [rdx+96],ymm2
vmovdqu YMMWORD PTR [rdx+0],ymm9
vmovdqu YMMWORD PTR [rdx+32],ymm12
add rdx,128
add r8,192
sub eax,1
jne mb_ntt_Sc1_z_65
vzeroupper
ret
.globl mb_ntt_Sc1_m
.p2align 6
mb_ntt_Sc1_m:
lea r8,[rip+TB_mb_ntt_Sc1]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov eax,75423753
vmovd xmm11,eax
vpbroadcastd ymm11,xmm11
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_ntt_Sc1_m_60:
vmovdqu ymm0,YMMWORD PTR [rdx+768]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vpmuldq ymm4,ymm0,ymm6
vmovshdup ymm12,ymm0
vpmulld ymm13,ymm0,ymm5
vmovshdup ymm14,ymm2
vpmuldq ymm0,ymm12,ymm6
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm14,ymm14,ymm6
vpmulld ymm2,ymm2,ymm5
vmovshdup ymm4,ymm4
vpblendd ymm4,ymm4,ymm0,0xAA
vmovshdup ymm0,ymm12
vpmulld ymm12,ymm4,ymm15
vpblendd ymm4,ymm0,ymm14,0xAA
vpmulld ymm0,ymm4,ymm15
vpsubd ymm14,ymm13,ymm12
vpsubd ymm4,ymm1,ymm14
vpaddd ymm13,ymm1,ymm14
vpsubd ymm12,ymm2,ymm0
vmovshdup ymm1,ymm4
vpmuldq ymm14,ymm13,ymm8
vpmuldq ymm2,ymm4,ymm10
vmovshdup ymm0,ymm13
vpmuldq ymm1,ymm1,ymm10
vpmuldq ymm0,ymm0,ymm8
vpmulld ymm4,ymm4,ymm9
vpmulld ymm13,ymm13,ymm7
vmovshdup ymm2,ymm2
vmovshdup ymm14,ymm14
vpblendd ymm2,ymm2,ymm1,0xAA
vpblendd ymm1,ymm14,ymm0,0xAA
vpsubd ymm14,ymm3,ymm12
vpaddd ymm0,ymm3,ymm12
vpmulld ymm3,ymm2,ymm15
vpmulld ymm12,ymm1,ymm15
vpsubd ymm2,ymm4,ymm3
vpsubd ymm1,ymm13,ymm12
vpaddd ymm4,ymm0,ymm1
vpsubd ymm3,ymm14,ymm2
vpsubd ymm13,ymm0,ymm1
vpaddd ymm12,ymm14,ymm2
vmovdqu YMMWORD PTR [rdx+512],ymm12
vmovdqu YMMWORD PTR [rdx+768],ymm3
vmovdqu YMMWORD PTR [rdx+0],ymm4
vmovdqu YMMWORD PTR [rdx+256],ymm13
add rdx,32
sub ecx,1
jne mb_ntt_Sc1_m_60
add r8,192
mov rdx,rdi
mov eax,4
.p2align 4
mb_ntt_Sc1_m_62:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_ntt_Sc1_m_61:
vmovdqu ymm0,YMMWORD PTR [rdx+192]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vpmuldq ymm4,ymm0,ymm6
vmovshdup ymm12,ymm0
vpmulld ymm13,ymm0,ymm5
vmovshdup ymm14,ymm2
vpmuldq ymm0,ymm12,ymm6
vpmuldq ymm12,ymm2,ymm6
vpmuldq ymm14,ymm14,ymm6
vpmulld ymm2,ymm2,ymm5
vmovshdup ymm4,ymm4
vpblendd ymm4,ymm4,ymm0,0xAA
vmovshdup ymm0,ymm12
vpmulld ymm12,ymm4,ymm15
vpblendd ymm4,ymm0,ymm14,0xAA
vpmulld ymm0,ymm4,ymm15
vpsubd ymm14,ymm13,ymm12
vpsubd ymm4,ymm1,ymm14
vpaddd ymm13,ymm1,ymm14
vpsubd ymm12,ymm2,ymm0
vmovshdup ymm1,ymm4
vpmuldq ymm14,ymm13,ymm8
vpmuldq ymm2,ymm4,ymm10
vmovshdup ymm0,ymm13
vpmuldq ymm1,ymm1,ymm10
vpmuldq ymm0,ymm0,ymm8
vpmulld ymm4,ymm4,ymm9
vpmulld ymm13,ymm13,ymm7
vmovshdup ymm2,ymm2
vmovshdup ymm14,ymm14
vpblendd ymm2,ymm2,ymm1,0xAA
vpblendd ymm1,ymm14,ymm0,0xAA
vpsubd ymm14,ymm3,ymm12
vpaddd ymm0,ymm3,ymm12
vpmulld ymm3,ymm2,ymm15
vpmulld ymm12,ymm1,ymm15
vpsubd ymm2,ymm4,ymm3
vpsubd ymm1,ymm13,ymm12
vpaddd ymm4,ymm0,ymm1
vpsubd ymm3,ymm14,ymm2
vpsubd ymm13,ymm0,ymm1
vpaddd ymm12,ymm14,ymm2
vmovdqu YMMWORD PTR [rdx+128],ymm12
vmovdqu YMMWORD PTR [rdx+192],ymm3
vmovdqu YMMWORD PTR [rdx+0],ymm4
vmovdqu YMMWORD PTR [rdx+64],ymm13
add rdx,32
sub ecx,1
jne mb_ntt_Sc1_m_61
add rdx,192
add r8,192
sub eax,1
jne mb_ntt_Sc1_m_62
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sc1_m_63:
vmovdqu ymm0,YMMWORD PTR [rdx+32]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vmovdqu ymm2,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+64]
vmovshdup ymm4,ymm0
vpmuldq ymm12,ymm0,YMMWORD PTR [r8+32]
vmovshdup ymm13,ymm1
vpmuldq ymm14,ymm1,YMMWORD PTR [r8+160]
vpmuldq ymm4,ymm4,YMMWORD PTR [r8+32]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+160]
vpmulld ymm0,ymm0,YMMWORD PTR [r8+0]
vpmulld ymm1,ymm1,YMMWORD PTR [r8+128]
vmovshdup ymm12,ymm12
vmovshdup ymm14,ymm14
vpblendd ymm12,ymm12,ymm4,0xAA
vpblendd ymm4,ymm14,ymm13,0xAA
vpmulld ymm14,ymm12,ymm15
vpmulld ymm13,ymm4,ymm15
vpsubd ymm12,ymm0,ymm14
vpsubd ymm4,ymm1,ymm13
vpsubd ymm0,ymm2,ymm12
vpaddd ymm14,ymm2,ymm12
vpsubd ymm1,ymm3,ymm4
vpaddd ymm13,ymm3,ymm4
vperm2i128 ymm2,ymm14,ymm0,0x31
vperm2i128 ymm12,ymm13,ymm1,0x31
vperm2i128 ymm3,ymm14,ymm0,0x20
vperm2i128 ymm4,ymm13,ymm1,0x20
vmovshdup ymm14,ymm2
vpmuldq ymm0,ymm2,YMMWORD PTR [r8+96]
vmovshdup ymm13,ymm12
vpmuldq ymm1,ymm12,YMMWORD PTR [r8+224]
vpmuldq ymm14,ymm14,YMMWORD PTR [r8+96]
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vpmulld ymm2,ymm2,YMMWORD PTR [r8+64]
vpmulld ymm12,ymm12,YMMWORD PTR [r8+192]
vmovshdup ymm0,ymm0
vmovshdup ymm1,ymm1
vpblendd ymm0,ymm0,ymm14,0xAA
vpblendd ymm14,ymm1,ymm13,0xAA
vpmulld ymm1,ymm0,ymm15
vpmulld ymm13,ymm14,ymm15
vpsubd ymm0,ymm2,ymm1
vpsubd ymm14,ymm12,ymm13
vpsubd ymm2,ymm3,ymm0
vpaddd ymm1,ymm3,ymm0
vpsubd ymm12,ymm4,ymm14
vpaddd ymm13,ymm4,ymm14
vmovdqu YMMWORD PTR [rdx+0],ymm1
vmovdqu YMMWORD PTR [rdx+32],ymm2
vmovdqu YMMWORD PTR [rdx+64],ymm13
vmovdqu YMMWORD PTR [rdx+96],ymm12
add rdx,128
add r8,256
sub eax,1
jne mb_ntt_Sc1_m_63
mov rdx,rdi
mov eax,8
.p2align 4
mb_ntt_Sc1_m_64:
vmovdqu ymm0,YMMWORD PTR [rdx+96]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+32]
vmovdqu ymm3,YMMWORD PTR [rdx+0]
vpunpckhqdq ymm4,ymm1,ymm0
vpunpckhqdq ymm12,ymm3,ymm2
vpunpcklqdq ymm13,ymm1,ymm0
vpunpcklqdq ymm14,ymm3,ymm2
vmovshdup ymm1,ymm4
vmovshdup ymm0,ymm12
vpmuldq ymm3,ymm12,YMMWORD PTR [r8+32]
vpmuldq ymm2,ymm4,YMMWORD PTR [r8+96]
vpmuldq ymm1,ymm1,YMMWORD PTR [r8+96]
vpmuldq ymm0,ymm0,YMMWORD PTR [r8+32]
vpmulld ymm12,ymm12,YMMWORD PTR [r8+0]
vpmulld ymm4,ymm4,YMMWORD PTR [r8+64]
vmovshdup ymm3,ymm3
vmovshdup ymm2,ymm2
vpblendd ymm2,ymm2,ymm1,0xAA
vpblendd ymm1,ymm3,ymm0,0xAA
vpmulld ymm3,ymm1,ymm15
vpmulld ymm0,ymm2,ymm15
vpsubd ymm1,ymm4,ymm0
vpsubd ymm2,ymm12,ymm3
vpaddd ymm4,ymm13,ymm1
vpsubd ymm0,ymm14,ymm2
vpsubd ymm12,ymm13,ymm1
vpaddd ymm3,ymm14,ymm2
vmovdqu YMMWORD PTR [rdx+96],ymm12
vmovdqu YMMWORD PTR [rdx+64],ymm4
vmovdqu YMMWORD PTR [rdx+0],ymm3
vmovdqu YMMWORD PTR [rdx+32],ymm0
add rdx,128
add r8,128
sub eax,1
jne mb_ntt_Sc1_m_64
mov rdx,rdi
mov eax,8388607
vmovd xmm10,eax
vpbroadcastd ymm10,xmm10
mov eax,8
.p2align 4
mb_ntt_Sc1_m_65:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+32]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpsrldq ymm4,ymm0,4
vpsrldq ymm5,ymm1,4
vpslldq ymm6,ymm2,4
vpslldq ymm7,ymm3,4
vpblendd ymm8,ymm4,ymm2,0xAA
vpblendd ymm9,ymm5,ymm3,0xAA
vpblendd ymm12,ymm0,ymm6,0xAA
vpblendd ymm13,ymm1,ymm7,0xAA
vmovshdup ymm14,ymm8
vpmuldq ymm4,ymm8,YMMWORD PTR [r8+32]
vmovshdup ymm2,ymm9
vpmuldq ymm5,ymm9,YMMWORD PTR [r8+128]
vpmuldq ymm3,ymm14,YMMWORD PTR [r8+64]
vpmuldq ymm0,ymm2,YMMWORD PTR [r8+160]
vpmulld ymm6,ymm8,YMMWORD PTR [r8+0]
vpmulld ymm1,ymm9,YMMWORD PTR [r8+96]
vmovshdup ymm7,ymm4
vmovshdup ymm14,ymm5
vpblendd ymm2,ymm7,ymm3,0xAA
vpblendd ymm8,ymm14,ymm0,0xAA
vpmulld ymm9,ymm2,ymm15
vpmulld ymm4,ymm8,ymm15
vpsubd ymm5,ymm6,ymm9
vpsubd ymm7,ymm1,ymm4
vpsubd ymm3,ymm12,ymm5
vpaddd ymm14,ymm12,ymm5
vpsubd ymm0,ymm13,ymm7
vpaddd ymm2,ymm13,ymm7
vpaddd ymm8,ymm14,ymm11
vpaddd ymm6,ymm3,ymm11
vpaddd ymm9,ymm2,ymm11
vpaddd ymm1,ymm0,ymm11
vpsrld ymm4,ymm8,23
vpsrld ymm12,ymm6,23
vpsrld ymm5,ymm9,23
vpsrld ymm13,ymm1,23
vpmaddwd ymm7,ymm4,ymm15
vpmaddwd ymm14,ymm12,ymm15
vpmaddwd ymm3,ymm5,ymm15
vpmaddwd ymm2,ymm13,ymm15
vpand ymm0,ymm8,ymm10
vpand ymm4,ymm6,ymm10
vpand ymm12,ymm9,ymm10
vpand ymm5,ymm1,ymm10
vpsubd ymm13,ymm0,ymm7
vpsubd ymm8,ymm4,ymm14
vpsubd ymm6,ymm12,ymm3
vpsubd ymm9,ymm5,ymm2
vpsubd ymm1,ymm13,ymm15
vpsubd ymm0,ymm8,ymm15
vpsubd ymm7,ymm6,ymm15
vpsubd ymm4,ymm9,ymm15
vpminud ymm14,ymm13,ymm1
vpminud ymm12,ymm8,ymm0
vpminud ymm3,ymm6,ymm7
vpminud ymm5,ymm9,ymm4
vpunpckldq ymm2,ymm14,ymm12
vpunpckhdq ymm13,ymm14,ymm12
vpunpckldq ymm1,ymm3,ymm5
vpunpckhdq ymm8,ymm3,ymm5
vperm2i128 ymm0,ymm2,ymm13,0x20
vperm2i128 ymm6,ymm2,ymm13,0x31
vperm2i128 ymm7,ymm1,ymm8,0x20
vperm2i128 ymm9,ymm1,ymm8,0x31
vmovdqu YMMWORD PTR [rdx+0],ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm6
vmovdqu YMMWORD PTR [rdx+64],ymm7
vmovdqu YMMWORD PTR [rdx+96],ymm9
add rdx,128
add r8,192
sub eax,1
jne mb_ntt_Sc1_m_65
vzeroupper
ret
.globl mb_inv_r4_shoup_z
.p2align 6
mb_inv_r4_shoup_z:
lea r8,[rip+TB_mb_inv_r4_shoup]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_r4_shoup_z_15:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vperm2i128 ymm4,ymm0,ymm1,0x31
vperm2i128 ymm5,ymm0,ymm1,0x20
vperm2i128 ymm6,ymm2,ymm3,0x31
vperm2i128 ymm7,ymm2,ymm3,0x20
vshufps ymm8,ymm5,ymm4,0xDD
vshufps ymm9,ymm5,ymm4,0x88
vshufps ymm11,ymm7,ymm6,0xDD
vshufps ymm12,ymm7,ymm6,0x88
vpsubd ymm13,ymm8,ymm9
vpsubd ymm14,ymm11,ymm12
vpaddd ymm0,ymm9,ymm8
vpaddd ymm1,ymm12,ymm11
vmovshdup ymm2,ymm13
vpmuldq ymm3,ymm13,YMMWORD PTR [r8+32]
vmovshdup ymm5,ymm14
vpmuldq ymm4,ymm14,YMMWORD PTR [r8+192]
vpmuldq ymm7,ymm2,YMMWORD PTR [r8+64]
vpmuldq ymm6,ymm5,YMMWORD PTR [r8+224]
vpmulld ymm9,ymm13,YMMWORD PTR [r8+0]
vpmulld ymm8,ymm14,YMMWORD PTR [r8+160]
vpsrldq ymm12,ymm0,4
vpsrldq ymm11,ymm1,4
vmovshdup ymm2,ymm3
vmovshdup ymm5,ymm4
vpblendd ymm13,ymm2,ymm7,0xAA
vpblendd ymm14,ymm5,ymm6,0xAA
vpmulld ymm3,ymm13,ymm15
vpmulld ymm4,ymm14,ymm15
vpsubd ymm2,ymm9,ymm3
vpsubd ymm7,ymm8,ymm4
vpslldq ymm5,ymm2,4
vpslldq ymm6,ymm7,4
vpblendd ymm13,ymm12,ymm2,0xAA
vpblendd ymm14,ymm11,ymm7,0xAA
vpblendd ymm9,ymm0,ymm5,0xAA
vpblendd ymm3,ymm1,ymm6,0xAA
vpsubd ymm8,ymm13,ymm9
vpsubd ymm4,ymm14,ymm3
vpaddd ymm12,ymm9,ymm13
vpaddd ymm2,ymm3,ymm14
vmovshdup ymm11,ymm8
vpmuldq ymm7,ymm8,YMMWORD PTR [r8+128]
vmovshdup ymm0,ymm4
vpmuldq ymm5,ymm4,YMMWORD PTR [r8+288]
vpmuldq ymm1,ymm11,YMMWORD PTR [r8+128]
vpmuldq ymm6,ymm0,YMMWORD PTR [r8+288]
vpmulld ymm9,ymm8,YMMWORD PTR [r8+96]
vpmulld ymm13,ymm4,YMMWORD PTR [r8+256]
vmovshdup ymm3,ymm7
vmovshdup ymm14,ymm5
vpblendd ymm11,ymm3,ymm1,0xAA
vpblendd ymm0,ymm14,ymm6,0xAA
vpmulld ymm8,ymm11,ymm15
vpmulld ymm4,ymm0,ymm15
vpsubd ymm7,ymm9,ymm8
vpsubd ymm5,ymm13,ymm4
vpunpckhqdq ymm3,ymm12,ymm7
vpunpcklqdq ymm1,ymm12,ymm7
vpunpckhqdq ymm14,ymm2,ymm5
vpunpcklqdq ymm6,ymm2,ymm5
vmovdqu YMMWORD PTR [rdx+0],ymm1
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu YMMWORD PTR [rdx+64],ymm6
vmovdqu YMMWORD PTR [rdx+96],ymm14
add rdx,128
add r8,320
sub eax,1
jne mb_inv_r4_shoup_z_15
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_r4_shoup_z_16:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm3,ymm2
vpaddd ymm12,ymm0,ymm1
vpaddd ymm13,ymm2,ymm3
vmovshdup ymm14,ymm4
vpmuldq ymm0,ymm4,YMMWORD PTR [r8+32]
vmovshdup ymm1,ymm11
vpmuldq ymm2,ymm11,YMMWORD PTR [r8+160]
vpmuldq ymm3,ymm14,YMMWORD PTR [r8+32]
vpmuldq ymm14,ymm1,YMMWORD PTR [r8+160]
vpmulld ymm1,ymm4,YMMWORD PTR [r8+0]
vpmulld ymm4,ymm11,YMMWORD PTR [r8+128]
vmovshdup ymm11,ymm0
vmovshdup ymm0,ymm2
vpblendd ymm2,ymm11,ymm3,0xAA
vpblendd ymm11,ymm0,ymm14,0xAA
vpmulld ymm3,ymm2,ymm15
vpmulld ymm0,ymm11,ymm15
vpsubd ymm14,ymm1,ymm3
vpsubd ymm2,ymm4,ymm0
vperm2i128 ymm11,ymm12,ymm14,0x31
vperm2i128 ymm1,ymm12,ymm14,0x20
vperm2i128 ymm3,ymm13,ymm2,0x31
vperm2i128 ymm4,ymm13,ymm2,0x20
vpsubd ymm0,ymm11,ymm1
vpsubd ymm12,ymm3,ymm4
vpaddd ymm14,ymm1,ymm11
vpaddd ymm13,ymm4,ymm3
vmovshdup ymm2,ymm0
vpmuldq ymm1,ymm0,YMMWORD PTR [r8+96]
vmovshdup ymm11,ymm12
vpmuldq ymm4,ymm12,YMMWORD PTR [r8+224]
vpmuldq ymm3,ymm2,YMMWORD PTR [r8+96]
vpmuldq ymm2,ymm11,YMMWORD PTR [r8+224]
vpmulld ymm11,ymm0,YMMWORD PTR [r8+64]
vpmulld ymm0,ymm12,YMMWORD PTR [r8+192]
vmovdqu YMMWORD PTR [rdx+0],ymm14
vmovdqu YMMWORD PTR [rdx+64],ymm13
vmovshdup ymm12,ymm1
vmovshdup ymm14,ymm4
vpblendd ymm13,ymm12,ymm3,0xAA
vpblendd ymm1,ymm14,ymm2,0xAA
vpmulld ymm4,ymm13,ymm15
vpmulld ymm12,ymm1,ymm15
vpsubd ymm3,ymm11,ymm4
vpsubd ymm14,ymm0,ymm12
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu YMMWORD PTR [rdx+96],ymm14
add rdx,128
add r8,256
sub eax,1
jne mb_inv_r4_shoup_z_16
mov rdx,rdi
mov eax,4
.p2align 4
mb_inv_r4_shoup_z_18:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_inv_r4_shoup_z_17:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm3,ymm2
vpaddd ymm12,ymm0,ymm1
vpaddd ymm13,ymm2,ymm3
vmovshdup ymm14,ymm4
vpmuldq ymm0,ymm4,ymm6
vmovshdup ymm1,ymm11
vpmuldq ymm2,ymm11,ymm8
vpmuldq ymm3,ymm14,ymm6
vpmuldq ymm14,ymm1,ymm8
vpmulld ymm1,ymm4,ymm5
vpmulld ymm4,ymm11,ymm7
vpsubd ymm11,ymm13,ymm12
vpaddd ymm12,ymm12,ymm13
vmovshdup ymm13,ymm0
vmovshdup ymm0,ymm2
vmovshdup ymm2,ymm11
vmovdqu YMMWORD PTR [rdx+0],ymm12
vpblendd ymm12,ymm13,ymm3,0xAA
vpblendd ymm13,ymm0,ymm14,0xAA
vpmuldq ymm3,ymm11,ymm10
vpmuldq ymm0,ymm2,ymm10
vpmulld ymm14,ymm12,ymm15
vpmulld ymm2,ymm13,ymm15
vpmulld ymm12,ymm11,ymm9
vmovshdup ymm13,ymm3
vpsubd ymm11,ymm1,ymm14
vpsubd ymm3,ymm4,ymm2
vpblendd ymm1,ymm13,ymm0,0xAA
vpsubd ymm14,ymm3,ymm11
vpmulld ymm4,ymm1,ymm15
vpaddd ymm2,ymm11,ymm3
vmovshdup ymm13,ymm14
vpmuldq ymm0,ymm14,ymm10
vpmulld ymm1,ymm14,ymm9
vmovdqu YMMWORD PTR [rdx+64],ymm2
vpmuldq ymm11,ymm13,ymm10
vpsubd ymm3,ymm12,ymm4
vmovshdup ymm14,ymm0
vmovdqu YMMWORD PTR [rdx+128],ymm3
vpblendd ymm2,ymm14,ymm11,0xAA
vpmulld ymm13,ymm2,ymm15
vpsubd ymm12,ymm1,ymm13
vmovdqu YMMWORD PTR [rdx+192],ymm12
add rdx,32
sub ecx,1
jne mb_inv_r4_shoup_z_17
add rdx,192
add r8,192
sub eax,1
jne mb_inv_r4_shoup_z_18
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_inv_r4_shoup_z_19:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+768]
vmovdqu ymm3,YMMWORD PTR [rdx+512]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm2,ymm3
vpaddd ymm12,ymm3,ymm2
vpaddd ymm13,ymm0,ymm1
vmovshdup ymm14,ymm11
vmovshdup ymm3,ymm4
vpmuldq ymm2,ymm11,ymm8
vpmuldq ymm0,ymm4,ymm6
vpmuldq ymm1,ymm3,ymm6
vpmuldq ymm3,ymm14,ymm8
vpmulld ymm14,ymm4,ymm5
vpmulld ymm4,ymm11,ymm7
vpaddd ymm11,ymm13,ymm12
vpsubd ymm12,ymm12,ymm13
vmovshdup ymm13,ymm11
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm0,ymm0
vmovshdup ymm2,ymm2
vpblendd ymm0,ymm0,ymm1,0xAA
vpblendd ymm1,ymm2,ymm3,0xAA
vpmuldq ymm2,ymm12,ymm10
vmovshdup ymm3,ymm12
vpmulld ymm1,ymm1,ymm15
vpmulld ymm0,ymm0,ymm15
vpmuldq ymm3,ymm3,ymm10
vpmulld ymm12,ymm12,ymm9
vmovshdup ymm2,ymm2
vpblendd ymm2,ymm2,ymm3,0xAA
vpmulld ymm3,ymm11,YMMWORD PTR [r8+192]
vpmuldq ymm11,ymm11,YMMWORD PTR [r8+224]
vpmulld ymm2,ymm2,ymm15
vpsubd ymm14,ymm14,ymm0
vpsubd ymm0,ymm4,ymm1
vpsubd ymm4,ymm0,ymm14
vpaddd ymm1,ymm14,ymm0
vmovshdup ymm14,ymm11
vmovshdup ymm0,ymm4
vpmuldq ymm11,ymm1,YMMWORD PTR [r8+224]
vpblendd ymm14,ymm14,ymm13,0xAA
vpmulld ymm13,ymm4,ymm9
vpmuldq ymm4,ymm4,ymm10
vpmuldq ymm0,ymm0,ymm10
vpmulld ymm14,ymm14,ymm15
vpsubd ymm12,ymm12,ymm2
vmovshdup ymm2,ymm1
vmovshdup ymm11,ymm11
vpmulld ymm1,ymm1,YMMWORD PTR [r8+192]
vpmuldq ymm2,ymm2,YMMWORD PTR [r8+224]
vmovshdup ymm4,ymm4
vpblendd ymm4,ymm4,ymm0,0xAA
vpaddd ymm0,ymm12,ymm15
vpmulld ymm4,ymm4,ymm15
vpminud ymm12,ymm12,ymm0
vpsubd ymm0,ymm12,ymm15
vpminud ymm12,ymm12,ymm0
vpblendd ymm0,ymm11,ymm2,0xAA
vpsubd ymm11,ymm3,ymm14
vmovdqu YMMWORD PTR [rdx+512],ymm12
vpmulld ymm2,ymm0,ymm15
vpaddd ymm3,ymm11,ymm15
vpminud ymm14,ymm11,ymm3
vpsubd ymm12,ymm14,ymm15
vpminud ymm0,ymm14,ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm0
vpsubd ymm11,ymm13,ymm4
vpaddd ymm3,ymm11,ymm15
vpminud ymm14,ymm11,ymm3
vpsubd ymm12,ymm14,ymm15
vpsubd ymm0,ymm1,ymm2
vpminud ymm13,ymm14,ymm12
vpaddd ymm4,ymm0,ymm15
vmovdqu YMMWORD PTR [rdx+768],ymm13
vpminud ymm11,ymm0,ymm4
vpsubd ymm3,ymm11,ymm15
vpminud ymm1,ymm11,ymm3
vmovdqu YMMWORD PTR [rdx+256],ymm1
add rdx,32
sub ecx,1
jne mb_inv_r4_shoup_z_19
vzeroupper
ret
.globl mb_inv_r4_shoup_m
.p2align 6
mb_inv_r4_shoup_m:
lea r8,[rip+TB_mb_inv_r4_shoup]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_r4_shoup_m_15:
vmovdqu ymm0,YMMWORD PTR [rdx+32]
vmovdqu ymm1,YMMWORD PTR [rdx+96]
vmovdqu ymm2,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+64]
vperm2i128 ymm4,ymm2,ymm0,0x20
vperm2i128 ymm5,ymm3,ymm1,0x20
vperm2i128 ymm6,ymm2,ymm0,0x31
vperm2i128 ymm7,ymm3,ymm1,0x31
vshufps ymm8,ymm5,ymm7,0x88
vshufps ymm9,ymm4,ymm6,0x88
vshufps ymm11,ymm4,ymm6,0xDD
vshufps ymm12,ymm5,ymm7,0xDD
vpsubd ymm13,ymm12,ymm8
vpsubd ymm14,ymm11,ymm9
vpaddd ymm2,ymm9,ymm11
vpaddd ymm0,ymm8,ymm12
vmovshdup ymm3,ymm14
vpmuldq ymm1,ymm14,YMMWORD PTR [r8+32]
vmovshdup ymm4,ymm13
vpmuldq ymm6,ymm13,YMMWORD PTR [r8+192]
vpmuldq ymm5,ymm3,YMMWORD PTR [r8+64]
vpmuldq ymm7,ymm4,YMMWORD PTR [r8+224]
vpmulld ymm9,ymm13,YMMWORD PTR [r8+160]
vpmulld ymm11,ymm14,YMMWORD PTR [r8+0]
vpsrldq ymm8,ymm0,4
vpsrldq ymm12,ymm2,4
vmovshdup ymm3,ymm1
vmovshdup ymm4,ymm6
vpblendd ymm13,ymm3,ymm5,0xAA
vpblendd ymm14,ymm4,ymm7,0xAA
vpmulld ymm1,ymm13,ymm15
vpmulld ymm6,ymm14,ymm15
vpsubd ymm3,ymm9,ymm6
vpsubd ymm5,ymm11,ymm1
vpblendd ymm4,ymm12,ymm5,0xAA
vpslldq ymm7,ymm3,4
vpblendd ymm13,ymm8,ymm3,0xAA
vpslldq ymm14,ymm5,4
vpblendd ymm9,ymm0,ymm7,0xAA
vpblendd ymm6,ymm2,ymm14,0xAA
vpsubd ymm11,ymm4,ymm6
vpsubd ymm1,ymm13,ymm9
vpaddd ymm12,ymm9,ymm13
vpaddd ymm8,ymm6,ymm4
vmovshdup ymm3,ymm11
vmovshdup ymm5,ymm1
vpmuldq ymm0,ymm11,YMMWORD PTR [r8+128]
vpmuldq ymm7,ymm1,YMMWORD PTR [r8+288]
vpmuldq ymm2,ymm5,YMMWORD PTR [r8+288]
vpmuldq ymm14,ymm3,YMMWORD PTR [r8+128]
vpmulld ymm9,ymm11,YMMWORD PTR [r8+96]
vpmulld ymm13,ymm1,YMMWORD PTR [r8+256]
vmovshdup ymm6,ymm0
vmovshdup ymm4,ymm7
vpblendd ymm5,ymm4,ymm2,0xAA
vpblendd ymm3,ymm6,ymm14,0xAA
vpmulld ymm11,ymm3,ymm15
vpmulld ymm1,ymm5,ymm15
vpsubd ymm0,ymm13,ymm1
vpsubd ymm7,ymm9,ymm11
vpunpckhqdq ymm4,ymm8,ymm7
vpunpcklqdq ymm2,ymm8,ymm7
vpunpcklqdq ymm6,ymm12,ymm0
vpunpckhqdq ymm14,ymm12,ymm0
vmovdqu YMMWORD PTR [rdx+32],ymm4
vmovdqu YMMWORD PTR [rdx+0],ymm2
vmovdqu YMMWORD PTR [rdx+96],ymm14
vmovdqu YMMWORD PTR [rdx+64],ymm6
add rdx,128
add r8,320
sub eax,1
jne mb_inv_r4_shoup_m_15
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_r4_shoup_m_16:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+96]
vmovdqu ymm3,YMMWORD PTR [rdx+64]
vpsubd ymm4,ymm2,ymm3
vpsubd ymm11,ymm1,ymm0
vpaddd ymm12,ymm0,ymm1
vpaddd ymm13,ymm3,ymm2
vmovshdup ymm14,ymm11
vpmuldq ymm0,ymm11,YMMWORD PTR [r8+32]
vmovshdup ymm1,ymm4
vpmuldq ymm3,ymm4,YMMWORD PTR [r8+160]
vpmuldq ymm2,ymm14,YMMWORD PTR [r8+32]
vpmuldq ymm14,ymm1,YMMWORD PTR [r8+160]
vpmulld ymm1,ymm11,YMMWORD PTR [r8+0]
vpmulld ymm11,ymm4,YMMWORD PTR [r8+128]
vmovshdup ymm4,ymm3
vmovshdup ymm3,ymm0
vpblendd ymm0,ymm4,ymm14,0xAA
vpblendd ymm4,ymm3,ymm2,0xAA
vpmulld ymm14,ymm0,ymm15
vpmulld ymm3,ymm4,ymm15
vpsubd ymm2,ymm11,ymm14
vpsubd ymm0,ymm1,ymm3
vperm2i128 ymm4,ymm13,ymm2,0x20
vperm2i128 ymm11,ymm13,ymm2,0x31
vperm2i128 ymm14,ymm12,ymm0,0x31
vperm2i128 ymm1,ymm12,ymm0,0x20
vpsubd ymm3,ymm11,ymm4
vpsubd ymm13,ymm14,ymm1
vpaddd ymm2,ymm1,ymm14
vpaddd ymm12,ymm4,ymm11
vpmuldq ymm0,ymm3,YMMWORD PTR [r8+224]
vmovshdup ymm1,ymm13
vpmuldq ymm14,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm4,ymm3
vpmuldq ymm11,ymm4,YMMWORD PTR [r8+224]
vpmuldq ymm4,ymm1,YMMWORD PTR [r8+96]
vpmulld ymm1,ymm3,YMMWORD PTR [r8+192]
vpmulld ymm3,ymm13,YMMWORD PTR [r8+64]
vmovdqu YMMWORD PTR [rdx+64],ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm2
vmovshdup ymm13,ymm14
vmovshdup ymm12,ymm0
vpblendd ymm2,ymm12,ymm11,0xAA
vpblendd ymm14,ymm13,ymm4,0xAA
vpmulld ymm0,ymm14,ymm15
vpmulld ymm12,ymm2,ymm15
vpsubd ymm11,ymm1,ymm12
vpsubd ymm13,ymm3,ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm11
vmovdqu YMMWORD PTR [rdx+32],ymm13
add rdx,128
add r8,256
sub eax,1
jne mb_inv_r4_shoup_m_16
mov rdx,rdi
mov eax,4
.p2align 4
mb_inv_r4_shoup_m_18:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_inv_r4_shoup_m_17:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm3,ymm2
vpaddd ymm12,ymm0,ymm1
vpaddd ymm13,ymm2,ymm3
vmovshdup ymm14,ymm4
vpmuldq ymm0,ymm4,ymm6
vmovshdup ymm1,ymm11
vpmuldq ymm2,ymm11,ymm8
vpmuldq ymm3,ymm14,ymm6
vpmuldq ymm14,ymm1,ymm8
vpmulld ymm1,ymm4,ymm5
vpmulld ymm4,ymm11,ymm7
vpsubd ymm11,ymm13,ymm12
vpaddd ymm12,ymm12,ymm13
vmovshdup ymm13,ymm0
vmovshdup ymm0,ymm2
vmovshdup ymm2,ymm11
vmovdqu YMMWORD PTR [rdx+0],ymm12
vpblendd ymm12,ymm13,ymm3,0xAA
vpblendd ymm13,ymm0,ymm14,0xAA
vpmuldq ymm3,ymm11,ymm10
vpmuldq ymm0,ymm2,ymm10
vpmulld ymm14,ymm12,ymm15
vpmulld ymm2,ymm13,ymm15
vpmulld ymm12,ymm11,ymm9
vmovshdup ymm13,ymm3
vpsubd ymm11,ymm1,ymm14
vpsubd ymm3,ymm4,ymm2
vpblendd ymm1,ymm13,ymm0,0xAA
vpsubd ymm14,ymm3,ymm11
vpmulld ymm4,ymm1,ymm15
vpaddd ymm2,ymm11,ymm3
vmovshdup ymm13,ymm14
vpmuldq ymm0,ymm14,ymm10
vpmulld ymm1,ymm14,ymm9
vmovdqu YMMWORD PTR [rdx+64],ymm2
vpmuldq ymm11,ymm13,ymm10
vpsubd ymm3,ymm12,ymm4
vmovshdup ymm14,ymm0
vmovdqu YMMWORD PTR [rdx+128],ymm3
vpblendd ymm2,ymm14,ymm11,0xAA
vpmulld ymm13,ymm2,ymm15
vpsubd ymm12,ymm1,ymm13
vmovdqu YMMWORD PTR [rdx+192],ymm12
add rdx,32
sub ecx,1
jne mb_inv_r4_shoup_m_17
add rdx,192
add r8,192
sub eax,1
jne mb_inv_r4_shoup_m_18
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_inv_r4_shoup_m_19:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+768]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm3,ymm2
vpaddd ymm12,ymm0,ymm1
vpaddd ymm13,ymm2,ymm3
vmovshdup ymm14,ymm4
vpmuldq ymm0,ymm4,ymm6
vmovshdup ymm1,ymm11
vpmuldq ymm2,ymm11,ymm8
vpmuldq ymm3,ymm14,ymm6
vpmuldq ymm14,ymm1,ymm8
vpmulld ymm1,ymm4,ymm5
vpmulld ymm4,ymm11,ymm7
vpsubd ymm11,ymm13,ymm12
vpaddd ymm12,ymm12,ymm13
vmovshdup ymm13,ymm11
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm0,ymm0
vmovshdup ymm2,ymm2
vpblendd ymm0,ymm0,ymm3,0xAA
vpblendd ymm3,ymm2,ymm14,0xAA
vpmuldq ymm2,ymm11,ymm10
vmovshdup ymm14,ymm12
vpmulld ymm0,ymm0,ymm15
vpmulld ymm3,ymm3,ymm15
vpmuldq ymm14,ymm14,YMMWORD PTR [r8+224]
vpmulld ymm11,ymm11,ymm9
vmovshdup ymm2,ymm2
vpblendd ymm2,ymm2,ymm13,0xAA
vpmulld ymm13,ymm12,YMMWORD PTR [r8+192]
vpmuldq ymm12,ymm12,YMMWORD PTR [r8+224]
vpmulld ymm2,ymm2,ymm15
vpsubd ymm1,ymm1,ymm0
vpsubd ymm0,ymm4,ymm3
vpsubd ymm4,ymm0,ymm1
vpaddd ymm3,ymm1,ymm0
vmovshdup ymm1,ymm12
vmovshdup ymm0,ymm4
vpmuldq ymm12,ymm4,ymm10
vpblendd ymm1,ymm1,ymm14,0xAA
vpmulld ymm14,ymm4,ymm9
vmovshdup ymm4,ymm3
vpmuldq ymm0,ymm0,ymm10
vpmulld ymm1,ymm1,ymm15
vpmuldq ymm4,ymm4,YMMWORD PTR [r8+224]
vpsubd ymm11,ymm11,ymm2
vpmuldq ymm2,ymm3,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpmulld ymm3,ymm3,YMMWORD PTR [r8+192]
vpblendd ymm12,ymm12,ymm0,0xAA
vpaddd ymm0,ymm11,ymm15
vpmulld ymm12,ymm12,ymm15
vpminud ymm11,ymm11,ymm0
vpsubd ymm0,ymm11,ymm15
vpminud ymm11,ymm11,ymm0
vmovshdup ymm0,ymm2
vmovdqu YMMWORD PTR [rdx+512],ymm11
vpblendd ymm2,ymm0,ymm4,0xAA
vpsubd ymm11,ymm13,ymm1
vpmulld ymm0,ymm2,ymm15
vpaddd ymm4,ymm11,ymm15
vpminud ymm13,ymm11,ymm4
vpsubd ymm1,ymm13,ymm15
vpminud ymm2,ymm13,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm2
vpsubd ymm11,ymm14,ymm12
vpaddd ymm4,ymm11,ymm15
vpminud ymm13,ymm11,ymm4
vpsubd ymm1,ymm13,ymm15
vpminud ymm2,ymm13,ymm1
vpsubd ymm14,ymm3,ymm0
vmovdqu YMMWORD PTR [rdx+768],ymm2
vpaddd ymm12,ymm14,ymm15
vpminud ymm11,ymm14,ymm12
vpsubd ymm4,ymm11,ymm15
vpminud ymm13,ymm11,ymm4
vmovdqu YMMWORD PTR [rdx+256],ymm13
add rdx,32
sub ecx,1
jne mb_inv_r4_shoup_m_19
vzeroupper
ret
.globl mb_inv_Sb_z
.p2align 6
mb_inv_Sb_z:
lea r8,[rip+TB_mb_inv_Sb]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sb_z_66:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vperm2i128 ymm4,ymm0,ymm1,0x31
vperm2i128 ymm5,ymm0,ymm1,0x20
vperm2i128 ymm6,ymm2,ymm3,0x31
vperm2i128 ymm11,ymm2,ymm3,0x20
vshufps ymm12,ymm5,ymm4,0xDD
vshufps ymm13,ymm5,ymm4,0x88
vshufps ymm14,ymm11,ymm6,0xDD
vshufps ymm0,ymm11,ymm6,0x88
vpsubd ymm1,ymm12,ymm13
vpsubd ymm2,ymm14,ymm0
vpaddd ymm3,ymm13,ymm12
vpaddd ymm5,ymm0,ymm14
vmovshdup ymm4,ymm1
vpmuldq ymm11,ymm1,YMMWORD PTR [r8+32]
vmovshdup ymm6,ymm2
vpmuldq ymm13,ymm2,YMMWORD PTR [r8+128]
vpmuldq ymm12,ymm4,YMMWORD PTR [r8+64]
vpmuldq ymm0,ymm6,YMMWORD PTR [r8+160]
vpmulld ymm14,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm4,ymm2,YMMWORD PTR [r8+96]
vpsrldq ymm6,ymm3,4
vpsrldq ymm1,ymm5,4
vmovshdup ymm2,ymm11
vmovshdup ymm11,ymm13
vpblendd ymm13,ymm2,ymm12,0xAA
vpblendd ymm2,ymm11,ymm0,0xAA
vpmulld ymm12,ymm13,ymm15
vpmulld ymm11,ymm2,ymm15
vpsubd ymm0,ymm14,ymm12
vpsubd ymm13,ymm4,ymm11
vpslldq ymm2,ymm0,4
vpslldq ymm14,ymm13,4
vpblendd ymm12,ymm6,ymm0,0xAA
vpblendd ymm4,ymm1,ymm13,0xAA
vpblendd ymm11,ymm3,ymm2,0xAA
vpblendd ymm6,ymm5,ymm14,0xAA
vmovdqu YMMWORD PTR [rdx+32],ymm12
vmovdqu YMMWORD PTR [rdx+96],ymm4
vmovdqu YMMWORD PTR [rdx+0],ymm11
vmovdqu YMMWORD PTR [rdx+64],ymm6
add rdx,128
add r8,192
sub eax,1
jne mb_inv_Sb_z_66
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sb_z_67:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm3,ymm2
vpaddd ymm12,ymm0,ymm1
vpaddd ymm13,ymm2,ymm3
vmovshdup ymm14,ymm4
vpmuldq ymm0,ymm4,YMMWORD PTR [r8+32]
vmovshdup ymm1,ymm11
vpmuldq ymm2,ymm11,YMMWORD PTR [r8+96]
vpmuldq ymm3,ymm14,YMMWORD PTR [r8+32]
vpmuldq ymm14,ymm1,YMMWORD PTR [r8+96]
vpmulld ymm1,ymm4,YMMWORD PTR [r8+0]
vpmulld ymm4,ymm11,YMMWORD PTR [r8+64]
vmovshdup ymm11,ymm0
vmovshdup ymm0,ymm2
vpblendd ymm2,ymm11,ymm3,0xAA
vpblendd ymm11,ymm0,ymm14,0xAA
vpmulld ymm3,ymm2,ymm15
vpmulld ymm0,ymm11,ymm15
vpsubd ymm14,ymm1,ymm3
vpsubd ymm2,ymm4,ymm0
vpunpckhqdq ymm11,ymm12,ymm14
vpunpcklqdq ymm1,ymm12,ymm14
vpunpckhqdq ymm3,ymm13,ymm2
vpunpcklqdq ymm4,ymm13,ymm2
vmovdqu YMMWORD PTR [rdx+0],ymm1
vmovdqu YMMWORD PTR [rdx+32],ymm11
vmovdqu YMMWORD PTR [rdx+64],ymm4
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,128
sub eax,1
jne mb_inv_Sb_z_67
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sb_z_68:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm3,ymm2
vpaddd ymm12,ymm0,ymm1
vpaddd ymm13,ymm2,ymm3
vmovshdup ymm14,ymm4
vpmuldq ymm0,ymm4,YMMWORD PTR [r8+32]
vmovshdup ymm1,ymm11
vpmuldq ymm2,ymm11,YMMWORD PTR [r8+160]
vpmuldq ymm3,ymm14,YMMWORD PTR [r8+32]
vpmuldq ymm14,ymm1,YMMWORD PTR [r8+160]
vpmulld ymm1,ymm4,YMMWORD PTR [r8+0]
vpmulld ymm4,ymm11,YMMWORD PTR [r8+128]
vmovshdup ymm11,ymm0
vmovshdup ymm0,ymm2
vpblendd ymm2,ymm11,ymm3,0xAA
vpblendd ymm11,ymm0,ymm14,0xAA
vpmulld ymm3,ymm2,ymm15
vpmulld ymm0,ymm11,ymm15
vpsubd ymm14,ymm1,ymm3
vpsubd ymm2,ymm4,ymm0
vperm2i128 ymm11,ymm12,ymm14,0x31
vperm2i128 ymm1,ymm12,ymm14,0x20
vperm2i128 ymm3,ymm13,ymm2,0x31
vperm2i128 ymm4,ymm13,ymm2,0x20
vpsubd ymm0,ymm11,ymm1
vpsubd ymm12,ymm3,ymm4
vpaddd ymm14,ymm1,ymm11
vpaddd ymm13,ymm4,ymm3
vmovshdup ymm2,ymm0
vpmuldq ymm1,ymm0,YMMWORD PTR [r8+96]
vmovshdup ymm11,ymm12
vpmuldq ymm4,ymm12,YMMWORD PTR [r8+224]
vpmuldq ymm3,ymm2,YMMWORD PTR [r8+96]
vpmuldq ymm2,ymm11,YMMWORD PTR [r8+224]
vpmulld ymm11,ymm0,YMMWORD PTR [r8+64]
vpmulld ymm0,ymm12,YMMWORD PTR [r8+192]
vmovdqu YMMWORD PTR [rdx+0],ymm14
vmovdqu YMMWORD PTR [rdx+64],ymm13
vmovshdup ymm12,ymm1
vmovshdup ymm14,ymm4
vpblendd ymm13,ymm12,ymm3,0xAA
vpblendd ymm1,ymm14,ymm2,0xAA
vpmulld ymm4,ymm13,ymm15
vpmulld ymm12,ymm1,ymm15
vpsubd ymm3,ymm11,ymm4
vpsubd ymm14,ymm0,ymm12
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu YMMWORD PTR [rdx+96],ymm14
add rdx,128
add r8,256
sub eax,1
jne mb_inv_Sb_z_68
mov rdx,rdi
mov eax,4
.p2align 4
mb_inv_Sb_z_70:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_inv_Sb_z_69:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm3,ymm2
vpaddd ymm12,ymm0,ymm1
vpaddd ymm13,ymm2,ymm3
vmovshdup ymm14,ymm4
vpmuldq ymm0,ymm4,ymm6
vmovshdup ymm1,ymm11
vpmuldq ymm2,ymm11,ymm8
vpmuldq ymm3,ymm14,ymm6
vpmuldq ymm14,ymm1,ymm8
vpmulld ymm1,ymm4,ymm5
vpmulld ymm4,ymm11,ymm7
vpsubd ymm11,ymm13,ymm12
vpaddd ymm12,ymm12,ymm13
vmovshdup ymm13,ymm0
vmovshdup ymm0,ymm2
vmovshdup ymm2,ymm11
vmovdqu YMMWORD PTR [rdx+0],ymm12
vpblendd ymm12,ymm13,ymm3,0xAA
vpblendd ymm13,ymm0,ymm14,0xAA
vpmuldq ymm3,ymm11,ymm10
vpmuldq ymm0,ymm2,ymm10
vpmulld ymm14,ymm12,ymm15
vpmulld ymm2,ymm13,ymm15
vpmulld ymm12,ymm11,ymm9
vmovshdup ymm13,ymm3
vpsubd ymm11,ymm1,ymm14
vpsubd ymm3,ymm4,ymm2
vpblendd ymm1,ymm13,ymm0,0xAA
vpsubd ymm14,ymm3,ymm11
vpmulld ymm4,ymm1,ymm15
vpaddd ymm2,ymm11,ymm3
vmovshdup ymm13,ymm14
vpmuldq ymm0,ymm14,ymm10
vpmulld ymm1,ymm14,ymm9
vmovdqu YMMWORD PTR [rdx+64],ymm2
vpmuldq ymm11,ymm13,ymm10
vpsubd ymm3,ymm12,ymm4
vmovshdup ymm14,ymm0
vmovdqu YMMWORD PTR [rdx+128],ymm3
vpblendd ymm2,ymm14,ymm11,0xAA
vpmulld ymm13,ymm2,ymm15
vpsubd ymm12,ymm1,ymm13
vmovdqu YMMWORD PTR [rdx+192],ymm12
add rdx,32
sub ecx,1
jne mb_inv_Sb_z_69
add rdx,192
add r8,192
sub eax,1
jne mb_inv_Sb_z_70
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_inv_Sb_z_71:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+768]
vmovdqu ymm3,YMMWORD PTR [rdx+512]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm2,ymm3
vpaddd ymm12,ymm3,ymm2
vpaddd ymm13,ymm0,ymm1
vmovshdup ymm14,ymm11
vmovshdup ymm3,ymm4
vpmuldq ymm2,ymm11,ymm8
vpmuldq ymm0,ymm4,ymm6
vpmuldq ymm1,ymm3,ymm6
vpmuldq ymm3,ymm14,ymm8
vpmulld ymm14,ymm4,ymm5
vpmulld ymm4,ymm11,ymm7
vpaddd ymm11,ymm13,ymm12
vpsubd ymm12,ymm12,ymm13
vmovshdup ymm13,ymm11
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm0,ymm0
vmovshdup ymm2,ymm2
vpblendd ymm0,ymm0,ymm1,0xAA
vpblendd ymm1,ymm2,ymm3,0xAA
vpmuldq ymm2,ymm12,ymm10
vmovshdup ymm3,ymm12
vpmulld ymm1,ymm1,ymm15
vpmulld ymm0,ymm0,ymm15
vpmuldq ymm3,ymm3,ymm10
vpmulld ymm12,ymm12,ymm9
vmovshdup ymm2,ymm2
vpblendd ymm2,ymm2,ymm3,0xAA
vpmulld ymm3,ymm11,YMMWORD PTR [r8+192]
vpmuldq ymm11,ymm11,YMMWORD PTR [r8+224]
vpmulld ymm2,ymm2,ymm15
vpsubd ymm14,ymm14,ymm0
vpsubd ymm0,ymm4,ymm1
vpsubd ymm4,ymm0,ymm14
vpaddd ymm1,ymm14,ymm0
vmovshdup ymm14,ymm11
vmovshdup ymm0,ymm4
vpmuldq ymm11,ymm1,YMMWORD PTR [r8+224]
vpblendd ymm14,ymm14,ymm13,0xAA
vpmulld ymm13,ymm4,ymm9
vpmuldq ymm4,ymm4,ymm10
vpmuldq ymm0,ymm0,ymm10
vpmulld ymm14,ymm14,ymm15
vpsubd ymm12,ymm12,ymm2
vmovshdup ymm2,ymm1
vmovshdup ymm11,ymm11
vpmulld ymm1,ymm1,YMMWORD PTR [r8+192]
vpmuldq ymm2,ymm2,YMMWORD PTR [r8+224]
vmovshdup ymm4,ymm4
vpblendd ymm4,ymm4,ymm0,0xAA
vpaddd ymm0,ymm12,ymm15
vpmulld ymm4,ymm4,ymm15
vpminud ymm12,ymm12,ymm0
vpsubd ymm0,ymm12,ymm15
vpminud ymm12,ymm12,ymm0
vpblendd ymm0,ymm11,ymm2,0xAA
vpsubd ymm11,ymm3,ymm14
vmovdqu YMMWORD PTR [rdx+512],ymm12
vpmulld ymm2,ymm0,ymm15
vpaddd ymm3,ymm11,ymm15
vpminud ymm14,ymm11,ymm3
vpsubd ymm12,ymm14,ymm15
vpminud ymm0,ymm14,ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm0
vpsubd ymm11,ymm13,ymm4
vpaddd ymm3,ymm11,ymm15
vpminud ymm14,ymm11,ymm3
vpsubd ymm12,ymm14,ymm15
vpsubd ymm0,ymm1,ymm2
vpminud ymm13,ymm14,ymm12
vpaddd ymm4,ymm0,ymm15
vmovdqu YMMWORD PTR [rdx+768],ymm13
vpminud ymm11,ymm0,ymm4
vpsubd ymm3,ymm11,ymm15
vpminud ymm1,ymm11,ymm3
vmovdqu YMMWORD PTR [rdx+256],ymm1
add rdx,32
sub ecx,1
jne mb_inv_Sb_z_71
vzeroupper
ret
.globl mb_inv_Sb_m
.p2align 6
mb_inv_Sb_m:
lea r8,[rip+TB_mb_inv_Sb]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sb_m_66:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vperm2i128 ymm4,ymm0,ymm1,0x31
vperm2i128 ymm5,ymm0,ymm1,0x20
vperm2i128 ymm6,ymm2,ymm3,0x31
vperm2i128 ymm11,ymm2,ymm3,0x20
vshufps ymm12,ymm5,ymm4,0xDD
vshufps ymm13,ymm5,ymm4,0x88
vshufps ymm14,ymm11,ymm6,0xDD
vshufps ymm0,ymm11,ymm6,0x88
vpsubd ymm1,ymm12,ymm13
vpsubd ymm2,ymm14,ymm0
vpaddd ymm3,ymm13,ymm12
vpaddd ymm5,ymm0,ymm14
vmovshdup ymm4,ymm1
vpmuldq ymm11,ymm1,YMMWORD PTR [r8+32]
vmovshdup ymm6,ymm2
vpmuldq ymm13,ymm2,YMMWORD PTR [r8+128]
vpmuldq ymm12,ymm4,YMMWORD PTR [r8+64]
vpmuldq ymm0,ymm6,YMMWORD PTR [r8+160]
vpmulld ymm14,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm4,ymm2,YMMWORD PTR [r8+96]
vpsrldq ymm6,ymm3,4
vpsrldq ymm1,ymm5,4
vmovshdup ymm2,ymm11
vmovshdup ymm11,ymm13
vpblendd ymm13,ymm2,ymm12,0xAA
vpblendd ymm2,ymm11,ymm0,0xAA
vpmulld ymm12,ymm13,ymm15
vpmulld ymm11,ymm2,ymm15
vpsubd ymm0,ymm14,ymm12
vpsubd ymm13,ymm4,ymm11
vpslldq ymm2,ymm0,4
vpslldq ymm14,ymm13,4
vpblendd ymm12,ymm6,ymm0,0xAA
vpblendd ymm4,ymm1,ymm13,0xAA
vpblendd ymm11,ymm3,ymm2,0xAA
vpblendd ymm6,ymm5,ymm14,0xAA
vmovdqu YMMWORD PTR [rdx+32],ymm12
vmovdqu YMMWORD PTR [rdx+96],ymm4
vmovdqu YMMWORD PTR [rdx+0],ymm11
vmovdqu YMMWORD PTR [rdx+64],ymm6
add rdx,128
add r8,192
sub eax,1
jne mb_inv_Sb_m_66
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sb_m_67:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm3,ymm2
vpaddd ymm12,ymm0,ymm1
vpaddd ymm13,ymm2,ymm3
vmovshdup ymm14,ymm4
vpmuldq ymm0,ymm4,YMMWORD PTR [r8+32]
vmovshdup ymm1,ymm11
vpmuldq ymm2,ymm11,YMMWORD PTR [r8+96]
vpmuldq ymm3,ymm14,YMMWORD PTR [r8+32]
vpmuldq ymm14,ymm1,YMMWORD PTR [r8+96]
vpmulld ymm1,ymm4,YMMWORD PTR [r8+0]
vpmulld ymm4,ymm11,YMMWORD PTR [r8+64]
vmovshdup ymm11,ymm0
vmovshdup ymm0,ymm2
vpblendd ymm2,ymm11,ymm3,0xAA
vpblendd ymm11,ymm0,ymm14,0xAA
vpmulld ymm3,ymm2,ymm15
vpmulld ymm0,ymm11,ymm15
vpsubd ymm14,ymm1,ymm3
vpsubd ymm2,ymm4,ymm0
vpunpckhqdq ymm11,ymm12,ymm14
vpunpcklqdq ymm1,ymm12,ymm14
vpunpckhqdq ymm3,ymm13,ymm2
vpunpcklqdq ymm4,ymm13,ymm2
vmovdqu YMMWORD PTR [rdx+0],ymm1
vmovdqu YMMWORD PTR [rdx+32],ymm11
vmovdqu YMMWORD PTR [rdx+64],ymm4
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,128
sub eax,1
jne mb_inv_Sb_m_67
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sb_m_68:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+96]
vmovdqu ymm3,YMMWORD PTR [rdx+64]
vpsubd ymm4,ymm2,ymm3
vpsubd ymm11,ymm1,ymm0
vpaddd ymm12,ymm0,ymm1
vpaddd ymm13,ymm3,ymm2
vmovshdup ymm14,ymm11
vpmuldq ymm0,ymm11,YMMWORD PTR [r8+32]
vmovshdup ymm1,ymm4
vpmuldq ymm3,ymm4,YMMWORD PTR [r8+160]
vpmuldq ymm2,ymm14,YMMWORD PTR [r8+32]
vpmuldq ymm14,ymm1,YMMWORD PTR [r8+160]
vpmulld ymm1,ymm11,YMMWORD PTR [r8+0]
vpmulld ymm11,ymm4,YMMWORD PTR [r8+128]
vmovshdup ymm4,ymm3
vmovshdup ymm3,ymm0
vpblendd ymm0,ymm4,ymm14,0xAA
vpblendd ymm4,ymm3,ymm2,0xAA
vpmulld ymm14,ymm0,ymm15
vpmulld ymm3,ymm4,ymm15
vpsubd ymm2,ymm11,ymm14
vpsubd ymm0,ymm1,ymm3
vperm2i128 ymm4,ymm13,ymm2,0x20
vperm2i128 ymm11,ymm13,ymm2,0x31
vperm2i128 ymm14,ymm12,ymm0,0x31
vperm2i128 ymm1,ymm12,ymm0,0x20
vpsubd ymm3,ymm11,ymm4
vpsubd ymm13,ymm14,ymm1
vpaddd ymm2,ymm1,ymm14
vpaddd ymm12,ymm4,ymm11
vpmuldq ymm0,ymm3,YMMWORD PTR [r8+224]
vmovshdup ymm1,ymm13
vpmuldq ymm14,ymm13,YMMWORD PTR [r8+96]
vmovshdup ymm4,ymm3
vpmuldq ymm11,ymm4,YMMWORD PTR [r8+224]
vpmuldq ymm4,ymm1,YMMWORD PTR [r8+96]
vpmulld ymm1,ymm3,YMMWORD PTR [r8+192]
vpmulld ymm3,ymm13,YMMWORD PTR [r8+64]
vmovdqu YMMWORD PTR [rdx+64],ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm2
vmovshdup ymm13,ymm14
vmovshdup ymm12,ymm0
vpblendd ymm2,ymm12,ymm11,0xAA
vpblendd ymm14,ymm13,ymm4,0xAA
vpmulld ymm0,ymm14,ymm15
vpmulld ymm12,ymm2,ymm15
vpsubd ymm11,ymm1,ymm12
vpsubd ymm13,ymm3,ymm0
vmovdqu YMMWORD PTR [rdx+96],ymm11
vmovdqu YMMWORD PTR [rdx+32],ymm13
add rdx,128
add r8,256
sub eax,1
jne mb_inv_Sb_m_68
mov rdx,rdi
mov eax,4
.p2align 4
mb_inv_Sb_m_70:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_inv_Sb_m_69:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm3,ymm2
vpaddd ymm12,ymm0,ymm1
vpaddd ymm13,ymm2,ymm3
vmovshdup ymm14,ymm4
vpmuldq ymm0,ymm4,ymm6
vmovshdup ymm1,ymm11
vpmuldq ymm2,ymm11,ymm8
vpmuldq ymm3,ymm14,ymm6
vpmuldq ymm14,ymm1,ymm8
vpmulld ymm1,ymm4,ymm5
vpmulld ymm4,ymm11,ymm7
vpsubd ymm11,ymm13,ymm12
vpaddd ymm12,ymm12,ymm13
vmovshdup ymm13,ymm0
vmovshdup ymm0,ymm2
vmovshdup ymm2,ymm11
vmovdqu YMMWORD PTR [rdx+0],ymm12
vpblendd ymm12,ymm13,ymm3,0xAA
vpblendd ymm13,ymm0,ymm14,0xAA
vpmuldq ymm3,ymm11,ymm10
vpmuldq ymm0,ymm2,ymm10
vpmulld ymm14,ymm12,ymm15
vpmulld ymm2,ymm13,ymm15
vpmulld ymm12,ymm11,ymm9
vmovshdup ymm13,ymm3
vpsubd ymm11,ymm1,ymm14
vpsubd ymm3,ymm4,ymm2
vpblendd ymm1,ymm13,ymm0,0xAA
vpsubd ymm14,ymm3,ymm11
vpmulld ymm4,ymm1,ymm15
vpaddd ymm2,ymm11,ymm3
vmovshdup ymm13,ymm14
vpmuldq ymm0,ymm14,ymm10
vpmulld ymm1,ymm14,ymm9
vmovdqu YMMWORD PTR [rdx+64],ymm2
vpmuldq ymm11,ymm13,ymm10
vpsubd ymm3,ymm12,ymm4
vmovshdup ymm14,ymm0
vmovdqu YMMWORD PTR [rdx+128],ymm3
vpblendd ymm2,ymm14,ymm11,0xAA
vpmulld ymm13,ymm2,ymm15
vpsubd ymm12,ymm1,ymm13
vmovdqu YMMWORD PTR [rdx+192],ymm12
add rdx,32
sub ecx,1
jne mb_inv_Sb_m_69
add rdx,192
add r8,192
sub eax,1
jne mb_inv_Sb_m_70
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_inv_Sb_m_71:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+768]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm3,ymm2
vpaddd ymm12,ymm0,ymm1
vpaddd ymm13,ymm2,ymm3
vmovshdup ymm14,ymm4
vpmuldq ymm0,ymm4,ymm6
vmovshdup ymm1,ymm11
vpmuldq ymm2,ymm11,ymm8
vpmuldq ymm3,ymm14,ymm6
vpmuldq ymm14,ymm1,ymm8
vpmulld ymm1,ymm4,ymm5
vpmulld ymm4,ymm11,ymm7
vpsubd ymm11,ymm13,ymm12
vpaddd ymm12,ymm12,ymm13
vmovshdup ymm13,ymm11
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm0,ymm0
vmovshdup ymm2,ymm2
vpblendd ymm0,ymm0,ymm3,0xAA
vpblendd ymm3,ymm2,ymm14,0xAA
vpmuldq ymm2,ymm11,ymm10
vmovshdup ymm14,ymm12
vpmulld ymm0,ymm0,ymm15
vpmulld ymm3,ymm3,ymm15
vpmuldq ymm14,ymm14,YMMWORD PTR [r8+224]
vpmulld ymm11,ymm11,ymm9
vmovshdup ymm2,ymm2
vpblendd ymm2,ymm2,ymm13,0xAA
vpmulld ymm13,ymm12,YMMWORD PTR [r8+192]
vpmuldq ymm12,ymm12,YMMWORD PTR [r8+224]
vpmulld ymm2,ymm2,ymm15
vpsubd ymm1,ymm1,ymm0
vpsubd ymm0,ymm4,ymm3
vpsubd ymm4,ymm0,ymm1
vpaddd ymm3,ymm1,ymm0
vmovshdup ymm1,ymm12
vmovshdup ymm0,ymm4
vpmuldq ymm12,ymm4,ymm10
vpblendd ymm1,ymm1,ymm14,0xAA
vpmulld ymm14,ymm4,ymm9
vmovshdup ymm4,ymm3
vpmuldq ymm0,ymm0,ymm10
vpmulld ymm1,ymm1,ymm15
vpmuldq ymm4,ymm4,YMMWORD PTR [r8+224]
vpsubd ymm11,ymm11,ymm2
vpmuldq ymm2,ymm3,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpmulld ymm3,ymm3,YMMWORD PTR [r8+192]
vpblendd ymm12,ymm12,ymm0,0xAA
vpaddd ymm0,ymm11,ymm15
vpmulld ymm12,ymm12,ymm15
vpminud ymm11,ymm11,ymm0
vpsubd ymm0,ymm11,ymm15
vpminud ymm11,ymm11,ymm0
vmovshdup ymm0,ymm2
vmovdqu YMMWORD PTR [rdx+512],ymm11
vpblendd ymm2,ymm0,ymm4,0xAA
vpsubd ymm11,ymm13,ymm1
vpmulld ymm0,ymm2,ymm15
vpaddd ymm4,ymm11,ymm15
vpminud ymm13,ymm11,ymm4
vpsubd ymm1,ymm13,ymm15
vpminud ymm2,ymm13,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm2
vpsubd ymm11,ymm14,ymm12
vpaddd ymm4,ymm11,ymm15
vpminud ymm13,ymm11,ymm4
vpsubd ymm1,ymm13,ymm15
vpminud ymm2,ymm13,ymm1
vpsubd ymm14,ymm3,ymm0
vmovdqu YMMWORD PTR [rdx+768],ymm2
vpaddd ymm12,ymm14,ymm15
vpminud ymm11,ymm14,ymm12
vpsubd ymm4,ymm11,ymm15
vpminud ymm13,ymm11,ymm4
vmovdqu YMMWORD PTR [rdx+256],ymm13
add rdx,32
sub ecx,1
jne mb_inv_Sb_m_71
vzeroupper
ret
.globl mb_inv_Sc_z
.p2align 6
mb_inv_Sc_z:
lea r8,[rip+TB_mb_inv_Sc]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sc_z_72:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vperm2i128 ymm4,ymm0,ymm1,0x31
vperm2i128 ymm5,ymm0,ymm1,0x20
vperm2i128 ymm6,ymm2,ymm3,0x31
vperm2i128 ymm11,ymm2,ymm3,0x20
vshufps ymm12,ymm5,ymm4,0xDD
vshufps ymm13,ymm5,ymm4,0x88
vshufps ymm14,ymm11,ymm6,0xDD
vshufps ymm0,ymm11,ymm6,0x88
vpsubd ymm1,ymm12,ymm13
vpsubd ymm2,ymm14,ymm0
vpaddd ymm3,ymm13,ymm12
vpaddd ymm5,ymm0,ymm14
vmovshdup ymm4,ymm1
vpmuldq ymm11,ymm1,YMMWORD PTR [r8+32]
vmovshdup ymm6,ymm2
vpmuldq ymm13,ymm2,YMMWORD PTR [r8+128]
vpmuldq ymm12,ymm4,YMMWORD PTR [r8+64]
vpmuldq ymm0,ymm6,YMMWORD PTR [r8+160]
vpmulld ymm14,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm4,ymm2,YMMWORD PTR [r8+96]
vpsrldq ymm6,ymm3,4
vpsrldq ymm1,ymm5,4
vmovshdup ymm2,ymm11
vmovshdup ymm11,ymm13
vpblendd ymm13,ymm2,ymm12,0xAA
vpblendd ymm2,ymm11,ymm0,0xAA
vpmulld ymm12,ymm13,ymm15
vpmulld ymm11,ymm2,ymm15
vpsubd ymm0,ymm14,ymm12
vpsubd ymm13,ymm4,ymm11
vpslldq ymm2,ymm0,4
vpslldq ymm14,ymm13,4
vpblendd ymm12,ymm6,ymm0,0xAA
vpblendd ymm4,ymm1,ymm13,0xAA
vpblendd ymm11,ymm3,ymm2,0xAA
vpblendd ymm6,ymm5,ymm14,0xAA
vmovdqu YMMWORD PTR [rdx+32],ymm12
vmovdqu YMMWORD PTR [rdx+96],ymm4
vmovdqu YMMWORD PTR [rdx+0],ymm11
vmovdqu YMMWORD PTR [rdx+64],ymm6
add rdx,128
add r8,192
sub eax,1
jne mb_inv_Sc_z_72
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sc_z_73:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm3,ymm2
vpaddd ymm12,ymm0,ymm1
vpaddd ymm13,ymm2,ymm3
vmovshdup ymm14,ymm4
vpmuldq ymm0,ymm4,YMMWORD PTR [r8+32]
vmovshdup ymm1,ymm11
vpmuldq ymm2,ymm11,YMMWORD PTR [r8+96]
vpmuldq ymm3,ymm14,YMMWORD PTR [r8+32]
vpmuldq ymm14,ymm1,YMMWORD PTR [r8+96]
vpmulld ymm1,ymm4,YMMWORD PTR [r8+0]
vpmulld ymm4,ymm11,YMMWORD PTR [r8+64]
vmovshdup ymm11,ymm0
vmovshdup ymm0,ymm2
vpblendd ymm2,ymm11,ymm3,0xAA
vpblendd ymm11,ymm0,ymm14,0xAA
vpmulld ymm3,ymm2,ymm15
vpmulld ymm0,ymm11,ymm15
vpsubd ymm14,ymm1,ymm3
vpsubd ymm2,ymm4,ymm0
vpunpckhqdq ymm11,ymm12,ymm14
vpunpcklqdq ymm1,ymm12,ymm14
vpunpckhqdq ymm3,ymm13,ymm2
vpunpcklqdq ymm4,ymm13,ymm2
vmovdqu YMMWORD PTR [rdx+0],ymm1
vmovdqu YMMWORD PTR [rdx+32],ymm11
vmovdqu YMMWORD PTR [rdx+64],ymm4
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,128
sub eax,1
jne mb_inv_Sc_z_73
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sc_z_74:
vmovdqu ymm0,YMMWORD PTR [rdx+96]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+32]
vpsubd ymm4,ymm0,ymm1
vpsubd ymm11,ymm3,ymm2
vpaddd ymm12,ymm1,ymm0
vpaddd ymm13,ymm2,ymm3
vpmuldq ymm14,ymm4,YMMWORD PTR [r8+96]
vmovshdup ymm1,ymm11
vpmuldq ymm0,ymm11,YMMWORD PTR [r8+32]
vmovshdup ymm2,ymm4
vpmuldq ymm3,ymm2,YMMWORD PTR [r8+96]
vpmuldq ymm2,ymm1,YMMWORD PTR [r8+32]
vpmulld ymm1,ymm11,YMMWORD PTR [r8+0]
vpmulld ymm11,ymm4,YMMWORD PTR [r8+64]
vmovshdup ymm4,ymm14
vmovshdup ymm14,ymm0
vpblendd ymm0,ymm14,ymm2,0xAA
vpblendd ymm14,ymm4,ymm3,0xAA
vpmulld ymm2,ymm0,ymm15
vpmulld ymm4,ymm14,ymm15
vpsubd ymm3,ymm11,ymm4
vpsubd ymm0,ymm1,ymm2
vperm2i128 ymm14,ymm12,ymm3,0x20
vperm2i128 ymm11,ymm12,ymm3,0x31
vperm2i128 ymm4,ymm13,ymm0,0x20
vperm2i128 ymm1,ymm13,ymm0,0x31
vmovdqu YMMWORD PTR [rdx+96],ymm11
vmovdqu YMMWORD PTR [rdx+0],ymm4
vmovdqu YMMWORD PTR [rdx+64],ymm14
vmovdqu YMMWORD PTR [rdx+32],ymm1
add rdx,128
add r8,128
sub eax,1
jne mb_inv_Sc_z_74
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sc_z_75:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpsubd ymm4,ymm3,ymm2
vpsubd ymm11,ymm1,ymm0
vpaddd ymm12,ymm2,ymm3
vpaddd ymm13,ymm0,ymm1
vpmuldq ymm14,ymm4,YMMWORD PTR [r8+96]
vmovshdup ymm2,ymm4
vmovshdup ymm3,ymm11
vpmuldq ymm0,ymm11,YMMWORD PTR [r8+32]
vpmuldq ymm1,ymm3,YMMWORD PTR [r8+32]
vpmuldq ymm3,ymm2,YMMWORD PTR [r8+96]
vpmulld ymm2,ymm4,YMMWORD PTR [r8+64]
vpmulld ymm4,ymm11,YMMWORD PTR [r8+0]
vmovdqu YMMWORD PTR [rdx+64],ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm13
vmovshdup ymm11,ymm14
vmovshdup ymm12,ymm0
vpblendd ymm13,ymm11,ymm3,0xAA
vpblendd ymm14,ymm12,ymm1,0xAA
vpmulld ymm0,ymm14,ymm15
vpmulld ymm11,ymm13,ymm15
vpsubd ymm3,ymm4,ymm0
vpsubd ymm12,ymm2,ymm11
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu YMMWORD PTR [rdx+96],ymm12
add rdx,128
add r8,128
sub eax,1
jne mb_inv_Sc_z_75
mov rdx,rdi
mov eax,4
.p2align 4
mb_inv_Sc_z_77:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_inv_Sc_z_76:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm3,ymm2
vpaddd ymm12,ymm0,ymm1
vpaddd ymm13,ymm2,ymm3
vmovshdup ymm14,ymm4
vpmuldq ymm0,ymm4,ymm6
vmovshdup ymm1,ymm11
vpmuldq ymm2,ymm11,ymm8
vpmuldq ymm3,ymm14,ymm6
vpmuldq ymm14,ymm1,ymm8
vpmulld ymm1,ymm4,ymm5
vpmulld ymm4,ymm11,ymm7
vpsubd ymm11,ymm13,ymm12
vpaddd ymm12,ymm12,ymm13
vmovshdup ymm13,ymm0
vmovshdup ymm0,ymm2
vmovshdup ymm2,ymm11
vmovdqu YMMWORD PTR [rdx+0],ymm12
vpblendd ymm12,ymm13,ymm3,0xAA
vpblendd ymm13,ymm0,ymm14,0xAA
vpmuldq ymm3,ymm11,ymm10
vpmuldq ymm0,ymm2,ymm10
vpmulld ymm14,ymm12,ymm15
vpmulld ymm2,ymm13,ymm15
vpmulld ymm12,ymm11,ymm9
vmovshdup ymm13,ymm3
vpsubd ymm11,ymm1,ymm14
vpsubd ymm3,ymm4,ymm2
vpblendd ymm1,ymm13,ymm0,0xAA
vpsubd ymm14,ymm3,ymm11
vpmulld ymm4,ymm1,ymm15
vpaddd ymm2,ymm11,ymm3
vmovshdup ymm13,ymm14
vpmuldq ymm0,ymm14,ymm10
vpmulld ymm1,ymm14,ymm9
vmovdqu YMMWORD PTR [rdx+64],ymm2
vpmuldq ymm11,ymm13,ymm10
vpsubd ymm3,ymm12,ymm4
vmovshdup ymm14,ymm0
vmovdqu YMMWORD PTR [rdx+128],ymm3
vpblendd ymm2,ymm14,ymm11,0xAA
vpmulld ymm13,ymm2,ymm15
vpsubd ymm12,ymm1,ymm13
vmovdqu YMMWORD PTR [rdx+192],ymm12
add rdx,32
sub ecx,1
jne mb_inv_Sc_z_76
add rdx,192
add r8,192
sub eax,1
jne mb_inv_Sc_z_77
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_inv_Sc_z_78:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+768]
vmovdqu ymm3,YMMWORD PTR [rdx+512]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm2,ymm3
vpaddd ymm12,ymm3,ymm2
vpaddd ymm13,ymm0,ymm1
vmovshdup ymm14,ymm11
vmovshdup ymm3,ymm4
vpmuldq ymm2,ymm11,ymm8
vpmuldq ymm0,ymm4,ymm6
vpmuldq ymm1,ymm3,ymm6
vpmuldq ymm3,ymm14,ymm8
vpmulld ymm14,ymm4,ymm5
vpmulld ymm4,ymm11,ymm7
vpaddd ymm11,ymm13,ymm12
vpsubd ymm12,ymm12,ymm13
vmovshdup ymm13,ymm11
vpmuldq ymm13,ymm13,YMMWORD PTR [r8+224]
vmovshdup ymm0,ymm0
vmovshdup ymm2,ymm2
vpblendd ymm0,ymm0,ymm1,0xAA
vpblendd ymm1,ymm2,ymm3,0xAA
vpmuldq ymm2,ymm12,ymm10
vmovshdup ymm3,ymm12
vpmulld ymm1,ymm1,ymm15
vpmulld ymm0,ymm0,ymm15
vpmuldq ymm3,ymm3,ymm10
vpmulld ymm12,ymm12,ymm9
vmovshdup ymm2,ymm2
vpblendd ymm2,ymm2,ymm3,0xAA
vpmulld ymm3,ymm11,YMMWORD PTR [r8+192]
vpmuldq ymm11,ymm11,YMMWORD PTR [r8+224]
vpmulld ymm2,ymm2,ymm15
vpsubd ymm14,ymm14,ymm0
vpsubd ymm0,ymm4,ymm1
vpsubd ymm4,ymm0,ymm14
vpaddd ymm1,ymm14,ymm0
vmovshdup ymm14,ymm11
vmovshdup ymm0,ymm4
vpmuldq ymm11,ymm1,YMMWORD PTR [r8+224]
vpblendd ymm14,ymm14,ymm13,0xAA
vpmulld ymm13,ymm4,ymm9
vpmuldq ymm4,ymm4,ymm10
vpmuldq ymm0,ymm0,ymm10
vpmulld ymm14,ymm14,ymm15
vpsubd ymm12,ymm12,ymm2
vmovshdup ymm2,ymm1
vmovshdup ymm11,ymm11
vpmulld ymm1,ymm1,YMMWORD PTR [r8+192]
vpmuldq ymm2,ymm2,YMMWORD PTR [r8+224]
vmovshdup ymm4,ymm4
vpblendd ymm4,ymm4,ymm0,0xAA
vpaddd ymm0,ymm12,ymm15
vpmulld ymm4,ymm4,ymm15
vpminud ymm12,ymm12,ymm0
vpsubd ymm0,ymm12,ymm15
vpminud ymm12,ymm12,ymm0
vpblendd ymm0,ymm11,ymm2,0xAA
vpsubd ymm11,ymm3,ymm14
vmovdqu YMMWORD PTR [rdx+512],ymm12
vpmulld ymm2,ymm0,ymm15
vpaddd ymm3,ymm11,ymm15
vpminud ymm14,ymm11,ymm3
vpsubd ymm12,ymm14,ymm15
vpminud ymm0,ymm14,ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm0
vpsubd ymm11,ymm13,ymm4
vpaddd ymm3,ymm11,ymm15
vpminud ymm14,ymm11,ymm3
vpsubd ymm12,ymm14,ymm15
vpsubd ymm0,ymm1,ymm2
vpminud ymm13,ymm14,ymm12
vpaddd ymm4,ymm0,ymm15
vmovdqu YMMWORD PTR [rdx+768],ymm13
vpminud ymm11,ymm0,ymm4
vpsubd ymm3,ymm11,ymm15
vpminud ymm1,ymm11,ymm3
vmovdqu YMMWORD PTR [rdx+256],ymm1
add rdx,32
sub ecx,1
jne mb_inv_Sc_z_78
vzeroupper
ret
.globl mb_inv_Sc_m
.p2align 6
mb_inv_Sc_m:
lea r8,[rip+TB_mb_inv_Sc]
mov eax,8380417
vmovd xmm15,eax
vpbroadcastd ymm15,xmm15
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sc_m_72:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vperm2i128 ymm4,ymm0,ymm1,0x31
vperm2i128 ymm5,ymm0,ymm1,0x20
vperm2i128 ymm6,ymm2,ymm3,0x31
vperm2i128 ymm11,ymm2,ymm3,0x20
vshufps ymm12,ymm5,ymm4,0xDD
vshufps ymm13,ymm5,ymm4,0x88
vshufps ymm14,ymm11,ymm6,0xDD
vshufps ymm0,ymm11,ymm6,0x88
vpsubd ymm1,ymm12,ymm13
vpsubd ymm2,ymm14,ymm0
vpaddd ymm3,ymm13,ymm12
vpaddd ymm5,ymm0,ymm14
vmovshdup ymm4,ymm1
vpmuldq ymm11,ymm1,YMMWORD PTR [r8+32]
vmovshdup ymm6,ymm2
vpmuldq ymm13,ymm2,YMMWORD PTR [r8+128]
vpmuldq ymm12,ymm4,YMMWORD PTR [r8+64]
vpmuldq ymm0,ymm6,YMMWORD PTR [r8+160]
vpmulld ymm14,ymm1,YMMWORD PTR [r8+0]
vpmulld ymm4,ymm2,YMMWORD PTR [r8+96]
vpsrldq ymm6,ymm3,4
vpsrldq ymm1,ymm5,4
vmovshdup ymm2,ymm11
vmovshdup ymm11,ymm13
vpblendd ymm13,ymm2,ymm12,0xAA
vpblendd ymm2,ymm11,ymm0,0xAA
vpmulld ymm12,ymm13,ymm15
vpmulld ymm11,ymm2,ymm15
vpsubd ymm0,ymm14,ymm12
vpsubd ymm13,ymm4,ymm11
vpslldq ymm2,ymm0,4
vpslldq ymm14,ymm13,4
vpblendd ymm12,ymm6,ymm0,0xAA
vpblendd ymm4,ymm1,ymm13,0xAA
vpblendd ymm11,ymm3,ymm2,0xAA
vpblendd ymm6,ymm5,ymm14,0xAA
vmovdqu YMMWORD PTR [rdx+32],ymm12
vmovdqu YMMWORD PTR [rdx+96],ymm4
vmovdqu YMMWORD PTR [rdx+0],ymm11
vmovdqu YMMWORD PTR [rdx+64],ymm6
add rdx,128
add r8,192
sub eax,1
jne mb_inv_Sc_m_72
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sc_m_73:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm3,ymm2
vpaddd ymm12,ymm0,ymm1
vpaddd ymm13,ymm2,ymm3
vmovshdup ymm14,ymm4
vpmuldq ymm0,ymm4,YMMWORD PTR [r8+32]
vmovshdup ymm1,ymm11
vpmuldq ymm2,ymm11,YMMWORD PTR [r8+96]
vpmuldq ymm3,ymm14,YMMWORD PTR [r8+32]
vpmuldq ymm14,ymm1,YMMWORD PTR [r8+96]
vpmulld ymm1,ymm4,YMMWORD PTR [r8+0]
vpmulld ymm4,ymm11,YMMWORD PTR [r8+64]
vmovshdup ymm11,ymm0
vmovshdup ymm0,ymm2
vpblendd ymm2,ymm11,ymm3,0xAA
vpblendd ymm11,ymm0,ymm14,0xAA
vpmulld ymm3,ymm2,ymm15
vpmulld ymm0,ymm11,ymm15
vpsubd ymm14,ymm1,ymm3
vpsubd ymm2,ymm4,ymm0
vpunpckhqdq ymm11,ymm12,ymm14
vpunpcklqdq ymm1,ymm12,ymm14
vpunpckhqdq ymm3,ymm13,ymm2
vpunpcklqdq ymm4,ymm13,ymm2
vmovdqu YMMWORD PTR [rdx+0],ymm1
vmovdqu YMMWORD PTR [rdx+32],ymm11
vmovdqu YMMWORD PTR [rdx+64],ymm4
vmovdqu YMMWORD PTR [rdx+96],ymm3
add rdx,128
add r8,128
sub eax,1
jne mb_inv_Sc_m_73
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sc_m_74:
vmovdqu ymm0,YMMWORD PTR [rdx+96]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+0]
vmovdqu ymm3,YMMWORD PTR [rdx+32]
vpsubd ymm4,ymm0,ymm1
vpsubd ymm11,ymm3,ymm2
vpaddd ymm12,ymm1,ymm0
vpaddd ymm13,ymm2,ymm3
vpmuldq ymm14,ymm4,YMMWORD PTR [r8+96]
vmovshdup ymm1,ymm11
vpmuldq ymm0,ymm11,YMMWORD PTR [r8+32]
vmovshdup ymm2,ymm4
vpmuldq ymm3,ymm2,YMMWORD PTR [r8+96]
vpmuldq ymm2,ymm1,YMMWORD PTR [r8+32]
vpmulld ymm1,ymm11,YMMWORD PTR [r8+0]
vpmulld ymm11,ymm4,YMMWORD PTR [r8+64]
vmovshdup ymm4,ymm14
vmovshdup ymm14,ymm0
vpblendd ymm0,ymm14,ymm2,0xAA
vpblendd ymm14,ymm4,ymm3,0xAA
vpmulld ymm2,ymm0,ymm15
vpmulld ymm4,ymm14,ymm15
vpsubd ymm3,ymm11,ymm4
vpsubd ymm0,ymm1,ymm2
vperm2i128 ymm14,ymm12,ymm3,0x20
vperm2i128 ymm11,ymm12,ymm3,0x31
vperm2i128 ymm4,ymm13,ymm0,0x20
vperm2i128 ymm1,ymm13,ymm0,0x31
vmovdqu YMMWORD PTR [rdx+96],ymm11
vmovdqu YMMWORD PTR [rdx+0],ymm4
vmovdqu YMMWORD PTR [rdx+64],ymm14
vmovdqu YMMWORD PTR [rdx+32],ymm1
add rdx,128
add r8,128
sub eax,1
jne mb_inv_Sc_m_74
mov rdx,rdi
mov eax,8
.p2align 4
mb_inv_Sc_m_75:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+32]
vmovdqu ymm2,YMMWORD PTR [rdx+64]
vmovdqu ymm3,YMMWORD PTR [rdx+96]
vpsubd ymm4,ymm3,ymm2
vpsubd ymm11,ymm1,ymm0
vpaddd ymm12,ymm2,ymm3
vpaddd ymm13,ymm0,ymm1
vpmuldq ymm14,ymm4,YMMWORD PTR [r8+96]
vmovshdup ymm2,ymm4
vmovshdup ymm3,ymm11
vpmuldq ymm0,ymm11,YMMWORD PTR [r8+32]
vpmuldq ymm1,ymm3,YMMWORD PTR [r8+32]
vpmuldq ymm3,ymm2,YMMWORD PTR [r8+96]
vpmulld ymm2,ymm4,YMMWORD PTR [r8+64]
vpmulld ymm4,ymm11,YMMWORD PTR [r8+0]
vmovdqu YMMWORD PTR [rdx+64],ymm12
vmovdqu YMMWORD PTR [rdx+0],ymm13
vmovshdup ymm11,ymm14
vmovshdup ymm12,ymm0
vpblendd ymm13,ymm11,ymm3,0xAA
vpblendd ymm14,ymm12,ymm1,0xAA
vpmulld ymm0,ymm14,ymm15
vpmulld ymm11,ymm13,ymm15
vpsubd ymm3,ymm4,ymm0
vpsubd ymm12,ymm2,ymm11
vmovdqu YMMWORD PTR [rdx+32],ymm3
vmovdqu YMMWORD PTR [rdx+96],ymm12
add rdx,128
add r8,128
sub eax,1
jne mb_inv_Sc_m_75
mov rdx,rdi
mov eax,4
.p2align 4
mb_inv_Sc_m_77:
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,2
.p2align 4
mb_inv_Sc_m_76:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+64]
vmovdqu ymm2,YMMWORD PTR [rdx+128]
vmovdqu ymm3,YMMWORD PTR [rdx+192]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm3,ymm2
vpaddd ymm12,ymm0,ymm1
vpaddd ymm13,ymm2,ymm3
vmovshdup ymm14,ymm4
vpmuldq ymm0,ymm4,ymm6
vmovshdup ymm1,ymm11
vpmuldq ymm2,ymm11,ymm8
vpmuldq ymm3,ymm14,ymm6
vpmuldq ymm14,ymm1,ymm8
vpmulld ymm1,ymm4,ymm5
vpmulld ymm4,ymm11,ymm7
vpsubd ymm11,ymm13,ymm12
vpaddd ymm12,ymm12,ymm13
vmovshdup ymm13,ymm0
vmovshdup ymm0,ymm2
vmovshdup ymm2,ymm11
vmovdqu YMMWORD PTR [rdx+0],ymm12
vpblendd ymm12,ymm13,ymm3,0xAA
vpblendd ymm13,ymm0,ymm14,0xAA
vpmuldq ymm3,ymm11,ymm10
vpmuldq ymm0,ymm2,ymm10
vpmulld ymm14,ymm12,ymm15
vpmulld ymm2,ymm13,ymm15
vpmulld ymm12,ymm11,ymm9
vmovshdup ymm13,ymm3
vpsubd ymm11,ymm1,ymm14
vpsubd ymm3,ymm4,ymm2
vpblendd ymm1,ymm13,ymm0,0xAA
vpsubd ymm14,ymm3,ymm11
vpmulld ymm4,ymm1,ymm15
vpaddd ymm2,ymm11,ymm3
vmovshdup ymm13,ymm14
vpmuldq ymm0,ymm14,ymm10
vpmulld ymm1,ymm14,ymm9
vmovdqu YMMWORD PTR [rdx+64],ymm2
vpmuldq ymm11,ymm13,ymm10
vpsubd ymm3,ymm12,ymm4
vmovshdup ymm14,ymm0
vmovdqu YMMWORD PTR [rdx+128],ymm3
vpblendd ymm2,ymm14,ymm11,0xAA
vpmulld ymm13,ymm2,ymm15
vpsubd ymm12,ymm1,ymm13
vmovdqu YMMWORD PTR [rdx+192],ymm12
add rdx,32
sub ecx,1
jne mb_inv_Sc_m_76
add rdx,192
add r8,192
sub eax,1
jne mb_inv_Sc_m_77
mov rdx,rdi
vmovdqa ymm5,YMMWORD PTR [r8+0]
vmovdqa ymm6,YMMWORD PTR [r8+32]
vmovdqa ymm7,YMMWORD PTR [r8+64]
vmovdqa ymm8,YMMWORD PTR [r8+96]
vmovdqa ymm9,YMMWORD PTR [r8+128]
vmovdqa ymm10,YMMWORD PTR [r8+160]
mov ecx,8
.p2align 4
mb_inv_Sc_m_78:
vmovdqu ymm0,YMMWORD PTR [rdx+0]
vmovdqu ymm1,YMMWORD PTR [rdx+256]
vmovdqu ymm2,YMMWORD PTR [rdx+512]
vmovdqu ymm3,YMMWORD PTR [rdx+768]
vpsubd ymm4,ymm1,ymm0
vpsubd ymm11,ymm3,ymm2
vpaddd ymm12,ymm0,ymm1
vpaddd ymm13,ymm2,ymm3
vmovshdup ymm14,ymm4
vpmuldq ymm0,ymm4,ymm6
vmovshdup ymm1,ymm11
vpmuldq ymm2,ymm11,ymm8
vpmuldq ymm3,ymm14,ymm6
vpmuldq ymm14,ymm1,ymm8
vpmulld ymm1,ymm4,ymm5
vpmulld ymm4,ymm11,ymm7
vpsubd ymm11,ymm13,ymm12
vpaddd ymm12,ymm12,ymm13
vmovshdup ymm13,ymm11
vpmuldq ymm13,ymm13,ymm10
vmovshdup ymm0,ymm0
vmovshdup ymm2,ymm2
vpblendd ymm0,ymm0,ymm3,0xAA
vpblendd ymm3,ymm2,ymm14,0xAA
vpmuldq ymm2,ymm11,ymm10
vmovshdup ymm14,ymm12
vpmulld ymm0,ymm0,ymm15
vpmulld ymm3,ymm3,ymm15
vpmuldq ymm14,ymm14,YMMWORD PTR [r8+224]
vpmulld ymm11,ymm11,ymm9
vmovshdup ymm2,ymm2
vpblendd ymm2,ymm2,ymm13,0xAA
vpmulld ymm13,ymm12,YMMWORD PTR [r8+192]
vpmuldq ymm12,ymm12,YMMWORD PTR [r8+224]
vpmulld ymm2,ymm2,ymm15
vpsubd ymm1,ymm1,ymm0
vpsubd ymm0,ymm4,ymm3
vpsubd ymm4,ymm0,ymm1
vpaddd ymm3,ymm1,ymm0
vmovshdup ymm1,ymm12
vmovshdup ymm0,ymm4
vpmuldq ymm12,ymm4,ymm10
vpblendd ymm1,ymm1,ymm14,0xAA
vpmulld ymm14,ymm4,ymm9
vmovshdup ymm4,ymm3
vpmuldq ymm0,ymm0,ymm10
vpmulld ymm1,ymm1,ymm15
vpmuldq ymm4,ymm4,YMMWORD PTR [r8+224]
vpsubd ymm11,ymm11,ymm2
vpmuldq ymm2,ymm3,YMMWORD PTR [r8+224]
vmovshdup ymm12,ymm12
vpmulld ymm3,ymm3,YMMWORD PTR [r8+192]
vpblendd ymm12,ymm12,ymm0,0xAA
vpaddd ymm0,ymm11,ymm15
vpmulld ymm12,ymm12,ymm15
vpminud ymm11,ymm11,ymm0
vpsubd ymm0,ymm11,ymm15
vpminud ymm11,ymm11,ymm0
vmovshdup ymm0,ymm2
vmovdqu YMMWORD PTR [rdx+512],ymm11
vpblendd ymm2,ymm0,ymm4,0xAA
vpsubd ymm11,ymm13,ymm1
vpmulld ymm0,ymm2,ymm15
vpaddd ymm4,ymm11,ymm15
vpminud ymm13,ymm11,ymm4
vpsubd ymm1,ymm13,ymm15
vpminud ymm2,ymm13,ymm1
vmovdqu YMMWORD PTR [rdx+0],ymm2
vpsubd ymm11,ymm14,ymm12
vpaddd ymm4,ymm11,ymm15
vpminud ymm13,ymm11,ymm4
vpsubd ymm1,ymm13,ymm15
vpminud ymm2,ymm13,ymm1
vpsubd ymm14,ymm3,ymm0
vmovdqu YMMWORD PTR [rdx+768],ymm2
vpaddd ymm12,ymm14,ymm15
vpminud ymm11,ymm14,ymm12
vpsubd ymm4,ymm11,ymm15
vpminud ymm13,ymm11,ymm4
vmovdqu YMMWORD PTR [rdx+256],ymm13
add rdx,32
sub ecx,1
jne mb_inv_Sc_m_78
vzeroupper
ret
.section .rodata
.p2align 6
OURZ:
.byte 0x00,0xfe,0x3f,0x00,0x00,0xfe,0x3f,0x00,0xf7,0x64,0x00,0x00,0xf7,0x64,0x00,0x00,0x03,0x11,0x58,0x00,0x03,0x11,0x58,0x00,0x04,0xf5,0x77,0x00,0x04,0xf5,0x77,0x00,0x44,0x9e,0x03,0x00,0x44,0x9e,0x03,0x00,0x19,0x01,0x74,0x00,0x19,0x01,0x74,0x00,0x29,0x81,0x72,0x00,0x29,0x81,0x72,0x00,0x24,0x1e,0x07,0x00,0x24,0x1e,0x07,0x00,0x2b,0xde,0x1b,0x00,0x2b,0xde,0x1b,0x00,0x2b,0xe9,0x23,0x00,0x2b,0xe9,0x23,0x00,0xae,0x64,0x7a,0x00,0xae,0x64,0x7a,0x00,0x80,0xf4,0x5f,0x00,0x80,0xf4,0x5f,0x00,0x75,0x9a,0x2f,0x00,0x75,0x9a,0x2f,0x00,0x0a,0xdb,0x53,0x00,0x0a,0xdb,0x53,0x00,0x49,0x7a,0x2f,0x00,0x49,0x7a,0x2f,0x00,0x27,0xe5,0x28,0x00,0x27,0xe5,0x28,0x00,0x58,0x96,0x29,0x00,0x58,0x96,0x29,0x00,0x70,0xa0,0x0f,0x00,0x70,0xa0,0x0f,0x00,0xa5,0x65,0x6f,0x00,0xa5,0x65,0x6f,0x00,0x88,0xb7,0x36,0x00,0x88,0xb7,0x36,0x00,0x91,0x7d,0x77,0x00,0x91,0x7d,0x77,0x00,0xa1,0xca,0x6e,0x00,0xa1,0xca,0x6e,0x00,0x68,0xf9,0x27,0x00,0x68,0xf9,0x27,0x00,0x7c,0xb3,0x5f,0x00,0x7c,0xb3,0x5f,0x00,0xd7,0x8d,0x5f,0x00,0xd7,0x8d,0x5f,0x00,0xe8,0xfa,0x44,0x00,0xe8,0xfa,0x44,0x00,0xf8,0x84,0x6a,0x00,0xf8,0x84,0x6a,0x00,0x99,0xdc,0x4d,0x00,0x99,0xdc,0x4d,0x00,0x35,0xd0,0x1a,0x00,0x35,0xd0,0x1a,0x00,0x23,0x94,0x7f,0x00,0x23,0x94,0x7f,0x00,0x01,0x32,0x3d,0x00,0x01,0x32,0x3d,0x00,0xc5,0x45,0x04,0x00,0xc5,0x45,0x04,0x00,0x67,0x4a,0x29,0x00,0x67,0x4a,0x29,0x00,0x67,0x4a,0x29,0x00,0x67,0x4a,0x29,0x00,0x20,0x76,0x01,0x00,0x20,0x76,0x01,0x00,0x20,0x76,0x01,0x00,0x20,0x76,0x01,0x00,0xcd,0xf4,0x2e,0x00,0xcd,0xf4,0x2e,0x00,0xcd,0xf4,0x2e,0x00,0xcd,0xf4,0x2e,0x00,0xc5,0xde,0x35,0x00,0xc5,0xde,0x35,0x00,0xc5,0xde,0x35,0x00,0xc5,0xde,0x35,0x00,0x04,0x85,0x66,0x00,0x04,0x85,0x66,0x00,0x04,0x85,0x66,0x00,0x04,0x85,0x66,0x00,0x2d,0x10,0x49,0x00,0x2d,0x10,0x49,0x00,0x2d,0x10,0x49,0x00,0x2d,0x10,0x49,0x00,0xd5,0x27,0x59,0x00,0xd5,0x27,0x59,0x00,0xd5,0x27,0x59,0x00,0xd5,0x27,0x59,0x00,0xaf,0xbe,0x3b,0x00,0xaf,0xbe,0x3b,0x00,0xaf,0xbe,0x3b,0x00,0xaf,0xbe,0x3b,0x00,0x86,0xf5,0x44,0x00,0x86,0xf5,0x44,0x00,0x86,0xf5,0x44,0x00,0x86,0xf5,0x44,0x00,0x7d,0x6e,0x51,0x00,0x7d,0x6e,0x51,0x00,0x7d,0x6e,0x51,0x00,0x7d,0x6e,0x51,0x00,0x96,0x8a,0x36,0x00,0x96,0x8a,0x36,0x00,0x96,0x8a,0x36,0x00,0x96,0x8a,0x36,0x00,0x42,0x1e,0x54,0x00,0x42,0x1e,0x54,0x00,0x42,0x1e,0x54,0x00,0x42,0x1e,0x54,0x00,0x00,0x04,0x36,0x00,0x00,0x04,0x36,0x00,0x00,0x04,0x36,0x00,0x00,0x04,0x36,0x00,0x4e,0x4a,0x7b,0x00,0x4e,0x4a,0x7b,0x00,0x4e,0x4a,0x7b,0x00,0x4e,0x4a,0x7b,0x00,0x9c,0xd6,0x23,0x00,0x9c,0xd6,0x23,0x00,0x9c,0xd6,0x23,0x00,0x9c,0xd6,0x23,0x00,0x5e,0xa5,0x77,0x00,0x5e,0xa5,0x77,0x00,0x5e,0xa5,0x77,0x00,0x5e,0xa5,0x77,0x00,0x3e,0xf2,0x65,0x00,0x3e,0xf2,0x65,0x00,0x3e,0xf2,0x65,0x00,0x3e,0xf2,0x65,0x00,0xd7,0xca,0x66,0x00,0xd7,0xca,0x66,0x00,0xd7,0xca,0x66,0x00,0xd7,0xca,0x66,0x00,0x1e,0x7e,0x35,0x00,0x1e,0x7e,0x35,0x00,0x1e,0x7e,0x35,0x00,0x1e,0x7e,0x35,0x00,0x5a,0x8f,0x45,0x00,0x5a,0x8f,0x45,0x00,0x5a,0x8f,0x45,0x00,0x5a,0x8f,0x45,0x00,0x3f,0x84,0x35,0x00,0x3f,0x84,0x35,0x00,0x3f,0x84,0x35,0x00,0x3f,0x84,0x35,0x00,0x18,0x36,0x5f,0x00,0x18,0x36,0x5f,0x00,0x18,0x36,0x5f,0x00,0x18,0x36,0x5f,0x00,0x5d,0x74,0x67,0x00,0x5d,0x74,0x67,0x00,0x5d,0x74,0x67,0x00,0x5d,0x74,0x67,0x00,0x8c,0x73,0x38,0x00,0x8c,0x73,0x38,0x00,0x8c,0x73,0x38,0x00,0x8c,0x73,0x38,0x00,0xa8,0x63,0x0c,0x00,0xa8,0x63,0x0c,0x00,0xa8,0x63,0x0c,0x00,0xa8,0x63,0x0c,0x00,0x9a,0x1b,0x08,0x00,0x9a,0x1b,0x08,0x00,0x9a,0x1b,0x08,0x00,0x9a,0x1b,0x08,0x00,0x76,0x8f,0x0e,0x00,0x76,0x8f,0x0e,0x00,0x76,0x8f,0x0e,0x00,0x76,0x8f,0x0e,0x00,0x53,0x38,0x3b,0x00,0x53,0x38,0x3b,0x00,0x53,0x38,0x3b,0x00,0x53,0x38,0x3b,0x00,0x34,0x85,0x3b,0x00,0x34,0x85,0x3b,0x00,0x34,0x85,0x3b,0x00,0x34,0x85,0x3b,0x00,0x31,0xdc,0x58,0x00,0x31,0xdc,0x58,0x00,0x31,0xdc,0x58,0x00,0x31,0xdc,0x58,0x00,0x54,0x9d,0x1f,0x00,0x54,0x9d,0x1f,0x00,0x54,0x9d,0x1f,0x00,0x54,0x9d,0x1f,0x00,0x2e,0x2f,0x55,0x00,0x2e,0x2f,0x55,0x00,0x2e,0x2f,0x55,0x00,0x2e,0x2f,0x55,0x00,0xe6,0xe6,0x43,0x00,0xe6,0xe6,0x43,0x00,0xd0,0xc1,0x47,0x00,0xd0,0xc1,0x47,0x00,0x82,0x8c,0x68,0x00,0x82,0x8c,0x68,0x00,0x1a,0x78,0x51,0x00,0x1a,0x78,0x51,0x00,0x5e,0xb6,0x69,0x00,0x5e,0xb6,0x69,0x00,0xc7,0x35,0x21,0x00,0xc7,0x35,0x21,0x00,0xee,0x09,0x35,0x00,0xee,0x09,0x35,0x00,0xbc,0xaf,0x67,0x00,0xbc,0xaf,0x67,0x00,0x76,0xaf,0x6c,0x00,0x76,0xaf,0x6c,0x00,0x73,0x90,0x41,0x00,0x73,0x90,0x41,0x00,0x72,0x97,0x1d,0x00,0x72,0x97,0x1d,0x00,0xf7,0x9c,0x70,0x00,0xf7,0x9c,0x70,0x00,0x81,0x32,0x4f,0x00,0x81,0x32,0x4f,0x00,0xe1,0x70,0x48,0x00,0xe1,0x70,0x48,0x00,0xaf,0xb2,0x4f,0x00,0xaf,0xb2,0x4f,0x00,0xca,0xef,0x01,0x00,0xca,0xef,0x01,0x00,0xf2,0x10,0x34,0x00,0xf2,0x10,0x34,0x00,0x38,0xc6,0x20,0x00,0x38,0xc6,0x20,0x00,0x86,0xde,0x70,0x00,0x86,0xde,0x70,0x00,0x9f,0x6e,0x29,0x00,0x9f,0x6e,0x29,0x00,0xa4,0x97,0x52,0x00,0xa4,0x97,0x52,0x00,0x6e,0x9a,0x79,0x00,0x6e,0x9a,0x79,0x00,0x4c,0x84,0x47,0x00,0x4c,0x84,0x47,0x00,0x0a,0x14,0x5a,0x00,0x0a,0x14,0x5a,0x00,0x83,0xa2,0x75,0x00,0x83,0xa2,0x75,0x00,0x3c,0x86,0x7f,0x00,0x3c,0x86,0x7f,0x00,0x14,0x21,0x6d,0x00,0x14,0x21,0x6d,0x00,0xf8,0xe9,0x6b,0x00,0xf8,0xe9,0x6b,0x00,0xde,0x0b,0x7a,0x00,0xde,0x0b,0x7a,0x00,0x63,0x45,0x1c,0x00,0x63,0x45,0x1c,0x00,0xd4,0x95,0x14,0x00,0xd4,0x95,0x14,0x00,0x63,0x0c,0x6a,0x00,0x63,0x0c,0x6a,0x00,0xea,0xdb,0x4c,0x00,0xea,0xdb,0x4c,0x00,0x17,0xc4,0x07,0x00,0x17,0xc4,0x07,0x00,0xf0,0x0a,0x04,0x00,0xf0,0x0a,0x04,0x00,0x88,0x45,0x2f,0x00,0x88,0x45,0x2f,0x00,0x00,0xad,0x00,0x00,0x00,0xad,0x00,0x00,0x44,0xcd,0x0d,0x00,0x44,0xcd,0x0d,0x00,0xbf,0x16,0x6f,0x00,0xbf,0x16,0x6f,0x00,0x5a,0x67,0x3c,0x00,0x5a,0x67,0x3c,0x00,0xcb,0x0b,0x47,0x00,0xcb,0x0b,0x47,0x00,0x48,0x39,0x19,0x00,0x48,0x39,0x19,0x00,0x7f,0xbe,0x7f,0x00,0x7f,0xbe,0x7f,0x00,0xc1,0x49,0x4e,0x00,0xc1,0x49,0x4e,0x00,0x6c,0x75,0x24,0x00,0x6c,0x75,0x24,0x00,0xa1,0x98,0x0b,0x00,0xa1,0x98,0x0b,0x00,0xe0,0xa7,0x7c,0x00,0xe0,0xa7,0x7c,0x00,0x09,0xc8,0x6b,0x00,0x09,0xc8,0x6b,0x00,0x6c,0xe4,0x02,0x00,0x6c,0xe4,0x02,0x00,0xc2,0x36,0x30,0x00,0xc2,0x36,0x30,0x00,0x09,0xa8,0x49,0x00,0x09,0xa8,0x49,0x00,0xf7,0x9f,0x63,0x00,0xf7,0x9f,0x63,0x00,0x94,0x1c,0x5b,0x00,0x94,0x1c,0x5b,0x00,0x05,0x13,0x14,0x00,0x05,0x13,0x14,0x00,0xe1,0x2a,0x7d,0x00,0xe1,0x2a,0x7d,0x00,0x92,0x77,0x14,0x00,0x92,0x77,0x14,0x00,0x25,0x9e,0x13,0x00,0x25,0x9e,0x13,0x00,0x45,0x79,0x73,0x00,0x45,0x79,0x73,0x00,0xe1,0xb0,0x67,0x00,0xe1,0xb0,0x67,0x00,0x03,0xe8,0x69,0x00,0x03,0xe8,0x69,0x00,0xa3,0xce,0x51,0x00,0xa3,0xce,0x51,0x00,0x58,0x80,0x48,0x00,0x58,0x80,0x48,0x00,0x9d,0xa7,0x44,0x00,0x9d,0xa7,0x44,0x00,0xd9,0x97,0x3a,0x00,0xd9,0x97,0x3a,0x00,0x93,0xea,0x1f,0x00,0x5a,0xff,0x33,0x00,0x73,0xdf,0x4c,0x00,0xfb,0x3d,0x22,0x00,0xd4,0x58,0x23,0x00,0xf8,0x41,0x3a,0x00,0xa0,0x8b,0x5a,0x00,0x23,0x84,0x49,0x00,0xf5,0x12,0x04,0x00,0x87,0x25,0x25,0x00,0xa1,0x28,0x4a,0x00,0xfd,0x82,0x46,0x00,0xf1,0x04,0x6d,0x00,0x5d,0x9b,0x35,0x00,0x57,0x9b,0x6d,0x00,0xdf,0x25,0x4f,0x00,0x5e,0xbe,0x0d,0x00,0x1a,0x5e,0x1c,0x00,0x83,0x8f,0x07,0x00,0x8b,0x42,0x67,0x00,0xe6,0xe0,0x0d,0x00,0x5a,0x7f,0x0c,0x00,0x05,0x37,0x7f,0x00,0xfd,0xe6,0x77,0x00,0x22,0xe0,0x75,0x00,0xf7,0x3a,0x50,0x00,0x7e,0x99,0x49,0x00,0xd7,0xdc,0x77,0x00,0x84,0x00,0x1f,0x00,0x86,0xef,0x30,0x00,0x93,0x25,0x74,0x00,0xc3,0x01,0x49,0x00,0x19,0x39,0x05,0x00,0x0c,0x61,0x04,0x00,0xe7,0x72,0x34,0x00,0x3c,0xe0,0x4c,0x00,0x42,0xad,0x5a,0x00,0x1b,0xb0,0x3e,0x00,0xc7,0x7c,0x1a,0x00,0x24,0x19,0x03,0x00,0xe5,0x5e,0x2b,0x00,0x99,0x11,0x29,0x00,0x1c,0xe1,0x3d,0x00,0x84,0x09,0x13,0x00,0x3b,0x5a,0x58,0x00,0x71,0x4d,0x13,0x00,0x51,0xf0,0x25,0x00,0x46,0x5a,0x18,0x00,0x19,0x65,0x46,0x00,0xbe,0x14,0x13,0x00,0x8a,0x30,0x52,0x00,0x3f,0x85,0x1c,0x00,0x91,0x38,0x28,0x00,0x91,0xbb,0x49,0x00,0x4b,0x0b,0x1d,0x00,0xa7,0xd6,0x6f,0x00,0xbf,0x88,0x6b,0x00,0x1b,0xe1,0x12,0x00,0xe5,0xfd,0x78,0x00,0xc7,0x06,0x14,0x00,0x3f,0x3e,0x4d,0x00,0x30,0x0d,0x6a,0x00,0x83,0x72,0x32,0x00,0x6f,0xed,0x61,0x00,0x54,0x59,0x6c,0x00,0x99,0x40,0x1d,0x00,0x05,0xe4,0x16,0x00,0xe7,0xdb,0x0b,0x00,0x79,0x05,0x59,0x00,0xae,0xe5,0x6a,0x00,0xe8,0x1d,0x22,0x00,0xcf,0xf8,0x33,0x00,0x35,0x99,0x77,0x00,0x0d,0xaa,0x54,0x00,0x1c,0x71,0x58,0x00,0x13,0x0c,0x47,0x00,0xf9,0x5f,0x66,0x00,0x58,0xb1,0x63,0x00,0xd8,0x10,0x09,0x00,0x20,0x3e,0x46,0x00,0x59,0x26,0x61,0x00,0x8b,0x1d,0x25,0x00,0x98,0xdd,0x1d,0x00,0x98,0x68,0x33,0x00,0xb7,0x73,0x25,0x00,0x90,0x5c,0x7d,0x00,0xbb,0xd4,0x02,0x00,0xa8,0x73,0x6d,0x00,0xbf,0x4c,0x4f,0x00,0x1c,0x7c,0x02,0x00,0xa5,0x5c,0x0c,0x00,0x9a,0x37,0x19,0x00,0x08,0xaa,0x18,0x00,0x71,0xfd,0x2d,0x00,0x68,0x81,0x47,0x00,0x3e,0x6c,0x64,0x00,0x3d,0x81,0x51,0x00,0x39,0xc5,0x35,0x00,0xf7,0xc4,0x21,0x00,0xf5,0xfb,0x70,0x00,0x15,0x01,0x3b,0x00,0xc0,0x1d,0x04,0x00,0xe7,0x35,0x1a,0x00,0x0e,0x34,0x07,0x00,0x46,0x5d,0x79,0x00,0xd0,0x4c,0x1a,0x00,0x99,0x6e,0x66,0x00,0x34,0x06,0x6f,0x00,0xaf,0x5c,0x64,0x00,0x68,0x26,0x1d,0x00,0xdb,0xe5,0x7b,0x00,0xdc,0x5f,0x45,0x00,0x65,0x07,0x53,0x00,0xb0,0xc1,0x5d,0x00,0x93,0xcc,0x02,0x00,0x06,0xf8,0x70,0x00,0xde,0x73,0x79,0x00,0x0a,0xfd,0x5c,0x00,0x2a,0x9c,0x18,0x00,0xaa,0xc5,0x49,0x00,0x51,0x6a,0x77,0x00,0x2c,0xcf,0x3b,0x00,0xca,0x15,0x3c,0x00,0x68,0x5e,0x15,0x00,0x4f,0x23,0x7f,0x00,0xe0,0x16,0x6b,0x00,0xb7,0xf6,0x72,0x00,0xce,0x29,0x1e,0x00
.p2align 6
TB_mb_ntt_r4_mont:
.long 25847,25847,25847,25847,25847,25847,25847,25847
.long 2464201481,2464201481,2464201481,2464201481,2464201481,2464201481,2464201481,2464201481
.long 5771523,5771523,5771523,5771523,5771523,5771523,5771523,5771523
.long 1929875197,1929875197,1929875197,1929875197,1929875197,1929875197,1929875197,1929875197
.long 7861508,7861508,7861508,7861508,7861508,7861508,7861508,7861508
.long 1927777020,1927777020,1927777020,1927777020,1927777020,1927777020,1927777020,1927777020
.long 237124,237124,237124,237124,237124,237124,237124,237124
.long 2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252
.long 1826347,1826347,1826347,1826347,1826347,1826347,1826347,1826347
.long 3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501
.long 2353451,2353451,2353451,2353451,2353451,2353451,2353451,2353451
.long 1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077
.long 7602457,7602457,7602457,7602457,7602457,7602457,7602457,7602457
.long 2817056487,2817056487,2817056487,2817056487,2817056487,2817056487,2817056487,2817056487
.long 8021166,8021166,8021166,8021166,8021166,8021166,8021166,8021166
.long 1374673746,1374673746,1374673746,1374673746,1374673746,1374673746,1374673746,1374673746
.long 6288512,6288512,6288512,6288512,6288512,6288512,6288512,6288512
.long 1091570560,1091570560,1091570560,1091570560,1091570560,1091570560,1091570560,1091570560
.long 7504169,7504169,7504169,7504169,7504169,7504169,7504169,7504169
.long 2682805975,2682805975,2682805975,2682805975,2682805975,2682805975,2682805975,2682805975
.long 3119733,3119733,3119733,3119733,3119733,3119733,3119733,3119733
.long 1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947
.long 5495562,5495562,5495562,5495562,5495562,5495562,5495562,5495562
.long 3779781878,3779781878,3779781878,3779781878,3779781878,3779781878,3779781878,3779781878
.long 466468,466468,466468,466468,466468,466468,466468,466468
.long 2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052
.long 3111497,3111497,3111497,3111497,3111497,3111497,3111497,3111497
.long 285697463,285697463,285697463,285697463,285697463,285697463,285697463,285697463
.long 2680103,2680103,2680103,2680103,2680103,2680103,2680103,2680103
.long 3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561
.long 2725464,2725464,2725464,2725464,2725464,2725464,2725464,2725464
.long 2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992
.long 2706023,2706023,2706023,2706023,95776,95776,95776,95776
.long 1846138265,1846138265,1846138265,1846138265,1631226336,1631226336,1631226336,1631226336
.long 1024112,1024112,1024112,1024112,1024112,1024112,1024112,1024112
.long 2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896
.long 3077325,3077325,3077325,3077325,3530437,3530437,3530437,3530437
.long 1404529459,1404529459,1404529459,1404529459,2456912187,2456912187,2456912187,2456912187
.long 7300517,7300517,7300517,7300517,7300517,7300517,7300517,7300517
.long 1364982363,1364982363,1364982363,1364982363,1364982363,1364982363,1364982363,1364982363
.long 6718724,6718724,6718724,6718724,4788269,4788269,4788269,4788269
.long 2700671740,2700671740,2700671740,2700671740,1076973523,1076973523,1076973523,1076973523
.long 3585928,3585928,3585928,3585928,3585928,3585928,3585928,3585928
.long 3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392
.long 5842901,5842901,5842901,5842901,3915439,3915439,3915439,3915439
.long 1898723371,1898723371,1898723371,1898723371,594436433,594436433,594436433,594436433
.long 7830929,7830929,7830929,7830929,7830929,7830929,7830929,7830929
.long 2488689263,2488689263,2488689263,2488689263,2488689263,2488689263,2488689263,2488689263
.long 4519302,4519302,4519302,4519302,5336701,5336701,5336701,5336701
.long 202001018,202001018,202001018,202001018,475984259,475984259,475984259,475984259
.long 7260833,7260833,7260833,7260833,7260833,7260833,7260833,7260833
.long 4072478047,4072478047,4072478047,4072478047,4072478047,4072478047,4072478047,4072478047
.long 3574422,3574422,3574422,3574422,5512770,5512770,5512770,5512770
.long 561427818,561427818,561427818,561427818,2497946046,2497946046,2497946046,2497946046
.long 2619752,2619752,2619752,2619752,2619752,2619752,2619752,2619752
.long 346752664,346752664,346752664,346752664,346752664,346752664,346752664,346752664
.long 3539968,3539968,3539968,3539968,8079950,8079950,8079950,8079950
.long 1061813248,1061813248,1061813248,1061813248,2235233714,2235233714,2235233714,2235233714
.long 6271868,6271868,6271868,6271868,6271868,6271868,6271868,6271868
.long 3610299524,3610299524,3610299524,3610299524,3610299524,3610299524,3610299524,3610299524
.long 2348700,2348700,2348700,2348700,7841118,7841118,7841118,7841118
.long 1661512036,1661512036,1661512036,1661512036,1104976546,1104976546,1104976546,1104976546
.long 6262231,6262231,6262231,6262231,6262231,6262231,6262231,6262231
.long 2640679465,2640679465,2640679465,2640679465,2640679465,2640679465,2640679465,2640679465
.long 6681150,6681150,6681150,6681150,6736599,6736599,6736599,6736599
.long 1750224322,1750224322,1750224322,1750224322,901666089,901666089,901666089,901666089
.long 4520680,4520680,4520680,4520680,4520680,4520680,4520680,4520680
.long 878576920,878576920,878576920,878576920,878576920,878576920,878576920,878576920
.long 3505694,3505694,3505694,3505694,4558682,4558682,4558682,4558682
.long 3875979746,3875979746,3875979746,3875979746,2463051942,2463051942,2463051942,2463051942
.long 6980856,6980856,6980856,6980856,6980856,6980856,6980856,6980856
.long 1257667336,1257667336,1257667336,1257667336,1257667336,1257667336,1257667336,1257667336
.long 3507263,3507263,3507263,3507263,6239768,6239768,6239768,6239768
.long 1925356481,1925356481,1925356481,1925356481,3302869480,3302869480,3302869480,3302869480
.long 5102745,5102745,5102745,5102745,5102745,5102745,5102745,5102745
.long 748618599,748618599,748618599,748618599,748618599,748618599,748618599,748618599
.long 6779997,6779997,6779997,6779997,3699596,3699596,3699596,3699596
.long 3415010211,3415010211,3415010211,3415010211,2270563444,2270563444,2270563444,2270563444
.long 1757237,1757237,1757237,1757237,1757237,1757237,1757237,1757237
.long 3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171
.long 811944,811944,811944,811944,531354,531354,531354,531354
.long 2810092632,2810092632,2810092632,2810092632,1636082790,1636082790,1636082790,1636082790
.long 8360995,8360995,8360995,8360995,8360995,8360995,8360995,8360995
.long 2457603037,2457603037,2457603037,2457603037,2457603037,2457603037,2457603037,2457603037
.long 954230,954230,954230,954230,3881043,3881043,3881043,3881043
.long 285388938,285388938,285388938,285388938,1983539117,1983539117,1983539117,1983539117
.long 4010497,4010497,4010497,4010497,4010497,4010497,4010497,4010497
.long 1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191
.long 3900724,3900724,3900724,3900724,5823537,5823537,5823537,5823537
.long 1495136972,1495136972,1495136972,1495136972,950076367,950076367,950076367,950076367
.long 280005,280005,280005,280005,280005,280005,280005,280005
.long 1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139
.long 2071892,2071892,2071892,2071892,5582638,5582638,5582638,5582638
.long 1714807468,1714807468,1714807468,1714807468,952438994,952438994,952438994,952438994
.long 4450022,4450022,6851714,6851714,4702672,4702672,5339162,5339162
.long 1574918426,1574918426,654783358,654783358,2944286256,2944286256,1974159334,1974159334
.long 2091667,3407706,2316500,3817976,5037939,2244091,5933984,4817955
.long 3407706,3407706,3817976,3817976,2244091,2244091,4817955,4817955
.long 898413,3303063718,2931959596,3548823048,1363460237,3382600197,4264653920,1420958685
.long 3303063718,3303063718,3548823048,3548823048,3382600197,3382600197,1420958685,1420958685
.long 6927966,6927966,3475950,3475950,2176455,2176455,6795196,6795196
.long 2143979938,2143979938,2643277330,2643277330,2695227961,2695227961,4154511428,4154511428
.long 266997,2434439,7144689,3513181,4860065,4621053,7183191,5187039
.long 2434439,2434439,3513181,3513181,4621053,4621053,5187039,5187039
.long 605900043,44694137,326425359,2262746275,2267133791,3118062851,2611446953,2390030881
.long 44694137,44694137,2262746275,2262746275,3118062851,3118062851,2390030881,2390030881
.long 7122806,7122806,1939314,1939314,4296819,4296819,7380215,7380215
.long 1285853322,1285853322,1039411342,1039411342,993005453,993005453,2339406601,2339406601
.long 900702,1859098,909542,819034,495491,6767243,8337157,7857917
.long 1859098,1859098,819034,819034,6767243,6767243,7857917,7857917
.long 4280713634,421552614,517299994,3037216934,3280474237,818371957,2267031803,2368239875
.long 421552614,421552614,3037216934,3037216934,818371957,818371957,2368239875,2368239875
.long 5190273,5190273,5223087,5223087,4747489,4747489,126922,126922
.long 1440787839,1440787839,2765778257,2765778257,3726339871,3726339871,2131021878,2131021878
.long 7725090,5257975,2031748,3207046,4823422,7855319,7611795,4784579
.long 5257975,5257975,3207046,3207046,7855319,7855319,4784579,4784579
.long 3431325662,2547049737,1372618620,2363379834,2475075202,325927721,4166613613,3036585533
.long 2547049737,2547049737,2363379834,2363379834,325927721,325927721,3036585533,3036585533
.long 3412210,3412210,7396998,7396998,2147896,2147896,2715295,2715295
.long 783134478,783134478,247357818,247357818,588790216,588790216,2776805729,2776805729
.long 342297,286988,5942594,4108315,3437287,5038140,1735879,203044
.long 286988,286988,4108315,4108315,5038140,5038140,203044,203044
.long 2170005223,3386515188,1123881662,3409833957,1223601433,2443943876,4157383481,2664982236
.long 3386515188,3386515188,3409833957,3409833957,2443943876,2443943876,2664982236,2664982236
.long 5412772,5412772,4686924,4686924,7969390,7969390,5903370,5903370
.long 4005095516,4005095516,86965172,86965172,1262003602,1262003602,2586094582,2586094582
.long 2842341,2691481,5790267,1265009,4055324,1247620,2486353,1595974
.long 2691481,2691481,1265009,1265009,1247620,1247620,1595974,1595974
.long 1920467227,1176751719,635454917,2327745167,1637785316,1354528380,642772911,4288603578
.long 1176751719,1176751719,2327745167,2327745167,1354528380,1354528380,4288603578,4288603578
.long 7709315,7709315,7151892,7151892,8357436,8357436,7072248,7072248
.long 2159672701,2159672701,2507169516,2507169516,1018755524,1018755524,2656376328,2656376328
.long 4613401,1250494,2635921,4832145,5386378,1869119,1903435,7329447
.long 1250494,1250494,4832145,4832145,1869119,1869119,7329447,7329447
.long 1536588519,72690498,4249200495,1287922799,3600584566,314284737,3623457973,3158002009
.long 72690498,72690498,1287922799,1287922799,314284737,314284737,3158002009,3158002009
.long 7998430,7998430,1349076,1349076,1852771,1852771,6949987,6949987
.long 889861154,889861154,120646188,120646188,2629261981,2629261981,1669960605,1669960605
.long 7047359,1237275,5062207,6950192,7929317,1312455,3306115,6417775
.long 1237275,1237275,6950192,6950192,1312455,1312455,6417775,6417775
.long 4059862849,3309944549,2070602177,2515530448,1045062171,3331529017,3875351933,3178246801
.long 3309944549,3309944549,2515530448,2515530448,3331529017,3331529017,3178246801,3178246801
.long 5037034,5037034,264944,264944,508951,508951,3097992,3097992
.long 2973099030,2973099030,916321552,916321552,3069533161,3069533161,3139418744,3139418744
.long 7100756,1917081,5834105,7005614,1500165,777191,2235880,3406031
.long 1917081,1917081,7005614,7005614,777191,777191,3406031,3406031
.long 3462997676,1078959975,3078085255,3252640338,300448763,3690415129,270590488,2888967985
.long 1078959975,1078959975,3252640338,3252640338,3690415129,3690415129,2888967985,2888967985
.long 44288,44288,7280319,7280319,904516,904516,3958618,3958618
.long 1784632064,1784632064,2151221569,2151221569,3628708540,3628708540,3084408998,3084408998
.long 7838005,5548557,6709241,6533464,5796124,4656147,594136,4603424
.long 5548557,5548557,6533464,6533464,4656147,4656147,4603424,4603424
.long 3538011851,1021949427,1276805127,3580972712,260312804,3686175725,3923504936,3354771936
.long 1021949427,1021949427,3580972712,3580972712,3686175725,3686175725,3354771936,3354771936
.long 4656075,4656075,8371839,8371839,1653064,1653064,5130689,5130689
.long 3619656757,3619656757,1261461889,1261461889,1555941048,1555941048,318346815,318346815
.long 6366809,2432395,2454455,8215696,1957272,3369112,185531,7173032
.long 2432395,2432395,8215696,8215696,3369112,3369112,7173032,7173032
.long 2740173223,4121526901,1357098057,1542497136,2955879016,2126092136,384158533,2233306200
.long 4121526901,4121526901,1542497136,1542497136,2126092136,2126092136,2233306200,2233306200
.long 2389356,2389356,8169440,8169440,759969,759969,7063561,7063561
.long 1999506068,1999506068,3666303008,3666303008,1499481951,1499481951,1729304567,1729304567
.long 5196991,162844,1616392,3014001,810149,1652634,4686184,6581310
.long 162844,162844,3014001,3014001,1652634,1652634,6581310,6581310
.long 2040058689,1316619236,3467007480,883155599,853476187,1039370342,596344472,2568213442
.long 1316619236,1316619236,883155599,883155599,1039370342,1039370342,2568213442,2568213442
.long 189548,189548,4827145,4827145,3159746,3159746,6529015,6529015
.long 695180180,695180180,2872391671,2872391671,1375177022,1375177022,2870837257,2870837257
.long 5341501,3523897,3866901,269760,2213111,7404533,1717735,472078
.long 3523897,3523897,269760,269760,7404533,7404533,472078,472078
.long 2047270595,4288879303,3592576747,1547952704,1723816713,110126091,279505433,3900115954
.long 4288879303,4288879303,1547952704,1547952704,110126091,110126091,3900115954,3900115954
.long 5971092,5971092,8202977,8202977,1315589,1315589,1341330,1341330
.long 2517787500,2517787500,1185330463,1185330463,3960163579,3960163579,4059646062,4059646062
.long 7953734,1723600,6577327,1910376,6712985,7276084,8119771,4546524
.long 1723600,1723600,1910376,1910376,7276084,7276084,4546524,4546524
.long 1591599802,3729503024,260424529,4011186584,440824167,1758099916,71875109,3518963748
.long 3729503024,3729503024,4011186584,4011186584,1758099916,1758099916,3518963748,3518963748
.long 1285669,1285669,6795489,6795489,7567685,7567685,6940675,6940675
.long 178766299,178766299,4126945055,4126945055,518252219,518252219,3088431101,3088431101
.long 5441381,6144432,7959518,6094090,183443,7403526,1612842,4834730
.long 6144432,6144432,6094090,6094090,7403526,7403526,4834730,4834730
.long 3175110811,1600929360,1208667170,3171009270,2750075757,3415099386,1499603926,4093704790
.long 1600929360,1600929360,3171009270,3171009270,3415099386,3415099386,4093704790,4093704790
.long 5361315,5361315,4499357,4499357,4751448,4751448,3839961,3839961
.long 2337919325,2337919325,3309811811,3309811811,3148644264,3148644264,894060583,894060583
.long 7826001,3919660,8332111,7018208,3937738,1400424,7534263,1976782
.long 3919660,3919660,7018208,7018208,1400424,1400424,1976782,1976782
.long 4139677103,1809756372,2258042033,2360928544,973777462,3894256024,540420425,3920107058
.long 1809756372,1809756372,2360928544,2360928544,3894256024,3894256024,3920107058,3920107058
.p2align 6
TB_mb_inv_r4_mont:
.long 1976782,7534263,1400424,3937738,7018208,8332111,3919660,7826001
.long 7534263,7534263,3937738,3937738,8332111,8332111,7826001,7826001
.long 3920107058,540420425,3894256024,973777462,2360928544,2258042033,1809756372,4139677103
.long 540420425,540420425,973777462,973777462,2258042033,2258042033,4139677103,4139677103
.long 3839961,3839961,4751448,4751448,4499357,4499357,5361315,5361315
.long 894060583,894060583,3148644264,3148644264,3309811811,3309811811,2337919325,2337919325
.long 4834730,1612842,7403526,183443,6094090,7959518,6144432,5441381
.long 1612842,1612842,183443,183443,7959518,7959518,5441381,5441381
.long 4093704790,1499603926,3415099386,2750075757,3171009270,1208667170,1600929360,3175110811
.long 1499603926,1499603926,2750075757,2750075757,1208667170,1208667170,3175110811,3175110811
.long 6940675,6940675,7567685,7567685,6795489,6795489,1285669,1285669
.long 3088431101,3088431101,518252219,518252219,4126945055,4126945055,178766299,178766299
.long 4546524,8119771,7276084,6712985,1910376,6577327,1723600,7953734
.long 8119771,8119771,6712985,6712985,6577327,6577327,7953734,7953734
.long 3518963748,71875109,1758099916,440824167,4011186584,260424529,3729503024,1591599802
.long 71875109,71875109,440824167,440824167,260424529,260424529,1591599802,1591599802
.long 1341330,1341330,1315589,1315589,8202977,8202977,5971092,5971092
.long 4059646062,4059646062,3960163579,3960163579,1185330463,1185330463,2517787500,2517787500
.long 472078,1717735,7404533,2213111,269760,3866901,3523897,5341501
.long 1717735,1717735,2213111,2213111,3866901,3866901,5341501,5341501
.long 3900115954,279505433,110126091,1723816713,1547952704,3592576747,4288879303,2047270595
.long 279505433,279505433,1723816713,1723816713,3592576747,3592576747,2047270595,2047270595
.long 6529015,6529015,3159746,3159746,4827145,4827145,189548,189548
.long 2870837257,2870837257,1375177022,1375177022,2872391671,2872391671,695180180,695180180
.long 6581310,4686184,1652634,810149,3014001,1616392,162844,5196991
.long 4686184,4686184,810149,810149,1616392,1616392,5196991,5196991
.long 2568213442,596344472,1039370342,853476187,883155599,3467007480,1316619236,2040058689
.long 596344472,596344472,853476187,853476187,3467007480,3467007480,2040058689,2040058689
.long 7063561,7063561,759969,759969,8169440,8169440,2389356,2389356
.long 1729304567,1729304567,1499481951,1499481951,3666303008,3666303008,1999506068,1999506068
.long 7173032,185531,3369112,1957272,8215696,2454455,2432395,6366809
.long 185531,185531,1957272,1957272,2454455,2454455,6366809,6366809
.long 2233306200,384158533,2126092136,2955879016,1542497136,1357098057,4121526901,2740173223
.long 384158533,384158533,2955879016,2955879016,1357098057,1357098057,2740173223,2740173223
.long 5130689,5130689,1653064,1653064,8371839,8371839,4656075,4656075
.long 318346815,318346815,1555941048,1555941048,1261461889,1261461889,3619656757,3619656757
.long 4603424,594136,4656147,5796124,6533464,6709241,5548557,7838005
.long 594136,594136,5796124,5796124,6709241,6709241,7838005,7838005
.long 3354771936,3923504936,3686175725,260312804,3580972712,1276805127,1021949427,3538011851
.long 3923504936,3923504936,260312804,260312804,1276805127,1276805127,3538011851,3538011851
.long 3958618,3958618,904516,904516,7280319,7280319,44288,44288
.long 3084408998,3084408998,3628708540,3628708540,2151221569,2151221569,1784632064,1784632064
.long 3406031,2235880,777191,1500165,7005614,5834105,1917081,7100756
.long 2235880,2235880,1500165,1500165,5834105,5834105,7100756,7100756
.long 2888967985,270590488,3690415129,300448763,3252640338,3078085255,1078959975,3462997676
.long 270590488,270590488,300448763,300448763,3078085255,3078085255,3462997676,3462997676
.long 3097992,3097992,508951,508951,264944,264944,5037034,5037034
.long 3139418744,3139418744,3069533161,3069533161,916321552,916321552,2973099030,2973099030
.long 6417775,3306115,1312455,7929317,6950192,5062207,1237275,7047359
.long 3306115,3306115,7929317,7929317,5062207,5062207,7047359,7047359
.long 3178246801,3875351933,3331529017,1045062171,2515530448,2070602177,3309944549,4059862849
.long 3875351933,3875351933,1045062171,1045062171,2070602177,2070602177,4059862849,4059862849
.long 6949987,6949987,1852771,1852771,1349076,1349076,7998430,7998430
.long 1669960605,1669960605,2629261981,2629261981,120646188,120646188,889861154,889861154
.long 7329447,1903435,1869119,5386378,4832145,2635921,1250494,4613401
.long 1903435,1903435,5386378,5386378,2635921,2635921,4613401,4613401
.long 3158002009,3623457973,314284737,3600584566,1287922799,4249200495,72690498,1536588519
.long 3623457973,3623457973,3600584566,3600584566,4249200495,4249200495,1536588519,1536588519
.long 7072248,7072248,8357436,8357436,7151892,7151892,7709315,7709315
.long 2656376328,2656376328,1018755524,1018755524,2507169516,2507169516,2159672701,2159672701
.long 1595974,2486353,1247620,4055324,1265009,5790267,2691481,2842341
.long 2486353,2486353,4055324,4055324,5790267,5790267,2842341,2842341
.long 4288603578,642772911,1354528380,1637785316,2327745167,635454917,1176751719,1920467227
.long 642772911,642772911,1637785316,1637785316,635454917,635454917,1920467227,1920467227
.long 5903370,5903370,7969390,7969390,4686924,4686924,5412772,5412772
.long 2586094582,2586094582,1262003602,1262003602,86965172,86965172,4005095516,4005095516
.long 203044,1735879,5038140,3437287,4108315,5942594,286988,342297
.long 1735879,1735879,3437287,3437287,5942594,5942594,342297,342297
.long 2664982236,4157383481,2443943876,1223601433,3409833957,1123881662,3386515188,2170005223
.long 4157383481,4157383481,1223601433,1223601433,1123881662,1123881662,2170005223,2170005223
.long 2715295,2715295,2147896,2147896,7396998,7396998,3412210,3412210
.long 2776805729,2776805729,588790216,588790216,247357818,247357818,783134478,783134478
.long 4784579,7611795,7855319,4823422,3207046,2031748,5257975,7725090
.long 7611795,7611795,4823422,4823422,2031748,2031748,7725090,7725090
.long 3036585533,4166613613,325927721,2475075202,2363379834,1372618620,2547049737,3431325662
.long 4166613613,4166613613,2475075202,2475075202,1372618620,1372618620,3431325662,3431325662
.long 126922,126922,4747489,4747489,5223087,5223087,5190273,5190273
.long 2131021878,2131021878,3726339871,3726339871,2765778257,2765778257,1440787839,1440787839
.long 7857917,8337157,6767243,495491,819034,909542,1859098,900702
.long 8337157,8337157,495491,495491,909542,909542,900702,900702
.long 2368239875,2267031803,818371957,3280474237,3037216934,517299994,421552614,4280713634
.long 2267031803,2267031803,3280474237,3280474237,517299994,517299994,4280713634,4280713634
.long 7380215,7380215,4296819,4296819,1939314,1939314,7122806,7122806
.long 2339406601,2339406601,993005453,993005453,1039411342,1039411342,1285853322,1285853322
.long 5187039,7183191,4621053,4860065,3513181,7144689,2434439,266997
.long 7183191,7183191,4860065,4860065,7144689,7144689,266997,266997
.long 2390030881,2611446953,3118062851,2267133791,2262746275,326425359,44694137,605900043
.long 2611446953,2611446953,2267133791,2267133791,326425359,326425359,605900043,605900043
.long 6795196,6795196,2176455,2176455,3475950,3475950,6927966,6927966
.long 4154511428,4154511428,2695227961,2695227961,2643277330,2643277330,2143979938,2143979938
.long 4817955,5933984,2244091,5037939,3817976,2316500,3407706,2091667
.long 5933984,5933984,5037939,5037939,2316500,2316500,2091667,2091667
.long 1420958685,4264653920,3382600197,1363460237,3548823048,2931959596,3303063718,898413
.long 4264653920,4264653920,1363460237,1363460237,2931959596,2931959596,898413,898413
.long 5339162,5339162,4702672,4702672,6851714,6851714,4450022,4450022
.long 1974159334,1974159334,2944286256,2944286256,654783358,654783358,1574918426,1574918426
.long 5582638,5582638,5582638,5582638,2071892,2071892,2071892,2071892
.long 952438994,952438994,952438994,952438994,1714807468,1714807468,1714807468,1714807468
.long 280005,280005,280005,280005,280005,280005,280005,280005
.long 1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139
.long 5823537,5823537,5823537,5823537,3900724,3900724,3900724,3900724
.long 950076367,950076367,950076367,950076367,1495136972,1495136972,1495136972,1495136972
.long 4010497,4010497,4010497,4010497,4010497,4010497,4010497,4010497
.long 1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191
.long 3881043,3881043,3881043,3881043,954230,954230,954230,954230
.long 1983539117,1983539117,1983539117,1983539117,285388938,285388938,285388938,285388938
.long 8360995,8360995,8360995,8360995,8360995,8360995,8360995,8360995
.long 2457603037,2457603037,2457603037,2457603037,2457603037,2457603037,2457603037,2457603037
.long 531354,531354,531354,531354,811944,811944,811944,811944
.long 1636082790,1636082790,1636082790,1636082790,2810092632,2810092632,2810092632,2810092632
.long 1757237,1757237,1757237,1757237,1757237,1757237,1757237,1757237
.long 3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171
.long 3699596,3699596,3699596,3699596,6779997,6779997,6779997,6779997
.long 2270563444,2270563444,2270563444,2270563444,3415010211,3415010211,3415010211,3415010211
.long 5102745,5102745,5102745,5102745,5102745,5102745,5102745,5102745
.long 748618599,748618599,748618599,748618599,748618599,748618599,748618599,748618599
.long 6239768,6239768,6239768,6239768,3507263,3507263,3507263,3507263
.long 3302869480,3302869480,3302869480,3302869480,1925356481,1925356481,1925356481,1925356481
.long 6980856,6980856,6980856,6980856,6980856,6980856,6980856,6980856
.long 1257667336,1257667336,1257667336,1257667336,1257667336,1257667336,1257667336,1257667336
.long 4558682,4558682,4558682,4558682,3505694,3505694,3505694,3505694
.long 2463051942,2463051942,2463051942,2463051942,3875979746,3875979746,3875979746,3875979746
.long 4520680,4520680,4520680,4520680,4520680,4520680,4520680,4520680
.long 878576920,878576920,878576920,878576920,878576920,878576920,878576920,878576920
.long 6736599,6736599,6736599,6736599,6681150,6681150,6681150,6681150
.long 901666089,901666089,901666089,901666089,1750224322,1750224322,1750224322,1750224322
.long 6262231,6262231,6262231,6262231,6262231,6262231,6262231,6262231
.long 2640679465,2640679465,2640679465,2640679465,2640679465,2640679465,2640679465,2640679465
.long 7841118,7841118,7841118,7841118,2348700,2348700,2348700,2348700
.long 1104976546,1104976546,1104976546,1104976546,1661512036,1661512036,1661512036,1661512036
.long 6271868,6271868,6271868,6271868,6271868,6271868,6271868,6271868
.long 3610299524,3610299524,3610299524,3610299524,3610299524,3610299524,3610299524,3610299524
.long 8079950,8079950,8079950,8079950,3539968,3539968,3539968,3539968
.long 2235233714,2235233714,2235233714,2235233714,1061813248,1061813248,1061813248,1061813248
.long 2619752,2619752,2619752,2619752,2619752,2619752,2619752,2619752
.long 346752664,346752664,346752664,346752664,346752664,346752664,346752664,346752664
.long 5512770,5512770,5512770,5512770,3574422,3574422,3574422,3574422
.long 2497946046,2497946046,2497946046,2497946046,561427818,561427818,561427818,561427818
.long 7260833,7260833,7260833,7260833,7260833,7260833,7260833,7260833
.long 4072478047,4072478047,4072478047,4072478047,4072478047,4072478047,4072478047,4072478047
.long 5336701,5336701,5336701,5336701,4519302,4519302,4519302,4519302
.long 475984259,475984259,475984259,475984259,202001018,202001018,202001018,202001018
.long 7830929,7830929,7830929,7830929,7830929,7830929,7830929,7830929
.long 2488689263,2488689263,2488689263,2488689263,2488689263,2488689263,2488689263,2488689263
.long 3915439,3915439,3915439,3915439,5842901,5842901,5842901,5842901
.long 594436433,594436433,594436433,594436433,1898723371,1898723371,1898723371,1898723371
.long 3585928,3585928,3585928,3585928,3585928,3585928,3585928,3585928
.long 3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392
.long 4788269,4788269,4788269,4788269,6718724,6718724,6718724,6718724
.long 1076973523,1076973523,1076973523,1076973523,2700671740,2700671740,2700671740,2700671740
.long 7300517,7300517,7300517,7300517,7300517,7300517,7300517,7300517
.long 1364982363,1364982363,1364982363,1364982363,1364982363,1364982363,1364982363,1364982363
.long 3530437,3530437,3530437,3530437,3077325,3077325,3077325,3077325
.long 2456912187,2456912187,2456912187,2456912187,1404529459,1404529459,1404529459,1404529459
.long 1024112,1024112,1024112,1024112,1024112,1024112,1024112,1024112
.long 2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896
.long 95776,95776,95776,95776,2706023,2706023,2706023,2706023
.long 1631226336,1631226336,1631226336,1631226336,1846138265,1846138265,1846138265,1846138265
.long 2725464,2725464,2725464,2725464,2725464,2725464,2725464,2725464
.long 2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992
.long 2680103,2680103,2680103,2680103,2680103,2680103,2680103,2680103
.long 3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561
.long 3111497,3111497,3111497,3111497,3111497,3111497,3111497,3111497
.long 285697463,285697463,285697463,285697463,285697463,285697463,285697463,285697463
.long 466468,466468,466468,466468,466468,466468,466468,466468
.long 2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052
.long 5495562,5495562,5495562,5495562,5495562,5495562,5495562,5495562
.long 3779781878,3779781878,3779781878,3779781878,3779781878,3779781878,3779781878,3779781878
.long 3119733,3119733,3119733,3119733,3119733,3119733,3119733,3119733
.long 1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947
.long 7504169,7504169,7504169,7504169,7504169,7504169,7504169,7504169
.long 2682805975,2682805975,2682805975,2682805975,2682805975,2682805975,2682805975,2682805975
.long 6288512,6288512,6288512,6288512,6288512,6288512,6288512,6288512
.long 1091570560,1091570560,1091570560,1091570560,1091570560,1091570560,1091570560,1091570560
.long 8021166,8021166,8021166,8021166,8021166,8021166,8021166,8021166
.long 1374673746,1374673746,1374673746,1374673746,1374673746,1374673746,1374673746,1374673746
.long 7602457,7602457,7602457,7602457,7602457,7602457,7602457,7602457
.long 2817056487,2817056487,2817056487,2817056487,2817056487,2817056487,2817056487,2817056487
.long 2353451,2353451,2353451,2353451,2353451,2353451,2353451,2353451
.long 1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077
.long 1826347,1826347,1826347,1826347,1826347,1826347,1826347,1826347
.long 3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501
.long 237124,237124,237124,237124,237124,237124,237124,237124
.long 2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252
.long 7861508,7861508,7861508,7861508,7861508,7861508,7861508,7861508
.long 1927777020,1927777020,1927777020,1927777020,1927777020,1927777020,1927777020,1927777020
.long 5771523,5771523,5771523,5771523,5771523,5771523,5771523,5771523
.long 1929875197,1929875197,1929875197,1929875197,1929875197,1929875197,1929875197,1929875197
.long 4404704,4404704,4404704,4404704,4404704,4404704,4404704,4404704
.long 151046688,151046688,151046688,151046688,151046688,151046688,151046688,151046688
.long 41978,41978,41978,41978,41978,41978,41978,41978
.long 8395782,8395782,8395782,8395782,8395782,8395782,8395782,8395782
.p2align 6
TB_mb_ntt_r4_shoup:
.long 4291395073,4291395073,4291395073,4291395073,4291395073,4291395073,4291395073,4291395073
.long 2464201481,2464201481,2464201481,2464201481,2464201481,2464201481,2464201481,2464201481
.long 3765607,3765607,3765607,3765607,3765607,3765607,3765607,3765607
.long 1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198
.long 3761513,3761513,3761513,3761513,3761513,3761513,3761513,3761513
.long 1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021
.long 4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802
.long 2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252
.long 4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613
.long 3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501
.long 3542485,3542485,3542485,3542485,3542485,3542485,3542485,3542485
.long 1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077
.long 4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570
.long 2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488
.long 2682288,2682288,2682288,2682288,2682288,2682288,2682288,2682288
.long 1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747
.long 2129892,2129892,2129892,2129892,2129892,2129892,2129892,2129892
.long 1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561
.long 4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618
.long 2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976
.long 3764867,3764867,3764867,3764867,3764867,3764867,3764867,3764867
.long 1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947
.long 4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057
.long 3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879
.long 4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866
.long 2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052
.long 557458,557458,557458,557458,557458,557458,557458,557458
.long 285697463,285697463,285697463,285697463,285697463,285697463,285697463,285697463
.long 4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119
.long 3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561
.long 4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947
.long 2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992
.long 3602218,3602218,3602218,3602218,3182878,3182878,3182878,3182878
.long 1846138265,1846138265,1846138265,1846138265,1631226336,1631226336,1631226336,1631226336
.long 4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243
.long 2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896
.long 2740543,2740543,2740543,2740543,4291380850,4291380850,4291380850,4291380850
.long 1404529459,1404529459,1404529459,1404529459,2456912187,2456912187,2456912187,2456912187
.long 2663378,2663378,2663378,2663378,2663378,2663378,2663378,2663378
.long 1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364
.long 4291856478,4291856478,4291856478,4291856478,2101410,2101410,2101410,2101410
.long 2700671741,2700671741,2700671741,2700671741,1076973524,1076973524,1076973524,1076973524
.long 4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681
.long 3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392
.long 3704823,3704823,3704823,3704823,1159875,1159875,1159875,1159875
.long 1898723372,1898723372,1898723372,1898723372,594436433,594436433,594436433,594436433
.long 4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854
.long 2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264
.long 394148,394148,394148,394148,928749,928749,928749,928749
.long 202001019,202001019,202001019,202001019,475984260,475984260,475984260,475984260
.long 4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171
.long 4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048
.long 1095468,1095468,1095468,1095468,4291460916,4291460916,4291460916,4291460916
.long 561427818,561427818,561427818,561427818,2497946047,2497946047,2497946047,2497946047
.long 676590,676590,676590,676590,676590,676590,676590,676590
.long 346752664,346752664,346752664,346752664,346752664,346752664,346752664,346752664
.long 2071829,2071829,2071829,2071829,4290948307,4290948307,4290948307,4290948307
.long 1061813248,1061813248,1061813248,1061813248,2235233715,2235233715,2235233715,2235233715
.long 4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360
.long 3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525
.long 3241972,3241972,3241972,3241972,2156050,2156050,2156050,2156050
.long 1661512036,1661512036,1661512036,1661512036,1104976547,1104976547,1104976547,1104976547
.long 4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420
.long 2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466
.long 3415069,3415069,3415069,3415069,1759347,1759347,1759347,1759347
.long 1750224323,1750224323,1750224323,1750224323,901666090,901666090,901666090,901666090
.long 1714295,1714295,1714295,1714295,1714295,1714295,1714295,1714295
.long 878576921,878576921,878576921,878576921,878576921,878576921,878576921,878576921
.long 4294149760,4294149760,4294149760,4294149760,4291392830,4291392830,4291392830,4291392830
.long 3875979746,3875979746,3875979746,3875979746,2463051943,2463051943,2463051943,2463051943
.long 2453983,2453983,2453983,2453983,2453983,2453983,2453983,2453983
.long 1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337
.long 3756790,3756790,3756790,3756790,4293031497,4293031497,4293031497,4293031497
.long 1925356481,1925356481,1925356481,1925356481,3302869481,3302869481,3302869481,3302869481
.long 1460718,1460718,1460718,1460718,1460718,1460718,1460718,1460718
.long 748618600,748618600,748618600,748618600,748618600,748618600,748618600,748618600
.long 4293250308,4293250308,4293250308,4293250308,4291017243,4291017243,4291017243,4291017243
.long 3415010212,3415010212,3415010212,3415010212,2270563444,2270563444,2270563444,2270563444
.long 4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668
.long 3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171
.long 4292069982,4292069982,4292069982,4292069982,3192354,3192354,3192354,3192354
.long 2810092632,2810092632,2810092632,2810092632,1636082790,1636082790,1636082790,1636082790
.long 4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198
.long 2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038
.long 556856,556856,556856,556856,3870317,3870317,3870317,3870317
.long 285388938,285388938,285388938,285388938,1983539117,1983539117,1983539117,1983539117
.long 2815639,2815639,2815639,2815639,2815639,2815639,2815639,2815639
.long 1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191
.long 2917338,2917338,2917338,2917338,1853806,1853806,1853806,1853806
.long 1495136972,1495136972,1495136972,1495136972,950076368,950076368,950076368,950076368
.long 2283733,2283733,2283733,2283733,2283733,2283733,2283733,2283733
.long 1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139
.long 3345963,3345963,3345963,3345963,1858416,1858416,1858416,1858416
.long 1714807468,1714807468,1714807468,1714807468,952438995,952438995,952438995,952438995
.long 3073009,3073009,1277625,1277625,4292331823,4292331823,3852015,3852015
.long 1574918427,1574918427,654783359,654783359,2944286257,2944286257,1974159335,1974159335
.long 1753,4293031876,4292307771,4293511406,2660408,4293187069,4294908148,2772600
.long 898413,3303063718,2931959596,3548823048,1363460238,3382600197,4264653921,1420958686
.long 3303063718,3303063718,3548823048,3548823048,3382600197,3382600197,1420958686,1420958686
.long 4183372,4183372,4291744489,4291744489,4291845856,4291845856,4294693236,4294693236
.long 2143979939,2143979939,2643277330,2643277330,2695227961,2695227961,4154511429,4154511429
.long 1182243,87208,636927,4291001990,4291010551,4292670899,4291682381,4291250350
.long 605900043,44694137,326425360,2262746275,2267133792,3118062852,2611446954,2390030882
.long 44694137,44694137,2262746275,2262746275,3118062852,3118062852,2390030882,2390030882
.long 2508980,2508980,2028118,2028118,1937570,1937570,4291151571,4291151571
.long 1285853323,1285853323,1039411342,1039411342,993005454,993005454,2339406602,2339406602
.long 4294939484,822541,1009365,4292513151,4292987799,1596822,4291010352,4291207831
.long 4280713634,421552614,517299994,3037216934,3280474237,818371958,2267031804,2368239876
.long 421552614,421552614,3037216934,3037216934,818371958,818371958,2368239876,2368239876
.long 2811291,2811291,4291983515,4291983515,4293857780,4293857780,4158088,4158088
.long 1440787840,1440787840,2765778258,2765778258,3726339872,3726339872,2131021878,2131021878
.long 4293282143,4291556728,2678278,4291198348,4291416290,635956,4294716850,4292511919
.long 3431325663,2547049738,1372618620,2363379834,2475075203,325927722,4166613614,3036585534
.long 2547049738,2547049738,2363379834,2363379834,325927722,325927722,3036585534,3036585534
.long 1528066,1528066,482649,482649,1148858,1148858,4292005032,4292005032
.long 783134478,783134478,247357819,247357819,588790216,588790216,2776805729,2776805729
.long 4290821032,4293194708,2192938,4293240208,2387513,4291355546,4294698840,4291786840
.long 2170005223,3386515188,1123881663,3409833957,1223601433,2443943877,4157383481,2664982236
.long 3386515188,3386515188,3409833957,3409833957,2443943877,2443943877,2664982236,2664982236
.long 4294401693,4294401693,169688,169688,2462444,2462444,4291632913,4291632913
.long 4005095517,4005095517,86965173,86965173,1262003603,1262003603,2586094583,2586094583
.long 3747250,2296099,1239911,4291128817,3195676,2642980,1254190,4294954879
.long 1920467227,1176751719,635454918,2327745167,1637785316,1354528380,642772911,4288603578
.long 1176751719,1176751719,2327745167,2327745167,1354528380,1354528380,4288603578,4288603578
.long 4290800871,4290800871,4291478913,4291478913,1987814,1987814,4291770048,4291770048
.long 2159672702,2159672702,2507169517,2507169517,1018755525,1018755525,2656376329,2656376329
.long 2998219,141835,4294877995,2513018,4293612404,613238,4293657035,4292748829
.long 1536588520,72690498,4249200495,1287922800,3600584567,314284737,3623457973,3158002010
.long 72690498,72690498,1287922800,1287922800,314284737,314284737,3158002010,3158002010
.long 1736313,1736313,235407,235407,4291717142,4291717142,3258457,3258457
.long 889861155,889861155,120646188,120646188,2629261981,2629261981,1669960606,1669960606
.long 4294508556,4293045302,4040196,4291495227,2039144,4293087418,4294148535,4292788331
.long 4059862850,3309944549,2070602178,2515530449,1045062172,3331529017,3875351933,3178246802
.long 3309944549,3309944549,2515530449,2515530449,3331529017,3331529017,3178246802,3178246802
.long 4292388043,4292388043,1787943,1787943,4292576207,4292576207,4292712569,4292712569
.long 2973099031,2973099031,916321552,916321552,3069533161,3069533161,3139418744,3139418744
.long 4293343942,2105286,4292592894,4292933489,586241,4293787683,527981,4292223885
.long 3462997677,1078959975,3078085256,3252640339,300448763,3690415129,270590488,2888967985
.long 1078959975,1078959975,3252640339,3252640339,3690415129,3690415129,2888967985,2888967985
.long 3482206,3482206,4290784381,4290784381,4293667280,4293667280,4292605233,4292605233
.long 1784632064,1784632064,2151221570,2151221570,3628708540,3628708540,3084408998,3084408998
.long 4293490311,1994046,2491325,4293574137,507927,4293779411,4294242492,4293132770
.long 3538011852,1021949428,1276805128,3580972713,260312805,3686175726,3923504936,3354771937
.long 1021949428,1021949428,3580972713,3580972713,3686175726,3686175726,3354771937,3354771937
.long 4293649618,4293649618,2461387,2461387,3035980,3035980,621164,621164
.long 3619656758,3619656758,1261461890,1261461890,1555941048,1555941048,318346816,318346816
.long 4291933554,4294628876,2647994,3009748,4292354443,4148469,749577,4290944546
.long 2740173224,4121526901,1357098057,1542497137,2955879016,2126092136,384158533,2233306201
.long 4121526901,4121526901,1542497137,1542497137,2126092136,2126092136,2233306201,2233306201
.long 3901472,3901472,4293740635,4293740635,2925816,2925816,3374250,3374250
.long 1999506068,1999506068,3666303009,3666303009,1499481951,1499481951,1729304568,1729304568
.long 3980599,2569011,4293351766,1723229,1665318,2028038,1163598,4291598023
.long 2040058690,1316619236,3467007480,883155599,853476187,1039370342,596344473,2568213443
.long 1316619236,1316619236,883155599,883155599,1039370342,1039370342,2568213443,2568213443
.long 1356448,1356448,4292191541,4292191541,2683270,2683270,4292188508,4292188508
.long 695180180,695180180,2872391672,2872391672,1375177022,1375177022,2870837258,2870837258
.long 3994671,4294955417,4293596779,3020393,3363542,214880,545376,4294196855
.long 2047270596,4288879303,3592576747,1547952704,1723816713,110126092,279505433,3900115954
.long 4288879303,4288879303,1547952704,1547952704,110126092,110126092,3900115954,3900115954
.long 4291499631,4291499631,2312838,2312838,4294314021,4294314021,4294508133,4294508133
.long 2517787501,2517787501,1185330464,1185330464,3960163579,3960163579,4059646062,4059646062
.long 3105558,4293863952,508145,4294413578,860144,3430436,140244,4293453144
.long 1591599803,3729503024,260424530,4011186584,440824168,1758099917,71875110,3518963749
.long 3729503024,3729503024,4011186584,4011186584,1758099917,1758099917,3518963749,3518963749
.long 348812,348812,4294639448,4294639448,1011223,1011223,4292613081,4292613081
.long 178766299,178766299,4126945056,4126945056,518252220,518252220,3088431102,3088431102
.long 4292782212,3123762,2358373,4292774209,4291952876,4293250482,2926054,4294574589
.long 3175110812,1600929361,1208667171,3171009271,2750075757,3415099387,1499603926,4093704791
.long 1600929361,1600929361,3171009271,3171009271,3415099387,3415099387,4093704791,4093704791
.long 4291148669,4291148669,4293045043,4293045043,4292730570,4292730570,1744507,1744507
.long 2337919326,2337919326,3309811812,3309811812,3148644265,3148644265,894060583,894060583
.long 4294664291,3531229,4290992811,4291193565,1900052,4294185421,1054478,4294235862
.long 4139677104,1809756372,2258042034,2360928545,973777462,3894256024,540420426,3920107058
.long 1809756372,1809756372,2360928545,2360928545,3894256024,3894256024,3920107058,3920107058
.p2align 6
TB_mb_inv_r4_shoup:
.long 4294235862,1054478,4294185421,1900052,4291193565,4290992811,3531229,4294664291
.long 3920107058,540420426,3894256024,973777462,2360928545,2258042034,1809756372,4139677104
.long 540420426,540420426,973777462,973777462,2258042034,2258042034,4139677104,4139677104
.long 1744507,1744507,4292730570,4292730570,4293045043,4293045043,4291148669,4291148669
.long 894060583,894060583,3148644265,3148644265,3309811812,3309811812,2337919326,2337919326
.long 4294574589,2926054,4293250482,4291952876,4292774209,2358373,3123762,4292782212
.long 4093704791,1499603926,3415099387,2750075757,3171009271,1208667171,1600929361,3175110812
.long 1499603926,1499603926,2750075757,2750075757,1208667171,1208667171,3175110812,3175110812
.long 4292613081,4292613081,1011223,1011223,4294639448,4294639448,348812,348812
.long 3088431102,3088431102,518252220,518252220,4126945056,4126945056,178766299,178766299
.long 4293453144,140244,3430436,860144,4294413578,508145,4293863952,3105558
.long 3518963749,71875110,1758099917,440824168,4011186584,260424530,3729503024,1591599803
.long 71875110,71875110,440824168,440824168,260424530,260424530,1591599803,1591599803
.long 4294508133,4294508133,4294314021,4294314021,2312838,2312838,4291499631,4291499631
.long 4059646062,4059646062,3960163579,3960163579,1185330464,1185330464,2517787501,2517787501
.long 4294196855,545376,214880,3363542,3020393,4293596779,4294955417,3994671
.long 3900115954,279505433,110126092,1723816713,1547952704,3592576747,4288879303,2047270596
.long 279505433,279505433,1723816713,1723816713,3592576747,3592576747,2047270596,2047270596
.long 4292188508,4292188508,2683270,2683270,4292191541,4292191541,1356448,1356448
.long 2870837258,2870837258,1375177022,1375177022,2872391672,2872391672,695180180,695180180
.long 4291598023,1163598,2028038,1665318,1723229,4293351766,2569011,3980599
.long 2568213443,596344473,1039370342,853476187,883155599,3467007480,1316619236,2040058690
.long 596344473,596344473,853476187,853476187,3467007480,3467007480,2040058690,2040058690
.long 3374250,3374250,2925816,2925816,4293740635,4293740635,3901472,3901472
.long 1729304568,1729304568,1499481951,1499481951,3666303009,3666303009,1999506068,1999506068
.long 4290944546,749577,4148469,4292354443,3009748,2647994,4294628876,4291933554
.long 2233306201,384158533,2126092136,2955879016,1542497137,1357098057,4121526901,2740173224
.long 384158533,384158533,2955879016,2955879016,1357098057,1357098057,2740173224,2740173224
.long 621164,621164,3035980,3035980,2461387,2461387,4293649618,4293649618
.long 318346816,318346816,1555941048,1555941048,1261461890,1261461890,3619656758,3619656758
.long 4293132770,4294242492,4293779411,507927,4293574137,2491325,1994046,4293490311
.long 3354771937,3923504936,3686175726,260312805,3580972713,1276805128,1021949428,3538011852
.long 3923504936,3923504936,260312805,260312805,1276805128,1276805128,3538011852,3538011852
.long 4292605233,4292605233,4293667280,4293667280,4290784381,4290784381,3482206,3482206
.long 3084408998,3084408998,3628708540,3628708540,2151221570,2151221570,1784632064,1784632064
.long 4292223885,527981,4293787683,586241,4292933489,4292592894,2105286,4293343942
.long 2888967985,270590488,3690415129,300448763,3252640339,3078085256,1078959975,3462997677
.long 270590488,270590488,300448763,300448763,3078085256,3078085256,3462997677,3462997677
.long 4292712569,4292712569,4292576207,4292576207,1787943,1787943,4292388043,4292388043
.long 3139418744,3139418744,3069533161,3069533161,916321552,916321552,2973099031,2973099031
.long 4292788331,4294148535,4293087418,2039144,4291495227,4040196,4293045302,4294508556
.long 3178246802,3875351933,3331529017,1045062172,2515530449,2070602178,3309944549,4059862850
.long 3875351933,3875351933,1045062172,1045062172,2070602178,2070602178,4059862850,4059862850
.long 3258457,3258457,4291717142,4291717142,235407,235407,1736313,1736313
.long 1669960606,1669960606,2629261981,2629261981,120646188,120646188,889861155,889861155
.long 4292748829,4293657035,613238,4293612404,2513018,4294877995,141835,2998219
.long 3158002010,3623457973,314284737,3600584567,1287922800,4249200495,72690498,1536588520
.long 3623457973,3623457973,3600584567,3600584567,4249200495,4249200495,1536588520,1536588520
.long 4291770048,4291770048,1987814,1987814,4291478913,4291478913,4290800871,4290800871
.long 2656376329,2656376329,1018755525,1018755525,2507169517,2507169517,2159672702,2159672702
.long 4294954879,1254190,2642980,3195676,4291128817,1239911,2296099,3747250
.long 4288603578,642772911,1354528380,1637785316,2327745167,635454918,1176751719,1920467227
.long 642772911,642772911,1637785316,1637785316,635454918,635454918,1920467227,1920467227
.long 4291632913,4291632913,2462444,2462444,169688,169688,4294401693,4294401693
.long 2586094583,2586094583,1262003603,1262003603,86965173,86965173,4005095517,4005095517
.long 4291786840,4294698840,4291355546,2387513,4293240208,2192938,4293194708,4290821032
.long 2664982236,4157383481,2443943877,1223601433,3409833957,1123881663,3386515188,2170005223
.long 4157383481,4157383481,1223601433,1223601433,1123881663,1123881663,2170005223,2170005223
.long 4292005032,4292005032,1148858,1148858,482649,482649,1528066,1528066
.long 2776805729,2776805729,588790216,588790216,247357819,247357819,783134478,783134478
.long 4292511919,4294716850,635956,4291416290,4291198348,2678278,4291556728,4293282143
.long 3036585534,4166613614,325927722,2475075203,2363379834,1372618620,2547049738,3431325663
.long 4166613614,4166613614,2475075203,2475075203,1372618620,1372618620,3431325663,3431325663
.long 4158088,4158088,4293857780,4293857780,4291983515,4291983515,2811291,2811291
.long 2131021878,2131021878,3726339872,3726339872,2765778258,2765778258,1440787840,1440787840
.long 4291207831,4291010352,1596822,4292987799,4292513151,1009365,822541,4294939484
.long 2368239876,2267031804,818371958,3280474237,3037216934,517299994,421552614,4280713634
.long 2267031804,2267031804,3280474237,3280474237,517299994,517299994,4280713634,4280713634
.long 4291151571,4291151571,1937570,1937570,2028118,2028118,2508980,2508980
.long 2339406602,2339406602,993005454,993005454,1039411342,1039411342,1285853323,1285853323
.long 4291250350,4291682381,4292670899,4291010551,4291001990,636927,87208,1182243
.long 2390030882,2611446954,3118062852,2267133792,2262746275,326425360,44694137,605900043
.long 2611446954,2611446954,2267133792,2267133792,326425360,326425360,605900043,605900043
.long 4294693236,4294693236,4291845856,4291845856,4291744489,4291744489,4183372,4183372
.long 4154511429,4154511429,2695227961,2695227961,2643277330,2643277330,2143979939,2143979939
.long 2772600,4294908148,4293187069,2660408,4293511406,4292307771,4293031876,1753
.long 1420958686,4264653921,3382600197,1363460238,3548823048,2931959596,3303063718,898413
.long 4264653921,4264653921,1363460238,1363460238,2931959596,2931959596,898413,898413
.long 3852015,3852015,4292331823,4292331823,1277625,1277625,3073009,3073009
.long 1974159335,1974159335,2944286257,2944286257,654783359,654783359,1574918427,1574918427
.long 1858416,1858416,1858416,1858416,3345963,3345963,3345963,3345963
.long 952438995,952438995,952438995,952438995,1714807468,1714807468,1714807468,1714807468
.long 2283733,2283733,2283733,2283733,2283733,2283733,2283733,2283733
.long 1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139
.long 1853806,1853806,1853806,1853806,2917338,2917338,2917338,2917338
.long 950076368,950076368,950076368,950076368,1495136972,1495136972,1495136972,1495136972
.long 2815639,2815639,2815639,2815639,2815639,2815639,2815639,2815639
.long 1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191
.long 3870317,3870317,3870317,3870317,556856,556856,556856,556856
.long 1983539117,1983539117,1983539117,1983539117,285388938,285388938,285388938,285388938
.long 4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198
.long 2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038
.long 3192354,3192354,3192354,3192354,4292069982,4292069982,4292069982,4292069982
.long 1636082790,1636082790,1636082790,1636082790,2810092632,2810092632,2810092632,2810092632
.long 4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668
.long 3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171
.long 4291017243,4291017243,4291017243,4291017243,4293250308,4293250308,4293250308,4293250308
.long 2270563444,2270563444,2270563444,2270563444,3415010212,3415010212,3415010212,3415010212
.long 1460718,1460718,1460718,1460718,1460718,1460718,1460718,1460718
.long 748618600,748618600,748618600,748618600,748618600,748618600,748618600,748618600
.long 4293031497,4293031497,4293031497,4293031497,3756790,3756790,3756790,3756790
.long 3302869481,3302869481,3302869481,3302869481,1925356481,1925356481,1925356481,1925356481
.long 2453983,2453983,2453983,2453983,2453983,2453983,2453983,2453983
.long 1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337
.long 4291392830,4291392830,4291392830,4291392830,4294149760,4294149760,4294149760,4294149760
.long 2463051943,2463051943,2463051943,2463051943,3875979746,3875979746,3875979746,3875979746
.long 1714295,1714295,1714295,1714295,1714295,1714295,1714295,1714295
.long 878576921,878576921,878576921,878576921,878576921,878576921,878576921,878576921
.long 1759347,1759347,1759347,1759347,3415069,3415069,3415069,3415069
.long 901666090,901666090,901666090,901666090,1750224323,1750224323,1750224323,1750224323
.long 4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420
.long 2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466
.long 2156050,2156050,2156050,2156050,3241972,3241972,3241972,3241972
.long 1104976547,1104976547,1104976547,1104976547,1661512036,1661512036,1661512036,1661512036
.long 4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360
.long 3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525
.long 4290948307,4290948307,4290948307,4290948307,2071829,2071829,2071829,2071829
.long 2235233715,2235233715,2235233715,2235233715,1061813248,1061813248,1061813248,1061813248
.long 676590,676590,676590,676590,676590,676590,676590,676590
.long 346752664,346752664,346752664,346752664,346752664,346752664,346752664,346752664
.long 4291460916,4291460916,4291460916,4291460916,1095468,1095468,1095468,1095468
.long 2497946047,2497946047,2497946047,2497946047,561427818,561427818,561427818,561427818
.long 4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171
.long 4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048
.long 928749,928749,928749,928749,394148,394148,394148,394148
.long 475984260,475984260,475984260,475984260,202001019,202001019,202001019,202001019
.long 4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854
.long 2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264
.long 1159875,1159875,1159875,1159875,3704823,3704823,3704823,3704823
.long 594436433,594436433,594436433,594436433,1898723372,1898723372,1898723372,1898723372
.long 4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681
.long 3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392
.long 2101410,2101410,2101410,2101410,4291856478,4291856478,4291856478,4291856478
.long 1076973524,1076973524,1076973524,1076973524,2700671741,2700671741,2700671741,2700671741
.long 2663378,2663378,2663378,2663378,2663378,2663378,2663378,2663378
.long 1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364
.long 4291380850,4291380850,4291380850,4291380850,2740543,2740543,2740543,2740543
.long 2456912187,2456912187,2456912187,2456912187,1404529459,1404529459,1404529459,1404529459
.long 4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243
.long 2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896
.long 3182878,3182878,3182878,3182878,3602218,3602218,3602218,3602218
.long 1631226336,1631226336,1631226336,1631226336,1846138265,1846138265,1846138265,1846138265
.long 4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947
.long 2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992
.long 4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119
.long 3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561
.long 557458,557458,557458,557458,557458,557458,557458,557458
.long 285697463,285697463,285697463,285697463,285697463,285697463,285697463,285697463
.long 4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866
.long 2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052
.long 4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057
.long 3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879
.long 3764867,3764867,3764867,3764867,3764867,3764867,3764867,3764867
.long 1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947
.long 4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618
.long 2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976
.long 2129892,2129892,2129892,2129892,2129892,2129892,2129892,2129892
.long 1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561
.long 2682288,2682288,2682288,2682288,2682288,2682288,2682288,2682288
.long 1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747
.long 4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570
.long 2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488
.long 3542485,3542485,3542485,3542485,3542485,3542485,3542485,3542485
.long 1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077
.long 4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613
.long 3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501
.long 4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802
.long 2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252
.long 3761513,3761513,3761513,3761513,3761513,3761513,3761513,3761513
.long 1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021
.long 3765607,3765607,3765607,3765607,3765607,3765607,3765607,3765607
.long 1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198
.long 294725,294725,294725,294725,294725,294725,294725,294725
.long 151046689,151046689,151046689,151046689,151046689,151046689,151046689,151046689
.long 16382,16382,16382,16382,16382,16382,16382,16382
.long 8395782,8395782,8395782,8395782,8395782,8395782,8395782,8395782
.p2align 6
TB_mb_ntt_r4_hyb:
.long 25847,25847,25847,25847,25847,25847,25847,25847
.long 1830765815,1830765815,1830765815,1830765815,1830765815,1830765815,1830765815,1830765815
.long 4292358402,4292358402,4292358402,4292358402,4292358402,4292358402,4292358402,4292358402
.long 2365092098,2365092098,2365092098,2365092098,2365092098,2365092098,2365092098,2365092098
.long 4294448387,4294448387,4294448387,4294448387,4294448387,4294448387,4294448387,4294448387
.long 2367190275,2367190275,2367190275,2367190275,2367190275,2367190275,2367190275,2367190275
.long 237124,237124,237124,237124,237124,237124,237124,237124
.long 1640767044,1640767044,1640767044,1640767044,1640767044,1640767044,1640767044,1640767044
.long 1826347,1826347,1826347,1826347,1826347,1826347,1826347,1826347
.long 308362795,308362795,308362795,308362795,308362795,308362795,308362795,308362795
.long 2353451,2353451,2353451,2353451,2353451,2353451,2353451,2353451
.long 2479442219,2479442219,2479442219,2479442219,2479442219,2479442219,2479442219,2479442219
.long 4294189336,4294189336,4294189336,4294189336,4294189336,4294189336,4294189336,4294189336
.long 1477910808,1477910808,1477910808,1477910808,1477910808,1477910808,1477910808,1477910808
.long 4294608045,4294608045,4294608045,4294608045,4294608045,4294608045,4294608045,4294608045
.long 2920293549,2920293549,2920293549,2920293549,2920293549,2920293549,2920293549,2920293549
.long 4292875391,4292875391,4292875391,4292875391,4292875391,4292875391,4292875391,4292875391
.long 3203396735,3203396735,3203396735,3203396735,3203396735,3203396735,3203396735,3203396735
.long 4294091048,4294091048,4294091048,4294091048,4294091048,4294091048,4294091048,4294091048
.long 1612161320,1612161320,1612161320,1612161320,1612161320,1612161320,1612161320,1612161320
.long 3119733,3119733,3119733,3119733,3119733,3119733,3119733,3119733
.long 2365471349,2365471349,2365471349,2365471349,2365471349,2365471349,2365471349,2365471349
.long 4292082441,4292082441,4292082441,4292082441,4292082441,4292082441,4292082441,4292082441
.long 515185417,515185417,515185417,515185417,515185417,515185417,515185417,515185417
.long 466468,466468,466468,466468,466468,466468,466468,466468
.long 1640734244,1640734244,1640734244,1640734244,1640734244,1640734244,1640734244,1640734244
.long 3111497,3111497,3111497,3111497,3111497,3111497,3111497,3111497
.long 4009269833,4009269833,4009269833,4009269833,4009269833,4009269833,4009269833,4009269833
.long 2680103,2680103,2680103,2680103,2680103,2680103,2680103,2680103
.long 625853735,625853735,625853735,625853735,625853735,625853735,625853735,625853735
.long 2725464,2725464,2725464,2725464,2725464,2725464,2725464,2725464
.long 1727305304,1727305304,1727305304,1727305304,1727305304,1727305304,1727305304,1727305304
.long 2706023,2706023,2706023,2706023,95776,95776,95776,95776
.long 2448829031,2448829031,2448829031,2448829031,2663740960,2663740960,2663740960,2663740960
.long 1024112,1024112,1024112,1024112,1024112,1024112,1024112,1024112
.long 2082316400,2082316400,2082316400,2082316400,2082316400,2082316400,2082316400,2082316400
.long 3077325,3077325,3077325,3077325,3530437,3530437,3530437,3530437
.long 2890437837,2890437837,2890437837,2890437837,1838055109,1838055109,1838055109,1838055109
.long 4293887396,4293887396,4293887396,4293887396,4293887396,4293887396,4293887396,4293887396
.long 2929984932,2929984932,2929984932,2929984932,2929984932,2929984932,2929984932,2929984932
.long 4293305603,4293305603,4293305603,4293305603,4291375148,4291375148,4291375148,4291375148
.long 1594295555,1594295555,1594295555,1594295555,3217993772,3217993772,3217993772,3217993772
.long 3585928,3585928,3585928,3585928,3585928,3585928,3585928,3585928
.long 858240904,858240904,858240904,858240904,858240904,858240904,858240904,858240904
.long 4292429780,4292429780,4292429780,4292429780,3915439,3915439,3915439,3915439
.long 2396243924,2396243924,2396243924,2396243924,3700530863,3700530863,3700530863,3700530863
.long 4294417808,4294417808,4294417808,4294417808,4294417808,4294417808,4294417808,4294417808
.long 1806278032,1806278032,1806278032,1806278032,1806278032,1806278032,1806278032,1806278032
.long 4291106181,4291106181,4291106181,4291106181,4291923580,4291923580,4291923580,4291923580
.long 4092966277,4092966277,4092966277,4092966277,3818983036,3818983036,3818983036,3818983036
.long 4293847712,4293847712,4293847712,4293847712,4293847712,4293847712,4293847712,4293847712
.long 222489248,222489248,222489248,222489248,222489248,222489248,222489248,222489248
.long 3574422,3574422,3574422,3574422,4292099649,4292099649,4292099649,4292099649
.long 3733539478,3733539478,3733539478,3733539478,1797021249,1797021249,1797021249,1797021249
.long 2619752,2619752,2619752,2619752,2619752,2619752,2619752,2619752
.long 3948214632,3948214632,3948214632,3948214632,3948214632,3948214632,3948214632,3948214632
.long 3539968,3539968,3539968,3539968,4294666829,4294666829,4294666829,4294666829
.long 3233154048,3233154048,3233154048,3233154048,2059733581,2059733581,2059733581,2059733581
.long 4292858747,4292858747,4292858747,4292858747,4292858747,4292858747,4292858747,4292858747
.long 684667771,684667771,684667771,684667771,684667771,684667771,684667771,684667771
.long 2348700,2348700,2348700,2348700,4294427997,4294427997,4294427997,4294427997
.long 2633455260,2633455260,2633455260,2633455260,3189990749,3189990749,3189990749,3189990749
.long 4292849110,4292849110,4292849110,4292849110,4292849110,4292849110,4292849110,4292849110
.long 1654287830,1654287830,1654287830,1654287830,1654287830,1654287830,1654287830,1654287830
.long 4293268029,4293268029,4293268029,4293268029,4293323478,4293323478,4293323478,4293323478
.long 2544742973,2544742973,2544742973,2544742973,3393301206,3393301206,3393301206,3393301206
.long 4291107559,4291107559,4291107559,4291107559,4291107559,4291107559,4291107559,4291107559
.long 3416390375,3416390375,3416390375,3416390375,3416390375,3416390375,3416390375,3416390375
.long 3505694,3505694,3505694,3505694,4291145561,4291145561,4291145561,4291145561
.long 418987550,418987550,418987550,418987550,1831915353,1831915353,1831915353,1831915353
.long 4293567735,4293567735,4293567735,4293567735,4293567735,4293567735,4293567735,4293567735
.long 3037299959,3037299959,3037299959,3037299959,3037299959,3037299959,3037299959,3037299959
.long 3507263,3507263,3507263,3507263,4292826647,4292826647,4292826647,4292826647
.long 2369610815,2369610815,2369610815,2369610815,992097815,992097815,992097815,992097815
.long 4291689624,4291689624,4291689624,4291689624,4291689624,4291689624,4291689624,4291689624
.long 3546348696,3546348696,3546348696,3546348696,3546348696,3546348696,3546348696,3546348696
.long 4293366876,4293366876,4293366876,4293366876,3699596,3699596,3699596,3699596
.long 879957084,879957084,879957084,879957084,2024403852,2024403852,2024403852,2024403852
.long 1757237,1757237,1757237,1757237,1757237,1757237,1757237,1757237
.long 329347125,329347125,329347125,329347125,329347125,329347125,329347125,329347125
.long 811944,811944,811944,811944,531354,531354,531354,531354
.long 1484874664,1484874664,1484874664,1484874664,2658884506,2658884506,2658884506,2658884506
.long 4294947874,4294947874,4294947874,4294947874,4294947874,4294947874,4294947874,4294947874
.long 1837364258,1837364258,1837364258,1837364258,1837364258,1837364258,1837364258,1837364258
.long 954230,954230,954230,954230,3881043,3881043,3881043,3881043
.long 4009578358,4009578358,4009578358,4009578358,2311428179,2311428179,2311428179,2311428179
.long 4010497,4010497,4010497,4010497,4010497,4010497,4010497,4010497
.long 2851951105,2851951105,2851951105,2851951105,2851951105,2851951105,2851951105,2851951105
.long 3900724,3900724,3900724,3900724,4292410416,4292410416,4292410416,4292410416
.long 2799830324,2799830324,2799830324,2799830324,3344890928,3344890928,3344890928,3344890928
.long 280005,280005,280005,280005,280005,280005,280005,280005
.long 3124553157,3124553157,3124553157,3124553157,3124553157,3124553157,3124553157,3124553157
.long 2071892,2071892,2071892,2071892,4292169517,4292169517,4292169517,4292169517
.long 2580159828,2580159828,2580159828,2580159828,3342528301,3342528301,3342528301,3342528301
.long 4291036901,4291036901,4293438593,4293438593,4291289551,4291289551,4291926041,4291926041
.long 2720048869,2720048869,3640183937,3640183937,1350681039,1350681039,2320807961,2320807961
.long 2091667,3407706,2316500,3817976,4291624818,2244091,4292520863,4291404834
.long 3407706,3407706,3817976,3817976,2244091,2244091,4291404834,4291404834
.long 4294068883,991903578,1363007700,746144248,2931507058,912367099,30313375,2874008610
.long 991903578,991903578,746144248,746144248,912367099,912367099,2874008610,2874008610
.long 4293514845,4293514845,3475950,3475950,2176455,2176455,4293382075,4293382075
.long 2150987357,2150987357,1651689966,1651689966,1599739335,1599739335,140455867,140455867
.long 266997,2434439,4293731568,3513181,4291446944,4291207932,4293770070,4291773918
.long 2434439,2434439,3513181,3513181,4291207932,4291207932,4291773918,4291773918
.long 3689067253,4250273159,3968541936,2032221021,2027833504,1176904444,1683520342,1904936414
.long 4250273159,4250273159,2032221021,2032221021,1176904444,1176904444,1904936414,1904936414
.long 4293709685,4293709685,1939314,1939314,4290883698,4290883698,4293967094,4293967094
.long 3009113973,3009113973,3255555954,3255555954,3301961842,3301961842,1955560694,1955560694
.long 900702,1859098,909542,819034,495491,4293354122,4294924036,4294444796
.long 1859098,1859098,819034,819034,4293354122,4293354122,4294444796,4294444796
.long 14253662,3873414682,3777667302,1257750362,1014493059,3476595338,2027935492,1926727420
.long 3873414682,3873414682,1257750362,1257750362,3476595338,3476595338,1926727420,1926727420
.long 4291777152,4291777152,4291809966,4291809966,4291334368,4291334368,126922,126922
.long 2854179456,2854179456,1529189038,1529189038,568627424,568627424,2163945418,2163945418
.long 4294311969,4291844854,2031748,3207046,4291410301,4294442198,4294198674,4291371458
.long 4291844854,4291844854,3207046,3207046,4294442198,4294442198,4291371458,4291371458
.long 863641633,1747917558,2922348676,1931587462,1819892093,3969039574,128353682,1258381762
.long 1747917558,1747917558,1931587462,1931587462,3969039574,3969039574,1258381762,1258381762
.long 3412210,3412210,4293983877,4293983877,2147896,2147896,2715295,2715295
.long 3511832818,3511832818,4047609477,4047609477,3706177080,3706177080,1518161567,1518161567
.long 342297,286988,4292529473,4108315,3437287,4291625019,1735879,203044
.long 286988,286988,4108315,4108315,4291625019,4291625019,203044,203044
.long 2124962073,908452108,3171085633,885133339,3071365863,1851023419,137583815,1629985060
.long 908452108,908452108,885133339,885133339,1851023419,1851023419,1629985060,1629985060
.long 4291999651,4291999651,4291273803,4291273803,4294556269,4294556269,4292490249,4292490249
.long 289871779,289871779,4208002123,4208002123,3032963693,3032963693,1708872713,1708872713
.long 2842341,2691481,4292377146,1265009,4055324,1247620,2486353,1595974
.long 2691481,2691481,1265009,1265009,1247620,1247620,1595974,1595974
.long 2374500069,3118215577,3659512378,1967222129,2657181980,2940438916,3652194385,6363718
.long 3118215577,3118215577,1967222129,1967222129,2940438916,2940438916,6363718,6363718
.long 4294296194,4294296194,4293738771,4293738771,4294944315,4294944315,4293659127,4293659127
.long 2135294594,2135294594,1787797779,1787797779,3276211771,3276211771,1638590967,1638590967
.long 4291200280,1250494,2635921,4291419024,4291973257,1869119,1903435,4293916326
.long 1250494,1250494,4291419024,4291419024,1869119,1869119,4293916326,4293916326
.long 2758378776,4222276798,45766801,3007044496,694382729,3980682559,671509323,1136965286
.long 4222276798,4222276798,3007044496,3007044496,3980682559,3980682559,1136965286,1136965286
.long 4294585309,4294585309,1349076,1349076,1852771,1852771,4293536866,4293536866
.long 3405106141,3405106141,4174321108,4174321108,1665705315,1665705315,2625006690,2625006690
.long 4293634238,1237275,4291649086,4293537071,4294516196,1312455,3306115,4293004654
.long 1237275,1237275,4293537071,4293537071,1312455,1312455,4293004654,4293004654
.long 235104446,985022747,2224365118,1779436847,3249905124,963438279,419615363,1116720494
.long 985022747,985022747,1779436847,1779436847,963438279,963438279,1116720494,1116720494
.long 4291623913,4291623913,264944,264944,508951,508951,3097992,3097992
.long 1321868265,1321868265,3378645744,3378645744,1225434135,1225434135,1155548552,1155548552
.long 4293687635,1917081,4292420984,4293592493,1500165,777191,2235880,3406031
.long 1917081,1917081,4293592493,4293592493,777191,777191,3406031,3406031
.long 831969619,3216007321,1216882040,1042326957,3994518533,604552167,4024376808,1405999311
.long 3216007321,3216007321,1042326957,1042326957,604552167,604552167,1405999311,1405999311
.long 44288,44288,4293867198,4293867198,904516,904516,3958618,3958618
.long 2510335232,2510335232,2143745726,2143745726,666258756,666258756,1210558298,1210558298
.long 4294424884,4292135436,4293296120,4293120343,4292383003,4291243026,594136,4291190303
.long 4292135436,4292135436,4293120343,4293120343,4291243026,4291243026,4291190303,4291190303
.long 756955444,3273017868,3018162168,713994583,4034654491,608791570,371462360,940195359
.long 3273017868,3273017868,713994583,713994583,608791570,608791570,940195359,940195359
.long 4291242954,4291242954,4294958718,4294958718,1653064,1653064,4291717568,4291717568
.long 675310538,675310538,3033505406,3033505406,2739026248,2739026248,3976620480,3976620480
.long 4292953688,2432395,2454455,4294802575,1957272,3369112,185531,4293759911
.long 2432395,2432395,4294802575,4294802575,3369112,3369112,4293759911,4293759911
.long 1554794072,173440395,2937869239,2752470159,1339088280,2168875160,3910808763,2061661095
.long 173440395,173440395,2752470159,2752470159,2168875160,2168875160,2061661095,2061661095
.long 2389356,2389356,4294756319,4294756319,759969,759969,4293650440,4293650440
.long 2295461228,2295461228,628664287,628664287,2795485345,2795485345,2565662728,2565662728
.long 4291783870,162844,1616392,3014001,810149,1652634,4291273063,4293168189
.long 162844,162844,3014001,3014001,1652634,1652634,4293168189,4293168189
.long 2254908606,2978348060,827959816,3411811697,3441491109,3255596954,3698622823,1726753853
.long 2978348060,2978348060,3411811697,3411811697,3255596954,3255596954,1726753853,1726753853
.long 189548,189548,4291414024,4291414024,3159746,3159746,4293115894,4293115894
.long 3599787116,3599787116,1422575624,1422575624,2919790274,2919790274,1424130038,1424130038
.long 4291928380,3523897,3866901,269760,2213111,4293991412,1717735,472078
.long 3523897,3523897,269760,269760,4293991412,4293991412,472078,472078
.long 2247696700,6087993,702390549,2747014592,2571150583,4184841204,4015461863,394851342
.long 6087993,6087993,2747014592,2747014592,4184841204,4184841204,394851342,394851342
.long 4292557971,4292557971,4294789856,4294789856,1315589,1315589,1341330,1341330
.long 1777179795,1777179795,3109636832,3109636832,334803717,334803717,235321234,235321234
.long 4294540613,1723600,4293164206,1910376,4293299864,4293862963,4294706650,4291133403
.long 1723600,1723600,1910376,1910376,4293862963,4293862963,4291133403,4291133403
.long 2703367493,565464272,4034542766,283780712,3854143128,2536867379,4223092186,776003547
.long 565464272,565464272,283780712,283780712,2536867379,2536867379,776003547,776003547
.long 1285669,1285669,4293382368,4293382368,4294154564,4294154564,4293527554,4293527554
.long 4116200997,4116200997,168022240,168022240,3776715076,3776715076,1206536194,1206536194
.long 4292028260,4292731311,4294546397,4292680969,183443,4293990405,1612842,4291421609
.long 4292731311,4292731311,4292680969,4292680969,4293990405,4293990405,4291421609,4291421609
.long 1119856484,2694037935,3086300125,1123958025,1544891539,879867909,2795363370,201262505
.long 2694037935,2694037935,1123958025,1123958025,879867909,879867909,201262505,201262505
.long 4291948194,4291948194,4291086236,4291086236,4291338327,4291338327,3839961,3839961
.long 1957047970,1957047970,985155484,985155484,1146323031,1146323031,3400906713,3400906713
.long 4294412880,3919660,4294918990,4293605087,3937738,1400424,4294121142,1976782
.long 3919660,3919660,4293605087,4293605087,1400424,1400424,1976782,1976782
.long 155290192,2485210924,2036925262,1934038751,3321189834,400711272,3754546870,374860238
.long 2485210924,2485210924,1934038751,1934038751,400711272,400711272,374860238,374860238
.p2align 6
TB_mb_inv_r4_hyb:
.long 1976782,4294121142,1400424,3937738,4293605087,4294918990,3919660,4294412880
.long 4294121142,4294121142,3937738,3937738,4294918990,4294918990,4294412880,4294412880
.long 374860238,3754546870,400711272,3321189834,1934038751,2036925262,2485210924,155290192
.long 3754546870,3754546870,3321189834,3321189834,2036925262,2036925262,155290192,155290192
.long 3839961,3839961,4291338327,4291338327,4291086236,4291086236,4291948194,4291948194
.long 3400906713,3400906713,1146323031,1146323031,985155484,985155484,1957047970,1957047970
.long 4291421609,1612842,4293990405,183443,4292680969,4294546397,4292731311,4292028260
.long 1612842,1612842,183443,183443,4294546397,4294546397,4292028260,4292028260
.long 201262505,2795363370,879867909,1544891539,1123958025,3086300125,2694037935,1119856484
.long 2795363370,2795363370,1544891539,1544891539,3086300125,3086300125,1119856484,1119856484
.long 4293527554,4293527554,4294154564,4294154564,4293382368,4293382368,1285669,1285669
.long 1206536194,1206536194,3776715076,3776715076,168022240,168022240,4116200997,4116200997
.long 4291133403,4294706650,4293862963,4293299864,1910376,4293164206,1723600,4294540613
.long 4294706650,4294706650,4293299864,4293299864,4293164206,4293164206,4294540613,4294540613
.long 776003547,4223092186,2536867379,3854143128,283780712,4034542766,565464272,2703367493
.long 4223092186,4223092186,3854143128,3854143128,4034542766,4034542766,2703367493,2703367493
.long 1341330,1341330,1315589,1315589,4294789856,4294789856,4292557971,4292557971
.long 235321234,235321234,334803717,334803717,3109636832,3109636832,1777179795,1777179795
.long 472078,1717735,4293991412,2213111,269760,3866901,3523897,4291928380
.long 1717735,1717735,2213111,2213111,3866901,3866901,4291928380,4291928380
.long 394851342,4015461863,4184841204,2571150583,2747014592,702390549,6087993,2247696700
.long 4015461863,4015461863,2571150583,2571150583,702390549,702390549,2247696700,2247696700
.long 4293115894,4293115894,3159746,3159746,4291414024,4291414024,189548,189548
.long 1424130038,1424130038,2919790274,2919790274,1422575624,1422575624,3599787116,3599787116
.long 4293168189,4291273063,1652634,810149,3014001,1616392,162844,4291783870
.long 4291273063,4291273063,810149,810149,1616392,1616392,4291783870,4291783870
.long 1726753853,3698622823,3255596954,3441491109,3411811697,827959816,2978348060,2254908606
.long 3698622823,3698622823,3441491109,3441491109,827959816,827959816,2254908606,2254908606
.long 4293650440,4293650440,759969,759969,4294756319,4294756319,2389356,2389356
.long 2565662728,2565662728,2795485345,2795485345,628664287,628664287,2295461228,2295461228
.long 4293759911,185531,3369112,1957272,4294802575,2454455,2432395,4292953688
.long 185531,185531,1957272,1957272,2454455,2454455,4292953688,4292953688
.long 2061661095,3910808763,2168875160,1339088280,2752470159,2937869239,173440395,1554794072
.long 3910808763,3910808763,1339088280,1339088280,2937869239,2937869239,1554794072,1554794072
.long 4291717568,4291717568,1653064,1653064,4294958718,4294958718,4291242954,4291242954
.long 3976620480,3976620480,2739026248,2739026248,3033505406,3033505406,675310538,675310538
.long 4291190303,594136,4291243026,4292383003,4293120343,4293296120,4292135436,4294424884
.long 594136,594136,4292383003,4292383003,4293296120,4293296120,4294424884,4294424884
.long 940195359,371462360,608791570,4034654491,713994583,3018162168,3273017868,756955444
.long 371462360,371462360,4034654491,4034654491,3018162168,3018162168,756955444,756955444
.long 3958618,3958618,904516,904516,4293867198,4293867198,44288,44288
.long 1210558298,1210558298,666258756,666258756,2143745726,2143745726,2510335232,2510335232
.long 3406031,2235880,777191,1500165,4293592493,4292420984,1917081,4293687635
.long 2235880,2235880,1500165,1500165,4292420984,4292420984,4293687635,4293687635
.long 1405999311,4024376808,604552167,3994518533,1042326957,1216882040,3216007321,831969619
.long 4024376808,4024376808,3994518533,3994518533,1216882040,1216882040,831969619,831969619
.long 3097992,3097992,508951,508951,264944,264944,4291623913,4291623913
.long 1155548552,1155548552,1225434135,1225434135,3378645744,3378645744,1321868265,1321868265
.long 4293004654,3306115,1312455,4294516196,4293537071,4291649086,1237275,4293634238
.long 3306115,3306115,4294516196,4294516196,4291649086,4291649086,4293634238,4293634238
.long 1116720494,419615363,963438279,3249905124,1779436847,2224365118,985022747,235104446
.long 419615363,419615363,3249905124,3249905124,2224365118,2224365118,235104446,235104446
.long 4293536866,4293536866,1852771,1852771,1349076,1349076,4294585309,4294585309
.long 2625006690,2625006690,1665705315,1665705315,4174321108,4174321108,3405106141,3405106141
.long 4293916326,1903435,1869119,4291973257,4291419024,2635921,1250494,4291200280
.long 1903435,1903435,4291973257,4291973257,2635921,2635921,4291200280,4291200280
.long 1136965286,671509323,3980682559,694382729,3007044496,45766801,4222276798,2758378776
.long 671509323,671509323,694382729,694382729,45766801,45766801,2758378776,2758378776
.long 4293659127,4293659127,4294944315,4294944315,4293738771,4293738771,4294296194,4294296194
.long 1638590967,1638590967,3276211771,3276211771,1787797779,1787797779,2135294594,2135294594
.long 1595974,2486353,1247620,4055324,1265009,4292377146,2691481,2842341
.long 2486353,2486353,4055324,4055324,4292377146,4292377146,2842341,2842341
.long 6363718,3652194385,2940438916,2657181980,1967222129,3659512378,3118215577,2374500069
.long 3652194385,3652194385,2657181980,2657181980,3659512378,3659512378,2374500069,2374500069
.long 4292490249,4292490249,4294556269,4294556269,4291273803,4291273803,4291999651,4291999651
.long 1708872713,1708872713,3032963693,3032963693,4208002123,4208002123,289871779,289871779
.long 203044,1735879,4291625019,3437287,4108315,4292529473,286988,342297
.long 1735879,1735879,3437287,3437287,4292529473,4292529473,342297,342297
.long 1629985060,137583815,1851023419,3071365863,885133339,3171085633,908452108,2124962073
.long 137583815,137583815,3071365863,3071365863,3171085633,3171085633,2124962073,2124962073
.long 2715295,2715295,2147896,2147896,4293983877,4293983877,3412210,3412210
.long 1518161567,1518161567,3706177080,3706177080,4047609477,4047609477,3511832818,3511832818
.long 4291371458,4294198674,4294442198,4291410301,3207046,2031748,4291844854,4294311969
.long 4294198674,4294198674,4291410301,4291410301,2031748,2031748,4294311969,4294311969
.long 1258381762,128353682,3969039574,1819892093,1931587462,2922348676,1747917558,863641633
.long 128353682,128353682,1819892093,1819892093,2922348676,2922348676,863641633,863641633
.long 126922,126922,4291334368,4291334368,4291809966,4291809966,4291777152,4291777152
.long 2163945418,2163945418,568627424,568627424,1529189038,1529189038,2854179456,2854179456
.long 4294444796,4294924036,4293354122,495491,819034,909542,1859098,900702
.long 4294924036,4294924036,495491,495491,909542,909542,900702,900702
.long 1926727420,2027935492,3476595338,1014493059,1257750362,3777667302,3873414682,14253662
.long 2027935492,2027935492,1014493059,1014493059,3777667302,3777667302,14253662,14253662
.long 4293967094,4293967094,4290883698,4290883698,1939314,1939314,4293709685,4293709685
.long 1955560694,1955560694,3301961842,3301961842,3255555954,3255555954,3009113973,3009113973
.long 4291773918,4293770070,4291207932,4291446944,3513181,4293731568,2434439,266997
.long 4293770070,4293770070,4291446944,4291446944,4293731568,4293731568,266997,266997
.long 1904936414,1683520342,1176904444,2027833504,2032221021,3968541936,4250273159,3689067253
.long 1683520342,1683520342,2027833504,2027833504,3968541936,3968541936,3689067253,3689067253
.long 4293382075,4293382075,2176455,2176455,3475950,3475950,4293514845,4293514845
.long 140455867,140455867,1599739335,1599739335,1651689966,1651689966,2150987357,2150987357
.long 4291404834,4292520863,2244091,4291624818,3817976,2316500,3407706,2091667
.long 4292520863,4292520863,4291624818,4291624818,2316500,2316500,2091667,2091667
.long 2874008610,30313375,912367099,2931507058,746144248,1363007700,991903578,4294068883
.long 30313375,30313375,2931507058,2931507058,1363007700,1363007700,4294068883,4294068883
.long 4291926041,4291926041,4291289551,4291289551,4293438593,4293438593,4291036901,4291036901
.long 2320807961,2320807961,1350681039,1350681039,3640183937,3640183937,2720048869,2720048869
.long 4292169517,4292169517,4292169517,4292169517,2071892,2071892,2071892,2071892
.long 3342528301,3342528301,3342528301,3342528301,2580159828,2580159828,2580159828,2580159828
.long 280005,280005,280005,280005,280005,280005,280005,280005
.long 3124553157,3124553157,3124553157,3124553157,3124553157,3124553157,3124553157,3124553157
.long 4292410416,4292410416,4292410416,4292410416,3900724,3900724,3900724,3900724
.long 3344890928,3344890928,3344890928,3344890928,2799830324,2799830324,2799830324,2799830324
.long 4010497,4010497,4010497,4010497,4010497,4010497,4010497,4010497
.long 2851951105,2851951105,2851951105,2851951105,2851951105,2851951105,2851951105,2851951105
.long 3881043,3881043,3881043,3881043,954230,954230,954230,954230
.long 2311428179,2311428179,2311428179,2311428179,4009578358,4009578358,4009578358,4009578358
.long 4294947874,4294947874,4294947874,4294947874,4294947874,4294947874,4294947874,4294947874
.long 1837364258,1837364258,1837364258,1837364258,1837364258,1837364258,1837364258,1837364258
.long 531354,531354,531354,531354,811944,811944,811944,811944
.long 2658884506,2658884506,2658884506,2658884506,1484874664,1484874664,1484874664,1484874664
.long 1757237,1757237,1757237,1757237,1757237,1757237,1757237,1757237
.long 329347125,329347125,329347125,329347125,329347125,329347125,329347125,329347125
.long 3699596,3699596,3699596,3699596,4293366876,4293366876,4293366876,4293366876
.long 2024403852,2024403852,2024403852,2024403852,879957084,879957084,879957084,879957084
.long 4291689624,4291689624,4291689624,4291689624,4291689624,4291689624,4291689624,4291689624
.long 3546348696,3546348696,3546348696,3546348696,3546348696,3546348696,3546348696,3546348696
.long 4292826647,4292826647,4292826647,4292826647,3507263,3507263,3507263,3507263
.long 992097815,992097815,992097815,992097815,2369610815,2369610815,2369610815,2369610815
.long 4293567735,4293567735,4293567735,4293567735,4293567735,4293567735,4293567735,4293567735
.long 3037299959,3037299959,3037299959,3037299959,3037299959,3037299959,3037299959,3037299959
.long 4291145561,4291145561,4291145561,4291145561,3505694,3505694,3505694,3505694
.long 1831915353,1831915353,1831915353,1831915353,418987550,418987550,418987550,418987550
.long 4291107559,4291107559,4291107559,4291107559,4291107559,4291107559,4291107559,4291107559
.long 3416390375,3416390375,3416390375,3416390375,3416390375,3416390375,3416390375,3416390375
.long 4293323478,4293323478,4293323478,4293323478,4293268029,4293268029,4293268029,4293268029
.long 3393301206,3393301206,3393301206,3393301206,2544742973,2544742973,2544742973,2544742973
.long 4292849110,4292849110,4292849110,4292849110,4292849110,4292849110,4292849110,4292849110
.long 1654287830,1654287830,1654287830,1654287830,1654287830,1654287830,1654287830,1654287830
.long 4294427997,4294427997,4294427997,4294427997,2348700,2348700,2348700,2348700
.long 3189990749,3189990749,3189990749,3189990749,2633455260,2633455260,2633455260,2633455260
.long 4292858747,4292858747,4292858747,4292858747,4292858747,4292858747,4292858747,4292858747
.long 684667771,684667771,684667771,684667771,684667771,684667771,684667771,684667771
.long 4294666829,4294666829,4294666829,4294666829,3539968,3539968,3539968,3539968
.long 2059733581,2059733581,2059733581,2059733581,3233154048,3233154048,3233154048,3233154048
.long 2619752,2619752,2619752,2619752,2619752,2619752,2619752,2619752
.long 3948214632,3948214632,3948214632,3948214632,3948214632,3948214632,3948214632,3948214632
.long 4292099649,4292099649,4292099649,4292099649,3574422,3574422,3574422,3574422
.long 1797021249,1797021249,1797021249,1797021249,3733539478,3733539478,3733539478,3733539478
.long 4293847712,4293847712,4293847712,4293847712,4293847712,4293847712,4293847712,4293847712
.long 222489248,222489248,222489248,222489248,222489248,222489248,222489248,222489248
.long 4291923580,4291923580,4291923580,4291923580,4291106181,4291106181,4291106181,4291106181
.long 3818983036,3818983036,3818983036,3818983036,4092966277,4092966277,4092966277,4092966277
.long 4294417808,4294417808,4294417808,4294417808,4294417808,4294417808,4294417808,4294417808
.long 1806278032,1806278032,1806278032,1806278032,1806278032,1806278032,1806278032,1806278032
.long 3915439,3915439,3915439,3915439,4292429780,4292429780,4292429780,4292429780
.long 3700530863,3700530863,3700530863,3700530863,2396243924,2396243924,2396243924,2396243924
.long 3585928,3585928,3585928,3585928,3585928,3585928,3585928,3585928
.long 858240904,858240904,858240904,858240904,858240904,858240904,858240904,858240904
.long 4291375148,4291375148,4291375148,4291375148,4293305603,4293305603,4293305603,4293305603
.long 3217993772,3217993772,3217993772,3217993772,1594295555,1594295555,1594295555,1594295555
.long 4293887396,4293887396,4293887396,4293887396,4293887396,4293887396,4293887396,4293887396
.long 2929984932,2929984932,2929984932,2929984932,2929984932,2929984932,2929984932,2929984932
.long 3530437,3530437,3530437,3530437,3077325,3077325,3077325,3077325
.long 1838055109,1838055109,1838055109,1838055109,2890437837,2890437837,2890437837,2890437837
.long 1024112,1024112,1024112,1024112,1024112,1024112,1024112,1024112
.long 2082316400,2082316400,2082316400,2082316400,2082316400,2082316400,2082316400,2082316400
.long 95776,95776,95776,95776,2706023,2706023,2706023,2706023
.long 2663740960,2663740960,2663740960,2663740960,2448829031,2448829031,2448829031,2448829031
.long 2725464,2725464,2725464,2725464,2725464,2725464,2725464,2725464
.long 1727305304,1727305304,1727305304,1727305304,1727305304,1727305304,1727305304,1727305304
.long 2680103,2680103,2680103,2680103,2680103,2680103,2680103,2680103
.long 625853735,625853735,625853735,625853735,625853735,625853735,625853735,625853735
.long 3111497,3111497,3111497,3111497,3111497,3111497,3111497,3111497
.long 4009269833,4009269833,4009269833,4009269833,4009269833,4009269833,4009269833,4009269833
.long 466468,466468,466468,466468,466468,466468,466468,466468
.long 1640734244,1640734244,1640734244,1640734244,1640734244,1640734244,1640734244,1640734244
.long 4292082441,4292082441,4292082441,4292082441,4292082441,4292082441,4292082441,4292082441
.long 515185417,515185417,515185417,515185417,515185417,515185417,515185417,515185417
.long 3119733,3119733,3119733,3119733,3119733,3119733,3119733,3119733
.long 2365471349,2365471349,2365471349,2365471349,2365471349,2365471349,2365471349,2365471349
.long 4294091048,4294091048,4294091048,4294091048,4294091048,4294091048,4294091048,4294091048
.long 1612161320,1612161320,1612161320,1612161320,1612161320,1612161320,1612161320,1612161320
.long 4292875391,4292875391,4292875391,4292875391,4292875391,4292875391,4292875391,4292875391
.long 3203396735,3203396735,3203396735,3203396735,3203396735,3203396735,3203396735,3203396735
.long 4294608045,4294608045,4294608045,4294608045,4294608045,4294608045,4294608045,4294608045
.long 2920293549,2920293549,2920293549,2920293549,2920293549,2920293549,2920293549,2920293549
.long 4294189336,4294189336,4294189336,4294189336,4294189336,4294189336,4294189336,4294189336
.long 1477910808,1477910808,1477910808,1477910808,1477910808,1477910808,1477910808,1477910808
.long 2353451,2353451,2353451,2353451,2353451,2353451,2353451,2353451
.long 2479442219,2479442219,2479442219,2479442219,2479442219,2479442219,2479442219,2479442219
.long 1826347,1826347,1826347,1826347,1826347,1826347,1826347,1826347
.long 308362795,308362795,308362795,308362795,308362795,308362795,308362795,308362795
.long 237124,237124,237124,237124,237124,237124,237124,237124
.long 1640767044,1640767044,1640767044,1640767044,1640767044,1640767044,1640767044,1640767044
.long 4294448387,4294448387,4294448387,4294448387,4294448387,4294448387,4294448387,4294448387
.long 2367190275,2367190275,2367190275,2367190275,2367190275,2367190275,2367190275,2367190275
.long 4292358402,4292358402,4292358402,4292358402,4292358402,4292358402,4292358402,4292358402
.long 2365092098,2365092098,2365092098,2365092098,2365092098,2365092098,2365092098,2365092098
.long 4290991583,4290991583,4290991583,4290991583,4290991583,4290991583,4290991583,4290991583
.long 4143920607,4143920607,4143920607,4143920607,4143920607,4143920607,4143920607,4143920607
.long 41978,41978,41978,41978,41978,41978,41978,41978
.long 4286571514,4286571514,4286571514,4286571514,4286571514,4286571514,4286571514,4286571514
.p2align 6
TB_mb_ntt_Sa0:
.long 4291395073,4291395073,4291395073,4291395073,4291395073,4291395073,4291395073,4291395073
.long 2464201481,2464201481,2464201481,2464201481,2464201481,2464201481,2464201481,2464201481
.long 3765607,3765607,3765607,3765607,3765607,3765607,3765607,3765607
.long 1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198
.long 3761513,3761513,3761513,3761513,3761513,3761513,3761513,3761513
.long 1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021
.long 4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802
.long 2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252
.long 4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613
.long 3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501
.long 3542485,3542485,3542485,3542485,3542485,3542485,3542485,3542485
.long 1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077
.long 4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570
.long 2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488
.long 2682288,2682288,2682288,2682288,2682288,2682288,2682288,2682288
.long 1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747
.long 2129892,2129892,2129892,2129892,2129892,2129892,2129892,2129892
.long 1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561
.long 4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618
.long 2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976
.long 3764867,3764867,3764867,3764867,3764867,3764867,3764867,3764867
.long 1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947
.long 4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057
.long 3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879
.long 4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866
.long 2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052
.long 557458,557458,557458,557458,557458,557458,557458,557458
.long 285697463,285697463,285697463,285697463,285697463,285697463,285697463,285697463
.long 4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119
.long 3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561
.long 4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947
.long 2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992
.long 3602218,3602218,3602218,3602218,3182878,3182878,3182878,3182878
.long 1846138265,1846138265,1846138265,1846138265,1631226336,1631226336,1631226336,1631226336
.long 4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243
.long 2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896
.long 2740543,2740543,2740543,2740543,4291380850,4291380850,4291380850,4291380850
.long 1404529459,1404529459,1404529459,1404529459,2456912187,2456912187,2456912187,2456912187
.long 2663378,2663378,2663378,2663378,2663378,2663378,2663378,2663378
.long 1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364
.long 4291856478,4291856478,4291856478,4291856478,2101410,2101410,2101410,2101410
.long 2700671741,2700671741,2700671741,2700671741,1076973524,1076973524,1076973524,1076973524
.long 4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681
.long 3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392
.long 3704823,3704823,3704823,3704823,1159875,1159875,1159875,1159875
.long 1898723372,1898723372,1898723372,1898723372,594436433,594436433,594436433,594436433
.long 4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854
.long 2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264
.long 394148,394148,394148,394148,928749,928749,928749,928749
.long 202001019,202001019,202001019,202001019,475984260,475984260,475984260,475984260
.long 4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171
.long 4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048
.long 1095468,1095468,1095468,1095468,4291460916,4291460916,4291460916,4291460916
.long 561427818,561427818,561427818,561427818,2497946047,2497946047,2497946047,2497946047
.long 676590,676590,676590,676590,676590,676590,676590,676590
.long 346752664,346752664,346752664,346752664,346752664,346752664,346752664,346752664
.long 2071829,2071829,2071829,2071829,4290948307,4290948307,4290948307,4290948307
.long 1061813248,1061813248,1061813248,1061813248,2235233715,2235233715,2235233715,2235233715
.long 4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360
.long 3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525
.long 3241972,3241972,3241972,3241972,2156050,2156050,2156050,2156050
.long 1661512036,1661512036,1661512036,1661512036,1104976547,1104976547,1104976547,1104976547
.long 4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420
.long 2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466
.long 3415069,3415069,3415069,3415069,1759347,1759347,1759347,1759347
.long 1750224323,1750224323,1750224323,1750224323,901666090,901666090,901666090,901666090
.long 1714295,1714295,1714295,1714295,1714295,1714295,1714295,1714295
.long 878576921,878576921,878576921,878576921,878576921,878576921,878576921,878576921
.long 4294149760,4294149760,4294149760,4294149760,4291392830,4291392830,4291392830,4291392830
.long 3875979746,3875979746,3875979746,3875979746,2463051943,2463051943,2463051943,2463051943
.long 2453983,2453983,2453983,2453983,2453983,2453983,2453983,2453983
.long 1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337
.long 3756790,3756790,3756790,3756790,4293031497,4293031497,4293031497,4293031497
.long 1925356481,1925356481,1925356481,1925356481,3302869481,3302869481,3302869481,3302869481
.long 1460718,1460718,1460718,1460718,1460718,1460718,1460718,1460718
.long 748618600,748618600,748618600,748618600,748618600,748618600,748618600,748618600
.long 4293250308,4293250308,4293250308,4293250308,4291017243,4291017243,4291017243,4291017243
.long 3415010212,3415010212,3415010212,3415010212,2270563444,2270563444,2270563444,2270563444
.long 4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668
.long 3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171
.long 4292069982,4292069982,4292069982,4292069982,3192354,3192354,3192354,3192354
.long 2810092632,2810092632,2810092632,2810092632,1636082790,1636082790,1636082790,1636082790
.long 4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198
.long 2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038
.long 556856,556856,556856,556856,3870317,3870317,3870317,3870317
.long 285388938,285388938,285388938,285388938,1983539117,1983539117,1983539117,1983539117
.long 2815639,2815639,2815639,2815639,2815639,2815639,2815639,2815639
.long 1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191
.long 2917338,2917338,2917338,2917338,1853806,1853806,1853806,1853806
.long 1495136972,1495136972,1495136972,1495136972,950076368,950076368,950076368,950076368
.long 2283733,2283733,2283733,2283733,2283733,2283733,2283733,2283733
.long 1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139
.long 3345963,3345963,3345963,3345963,1858416,1858416,1858416,1858416
.long 1714807468,1714807468,1714807468,1714807468,952438995,952438995,952438995,952438995
.long 3073009,3073009,1277625,1277625,4292331823,4292331823,3852015,3852015
.long 1574918427,1574918427,654783359,654783359,2944286257,2944286257,1974159335,1974159335
.long 1753,4293031876,4292307771,4293511406,2660408,4293187069,4294908148,2772600
.long 898413,3303063718,2931959596,3548823048,1363460238,3382600197,4264653921,1420958686
.long 3303063718,3303063718,3548823048,3548823048,3382600197,3382600197,1420958686,1420958686
.long 4183372,4183372,4291744489,4291744489,4291845856,4291845856,4294693236,4294693236
.long 2143979939,2143979939,2643277330,2643277330,2695227961,2695227961,4154511429,4154511429
.long 1182243,87208,636927,4291001990,4291010551,4292670899,4291682381,4291250350
.long 605900043,44694137,326425360,2262746275,2267133792,3118062852,2611446954,2390030882
.long 44694137,44694137,2262746275,2262746275,3118062852,3118062852,2390030882,2390030882
.long 2508980,2508980,2028118,2028118,1937570,1937570,4291151571,4291151571
.long 1285853323,1285853323,1039411342,1039411342,993005454,993005454,2339406602,2339406602
.long 4294939484,822541,1009365,4292513151,4292987799,1596822,4291010352,4291207831
.long 4280713634,421552614,517299994,3037216934,3280474237,818371958,2267031804,2368239876
.long 421552614,421552614,3037216934,3037216934,818371958,818371958,2368239876,2368239876
.long 2811291,2811291,4291983515,4291983515,4293857780,4293857780,4158088,4158088
.long 1440787840,1440787840,2765778258,2765778258,3726339872,3726339872,2131021878,2131021878
.long 4293282143,4291556728,2678278,4291198348,4291416290,635956,4294716850,4292511919
.long 3431325663,2547049738,1372618620,2363379834,2475075203,325927722,4166613614,3036585534
.long 2547049738,2547049738,2363379834,2363379834,325927722,325927722,3036585534,3036585534
.long 1528066,1528066,482649,482649,1148858,1148858,4292005032,4292005032
.long 783134478,783134478,247357819,247357819,588790216,588790216,2776805729,2776805729
.long 4290821032,4293194708,2192938,4293240208,2387513,4291355546,4294698840,4291786840
.long 2170005223,3386515188,1123881663,3409833957,1223601433,2443943877,4157383481,2664982236
.long 3386515188,3386515188,3409833957,3409833957,2443943877,2443943877,2664982236,2664982236
.long 4294401693,4294401693,169688,169688,2462444,2462444,4291632913,4291632913
.long 4005095517,4005095517,86965173,86965173,1262003603,1262003603,2586094583,2586094583
.long 3747250,2296099,1239911,4291128817,3195676,2642980,1254190,4294954879
.long 1920467227,1176751719,635454918,2327745167,1637785316,1354528380,642772911,4288603578
.long 1176751719,1176751719,2327745167,2327745167,1354528380,1354528380,4288603578,4288603578
.long 4290800871,4290800871,4291478913,4291478913,1987814,1987814,4291770048,4291770048
.long 2159672702,2159672702,2507169517,2507169517,1018755525,1018755525,2656376329,2656376329
.long 2998219,141835,4294877995,2513018,4293612404,613238,4293657035,4292748829
.long 1536588520,72690498,4249200495,1287922800,3600584567,314284737,3623457973,3158002010
.long 72690498,72690498,1287922800,1287922800,314284737,314284737,3158002010,3158002010
.long 1736313,1736313,235407,235407,4291717142,4291717142,3258457,3258457
.long 889861155,889861155,120646188,120646188,2629261981,2629261981,1669960606,1669960606
.long 4294508556,4293045302,4040196,4291495227,2039144,4293087418,4294148535,4292788331
.long 4059862850,3309944549,2070602178,2515530449,1045062172,3331529017,3875351933,3178246802
.long 3309944549,3309944549,2515530449,2515530449,3331529017,3331529017,3178246802,3178246802
.long 4292388043,4292388043,1787943,1787943,4292576207,4292576207,4292712569,4292712569
.long 2973099031,2973099031,916321552,916321552,3069533161,3069533161,3139418744,3139418744
.long 4293343942,2105286,4292592894,4292933489,586241,4293787683,527981,4292223885
.long 3462997677,1078959975,3078085256,3252640339,300448763,3690415129,270590488,2888967985
.long 1078959975,1078959975,3252640339,3252640339,3690415129,3690415129,2888967985,2888967985
.long 3482206,3482206,4290784381,4290784381,4293667280,4293667280,4292605233,4292605233
.long 1784632064,1784632064,2151221570,2151221570,3628708540,3628708540,3084408998,3084408998
.long 4293490311,1994046,2491325,4293574137,507927,4293779411,4294242492,4293132770
.long 3538011852,1021949428,1276805128,3580972713,260312805,3686175726,3923504936,3354771937
.long 1021949428,1021949428,3580972713,3580972713,3686175726,3686175726,3354771937,3354771937
.long 4293649618,4293649618,2461387,2461387,3035980,3035980,621164,621164
.long 3619656758,3619656758,1261461890,1261461890,1555941048,1555941048,318346816,318346816
.long 4291933554,4294628876,2647994,3009748,4292354443,4148469,749577,4290944546
.long 2740173224,4121526901,1357098057,1542497137,2955879016,2126092136,384158533,2233306201
.long 4121526901,4121526901,1542497137,1542497137,2126092136,2126092136,2233306201,2233306201
.long 3901472,3901472,4293740635,4293740635,2925816,2925816,3374250,3374250
.long 1999506068,1999506068,3666303009,3666303009,1499481951,1499481951,1729304568,1729304568
.long 3980599,2569011,4293351766,1723229,1665318,2028038,1163598,4291598023
.long 2040058690,1316619236,3467007480,883155599,853476187,1039370342,596344473,2568213443
.long 1316619236,1316619236,883155599,883155599,1039370342,1039370342,2568213443,2568213443
.long 1356448,1356448,4292191541,4292191541,2683270,2683270,4292188508,4292188508
.long 695180180,695180180,2872391672,2872391672,1375177022,1375177022,2870837258,2870837258
.long 3994671,4294955417,4293596779,3020393,3363542,214880,545376,4294196855
.long 2047270596,4288879303,3592576747,1547952704,1723816713,110126092,279505433,3900115954
.long 4288879303,4288879303,1547952704,1547952704,110126092,110126092,3900115954,3900115954
.long 4291499631,4291499631,2312838,2312838,4294314021,4294314021,4294508133,4294508133
.long 2517787501,2517787501,1185330464,1185330464,3960163579,3960163579,4059646062,4059646062
.long 3105558,4293863952,508145,4294413578,860144,3430436,140244,4293453144
.long 1591599803,3729503024,260424530,4011186584,440824168,1758099917,71875110,3518963749
.long 3729503024,3729503024,4011186584,4011186584,1758099917,1758099917,3518963749,3518963749
.long 348812,348812,4294639448,4294639448,1011223,1011223,4292613081,4292613081
.long 178766299,178766299,4126945056,4126945056,518252220,518252220,3088431102,3088431102
.long 4292782212,3123762,2358373,4292774209,4291952876,4293250482,2926054,4294574589
.long 3175110812,1600929361,1208667171,3171009271,2750075757,3415099387,1499603926,4093704791
.long 1600929361,1600929361,3171009271,3171009271,3415099387,3415099387,4093704791,4093704791
.long 4291148669,4291148669,4293045043,4293045043,4292730570,4292730570,1744507,1744507
.long 2337919326,2337919326,3309811812,3309811812,3148644265,3148644265,894060583,894060583
.long 4294664291,3531229,4290992811,4291193565,1900052,4294185421,1054478,4294235862
.long 4139677104,1809756372,2258042034,2360928545,973777462,3894256024,540420426,3920107058
.long 1809756372,1809756372,2360928545,2360928545,3894256024,3894256024,3920107058,3920107058
.p2align 6
TB_mb_ntt_Sb0:
.long 4291395073,4291395073,4291395073,4291395073,4291395073,4291395073,4291395073,4291395073
.long 2464201481,2464201481,2464201481,2464201481,2464201481,2464201481,2464201481,2464201481
.long 3765607,3765607,3765607,3765607,3765607,3765607,3765607,3765607
.long 1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198
.long 3761513,3761513,3761513,3761513,3761513,3761513,3761513,3761513
.long 1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021
.long 4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802
.long 2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252
.long 4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613
.long 3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501
.long 3542485,3542485,3542485,3542485,3542485,3542485,3542485,3542485
.long 1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077
.long 4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570
.long 2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488
.long 2682288,2682288,2682288,2682288,2682288,2682288,2682288,2682288
.long 1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747
.long 2129892,2129892,2129892,2129892,2129892,2129892,2129892,2129892
.long 1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561
.long 4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618
.long 2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976
.long 3764867,3764867,3764867,3764867,3764867,3764867,3764867,3764867
.long 1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947
.long 4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057
.long 3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879
.long 4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866
.long 2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052
.long 557458,557458,557458,557458,557458,557458,557458,557458
.long 285697463,285697463,285697463,285697463,285697463,285697463,285697463,285697463
.long 4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119
.long 3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561
.long 4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947
.long 2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992
.long 4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243
.long 2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896
.long 2663378,2663378,2663378,2663378,2663378,2663378,2663378,2663378
.long 1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364
.long 4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681
.long 3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392
.long 4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854
.long 2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264
.long 4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171
.long 4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048
.long 676590,676590,676590,676590,676590,676590,676590,676590
.long 346752664,346752664,346752664,346752664,346752664,346752664,346752664,346752664
.long 4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360
.long 3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525
.long 4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420
.long 2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466
.long 1714295,1714295,1714295,1714295,1714295,1714295,1714295,1714295
.long 878576921,878576921,878576921,878576921,878576921,878576921,878576921,878576921
.long 2453983,2453983,2453983,2453983,2453983,2453983,2453983,2453983
.long 1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337
.long 1460718,1460718,1460718,1460718,1460718,1460718,1460718,1460718
.long 748618600,748618600,748618600,748618600,748618600,748618600,748618600,748618600
.long 4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668
.long 3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171
.long 4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198
.long 2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038
.long 2815639,2815639,2815639,2815639,2815639,2815639,2815639,2815639
.long 1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191
.long 2283733,2283733,2283733,2283733,2283733,2283733,2283733,2283733
.long 1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139
.long 3602218,3602218,3602218,3602218,3182878,3182878,3182878,3182878
.long 1846138265,1846138265,1846138265,1846138265,1631226336,1631226336,1631226336,1631226336
.long 2740543,2740543,2740543,2740543,4291380850,4291380850,4291380850,4291380850
.long 1404529459,1404529459,1404529459,1404529459,2456912187,2456912187,2456912187,2456912187
.long 4291856478,4291856478,4291856478,4291856478,2101410,2101410,2101410,2101410
.long 2700671741,2700671741,2700671741,2700671741,1076973524,1076973524,1076973524,1076973524
.long 3704823,3704823,3704823,3704823,1159875,1159875,1159875,1159875
.long 1898723372,1898723372,1898723372,1898723372,594436433,594436433,594436433,594436433
.long 394148,394148,394148,394148,928749,928749,928749,928749
.long 202001019,202001019,202001019,202001019,475984260,475984260,475984260,475984260
.long 1095468,1095468,1095468,1095468,4291460916,4291460916,4291460916,4291460916
.long 561427818,561427818,561427818,561427818,2497946047,2497946047,2497946047,2497946047
.long 2071829,2071829,2071829,2071829,4290948307,4290948307,4290948307,4290948307
.long 1061813248,1061813248,1061813248,1061813248,2235233715,2235233715,2235233715,2235233715
.long 3241972,3241972,3241972,3241972,2156050,2156050,2156050,2156050
.long 1661512036,1661512036,1661512036,1661512036,1104976547,1104976547,1104976547,1104976547
.long 3415069,3415069,3415069,3415069,1759347,1759347,1759347,1759347
.long 1750224323,1750224323,1750224323,1750224323,901666090,901666090,901666090,901666090
.long 4294149760,4294149760,4294149760,4294149760,4291392830,4291392830,4291392830,4291392830
.long 3875979746,3875979746,3875979746,3875979746,2463051943,2463051943,2463051943,2463051943
.long 3756790,3756790,3756790,3756790,4293031497,4293031497,4293031497,4293031497
.long 1925356481,1925356481,1925356481,1925356481,3302869481,3302869481,3302869481,3302869481
.long 4293250308,4293250308,4293250308,4293250308,4291017243,4291017243,4291017243,4291017243
.long 3415010212,3415010212,3415010212,3415010212,2270563444,2270563444,2270563444,2270563444
.long 4292069982,4292069982,4292069982,4292069982,3192354,3192354,3192354,3192354
.long 2810092632,2810092632,2810092632,2810092632,1636082790,1636082790,1636082790,1636082790
.long 556856,556856,556856,556856,3870317,3870317,3870317,3870317
.long 285388938,285388938,285388938,285388938,1983539117,1983539117,1983539117,1983539117
.long 2917338,2917338,2917338,2917338,1853806,1853806,1853806,1853806
.long 1495136972,1495136972,1495136972,1495136972,950076368,950076368,950076368,950076368
.long 3345963,3345963,3345963,3345963,1858416,1858416,1858416,1858416
.long 1714807468,1714807468,1714807468,1714807468,952438995,952438995,952438995,952438995
.long 3073009,3073009,1277625,1277625,4292331823,4292331823,3852015,3852015
.long 1574918427,1574918427,654783359,654783359,2944286257,2944286257,1974159335,1974159335
.long 4183372,4183372,4291744489,4291744489,4291845856,4291845856,4294693236,4294693236
.long 2143979939,2143979939,2643277330,2643277330,2695227961,2695227961,4154511429,4154511429
.long 2508980,2508980,2028118,2028118,1937570,1937570,4291151571,4291151571
.long 1285853323,1285853323,1039411342,1039411342,993005454,993005454,2339406602,2339406602
.long 2811291,2811291,4291983515,4291983515,4293857780,4293857780,4158088,4158088
.long 1440787840,1440787840,2765778258,2765778258,3726339872,3726339872,2131021878,2131021878
.long 1528066,1528066,482649,482649,1148858,1148858,4292005032,4292005032
.long 783134478,783134478,247357819,247357819,588790216,588790216,2776805729,2776805729
.long 4294401693,4294401693,169688,169688,2462444,2462444,4291632913,4291632913
.long 4005095517,4005095517,86965173,86965173,1262003603,1262003603,2586094583,2586094583
.long 4290800871,4290800871,4291478913,4291478913,1987814,1987814,4291770048,4291770048
.long 2159672702,2159672702,2507169517,2507169517,1018755525,1018755525,2656376329,2656376329
.long 1736313,1736313,235407,235407,4291717142,4291717142,3258457,3258457
.long 889861155,889861155,120646188,120646188,2629261981,2629261981,1669960606,1669960606
.long 4292388043,4292388043,1787943,1787943,4292576207,4292576207,4292712569,4292712569
.long 2973099031,2973099031,916321552,916321552,3069533161,3069533161,3139418744,3139418744
.long 3482206,3482206,4290784381,4290784381,4293667280,4293667280,4292605233,4292605233
.long 1784632064,1784632064,2151221570,2151221570,3628708540,3628708540,3084408998,3084408998
.long 4293649618,4293649618,2461387,2461387,3035980,3035980,621164,621164
.long 3619656758,3619656758,1261461890,1261461890,1555941048,1555941048,318346816,318346816
.long 3901472,3901472,4293740635,4293740635,2925816,2925816,3374250,3374250
.long 1999506068,1999506068,3666303009,3666303009,1499481951,1499481951,1729304568,1729304568
.long 1356448,1356448,4292191541,4292191541,2683270,2683270,4292188508,4292188508
.long 695180180,695180180,2872391672,2872391672,1375177022,1375177022,2870837258,2870837258
.long 4291499631,4291499631,2312838,2312838,4294314021,4294314021,4294508133,4294508133
.long 2517787501,2517787501,1185330464,1185330464,3960163579,3960163579,4059646062,4059646062
.long 348812,348812,4294639448,4294639448,1011223,1011223,4292613081,4292613081
.long 178766299,178766299,4126945056,4126945056,518252220,518252220,3088431102,3088431102
.long 4291148669,4291148669,4293045043,4293045043,4292730570,4292730570,1744507,1744507
.long 2337919326,2337919326,3309811812,3309811812,3148644265,3148644265,894060583,894060583
.long 1753,4293031876,4292307771,4293511406,2660408,4293187069,4294908148,2772600
.long 898413,3303063718,2931959596,3548823048,1363460238,3382600197,4264653921,1420958686
.long 3303063718,3303063718,3548823048,3548823048,3382600197,3382600197,1420958686,1420958686
.long 1182243,87208,636927,4291001990,4291010551,4292670899,4291682381,4291250350
.long 605900043,44694137,326425360,2262746275,2267133792,3118062852,2611446954,2390030882
.long 44694137,44694137,2262746275,2262746275,3118062852,3118062852,2390030882,2390030882
.long 4294939484,822541,1009365,4292513151,4292987799,1596822,4291010352,4291207831
.long 4280713634,421552614,517299994,3037216934,3280474237,818371958,2267031804,2368239876
.long 421552614,421552614,3037216934,3037216934,818371958,818371958,2368239876,2368239876
.long 4293282143,4291556728,2678278,4291198348,4291416290,635956,4294716850,4292511919
.long 3431325663,2547049738,1372618620,2363379834,2475075203,325927722,4166613614,3036585534
.long 2547049738,2547049738,2363379834,2363379834,325927722,325927722,3036585534,3036585534
.long 4290821032,4293194708,2192938,4293240208,2387513,4291355546,4294698840,4291786840
.long 2170005223,3386515188,1123881663,3409833957,1223601433,2443943877,4157383481,2664982236
.long 3386515188,3386515188,3409833957,3409833957,2443943877,2443943877,2664982236,2664982236
.long 3747250,2296099,1239911,4291128817,3195676,2642980,1254190,4294954879
.long 1920467227,1176751719,635454918,2327745167,1637785316,1354528380,642772911,4288603578
.long 1176751719,1176751719,2327745167,2327745167,1354528380,1354528380,4288603578,4288603578
.long 2998219,141835,4294877995,2513018,4293612404,613238,4293657035,4292748829
.long 1536588520,72690498,4249200495,1287922800,3600584567,314284737,3623457973,3158002010
.long 72690498,72690498,1287922800,1287922800,314284737,314284737,3158002010,3158002010
.long 4294508556,4293045302,4040196,4291495227,2039144,4293087418,4294148535,4292788331
.long 4059862850,3309944549,2070602178,2515530449,1045062172,3331529017,3875351933,3178246802
.long 3309944549,3309944549,2515530449,2515530449,3331529017,3331529017,3178246802,3178246802
.long 4293343942,2105286,4292592894,4292933489,586241,4293787683,527981,4292223885
.long 3462997677,1078959975,3078085256,3252640339,300448763,3690415129,270590488,2888967985
.long 1078959975,1078959975,3252640339,3252640339,3690415129,3690415129,2888967985,2888967985
.long 4293490311,1994046,2491325,4293574137,507927,4293779411,4294242492,4293132770
.long 3538011852,1021949428,1276805128,3580972713,260312805,3686175726,3923504936,3354771937
.long 1021949428,1021949428,3580972713,3580972713,3686175726,3686175726,3354771937,3354771937
.long 4291933554,4294628876,2647994,3009748,4292354443,4148469,749577,4290944546
.long 2740173224,4121526901,1357098057,1542497137,2955879016,2126092136,384158533,2233306201
.long 4121526901,4121526901,1542497137,1542497137,2126092136,2126092136,2233306201,2233306201
.long 3980599,2569011,4293351766,1723229,1665318,2028038,1163598,4291598023
.long 2040058690,1316619236,3467007480,883155599,853476187,1039370342,596344473,2568213443
.long 1316619236,1316619236,883155599,883155599,1039370342,1039370342,2568213443,2568213443
.long 3994671,4294955417,4293596779,3020393,3363542,214880,545376,4294196855
.long 2047270596,4288879303,3592576747,1547952704,1723816713,110126092,279505433,3900115954
.long 4288879303,4288879303,1547952704,1547952704,110126092,110126092,3900115954,3900115954
.long 3105558,4293863952,508145,4294413578,860144,3430436,140244,4293453144
.long 1591599803,3729503024,260424530,4011186584,440824168,1758099917,71875110,3518963749
.long 3729503024,3729503024,4011186584,4011186584,1758099917,1758099917,3518963749,3518963749
.long 4292782212,3123762,2358373,4292774209,4291952876,4293250482,2926054,4294574589
.long 3175110812,1600929361,1208667171,3171009271,2750075757,3415099387,1499603926,4093704791
.long 1600929361,1600929361,3171009271,3171009271,3415099387,3415099387,4093704791,4093704791
.long 4294664291,3531229,4290992811,4291193565,1900052,4294185421,1054478,4294235862
.long 4139677104,1809756372,2258042034,2360928545,973777462,3894256024,540420426,3920107058
.long 1809756372,1809756372,2360928545,2360928545,3894256024,3894256024,3920107058,3920107058
.p2align 6
TB_mb_ntt_Sc0:
.long 4291395073,4291395073,4291395073,4291395073,4291395073,4291395073,4291395073,4291395073
.long 2464201481,2464201481,2464201481,2464201481,2464201481,2464201481,2464201481,2464201481
.long 3765607,3765607,3765607,3765607,3765607,3765607,3765607,3765607
.long 1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198
.long 3761513,3761513,3761513,3761513,3761513,3761513,3761513,3761513
.long 1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021
.long 4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802
.long 2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252
.long 4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613
.long 3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501
.long 3542485,3542485,3542485,3542485,3542485,3542485,3542485,3542485
.long 1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077
.long 4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570
.long 2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488
.long 2682288,2682288,2682288,2682288,2682288,2682288,2682288,2682288
.long 1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747
.long 2129892,2129892,2129892,2129892,2129892,2129892,2129892,2129892
.long 1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561
.long 4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618
.long 2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976
.long 3764867,3764867,3764867,3764867,3764867,3764867,3764867,3764867
.long 1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947
.long 4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057
.long 3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879
.long 4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866
.long 2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052
.long 557458,557458,557458,557458,557458,557458,557458,557458
.long 285697463,285697463,285697463,285697463,285697463,285697463,285697463,285697463
.long 4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119
.long 3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561
.long 4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947
.long 2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992
.long 3602218,3602218,3602218,3602218,3182878,3182878,3182878,3182878
.long 1846138265,1846138265,1846138265,1846138265,1631226336,1631226336,1631226336,1631226336
.long 4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243
.long 2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896
.long 2740543,2740543,2740543,2740543,4291380850,4291380850,4291380850,4291380850
.long 1404529459,1404529459,1404529459,1404529459,2456912187,2456912187,2456912187,2456912187
.long 2663378,2663378,2663378,2663378,2663378,2663378,2663378,2663378
.long 1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364
.long 4291856478,4291856478,4291856478,4291856478,2101410,2101410,2101410,2101410
.long 2700671741,2700671741,2700671741,2700671741,1076973524,1076973524,1076973524,1076973524
.long 4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681
.long 3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392
.long 3704823,3704823,3704823,3704823,1159875,1159875,1159875,1159875
.long 1898723372,1898723372,1898723372,1898723372,594436433,594436433,594436433,594436433
.long 4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854
.long 2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264
.long 394148,394148,394148,394148,928749,928749,928749,928749
.long 202001019,202001019,202001019,202001019,475984260,475984260,475984260,475984260
.long 4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171
.long 4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048
.long 1095468,1095468,1095468,1095468,4291460916,4291460916,4291460916,4291460916
.long 561427818,561427818,561427818,561427818,2497946047,2497946047,2497946047,2497946047
.long 676590,676590,676590,676590,676590,676590,676590,676590
.long 346752664,346752664,346752664,346752664,346752664,346752664,346752664,346752664
.long 2071829,2071829,2071829,2071829,4290948307,4290948307,4290948307,4290948307
.long 1061813248,1061813248,1061813248,1061813248,2235233715,2235233715,2235233715,2235233715
.long 4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360
.long 3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525
.long 3241972,3241972,3241972,3241972,2156050,2156050,2156050,2156050
.long 1661512036,1661512036,1661512036,1661512036,1104976547,1104976547,1104976547,1104976547
.long 4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420
.long 2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466
.long 3415069,3415069,3415069,3415069,1759347,1759347,1759347,1759347
.long 1750224323,1750224323,1750224323,1750224323,901666090,901666090,901666090,901666090
.long 1714295,1714295,1714295,1714295,1714295,1714295,1714295,1714295
.long 878576921,878576921,878576921,878576921,878576921,878576921,878576921,878576921
.long 4294149760,4294149760,4294149760,4294149760,4291392830,4291392830,4291392830,4291392830
.long 3875979746,3875979746,3875979746,3875979746,2463051943,2463051943,2463051943,2463051943
.long 2453983,2453983,2453983,2453983,2453983,2453983,2453983,2453983
.long 1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337
.long 3756790,3756790,3756790,3756790,4293031497,4293031497,4293031497,4293031497
.long 1925356481,1925356481,1925356481,1925356481,3302869481,3302869481,3302869481,3302869481
.long 1460718,1460718,1460718,1460718,1460718,1460718,1460718,1460718
.long 748618600,748618600,748618600,748618600,748618600,748618600,748618600,748618600
.long 4293250308,4293250308,4293250308,4293250308,4291017243,4291017243,4291017243,4291017243
.long 3415010212,3415010212,3415010212,3415010212,2270563444,2270563444,2270563444,2270563444
.long 4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668
.long 3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171
.long 4292069982,4292069982,4292069982,4292069982,3192354,3192354,3192354,3192354
.long 2810092632,2810092632,2810092632,2810092632,1636082790,1636082790,1636082790,1636082790
.long 4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198
.long 2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038
.long 556856,556856,556856,556856,3870317,3870317,3870317,3870317
.long 285388938,285388938,285388938,285388938,1983539117,1983539117,1983539117,1983539117
.long 2815639,2815639,2815639,2815639,2815639,2815639,2815639,2815639
.long 1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191
.long 2917338,2917338,2917338,2917338,1853806,1853806,1853806,1853806
.long 1495136972,1495136972,1495136972,1495136972,950076368,950076368,950076368,950076368
.long 2283733,2283733,2283733,2283733,2283733,2283733,2283733,2283733
.long 1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139
.long 3345963,3345963,3345963,3345963,1858416,1858416,1858416,1858416
.long 1714807468,1714807468,1714807468,1714807468,952438995,952438995,952438995,952438995
.long 3073009,3073009,1277625,1277625,4292331823,4292331823,3852015,3852015
.long 1574918427,1574918427,654783359,654783359,2944286257,2944286257,1974159335,1974159335
.long 4183372,4183372,4291744489,4291744489,4291845856,4291845856,4294693236,4294693236
.long 2143979939,2143979939,2643277330,2643277330,2695227961,2695227961,4154511429,4154511429
.long 2508980,2508980,2028118,2028118,1937570,1937570,4291151571,4291151571
.long 1285853323,1285853323,1039411342,1039411342,993005454,993005454,2339406602,2339406602
.long 2811291,2811291,4291983515,4291983515,4293857780,4293857780,4158088,4158088
.long 1440787840,1440787840,2765778258,2765778258,3726339872,3726339872,2131021878,2131021878
.long 1528066,1528066,482649,482649,1148858,1148858,4292005032,4292005032
.long 783134478,783134478,247357819,247357819,588790216,588790216,2776805729,2776805729
.long 4294401693,4294401693,169688,169688,2462444,2462444,4291632913,4291632913
.long 4005095517,4005095517,86965173,86965173,1262003603,1262003603,2586094583,2586094583
.long 4290800871,4290800871,4291478913,4291478913,1987814,1987814,4291770048,4291770048
.long 2159672702,2159672702,2507169517,2507169517,1018755525,1018755525,2656376329,2656376329
.long 1736313,1736313,235407,235407,4291717142,4291717142,3258457,3258457
.long 889861155,889861155,120646188,120646188,2629261981,2629261981,1669960606,1669960606
.long 4292388043,4292388043,1787943,1787943,4292576207,4292576207,4292712569,4292712569
.long 2973099031,2973099031,916321552,916321552,3069533161,3069533161,3139418744,3139418744
.long 3482206,3482206,4290784381,4290784381,4293667280,4293667280,4292605233,4292605233
.long 1784632064,1784632064,2151221570,2151221570,3628708540,3628708540,3084408998,3084408998
.long 4293649618,4293649618,2461387,2461387,3035980,3035980,621164,621164
.long 3619656758,3619656758,1261461890,1261461890,1555941048,1555941048,318346816,318346816
.long 3901472,3901472,4293740635,4293740635,2925816,2925816,3374250,3374250
.long 1999506068,1999506068,3666303009,3666303009,1499481951,1499481951,1729304568,1729304568
.long 1356448,1356448,4292191541,4292191541,2683270,2683270,4292188508,4292188508
.long 695180180,695180180,2872391672,2872391672,1375177022,1375177022,2870837258,2870837258
.long 4291499631,4291499631,2312838,2312838,4294314021,4294314021,4294508133,4294508133
.long 2517787501,2517787501,1185330464,1185330464,3960163579,3960163579,4059646062,4059646062
.long 348812,348812,4294639448,4294639448,1011223,1011223,4292613081,4292613081
.long 178766299,178766299,4126945056,4126945056,518252220,518252220,3088431102,3088431102
.long 4291148669,4291148669,4293045043,4293045043,4292730570,4292730570,1744507,1744507
.long 2337919326,2337919326,3309811812,3309811812,3148644265,3148644265,894060583,894060583
.long 1753,4293031876,4292307771,4293511406,2660408,4293187069,4294908148,2772600
.long 898413,3303063718,2931959596,3548823048,1363460238,3382600197,4264653921,1420958686
.long 3303063718,3303063718,3548823048,3548823048,3382600197,3382600197,1420958686,1420958686
.long 1182243,87208,636927,4291001990,4291010551,4292670899,4291682381,4291250350
.long 605900043,44694137,326425360,2262746275,2267133792,3118062852,2611446954,2390030882
.long 44694137,44694137,2262746275,2262746275,3118062852,3118062852,2390030882,2390030882
.long 4294939484,822541,1009365,4292513151,4292987799,1596822,4291010352,4291207831
.long 4280713634,421552614,517299994,3037216934,3280474237,818371958,2267031804,2368239876
.long 421552614,421552614,3037216934,3037216934,818371958,818371958,2368239876,2368239876
.long 4293282143,4291556728,2678278,4291198348,4291416290,635956,4294716850,4292511919
.long 3431325663,2547049738,1372618620,2363379834,2475075203,325927722,4166613614,3036585534
.long 2547049738,2547049738,2363379834,2363379834,325927722,325927722,3036585534,3036585534
.long 4290821032,4293194708,2192938,4293240208,2387513,4291355546,4294698840,4291786840
.long 2170005223,3386515188,1123881663,3409833957,1223601433,2443943877,4157383481,2664982236
.long 3386515188,3386515188,3409833957,3409833957,2443943877,2443943877,2664982236,2664982236
.long 3747250,2296099,1239911,4291128817,3195676,2642980,1254190,4294954879
.long 1920467227,1176751719,635454918,2327745167,1637785316,1354528380,642772911,4288603578
.long 1176751719,1176751719,2327745167,2327745167,1354528380,1354528380,4288603578,4288603578
.long 2998219,141835,4294877995,2513018,4293612404,613238,4293657035,4292748829
.long 1536588520,72690498,4249200495,1287922800,3600584567,314284737,3623457973,3158002010
.long 72690498,72690498,1287922800,1287922800,314284737,314284737,3158002010,3158002010
.long 4294508556,4293045302,4040196,4291495227,2039144,4293087418,4294148535,4292788331
.long 4059862850,3309944549,2070602178,2515530449,1045062172,3331529017,3875351933,3178246802
.long 3309944549,3309944549,2515530449,2515530449,3331529017,3331529017,3178246802,3178246802
.long 4293343942,2105286,4292592894,4292933489,586241,4293787683,527981,4292223885
.long 3462997677,1078959975,3078085256,3252640339,300448763,3690415129,270590488,2888967985
.long 1078959975,1078959975,3252640339,3252640339,3690415129,3690415129,2888967985,2888967985
.long 4293490311,1994046,2491325,4293574137,507927,4293779411,4294242492,4293132770
.long 3538011852,1021949428,1276805128,3580972713,260312805,3686175726,3923504936,3354771937
.long 1021949428,1021949428,3580972713,3580972713,3686175726,3686175726,3354771937,3354771937
.long 4291933554,4294628876,2647994,3009748,4292354443,4148469,749577,4290944546
.long 2740173224,4121526901,1357098057,1542497137,2955879016,2126092136,384158533,2233306201
.long 4121526901,4121526901,1542497137,1542497137,2126092136,2126092136,2233306201,2233306201
.long 3980599,2569011,4293351766,1723229,1665318,2028038,1163598,4291598023
.long 2040058690,1316619236,3467007480,883155599,853476187,1039370342,596344473,2568213443
.long 1316619236,1316619236,883155599,883155599,1039370342,1039370342,2568213443,2568213443
.long 3994671,4294955417,4293596779,3020393,3363542,214880,545376,4294196855
.long 2047270596,4288879303,3592576747,1547952704,1723816713,110126092,279505433,3900115954
.long 4288879303,4288879303,1547952704,1547952704,110126092,110126092,3900115954,3900115954
.long 3105558,4293863952,508145,4294413578,860144,3430436,140244,4293453144
.long 1591599803,3729503024,260424530,4011186584,440824168,1758099917,71875110,3518963749
.long 3729503024,3729503024,4011186584,4011186584,1758099917,1758099917,3518963749,3518963749
.long 4292782212,3123762,2358373,4292774209,4291952876,4293250482,2926054,4294574589
.long 3175110812,1600929361,1208667171,3171009271,2750075757,3415099387,1499603926,4093704791
.long 1600929361,1600929361,3171009271,3171009271,3415099387,3415099387,4093704791,4093704791
.long 4294664291,3531229,4290992811,4291193565,1900052,4294185421,1054478,4294235862
.long 4139677104,1809756372,2258042034,2360928545,973777462,3894256024,540420426,3920107058
.long 1809756372,1809756372,2360928545,2360928545,3894256024,3894256024,3920107058,3920107058
.p2align 6
TB_mb_ntt_Sa1:
.long 4291395073,4291395073,4291395073,4291395073,4291395073,4291395073,4291395073,4291395073
.long 2464201481,2464201481,2464201481,2464201481,2464201481,2464201481,2464201481,2464201481
.long 3765607,3765607,3765607,3765607,3765607,3765607,3765607,3765607
.long 1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198
.long 3761513,3761513,3761513,3761513,3761513,3761513,3761513,3761513
.long 1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021
.long 4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802
.long 2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252
.long 4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613
.long 3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501
.long 3542485,3542485,3542485,3542485,3542485,3542485,3542485,3542485
.long 1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077
.long 4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570
.long 2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488
.long 2682288,2682288,2682288,2682288,2682288,2682288,2682288,2682288
.long 1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747
.long 2129892,2129892,2129892,2129892,2129892,2129892,2129892,2129892
.long 1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561
.long 4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618
.long 2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976
.long 3764867,3764867,3764867,3764867,3764867,3764867,3764867,3764867
.long 1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947
.long 4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057
.long 3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879
.long 4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866
.long 2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052
.long 557458,557458,557458,557458,557458,557458,557458,557458
.long 285697463,285697463,285697463,285697463,285697463,285697463,285697463,285697463
.long 4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119
.long 3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561
.long 4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947
.long 2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992
.long 3602218,3602218,3602218,3602218,3182878,3182878,3182878,3182878
.long 1846138265,1846138265,1846138265,1846138265,1631226336,1631226336,1631226336,1631226336
.long 4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243
.long 2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896
.long 2740543,2740543,2740543,2740543,4291380850,4291380850,4291380850,4291380850
.long 1404529459,1404529459,1404529459,1404529459,2456912187,2456912187,2456912187,2456912187
.long 2663378,2663378,2663378,2663378,2663378,2663378,2663378,2663378
.long 1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364
.long 4291856478,4291856478,4291856478,4291856478,2101410,2101410,2101410,2101410
.long 2700671741,2700671741,2700671741,2700671741,1076973524,1076973524,1076973524,1076973524
.long 4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681
.long 3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392
.long 3704823,3704823,3704823,3704823,1159875,1159875,1159875,1159875
.long 1898723372,1898723372,1898723372,1898723372,594436433,594436433,594436433,594436433
.long 4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854
.long 2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264
.long 394148,394148,394148,394148,928749,928749,928749,928749
.long 202001019,202001019,202001019,202001019,475984260,475984260,475984260,475984260
.long 4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171
.long 4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048
.long 1095468,1095468,1095468,1095468,4291460916,4291460916,4291460916,4291460916
.long 561427818,561427818,561427818,561427818,2497946047,2497946047,2497946047,2497946047
.long 676590,676590,676590,676590,676590,676590,676590,676590
.long 346752664,346752664,346752664,346752664,346752664,346752664,346752664,346752664
.long 2071829,2071829,2071829,2071829,4290948307,4290948307,4290948307,4290948307
.long 1061813248,1061813248,1061813248,1061813248,2235233715,2235233715,2235233715,2235233715
.long 4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360
.long 3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525
.long 3241972,3241972,3241972,3241972,2156050,2156050,2156050,2156050
.long 1661512036,1661512036,1661512036,1661512036,1104976547,1104976547,1104976547,1104976547
.long 4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420
.long 2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466
.long 3415069,3415069,3415069,3415069,1759347,1759347,1759347,1759347
.long 1750224323,1750224323,1750224323,1750224323,901666090,901666090,901666090,901666090
.long 1714295,1714295,1714295,1714295,1714295,1714295,1714295,1714295
.long 878576921,878576921,878576921,878576921,878576921,878576921,878576921,878576921
.long 4294149760,4294149760,4294149760,4294149760,4291392830,4291392830,4291392830,4291392830
.long 3875979746,3875979746,3875979746,3875979746,2463051943,2463051943,2463051943,2463051943
.long 2453983,2453983,2453983,2453983,2453983,2453983,2453983,2453983
.long 1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337
.long 3756790,3756790,3756790,3756790,4293031497,4293031497,4293031497,4293031497
.long 1925356481,1925356481,1925356481,1925356481,3302869481,3302869481,3302869481,3302869481
.long 1460718,1460718,1460718,1460718,1460718,1460718,1460718,1460718
.long 748618600,748618600,748618600,748618600,748618600,748618600,748618600,748618600
.long 4293250308,4293250308,4293250308,4293250308,4291017243,4291017243,4291017243,4291017243
.long 3415010212,3415010212,3415010212,3415010212,2270563444,2270563444,2270563444,2270563444
.long 4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668
.long 3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171
.long 4292069982,4292069982,4292069982,4292069982,3192354,3192354,3192354,3192354
.long 2810092632,2810092632,2810092632,2810092632,1636082790,1636082790,1636082790,1636082790
.long 4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198
.long 2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038
.long 556856,556856,556856,556856,3870317,3870317,3870317,3870317
.long 285388938,285388938,285388938,285388938,1983539117,1983539117,1983539117,1983539117
.long 2815639,2815639,2815639,2815639,2815639,2815639,2815639,2815639
.long 1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191
.long 2917338,2917338,2917338,2917338,1853806,1853806,1853806,1853806
.long 1495136972,1495136972,1495136972,1495136972,950076368,950076368,950076368,950076368
.long 2283733,2283733,2283733,2283733,2283733,2283733,2283733,2283733
.long 1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139
.long 3345963,3345963,3345963,3345963,1858416,1858416,1858416,1858416
.long 1714807468,1714807468,1714807468,1714807468,952438995,952438995,952438995,952438995
.long 3073009,3073009,1277625,1277625,4292331823,4292331823,3852015,3852015
.long 1574918427,1574918427,654783359,654783359,2944286257,2944286257,1974159335,1974159335
.long 1753,4293031876,4292307771,4293511406,2660408,4293187069,4294908148,2772600
.long 898413,3303063718,2931959596,3548823048,1363460238,3382600197,4264653921,1420958686
.long 3303063718,3303063718,3548823048,3548823048,3382600197,3382600197,1420958686,1420958686
.long 4183372,4183372,4291744489,4291744489,4291845856,4291845856,4294693236,4294693236
.long 2143979939,2143979939,2643277330,2643277330,2695227961,2695227961,4154511429,4154511429
.long 1182243,87208,636927,4291001990,4291010551,4292670899,4291682381,4291250350
.long 605900043,44694137,326425360,2262746275,2267133792,3118062852,2611446954,2390030882
.long 44694137,44694137,2262746275,2262746275,3118062852,3118062852,2390030882,2390030882
.long 2508980,2508980,2028118,2028118,1937570,1937570,4291151571,4291151571
.long 1285853323,1285853323,1039411342,1039411342,993005454,993005454,2339406602,2339406602
.long 4294939484,822541,1009365,4292513151,4292987799,1596822,4291010352,4291207831
.long 4280713634,421552614,517299994,3037216934,3280474237,818371958,2267031804,2368239876
.long 421552614,421552614,3037216934,3037216934,818371958,818371958,2368239876,2368239876
.long 2811291,2811291,4291983515,4291983515,4293857780,4293857780,4158088,4158088
.long 1440787840,1440787840,2765778258,2765778258,3726339872,3726339872,2131021878,2131021878
.long 4293282143,4291556728,2678278,4291198348,4291416290,635956,4294716850,4292511919
.long 3431325663,2547049738,1372618620,2363379834,2475075203,325927722,4166613614,3036585534
.long 2547049738,2547049738,2363379834,2363379834,325927722,325927722,3036585534,3036585534
.long 1528066,1528066,482649,482649,1148858,1148858,4292005032,4292005032
.long 783134478,783134478,247357819,247357819,588790216,588790216,2776805729,2776805729
.long 4290821032,4293194708,2192938,4293240208,2387513,4291355546,4294698840,4291786840
.long 2170005223,3386515188,1123881663,3409833957,1223601433,2443943877,4157383481,2664982236
.long 3386515188,3386515188,3409833957,3409833957,2443943877,2443943877,2664982236,2664982236
.long 4294401693,4294401693,169688,169688,2462444,2462444,4291632913,4291632913
.long 4005095517,4005095517,86965173,86965173,1262003603,1262003603,2586094583,2586094583
.long 3747250,2296099,1239911,4291128817,3195676,2642980,1254190,4294954879
.long 1920467227,1176751719,635454918,2327745167,1637785316,1354528380,642772911,4288603578
.long 1176751719,1176751719,2327745167,2327745167,1354528380,1354528380,4288603578,4288603578
.long 4290800871,4290800871,4291478913,4291478913,1987814,1987814,4291770048,4291770048
.long 2159672702,2159672702,2507169517,2507169517,1018755525,1018755525,2656376329,2656376329
.long 2998219,141835,4294877995,2513018,4293612404,613238,4293657035,4292748829
.long 1536588520,72690498,4249200495,1287922800,3600584567,314284737,3623457973,3158002010
.long 72690498,72690498,1287922800,1287922800,314284737,314284737,3158002010,3158002010
.long 1736313,1736313,235407,235407,4291717142,4291717142,3258457,3258457
.long 889861155,889861155,120646188,120646188,2629261981,2629261981,1669960606,1669960606
.long 4294508556,4293045302,4040196,4291495227,2039144,4293087418,4294148535,4292788331
.long 4059862850,3309944549,2070602178,2515530449,1045062172,3331529017,3875351933,3178246802
.long 3309944549,3309944549,2515530449,2515530449,3331529017,3331529017,3178246802,3178246802
.long 4292388043,4292388043,1787943,1787943,4292576207,4292576207,4292712569,4292712569
.long 2973099031,2973099031,916321552,916321552,3069533161,3069533161,3139418744,3139418744
.long 4293343942,2105286,4292592894,4292933489,586241,4293787683,527981,4292223885
.long 3462997677,1078959975,3078085256,3252640339,300448763,3690415129,270590488,2888967985
.long 1078959975,1078959975,3252640339,3252640339,3690415129,3690415129,2888967985,2888967985
.long 3482206,3482206,4290784381,4290784381,4293667280,4293667280,4292605233,4292605233
.long 1784632064,1784632064,2151221570,2151221570,3628708540,3628708540,3084408998,3084408998
.long 4293490311,1994046,2491325,4293574137,507927,4293779411,4294242492,4293132770
.long 3538011852,1021949428,1276805128,3580972713,260312805,3686175726,3923504936,3354771937
.long 1021949428,1021949428,3580972713,3580972713,3686175726,3686175726,3354771937,3354771937
.long 4293649618,4293649618,2461387,2461387,3035980,3035980,621164,621164
.long 3619656758,3619656758,1261461890,1261461890,1555941048,1555941048,318346816,318346816
.long 4291933554,4294628876,2647994,3009748,4292354443,4148469,749577,4290944546
.long 2740173224,4121526901,1357098057,1542497137,2955879016,2126092136,384158533,2233306201
.long 4121526901,4121526901,1542497137,1542497137,2126092136,2126092136,2233306201,2233306201
.long 3901472,3901472,4293740635,4293740635,2925816,2925816,3374250,3374250
.long 1999506068,1999506068,3666303009,3666303009,1499481951,1499481951,1729304568,1729304568
.long 3980599,2569011,4293351766,1723229,1665318,2028038,1163598,4291598023
.long 2040058690,1316619236,3467007480,883155599,853476187,1039370342,596344473,2568213443
.long 1316619236,1316619236,883155599,883155599,1039370342,1039370342,2568213443,2568213443
.long 1356448,1356448,4292191541,4292191541,2683270,2683270,4292188508,4292188508
.long 695180180,695180180,2872391672,2872391672,1375177022,1375177022,2870837258,2870837258
.long 3994671,4294955417,4293596779,3020393,3363542,214880,545376,4294196855
.long 2047270596,4288879303,3592576747,1547952704,1723816713,110126092,279505433,3900115954
.long 4288879303,4288879303,1547952704,1547952704,110126092,110126092,3900115954,3900115954
.long 4291499631,4291499631,2312838,2312838,4294314021,4294314021,4294508133,4294508133
.long 2517787501,2517787501,1185330464,1185330464,3960163579,3960163579,4059646062,4059646062
.long 3105558,4293863952,508145,4294413578,860144,3430436,140244,4293453144
.long 1591599803,3729503024,260424530,4011186584,440824168,1758099917,71875110,3518963749
.long 3729503024,3729503024,4011186584,4011186584,1758099917,1758099917,3518963749,3518963749
.long 348812,348812,4294639448,4294639448,1011223,1011223,4292613081,4292613081
.long 178766299,178766299,4126945056,4126945056,518252220,518252220,3088431102,3088431102
.long 4292782212,3123762,2358373,4292774209,4291952876,4293250482,2926054,4294574589
.long 3175110812,1600929361,1208667171,3171009271,2750075757,3415099387,1499603926,4093704791
.long 1600929361,1600929361,3171009271,3171009271,3415099387,3415099387,4093704791,4093704791
.long 4291148669,4291148669,4293045043,4293045043,4292730570,4292730570,1744507,1744507
.long 2337919326,2337919326,3309811812,3309811812,3148644265,3148644265,894060583,894060583
.long 4294664291,3531229,4290992811,4291193565,1900052,4294185421,1054478,4294235862
.long 4139677104,1809756372,2258042034,2360928545,973777462,3894256024,540420426,3920107058
.long 1809756372,1809756372,2360928545,2360928545,3894256024,3894256024,3920107058,3920107058
.p2align 6
TB_mb_ntt_Sb1:
.long 4291395073,4291395073,4291395073,4291395073,4291395073,4291395073,4291395073,4291395073
.long 2464201481,2464201481,2464201481,2464201481,2464201481,2464201481,2464201481,2464201481
.long 3765607,3765607,3765607,3765607,3765607,3765607,3765607,3765607
.long 1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198
.long 3761513,3761513,3761513,3761513,3761513,3761513,3761513,3761513
.long 1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021
.long 4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802
.long 2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252
.long 4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613
.long 3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501
.long 3542485,3542485,3542485,3542485,3542485,3542485,3542485,3542485
.long 1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077
.long 4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570
.long 2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488
.long 2682288,2682288,2682288,2682288,2682288,2682288,2682288,2682288
.long 1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747
.long 2129892,2129892,2129892,2129892,2129892,2129892,2129892,2129892
.long 1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561
.long 4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618
.long 2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976
.long 3764867,3764867,3764867,3764867,3764867,3764867,3764867,3764867
.long 1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947
.long 4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057
.long 3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879
.long 4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866
.long 2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052
.long 557458,557458,557458,557458,557458,557458,557458,557458
.long 285697463,285697463,285697463,285697463,285697463,285697463,285697463,285697463
.long 4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119
.long 3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561
.long 4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947
.long 2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992
.long 4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243
.long 2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896
.long 2663378,2663378,2663378,2663378,2663378,2663378,2663378,2663378
.long 1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364
.long 4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681
.long 3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392
.long 4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854
.long 2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264
.long 4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171
.long 4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048
.long 676590,676590,676590,676590,676590,676590,676590,676590
.long 346752664,346752664,346752664,346752664,346752664,346752664,346752664,346752664
.long 4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360
.long 3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525
.long 4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420
.long 2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466
.long 1714295,1714295,1714295,1714295,1714295,1714295,1714295,1714295
.long 878576921,878576921,878576921,878576921,878576921,878576921,878576921,878576921
.long 2453983,2453983,2453983,2453983,2453983,2453983,2453983,2453983
.long 1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337
.long 1460718,1460718,1460718,1460718,1460718,1460718,1460718,1460718
.long 748618600,748618600,748618600,748618600,748618600,748618600,748618600,748618600
.long 4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668
.long 3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171
.long 4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198
.long 2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038
.long 2815639,2815639,2815639,2815639,2815639,2815639,2815639,2815639
.long 1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191
.long 2283733,2283733,2283733,2283733,2283733,2283733,2283733,2283733
.long 1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139
.long 3602218,3602218,3602218,3602218,3182878,3182878,3182878,3182878
.long 1846138265,1846138265,1846138265,1846138265,1631226336,1631226336,1631226336,1631226336
.long 2740543,2740543,2740543,2740543,4291380850,4291380850,4291380850,4291380850
.long 1404529459,1404529459,1404529459,1404529459,2456912187,2456912187,2456912187,2456912187
.long 4291856478,4291856478,4291856478,4291856478,2101410,2101410,2101410,2101410
.long 2700671741,2700671741,2700671741,2700671741,1076973524,1076973524,1076973524,1076973524
.long 3704823,3704823,3704823,3704823,1159875,1159875,1159875,1159875
.long 1898723372,1898723372,1898723372,1898723372,594436433,594436433,594436433,594436433
.long 394148,394148,394148,394148,928749,928749,928749,928749
.long 202001019,202001019,202001019,202001019,475984260,475984260,475984260,475984260
.long 1095468,1095468,1095468,1095468,4291460916,4291460916,4291460916,4291460916
.long 561427818,561427818,561427818,561427818,2497946047,2497946047,2497946047,2497946047
.long 2071829,2071829,2071829,2071829,4290948307,4290948307,4290948307,4290948307
.long 1061813248,1061813248,1061813248,1061813248,2235233715,2235233715,2235233715,2235233715
.long 3241972,3241972,3241972,3241972,2156050,2156050,2156050,2156050
.long 1661512036,1661512036,1661512036,1661512036,1104976547,1104976547,1104976547,1104976547
.long 3415069,3415069,3415069,3415069,1759347,1759347,1759347,1759347
.long 1750224323,1750224323,1750224323,1750224323,901666090,901666090,901666090,901666090
.long 4294149760,4294149760,4294149760,4294149760,4291392830,4291392830,4291392830,4291392830
.long 3875979746,3875979746,3875979746,3875979746,2463051943,2463051943,2463051943,2463051943
.long 3756790,3756790,3756790,3756790,4293031497,4293031497,4293031497,4293031497
.long 1925356481,1925356481,1925356481,1925356481,3302869481,3302869481,3302869481,3302869481
.long 4293250308,4293250308,4293250308,4293250308,4291017243,4291017243,4291017243,4291017243
.long 3415010212,3415010212,3415010212,3415010212,2270563444,2270563444,2270563444,2270563444
.long 4292069982,4292069982,4292069982,4292069982,3192354,3192354,3192354,3192354
.long 2810092632,2810092632,2810092632,2810092632,1636082790,1636082790,1636082790,1636082790
.long 556856,556856,556856,556856,3870317,3870317,3870317,3870317
.long 285388938,285388938,285388938,285388938,1983539117,1983539117,1983539117,1983539117
.long 2917338,2917338,2917338,2917338,1853806,1853806,1853806,1853806
.long 1495136972,1495136972,1495136972,1495136972,950076368,950076368,950076368,950076368
.long 3345963,3345963,3345963,3345963,1858416,1858416,1858416,1858416
.long 1714807468,1714807468,1714807468,1714807468,952438995,952438995,952438995,952438995
.long 3073009,3073009,1277625,1277625,4292331823,4292331823,3852015,3852015
.long 1574918427,1574918427,654783359,654783359,2944286257,2944286257,1974159335,1974159335
.long 4183372,4183372,4291744489,4291744489,4291845856,4291845856,4294693236,4294693236
.long 2143979939,2143979939,2643277330,2643277330,2695227961,2695227961,4154511429,4154511429
.long 2508980,2508980,2028118,2028118,1937570,1937570,4291151571,4291151571
.long 1285853323,1285853323,1039411342,1039411342,993005454,993005454,2339406602,2339406602
.long 2811291,2811291,4291983515,4291983515,4293857780,4293857780,4158088,4158088
.long 1440787840,1440787840,2765778258,2765778258,3726339872,3726339872,2131021878,2131021878
.long 1528066,1528066,482649,482649,1148858,1148858,4292005032,4292005032
.long 783134478,783134478,247357819,247357819,588790216,588790216,2776805729,2776805729
.long 4294401693,4294401693,169688,169688,2462444,2462444,4291632913,4291632913
.long 4005095517,4005095517,86965173,86965173,1262003603,1262003603,2586094583,2586094583
.long 4290800871,4290800871,4291478913,4291478913,1987814,1987814,4291770048,4291770048
.long 2159672702,2159672702,2507169517,2507169517,1018755525,1018755525,2656376329,2656376329
.long 1736313,1736313,235407,235407,4291717142,4291717142,3258457,3258457
.long 889861155,889861155,120646188,120646188,2629261981,2629261981,1669960606,1669960606
.long 4292388043,4292388043,1787943,1787943,4292576207,4292576207,4292712569,4292712569
.long 2973099031,2973099031,916321552,916321552,3069533161,3069533161,3139418744,3139418744
.long 3482206,3482206,4290784381,4290784381,4293667280,4293667280,4292605233,4292605233
.long 1784632064,1784632064,2151221570,2151221570,3628708540,3628708540,3084408998,3084408998
.long 4293649618,4293649618,2461387,2461387,3035980,3035980,621164,621164
.long 3619656758,3619656758,1261461890,1261461890,1555941048,1555941048,318346816,318346816
.long 3901472,3901472,4293740635,4293740635,2925816,2925816,3374250,3374250
.long 1999506068,1999506068,3666303009,3666303009,1499481951,1499481951,1729304568,1729304568
.long 1356448,1356448,4292191541,4292191541,2683270,2683270,4292188508,4292188508
.long 695180180,695180180,2872391672,2872391672,1375177022,1375177022,2870837258,2870837258
.long 4291499631,4291499631,2312838,2312838,4294314021,4294314021,4294508133,4294508133
.long 2517787501,2517787501,1185330464,1185330464,3960163579,3960163579,4059646062,4059646062
.long 348812,348812,4294639448,4294639448,1011223,1011223,4292613081,4292613081
.long 178766299,178766299,4126945056,4126945056,518252220,518252220,3088431102,3088431102
.long 4291148669,4291148669,4293045043,4293045043,4292730570,4292730570,1744507,1744507
.long 2337919326,2337919326,3309811812,3309811812,3148644265,3148644265,894060583,894060583
.long 1753,4293031876,4292307771,4293511406,2660408,4293187069,4294908148,2772600
.long 898413,3303063718,2931959596,3548823048,1363460238,3382600197,4264653921,1420958686
.long 3303063718,3303063718,3548823048,3548823048,3382600197,3382600197,1420958686,1420958686
.long 1182243,87208,636927,4291001990,4291010551,4292670899,4291682381,4291250350
.long 605900043,44694137,326425360,2262746275,2267133792,3118062852,2611446954,2390030882
.long 44694137,44694137,2262746275,2262746275,3118062852,3118062852,2390030882,2390030882
.long 4294939484,822541,1009365,4292513151,4292987799,1596822,4291010352,4291207831
.long 4280713634,421552614,517299994,3037216934,3280474237,818371958,2267031804,2368239876
.long 421552614,421552614,3037216934,3037216934,818371958,818371958,2368239876,2368239876
.long 4293282143,4291556728,2678278,4291198348,4291416290,635956,4294716850,4292511919
.long 3431325663,2547049738,1372618620,2363379834,2475075203,325927722,4166613614,3036585534
.long 2547049738,2547049738,2363379834,2363379834,325927722,325927722,3036585534,3036585534
.long 4290821032,4293194708,2192938,4293240208,2387513,4291355546,4294698840,4291786840
.long 2170005223,3386515188,1123881663,3409833957,1223601433,2443943877,4157383481,2664982236
.long 3386515188,3386515188,3409833957,3409833957,2443943877,2443943877,2664982236,2664982236
.long 3747250,2296099,1239911,4291128817,3195676,2642980,1254190,4294954879
.long 1920467227,1176751719,635454918,2327745167,1637785316,1354528380,642772911,4288603578
.long 1176751719,1176751719,2327745167,2327745167,1354528380,1354528380,4288603578,4288603578
.long 2998219,141835,4294877995,2513018,4293612404,613238,4293657035,4292748829
.long 1536588520,72690498,4249200495,1287922800,3600584567,314284737,3623457973,3158002010
.long 72690498,72690498,1287922800,1287922800,314284737,314284737,3158002010,3158002010
.long 4294508556,4293045302,4040196,4291495227,2039144,4293087418,4294148535,4292788331
.long 4059862850,3309944549,2070602178,2515530449,1045062172,3331529017,3875351933,3178246802
.long 3309944549,3309944549,2515530449,2515530449,3331529017,3331529017,3178246802,3178246802
.long 4293343942,2105286,4292592894,4292933489,586241,4293787683,527981,4292223885
.long 3462997677,1078959975,3078085256,3252640339,300448763,3690415129,270590488,2888967985
.long 1078959975,1078959975,3252640339,3252640339,3690415129,3690415129,2888967985,2888967985
.long 4293490311,1994046,2491325,4293574137,507927,4293779411,4294242492,4293132770
.long 3538011852,1021949428,1276805128,3580972713,260312805,3686175726,3923504936,3354771937
.long 1021949428,1021949428,3580972713,3580972713,3686175726,3686175726,3354771937,3354771937
.long 4291933554,4294628876,2647994,3009748,4292354443,4148469,749577,4290944546
.long 2740173224,4121526901,1357098057,1542497137,2955879016,2126092136,384158533,2233306201
.long 4121526901,4121526901,1542497137,1542497137,2126092136,2126092136,2233306201,2233306201
.long 3980599,2569011,4293351766,1723229,1665318,2028038,1163598,4291598023
.long 2040058690,1316619236,3467007480,883155599,853476187,1039370342,596344473,2568213443
.long 1316619236,1316619236,883155599,883155599,1039370342,1039370342,2568213443,2568213443
.long 3994671,4294955417,4293596779,3020393,3363542,214880,545376,4294196855
.long 2047270596,4288879303,3592576747,1547952704,1723816713,110126092,279505433,3900115954
.long 4288879303,4288879303,1547952704,1547952704,110126092,110126092,3900115954,3900115954
.long 3105558,4293863952,508145,4294413578,860144,3430436,140244,4293453144
.long 1591599803,3729503024,260424530,4011186584,440824168,1758099917,71875110,3518963749
.long 3729503024,3729503024,4011186584,4011186584,1758099917,1758099917,3518963749,3518963749
.long 4292782212,3123762,2358373,4292774209,4291952876,4293250482,2926054,4294574589
.long 3175110812,1600929361,1208667171,3171009271,2750075757,3415099387,1499603926,4093704791
.long 1600929361,1600929361,3171009271,3171009271,3415099387,3415099387,4093704791,4093704791
.long 4294664291,3531229,4290992811,4291193565,1900052,4294185421,1054478,4294235862
.long 4139677104,1809756372,2258042034,2360928545,973777462,3894256024,540420426,3920107058
.long 1809756372,1809756372,2360928545,2360928545,3894256024,3894256024,3920107058,3920107058
.p2align 6
TB_mb_ntt_Sc1:
.long 4291395073,4291395073,4291395073,4291395073,4291395073,4291395073,4291395073,4291395073
.long 2464201481,2464201481,2464201481,2464201481,2464201481,2464201481,2464201481,2464201481
.long 3765607,3765607,3765607,3765607,3765607,3765607,3765607,3765607
.long 1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198
.long 3761513,3761513,3761513,3761513,3761513,3761513,3761513,3761513
.long 1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021
.long 4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802
.long 2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252
.long 4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613
.long 3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501
.long 3542485,3542485,3542485,3542485,3542485,3542485,3542485,3542485
.long 1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077
.long 4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570
.long 2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488
.long 2682288,2682288,2682288,2682288,2682288,2682288,2682288,2682288
.long 1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747
.long 2129892,2129892,2129892,2129892,2129892,2129892,2129892,2129892
.long 1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561
.long 4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618
.long 2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976
.long 3764867,3764867,3764867,3764867,3764867,3764867,3764867,3764867
.long 1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947
.long 4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057
.long 3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879
.long 4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866
.long 2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052
.long 557458,557458,557458,557458,557458,557458,557458,557458
.long 285697463,285697463,285697463,285697463,285697463,285697463,285697463,285697463
.long 4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119
.long 3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561
.long 4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947
.long 2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992
.long 3602218,3602218,3602218,3602218,3182878,3182878,3182878,3182878
.long 1846138265,1846138265,1846138265,1846138265,1631226336,1631226336,1631226336,1631226336
.long 4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243
.long 2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896
.long 2740543,2740543,2740543,2740543,4291380850,4291380850,4291380850,4291380850
.long 1404529459,1404529459,1404529459,1404529459,2456912187,2456912187,2456912187,2456912187
.long 2663378,2663378,2663378,2663378,2663378,2663378,2663378,2663378
.long 1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364
.long 4291856478,4291856478,4291856478,4291856478,2101410,2101410,2101410,2101410
.long 2700671741,2700671741,2700671741,2700671741,1076973524,1076973524,1076973524,1076973524
.long 4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681
.long 3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392
.long 3704823,3704823,3704823,3704823,1159875,1159875,1159875,1159875
.long 1898723372,1898723372,1898723372,1898723372,594436433,594436433,594436433,594436433
.long 4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854
.long 2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264
.long 394148,394148,394148,394148,928749,928749,928749,928749
.long 202001019,202001019,202001019,202001019,475984260,475984260,475984260,475984260
.long 4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171
.long 4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048
.long 1095468,1095468,1095468,1095468,4291460916,4291460916,4291460916,4291460916
.long 561427818,561427818,561427818,561427818,2497946047,2497946047,2497946047,2497946047
.long 676590,676590,676590,676590,676590,676590,676590,676590
.long 346752664,346752664,346752664,346752664,346752664,346752664,346752664,346752664
.long 2071829,2071829,2071829,2071829,4290948307,4290948307,4290948307,4290948307
.long 1061813248,1061813248,1061813248,1061813248,2235233715,2235233715,2235233715,2235233715
.long 4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360
.long 3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525
.long 3241972,3241972,3241972,3241972,2156050,2156050,2156050,2156050
.long 1661512036,1661512036,1661512036,1661512036,1104976547,1104976547,1104976547,1104976547
.long 4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420
.long 2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466
.long 3415069,3415069,3415069,3415069,1759347,1759347,1759347,1759347
.long 1750224323,1750224323,1750224323,1750224323,901666090,901666090,901666090,901666090
.long 1714295,1714295,1714295,1714295,1714295,1714295,1714295,1714295
.long 878576921,878576921,878576921,878576921,878576921,878576921,878576921,878576921
.long 4294149760,4294149760,4294149760,4294149760,4291392830,4291392830,4291392830,4291392830
.long 3875979746,3875979746,3875979746,3875979746,2463051943,2463051943,2463051943,2463051943
.long 2453983,2453983,2453983,2453983,2453983,2453983,2453983,2453983
.long 1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337
.long 3756790,3756790,3756790,3756790,4293031497,4293031497,4293031497,4293031497
.long 1925356481,1925356481,1925356481,1925356481,3302869481,3302869481,3302869481,3302869481
.long 1460718,1460718,1460718,1460718,1460718,1460718,1460718,1460718
.long 748618600,748618600,748618600,748618600,748618600,748618600,748618600,748618600
.long 4293250308,4293250308,4293250308,4293250308,4291017243,4291017243,4291017243,4291017243
.long 3415010212,3415010212,3415010212,3415010212,2270563444,2270563444,2270563444,2270563444
.long 4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668
.long 3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171
.long 4292069982,4292069982,4292069982,4292069982,3192354,3192354,3192354,3192354
.long 2810092632,2810092632,2810092632,2810092632,1636082790,1636082790,1636082790,1636082790
.long 4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198
.long 2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038
.long 556856,556856,556856,556856,3870317,3870317,3870317,3870317
.long 285388938,285388938,285388938,285388938,1983539117,1983539117,1983539117,1983539117
.long 2815639,2815639,2815639,2815639,2815639,2815639,2815639,2815639
.long 1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191
.long 2917338,2917338,2917338,2917338,1853806,1853806,1853806,1853806
.long 1495136972,1495136972,1495136972,1495136972,950076368,950076368,950076368,950076368
.long 2283733,2283733,2283733,2283733,2283733,2283733,2283733,2283733
.long 1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139
.long 3345963,3345963,3345963,3345963,1858416,1858416,1858416,1858416
.long 1714807468,1714807468,1714807468,1714807468,952438995,952438995,952438995,952438995
.long 3073009,3073009,1277625,1277625,4292331823,4292331823,3852015,3852015
.long 1574918427,1574918427,654783359,654783359,2944286257,2944286257,1974159335,1974159335
.long 4183372,4183372,4291744489,4291744489,4291845856,4291845856,4294693236,4294693236
.long 2143979939,2143979939,2643277330,2643277330,2695227961,2695227961,4154511429,4154511429
.long 2508980,2508980,2028118,2028118,1937570,1937570,4291151571,4291151571
.long 1285853323,1285853323,1039411342,1039411342,993005454,993005454,2339406602,2339406602
.long 2811291,2811291,4291983515,4291983515,4293857780,4293857780,4158088,4158088
.long 1440787840,1440787840,2765778258,2765778258,3726339872,3726339872,2131021878,2131021878
.long 1528066,1528066,482649,482649,1148858,1148858,4292005032,4292005032
.long 783134478,783134478,247357819,247357819,588790216,588790216,2776805729,2776805729
.long 4294401693,4294401693,169688,169688,2462444,2462444,4291632913,4291632913
.long 4005095517,4005095517,86965173,86965173,1262003603,1262003603,2586094583,2586094583
.long 4290800871,4290800871,4291478913,4291478913,1987814,1987814,4291770048,4291770048
.long 2159672702,2159672702,2507169517,2507169517,1018755525,1018755525,2656376329,2656376329
.long 1736313,1736313,235407,235407,4291717142,4291717142,3258457,3258457
.long 889861155,889861155,120646188,120646188,2629261981,2629261981,1669960606,1669960606
.long 4292388043,4292388043,1787943,1787943,4292576207,4292576207,4292712569,4292712569
.long 2973099031,2973099031,916321552,916321552,3069533161,3069533161,3139418744,3139418744
.long 3482206,3482206,4290784381,4290784381,4293667280,4293667280,4292605233,4292605233
.long 1784632064,1784632064,2151221570,2151221570,3628708540,3628708540,3084408998,3084408998
.long 4293649618,4293649618,2461387,2461387,3035980,3035980,621164,621164
.long 3619656758,3619656758,1261461890,1261461890,1555941048,1555941048,318346816,318346816
.long 3901472,3901472,4293740635,4293740635,2925816,2925816,3374250,3374250
.long 1999506068,1999506068,3666303009,3666303009,1499481951,1499481951,1729304568,1729304568
.long 1356448,1356448,4292191541,4292191541,2683270,2683270,4292188508,4292188508
.long 695180180,695180180,2872391672,2872391672,1375177022,1375177022,2870837258,2870837258
.long 4291499631,4291499631,2312838,2312838,4294314021,4294314021,4294508133,4294508133
.long 2517787501,2517787501,1185330464,1185330464,3960163579,3960163579,4059646062,4059646062
.long 348812,348812,4294639448,4294639448,1011223,1011223,4292613081,4292613081
.long 178766299,178766299,4126945056,4126945056,518252220,518252220,3088431102,3088431102
.long 4291148669,4291148669,4293045043,4293045043,4292730570,4292730570,1744507,1744507
.long 2337919326,2337919326,3309811812,3309811812,3148644265,3148644265,894060583,894060583
.long 1753,4293031876,4292307771,4293511406,2660408,4293187069,4294908148,2772600
.long 898413,3303063718,2931959596,3548823048,1363460238,3382600197,4264653921,1420958686
.long 3303063718,3303063718,3548823048,3548823048,3382600197,3382600197,1420958686,1420958686
.long 1182243,87208,636927,4291001990,4291010551,4292670899,4291682381,4291250350
.long 605900043,44694137,326425360,2262746275,2267133792,3118062852,2611446954,2390030882
.long 44694137,44694137,2262746275,2262746275,3118062852,3118062852,2390030882,2390030882
.long 4294939484,822541,1009365,4292513151,4292987799,1596822,4291010352,4291207831
.long 4280713634,421552614,517299994,3037216934,3280474237,818371958,2267031804,2368239876
.long 421552614,421552614,3037216934,3037216934,818371958,818371958,2368239876,2368239876
.long 4293282143,4291556728,2678278,4291198348,4291416290,635956,4294716850,4292511919
.long 3431325663,2547049738,1372618620,2363379834,2475075203,325927722,4166613614,3036585534
.long 2547049738,2547049738,2363379834,2363379834,325927722,325927722,3036585534,3036585534
.long 4290821032,4293194708,2192938,4293240208,2387513,4291355546,4294698840,4291786840
.long 2170005223,3386515188,1123881663,3409833957,1223601433,2443943877,4157383481,2664982236
.long 3386515188,3386515188,3409833957,3409833957,2443943877,2443943877,2664982236,2664982236
.long 3747250,2296099,1239911,4291128817,3195676,2642980,1254190,4294954879
.long 1920467227,1176751719,635454918,2327745167,1637785316,1354528380,642772911,4288603578
.long 1176751719,1176751719,2327745167,2327745167,1354528380,1354528380,4288603578,4288603578
.long 2998219,141835,4294877995,2513018,4293612404,613238,4293657035,4292748829
.long 1536588520,72690498,4249200495,1287922800,3600584567,314284737,3623457973,3158002010
.long 72690498,72690498,1287922800,1287922800,314284737,314284737,3158002010,3158002010
.long 4294508556,4293045302,4040196,4291495227,2039144,4293087418,4294148535,4292788331
.long 4059862850,3309944549,2070602178,2515530449,1045062172,3331529017,3875351933,3178246802
.long 3309944549,3309944549,2515530449,2515530449,3331529017,3331529017,3178246802,3178246802
.long 4293343942,2105286,4292592894,4292933489,586241,4293787683,527981,4292223885
.long 3462997677,1078959975,3078085256,3252640339,300448763,3690415129,270590488,2888967985
.long 1078959975,1078959975,3252640339,3252640339,3690415129,3690415129,2888967985,2888967985
.long 4293490311,1994046,2491325,4293574137,507927,4293779411,4294242492,4293132770
.long 3538011852,1021949428,1276805128,3580972713,260312805,3686175726,3923504936,3354771937
.long 1021949428,1021949428,3580972713,3580972713,3686175726,3686175726,3354771937,3354771937
.long 4291933554,4294628876,2647994,3009748,4292354443,4148469,749577,4290944546
.long 2740173224,4121526901,1357098057,1542497137,2955879016,2126092136,384158533,2233306201
.long 4121526901,4121526901,1542497137,1542497137,2126092136,2126092136,2233306201,2233306201
.long 3980599,2569011,4293351766,1723229,1665318,2028038,1163598,4291598023
.long 2040058690,1316619236,3467007480,883155599,853476187,1039370342,596344473,2568213443
.long 1316619236,1316619236,883155599,883155599,1039370342,1039370342,2568213443,2568213443
.long 3994671,4294955417,4293596779,3020393,3363542,214880,545376,4294196855
.long 2047270596,4288879303,3592576747,1547952704,1723816713,110126092,279505433,3900115954
.long 4288879303,4288879303,1547952704,1547952704,110126092,110126092,3900115954,3900115954
.long 3105558,4293863952,508145,4294413578,860144,3430436,140244,4293453144
.long 1591599803,3729503024,260424530,4011186584,440824168,1758099917,71875110,3518963749
.long 3729503024,3729503024,4011186584,4011186584,1758099917,1758099917,3518963749,3518963749
.long 4292782212,3123762,2358373,4292774209,4291952876,4293250482,2926054,4294574589
.long 3175110812,1600929361,1208667171,3171009271,2750075757,3415099387,1499603926,4093704791
.long 1600929361,1600929361,3171009271,3171009271,3415099387,3415099387,4093704791,4093704791
.long 4294664291,3531229,4290992811,4291193565,1900052,4294185421,1054478,4294235862
.long 4139677104,1809756372,2258042034,2360928545,973777462,3894256024,540420426,3920107058
.long 1809756372,1809756372,2360928545,2360928545,3894256024,3894256024,3920107058,3920107058
.p2align 6
TB_mb_inv_Sb:
.long 4294235862,1054478,4294185421,1900052,4291193565,4290992811,3531229,4294664291
.long 3920107058,540420426,3894256024,973777462,2360928545,2258042034,1809756372,4139677104
.long 540420426,540420426,973777462,973777462,2258042034,2258042034,4139677104,4139677104
.long 4294574589,2926054,4293250482,4291952876,4292774209,2358373,3123762,4292782212
.long 4093704791,1499603926,3415099387,2750075757,3171009271,1208667171,1600929361,3175110812
.long 1499603926,1499603926,2750075757,2750075757,1208667171,1208667171,3175110812,3175110812
.long 4293453144,140244,3430436,860144,4294413578,508145,4293863952,3105558
.long 3518963749,71875110,1758099917,440824168,4011186584,260424530,3729503024,1591599803
.long 71875110,71875110,440824168,440824168,260424530,260424530,1591599803,1591599803
.long 4294196855,545376,214880,3363542,3020393,4293596779,4294955417,3994671
.long 3900115954,279505433,110126092,1723816713,1547952704,3592576747,4288879303,2047270596
.long 279505433,279505433,1723816713,1723816713,3592576747,3592576747,2047270596,2047270596
.long 4291598023,1163598,2028038,1665318,1723229,4293351766,2569011,3980599
.long 2568213443,596344473,1039370342,853476187,883155599,3467007480,1316619236,2040058690
.long 596344473,596344473,853476187,853476187,3467007480,3467007480,2040058690,2040058690
.long 4290944546,749577,4148469,4292354443,3009748,2647994,4294628876,4291933554
.long 2233306201,384158533,2126092136,2955879016,1542497137,1357098057,4121526901,2740173224
.long 384158533,384158533,2955879016,2955879016,1357098057,1357098057,2740173224,2740173224
.long 4293132770,4294242492,4293779411,507927,4293574137,2491325,1994046,4293490311
.long 3354771937,3923504936,3686175726,260312805,3580972713,1276805128,1021949428,3538011852
.long 3923504936,3923504936,260312805,260312805,1276805128,1276805128,3538011852,3538011852
.long 4292223885,527981,4293787683,586241,4292933489,4292592894,2105286,4293343942
.long 2888967985,270590488,3690415129,300448763,3252640339,3078085256,1078959975,3462997677
.long 270590488,270590488,300448763,300448763,3078085256,3078085256,3462997677,3462997677
.long 4292788331,4294148535,4293087418,2039144,4291495227,4040196,4293045302,4294508556
.long 3178246802,3875351933,3331529017,1045062172,2515530449,2070602178,3309944549,4059862850
.long 3875351933,3875351933,1045062172,1045062172,2070602178,2070602178,4059862850,4059862850
.long 4292748829,4293657035,613238,4293612404,2513018,4294877995,141835,2998219
.long 3158002010,3623457973,314284737,3600584567,1287922800,4249200495,72690498,1536588520
.long 3623457973,3623457973,3600584567,3600584567,4249200495,4249200495,1536588520,1536588520
.long 4294954879,1254190,2642980,3195676,4291128817,1239911,2296099,3747250
.long 4288603578,642772911,1354528380,1637785316,2327745167,635454918,1176751719,1920467227
.long 642772911,642772911,1637785316,1637785316,635454918,635454918,1920467227,1920467227
.long 4291786840,4294698840,4291355546,2387513,4293240208,2192938,4293194708,4290821032
.long 2664982236,4157383481,2443943877,1223601433,3409833957,1123881663,3386515188,2170005223
.long 4157383481,4157383481,1223601433,1223601433,1123881663,1123881663,2170005223,2170005223
.long 4292511919,4294716850,635956,4291416290,4291198348,2678278,4291556728,4293282143
.long 3036585534,4166613614,325927722,2475075203,2363379834,1372618620,2547049738,3431325663
.long 4166613614,4166613614,2475075203,2475075203,1372618620,1372618620,3431325663,3431325663
.long 4291207831,4291010352,1596822,4292987799,4292513151,1009365,822541,4294939484
.long 2368239876,2267031804,818371958,3280474237,3037216934,517299994,421552614,4280713634
.long 2267031804,2267031804,3280474237,3280474237,517299994,517299994,4280713634,4280713634
.long 4291250350,4291682381,4292670899,4291010551,4291001990,636927,87208,1182243
.long 2390030882,2611446954,3118062852,2267133792,2262746275,326425360,44694137,605900043
.long 2611446954,2611446954,2267133792,2267133792,326425360,326425360,605900043,605900043
.long 2772600,4294908148,4293187069,2660408,4293511406,4292307771,4293031876,1753
.long 1420958686,4264653921,3382600197,1363460238,3548823048,2931959596,3303063718,898413
.long 4264653921,4264653921,1363460238,1363460238,2931959596,2931959596,898413,898413
.long 1744507,1744507,4292730570,4292730570,4293045043,4293045043,4291148669,4291148669
.long 894060583,894060583,3148644265,3148644265,3309811812,3309811812,2337919326,2337919326
.long 4292613081,4292613081,1011223,1011223,4294639448,4294639448,348812,348812
.long 3088431102,3088431102,518252220,518252220,4126945056,4126945056,178766299,178766299
.long 4294508133,4294508133,4294314021,4294314021,2312838,2312838,4291499631,4291499631
.long 4059646062,4059646062,3960163579,3960163579,1185330464,1185330464,2517787501,2517787501
.long 4292188508,4292188508,2683270,2683270,4292191541,4292191541,1356448,1356448
.long 2870837258,2870837258,1375177022,1375177022,2872391672,2872391672,695180180,695180180
.long 3374250,3374250,2925816,2925816,4293740635,4293740635,3901472,3901472
.long 1729304568,1729304568,1499481951,1499481951,3666303009,3666303009,1999506068,1999506068
.long 621164,621164,3035980,3035980,2461387,2461387,4293649618,4293649618
.long 318346816,318346816,1555941048,1555941048,1261461890,1261461890,3619656758,3619656758
.long 4292605233,4292605233,4293667280,4293667280,4290784381,4290784381,3482206,3482206
.long 3084408998,3084408998,3628708540,3628708540,2151221570,2151221570,1784632064,1784632064
.long 4292712569,4292712569,4292576207,4292576207,1787943,1787943,4292388043,4292388043
.long 3139418744,3139418744,3069533161,3069533161,916321552,916321552,2973099031,2973099031
.long 3258457,3258457,4291717142,4291717142,235407,235407,1736313,1736313
.long 1669960606,1669960606,2629261981,2629261981,120646188,120646188,889861155,889861155
.long 4291770048,4291770048,1987814,1987814,4291478913,4291478913,4290800871,4290800871
.long 2656376329,2656376329,1018755525,1018755525,2507169517,2507169517,2159672702,2159672702
.long 4291632913,4291632913,2462444,2462444,169688,169688,4294401693,4294401693
.long 2586094583,2586094583,1262003603,1262003603,86965173,86965173,4005095517,4005095517
.long 4292005032,4292005032,1148858,1148858,482649,482649,1528066,1528066
.long 2776805729,2776805729,588790216,588790216,247357819,247357819,783134478,783134478
.long 4158088,4158088,4293857780,4293857780,4291983515,4291983515,2811291,2811291
.long 2131021878,2131021878,3726339872,3726339872,2765778258,2765778258,1440787840,1440787840
.long 4291151571,4291151571,1937570,1937570,2028118,2028118,2508980,2508980
.long 2339406602,2339406602,993005454,993005454,1039411342,1039411342,1285853323,1285853323
.long 4294693236,4294693236,4291845856,4291845856,4291744489,4291744489,4183372,4183372
.long 4154511429,4154511429,2695227961,2695227961,2643277330,2643277330,2143979939,2143979939
.long 3852015,3852015,4292331823,4292331823,1277625,1277625,3073009,3073009
.long 1974159335,1974159335,2944286257,2944286257,654783359,654783359,1574918427,1574918427
.long 1858416,1858416,1858416,1858416,3345963,3345963,3345963,3345963
.long 952438995,952438995,952438995,952438995,1714807468,1714807468,1714807468,1714807468
.long 2283733,2283733,2283733,2283733,2283733,2283733,2283733,2283733
.long 1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139
.long 1853806,1853806,1853806,1853806,2917338,2917338,2917338,2917338
.long 950076368,950076368,950076368,950076368,1495136972,1495136972,1495136972,1495136972
.long 2815639,2815639,2815639,2815639,2815639,2815639,2815639,2815639
.long 1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191
.long 3870317,3870317,3870317,3870317,556856,556856,556856,556856
.long 1983539117,1983539117,1983539117,1983539117,285388938,285388938,285388938,285388938
.long 4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198
.long 2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038
.long 3192354,3192354,3192354,3192354,4292069982,4292069982,4292069982,4292069982
.long 1636082790,1636082790,1636082790,1636082790,2810092632,2810092632,2810092632,2810092632
.long 4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668
.long 3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171
.long 4291017243,4291017243,4291017243,4291017243,4293250308,4293250308,4293250308,4293250308
.long 2270563444,2270563444,2270563444,2270563444,3415010212,3415010212,3415010212,3415010212
.long 1460718,1460718,1460718,1460718,1460718,1460718,1460718,1460718
.long 748618600,748618600,748618600,748618600,748618600,748618600,748618600,748618600
.long 4293031497,4293031497,4293031497,4293031497,3756790,3756790,3756790,3756790
.long 3302869481,3302869481,3302869481,3302869481,1925356481,1925356481,1925356481,1925356481
.long 2453983,2453983,2453983,2453983,2453983,2453983,2453983,2453983
.long 1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337
.long 4291392830,4291392830,4291392830,4291392830,4294149760,4294149760,4294149760,4294149760
.long 2463051943,2463051943,2463051943,2463051943,3875979746,3875979746,3875979746,3875979746
.long 1714295,1714295,1714295,1714295,1714295,1714295,1714295,1714295
.long 878576921,878576921,878576921,878576921,878576921,878576921,878576921,878576921
.long 1759347,1759347,1759347,1759347,3415069,3415069,3415069,3415069
.long 901666090,901666090,901666090,901666090,1750224323,1750224323,1750224323,1750224323
.long 4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420
.long 2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466
.long 2156050,2156050,2156050,2156050,3241972,3241972,3241972,3241972
.long 1104976547,1104976547,1104976547,1104976547,1661512036,1661512036,1661512036,1661512036
.long 4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360
.long 3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525
.long 4290948307,4290948307,4290948307,4290948307,2071829,2071829,2071829,2071829
.long 2235233715,2235233715,2235233715,2235233715,1061813248,1061813248,1061813248,1061813248
.long 676590,676590,676590,676590,676590,676590,676590,676590
.long 346752664,346752664,346752664,346752664,346752664,346752664,346752664,346752664
.long 4291460916,4291460916,4291460916,4291460916,1095468,1095468,1095468,1095468
.long 2497946047,2497946047,2497946047,2497946047,561427818,561427818,561427818,561427818
.long 4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171
.long 4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048
.long 928749,928749,928749,928749,394148,394148,394148,394148
.long 475984260,475984260,475984260,475984260,202001019,202001019,202001019,202001019
.long 4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854
.long 2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264
.long 1159875,1159875,1159875,1159875,3704823,3704823,3704823,3704823
.long 594436433,594436433,594436433,594436433,1898723372,1898723372,1898723372,1898723372
.long 4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681
.long 3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392
.long 2101410,2101410,2101410,2101410,4291856478,4291856478,4291856478,4291856478
.long 1076973524,1076973524,1076973524,1076973524,2700671741,2700671741,2700671741,2700671741
.long 2663378,2663378,2663378,2663378,2663378,2663378,2663378,2663378
.long 1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364
.long 4291380850,4291380850,4291380850,4291380850,2740543,2740543,2740543,2740543
.long 2456912187,2456912187,2456912187,2456912187,1404529459,1404529459,1404529459,1404529459
.long 4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243
.long 2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896
.long 3182878,3182878,3182878,3182878,3602218,3602218,3602218,3602218
.long 1631226336,1631226336,1631226336,1631226336,1846138265,1846138265,1846138265,1846138265
.long 4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947
.long 2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992
.long 4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119
.long 3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561
.long 557458,557458,557458,557458,557458,557458,557458,557458
.long 285697463,285697463,285697463,285697463,285697463,285697463,285697463,285697463
.long 4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866
.long 2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052
.long 4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057
.long 3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879
.long 3764867,3764867,3764867,3764867,3764867,3764867,3764867,3764867
.long 1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947
.long 4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618
.long 2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976
.long 2129892,2129892,2129892,2129892,2129892,2129892,2129892,2129892
.long 1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561
.long 2682288,2682288,2682288,2682288,2682288,2682288,2682288,2682288
.long 1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747
.long 4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570
.long 2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488
.long 3542485,3542485,3542485,3542485,3542485,3542485,3542485,3542485
.long 1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077
.long 4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613
.long 3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501
.long 4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802
.long 2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252
.long 3761513,3761513,3761513,3761513,3761513,3761513,3761513,3761513
.long 1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021
.long 3765607,3765607,3765607,3765607,3765607,3765607,3765607,3765607
.long 1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198
.long 294725,294725,294725,294725,294725,294725,294725,294725
.long 151046689,151046689,151046689,151046689,151046689,151046689,151046689,151046689
.long 16382,16382,16382,16382,16382,16382,16382,16382
.long 8395782,8395782,8395782,8395782,8395782,8395782,8395782,8395782
.p2align 6
TB_mb_inv_Sc:
.long 4294235862,1054478,4294185421,1900052,4291193565,4290992811,3531229,4294664291
.long 3920107058,540420426,3894256024,973777462,2360928545,2258042034,1809756372,4139677104
.long 540420426,540420426,973777462,973777462,2258042034,2258042034,4139677104,4139677104
.long 4294574589,2926054,4293250482,4291952876,4292774209,2358373,3123762,4292782212
.long 4093704791,1499603926,3415099387,2750075757,3171009271,1208667171,1600929361,3175110812
.long 1499603926,1499603926,2750075757,2750075757,1208667171,1208667171,3175110812,3175110812
.long 4293453144,140244,3430436,860144,4294413578,508145,4293863952,3105558
.long 3518963749,71875110,1758099917,440824168,4011186584,260424530,3729503024,1591599803
.long 71875110,71875110,440824168,440824168,260424530,260424530,1591599803,1591599803
.long 4294196855,545376,214880,3363542,3020393,4293596779,4294955417,3994671
.long 3900115954,279505433,110126092,1723816713,1547952704,3592576747,4288879303,2047270596
.long 279505433,279505433,1723816713,1723816713,3592576747,3592576747,2047270596,2047270596
.long 4291598023,1163598,2028038,1665318,1723229,4293351766,2569011,3980599
.long 2568213443,596344473,1039370342,853476187,883155599,3467007480,1316619236,2040058690
.long 596344473,596344473,853476187,853476187,3467007480,3467007480,2040058690,2040058690
.long 4290944546,749577,4148469,4292354443,3009748,2647994,4294628876,4291933554
.long 2233306201,384158533,2126092136,2955879016,1542497137,1357098057,4121526901,2740173224
.long 384158533,384158533,2955879016,2955879016,1357098057,1357098057,2740173224,2740173224
.long 4293132770,4294242492,4293779411,507927,4293574137,2491325,1994046,4293490311
.long 3354771937,3923504936,3686175726,260312805,3580972713,1276805128,1021949428,3538011852
.long 3923504936,3923504936,260312805,260312805,1276805128,1276805128,3538011852,3538011852
.long 4292223885,527981,4293787683,586241,4292933489,4292592894,2105286,4293343942
.long 2888967985,270590488,3690415129,300448763,3252640339,3078085256,1078959975,3462997677
.long 270590488,270590488,300448763,300448763,3078085256,3078085256,3462997677,3462997677
.long 4292788331,4294148535,4293087418,2039144,4291495227,4040196,4293045302,4294508556
.long 3178246802,3875351933,3331529017,1045062172,2515530449,2070602178,3309944549,4059862850
.long 3875351933,3875351933,1045062172,1045062172,2070602178,2070602178,4059862850,4059862850
.long 4292748829,4293657035,613238,4293612404,2513018,4294877995,141835,2998219
.long 3158002010,3623457973,314284737,3600584567,1287922800,4249200495,72690498,1536588520
.long 3623457973,3623457973,3600584567,3600584567,4249200495,4249200495,1536588520,1536588520
.long 4294954879,1254190,2642980,3195676,4291128817,1239911,2296099,3747250
.long 4288603578,642772911,1354528380,1637785316,2327745167,635454918,1176751719,1920467227
.long 642772911,642772911,1637785316,1637785316,635454918,635454918,1920467227,1920467227
.long 4291786840,4294698840,4291355546,2387513,4293240208,2192938,4293194708,4290821032
.long 2664982236,4157383481,2443943877,1223601433,3409833957,1123881663,3386515188,2170005223
.long 4157383481,4157383481,1223601433,1223601433,1123881663,1123881663,2170005223,2170005223
.long 4292511919,4294716850,635956,4291416290,4291198348,2678278,4291556728,4293282143
.long 3036585534,4166613614,325927722,2475075203,2363379834,1372618620,2547049738,3431325663
.long 4166613614,4166613614,2475075203,2475075203,1372618620,1372618620,3431325663,3431325663
.long 4291207831,4291010352,1596822,4292987799,4292513151,1009365,822541,4294939484
.long 2368239876,2267031804,818371958,3280474237,3037216934,517299994,421552614,4280713634
.long 2267031804,2267031804,3280474237,3280474237,517299994,517299994,4280713634,4280713634
.long 4291250350,4291682381,4292670899,4291010551,4291001990,636927,87208,1182243
.long 2390030882,2611446954,3118062852,2267133792,2262746275,326425360,44694137,605900043
.long 2611446954,2611446954,2267133792,2267133792,326425360,326425360,605900043,605900043
.long 2772600,4294908148,4293187069,2660408,4293511406,4292307771,4293031876,1753
.long 1420958686,4264653921,3382600197,1363460238,3548823048,2931959596,3303063718,898413
.long 4264653921,4264653921,1363460238,1363460238,2931959596,2931959596,898413,898413
.long 1744507,1744507,4292730570,4292730570,4293045043,4293045043,4291148669,4291148669
.long 894060583,894060583,3148644265,3148644265,3309811812,3309811812,2337919326,2337919326
.long 4292613081,4292613081,1011223,1011223,4294639448,4294639448,348812,348812
.long 3088431102,3088431102,518252220,518252220,4126945056,4126945056,178766299,178766299
.long 4294508133,4294508133,4294314021,4294314021,2312838,2312838,4291499631,4291499631
.long 4059646062,4059646062,3960163579,3960163579,1185330464,1185330464,2517787501,2517787501
.long 4292188508,4292188508,2683270,2683270,4292191541,4292191541,1356448,1356448
.long 2870837258,2870837258,1375177022,1375177022,2872391672,2872391672,695180180,695180180
.long 3374250,3374250,2925816,2925816,4293740635,4293740635,3901472,3901472
.long 1729304568,1729304568,1499481951,1499481951,3666303009,3666303009,1999506068,1999506068
.long 621164,621164,3035980,3035980,2461387,2461387,4293649618,4293649618
.long 318346816,318346816,1555941048,1555941048,1261461890,1261461890,3619656758,3619656758
.long 4292605233,4292605233,4293667280,4293667280,4290784381,4290784381,3482206,3482206
.long 3084408998,3084408998,3628708540,3628708540,2151221570,2151221570,1784632064,1784632064
.long 4292712569,4292712569,4292576207,4292576207,1787943,1787943,4292388043,4292388043
.long 3139418744,3139418744,3069533161,3069533161,916321552,916321552,2973099031,2973099031
.long 3258457,3258457,4291717142,4291717142,235407,235407,1736313,1736313
.long 1669960606,1669960606,2629261981,2629261981,120646188,120646188,889861155,889861155
.long 4291770048,4291770048,1987814,1987814,4291478913,4291478913,4290800871,4290800871
.long 2656376329,2656376329,1018755525,1018755525,2507169517,2507169517,2159672702,2159672702
.long 4291632913,4291632913,2462444,2462444,169688,169688,4294401693,4294401693
.long 2586094583,2586094583,1262003603,1262003603,86965173,86965173,4005095517,4005095517
.long 4292005032,4292005032,1148858,1148858,482649,482649,1528066,1528066
.long 2776805729,2776805729,588790216,588790216,247357819,247357819,783134478,783134478
.long 4158088,4158088,4293857780,4293857780,4291983515,4291983515,2811291,2811291
.long 2131021878,2131021878,3726339872,3726339872,2765778258,2765778258,1440787840,1440787840
.long 4291151571,4291151571,1937570,1937570,2028118,2028118,2508980,2508980
.long 2339406602,2339406602,993005454,993005454,1039411342,1039411342,1285853323,1285853323
.long 4294693236,4294693236,4291845856,4291845856,4291744489,4291744489,4183372,4183372
.long 4154511429,4154511429,2695227961,2695227961,2643277330,2643277330,2143979939,2143979939
.long 3852015,3852015,4292331823,4292331823,1277625,1277625,3073009,3073009
.long 1974159335,1974159335,2944286257,2944286257,654783359,654783359,1574918427,1574918427
.long 1858416,1858416,1858416,1858416,3345963,3345963,3345963,3345963
.long 952438995,952438995,952438995,952438995,1714807468,1714807468,1714807468,1714807468
.long 1853806,1853806,1853806,1853806,2917338,2917338,2917338,2917338
.long 950076368,950076368,950076368,950076368,1495136972,1495136972,1495136972,1495136972
.long 3870317,3870317,3870317,3870317,556856,556856,556856,556856
.long 1983539117,1983539117,1983539117,1983539117,285388938,285388938,285388938,285388938
.long 3192354,3192354,3192354,3192354,4292069982,4292069982,4292069982,4292069982
.long 1636082790,1636082790,1636082790,1636082790,2810092632,2810092632,2810092632,2810092632
.long 4291017243,4291017243,4291017243,4291017243,4293250308,4293250308,4293250308,4293250308
.long 2270563444,2270563444,2270563444,2270563444,3415010212,3415010212,3415010212,3415010212
.long 4293031497,4293031497,4293031497,4293031497,3756790,3756790,3756790,3756790
.long 3302869481,3302869481,3302869481,3302869481,1925356481,1925356481,1925356481,1925356481
.long 4291392830,4291392830,4291392830,4291392830,4294149760,4294149760,4294149760,4294149760
.long 2463051943,2463051943,2463051943,2463051943,3875979746,3875979746,3875979746,3875979746
.long 1759347,1759347,1759347,1759347,3415069,3415069,3415069,3415069
.long 901666090,901666090,901666090,901666090,1750224323,1750224323,1750224323,1750224323
.long 2156050,2156050,2156050,2156050,3241972,3241972,3241972,3241972
.long 1104976547,1104976547,1104976547,1104976547,1661512036,1661512036,1661512036,1661512036
.long 4290948307,4290948307,4290948307,4290948307,2071829,2071829,2071829,2071829
.long 2235233715,2235233715,2235233715,2235233715,1061813248,1061813248,1061813248,1061813248
.long 4291460916,4291460916,4291460916,4291460916,1095468,1095468,1095468,1095468
.long 2497946047,2497946047,2497946047,2497946047,561427818,561427818,561427818,561427818
.long 928749,928749,928749,928749,394148,394148,394148,394148
.long 475984260,475984260,475984260,475984260,202001019,202001019,202001019,202001019
.long 1159875,1159875,1159875,1159875,3704823,3704823,3704823,3704823
.long 594436433,594436433,594436433,594436433,1898723372,1898723372,1898723372,1898723372
.long 2101410,2101410,2101410,2101410,4291856478,4291856478,4291856478,4291856478
.long 1076973524,1076973524,1076973524,1076973524,2700671741,2700671741,2700671741,2700671741
.long 4291380850,4291380850,4291380850,4291380850,2740543,2740543,2740543,2740543
.long 2456912187,2456912187,2456912187,2456912187,1404529459,1404529459,1404529459,1404529459
.long 3182878,3182878,3182878,3182878,3602218,3602218,3602218,3602218
.long 1631226336,1631226336,1631226336,1631226336,1846138265,1846138265,1846138265,1846138265
.long 2283733,2283733,2283733,2283733,2283733,2283733,2283733,2283733
.long 1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139,1170414139
.long 2815639,2815639,2815639,2815639,2815639,2815639,2815639,2815639
.long 1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191,1443016191
.long 4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198,4291382198
.long 2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038,2457603038
.long 4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668,4294324668
.long 3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171,3965620171
.long 1460718,1460718,1460718,1460718,1460718,1460718,1460718,1460718
.long 748618600,748618600,748618600,748618600,748618600,748618600,748618600,748618600
.long 2453983,2453983,2453983,2453983,2453983,2453983,2453983,2453983
.long 1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337,1257667337
.long 1714295,1714295,1714295,1714295,1714295,1714295,1714295,1714295
.long 878576921,878576921,878576921,878576921,878576921,878576921,878576921,878576921
.long 4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420,4291739420
.long 2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466,2640679466
.long 4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360,4293631360
.long 3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525,3610299525
.long 676590,676590,676590,676590,676590,676590,676590,676590
.long 346752664,346752664,346752664,346752664,346752664,346752664,346752664,346752664
.long 4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171,4294533171
.long 4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048,4072478048
.long 4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854,4291442854
.long 2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264,2488689264
.long 4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681,4293292681
.long 3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392,3436726392
.long 2663378,2663378,2663378,2663378,2663378,2663378,2663378,2663378
.long 1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364,1364982364
.long 4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243,4290904243
.long 2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896,2212650896
.long 4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947,4291596947
.long 2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992,2567661992
.long 4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119,4293746119
.long 3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561,3669113561
.long 557458,557458,557458,557458,557458,557458,557458,557458
.long 285697463,285697463,285697463,285697463,285697463,285697463,285697463,285697463
.long 4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866,4291765866
.long 2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052,2654233052
.long 4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057,4293962057
.long 3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879,3779781879
.long 3764867,3764867,3764867,3764867,3764867,3764867,3764867,3764867
.long 1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947,1929495947
.long 4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618,4291821618
.long 2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976,2682805976
.long 2129892,2129892,2129892,2129892,2129892,2129892,2129892,2129892
.long 1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561,1091570561
.long 2682288,2682288,2682288,2682288,2682288,2682288,2682288,2682288
.long 1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747,1374673747
.long 4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570,4292083570
.long 2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488,2817056488
.long 3542485,3542485,3542485,3542485,3542485,3542485,3542485,3542485
.long 1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077,1815525077
.long 4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613,4294365613
.long 3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501,3986604501
.long 4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802,4291765802
.long 2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252,2654200252
.long 3761513,3761513,3761513,3761513,3761513,3761513,3761513,3761513
.long 1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021,1927777021
.long 3765607,3765607,3765607,3765607,3765607,3765607,3765607,3765607
.long 1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198,1929875198
.long 294725,294725,294725,294725,294725,294725,294725,294725
.long 151046689,151046689,151046689,151046689,151046689,151046689,151046689,151046689
.long 16382,16382,16382,16382,16382,16382,16382,16382
.long 8395782,8395782,8395782,8395782,8395782,8395782,8395782,8395782
.text
.globl mb_a4_old
.p2align 6
mb_a4_old:
	mov r10, rdi
	mov r11, rsi
	mov r9, rcx
	mov rdi, r8
	mov rsi, r8
	add rsi, 800
	mov rcx, r8
	add rcx, 2368
	mov r8, rdx
	mov rax, 1
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1600], ymm0
	mov rax, 32898
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1632], ymm0
	movabs rax, -9223372036854742902
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1664], ymm0
	movabs rax, -9223372034707259392
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1696], ymm0
	mov rax, 32907
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1728], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1760], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1792], ymm0
	movabs rax, -9223372036854743031
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1824], ymm0
	mov rax, 138
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1856], ymm0
	mov rax, 136
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1888], ymm0
	movabs rax, 2147516425
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1920], ymm0
	movabs rax, 2147483658
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1952], ymm0
	movabs rax, 2147516555
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1984], ymm0
	movabs rax, -9223372036854775669
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2016], ymm0
	movabs rax, -9223372036854742903
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2048], ymm0
	movabs rax, -9223372036854743037
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2080], ymm0
	movabs rax, -9223372036854743038
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2112], ymm0
	movabs rax, -9223372036854775680
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2144], ymm0
	mov rax, 32778
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2176], ymm0
	movabs rax, -9223372034707292150
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2208], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2240], ymm0
	movabs rax, -9223372036854742912
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2272], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2304], ymm0
	movabs rax, -9223372034707259384
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2336], ymm0
	vpxor ymm0, ymm0, ymm0
	mov rdx, rdi
	mov eax, 25
20:
	vmovdqu YMMWORD PTR [rdx], ymm0
	add rdx, 32
	sub rax, 1
	jne 20b
	vmovdqu YMMWORD PTR [r9], ymm0
	vmovdqu YMMWORD PTR [r9+32], ymm0
	vmovdqu YMMWORD PTR [r9+64], ymm0
	vmovdqu YMMWORD PTR [r9+96], ymm0
	vmovdqu YMMWORD PTR [r9+128], ymm0
	vmovdqu YMMWORD PTR [r9+160], ymm0
	mov edx, 0
	mov QWORD PTR [r9+192], rdx
	movabs rax, -9223372036854775808
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+512], ymm1
	mov QWORD PTR [rdi+512], rdx
	mov QWORD PTR [r9+128], rax
	mov rax, QWORD PTR [r10]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi], ymm1
	mov QWORD PTR [rdi], rdx
	mov QWORD PTR [r9], rax
	mov rax, QWORD PTR [r10+8]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+32], ymm1
	mov QWORD PTR [rdi+32], rdx
	mov QWORD PTR [r9+8], rax
	mov rax, QWORD PTR [r10+16]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+64], ymm1
	mov QWORD PTR [rdi+64], rdx
	mov QWORD PTR [r9+16], rax
	mov rax, QWORD PTR [r10+24]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+96], ymm1
	mov QWORD PTR [rdi+96], rdx
	mov QWORD PTR [r9+24], rax
	mov rax, QWORD PTR [r10+32]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+128], ymm1
	mov QWORD PTR [rdi+128], rdx
	mov QWORD PTR [r9+32], rax
	mov rax, QWORD PTR [r10+40]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+160], ymm1
	mov QWORD PTR [rdi+160], rdx
	mov QWORD PTR [r9+40], rax
	mov rax, QWORD PTR [r10+48]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+192], ymm1
	mov QWORD PTR [rdi+192], rdx
	mov QWORD PTR [r9+48], rax
	mov rax, QWORD PTR [r10+56]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+224], ymm1
	mov QWORD PTR [rdi+224], rdx
	mov QWORD PTR [r9+56], rax
	mov rax, QWORD PTR [r10+64]
	add rax, 2031616
	mov QWORD PTR [rdi+264], rax
	add rax, 1
	mov QWORD PTR [rdi+272], rax
	add rax, 1
	mov QWORD PTR [rdi+280], rax
	add rax, 1
	mov QWORD PTR [r9+64], rax
	mov r10d, 7
21:
	test r10d, 1
	jne 22f
	mov rax, r10
	add rax, rax
	add rax, rax
	add rax, rdi
	mov esi, 25
23:
	mov rdx, QWORD PTR [rax]
	mov rcx, QWORD PTR [r9]
	mov QWORD PTR [rax], rcx
	mov QWORD PTR [r9], rdx
	add rax, 32
	add r9, 8
	sub rsi, 1
	jne 23b
	sub r9, 200
	mov rsi, rdi
	add rsi, 800
	mov rcx, rdi
	add rcx, 2368
22:
	mov rdx, rdi
	mov eax, 17
24:
	vmovq xmm1, QWORD PTR [r11]
	vpxor ymm1, ymm1, YMMWORD PTR [rdx]
	vmovdqu YMMWORD PTR [rdx], ymm1
	add r11, 8
	add rdx, 32
	sub rax, 1
	jne 24b
	mov rdx, rdi
	add rdx, 1600
	vmovdqu ymm11, YMMWORD PTR [rdi]
	vpxor ymm11, ymm11, YMMWORD PTR [rdi+160]
	vpxor ymm11, ymm11, YMMWORD PTR [rdi+320]
	vpxor ymm11, ymm11, YMMWORD PTR [rdi+480]
	vpxor ymm11, ymm11, YMMWORD PTR [rdi+640]
	vmovdqu ymm12, YMMWORD PTR [rdi+32]
	vpxor ymm12, ymm12, YMMWORD PTR [rdi+192]
	vpxor ymm12, ymm12, YMMWORD PTR [rdi+352]
	vpxor ymm12, ymm12, YMMWORD PTR [rdi+512]
	vpxor ymm12, ymm12, YMMWORD PTR [rdi+672]
	vmovdqu ymm13, YMMWORD PTR [rdi+64]
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+224]
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+384]
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+544]
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+704]
	vmovdqu ymm14, YMMWORD PTR [rdi+96]
	vpxor ymm14, ymm14, YMMWORD PTR [rdi+256]
	vpxor ymm14, ymm14, YMMWORD PTR [rdi+416]
	vpxor ymm14, ymm14, YMMWORD PTR [rdi+576]
	vpxor ymm14, ymm14, YMMWORD PTR [rdi+736]
	vmovdqu ymm15, YMMWORD PTR [rdi+128]
	vpxor ymm15, ymm15, YMMWORD PTR [rdi+288]
	vpxor ymm15, ymm15, YMMWORD PTR [rdi+448]
	vpxor ymm15, ymm15, YMMWORD PTR [rdi+608]
	vpxor ymm15, ymm15, YMMWORD PTR [rdi+768]
25:
	vpsllq ymm10, ymm12, 1
	vpsrlq ymm5, ymm12, 63
	vpor ymm5, ymm5, ymm10
	vpxor ymm5, ymm5, ymm15
	vpsllq ymm10, ymm13, 1
	vpsrlq ymm6, ymm13, 63
	vpor ymm6, ymm6, ymm10
	vpxor ymm6, ymm6, ymm11
	vpsllq ymm10, ymm14, 1
	vpsrlq ymm7, ymm14, 63
	vpor ymm7, ymm7, ymm10
	vpxor ymm7, ymm7, ymm12
	vpsllq ymm10, ymm15, 1
	vpsrlq ymm8, ymm15, 63
	vpor ymm8, ymm8, ymm10
	vpxor ymm8, ymm8, ymm13
	vpsllq ymm10, ymm11, 1
	vpsrlq ymm9, ymm11, 63
	vpor ymm9, ymm9, ymm10
	vpxor ymm9, ymm9, ymm14
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpxor ymm0, ymm0, ymm5
	vmovdqu ymm1, YMMWORD PTR [rdi+192]
	vpxor ymm1, ymm1, ymm6
	vpsllq ymm10, ymm1, 44
	vpsrlq ymm1, ymm1, 20
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+384]
	vpxor ymm2, ymm2, ymm7
	vpsllq ymm10, ymm2, 43
	vpsrlq ymm2, ymm2, 21
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+576]
	vpxor ymm3, ymm3, ymm8
	vpsllq ymm10, ymm3, 21
	vpsrlq ymm3, ymm3, 43
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+768]
	vpxor ymm4, ymm4, ymm9
	vpsllq ymm10, ymm4, 14
	vpsrlq ymm4, ymm4, 50
	vpor ymm4, ymm4, ymm10
	vpandn ymm11, ymm1, ymm2
	vpxor ymm11, ymm11, ymm0
	vpxor ymm11, ymm11, YMMWORD PTR [rdx]
	vmovdqu YMMWORD PTR [rsi], ymm11
	vpandn ymm12, ymm2, ymm3
	vpxor ymm12, ymm12, ymm1
	vmovdqu YMMWORD PTR [rsi+32], ymm12
	vpandn ymm13, ymm3, ymm4
	vpxor ymm13, ymm13, ymm2
	vmovdqu YMMWORD PTR [rsi+64], ymm13
	vpandn ymm14, ymm4, ymm0
	vpxor ymm14, ymm14, ymm3
	vmovdqu YMMWORD PTR [rsi+96], ymm14
	vpandn ymm15, ymm0, ymm1
	vpxor ymm15, ymm15, ymm4
	vmovdqu YMMWORD PTR [rsi+128], ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+96]
	vpxor ymm0, ymm0, ymm8
	vpsllq ymm10, ymm0, 28
	vpsrlq ymm0, ymm0, 36
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+288]
	vpxor ymm1, ymm1, ymm9
	vpsllq ymm10, ymm1, 20
	vpsrlq ymm1, ymm1, 44
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+320]
	vpxor ymm2, ymm2, ymm5
	vpsllq ymm10, ymm2, 3
	vpsrlq ymm2, ymm2, 61
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+512]
	vpxor ymm3, ymm3, ymm6
	vpsllq ymm10, ymm3, 45
	vpsrlq ymm3, ymm3, 19
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+704]
	vpxor ymm4, ymm4, ymm7
	vpsllq ymm10, ymm4, 61
	vpsrlq ymm4, ymm4, 3
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+160], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+192], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+224], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+256], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+288], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpxor ymm0, ymm0, ymm6
	vpsllq ymm10, ymm0, 1
	vpsrlq ymm0, ymm0, 63
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+224]
	vpxor ymm1, ymm1, ymm7
	vpsllq ymm10, ymm1, 6
	vpsrlq ymm1, ymm1, 58
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+416]
	vpxor ymm2, ymm2, ymm8
	vpsllq ymm10, ymm2, 25
	vpsrlq ymm2, ymm2, 39
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+608]
	vpxor ymm3, ymm3, ymm9
	vpsllq ymm10, ymm3, 8
	vpsrlq ymm3, ymm3, 56
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+640]
	vpxor ymm4, ymm4, ymm5
	vpsllq ymm10, ymm4, 18
	vpsrlq ymm4, ymm4, 46
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+320], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+352], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+384], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+416], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+448], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+128]
	vpxor ymm0, ymm0, ymm9
	vpsllq ymm10, ymm0, 27
	vpsrlq ymm0, ymm0, 37
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+160]
	vpxor ymm1, ymm1, ymm5
	vpsllq ymm10, ymm1, 36
	vpsrlq ymm1, ymm1, 28
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+352]
	vpxor ymm2, ymm2, ymm6
	vpsllq ymm10, ymm2, 10
	vpsrlq ymm2, ymm2, 54
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+544]
	vpxor ymm3, ymm3, ymm7
	vpsllq ymm10, ymm3, 15
	vpsrlq ymm3, ymm3, 49
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+736]
	vpxor ymm4, ymm4, ymm8
	vpsllq ymm10, ymm4, 56
	vpsrlq ymm4, ymm4, 8
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+480], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+512], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+544], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+576], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+608], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+64]
	vpxor ymm0, ymm0, ymm7
	vpsllq ymm10, ymm0, 62
	vpsrlq ymm0, ymm0, 2
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+256]
	vpxor ymm1, ymm1, ymm8
	vpsllq ymm10, ymm1, 55
	vpsrlq ymm1, ymm1, 9
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+448]
	vpxor ymm2, ymm2, ymm9
	vpsllq ymm10, ymm2, 39
	vpsrlq ymm2, ymm2, 25
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+480]
	vpxor ymm3, ymm3, ymm5
	vpsllq ymm10, ymm3, 41
	vpsrlq ymm3, ymm3, 23
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+672]
	vpxor ymm4, ymm4, ymm6
	vpsllq ymm10, ymm4, 2
	vpsrlq ymm4, ymm4, 62
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+640], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+672], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+704], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+736], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+768], ymm10
	vpxor ymm15, ymm15, ymm10
	mov rax, rdi
	mov rdi, rsi
	mov rsi, rax
	add rdx, 32
	cmp rdx, rcx
	vpsllq ymm10, ymm12, 1
	vpsrlq ymm5, ymm12, 63
	vpor ymm5, ymm5, ymm10
	vpxor ymm5, ymm5, ymm15
	vpsllq ymm10, ymm13, 1
	vpsrlq ymm6, ymm13, 63
	vpor ymm6, ymm6, ymm10
	vpxor ymm6, ymm6, ymm11
	vpsllq ymm10, ymm14, 1
	vpsrlq ymm7, ymm14, 63
	vpor ymm7, ymm7, ymm10
	vpxor ymm7, ymm7, ymm12
	vpsllq ymm10, ymm15, 1
	vpsrlq ymm8, ymm15, 63
	vpor ymm8, ymm8, ymm10
	vpxor ymm8, ymm8, ymm13
	vpsllq ymm10, ymm11, 1
	vpsrlq ymm9, ymm11, 63
	vpor ymm9, ymm9, ymm10
	vpxor ymm9, ymm9, ymm14
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpxor ymm0, ymm0, ymm5
	vmovdqu ymm1, YMMWORD PTR [rdi+192]
	vpxor ymm1, ymm1, ymm6
	vpsllq ymm10, ymm1, 44
	vpsrlq ymm1, ymm1, 20
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+384]
	vpxor ymm2, ymm2, ymm7
	vpsllq ymm10, ymm2, 43
	vpsrlq ymm2, ymm2, 21
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+576]
	vpxor ymm3, ymm3, ymm8
	vpsllq ymm10, ymm3, 21
	vpsrlq ymm3, ymm3, 43
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+768]
	vpxor ymm4, ymm4, ymm9
	vpsllq ymm10, ymm4, 14
	vpsrlq ymm4, ymm4, 50
	vpor ymm4, ymm4, ymm10
	vpandn ymm11, ymm1, ymm2
	vpxor ymm11, ymm11, ymm0
	vpxor ymm11, ymm11, YMMWORD PTR [rdx]
	vmovdqu YMMWORD PTR [rsi], ymm11
	vpandn ymm12, ymm2, ymm3
	vpxor ymm12, ymm12, ymm1
	vmovdqu YMMWORD PTR [rsi+32], ymm12
	vpandn ymm13, ymm3, ymm4
	vpxor ymm13, ymm13, ymm2
	vmovdqu YMMWORD PTR [rsi+64], ymm13
	vpandn ymm14, ymm4, ymm0
	vpxor ymm14, ymm14, ymm3
	vmovdqu YMMWORD PTR [rsi+96], ymm14
	vpandn ymm15, ymm0, ymm1
	vpxor ymm15, ymm15, ymm4
	vmovdqu YMMWORD PTR [rsi+128], ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+96]
	vpxor ymm0, ymm0, ymm8
	vpsllq ymm10, ymm0, 28
	vpsrlq ymm0, ymm0, 36
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+288]
	vpxor ymm1, ymm1, ymm9
	vpsllq ymm10, ymm1, 20
	vpsrlq ymm1, ymm1, 44
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+320]
	vpxor ymm2, ymm2, ymm5
	vpsllq ymm10, ymm2, 3
	vpsrlq ymm2, ymm2, 61
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+512]
	vpxor ymm3, ymm3, ymm6
	vpsllq ymm10, ymm3, 45
	vpsrlq ymm3, ymm3, 19
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+704]
	vpxor ymm4, ymm4, ymm7
	vpsllq ymm10, ymm4, 61
	vpsrlq ymm4, ymm4, 3
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+160], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+192], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+224], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+256], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+288], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpxor ymm0, ymm0, ymm6
	vpsllq ymm10, ymm0, 1
	vpsrlq ymm0, ymm0, 63
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+224]
	vpxor ymm1, ymm1, ymm7
	vpsllq ymm10, ymm1, 6
	vpsrlq ymm1, ymm1, 58
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+416]
	vpxor ymm2, ymm2, ymm8
	vpsllq ymm10, ymm2, 25
	vpsrlq ymm2, ymm2, 39
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+608]
	vpxor ymm3, ymm3, ymm9
	vpsllq ymm10, ymm3, 8
	vpsrlq ymm3, ymm3, 56
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+640]
	vpxor ymm4, ymm4, ymm5
	vpsllq ymm10, ymm4, 18
	vpsrlq ymm4, ymm4, 46
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+320], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+352], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+384], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+416], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+448], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+128]
	vpxor ymm0, ymm0, ymm9
	vpsllq ymm10, ymm0, 27
	vpsrlq ymm0, ymm0, 37
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+160]
	vpxor ymm1, ymm1, ymm5
	vpsllq ymm10, ymm1, 36
	vpsrlq ymm1, ymm1, 28
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+352]
	vpxor ymm2, ymm2, ymm6
	vpsllq ymm10, ymm2, 10
	vpsrlq ymm2, ymm2, 54
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+544]
	vpxor ymm3, ymm3, ymm7
	vpsllq ymm10, ymm3, 15
	vpsrlq ymm3, ymm3, 49
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+736]
	vpxor ymm4, ymm4, ymm8
	vpsllq ymm10, ymm4, 56
	vpsrlq ymm4, ymm4, 8
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+480], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+512], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+544], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+576], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+608], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+64]
	vpxor ymm0, ymm0, ymm7
	vpsllq ymm10, ymm0, 62
	vpsrlq ymm0, ymm0, 2
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+256]
	vpxor ymm1, ymm1, ymm8
	vpsllq ymm10, ymm1, 55
	vpsrlq ymm1, ymm1, 9
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+448]
	vpxor ymm2, ymm2, ymm9
	vpsllq ymm10, ymm2, 39
	vpsrlq ymm2, ymm2, 25
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+480]
	vpxor ymm3, ymm3, ymm5
	vpsllq ymm10, ymm3, 41
	vpsrlq ymm3, ymm3, 23
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+672]
	vpxor ymm4, ymm4, ymm6
	vpsllq ymm10, ymm4, 2
	vpsrlq ymm4, ymm4, 62
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+640], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+672], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+704], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+736], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+768], ymm10
	vpxor ymm15, ymm15, ymm10
	mov rax, rdi
	mov rdi, rsi
	mov rsi, rax
	add rdx, 32
	cmp rdx, rcx
	jne 25b
	mov rdx, rdi
	mov eax, 4
26:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+64]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdx+32]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdx+32]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdx+96]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdx+96]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8], ymm4
	vmovdqu YMMWORD PTR [r8+1904], ymm2
	vmovdqu YMMWORD PTR [r8+952], ymm3
	vmovdqu YMMWORD PTR [r8+2856], ymm0
	add r8, 32
	add rdx, 128
	sub rax, 1
	jne 26b
	mov rax, QWORD PTR [rdi+512]
	mov QWORD PTR [r8], rax
	mov rax, QWORD PTR [rdi+520]
	mov QWORD PTR [r8+952], rax
	mov rax, QWORD PTR [rdi+528]
	mov QWORD PTR [r8+1904], rax
	mov rax, QWORD PTR [rdi+536]
	mov QWORD PTR [r8+2856], rax
	add r8, 8
	sub r10, 1
	jne 21b
	mov rdx, rdi
	mov eax, 25
27:
	mov r11, QWORD PTR [rdx]
	mov QWORD PTR [r9], r11
	add r9, 8
	add rdx, 32
	sub rax, 1
	jne 27b
	sub r8, 952
	mov rdx, r8
	mov eax, 13
28:
	vmovdqu ymm0, YMMWORD PTR [rdx+1904]
	vmovdqu YMMWORD PTR [rdx], ymm0
	add rdx, 32
	sub rax, 1
	jne 28b
	mov rdx, r8
	mov eax, 9
29:
	vmovdqu ymm0, YMMWORD PTR [rdx+1632]
	vmovdqu YMMWORD PTR [rdx+408], ymm0
	add rdx, 32
	sub rax, 1
	jne 29b
	mov rdx, r8
	mov eax, 5
210:
	vmovdqu ymm0, YMMWORD PTR [rdx+2832]
	vmovdqu YMMWORD PTR [rdx+2152], ymm0
	add rdx, 32
	sub rax, 1
	jne 210b
	vzeroupper
	ret
	.p2align 6

.globl mb_core
.p2align 6
mb_core:
	mov r10, rdi
	mov r11, rsi
	mov rsi, r9
	mov r9, rcx
	mov rdi, r8
	mov rcx, r8
	add rcx, 2368
	mov r8, rdx
	mov rax, 1
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1600], ymm0
	mov rax, 32898
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1632], ymm0
	movabs rax, -9223372036854742902
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1664], ymm0
	movabs rax, -9223372034707259392
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1696], ymm0
	mov rax, 32907
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1728], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1760], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1792], ymm0
	movabs rax, -9223372036854743031
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1824], ymm0
	mov rax, 138
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1856], ymm0
	mov rax, 136
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1888], ymm0
	movabs rax, 2147516425
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1920], ymm0
	movabs rax, 2147483658
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1952], ymm0
	movabs rax, 2147516555
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1984], ymm0
	movabs rax, -9223372036854775669
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2016], ymm0
	movabs rax, -9223372036854742903
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2048], ymm0
	movabs rax, -9223372036854743037
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2080], ymm0
	movabs rax, -9223372036854743038
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2112], ymm0
	movabs rax, -9223372036854775680
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2144], ymm0
	mov rax, 32778
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2176], ymm0
	movabs rax, -9223372034707292150
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2208], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2240], ymm0
	movabs rax, -9223372036854742912
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2272], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2304], ymm0
	movabs rax, -9223372034707259384
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2336], ymm0
	vpxor ymm0, ymm0, ymm0
	mov rdx, rdi
	mov eax, 25
20:
	vmovdqu YMMWORD PTR [rdx], ymm0
	add rdx, 32
	sub rax, 1
	jne 20b
	mov rdx, rcx
	mov eax, 50
21:
	vmovdqu YMMWORD PTR [rdx], ymm0
	add rdx, 32
	sub rax, 1
	jne 21b
	mov edx, 0
	movabs rax, -9223372036854775808
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+512], ymm1
	vmovdqu YMMWORD PTR [rcx+1024], ymm1
	vmovdqu YMMWORD PTR [rcx+1056], ymm1
	mov QWORD PTR [rdi+512], rdx
	mov rax, QWORD PTR [r10]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi], ymm1
	vmovdqu YMMWORD PTR [rcx], ymm1
	vmovdqu YMMWORD PTR [rcx+32], ymm1
	mov QWORD PTR [rdi], rdx
	mov rax, QWORD PTR [r10+8]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+32], ymm1
	vmovdqu YMMWORD PTR [rcx+64], ymm1
	vmovdqu YMMWORD PTR [rcx+96], ymm1
	mov QWORD PTR [rdi+32], rdx
	mov rax, QWORD PTR [r10+16]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+64], ymm1
	vmovdqu YMMWORD PTR [rcx+128], ymm1
	vmovdqu YMMWORD PTR [rcx+160], ymm1
	mov QWORD PTR [rdi+64], rdx
	mov rax, QWORD PTR [r10+24]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+96], ymm1
	vmovdqu YMMWORD PTR [rcx+192], ymm1
	vmovdqu YMMWORD PTR [rcx+224], ymm1
	mov QWORD PTR [rdi+96], rdx
	mov rax, QWORD PTR [r10+32]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+128], ymm1
	vmovdqu YMMWORD PTR [rcx+256], ymm1
	vmovdqu YMMWORD PTR [rcx+288], ymm1
	mov QWORD PTR [rdi+128], rdx
	mov rax, QWORD PTR [r10+40]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+160], ymm1
	vmovdqu YMMWORD PTR [rcx+320], ymm1
	vmovdqu YMMWORD PTR [rcx+352], ymm1
	mov QWORD PTR [rdi+160], rdx
	mov rax, QWORD PTR [r10+48]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+192], ymm1
	vmovdqu YMMWORD PTR [rcx+384], ymm1
	vmovdqu YMMWORD PTR [rcx+416], ymm1
	mov QWORD PTR [rdi+192], rdx
	mov rax, QWORD PTR [r10+56]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+224], ymm1
	vmovdqu YMMWORD PTR [rcx+448], ymm1
	vmovdqu YMMWORD PTR [rcx+480], ymm1
	mov QWORD PTR [rdi+224], rdx
	mov rax, QWORD PTR [r10+64]
	add rax, 2031616
	mov QWORD PTR [rdi+280], rax
	add rax, 1
	mov QWORD PTR [rdi+272], rax
	add rax, 1
	mov QWORD PTR [rdi+264], rax
	add rax, 1
	mov QWORD PTR [rcx+512], rax
	add rax, 1
	mov QWORD PTR [rcx+528], rax
	add rax, 1
	mov QWORD PTR [rcx+544], rax
	add rax, 1
	mov QWORD PTR [rcx+560], rax
	add rax, 1
	mov r10, rsi
	mov rsi, rdi
	add rsi, 800
22:
	mov rax, r10
	and rax, 7
	cmp rax, 1
	jne 23f
	jmp 24f
23:
	mov rdx, rdi
	mov eax, 17
25:
	vmovq xmm1, QWORD PTR [r11]
	vpxor ymm1, ymm1, YMMWORD PTR [rdx]
	vmovdqu YMMWORD PTR [rdx], ymm1
	add r11, 8
	add rdx, 32
	sub rax, 1
	jne 25b
24:
	test r10d, 1
	jne 26f
	jmp 27f
26:
	mov rax, r10
	and rax, 6
	add rax, rax
	add rax, rax
	add rax, rdi
	mov rdx, r10
	and rdx, 24
	add rdx, rdx
	add rcx, rdx
	mov esi, 25
28:
	vmovq xmm1, QWORD PTR [rax]
	mov rdx, QWORD PTR [rcx]
	mov QWORD PTR [rax], rdx
	vmovdqu XMMWORD PTR [rcx], xmm1
	add rax, 32
	add rcx, 64
	sub rsi, 1
	jne 28b
	mov rsi, rdi
	add rsi, 800
	mov rcx, rdi
	add rcx, 2368
27:
	mov rdx, rdi
	add rdx, 1600
	vmovdqu ymm11, YMMWORD PTR [rdi]
	vpxor ymm11, ymm11, YMMWORD PTR [rdi+160]
	vpxor ymm11, ymm11, YMMWORD PTR [rdi+320]
	vpxor ymm11, ymm11, YMMWORD PTR [rdi+480]
	vpxor ymm11, ymm11, YMMWORD PTR [rdi+640]
	vmovdqu ymm12, YMMWORD PTR [rdi+32]
	vpxor ymm12, ymm12, YMMWORD PTR [rdi+192]
	vpxor ymm12, ymm12, YMMWORD PTR [rdi+352]
	vpxor ymm12, ymm12, YMMWORD PTR [rdi+512]
	vpxor ymm12, ymm12, YMMWORD PTR [rdi+672]
	vmovdqu ymm13, YMMWORD PTR [rdi+64]
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+224]
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+384]
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+544]
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+704]
	vmovdqu ymm14, YMMWORD PTR [rdi+96]
	vpxor ymm14, ymm14, YMMWORD PTR [rdi+256]
	vpxor ymm14, ymm14, YMMWORD PTR [rdi+416]
	vpxor ymm14, ymm14, YMMWORD PTR [rdi+576]
	vpxor ymm14, ymm14, YMMWORD PTR [rdi+736]
	vmovdqu ymm15, YMMWORD PTR [rdi+128]
	vpxor ymm15, ymm15, YMMWORD PTR [rdi+288]
	vpxor ymm15, ymm15, YMMWORD PTR [rdi+448]
	vpxor ymm15, ymm15, YMMWORD PTR [rdi+608]
	vpxor ymm15, ymm15, YMMWORD PTR [rdi+768]
29:
	vpsllq ymm10, ymm12, 1
	vpsrlq ymm5, ymm12, 63
	vpor ymm5, ymm5, ymm10
	vpxor ymm5, ymm5, ymm15
	vpsllq ymm10, ymm13, 1
	vpsrlq ymm6, ymm13, 63
	vpor ymm6, ymm6, ymm10
	vpxor ymm6, ymm6, ymm11
	vpsllq ymm10, ymm14, 1
	vpsrlq ymm7, ymm14, 63
	vpor ymm7, ymm7, ymm10
	vpxor ymm7, ymm7, ymm12
	vpsllq ymm10, ymm15, 1
	vpsrlq ymm8, ymm15, 63
	vpor ymm8, ymm8, ymm10
	vpxor ymm8, ymm8, ymm13
	vpsllq ymm10, ymm11, 1
	vpsrlq ymm9, ymm11, 63
	vpor ymm9, ymm9, ymm10
	vpxor ymm9, ymm9, ymm14
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpxor ymm0, ymm0, ymm5
	vmovdqu ymm1, YMMWORD PTR [rdi+192]
	vpxor ymm1, ymm1, ymm6
	vpsllq ymm10, ymm1, 44
	vpsrlq ymm1, ymm1, 20
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+384]
	vpxor ymm2, ymm2, ymm7
	vpsllq ymm10, ymm2, 43
	vpsrlq ymm2, ymm2, 21
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+576]
	vpxor ymm3, ymm3, ymm8
	vpsllq ymm10, ymm3, 21
	vpsrlq ymm3, ymm3, 43
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+768]
	vpxor ymm4, ymm4, ymm9
	vpsllq ymm10, ymm4, 14
	vpsrlq ymm4, ymm4, 50
	vpor ymm4, ymm4, ymm10
	vpandn ymm11, ymm1, ymm2
	vpxor ymm11, ymm11, ymm0
	vpxor ymm11, ymm11, YMMWORD PTR [rdx]
	vmovdqu YMMWORD PTR [rsi], ymm11
	vpandn ymm12, ymm2, ymm3
	vpxor ymm12, ymm12, ymm1
	vmovdqu YMMWORD PTR [rsi+32], ymm12
	vpandn ymm13, ymm3, ymm4
	vpxor ymm13, ymm13, ymm2
	vmovdqu YMMWORD PTR [rsi+64], ymm13
	vpandn ymm14, ymm4, ymm0
	vpxor ymm14, ymm14, ymm3
	vmovdqu YMMWORD PTR [rsi+96], ymm14
	vpandn ymm15, ymm0, ymm1
	vpxor ymm15, ymm15, ymm4
	vmovdqu YMMWORD PTR [rsi+128], ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+96]
	vpxor ymm0, ymm0, ymm8
	vpsllq ymm10, ymm0, 28
	vpsrlq ymm0, ymm0, 36
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+288]
	vpxor ymm1, ymm1, ymm9
	vpsllq ymm10, ymm1, 20
	vpsrlq ymm1, ymm1, 44
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+320]
	vpxor ymm2, ymm2, ymm5
	vpsllq ymm10, ymm2, 3
	vpsrlq ymm2, ymm2, 61
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+512]
	vpxor ymm3, ymm3, ymm6
	vpsllq ymm10, ymm3, 45
	vpsrlq ymm3, ymm3, 19
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+704]
	vpxor ymm4, ymm4, ymm7
	vpsllq ymm10, ymm4, 61
	vpsrlq ymm4, ymm4, 3
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+160], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+192], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+224], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+256], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+288], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpxor ymm0, ymm0, ymm6
	vpsllq ymm10, ymm0, 1
	vpsrlq ymm0, ymm0, 63
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+224]
	vpxor ymm1, ymm1, ymm7
	vpsllq ymm10, ymm1, 6
	vpsrlq ymm1, ymm1, 58
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+416]
	vpxor ymm2, ymm2, ymm8
	vpsllq ymm10, ymm2, 25
	vpsrlq ymm2, ymm2, 39
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+608]
	vpxor ymm3, ymm3, ymm9
	vpsllq ymm10, ymm3, 8
	vpsrlq ymm3, ymm3, 56
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+640]
	vpxor ymm4, ymm4, ymm5
	vpsllq ymm10, ymm4, 18
	vpsrlq ymm4, ymm4, 46
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+320], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+352], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+384], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+416], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+448], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+128]
	vpxor ymm0, ymm0, ymm9
	vpsllq ymm10, ymm0, 27
	vpsrlq ymm0, ymm0, 37
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+160]
	vpxor ymm1, ymm1, ymm5
	vpsllq ymm10, ymm1, 36
	vpsrlq ymm1, ymm1, 28
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+352]
	vpxor ymm2, ymm2, ymm6
	vpsllq ymm10, ymm2, 10
	vpsrlq ymm2, ymm2, 54
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+544]
	vpxor ymm3, ymm3, ymm7
	vpsllq ymm10, ymm3, 15
	vpsrlq ymm3, ymm3, 49
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+736]
	vpxor ymm4, ymm4, ymm8
	vpsllq ymm10, ymm4, 56
	vpsrlq ymm4, ymm4, 8
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+480], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+512], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+544], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+576], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+608], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+64]
	vpxor ymm0, ymm0, ymm7
	vpsllq ymm10, ymm0, 62
	vpsrlq ymm0, ymm0, 2
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+256]
	vpxor ymm1, ymm1, ymm8
	vpsllq ymm10, ymm1, 55
	vpsrlq ymm1, ymm1, 9
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+448]
	vpxor ymm2, ymm2, ymm9
	vpsllq ymm10, ymm2, 39
	vpsrlq ymm2, ymm2, 25
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+480]
	vpxor ymm3, ymm3, ymm5
	vpsllq ymm10, ymm3, 41
	vpsrlq ymm3, ymm3, 23
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+672]
	vpxor ymm4, ymm4, ymm6
	vpsllq ymm10, ymm4, 2
	vpsrlq ymm4, ymm4, 62
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+640], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+672], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+704], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+736], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+768], ymm10
	vpxor ymm15, ymm15, ymm10
	mov rax, rdi
	mov rdi, rsi
	mov rsi, rax
	add rdx, 32
	cmp rdx, rcx
	vpsllq ymm10, ymm12, 1
	vpsrlq ymm5, ymm12, 63
	vpor ymm5, ymm5, ymm10
	vpxor ymm5, ymm5, ymm15
	vpsllq ymm10, ymm13, 1
	vpsrlq ymm6, ymm13, 63
	vpor ymm6, ymm6, ymm10
	vpxor ymm6, ymm6, ymm11
	vpsllq ymm10, ymm14, 1
	vpsrlq ymm7, ymm14, 63
	vpor ymm7, ymm7, ymm10
	vpxor ymm7, ymm7, ymm12
	vpsllq ymm10, ymm15, 1
	vpsrlq ymm8, ymm15, 63
	vpor ymm8, ymm8, ymm10
	vpxor ymm8, ymm8, ymm13
	vpsllq ymm10, ymm11, 1
	vpsrlq ymm9, ymm11, 63
	vpor ymm9, ymm9, ymm10
	vpxor ymm9, ymm9, ymm14
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpxor ymm0, ymm0, ymm5
	vmovdqu ymm1, YMMWORD PTR [rdi+192]
	vpxor ymm1, ymm1, ymm6
	vpsllq ymm10, ymm1, 44
	vpsrlq ymm1, ymm1, 20
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+384]
	vpxor ymm2, ymm2, ymm7
	vpsllq ymm10, ymm2, 43
	vpsrlq ymm2, ymm2, 21
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+576]
	vpxor ymm3, ymm3, ymm8
	vpsllq ymm10, ymm3, 21
	vpsrlq ymm3, ymm3, 43
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+768]
	vpxor ymm4, ymm4, ymm9
	vpsllq ymm10, ymm4, 14
	vpsrlq ymm4, ymm4, 50
	vpor ymm4, ymm4, ymm10
	vpandn ymm11, ymm1, ymm2
	vpxor ymm11, ymm11, ymm0
	vpxor ymm11, ymm11, YMMWORD PTR [rdx]
	vmovdqu YMMWORD PTR [rsi], ymm11
	vpandn ymm12, ymm2, ymm3
	vpxor ymm12, ymm12, ymm1
	vmovdqu YMMWORD PTR [rsi+32], ymm12
	vpandn ymm13, ymm3, ymm4
	vpxor ymm13, ymm13, ymm2
	vmovdqu YMMWORD PTR [rsi+64], ymm13
	vpandn ymm14, ymm4, ymm0
	vpxor ymm14, ymm14, ymm3
	vmovdqu YMMWORD PTR [rsi+96], ymm14
	vpandn ymm15, ymm0, ymm1
	vpxor ymm15, ymm15, ymm4
	vmovdqu YMMWORD PTR [rsi+128], ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+96]
	vpxor ymm0, ymm0, ymm8
	vpsllq ymm10, ymm0, 28
	vpsrlq ymm0, ymm0, 36
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+288]
	vpxor ymm1, ymm1, ymm9
	vpsllq ymm10, ymm1, 20
	vpsrlq ymm1, ymm1, 44
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+320]
	vpxor ymm2, ymm2, ymm5
	vpsllq ymm10, ymm2, 3
	vpsrlq ymm2, ymm2, 61
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+512]
	vpxor ymm3, ymm3, ymm6
	vpsllq ymm10, ymm3, 45
	vpsrlq ymm3, ymm3, 19
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+704]
	vpxor ymm4, ymm4, ymm7
	vpsllq ymm10, ymm4, 61
	vpsrlq ymm4, ymm4, 3
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+160], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+192], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+224], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+256], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+288], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpxor ymm0, ymm0, ymm6
	vpsllq ymm10, ymm0, 1
	vpsrlq ymm0, ymm0, 63
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+224]
	vpxor ymm1, ymm1, ymm7
	vpsllq ymm10, ymm1, 6
	vpsrlq ymm1, ymm1, 58
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+416]
	vpxor ymm2, ymm2, ymm8
	vpsllq ymm10, ymm2, 25
	vpsrlq ymm2, ymm2, 39
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+608]
	vpxor ymm3, ymm3, ymm9
	vpsllq ymm10, ymm3, 8
	vpsrlq ymm3, ymm3, 56
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+640]
	vpxor ymm4, ymm4, ymm5
	vpsllq ymm10, ymm4, 18
	vpsrlq ymm4, ymm4, 46
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+320], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+352], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+384], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+416], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+448], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+128]
	vpxor ymm0, ymm0, ymm9
	vpsllq ymm10, ymm0, 27
	vpsrlq ymm0, ymm0, 37
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+160]
	vpxor ymm1, ymm1, ymm5
	vpsllq ymm10, ymm1, 36
	vpsrlq ymm1, ymm1, 28
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+352]
	vpxor ymm2, ymm2, ymm6
	vpsllq ymm10, ymm2, 10
	vpsrlq ymm2, ymm2, 54
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+544]
	vpxor ymm3, ymm3, ymm7
	vpsllq ymm10, ymm3, 15
	vpsrlq ymm3, ymm3, 49
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+736]
	vpxor ymm4, ymm4, ymm8
	vpsllq ymm10, ymm4, 56
	vpsrlq ymm4, ymm4, 8
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+480], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+512], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+544], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+576], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+608], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+64]
	vpxor ymm0, ymm0, ymm7
	vpsllq ymm10, ymm0, 62
	vpsrlq ymm0, ymm0, 2
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+256]
	vpxor ymm1, ymm1, ymm8
	vpsllq ymm10, ymm1, 55
	vpsrlq ymm1, ymm1, 9
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+448]
	vpxor ymm2, ymm2, ymm9
	vpsllq ymm10, ymm2, 39
	vpsrlq ymm2, ymm2, 25
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+480]
	vpxor ymm3, ymm3, ymm5
	vpsllq ymm10, ymm3, 41
	vpsrlq ymm3, ymm3, 23
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+672]
	vpxor ymm4, ymm4, ymm6
	vpsllq ymm10, ymm4, 2
	vpsrlq ymm4, ymm4, 62
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+640], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+672], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+704], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+736], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+768], ymm10
	vpxor ymm15, ymm15, ymm10
	mov rax, rdi
	mov rdi, rsi
	mov rsi, rax
	add rdx, 32
	cmp rdx, rcx
	jne 29b
	mov rdx, rdi
	mov eax, 4
210:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+64]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdx+32]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdx+32]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdx+96]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdx+96]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8], ymm4
	vmovdqu YMMWORD PTR [r8+2992], ymm2
	vmovdqu YMMWORD PTR [r8+1496], ymm3
	vmovdqu YMMWORD PTR [r8+4488], ymm0
	add r8, 32
	add rdx, 128
	sub rax, 1
	jne 210b
	mov rax, QWORD PTR [rdi+512]
	mov QWORD PTR [r8], rax
	mov rax, QWORD PTR [rdi+520]
	mov QWORD PTR [r8+1496], rax
	mov rax, QWORD PTR [rdi+528]
	mov QWORD PTR [r8+2992], rax
	mov rax, QWORD PTR [rdi+536]
	mov QWORD PTR [r8+4488], rax
	add r8, 8
	shr r10, 5
	cmp r10, 1
	jne 22b
	ret
	.p2align 6

.globl mb_core2
.p2align 6
mb_core2:
	mov r10, rdi
	mov r11, rsi
	mov rsi, r9
	mov r9, rcx
	mov rdi, r8
	mov rcx, r8
	add rcx, 2368
	mov r8, rdx
	mov rax, 1
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1600], ymm0
	mov rax, 32898
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1632], ymm0
	movabs rax, -9223372036854742902
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1664], ymm0
	movabs rax, -9223372034707259392
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1696], ymm0
	mov rax, 32907
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1728], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1760], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1792], ymm0
	movabs rax, -9223372036854743031
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1824], ymm0
	mov rax, 138
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1856], ymm0
	mov rax, 136
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1888], ymm0
	movabs rax, 2147516425
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1920], ymm0
	movabs rax, 2147483658
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1952], ymm0
	movabs rax, 2147516555
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1984], ymm0
	movabs rax, -9223372036854775669
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2016], ymm0
	movabs rax, -9223372036854742903
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2048], ymm0
	movabs rax, -9223372036854743037
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2080], ymm0
	movabs rax, -9223372036854743038
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2112], ymm0
	movabs rax, -9223372036854775680
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2144], ymm0
	mov rax, 32778
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2176], ymm0
	movabs rax, -9223372034707292150
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2208], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2240], ymm0
	movabs rax, -9223372036854742912
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2272], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2304], ymm0
	movabs rax, -9223372034707259384
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2336], ymm0
	vpxor ymm0, ymm0, ymm0
	mov rdx, rdi
	mov eax, 25
20:
	vmovdqu YMMWORD PTR [rdx], ymm0
	add rdx, 32
	sub rax, 1
	jne 20b
	mov rdx, rcx
	mov eax, 50
21:
	vmovdqu YMMWORD PTR [rdx], ymm0
	add rdx, 32
	sub rax, 1
	jne 21b
	mov edx, 0
	movabs rax, -9223372036854775808
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+512], ymm1
	vmovdqu YMMWORD PTR [rcx+1024], ymm1
	vmovdqu YMMWORD PTR [rcx+1056], ymm1
	mov QWORD PTR [rdi+512], rdx
	mov rax, QWORD PTR [r10]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi], ymm1
	vmovdqu YMMWORD PTR [rcx], ymm1
	vmovdqu YMMWORD PTR [rcx+32], ymm1
	mov QWORD PTR [rdi], rdx
	mov rax, QWORD PTR [r10+8]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+32], ymm1
	vmovdqu YMMWORD PTR [rcx+64], ymm1
	vmovdqu YMMWORD PTR [rcx+96], ymm1
	mov QWORD PTR [rdi+32], rdx
	mov rax, QWORD PTR [r10+16]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+64], ymm1
	vmovdqu YMMWORD PTR [rcx+128], ymm1
	vmovdqu YMMWORD PTR [rcx+160], ymm1
	mov QWORD PTR [rdi+64], rdx
	mov rax, QWORD PTR [r10+24]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+96], ymm1
	vmovdqu YMMWORD PTR [rcx+192], ymm1
	vmovdqu YMMWORD PTR [rcx+224], ymm1
	mov QWORD PTR [rdi+96], rdx
	mov rax, QWORD PTR [r10+32]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+128], ymm1
	vmovdqu YMMWORD PTR [rcx+256], ymm1
	vmovdqu YMMWORD PTR [rcx+288], ymm1
	mov QWORD PTR [rdi+128], rdx
	mov rax, QWORD PTR [r10+40]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+160], ymm1
	vmovdqu YMMWORD PTR [rcx+320], ymm1
	vmovdqu YMMWORD PTR [rcx+352], ymm1
	mov QWORD PTR [rdi+160], rdx
	mov rax, QWORD PTR [r10+48]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+192], ymm1
	vmovdqu YMMWORD PTR [rcx+384], ymm1
	vmovdqu YMMWORD PTR [rcx+416], ymm1
	mov QWORD PTR [rdi+192], rdx
	mov rax, QWORD PTR [r10+56]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+224], ymm1
	vmovdqu YMMWORD PTR [rcx+448], ymm1
	vmovdqu YMMWORD PTR [rcx+480], ymm1
	mov QWORD PTR [rdi+224], rdx
	mov rax, QWORD PTR [r10+64]
	add rax, 2031616
	mov QWORD PTR [rdi+280], rax
	add rax, 1
	mov QWORD PTR [rdi+272], rax
	add rax, 1
	mov QWORD PTR [rdi+264], rax
	add rax, 1
	mov QWORD PTR [rcx+512], rax
	add rax, 1
	mov QWORD PTR [rcx+528], rax
	add rax, 1
	mov QWORD PTR [rcx+544], rax
	add rax, 1
	mov QWORD PTR [rcx+560], rax
	add rax, 1
	mov r10, rsi
	mov rsi, rdi
	add rsi, 800
22:
	test r10d, 1
	jne 26f
	jmp 27f
26:
	mov rax, r10
	and rax, 6
	add rax, rax
	add rax, rax
	add rax, rdi
	mov rdx, r10
	and rdx, 24
	add rdx, rdx
	add rcx, rdx
	mov esi, 25
28:
	vmovq xmm1, QWORD PTR [rax]
	mov rdx, QWORD PTR [rcx]
	mov QWORD PTR [rax], rdx
	vmovdqu XMMWORD PTR [rcx], xmm1
	add rax, 32
	add rcx, 64
	sub rsi, 1
	jne 28b
	mov rsi, rdi
	add rsi, 800
	mov rcx, rdi
	add rcx, 2368
27:
	mov rax, r10
	and rax, 7
	cmp rax, 1
	jne 23f
	jmp 24f
23:
	mov rdx, rdi
	mov eax, 17
25:
	vmovq xmm1, QWORD PTR [r11]
	vpxor ymm1, ymm1, YMMWORD PTR [rdx]
	vmovdqu YMMWORD PTR [rdx], ymm1
	add r11, 8
	add rdx, 32
	sub rax, 1
	jne 25b
24:
	mov rdx, rdi
	add rdx, 1600
	vmovdqu ymm11, YMMWORD PTR [rdi]
	vpxor ymm11, ymm11, YMMWORD PTR [rdi+160]
	vpxor ymm11, ymm11, YMMWORD PTR [rdi+320]
	vpxor ymm11, ymm11, YMMWORD PTR [rdi+480]
	vpxor ymm11, ymm11, YMMWORD PTR [rdi+640]
	vmovdqu ymm12, YMMWORD PTR [rdi+32]
	vpxor ymm12, ymm12, YMMWORD PTR [rdi+192]
	vpxor ymm12, ymm12, YMMWORD PTR [rdi+352]
	vpxor ymm12, ymm12, YMMWORD PTR [rdi+512]
	vpxor ymm12, ymm12, YMMWORD PTR [rdi+672]
	vmovdqu ymm13, YMMWORD PTR [rdi+64]
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+224]
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+384]
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+544]
	vpxor ymm13, ymm13, YMMWORD PTR [rdi+704]
	vmovdqu ymm14, YMMWORD PTR [rdi+96]
	vpxor ymm14, ymm14, YMMWORD PTR [rdi+256]
	vpxor ymm14, ymm14, YMMWORD PTR [rdi+416]
	vpxor ymm14, ymm14, YMMWORD PTR [rdi+576]
	vpxor ymm14, ymm14, YMMWORD PTR [rdi+736]
	vmovdqu ymm15, YMMWORD PTR [rdi+128]
	vpxor ymm15, ymm15, YMMWORD PTR [rdi+288]
	vpxor ymm15, ymm15, YMMWORD PTR [rdi+448]
	vpxor ymm15, ymm15, YMMWORD PTR [rdi+608]
	vpxor ymm15, ymm15, YMMWORD PTR [rdi+768]
29:
	vpsllq ymm10, ymm12, 1
	vpsrlq ymm5, ymm12, 63
	vpor ymm5, ymm5, ymm10
	vpxor ymm5, ymm5, ymm15
	vpsllq ymm10, ymm13, 1
	vpsrlq ymm6, ymm13, 63
	vpor ymm6, ymm6, ymm10
	vpxor ymm6, ymm6, ymm11
	vpsllq ymm10, ymm14, 1
	vpsrlq ymm7, ymm14, 63
	vpor ymm7, ymm7, ymm10
	vpxor ymm7, ymm7, ymm12
	vpsllq ymm10, ymm15, 1
	vpsrlq ymm8, ymm15, 63
	vpor ymm8, ymm8, ymm10
	vpxor ymm8, ymm8, ymm13
	vpsllq ymm10, ymm11, 1
	vpsrlq ymm9, ymm11, 63
	vpor ymm9, ymm9, ymm10
	vpxor ymm9, ymm9, ymm14
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpxor ymm0, ymm0, ymm5
	vmovdqu ymm1, YMMWORD PTR [rdi+192]
	vpxor ymm1, ymm1, ymm6
	vpsllq ymm10, ymm1, 44
	vpsrlq ymm1, ymm1, 20
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+384]
	vpxor ymm2, ymm2, ymm7
	vpsllq ymm10, ymm2, 43
	vpsrlq ymm2, ymm2, 21
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+576]
	vpxor ymm3, ymm3, ymm8
	vpsllq ymm10, ymm3, 21
	vpsrlq ymm3, ymm3, 43
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+768]
	vpxor ymm4, ymm4, ymm9
	vpsllq ymm10, ymm4, 14
	vpsrlq ymm4, ymm4, 50
	vpor ymm4, ymm4, ymm10
	vpandn ymm11, ymm1, ymm2
	vpxor ymm11, ymm11, ymm0
	vpxor ymm11, ymm11, YMMWORD PTR [rdx]
	vmovdqu YMMWORD PTR [rsi], ymm11
	vpandn ymm12, ymm2, ymm3
	vpxor ymm12, ymm12, ymm1
	vmovdqu YMMWORD PTR [rsi+32], ymm12
	vpandn ymm13, ymm3, ymm4
	vpxor ymm13, ymm13, ymm2
	vmovdqu YMMWORD PTR [rsi+64], ymm13
	vpandn ymm14, ymm4, ymm0
	vpxor ymm14, ymm14, ymm3
	vmovdqu YMMWORD PTR [rsi+96], ymm14
	vpandn ymm15, ymm0, ymm1
	vpxor ymm15, ymm15, ymm4
	vmovdqu YMMWORD PTR [rsi+128], ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+96]
	vpxor ymm0, ymm0, ymm8
	vpsllq ymm10, ymm0, 28
	vpsrlq ymm0, ymm0, 36
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+288]
	vpxor ymm1, ymm1, ymm9
	vpsllq ymm10, ymm1, 20
	vpsrlq ymm1, ymm1, 44
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+320]
	vpxor ymm2, ymm2, ymm5
	vpsllq ymm10, ymm2, 3
	vpsrlq ymm2, ymm2, 61
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+512]
	vpxor ymm3, ymm3, ymm6
	vpsllq ymm10, ymm3, 45
	vpsrlq ymm3, ymm3, 19
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+704]
	vpxor ymm4, ymm4, ymm7
	vpsllq ymm10, ymm4, 61
	vpsrlq ymm4, ymm4, 3
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+160], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+192], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+224], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+256], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+288], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpxor ymm0, ymm0, ymm6
	vpsllq ymm10, ymm0, 1
	vpsrlq ymm0, ymm0, 63
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+224]
	vpxor ymm1, ymm1, ymm7
	vpsllq ymm10, ymm1, 6
	vpsrlq ymm1, ymm1, 58
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+416]
	vpxor ymm2, ymm2, ymm8
	vpsllq ymm10, ymm2, 25
	vpsrlq ymm2, ymm2, 39
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+608]
	vpxor ymm3, ymm3, ymm9
	vpsllq ymm10, ymm3, 8
	vpsrlq ymm3, ymm3, 56
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+640]
	vpxor ymm4, ymm4, ymm5
	vpsllq ymm10, ymm4, 18
	vpsrlq ymm4, ymm4, 46
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+320], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+352], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+384], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+416], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+448], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+128]
	vpxor ymm0, ymm0, ymm9
	vpsllq ymm10, ymm0, 27
	vpsrlq ymm0, ymm0, 37
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+160]
	vpxor ymm1, ymm1, ymm5
	vpsllq ymm10, ymm1, 36
	vpsrlq ymm1, ymm1, 28
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+352]
	vpxor ymm2, ymm2, ymm6
	vpsllq ymm10, ymm2, 10
	vpsrlq ymm2, ymm2, 54
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+544]
	vpxor ymm3, ymm3, ymm7
	vpsllq ymm10, ymm3, 15
	vpsrlq ymm3, ymm3, 49
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+736]
	vpxor ymm4, ymm4, ymm8
	vpsllq ymm10, ymm4, 56
	vpsrlq ymm4, ymm4, 8
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+480], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+512], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+544], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+576], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+608], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+64]
	vpxor ymm0, ymm0, ymm7
	vpsllq ymm10, ymm0, 62
	vpsrlq ymm0, ymm0, 2
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+256]
	vpxor ymm1, ymm1, ymm8
	vpsllq ymm10, ymm1, 55
	vpsrlq ymm1, ymm1, 9
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+448]
	vpxor ymm2, ymm2, ymm9
	vpsllq ymm10, ymm2, 39
	vpsrlq ymm2, ymm2, 25
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+480]
	vpxor ymm3, ymm3, ymm5
	vpsllq ymm10, ymm3, 41
	vpsrlq ymm3, ymm3, 23
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+672]
	vpxor ymm4, ymm4, ymm6
	vpsllq ymm10, ymm4, 2
	vpsrlq ymm4, ymm4, 62
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+640], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+672], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+704], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+736], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+768], ymm10
	vpxor ymm15, ymm15, ymm10
	mov rax, rdi
	mov rdi, rsi
	mov rsi, rax
	add rdx, 32
	cmp rdx, rcx
	vpsllq ymm10, ymm12, 1
	vpsrlq ymm5, ymm12, 63
	vpor ymm5, ymm5, ymm10
	vpxor ymm5, ymm5, ymm15
	vpsllq ymm10, ymm13, 1
	vpsrlq ymm6, ymm13, 63
	vpor ymm6, ymm6, ymm10
	vpxor ymm6, ymm6, ymm11
	vpsllq ymm10, ymm14, 1
	vpsrlq ymm7, ymm14, 63
	vpor ymm7, ymm7, ymm10
	vpxor ymm7, ymm7, ymm12
	vpsllq ymm10, ymm15, 1
	vpsrlq ymm8, ymm15, 63
	vpor ymm8, ymm8, ymm10
	vpxor ymm8, ymm8, ymm13
	vpsllq ymm10, ymm11, 1
	vpsrlq ymm9, ymm11, 63
	vpor ymm9, ymm9, ymm10
	vpxor ymm9, ymm9, ymm14
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpxor ymm0, ymm0, ymm5
	vmovdqu ymm1, YMMWORD PTR [rdi+192]
	vpxor ymm1, ymm1, ymm6
	vpsllq ymm10, ymm1, 44
	vpsrlq ymm1, ymm1, 20
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+384]
	vpxor ymm2, ymm2, ymm7
	vpsllq ymm10, ymm2, 43
	vpsrlq ymm2, ymm2, 21
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+576]
	vpxor ymm3, ymm3, ymm8
	vpsllq ymm10, ymm3, 21
	vpsrlq ymm3, ymm3, 43
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+768]
	vpxor ymm4, ymm4, ymm9
	vpsllq ymm10, ymm4, 14
	vpsrlq ymm4, ymm4, 50
	vpor ymm4, ymm4, ymm10
	vpandn ymm11, ymm1, ymm2
	vpxor ymm11, ymm11, ymm0
	vpxor ymm11, ymm11, YMMWORD PTR [rdx]
	vmovdqu YMMWORD PTR [rsi], ymm11
	vpandn ymm12, ymm2, ymm3
	vpxor ymm12, ymm12, ymm1
	vmovdqu YMMWORD PTR [rsi+32], ymm12
	vpandn ymm13, ymm3, ymm4
	vpxor ymm13, ymm13, ymm2
	vmovdqu YMMWORD PTR [rsi+64], ymm13
	vpandn ymm14, ymm4, ymm0
	vpxor ymm14, ymm14, ymm3
	vmovdqu YMMWORD PTR [rsi+96], ymm14
	vpandn ymm15, ymm0, ymm1
	vpxor ymm15, ymm15, ymm4
	vmovdqu YMMWORD PTR [rsi+128], ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+96]
	vpxor ymm0, ymm0, ymm8
	vpsllq ymm10, ymm0, 28
	vpsrlq ymm0, ymm0, 36
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+288]
	vpxor ymm1, ymm1, ymm9
	vpsllq ymm10, ymm1, 20
	vpsrlq ymm1, ymm1, 44
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+320]
	vpxor ymm2, ymm2, ymm5
	vpsllq ymm10, ymm2, 3
	vpsrlq ymm2, ymm2, 61
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+512]
	vpxor ymm3, ymm3, ymm6
	vpsllq ymm10, ymm3, 45
	vpsrlq ymm3, ymm3, 19
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+704]
	vpxor ymm4, ymm4, ymm7
	vpsllq ymm10, ymm4, 61
	vpsrlq ymm4, ymm4, 3
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+160], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+192], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+224], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+256], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+288], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpxor ymm0, ymm0, ymm6
	vpsllq ymm10, ymm0, 1
	vpsrlq ymm0, ymm0, 63
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+224]
	vpxor ymm1, ymm1, ymm7
	vpsllq ymm10, ymm1, 6
	vpsrlq ymm1, ymm1, 58
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+416]
	vpxor ymm2, ymm2, ymm8
	vpsllq ymm10, ymm2, 25
	vpsrlq ymm2, ymm2, 39
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+608]
	vpxor ymm3, ymm3, ymm9
	vpsllq ymm10, ymm3, 8
	vpsrlq ymm3, ymm3, 56
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+640]
	vpxor ymm4, ymm4, ymm5
	vpsllq ymm10, ymm4, 18
	vpsrlq ymm4, ymm4, 46
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+320], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+352], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+384], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+416], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+448], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+128]
	vpxor ymm0, ymm0, ymm9
	vpsllq ymm10, ymm0, 27
	vpsrlq ymm0, ymm0, 37
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+160]
	vpxor ymm1, ymm1, ymm5
	vpsllq ymm10, ymm1, 36
	vpsrlq ymm1, ymm1, 28
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+352]
	vpxor ymm2, ymm2, ymm6
	vpsllq ymm10, ymm2, 10
	vpsrlq ymm2, ymm2, 54
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+544]
	vpxor ymm3, ymm3, ymm7
	vpsllq ymm10, ymm3, 15
	vpsrlq ymm3, ymm3, 49
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+736]
	vpxor ymm4, ymm4, ymm8
	vpsllq ymm10, ymm4, 56
	vpsrlq ymm4, ymm4, 8
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+480], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+512], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+544], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+576], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+608], ymm10
	vpxor ymm15, ymm15, ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+64]
	vpxor ymm0, ymm0, ymm7
	vpsllq ymm10, ymm0, 62
	vpsrlq ymm0, ymm0, 2
	vpor ymm0, ymm0, ymm10
	vmovdqu ymm1, YMMWORD PTR [rdi+256]
	vpxor ymm1, ymm1, ymm8
	vpsllq ymm10, ymm1, 55
	vpsrlq ymm1, ymm1, 9
	vpor ymm1, ymm1, ymm10
	vmovdqu ymm2, YMMWORD PTR [rdi+448]
	vpxor ymm2, ymm2, ymm9
	vpsllq ymm10, ymm2, 39
	vpsrlq ymm2, ymm2, 25
	vpor ymm2, ymm2, ymm10
	vmovdqu ymm3, YMMWORD PTR [rdi+480]
	vpxor ymm3, ymm3, ymm5
	vpsllq ymm10, ymm3, 41
	vpsrlq ymm3, ymm3, 23
	vpor ymm3, ymm3, ymm10
	vmovdqu ymm4, YMMWORD PTR [rdi+672]
	vpxor ymm4, ymm4, ymm6
	vpsllq ymm10, ymm4, 2
	vpsrlq ymm4, ymm4, 62
	vpor ymm4, ymm4, ymm10
	vpandn ymm10, ymm1, ymm2
	vpxor ymm10, ymm10, ymm0
	vmovdqu YMMWORD PTR [rsi+640], ymm10
	vpxor ymm11, ymm11, ymm10
	vpandn ymm10, ymm2, ymm3
	vpxor ymm10, ymm10, ymm1
	vmovdqu YMMWORD PTR [rsi+672], ymm10
	vpxor ymm12, ymm12, ymm10
	vpandn ymm10, ymm3, ymm4
	vpxor ymm10, ymm10, ymm2
	vmovdqu YMMWORD PTR [rsi+704], ymm10
	vpxor ymm13, ymm13, ymm10
	vpandn ymm10, ymm4, ymm0
	vpxor ymm10, ymm10, ymm3
	vmovdqu YMMWORD PTR [rsi+736], ymm10
	vpxor ymm14, ymm14, ymm10
	vpandn ymm10, ymm0, ymm1
	vpxor ymm10, ymm10, ymm4
	vmovdqu YMMWORD PTR [rsi+768], ymm10
	vpxor ymm15, ymm15, ymm10
	mov rax, rdi
	mov rdi, rsi
	mov rsi, rax
	add rdx, 32
	cmp rdx, rcx
	jne 29b
	mov rdx, rdi
	mov eax, 4
210:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+64]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdx+32]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdx+32]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdx+96]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdx+96]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8], ymm4
	vmovdqu YMMWORD PTR [r8+2992], ymm2
	vmovdqu YMMWORD PTR [r8+1496], ymm3
	vmovdqu YMMWORD PTR [r8+4488], ymm0
	add r8, 32
	add rdx, 128
	sub rax, 1
	jne 210b
	mov rax, QWORD PTR [rdi+512]
	mov QWORD PTR [r8], rax
	mov rax, QWORD PTR [rdi+520]
	mov QWORD PTR [r8+1496], rax
	mov rax, QWORD PTR [rdi+528]
	mov QWORD PTR [r8+2992], rax
	mov rax, QWORD PTR [rdi+536]
	mov QWORD PTR [r8+4488], rax
	add r8, 8
	shr r10, 5
	cmp r10, 1
	jne 22b
	ret
	.p2align 6

.globl mb_a4_new
.p2align 6
mb_a4_new:
	add rdx, 544
	movabs r9, 41879081984
	call mb_core
	mov rdx, rdi
	mov eax, 25
20:
	mov r11, QWORD PTR [rdx]
	mov QWORD PTR [r9], r11
	add r9, 8
	add rdx, 32
	sub rax, 1
	jne 20b
	sub r8, 1496
	vmovdqu ymm0, YMMWORD PTR [r8+3536]
	vmovdqu YMMWORD PTR [r8+1360], ymm0
	mov rdx, r8
	mov eax, 8
21:
	vmovdqu ymm0, YMMWORD PTR [rdx+3552]
	vmovdqu YMMWORD PTR [rdx+1376], ymm0
	add rdx, 32
	sub rax, 1
	jne 21b
	vmovdqu ymm0, YMMWORD PTR [r8+2584]
	vmovdqu YMMWORD PTR [r8+1632], ymm0
	mov rdx, r8
	mov eax, 12
22:
	vmovdqu ymm0, YMMWORD PTR [rdx+2608]
	vmovdqu YMMWORD PTR [rdx+1656], ymm0
	add rdx, 32
	sub rax, 1
	jne 22b
	vmovdqu ymm0, YMMWORD PTR [r8+5848]
	vmovdqu YMMWORD PTR [r8+2584], ymm0
	mov rdx, r8
	mov eax, 4
23:
	vmovdqu ymm0, YMMWORD PTR [rdx+5856]
	vmovdqu YMMWORD PTR [rdx+2592], ymm0
	add rdx, 32
	sub rax, 1
	jne 23b
	vmovdqu ymm0, YMMWORD PTR [r8+5032]
	vmovdqu YMMWORD PTR [r8+680], ymm0
	mov rdx, r8
	mov eax, 21
24:
	vmovdqu ymm0, YMMWORD PTR [rdx+5040]
	vmovdqu YMMWORD PTR [rdx+688], ymm0
	add rdx, 32
	sub rax, 1
	jne 24b
	vmovdqu ymm0, YMMWORD PTR [r8+3808]
	vmovdqu YMMWORD PTR [r8+2720], ymm0
	mov rdx, r8
	mov eax, 21
25:
	vmovdqu ymm0, YMMWORD PTR [rdx+3816]
	vmovdqu YMMWORD PTR [rdx+2728], ymm0
	add rdx, 32
	sub rax, 1
	jne 25b
	vzeroupper
	ret
	.p2align 6

.globl mb_a4_swapfirst
.p2align 6
mb_a4_swapfirst:
	add rdx, 544
	movabs r9, 41879081984
	call mb_core2
	mov rdx, rdi
	mov eax, 25
20:
	mov r11, QWORD PTR [rdx]
	mov QWORD PTR [r9], r11
	add r9, 8
	add rdx, 32
	sub rax, 1
	jne 20b
	sub r8, 1496
	vmovdqu ymm0, YMMWORD PTR [r8+3536]
	vmovdqu YMMWORD PTR [r8+1360], ymm0
	mov rdx, r8
	mov eax, 8
21:
	vmovdqu ymm0, YMMWORD PTR [rdx+3552]
	vmovdqu YMMWORD PTR [rdx+1376], ymm0
	add rdx, 32
	sub rax, 1
	jne 21b
	vmovdqu ymm0, YMMWORD PTR [r8+2584]
	vmovdqu YMMWORD PTR [r8+1632], ymm0
	mov rdx, r8
	mov eax, 12
22:
	vmovdqu ymm0, YMMWORD PTR [rdx+2608]
	vmovdqu YMMWORD PTR [rdx+1656], ymm0
	add rdx, 32
	sub rax, 1
	jne 22b
	vmovdqu ymm0, YMMWORD PTR [r8+5848]
	vmovdqu YMMWORD PTR [r8+2584], ymm0
	mov rdx, r8
	mov eax, 4
23:
	vmovdqu ymm0, YMMWORD PTR [rdx+5856]
	vmovdqu YMMWORD PTR [rdx+2592], ymm0
	add rdx, 32
	sub rax, 1
	jne 23b
	vmovdqu ymm0, YMMWORD PTR [r8+5032]
	vmovdqu YMMWORD PTR [r8+680], ymm0
	mov rdx, r8
	mov eax, 21
24:
	vmovdqu ymm0, YMMWORD PTR [rdx+5040]
	vmovdqu YMMWORD PTR [rdx+688], ymm0
	add rdx, 32
	sub rax, 1
	jne 24b
	vmovdqu ymm0, YMMWORD PTR [r8+3808]
	vmovdqu YMMWORD PTR [r8+2720], ymm0
	mov rdx, r8
	mov eax, 21
25:
	vmovdqu ymm0, YMMWORD PTR [rdx+3816]
	vmovdqu YMMWORD PTR [rdx+2728], ymm0
	add rdx, 32
	sub rax, 1
	jne 25b
	vzeroupper
	ret
	.p2align 6

