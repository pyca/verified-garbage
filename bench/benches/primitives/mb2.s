.text
.globl inv_cur
.p2align 6
inv_cur:
	lea r9, [rip+zt2]
	vmovdqu ymm15, YMMWORD PTR [r9]
	mov rdx, rdi
	mov r8d, 3072
	mov ecx, 16
20:
	vmovdqu ymm5, YMMWORD PTR [rdx]
	vmovdqu ymm6, YMMWORD PTR [rdx+32]
	vperm2i128 ymm0, ymm6, ymm5, 49
	vperm2i128 ymm1, ymm6, ymm5, 32
	vpshufd ymm0, ymm0, 114
	vpshufd ymm1, ymm1, 114
	vpunpcklqdq ymm5, ymm0, ymm1
	vpunpckhqdq ymm6, ymm0, ymm1
	vmovdqu ymm13, YMMWORD PTR [r9+r8*1]
	vmovdqu ymm12, YMMWORD PTR [r9+r8*1+32]
	vpshufd ymm14, ymm12, 245
	vpsubd ymm3, ymm6, ymm5
	vpaddd ymm5, ymm5, ymm6
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm2, ymm3, ymm12
	vpmuldq ymm4, ymm4, ymm14
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm3, ymm3, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm3, ymm3, ymm2
	vpslldq ymm2, ymm3, 4
	vpsrldq ymm4, ymm5, 4
	vpblendd ymm1, ymm5, ymm2, 170
	vpblendd ymm0, ymm4, ymm3, 170
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm1
	add rdx, 64
	sub r8, 64
	sub rcx, 1
	jne 20b
	mov rdx, rdi
	add r8, 32
	mov ecx, 16
21:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+32]
	vmovdqu ymm12, YMMWORD PTR [r9+r8*1]
	vpshufd ymm13, ymm12, 245
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm2, ymm3, ymm12
	vpmuldq ymm4, ymm4, ymm12
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm3, ymm3, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm3, ymm3, ymm2
	vpunpckhqdq ymm5, ymm0, ymm3
	vpunpcklqdq ymm6, ymm0, ymm3
	vmovdqu YMMWORD PTR [rdx], ymm5
	vmovdqu YMMWORD PTR [rdx+32], ymm6
	add rdx, 64
	sub r8, 32
	sub rcx, 1
	jne 21b
	mov rdx, rdi
	mov ecx, 16
22:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+32]
	vmovdqu ymm12, YMMWORD PTR [r9+r8*1]
	vpshufd ymm13, ymm12, 245
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm2, ymm3, ymm12
	vpmuldq ymm4, ymm4, ymm12
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm3, ymm3, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm3, ymm3, ymm2
	vperm2i128 ymm5, ymm0, ymm3, 49
	vperm2i128 ymm6, ymm0, ymm3, 32
	vmovdqu YMMWORD PTR [rdx], ymm5
	vmovdqu YMMWORD PTR [rdx+32], ymm6
	add rdx, 64
	sub r8, 32
	sub rcx, 1
	jne 22b
	mov rdx, rdi
	mov ecx, 16
23:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+32]
	vmovdqu ymm12, YMMWORD PTR [r9+r8*1]
	vpshufd ymm13, ymm12, 245
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm2, ymm3, ymm12
	vpmuldq ymm4, ymm4, ymm12
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm3, ymm3, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm3, ymm3, ymm2
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm3
	add rdx, 64
	sub r8, 32
	sub rcx, 1
	jne 23b
	mov rdx, rdi
	sub r8, 64
	mov eax, 4
24:
	vmovdqu ymm7, YMMWORD PTR [r9+r8*1]
	vmovdqu ymm9, YMMWORD PTR [r9+r8*1+32]
	vmovdqu ymm11, YMMWORD PTR [r9+r8*1+64]
	vpshufd ymm8, ymm7, 245
	vpshufd ymm10, ymm9, 245
	vpshufd ymm12, ymm11, 245
	mov ecx, 2
25:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+64]
	vmovdqu ymm5, YMMWORD PTR [rdx+128]
	vmovdqu ymm6, YMMWORD PTR [rdx+192]
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm2, ymm3, ymm11
	vpmuldq ymm4, ymm4, ymm11
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm3, ymm3, ymm12
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm3, ymm3, ymm2
	vpsubd ymm1, ymm6, ymm5
	vpaddd ymm5, ymm5, ymm6
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm2, ymm1, ymm9
	vpmuldq ymm4, ymm4, ymm9
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm1, ymm1, ymm10
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm1, ymm1, ymm2
	vpsubd ymm6, ymm5, ymm0
	vpaddd ymm0, ymm0, ymm5
	vpshufd ymm4, ymm6, 245
	vpmuldq ymm2, ymm6, ymm7
	vpmuldq ymm4, ymm4, ymm7
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm6, ymm6, ymm8
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm6, ymm6, ymm2
	vpsubd ymm5, ymm1, ymm3
	vpaddd ymm3, ymm3, ymm1
	vpshufd ymm4, ymm5, 245
	vpmuldq ymm2, ymm5, ymm7
	vpmuldq ymm4, ymm4, ymm7
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm5, ymm5, ymm8
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm5, ymm5, ymm2
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+64], ymm3
	vmovdqu YMMWORD PTR [rdx+128], ymm6
	vmovdqu YMMWORD PTR [rdx+192], ymm5
	add rdx, 32
	sub rcx, 1
	jne 25b
	add rdx, 192
	sub r8, 96
	sub rax, 1
	jne 24b
	mov rdx, rdi
	vmovdqu ymm7, YMMWORD PTR [r9+3136]
	vmovdqu ymm9, YMMWORD PTR [r9+128]
	vmovdqu ymm11, YMMWORD PTR [r9+160]
	vmovdqu ymm13, YMMWORD PTR [r9+3168]
	vpshufd ymm8, ymm7, 245
	vpshufd ymm10, ymm9, 245
	vpshufd ymm12, ymm11, 245
	vpshufd ymm14, ymm13, 245
	mov ecx, 8
26:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+256]
	vmovdqu ymm5, YMMWORD PTR [rdx+512]
	vmovdqu ymm6, YMMWORD PTR [rdx+768]
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm2, ymm3, ymm11
	vpmuldq ymm4, ymm4, ymm11
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm3, ymm3, ymm12
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm3, ymm3, ymm2
	vpsubd ymm1, ymm6, ymm5
	vpaddd ymm5, ymm5, ymm6
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm2, ymm1, ymm9
	vpmuldq ymm4, ymm4, ymm9
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm1, ymm1, ymm10
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm1, ymm1, ymm2
	vpsubd ymm6, ymm5, ymm0
	vpaddd ymm0, ymm0, ymm5
	vpshufd ymm4, ymm6, 245
	vpmuldq ymm2, ymm6, ymm7
	vpmuldq ymm4, ymm4, ymm7
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm6, ymm6, ymm8
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm6, ymm6, ymm2
	vpsubd ymm5, ymm1, ymm3
	vpaddd ymm3, ymm3, ymm1
	vpshufd ymm4, ymm5, 245
	vpmuldq ymm2, ymm5, ymm7
	vpmuldq ymm4, ymm4, ymm7
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm5, ymm5, ymm8
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm5, ymm5, ymm2
	vpshufd ymm4, ymm0, 245
	vpmuldq ymm2, ymm0, ymm13
	vpmuldq ymm4, ymm4, ymm13
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm0, ymm0, ymm14
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm0, ymm0, ymm2
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm2, ymm3, ymm13
	vpmuldq ymm4, ymm4, ymm13
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm3, ymm3, ymm14
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm3, ymm3, ymm2
	vpaddd ymm2, ymm0, ymm15
	vpminud ymm0, ymm0, ymm2
	vpsubd ymm2, ymm0, ymm15
	vpminud ymm0, ymm0, ymm2
	vpaddd ymm2, ymm3, ymm15
	vpminud ymm3, ymm3, ymm2
	vpsubd ymm2, ymm3, ymm15
	vpminud ymm3, ymm3, ymm2
	vpaddd ymm2, ymm6, ymm15
	vpminud ymm6, ymm6, ymm2
	vpsubd ymm2, ymm6, ymm15
	vpminud ymm6, ymm6, ymm2
	vpaddd ymm2, ymm5, ymm15
	vpminud ymm5, ymm5, ymm2
	vpsubd ymm2, ymm5, ymm15
	vpminud ymm5, ymm5, ymm2
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+256], ymm3
	vmovdqu YMMWORD PTR [rdx+512], ymm6
	vmovdqu YMMWORD PTR [rdx+768], ymm5
	add rdx, 32
	sub rcx, 1
	jne 26b
	vzeroupper
	ret
	.p2align 6

.globl dot5_cur
.p2align 6
dot5_cur:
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

.globl dot7_cur
.p2align 6
dot7_cur:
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
	vmovdqu ymm0, YMMWORD PTR [r10+5120]
	vmovdqu ymm1, YMMWORD PTR [rdx+5120]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuludq ymm2, ymm2, ymm3
	vpmuludq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+6144]
	vmovdqu ymm1, YMMWORD PTR [rdx+6144]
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

.globl i26
.p2align 6
i26:
lea r9,[rip+i26_t]
vmovdqu ymm15,[r9]
vmovdqu ymm14,[r9+32]
push rdi
lea r8,[r9+224]
mov ecx,4
i26_a:
vmovdqu ymm0, YMMWORD PTR [rdi+0]
vmovdqu ymm1, YMMWORD PTR [rdi+32]
vpslldq ymm2, ymm1, 4
vpsrldq ymm3, ymm0, 4
vpblendd ymm2, ymm0, ymm2, 170
vpblendd ymm1, ymm3, ymm1, 170
vmovdqu ymm3, YMMWORD PTR [r8+0]
vmovdqu ymm0, YMMWORD PTR [r8+32]
vpshufd ymm4, ymm0, 245
vpsubd ymm5, ymm1, ymm2
vpaddd ymm2, ymm2, ymm1
vpshufd ymm1, ymm5, 245
vpmuldq ymm0, ymm5, ymm0
vpmuldq ymm4, ymm1, ymm4
vpshufd ymm0, ymm0, 245
vpblendd ymm4, ymm0, ymm4, 170
vpmulld ymm5, ymm5, ymm3
vpmulld ymm4, ymm4, ymm15
vpsubd ymm5, ymm5, ymm4
vpslldq ymm4, ymm5, 4
vpsrldq ymm3, ymm2, 4
vpblendd ymm4, ymm2, ymm4, 170
vpblendd ymm5, ymm3, ymm5, 170
vmovdqu ymm3, YMMWORD PTR [rdi+64]
vmovdqu ymm2, YMMWORD PTR [rdi+96]
vpslldq ymm0, ymm2, 4
vpsrldq ymm1, ymm3, 4
vpblendd ymm3, ymm3, ymm0, 170
vpblendd ymm1, ymm1, ymm2, 170
vmovdqu ymm2, YMMWORD PTR [r8+64]
vmovdqu ymm0, YMMWORD PTR [r8+96]
vpshufd ymm6, ymm0, 245
vpsubd ymm7, ymm1, ymm3
vpaddd ymm1, ymm3, ymm1
vpshufd ymm3, ymm7, 245
vpmuldq ymm0, ymm7, ymm0
vpmuldq ymm3, ymm3, ymm6
vpshufd ymm0, ymm0, 245
vpblendd ymm3, ymm0, ymm3, 170
vpmulld ymm7, ymm7, ymm2
vpmulld ymm3, ymm3, ymm15
vpsubd ymm7, ymm7, ymm3
vpslldq ymm3, ymm7, 4
vpsrldq ymm2, ymm1, 4
vpblendd ymm3, ymm1, ymm3, 170
vpblendd ymm7, ymm2, ymm7, 170
vmovdqu ymm2, YMMWORD PTR [rdi+128]
vmovdqu ymm1, YMMWORD PTR [rdi+160]
vpslldq ymm0, ymm1, 4
vpsrldq ymm6, ymm2, 4
vpblendd ymm2, ymm2, ymm0, 170
vpblendd ymm6, ymm6, ymm1, 170
vmovdqu ymm1, YMMWORD PTR [r8+128]
vmovdqu ymm0, YMMWORD PTR [r8+160]
vpshufd ymm8, ymm0, 245
vpsubd ymm9, ymm6, ymm2
vpaddd ymm6, ymm2, ymm6
vpshufd ymm2, ymm9, 245
vpmuldq ymm0, ymm9, ymm0
vpmuldq ymm8, ymm2, ymm8
vpshufd ymm0, ymm0, 245
vpblendd ymm8, ymm0, ymm8, 170
vpmulld ymm1, ymm9, ymm1
vpmulld ymm8, ymm8, ymm15
vpsubd ymm8, ymm1, ymm8
vpslldq ymm1, ymm8, 4
vpsrldq ymm9, ymm6, 4
vpblendd ymm6, ymm6, ymm1, 170
vpblendd ymm9, ymm9, ymm8, 170
vmovdqu ymm8, YMMWORD PTR [rdi+192]
vmovdqu ymm1, YMMWORD PTR [rdi+224]
vpslldq ymm0, ymm1, 4
vpsrldq ymm2, ymm8, 4
vpblendd ymm8, ymm8, ymm0, 170
vpblendd ymm2, ymm2, ymm1, 170
vmovdqu ymm1, YMMWORD PTR [r8+192]
vmovdqu ymm0, YMMWORD PTR [r8+224]
vpshufd ymm10, ymm0, 245
vpsubd ymm11, ymm2, ymm8
vpaddd ymm8, ymm8, ymm2
vpshufd ymm2, ymm11, 245
vpmuldq ymm0, ymm11, ymm0
vpmuldq ymm10, ymm2, ymm10
vpshufd ymm0, ymm0, 245
vpblendd ymm10, ymm0, ymm10, 170
vpmulld ymm11, ymm11, ymm1
vpmulld ymm10, ymm10, ymm15
vpsubd ymm11, ymm11, ymm10
vpslldq ymm10, ymm11, 4
vpsrldq ymm1, ymm8, 4
vpblendd ymm8, ymm8, ymm10, 170
vpblendd ymm1, ymm1, ymm11, 170
vperm2i128 ymm11, ymm4, ymm5, 32
vperm2i128 ymm5, ymm4, ymm5, 49
vpunpcklqdq ymm4, ymm11, ymm5
vpunpckhqdq ymm5, ymm11, ymm5
vmovdqu ymm11, YMMWORD PTR [r8+256]
vpshufd ymm10, ymm11, 245
vpsubd ymm0, ymm5, ymm4
vpaddd ymm4, ymm4, ymm5
vpshufd ymm5, ymm0, 245
vpmuldq ymm2, ymm0, ymm11
vpmuldq ymm5, ymm5, ymm11
vpshufd ymm2, ymm2, 245
vpblendd ymm5, ymm2, ymm5, 170
vpmulld ymm0, ymm0, ymm10
vpmulld ymm5, ymm5, ymm15
vpsubd ymm5, ymm0, ymm5
vpunpcklqdq ymm0, ymm4, ymm5
vpunpckhqdq ymm5, ymm4, ymm5
vmovdqu ymm4, YMMWORD PTR [r8+288]
vpshufd ymm10, ymm4, 245
vpsubd ymm2, ymm5, ymm0
vpaddd ymm0, ymm0, ymm5
vpshufd ymm5, ymm2, 245
vpmuldq ymm11, ymm2, ymm4
vpmuldq ymm4, ymm5, ymm4
vpshufd ymm11, ymm11, 245
vpblendd ymm4, ymm11, ymm4, 170
vpmulld ymm10, ymm2, ymm10
vpmulld ymm4, ymm4, ymm15
vpsubd ymm4, ymm10, ymm4
vperm2i128 ymm10, ymm0, ymm4, 32
vperm2i128 ymm0, ymm0, ymm4, 49
vperm2i128 ymm4, ymm3, ymm7, 32
vperm2i128 ymm7, ymm3, ymm7, 49
vpunpcklqdq ymm3, ymm4, ymm7
vpunpckhqdq ymm4, ymm4, ymm7
vmovdqu ymm7, YMMWORD PTR [r8+320]
vpshufd ymm2, ymm7, 245
vpsubd ymm11, ymm4, ymm3
vpaddd ymm4, ymm3, ymm4
vpshufd ymm3, ymm11, 245
vpmuldq ymm5, ymm11, ymm7
vpmuldq ymm7, ymm3, ymm7
vpshufd ymm5, ymm5, 245
vpblendd ymm5, ymm5, ymm7, 170
vpmulld ymm2, ymm11, ymm2
vpmulld ymm5, ymm5, ymm15
vpsubd ymm5, ymm2, ymm5
vpunpcklqdq ymm2, ymm4, ymm5
vpunpckhqdq ymm5, ymm4, ymm5
vmovdqu ymm4, YMMWORD PTR [r8+352]
vpshufd ymm11, ymm4, 245
vpsubd ymm7, ymm5, ymm2
vpaddd ymm2, ymm2, ymm5
vpshufd ymm5, ymm7, 245
vpmuldq ymm3, ymm7, ymm4
vpmuldq ymm5, ymm5, ymm4
vpshufd ymm3, ymm3, 245
vpblendd ymm5, ymm3, ymm5, 170
vpmulld ymm11, ymm7, ymm11
vpmulld ymm5, ymm5, ymm15
vpsubd ymm5, ymm11, ymm5
vperm2i128 ymm11, ymm2, ymm5, 32
vperm2i128 ymm5, ymm2, ymm5, 49
vperm2i128 ymm2, ymm6, ymm9, 32
vperm2i128 ymm9, ymm6, ymm9, 49
vpunpcklqdq ymm6, ymm2, ymm9
vpunpckhqdq ymm2, ymm2, ymm9
vmovdqu ymm9, YMMWORD PTR [r8+384]
vpshufd ymm7, ymm9, 245
vpsubd ymm3, ymm2, ymm6
vpaddd ymm6, ymm6, ymm2
vpshufd ymm2, ymm3, 245
vpmuldq ymm4, ymm3, ymm9
vpmuldq ymm2, ymm2, ymm9
vpshufd ymm4, ymm4, 245
vpblendd ymm4, ymm4, ymm2, 170
vpmulld ymm7, ymm3, ymm7
vpmulld ymm4, ymm4, ymm15
vpsubd ymm7, ymm7, ymm4
vpunpcklqdq ymm4, ymm6, ymm7
vpunpckhqdq ymm6, ymm6, ymm7
vmovdqu ymm7, YMMWORD PTR [r8+416]
vpshufd ymm3, ymm7, 245
vpsubd ymm2, ymm6, ymm4
vpaddd ymm4, ymm4, ymm6
vpshufd ymm6, ymm2, 245
vpmuldq ymm9, ymm2, ymm7
vpmuldq ymm7, ymm6, ymm7
vpshufd ymm9, ymm9, 245
vpblendd ymm9, ymm9, ymm7, 170
vpmulld ymm3, ymm2, ymm3
vpmulld ymm9, ymm9, ymm15
vpsubd ymm3, ymm3, ymm9
vperm2i128 ymm9, ymm4, ymm3, 32
vperm2i128 ymm3, ymm4, ymm3, 49
vperm2i128 ymm4, ymm8, ymm1, 32
vperm2i128 ymm8, ymm8, ymm1, 49
vpunpcklqdq ymm1, ymm4, ymm8
vpunpckhqdq ymm8, ymm4, ymm8
vmovdqu ymm4, YMMWORD PTR [r8+448]
vpshufd ymm2, ymm4, 245
vpsubd ymm7, ymm8, ymm1
vpaddd ymm1, ymm1, ymm8
vpshufd ymm8, ymm7, 245
vpmuldq ymm6, ymm7, ymm4
vpmuldq ymm4, ymm8, ymm4
vpshufd ymm6, ymm6, 245
vpblendd ymm4, ymm6, ymm4, 170
vpmulld ymm7, ymm7, ymm2
vpmulld ymm4, ymm4, ymm15
vpsubd ymm4, ymm7, ymm4
vpunpcklqdq ymm7, ymm1, ymm4
vpunpckhqdq ymm1, ymm1, ymm4
vmovdqu ymm4, YMMWORD PTR [r8+480]
vpshufd ymm2, ymm4, 245
vpsubd ymm6, ymm1, ymm7
vpaddd ymm1, ymm7, ymm1
vpshufd ymm7, ymm6, 245
vpmuldq ymm8, ymm6, ymm4
vpmuldq ymm7, ymm7, ymm4
vpshufd ymm8, ymm8, 245
vpblendd ymm8, ymm8, ymm7, 170
vpmulld ymm2, ymm6, ymm2
vpmulld ymm8, ymm8, ymm15
vpsubd ymm8, ymm2, ymm8
vperm2i128 ymm2, ymm1, ymm8, 32
vperm2i128 ymm8, ymm1, ymm8, 49
vmovdqu ymm1, YMMWORD PTR [r8+512]
vpshufd ymm6, ymm1, 245
vpsubd ymm7, ymm0, ymm10
vpaddd ymm10, ymm10, ymm0
vpshufd ymm0, ymm7, 245
vpmuldq ymm4, ymm7, ymm1
vpmuldq ymm1, ymm0, ymm1
vpshufd ymm4, ymm4, 245
vpblendd ymm1, ymm4, ymm1, 170
vpmulld ymm6, ymm7, ymm6
vpmulld ymm1, ymm1, ymm15
vpsubd ymm6, ymm6, ymm1
vmovdqu ymm1, YMMWORD PTR [r8+544]
vpshufd ymm7, ymm1, 245
vpsubd ymm4, ymm5, ymm11
vpaddd ymm5, ymm11, ymm5
vpshufd ymm11, ymm4, 245
vpmuldq ymm0, ymm4, ymm1
vpmuldq ymm11, ymm11, ymm1
vpshufd ymm0, ymm0, 245
vpblendd ymm0, ymm0, ymm11, 170
vpmulld ymm7, ymm4, ymm7
vpmulld ymm0, ymm0, ymm15
vpsubd ymm7, ymm7, ymm0
vmovdqu ymm0, YMMWORD PTR [r8+576]
vpshufd ymm4, ymm0, 245
vpsubd ymm11, ymm3, ymm9
vpaddd ymm9, ymm9, ymm3
vpshufd ymm3, ymm11, 245
vpmuldq ymm1, ymm11, ymm0
vpmuldq ymm3, ymm3, ymm0
vpshufd ymm1, ymm1, 245
vpblendd ymm3, ymm1, ymm3, 170
vpmulld ymm11, ymm11, ymm4
vpmulld ymm3, ymm3, ymm15
vpsubd ymm11, ymm11, ymm3
vmovdqu ymm3, YMMWORD PTR [r8+608]
vpshufd ymm4, ymm3, 245
vpsubd ymm1, ymm8, ymm2
vpaddd ymm2, ymm2, ymm8
vpshufd ymm8, ymm1, 245
vpmuldq ymm0, ymm1, ymm3
vpmuldq ymm8, ymm8, ymm3
vpshufd ymm0, ymm0, 245
vpblendd ymm8, ymm0, ymm8, 170
vpmulld ymm4, ymm1, ymm4
vpmulld ymm8, ymm8, ymm15
vpsubd ymm8, ymm4, ymm8
vmovdqu ymm4, YMMWORD PTR [r8+640]
vpshufd ymm1, ymm4, 245
vpsubd ymm0, ymm5, ymm10
vpaddd ymm10, ymm10, ymm5
vpshufd ymm5, ymm0, 245
vpmuldq ymm3, ymm0, ymm4
vpmuldq ymm5, ymm5, ymm4
vpshufd ymm3, ymm3, 245
vpblendd ymm3, ymm3, ymm5, 170
vpmulld ymm0, ymm0, ymm1
vpmulld ymm3, ymm3, ymm15
vpsubd ymm3, ymm0, ymm3
vpsubd ymm0, ymm7, ymm6
vpaddd ymm7, ymm6, ymm7
vpshufd ymm6, ymm0, 245
vpmuldq ymm5, ymm0, ymm4
vpmuldq ymm6, ymm6, ymm4
vpshufd ymm5, ymm5, 245
vpblendd ymm6, ymm5, ymm6, 170
vpmulld ymm1, ymm0, ymm1
vpmulld ymm6, ymm6, ymm15
vpsubd ymm6, ymm1, ymm6
vmovdqu ymm1, YMMWORD PTR [r8+672]
vpshufd ymm0, ymm1, 245
vpsubd ymm5, ymm2, ymm9
vpaddd ymm2, ymm9, ymm2
vpshufd ymm9, ymm5, 245
vpmuldq ymm4, ymm5, ymm1
vpmuldq ymm9, ymm9, ymm1
vpshufd ymm4, ymm4, 245
vpblendd ymm9, ymm4, ymm9, 170
vpmulld ymm5, ymm5, ymm0
vpmulld ymm9, ymm9, ymm15
vpsubd ymm9, ymm5, ymm9
vpsubd ymm5, ymm8, ymm11
vpaddd ymm8, ymm11, ymm8
vpshufd ymm11, ymm5, 245
vpmuldq ymm4, ymm5, ymm1
vpmuldq ymm11, ymm11, ymm1
vpshufd ymm4, ymm4, 245
vpblendd ymm11, ymm4, ymm11, 170
vpmulld ymm5, ymm5, ymm0
vpmulld ymm11, ymm11, ymm15
vpsubd ymm5, ymm5, ymm11
vmovdqu ymm11, YMMWORD PTR [r8+704]
vpshufd ymm0, ymm11, 245
vpsubd ymm4, ymm2, ymm10
vpaddd ymm2, ymm10, ymm2
vpshufd ymm10, ymm4, 245
vpmuldq ymm1, ymm4, ymm11
vpmuldq ymm10, ymm10, ymm11
vpshufd ymm1, ymm1, 245
vpblendd ymm10, ymm1, ymm10, 170
vpmulld ymm4, ymm4, ymm0
vpmulld ymm10, ymm10, ymm15
vpsubd ymm4, ymm4, ymm10
vpsubd ymm10, ymm8, ymm7
vpaddd ymm7, ymm7, ymm8
vpshufd ymm8, ymm10, 245
vpmuldq ymm1, ymm10, ymm11
vpmuldq ymm8, ymm8, ymm11
vpshufd ymm1, ymm1, 245
vpblendd ymm1, ymm1, ymm8, 170
vpmulld ymm10, ymm10, ymm0
vpmulld ymm1, ymm1, ymm15
vpsubd ymm1, ymm10, ymm1
vpsubd ymm10, ymm9, ymm3
vpaddd ymm3, ymm3, ymm9
vpshufd ymm9, ymm10, 245
vpmuldq ymm8, ymm10, ymm11
vpmuldq ymm9, ymm9, ymm11
vpshufd ymm8, ymm8, 245
vpblendd ymm8, ymm8, ymm9, 170
vpmulld ymm10, ymm10, ymm0
vpmulld ymm8, ymm8, ymm15
vpsubd ymm8, ymm10, ymm8
vpsubd ymm10, ymm5, ymm6
vpaddd ymm5, ymm6, ymm5
vpshufd ymm6, ymm10, 245
vpmuldq ymm9, ymm10, ymm11
vpmuldq ymm11, ymm6, ymm11
vpshufd ymm9, ymm9, 245
vpblendd ymm11, ymm9, ymm11, 170
vpmulld ymm0, ymm10, ymm0
vpmulld ymm11, ymm11, ymm15
vpsubd ymm11, ymm0, ymm11
vmovdqu YMMWORD PTR [rdi+0], ymm2
vmovdqu YMMWORD PTR [rdi+32], ymm7
vmovdqu YMMWORD PTR [rdi+64], ymm3
vmovdqu YMMWORD PTR [rdi+96], ymm5
vmovdqu YMMWORD PTR [rdi+128], ymm4
vmovdqu YMMWORD PTR [rdi+160], ymm1
vmovdqu YMMWORD PTR [rdi+192], ymm8
vmovdqu YMMWORD PTR [rdi+224], ymm11
add rdi,256
add rsi,256
add rdx,256
add r8,736
sub rcx,1
jne i26_a
pop rdi
mov ecx,8
i26_b:
vmovdqu ymm0, YMMWORD PTR [rdi+0]
vmovdqu ymm1, YMMWORD PTR [rdi+256]
vmovdqu ymm2, YMMWORD PTR [rdi+512]
vmovdqu ymm3, YMMWORD PTR [rdi+768]
vmovdqu ymm4, YMMWORD PTR [r9+64]
vpshufd ymm5, ymm4, 245
vpsubd ymm6, ymm1, ymm0
vpaddd ymm1, ymm0, ymm1
vpshufd ymm0, ymm6, 245
vpmuldq ymm7, ymm6, ymm4
vpmuldq ymm4, ymm0, ymm4
vpshufd ymm7, ymm7, 245
vpblendd ymm4, ymm7, ymm4, 170
vpmulld ymm6, ymm6, ymm5
vpmulld ymm4, ymm4, ymm15
vpsubd ymm6, ymm6, ymm4
vmovdqu ymm4, YMMWORD PTR [r9+96]
vpshufd ymm5, ymm4, 245
vpsubd ymm7, ymm3, ymm2
vpaddd ymm2, ymm2, ymm3
vpshufd ymm3, ymm7, 245
vpmuldq ymm0, ymm7, ymm4
vpmuldq ymm4, ymm3, ymm4
vpshufd ymm0, ymm0, 245
vpblendd ymm4, ymm0, ymm4, 170
vpmulld ymm7, ymm7, ymm5
vpmulld ymm4, ymm4, ymm15
vpsubd ymm4, ymm7, ymm4
vmovdqu ymm7, YMMWORD PTR [r9+128]
vpshufd ymm5, ymm7, 245
vpsubd ymm0, ymm2, ymm1
vpaddd ymm1, ymm1, ymm2
vpshufd ymm2, ymm0, 245
vpmuldq ymm3, ymm0, ymm7
vpmuldq ymm2, ymm2, ymm7
vpshufd ymm3, ymm3, 245
vpblendd ymm2, ymm3, ymm2, 170
vpmulld ymm0, ymm0, ymm5
vpmulld ymm2, ymm2, ymm15
vpsubd ymm2, ymm0, ymm2
vmovdqu ymm0, YMMWORD PTR [r9+160]
vpshufd ymm5, ymm0, 245
vpsubd ymm3, ymm4, ymm6
vpaddd ymm6, ymm6, ymm4
vpshufd ymm4, ymm3, 245
vpmuldq ymm7, ymm3, ymm0
vpmuldq ymm0, ymm4, ymm0
vpshufd ymm7, ymm7, 245
vpblendd ymm0, ymm7, ymm0, 170
vpmulld ymm5, ymm3, ymm5
vpmulld ymm0, ymm0, ymm15
vpsubd ymm5, ymm5, ymm0
vmovdqu ymm0, YMMWORD PTR [r9+192]
vpshufd ymm3, ymm0, 245
vpshufd ymm7, ymm1, 245
vpmuldq ymm4, ymm1, ymm0
vpmuldq ymm0, ymm7, ymm0
vpshufd ymm4, ymm4, 245
vpblendd ymm0, ymm4, ymm0, 170
vpmulld ymm3, ymm1, ymm3
vpmulld ymm0, ymm0, ymm15
vpsubd ymm3, ymm3, ymm0
vpaddd ymm0, ymm3, ymm15
vpminud ymm3, ymm3, ymm0
vpsubd ymm0, ymm3, ymm15
vpminud ymm3, ymm3, ymm0
vpsubd ymm6, ymm6, ymm15
vpaddd ymm0, ymm6, ymm15
vpminud ymm6, ymm6, ymm0
vpsubd ymm0, ymm6, ymm15
vpminud ymm0, ymm6, ymm0
vpaddd ymm6, ymm2, ymm15
vpminud ymm6, ymm2, ymm6
vpsubd ymm2, ymm6, ymm15
vpminud ymm6, ymm6, ymm2
vpaddd ymm2, ymm5, ymm15
vpminud ymm5, ymm5, ymm2
vpsubd ymm2, ymm5, ymm15
vpminud ymm2, ymm5, ymm2
vmovdqu YMMWORD PTR [rdi+0], ymm3
vmovdqu YMMWORD PTR [rdi+256], ymm0
vmovdqu YMMWORD PTR [rdi+512], ymm6
vmovdqu YMMWORD PTR [rdi+768], ymm2
add rdi,32
sub rcx,1
jne i26_b
vzeroupper
ret
.globl i26z
.p2align 6
i26z:
lea r9,[rip+i26z_t]
vmovdqu ymm15,[r9]
vmovdqu ymm14,[r9+32]
push rdi
lea r8,[r9+224]
mov ecx,4
i26z_a:
vmovdqu ymm0, YMMWORD PTR [rdi+0]
vmovdqu ymm1, YMMWORD PTR [rdi+32]
vmovdqu ymm2, YMMWORD PTR [rdi+64]
vmovdqu ymm3, YMMWORD PTR [rdi+160]
vmovdqu ymm4, YMMWORD PTR [rdi+96]
vmovdqu ymm5, YMMWORD PTR [rdi+128]
vmovdqu ymm6, YMMWORD PTR [rdi+192]
vmovdqu ymm7, YMMWORD PTR [rdi+224]
vmovdqu ymm8, YMMWORD PTR [r8+32]
vmovdqu ymm9, YMMWORD PTR [r8+160]
vmovdqu ymm10, YMMWORD PTR [r8+96]
vmovdqu ymm11, YMMWORD PTR [r8+224]
vmovdqu ymm12, YMMWORD PTR [r8+0]
vmovdqu ymm13, YMMWORD PTR [r8+64]
vpslldq ymm14, ymm1, 4
vpblendd ymm14, ymm0, ymm14, 170
vpsrldq ymm0, ymm0, 4
vpblendd ymm1, ymm0, ymm1, 170
vpsrldq ymm0, ymm2, 4
vpblendd ymm0, ymm0, ymm4, 170
vpslldq ymm4, ymm4, 4
vpblendd ymm2, ymm2, ymm4, 170
vpsrldq ymm4, ymm5, 4
vpblendd ymm4, ymm4, ymm3, 170
vpslldq ymm3, ymm3, 4
vpblendd ymm5, ymm5, ymm3, 170
vpsrldq ymm3, ymm6, 4
vpblendd ymm3, ymm3, ymm7, 170
vpslldq ymm7, ymm7, 4
vpblendd ymm6, ymm6, ymm7, 170
vpsubd ymm7, ymm1, ymm14
vpmulld ymm12, ymm7, ymm12
vpaddd ymm14, ymm14, ymm1
vpshufd ymm1, ymm8, 245
vpmuldq ymm8, ymm7, ymm8
vpshufd ymm7, ymm7, 245
vpmuldq ymm1, ymm7, ymm1
vmovdqu ymm7, YMMWORD PTR [r8+128]
vpshufd ymm8, ymm8, 245
vpblendd ymm1, ymm8, ymm1, 170
vpshufd ymm8, ymm10, 245
vpmulld ymm1, ymm1, ymm15
vpsubd ymm12, ymm12, ymm1
vpsubd ymm1, ymm0, ymm2
vpmuldq ymm10, ymm1, ymm10
vpaddd ymm0, ymm2, ymm0
vpmulld ymm13, ymm1, ymm13
vpshufd ymm1, ymm1, 245
vpmuldq ymm1, ymm1, ymm8
vpsubd ymm8, ymm4, ymm5
vpshufd ymm10, ymm10, 245
vpblendd ymm1, ymm10, ymm1, 170
vmovdqu ymm10, YMMWORD PTR [r8+192]
vpshufd ymm2, ymm8, 245
vpmulld ymm7, ymm8, ymm7
vpmuldq ymm8, ymm8, ymm9
vpaddd ymm4, ymm5, ymm4
vpshufd ymm9, ymm9, 245
vpmuldq ymm9, ymm2, ymm9
vpshufd ymm2, ymm11, 245
vpsubd ymm5, ymm3, ymm6
vpshufd ymm8, ymm8, 245
vpmuldq ymm11, ymm5, ymm11
vpblendd ymm9, ymm8, ymm9, 170
vpmulld ymm1, ymm1, ymm15
vpaddd ymm6, ymm6, ymm3
vpmulld ymm9, ymm9, ymm15
vpshufd ymm11, ymm11, 245
vpmulld ymm10, ymm5, ymm10
vpshufd ymm5, ymm5, 245
vpmuldq ymm2, ymm5, ymm2
vpsubd ymm13, ymm13, ymm1
vpblendd ymm2, ymm11, ymm2, 170
vpsubd ymm9, ymm7, ymm9
vpslldq ymm7, ymm12, 4
vpblendd ymm7, ymm14, ymm7, 170
vpsrldq ymm14, ymm14, 4
vpblendd ymm12, ymm14, ymm12, 170
vpmulld ymm2, ymm2, ymm15
vpslldq ymm14, ymm13, 4
vpsubd ymm10, ymm10, ymm2
vpblendd ymm14, ymm0, ymm14, 170
vpsrldq ymm0, ymm0, 4
vpblendd ymm13, ymm0, ymm13, 170
vmovdqu ymm0, YMMWORD PTR [r8+256]
vpsrldq ymm2, ymm4, 4
vpblendd ymm2, ymm2, ymm9, 170
vpslldq ymm9, ymm9, 4
vpblendd ymm4, ymm4, ymm9, 170
vpsrldq ymm9, ymm6, 4
vpblendd ymm9, ymm9, ymm10, 170
vpslldq ymm10, ymm10, 4
vpblendd ymm6, ymm6, ymm10, 170
vmovdqu ymm10, YMMWORD PTR [r8+320]
vperm2i128 ymm11, ymm7, ymm12, 49
vperm2i128 ymm12, ymm7, ymm12, 32
vmovdqu ymm7, YMMWORD PTR [r8+384]
vperm2i128 ymm1, ymm14, ymm13, 32
vperm2i128 ymm13, ymm14, ymm13, 49
vmovdqu ymm14, YMMWORD PTR [r8+448]
vperm2i128 ymm5, ymm4, ymm2, 32
vperm2i128 ymm2, ymm4, ymm2, 49
vpunpckhqdq ymm4, ymm12, ymm11
vpunpcklqdq ymm11, ymm12, ymm11
vpsubd ymm12, ymm4, ymm11
vpunpcklqdq ymm3, ymm1, ymm13
vpunpckhqdq ymm1, ymm1, ymm13
vperm2i128 ymm13, ymm6, ymm9, 32
vperm2i128 ymm6, ymm6, ymm9, 49
vpshufd ymm9, ymm12, 245
vpaddd ymm11, ymm11, ymm4
vpmuldq ymm9, ymm9, ymm0
vpunpcklqdq ymm4, ymm5, ymm2
vpunpckhqdq ymm5, ymm5, ymm2
vpsubd ymm2, ymm1, ymm3
vpmuldq ymm8, ymm12, ymm0
vpshufd ymm0, ymm0, 245
vpaddd ymm1, ymm3, ymm1
vpmulld ymm12, ymm12, ymm0
vpshufd ymm8, ymm8, 245
vpblendd ymm9, ymm8, ymm9, 170
vpshufd ymm8, ymm2, 245
vpmulld ymm9, ymm9, ymm15
vpmuldq ymm8, ymm8, ymm10
vpsubd ymm0, ymm5, ymm4
vpunpcklqdq ymm3, ymm13, ymm6
vpunpckhqdq ymm6, ymm13, ymm6
vpmuldq ymm13, ymm2, ymm10
vpshufd ymm10, ymm10, 245
vpshufd ymm13, ymm13, 245
vpaddd ymm4, ymm4, ymm5
vpmulld ymm10, ymm2, ymm10
vpsubd ymm9, ymm12, ymm9
vpmuldq ymm12, ymm0, ymm7
vpblendd ymm13, ymm13, ymm8, 170
vpsubd ymm8, ymm6, ymm3
vpshufd ymm2, ymm0, 245
vpmuldq ymm2, ymm2, ymm7
vpaddd ymm3, ymm3, ymm6
vpshufd ymm7, ymm7, 245
vpshufd ymm12, ymm12, 245
vpmulld ymm7, ymm0, ymm7
vpshufd ymm0, ymm8, 245
vpmulld ymm13, ymm13, ymm15
vpmuldq ymm0, ymm0, ymm14
vpblendd ymm12, ymm12, ymm2, 170
vmovdqu ymm2, YMMWORD PTR [r8+288]
vpsubd ymm13, ymm10, ymm13
vpmuldq ymm10, ymm8, ymm14
vpmulld ymm12, ymm12, ymm15
vpshufd ymm14, ymm14, 245
vpmulld ymm8, ymm8, ymm14
vmovdqu ymm14, YMMWORD PTR [r8+352]
vpshufd ymm10, ymm10, 245
vpblendd ymm0, ymm10, ymm0, 170
vpsubd ymm7, ymm7, ymm12
vpmulld ymm0, ymm0, ymm15
vmovdqu ymm12, YMMWORD PTR [r8+416]
vpunpcklqdq ymm10, ymm11, ymm9
vpsubd ymm0, ymm8, ymm0
vpunpckhqdq ymm9, ymm11, ymm9
vpunpcklqdq ymm11, ymm1, ymm13
vpunpckhqdq ymm13, ymm1, ymm13
vmovdqu ymm1, YMMWORD PTR [r8+480]
vpsubd ymm8, ymm9, ymm10
vpsubd ymm6, ymm13, ymm11
vpaddd ymm10, ymm10, ymm9
vpshufd ymm9, ymm8, 245
vpaddd ymm11, ymm11, ymm13
vpmuldq ymm9, ymm9, ymm2
vpmuldq ymm13, ymm8, ymm2
vpshufd ymm2, ymm2, 245
vpshufd ymm5, ymm6, 245
vpmulld ymm2, ymm8, ymm2
vpmuldq ymm5, ymm5, ymm14
vpshufd ymm13, ymm13, 245
vpblendd ymm9, ymm13, ymm9, 170
vpunpckhqdq ymm13, ymm4, ymm7
vpunpcklqdq ymm4, ymm4, ymm7
vpmuldq ymm7, ymm6, ymm14
vpshufd ymm14, ymm14, 245
vpmulld ymm14, ymm6, ymm14
vpsubd ymm6, ymm13, ymm4
vpshufd ymm8, ymm6, 245
vpshufd ymm7, ymm7, 245
vpmuldq ymm8, ymm8, ymm12
vpmulld ymm9, ymm9, ymm15
vpaddd ymm4, ymm4, ymm13
vpblendd ymm5, ymm7, ymm5, 170
vpsubd ymm9, ymm2, ymm9
vpmuldq ymm2, ymm6, ymm12
vpunpckhqdq ymm7, ymm3, ymm0
vpunpcklqdq ymm3, ymm3, ymm0
vpshufd ymm2, ymm2, 245
vpshufd ymm12, ymm12, 245
vpsubd ymm0, ymm7, ymm3
vpmulld ymm12, ymm6, ymm12
vpblendd ymm2, ymm2, ymm8, 170
vpaddd ymm7, ymm3, ymm7
vpmulld ymm2, ymm2, ymm15
vpmulld ymm5, ymm5, ymm15
vpsubd ymm5, ymm14, ymm5
vpmuldq ymm14, ymm0, ymm1
vpsubd ymm12, ymm12, ymm2
vpshufd ymm2, ymm0, 245
vpmuldq ymm2, ymm2, ymm1
vpshufd ymm14, ymm14, 245
vpblendd ymm14, ymm14, ymm2, 170
vpshufd ymm1, ymm1, 245
vpmulld ymm1, ymm0, ymm1
vperm2i128 ymm0, ymm10, ymm9, 49
vperm2i128 ymm10, ymm10, ymm9, 32
vmovdqu ymm9, YMMWORD PTR [r8+512]
vpmulld ymm14, ymm14, ymm15
vperm2i128 ymm2, ymm11, ymm5, 49
vperm2i128 ymm5, ymm11, ymm5, 32
vpsubd ymm14, ymm1, ymm14
vmovdqu ymm1, YMMWORD PTR [r8+576]
vmovdqu ymm11, YMMWORD PTR [r8+544]
vmovdqu ymm3, YMMWORD PTR [r8+608]
vperm2i128 ymm8, ymm4, ymm12, 49
vperm2i128 ymm12, ymm4, ymm12, 32
vperm2i128 ymm4, ymm7, ymm14, 32
vperm2i128 ymm14, ymm7, ymm14, 49
vpsubd ymm7, ymm0, ymm10
vpaddd ymm10, ymm10, ymm0
vpsubd ymm0, ymm2, ymm5
vpaddd ymm2, ymm5, ymm2
vpshufd ymm5, ymm0, 245
vpshufd ymm6, ymm7, 245
vpmuldq ymm5, ymm5, ymm11
vpmuldq ymm6, ymm6, ymm9
vpsubd ymm13, ymm8, ymm12
vpaddd ymm12, ymm12, ymm8
vpmuldq ymm8, ymm7, ymm9
vpshufd ymm9, ymm9, 245
vpmulld ymm9, ymm7, ymm9
vpshufd ymm7, ymm13, 245
vpmuldq ymm7, ymm7, ymm1
vpshufd ymm8, ymm8, 245
vpblendd ymm6, ymm8, ymm6, 170
vpmuldq ymm8, ymm13, ymm1
vpshufd ymm1, ymm1, 245
vpshufd ymm8, ymm8, 245
vpblendd ymm7, ymm8, ymm7, 170
vpmulld ymm13, ymm13, ymm1
vpmuldq ymm1, ymm0, ymm11
vpshufd ymm11, ymm11, 245
vpshufd ymm1, ymm1, 245
vpblendd ymm1, ymm1, ymm5, 170
vpsubd ymm5, ymm14, ymm4
vpmulld ymm11, ymm0, ymm11
vpaddd ymm4, ymm4, ymm14
vpmulld ymm6, ymm6, ymm15
vpmulld ymm7, ymm7, ymm15
vpshufd ymm14, ymm5, 245
vpmuldq ymm14, ymm14, ymm3
vpmuldq ymm0, ymm5, ymm3
vpsubd ymm9, ymm9, ymm6
vpshufd ymm3, ymm3, 245
vpmulld ymm1, ymm1, ymm15
vpshufd ymm0, ymm0, 245
vpmulld ymm3, ymm5, ymm3
vpblendd ymm14, ymm0, ymm14, 170
vpsubd ymm11, ymm11, ymm1
vpsubd ymm13, ymm13, ymm7
vmovdqu ymm7, YMMWORD PTR [r8+640]
vmovdqu ymm1, YMMWORD PTR [r8+672]
vpmulld ymm14, ymm14, ymm15
vpsubd ymm0, ymm2, ymm10
vpsubd ymm5, ymm4, ymm12
vpaddd ymm4, ymm12, ymm4
vpsubd ymm14, ymm3, ymm14
vpaddd ymm10, ymm10, ymm2
vpsubd ymm2, ymm11, ymm9
vpshufd ymm3, ymm0, 245
vpaddd ymm11, ymm9, ymm11
vpmuldq ymm3, ymm3, ymm7
vpshufd ymm9, ymm5, 245
vpmuldq ymm9, ymm9, ymm1
vpshufd ymm12, ymm2, 245
vpmuldq ymm12, ymm12, ymm7
vpsubd ymm6, ymm14, ymm13
vpaddd ymm14, ymm13, ymm14
vpmuldq ymm13, ymm2, ymm7
vpmuldq ymm8, ymm5, ymm1
vpshufd ymm13, ymm13, 245
vpshufd ymm8, ymm8, 245
vpblendd ymm12, ymm13, ymm12, 170
vpmuldq ymm13, ymm0, ymm7
vpshufd ymm13, ymm13, 245
vpshufd ymm7, ymm7, 245
vpblendd ymm9, ymm8, ymm9, 170
vpmulld ymm2, ymm2, ymm7
vpblendd ymm13, ymm13, ymm3, 170
vpmulld ymm7, ymm0, ymm7
vpmulld ymm12, ymm12, ymm15
vpmuldq ymm0, ymm6, ymm1
vpmulld ymm13, ymm13, ymm15
vpshufd ymm0, ymm0, 245
vpshufd ymm3, ymm6, 245
vpmuldq ymm3, ymm3, ymm1
vpmulld ymm9, ymm9, ymm15
vpblendd ymm3, ymm0, ymm3, 170
vpshufd ymm1, ymm1, 245
vpmulld ymm5, ymm5, ymm1
vpmulld ymm6, ymm6, ymm1
vpsubd ymm12, ymm2, ymm12
vpsubd ymm9, ymm5, ymm9
vpsubd ymm13, ymm7, ymm13
vpmulld ymm3, ymm3, ymm15
vmovdqu ymm7, YMMWORD PTR [r8+704]
vpsubd ymm6, ymm6, ymm3
vpsubd ymm3, ymm14, ymm11
vpsubd ymm5, ymm4, ymm10
vpaddd ymm4, ymm10, ymm4
vpshufd ymm10, ymm5, 245
vpshufd ymm2, ymm3, 245
vpaddd ymm11, ymm11, ymm14
vpmuldq ymm2, ymm2, ymm7
vpmuldq ymm10, ymm10, ymm7
vpsubd ymm14, ymm9, ymm13
vpmuldq ymm1, ymm5, ymm7
vpshufd ymm0, ymm14, 245
vpmuldq ymm0, ymm0, ymm7
vpshufd ymm1, ymm1, 245
vpaddd ymm13, ymm13, ymm9
vpmuldq ymm9, ymm3, ymm7
vpsubd ymm8, ymm6, ymm12
vpblendd ymm10, ymm1, ymm10, 170
vpaddd ymm6, ymm12, ymm6
vpshufd ymm12, ymm8, 245
vpshufd ymm9, ymm9, 245
vpblendd ymm9, ymm9, ymm2, 170
vpmuldq ymm12, ymm12, ymm7
vpmuldq ymm2, ymm8, ymm7
vpmuldq ymm1, ymm14, ymm7
vpshufd ymm7, ymm7, 245
vpmulld ymm14, ymm14, ymm7
vpmulld ymm5, ymm5, ymm7
vpshufd ymm2, ymm2, 245
vmovdqu YMMWORD PTR [rdi+64], ymm13
vpmulld ymm3, ymm3, ymm7
vpmulld ymm7, ymm8, ymm7
vpshufd ymm1, ymm1, 245
vpblendd ymm12, ymm2, ymm12, 170
vpmulld ymm9, ymm9, ymm15
vpblendd ymm1, ymm1, ymm0, 170
vpmulld ymm10, ymm10, ymm15
vpmulld ymm1, ymm1, ymm15
vpsubd ymm5, ymm5, ymm10
vpmulld ymm12, ymm12, ymm15
vpsubd ymm9, ymm3, ymm9
vmovdqu YMMWORD PTR [rdi+32], ymm11
vpsubd ymm1, ymm14, ymm1
vmovdqu YMMWORD PTR [rdi+96], ymm6
vpsubd ymm12, ymm7, ymm12
vmovdqu YMMWORD PTR [rdi+0], ymm4
vmovdqu YMMWORD PTR [rdi+128], ymm5
vmovdqu YMMWORD PTR [rdi+160], ymm9
vmovdqu YMMWORD PTR [rdi+192], ymm1
vmovdqu YMMWORD PTR [rdi+224], ymm12
add rdi,256
add rsi,256
add rdx,256
add r8,736
sub rcx,1
jne i26z_a
pop rdi
mov ecx,8
i26z_b:
vmovdqu ymm0, YMMWORD PTR [rdi+0]
vmovdqu ymm1, YMMWORD PTR [rdi+256]
vmovdqu ymm2, YMMWORD PTR [rdi+512]
vmovdqu ymm3, YMMWORD PTR [rdi+768]
vmovdqu ymm4, YMMWORD PTR [r9+64]
vmovdqu ymm5, YMMWORD PTR [r9+96]
vmovdqu ymm6, YMMWORD PTR [r9+128]
vmovdqu ymm7, YMMWORD PTR [r9+160]
vmovdqu ymm8, YMMWORD PTR [r9+192]
vpsubd ymm9, ymm1, ymm0
vpaddd ymm1, ymm0, ymm1
vpsubd ymm0, ymm3, ymm2
vpaddd ymm2, ymm2, ymm3
vpshufd ymm3, ymm9, 245
vpmuldq ymm10, ymm9, ymm4
vpshufd ymm11, ymm4, 245
vpmuldq ymm4, ymm3, ymm4
vpmulld ymm9, ymm9, ymm11
vpshufd ymm11, ymm5, 245
vpshufd ymm3, ymm0, 245
vpmuldq ymm12, ymm0, ymm5
vpmuldq ymm5, ymm3, ymm5
vpmulld ymm0, ymm0, ymm11
vpsubd ymm11, ymm2, ymm1
vpaddd ymm1, ymm1, ymm2
vpshufd ymm2, ymm6, 245
vpshufd ymm10, ymm10, 245
vpshufd ymm3, ymm7, 245
vpshufd ymm13, ymm11, 245
vpmuldq ymm14, ymm11, ymm6
vpmulld ymm11, ymm11, ymm2
vpmuldq ymm13, ymm13, ymm6
vpblendd ymm4, ymm10, ymm4, 170
vpshufd ymm12, ymm12, 245
vpshufd ymm10, ymm1, 245
vpmuldq ymm6, ymm1, ymm8
vpmuldq ymm10, ymm10, ymm8
vpshufd ymm8, ymm8, 245
vpblendd ymm5, ymm12, ymm5, 170
vpmulld ymm4, ymm4, ymm15
vpmulld ymm8, ymm1, ymm8
vpmulld ymm5, ymm5, ymm15
vpshufd ymm14, ymm14, 245
vpshufd ymm6, ymm6, 245
vpblendd ymm13, ymm14, ymm13, 170
vpblendd ymm10, ymm6, ymm10, 170
vpsubd ymm9, ymm9, ymm4
vpmulld ymm13, ymm13, ymm15
vpmulld ymm10, ymm10, ymm15
vpsubd ymm5, ymm0, ymm5
vpsubd ymm0, ymm5, ymm9
vpsubd ymm13, ymm11, ymm13
vpaddd ymm9, ymm9, ymm5
vpsubd ymm8, ymm8, ymm10
vpshufd ymm10, ymm0, 245
vpmulld ymm3, ymm0, ymm3
vpmuldq ymm0, ymm0, ymm7
vpmuldq ymm7, ymm10, ymm7
vpsubd ymm9, ymm9, ymm15
vpaddd ymm10, ymm8, ymm15
vpaddd ymm5, ymm13, ymm15
vpminud ymm8, ymm8, ymm10
vpminud ymm5, ymm13, ymm5
vpshufd ymm0, ymm0, 245
vpaddd ymm13, ymm9, ymm15
vpminud ymm9, ymm9, ymm13
vpsubd ymm13, ymm8, ymm15
vpsubd ymm10, ymm5, ymm15
vpminud ymm5, ymm5, ymm10
vpblendd ymm7, ymm0, ymm7, 170
vpminud ymm8, ymm8, ymm13
vpmulld ymm7, ymm7, ymm15
vpsubd ymm13, ymm9, ymm15
vmovdqu YMMWORD PTR [rdi+512], ymm5
vmovdqu YMMWORD PTR [rdi+0], ymm8
vpminud ymm13, ymm9, ymm13
vmovdqu YMMWORD PTR [rdi+256], ymm13
vpsubd ymm3, ymm3, ymm7
vpaddd ymm7, ymm3, ymm15
vpminud ymm3, ymm3, ymm7
vpsubd ymm7, ymm3, ymm15
vpminud ymm7, ymm3, ymm7
vmovdqu YMMWORD PTR [rdi+768], ymm7
add rdi,32
sub rcx,1
jne i26z_b
vzeroupper
ret
.globl r5
.p2align 6
r5:
lea r9,[rip+r5_t]
vmovdqu ymm15,[r9]
vmovdqu ymm14,[r9+32]
push rdi
lea r8,[r9+224]
mov ecx,4
r5_a:
vmovdqu ymm0, YMMWORD PTR [rsi+0]
vmovdqu ymm1, YMMWORD PTR [rdx+0]
vpshufd ymm2, ymm0, 245
vpshufd ymm3, ymm1, 245
vpmuludq ymm1, ymm0, ymm1
vpmuludq ymm2, ymm2, ymm3
vmovdqu ymm3, YMMWORD PTR [rsi+1024]
vmovdqu ymm0, YMMWORD PTR [rdx+1024]
vpshufd ymm4, ymm3, 245
vpshufd ymm5, ymm0, 245
vpmuludq ymm0, ymm3, ymm0
vpmuludq ymm4, ymm4, ymm5
vpaddq ymm1, ymm1, ymm0
vpaddq ymm4, ymm2, ymm4
vmovdqu ymm2, YMMWORD PTR [rsi+2048]
vmovdqu ymm0, YMMWORD PTR [rdx+2048]
vpshufd ymm5, ymm2, 245
vpshufd ymm3, ymm0, 245
vpmuludq ymm0, ymm2, ymm0
vpmuludq ymm5, ymm5, ymm3
vpaddq ymm0, ymm1, ymm0
vpaddq ymm5, ymm4, ymm5
vmovdqu ymm4, YMMWORD PTR [rsi+3072]
vmovdqu ymm1, YMMWORD PTR [rdx+3072]
vpshufd ymm3, ymm4, 245
vpshufd ymm2, ymm1, 245
vpmuludq ymm4, ymm4, ymm1
vpmuludq ymm3, ymm3, ymm2
vpaddq ymm4, ymm0, ymm4
vpaddq ymm3, ymm5, ymm3
vmovdqu ymm5, YMMWORD PTR [rsi+4096]
vmovdqu ymm0, YMMWORD PTR [rdx+4096]
vpshufd ymm2, ymm5, 245
vpshufd ymm1, ymm0, 245
vpmuludq ymm5, ymm5, ymm0
vpmuludq ymm2, ymm2, ymm1
vpaddq ymm4, ymm4, ymm5
vpaddq ymm3, ymm3, ymm2
vpaddq ymm2, ymm4, ymm3
vpsubq ymm4, ymm3, ymm4
vpmuludq ymm3, ymm2, ymm14
vpmuldq ymm3, ymm3, ymm15
vpsubq ymm3, ymm2, ymm3
vpshufd ymm3, ymm3, 245
vpmuludq ymm2, ymm4, ymm14
vpmuldq ymm2, ymm2, ymm15
vpsubq ymm4, ymm4, ymm2
vpshufd ymm4, ymm4, 245
vmovdqu ymm2, YMMWORD PTR [r8+0]
vpmuldq ymm2, ymm4, ymm2
vpmuludq ymm4, ymm2, ymm14
vpmuldq ymm4, ymm4, ymm15
vpsubq ymm2, ymm2, ymm4
vpblendd ymm3, ymm3, ymm2, 170
vmovdqu ymm2, YMMWORD PTR [rsi+32]
vmovdqu ymm4, YMMWORD PTR [rdx+32]
vpshufd ymm5, ymm2, 245
vpshufd ymm1, ymm4, 245
vpmuludq ymm4, ymm2, ymm4
vpmuludq ymm5, ymm5, ymm1
vmovdqu ymm1, YMMWORD PTR [rsi+1056]
vmovdqu ymm2, YMMWORD PTR [rdx+1056]
vpshufd ymm0, ymm1, 245
vpshufd ymm6, ymm2, 245
vpmuludq ymm2, ymm1, ymm2
vpmuludq ymm6, ymm0, ymm6
vpaddq ymm4, ymm4, ymm2
vpaddq ymm5, ymm5, ymm6
vmovdqu ymm6, YMMWORD PTR [rsi+2080]
vmovdqu ymm2, YMMWORD PTR [rdx+2080]
vpshufd ymm0, ymm6, 245
vpshufd ymm1, ymm2, 245
vpmuludq ymm2, ymm6, ymm2
vpmuludq ymm1, ymm0, ymm1
vpaddq ymm2, ymm4, ymm2
vpaddq ymm1, ymm5, ymm1
vmovdqu ymm5, YMMWORD PTR [rsi+3104]
vmovdqu ymm4, YMMWORD PTR [rdx+3104]
vpshufd ymm0, ymm5, 245
vpshufd ymm6, ymm4, 245
vpmuludq ymm4, ymm5, ymm4
vpmuludq ymm0, ymm0, ymm6
vpaddq ymm4, ymm2, ymm4
vpaddq ymm0, ymm1, ymm0
vmovdqu ymm1, YMMWORD PTR [rsi+4128]
vmovdqu ymm2, YMMWORD PTR [rdx+4128]
vpshufd ymm6, ymm1, 245
vpshufd ymm5, ymm2, 245
vpmuludq ymm2, ymm1, ymm2
vpmuludq ymm5, ymm6, ymm5
vpaddq ymm4, ymm4, ymm2
vpaddq ymm5, ymm0, ymm5
vpaddq ymm0, ymm4, ymm5
vpsubq ymm4, ymm5, ymm4
vpmuludq ymm5, ymm0, ymm14
vpmuldq ymm5, ymm5, ymm15
vpsubq ymm5, ymm0, ymm5
vpshufd ymm5, ymm5, 245
vpmuludq ymm0, ymm4, ymm14
vpmuldq ymm0, ymm0, ymm15
vpsubq ymm4, ymm4, ymm0
vpshufd ymm4, ymm4, 245
vmovdqu ymm0, YMMWORD PTR [r8+32]
vpmuldq ymm0, ymm4, ymm0
vpmuludq ymm4, ymm0, ymm14
vpmuldq ymm4, ymm4, ymm15
vpsubq ymm4, ymm0, ymm4
vpblendd ymm4, ymm5, ymm4, 170
vmovdqu ymm5, YMMWORD PTR [rsi+64]
vmovdqu ymm0, YMMWORD PTR [rdx+64]
vpshufd ymm2, ymm5, 245
vpshufd ymm6, ymm0, 245
vpmuludq ymm5, ymm5, ymm0
vpmuludq ymm2, ymm2, ymm6
vmovdqu ymm6, YMMWORD PTR [rsi+1088]
vmovdqu ymm0, YMMWORD PTR [rdx+1088]
vpshufd ymm1, ymm6, 245
vpshufd ymm7, ymm0, 245
vpmuludq ymm6, ymm6, ymm0
vpmuludq ymm1, ymm1, ymm7
vpaddq ymm6, ymm5, ymm6
vpaddq ymm2, ymm2, ymm1
vmovdqu ymm1, YMMWORD PTR [rsi+2112]
vmovdqu ymm5, YMMWORD PTR [rdx+2112]
vpshufd ymm7, ymm1, 245
vpshufd ymm0, ymm5, 245
vpmuludq ymm1, ymm1, ymm5
vpmuludq ymm7, ymm7, ymm0
vpaddq ymm6, ymm6, ymm1
vpaddq ymm7, ymm2, ymm7
vmovdqu ymm2, YMMWORD PTR [rsi+3136]
vmovdqu ymm1, YMMWORD PTR [rdx+3136]
vpshufd ymm0, ymm2, 245
vpshufd ymm5, ymm1, 245
vpmuludq ymm2, ymm2, ymm1
vpmuludq ymm5, ymm0, ymm5
vpaddq ymm2, ymm6, ymm2
vpaddq ymm5, ymm7, ymm5
vmovdqu ymm7, YMMWORD PTR [rsi+4160]
vmovdqu ymm6, YMMWORD PTR [rdx+4160]
vpshufd ymm0, ymm7, 245
vpshufd ymm1, ymm6, 245
vpmuludq ymm6, ymm7, ymm6
vpmuludq ymm0, ymm0, ymm1
vpaddq ymm2, ymm2, ymm6
vpaddq ymm0, ymm5, ymm0
vpaddq ymm5, ymm2, ymm0
vpsubq ymm2, ymm0, ymm2
vpmuludq ymm0, ymm5, ymm14
vpmuldq ymm0, ymm0, ymm15
vpsubq ymm5, ymm5, ymm0
vpshufd ymm5, ymm5, 245
vpmuludq ymm0, ymm2, ymm14
vpmuldq ymm0, ymm0, ymm15
vpsubq ymm0, ymm2, ymm0
vpshufd ymm0, ymm0, 245
vmovdqu ymm2, YMMWORD PTR [r8+64]
vpmuldq ymm2, ymm0, ymm2
vpmuludq ymm0, ymm2, ymm14
vpmuldq ymm0, ymm0, ymm15
vpsubq ymm0, ymm2, ymm0
vpblendd ymm5, ymm5, ymm0, 170
vmovdqu ymm0, YMMWORD PTR [rsi+96]
vmovdqu ymm2, YMMWORD PTR [rdx+96]
vpshufd ymm6, ymm0, 245
vpshufd ymm1, ymm2, 245
vpmuludq ymm2, ymm0, ymm2
vpmuludq ymm1, ymm6, ymm1
vmovdqu ymm6, YMMWORD PTR [rsi+1120]
vmovdqu ymm0, YMMWORD PTR [rdx+1120]
vpshufd ymm7, ymm6, 245
vpshufd ymm8, ymm0, 245
vpmuludq ymm0, ymm6, ymm0
vpmuludq ymm7, ymm7, ymm8
vpaddq ymm0, ymm2, ymm0
vpaddq ymm7, ymm1, ymm7
vmovdqu ymm1, YMMWORD PTR [rsi+2144]
vmovdqu ymm2, YMMWORD PTR [rdx+2144]
vpshufd ymm8, ymm1, 245
vpshufd ymm6, ymm2, 245
vpmuludq ymm1, ymm1, ymm2
vpmuludq ymm6, ymm8, ymm6
vpaddq ymm0, ymm0, ymm1
vpaddq ymm7, ymm7, ymm6
vmovdqu ymm6, YMMWORD PTR [rsi+3168]
vmovdqu ymm1, YMMWORD PTR [rdx+3168]
vpshufd ymm8, ymm6, 245
vpshufd ymm2, ymm1, 245
vpmuludq ymm1, ymm6, ymm1
vpmuludq ymm8, ymm8, ymm2
vpaddq ymm0, ymm0, ymm1
vpaddq ymm7, ymm7, ymm8
vmovdqu ymm8, YMMWORD PTR [rsi+4192]
vmovdqu ymm1, YMMWORD PTR [rdx+4192]
vpshufd ymm2, ymm8, 245
vpshufd ymm6, ymm1, 245
vpmuludq ymm1, ymm8, ymm1
vpmuludq ymm2, ymm2, ymm6
vpaddq ymm0, ymm0, ymm1
vpaddq ymm7, ymm7, ymm2
vpaddq ymm2, ymm0, ymm7
vpsubq ymm0, ymm7, ymm0
vpmuludq ymm7, ymm2, ymm14
vpmuldq ymm7, ymm7, ymm15
vpsubq ymm2, ymm2, ymm7
vpshufd ymm2, ymm2, 245
vpmuludq ymm7, ymm0, ymm14
vpmuldq ymm7, ymm7, ymm15
vpsubq ymm7, ymm0, ymm7
vpshufd ymm7, ymm7, 245
vmovdqu ymm0, YMMWORD PTR [r8+96]
vpmuldq ymm0, ymm7, ymm0
vpmuludq ymm7, ymm0, ymm14
vpmuldq ymm7, ymm7, ymm15
vpsubq ymm7, ymm0, ymm7
vpblendd ymm2, ymm2, ymm7, 170
vmovdqu ymm7, YMMWORD PTR [rsi+128]
vmovdqu ymm0, YMMWORD PTR [rdx+128]
vpshufd ymm1, ymm7, 245
vpshufd ymm6, ymm0, 245
vpmuludq ymm0, ymm7, ymm0
vpmuludq ymm1, ymm1, ymm6
vmovdqu ymm6, YMMWORD PTR [rsi+1152]
vmovdqu ymm7, YMMWORD PTR [rdx+1152]
vpshufd ymm8, ymm6, 245
vpshufd ymm9, ymm7, 245
vpmuludq ymm7, ymm6, ymm7
vpmuludq ymm8, ymm8, ymm9
vpaddq ymm0, ymm0, ymm7
vpaddq ymm1, ymm1, ymm8
vmovdqu ymm8, YMMWORD PTR [rsi+2176]
vmovdqu ymm7, YMMWORD PTR [rdx+2176]
vpshufd ymm9, ymm8, 245
vpshufd ymm6, ymm7, 245
vpmuludq ymm7, ymm8, ymm7
vpmuludq ymm6, ymm9, ymm6
vpaddq ymm0, ymm0, ymm7
vpaddq ymm1, ymm1, ymm6
vmovdqu ymm6, YMMWORD PTR [rsi+3200]
vmovdqu ymm7, YMMWORD PTR [rdx+3200]
vpshufd ymm9, ymm6, 245
vpshufd ymm8, ymm7, 245
vpmuludq ymm7, ymm6, ymm7
vpmuludq ymm8, ymm9, ymm8
vpaddq ymm0, ymm0, ymm7
vpaddq ymm8, ymm1, ymm8
vmovdqu ymm1, YMMWORD PTR [rsi+4224]
vmovdqu ymm7, YMMWORD PTR [rdx+4224]
vpshufd ymm9, ymm1, 245
vpshufd ymm6, ymm7, 245
vpmuludq ymm1, ymm1, ymm7
vpmuludq ymm9, ymm9, ymm6
vpaddq ymm0, ymm0, ymm1
vpaddq ymm8, ymm8, ymm9
vpaddq ymm9, ymm0, ymm8
vpsubq ymm8, ymm8, ymm0
vpmuludq ymm0, ymm9, ymm14
vpmuldq ymm0, ymm0, ymm15
vpsubq ymm0, ymm9, ymm0
vpshufd ymm0, ymm0, 245
vpmuludq ymm9, ymm8, ymm14
vpmuldq ymm9, ymm9, ymm15
vpsubq ymm9, ymm8, ymm9
vpshufd ymm9, ymm9, 245
vmovdqu ymm8, YMMWORD PTR [r8+128]
vpmuldq ymm8, ymm9, ymm8
vpmuludq ymm9, ymm8, ymm14
vpmuldq ymm9, ymm9, ymm15
vpsubq ymm8, ymm8, ymm9
vpblendd ymm0, ymm0, ymm8, 170
vmovdqu ymm8, YMMWORD PTR [rsi+160]
vmovdqu ymm9, YMMWORD PTR [rdx+160]
vpshufd ymm1, ymm8, 245
vpshufd ymm6, ymm9, 245
vpmuludq ymm9, ymm8, ymm9
vpmuludq ymm1, ymm1, ymm6
vmovdqu ymm6, YMMWORD PTR [rsi+1184]
vmovdqu ymm8, YMMWORD PTR [rdx+1184]
vpshufd ymm7, ymm6, 245
vpshufd ymm10, ymm8, 245
vpmuludq ymm8, ymm6, ymm8
vpmuludq ymm7, ymm7, ymm10
vpaddq ymm8, ymm9, ymm8
vpaddq ymm7, ymm1, ymm7
vmovdqu ymm1, YMMWORD PTR [rsi+2208]
vmovdqu ymm9, YMMWORD PTR [rdx+2208]
vpshufd ymm10, ymm1, 245
vpshufd ymm6, ymm9, 245
vpmuludq ymm1, ymm1, ymm9
vpmuludq ymm10, ymm10, ymm6
vpaddq ymm1, ymm8, ymm1
vpaddq ymm7, ymm7, ymm10
vmovdqu ymm10, YMMWORD PTR [rsi+3232]
vmovdqu ymm8, YMMWORD PTR [rdx+3232]
vpshufd ymm6, ymm10, 245
vpshufd ymm9, ymm8, 245
vpmuludq ymm8, ymm10, ymm8
vpmuludq ymm6, ymm6, ymm9
vpaddq ymm8, ymm1, ymm8
vpaddq ymm7, ymm7, ymm6
vmovdqu ymm6, YMMWORD PTR [rsi+4256]
vmovdqu ymm1, YMMWORD PTR [rdx+4256]
vpshufd ymm9, ymm6, 245
vpshufd ymm10, ymm1, 245
vpmuludq ymm1, ymm6, ymm1
vpmuludq ymm9, ymm9, ymm10
vpaddq ymm1, ymm8, ymm1
vpaddq ymm9, ymm7, ymm9
vpaddq ymm7, ymm1, ymm9
vpsubq ymm1, ymm9, ymm1
vpmuludq ymm9, ymm7, ymm14
vpmuldq ymm9, ymm9, ymm15
vpsubq ymm7, ymm7, ymm9
vpshufd ymm7, ymm7, 245
vpmuludq ymm9, ymm1, ymm14
vpmuldq ymm9, ymm9, ymm15
vpsubq ymm9, ymm1, ymm9
vpshufd ymm9, ymm9, 245
vmovdqu ymm1, YMMWORD PTR [r8+160]
vpmuldq ymm1, ymm9, ymm1
vpmuludq ymm9, ymm1, ymm14
vpmuldq ymm9, ymm9, ymm15
vpsubq ymm9, ymm1, ymm9
vpblendd ymm9, ymm7, ymm9, 170
vmovdqu ymm7, YMMWORD PTR [rsi+192]
vmovdqu ymm1, YMMWORD PTR [rdx+192]
vpshufd ymm8, ymm7, 245
vpshufd ymm10, ymm1, 245
vpmuludq ymm7, ymm7, ymm1
vpmuludq ymm10, ymm8, ymm10
vmovdqu ymm8, YMMWORD PTR [rsi+1216]
vmovdqu ymm1, YMMWORD PTR [rdx+1216]
vpshufd ymm6, ymm8, 245
vpshufd ymm11, ymm1, 245
vpmuludq ymm8, ymm8, ymm1
vpmuludq ymm6, ymm6, ymm11
vpaddq ymm8, ymm7, ymm8
vpaddq ymm6, ymm10, ymm6
vmovdqu ymm10, YMMWORD PTR [rsi+2240]
vmovdqu ymm7, YMMWORD PTR [rdx+2240]
vpshufd ymm11, ymm10, 245
vpshufd ymm1, ymm7, 245
vpmuludq ymm7, ymm10, ymm7
vpmuludq ymm1, ymm11, ymm1
vpaddq ymm8, ymm8, ymm7
vpaddq ymm6, ymm6, ymm1
vmovdqu ymm1, YMMWORD PTR [rsi+3264]
vmovdqu ymm7, YMMWORD PTR [rdx+3264]
vpshufd ymm11, ymm1, 245
vpshufd ymm10, ymm7, 245
vpmuludq ymm1, ymm1, ymm7
vpmuludq ymm11, ymm11, ymm10
vpaddq ymm1, ymm8, ymm1
vpaddq ymm6, ymm6, ymm11
vmovdqu ymm11, YMMWORD PTR [rsi+4288]
vmovdqu ymm8, YMMWORD PTR [rdx+4288]
vpshufd ymm10, ymm11, 245
vpshufd ymm7, ymm8, 245
vpmuludq ymm8, ymm11, ymm8
vpmuludq ymm7, ymm10, ymm7
vpaddq ymm8, ymm1, ymm8
vpaddq ymm6, ymm6, ymm7
vpaddq ymm7, ymm8, ymm6
vpsubq ymm6, ymm6, ymm8
vpmuludq ymm8, ymm7, ymm14
vpmuldq ymm8, ymm8, ymm15
vpsubq ymm8, ymm7, ymm8
vpshufd ymm8, ymm8, 245
vpmuludq ymm7, ymm6, ymm14
vpmuldq ymm7, ymm7, ymm15
vpsubq ymm7, ymm6, ymm7
vpshufd ymm7, ymm7, 245
vmovdqu ymm6, YMMWORD PTR [r8+192]
vpmuldq ymm6, ymm7, ymm6
vpmuludq ymm7, ymm6, ymm14
vpmuldq ymm7, ymm7, ymm15
vpsubq ymm6, ymm6, ymm7
vpblendd ymm8, ymm8, ymm6, 170
vmovdqu ymm6, YMMWORD PTR [rsi+224]
vmovdqu ymm7, YMMWORD PTR [rdx+224]
vpshufd ymm1, ymm6, 245
vpshufd ymm10, ymm7, 245
vpmuludq ymm6, ymm6, ymm7
vpmuludq ymm1, ymm1, ymm10
vmovdqu ymm10, YMMWORD PTR [rsi+1248]
vmovdqu ymm7, YMMWORD PTR [rdx+1248]
vpshufd ymm11, ymm10, 245
vpshufd ymm12, ymm7, 245
vpmuludq ymm10, ymm10, ymm7
vpmuludq ymm12, ymm11, ymm12
vpaddq ymm10, ymm6, ymm10
vpaddq ymm1, ymm1, ymm12
vmovdqu ymm12, YMMWORD PTR [rsi+2272]
vmovdqu ymm6, YMMWORD PTR [rdx+2272]
vpshufd ymm11, ymm12, 245
vpshufd ymm7, ymm6, 245
vpmuludq ymm12, ymm12, ymm6
vpmuludq ymm7, ymm11, ymm7
vpaddq ymm12, ymm10, ymm12
vpaddq ymm1, ymm1, ymm7
vmovdqu ymm7, YMMWORD PTR [rsi+3296]
vmovdqu ymm10, YMMWORD PTR [rdx+3296]
vpshufd ymm11, ymm7, 245
vpshufd ymm6, ymm10, 245
vpmuludq ymm10, ymm7, ymm10
vpmuludq ymm6, ymm11, ymm6
vpaddq ymm10, ymm12, ymm10
vpaddq ymm1, ymm1, ymm6
vmovdqu ymm6, YMMWORD PTR [rsi+4320]
vmovdqu ymm12, YMMWORD PTR [rdx+4320]
vpshufd ymm11, ymm6, 245
vpshufd ymm7, ymm12, 245
vpmuludq ymm12, ymm6, ymm12
vpmuludq ymm11, ymm11, ymm7
vpaddq ymm10, ymm10, ymm12
vpaddq ymm11, ymm1, ymm11
vpaddq ymm1, ymm10, ymm11
vpsubq ymm11, ymm11, ymm10
vpmuludq ymm10, ymm1, ymm14
vpmuldq ymm10, ymm10, ymm15
vpsubq ymm1, ymm1, ymm10
vpshufd ymm1, ymm1, 245
vpmuludq ymm10, ymm11, ymm14
vpmuldq ymm10, ymm10, ymm15
vpsubq ymm10, ymm11, ymm10
vpshufd ymm10, ymm10, 245
vmovdqu ymm11, YMMWORD PTR [r8+224]
vpmuldq ymm10, ymm10, ymm11
vpmuludq ymm11, ymm10, ymm14
vpmuldq ymm11, ymm11, ymm15
vpsubq ymm10, ymm10, ymm11
vpblendd ymm10, ymm1, ymm10, 170
vperm2i128 ymm1, ymm3, ymm4, 32
vperm2i128 ymm4, ymm3, ymm4, 49
vpunpcklqdq ymm3, ymm1, ymm4
vpunpckhqdq ymm4, ymm1, ymm4
vmovdqu ymm1, YMMWORD PTR [r8+256]
vpshufd ymm11, ymm1, 245
vpsubd ymm12, ymm4, ymm3
vpaddd ymm3, ymm3, ymm4
vpshufd ymm4, ymm12, 245
vpmuldq ymm7, ymm12, ymm1
vpmuldq ymm4, ymm4, ymm1
vpshufd ymm7, ymm7, 245
vpblendd ymm7, ymm7, ymm4, 170
vpmulld ymm11, ymm12, ymm11
vpmulld ymm7, ymm7, ymm15
vpsubd ymm7, ymm11, ymm7
vpunpcklqdq ymm11, ymm3, ymm7
vpunpckhqdq ymm7, ymm3, ymm7
vmovdqu ymm3, YMMWORD PTR [r8+288]
vpshufd ymm12, ymm3, 245
vpsubd ymm4, ymm7, ymm11
vpaddd ymm7, ymm11, ymm7
vpshufd ymm11, ymm4, 245
vpmuldq ymm1, ymm4, ymm3
vpmuldq ymm3, ymm11, ymm3
vpshufd ymm1, ymm1, 245
vpblendd ymm3, ymm1, ymm3, 170
vpmulld ymm12, ymm4, ymm12
vpmulld ymm3, ymm3, ymm15
vpsubd ymm12, ymm12, ymm3
vperm2i128 ymm3, ymm7, ymm12, 32
vperm2i128 ymm12, ymm7, ymm12, 49
vperm2i128 ymm7, ymm5, ymm2, 32
vperm2i128 ymm5, ymm5, ymm2, 49
vpunpcklqdq ymm2, ymm7, ymm5
vpunpckhqdq ymm7, ymm7, ymm5
vmovdqu ymm5, YMMWORD PTR [r8+320]
vpshufd ymm4, ymm5, 245
vpsubd ymm1, ymm7, ymm2
vpaddd ymm7, ymm2, ymm7
vpshufd ymm2, ymm1, 245
vpmuldq ymm11, ymm1, ymm5
vpmuldq ymm5, ymm2, ymm5
vpshufd ymm11, ymm11, 245
vpblendd ymm11, ymm11, ymm5, 170
vpmulld ymm1, ymm1, ymm4
vpmulld ymm11, ymm11, ymm15
vpsubd ymm11, ymm1, ymm11
vpunpcklqdq ymm1, ymm7, ymm11
vpunpckhqdq ymm7, ymm7, ymm11
vmovdqu ymm11, YMMWORD PTR [r8+352]
vpshufd ymm4, ymm11, 245
vpsubd ymm5, ymm7, ymm1
vpaddd ymm1, ymm1, ymm7
vpshufd ymm7, ymm5, 245
vpmuldq ymm2, ymm5, ymm11
vpmuldq ymm7, ymm7, ymm11
vpshufd ymm2, ymm2, 245
vpblendd ymm7, ymm2, ymm7, 170
vpmulld ymm4, ymm5, ymm4
vpmulld ymm7, ymm7, ymm15
vpsubd ymm4, ymm4, ymm7
vperm2i128 ymm7, ymm1, ymm4, 32
vperm2i128 ymm1, ymm1, ymm4, 49
vperm2i128 ymm4, ymm0, ymm9, 32
vperm2i128 ymm0, ymm0, ymm9, 49
vpunpcklqdq ymm9, ymm4, ymm0
vpunpckhqdq ymm4, ymm4, ymm0
vmovdqu ymm0, YMMWORD PTR [r8+384]
vpshufd ymm5, ymm0, 245
vpsubd ymm2, ymm4, ymm9
vpaddd ymm9, ymm9, ymm4
vpshufd ymm4, ymm2, 245
vpmuldq ymm11, ymm2, ymm0
vpmuldq ymm0, ymm4, ymm0
vpshufd ymm11, ymm11, 245
vpblendd ymm0, ymm11, ymm0, 170
vpmulld ymm5, ymm2, ymm5
vpmulld ymm0, ymm0, ymm15
vpsubd ymm5, ymm5, ymm0
vpunpcklqdq ymm0, ymm9, ymm5
vpunpckhqdq ymm9, ymm9, ymm5
vmovdqu ymm5, YMMWORD PTR [r8+416]
vpshufd ymm2, ymm5, 245
vpsubd ymm11, ymm9, ymm0
vpaddd ymm9, ymm0, ymm9
vpshufd ymm0, ymm11, 245
vpmuldq ymm4, ymm11, ymm5
vpmuldq ymm5, ymm0, ymm5
vpshufd ymm4, ymm4, 245
vpblendd ymm5, ymm4, ymm5, 170
vpmulld ymm11, ymm11, ymm2
vpmulld ymm5, ymm5, ymm15
vpsubd ymm5, ymm11, ymm5
vperm2i128 ymm11, ymm9, ymm5, 32
vperm2i128 ymm5, ymm9, ymm5, 49
vperm2i128 ymm9, ymm8, ymm10, 32
vperm2i128 ymm8, ymm8, ymm10, 49
vpunpcklqdq ymm10, ymm9, ymm8
vpunpckhqdq ymm9, ymm9, ymm8
vmovdqu ymm8, YMMWORD PTR [r8+448]
vpshufd ymm2, ymm8, 245
vpsubd ymm4, ymm9, ymm10
vpaddd ymm9, ymm10, ymm9
vpshufd ymm10, ymm4, 245
vpmuldq ymm0, ymm4, ymm8
vpmuldq ymm10, ymm10, ymm8
vpshufd ymm0, ymm0, 245
vpblendd ymm10, ymm0, ymm10, 170
vpmulld ymm4, ymm4, ymm2
vpmulld ymm10, ymm10, ymm15
vpsubd ymm4, ymm4, ymm10
vpunpcklqdq ymm10, ymm9, ymm4
vpunpckhqdq ymm4, ymm9, ymm4
vmovdqu ymm9, YMMWORD PTR [r8+480]
vpshufd ymm2, ymm9, 245
vpsubd ymm0, ymm4, ymm10
vpaddd ymm4, ymm10, ymm4
vpshufd ymm10, ymm0, 245
vpmuldq ymm8, ymm0, ymm9
vpmuldq ymm9, ymm10, ymm9
vpshufd ymm8, ymm8, 245
vpblendd ymm9, ymm8, ymm9, 170
vpmulld ymm2, ymm0, ymm2
vpmulld ymm9, ymm9, ymm15
vpsubd ymm9, ymm2, ymm9
vperm2i128 ymm2, ymm4, ymm9, 32
vperm2i128 ymm4, ymm4, ymm9, 49
vmovdqu ymm9, YMMWORD PTR [r8+512]
vpshufd ymm0, ymm9, 245
vpsubd ymm8, ymm12, ymm3
vpaddd ymm12, ymm3, ymm12
vpshufd ymm3, ymm8, 245
vpmuldq ymm10, ymm8, ymm9
vpmuldq ymm3, ymm3, ymm9
vpshufd ymm10, ymm10, 245
vpblendd ymm10, ymm10, ymm3, 170
vpmulld ymm0, ymm8, ymm0
vpmulld ymm10, ymm10, ymm15
vpsubd ymm10, ymm0, ymm10
vmovdqu ymm0, YMMWORD PTR [r8+544]
vpshufd ymm8, ymm0, 245
vpsubd ymm3, ymm1, ymm7
vpaddd ymm7, ymm7, ymm1
vpshufd ymm1, ymm3, 245
vpmuldq ymm9, ymm3, ymm0
vpmuldq ymm0, ymm1, ymm0
vpshufd ymm9, ymm9, 245
vpblendd ymm0, ymm9, ymm0, 170
vpmulld ymm3, ymm3, ymm8
vpmulld ymm0, ymm0, ymm15
vpsubd ymm0, ymm3, ymm0
vmovdqu ymm3, YMMWORD PTR [r8+576]
vpshufd ymm8, ymm3, 245
vpsubd ymm9, ymm5, ymm11
vpaddd ymm5, ymm11, ymm5
vpshufd ymm11, ymm9, 245
vpmuldq ymm1, ymm9, ymm3
vpmuldq ymm11, ymm11, ymm3
vpshufd ymm1, ymm1, 245
vpblendd ymm11, ymm1, ymm11, 170
vpmulld ymm9, ymm9, ymm8
vpmulld ymm11, ymm11, ymm15
vpsubd ymm11, ymm9, ymm11
vmovdqu ymm9, YMMWORD PTR [r8+608]
vpshufd ymm8, ymm9, 245
vpsubd ymm1, ymm4, ymm2
vpaddd ymm4, ymm2, ymm4
vpshufd ymm2, ymm1, 245
vpmuldq ymm3, ymm1, ymm9
vpmuldq ymm2, ymm2, ymm9
vpshufd ymm3, ymm3, 245
vpblendd ymm3, ymm3, ymm2, 170
vpmulld ymm8, ymm1, ymm8
vpmulld ymm3, ymm3, ymm15
vpsubd ymm3, ymm8, ymm3
vmovdqu ymm8, YMMWORD PTR [r8+640]
vpshufd ymm1, ymm8, 245
vpsubd ymm2, ymm7, ymm12
vpaddd ymm12, ymm12, ymm7
vpshufd ymm7, ymm2, 245
vpmuldq ymm9, ymm2, ymm8
vpmuldq ymm7, ymm7, ymm8
vpshufd ymm9, ymm9, 245
vpblendd ymm9, ymm9, ymm7, 170
vpmulld ymm2, ymm2, ymm1
vpmulld ymm9, ymm9, ymm15
vpsubd ymm9, ymm2, ymm9
vpsubd ymm2, ymm0, ymm10
vpaddd ymm0, ymm10, ymm0
vpshufd ymm10, ymm2, 245
vpmuldq ymm7, ymm2, ymm8
vpmuldq ymm8, ymm10, ymm8
vpshufd ymm7, ymm7, 245
vpblendd ymm8, ymm7, ymm8, 170
vpmulld ymm1, ymm2, ymm1
vpmulld ymm8, ymm8, ymm15
vpsubd ymm1, ymm1, ymm8
vmovdqu ymm8, YMMWORD PTR [r8+672]
vpshufd ymm2, ymm8, 245
vpsubd ymm7, ymm4, ymm5
vpaddd ymm5, ymm5, ymm4
vpshufd ymm4, ymm7, 245
vpmuldq ymm10, ymm7, ymm8
vpmuldq ymm4, ymm4, ymm8
vpshufd ymm10, ymm10, 245
vpblendd ymm10, ymm10, ymm4, 170
vpmulld ymm7, ymm7, ymm2
vpmulld ymm10, ymm10, ymm15
vpsubd ymm10, ymm7, ymm10
vpsubd ymm7, ymm3, ymm11
vpaddd ymm11, ymm11, ymm3
vpshufd ymm3, ymm7, 245
vpmuldq ymm4, ymm7, ymm8
vpmuldq ymm3, ymm3, ymm8
vpshufd ymm4, ymm4, 245
vpblendd ymm3, ymm4, ymm3, 170
vpmulld ymm2, ymm7, ymm2
vpmulld ymm3, ymm3, ymm15
vpsubd ymm3, ymm2, ymm3
vmovdqu ymm2, YMMWORD PTR [r8+704]
vpshufd ymm7, ymm2, 245
vpsubd ymm4, ymm5, ymm12
vpaddd ymm5, ymm12, ymm5
vpshufd ymm12, ymm4, 245
vpmuldq ymm8, ymm4, ymm2
vpmuldq ymm12, ymm12, ymm2
vpshufd ymm8, ymm8, 245
vpblendd ymm8, ymm8, ymm12, 170
vpmulld ymm4, ymm4, ymm7
vpmulld ymm8, ymm8, ymm15
vpsubd ymm4, ymm4, ymm8
vpsubd ymm8, ymm11, ymm0
vpaddd ymm0, ymm0, ymm11
vpshufd ymm11, ymm8, 245
vpmuldq ymm12, ymm8, ymm2
vpmuldq ymm11, ymm11, ymm2
vpshufd ymm12, ymm12, 245
vpblendd ymm12, ymm12, ymm11, 170
vpmulld ymm8, ymm8, ymm7
vpmulld ymm12, ymm12, ymm15
vpsubd ymm12, ymm8, ymm12
vpsubd ymm8, ymm10, ymm9
vpaddd ymm10, ymm9, ymm10
vpshufd ymm9, ymm8, 245
vpmuldq ymm11, ymm8, ymm2
vpmuldq ymm9, ymm9, ymm2
vpshufd ymm11, ymm11, 245
vpblendd ymm9, ymm11, ymm9, 170
vpmulld ymm8, ymm8, ymm7
vpmulld ymm9, ymm9, ymm15
vpsubd ymm8, ymm8, ymm9
vpsubd ymm9, ymm3, ymm1
vpaddd ymm3, ymm1, ymm3
vpshufd ymm1, ymm9, 245
vpmuldq ymm11, ymm9, ymm2
vpmuldq ymm2, ymm1, ymm2
vpshufd ymm11, ymm11, 245
vpblendd ymm11, ymm11, ymm2, 170
vpmulld ymm7, ymm9, ymm7
vpmulld ymm11, ymm11, ymm15
vpsubd ymm7, ymm7, ymm11
vmovdqu YMMWORD PTR [rdi+0], ymm5
vmovdqu YMMWORD PTR [rdi+32], ymm0
vmovdqu YMMWORD PTR [rdi+64], ymm10
vmovdqu YMMWORD PTR [rdi+96], ymm3
vmovdqu YMMWORD PTR [rdi+128], ymm4
vmovdqu YMMWORD PTR [rdi+160], ymm12
vmovdqu YMMWORD PTR [rdi+192], ymm8
vmovdqu YMMWORD PTR [rdi+224], ymm7
add rdi,256
add rsi,256
add rdx,256
add r8,736
sub rcx,1
jne r5_a
pop rdi
mov ecx,8
r5_b:
vmovdqu ymm0, YMMWORD PTR [rdi+0]
vmovdqu ymm1, YMMWORD PTR [rdi+256]
vmovdqu ymm2, YMMWORD PTR [rdi+512]
vmovdqu ymm3, YMMWORD PTR [rdi+768]
vmovdqu ymm4, YMMWORD PTR [r9+64]
vpshufd ymm5, ymm4, 245
vpsubd ymm6, ymm1, ymm0
vpaddd ymm1, ymm0, ymm1
vpshufd ymm0, ymm6, 245
vpmuldq ymm7, ymm6, ymm4
vpmuldq ymm4, ymm0, ymm4
vpshufd ymm7, ymm7, 245
vpblendd ymm4, ymm7, ymm4, 170
vpmulld ymm6, ymm6, ymm5
vpmulld ymm4, ymm4, ymm15
vpsubd ymm6, ymm6, ymm4
vmovdqu ymm4, YMMWORD PTR [r9+96]
vpshufd ymm5, ymm4, 245
vpsubd ymm7, ymm3, ymm2
vpaddd ymm2, ymm2, ymm3
vpshufd ymm3, ymm7, 245
vpmuldq ymm0, ymm7, ymm4
vpmuldq ymm4, ymm3, ymm4
vpshufd ymm0, ymm0, 245
vpblendd ymm4, ymm0, ymm4, 170
vpmulld ymm7, ymm7, ymm5
vpmulld ymm4, ymm4, ymm15
vpsubd ymm4, ymm7, ymm4
vmovdqu ymm7, YMMWORD PTR [r9+128]
vpshufd ymm5, ymm7, 245
vpsubd ymm0, ymm2, ymm1
vpaddd ymm1, ymm1, ymm2
vpshufd ymm2, ymm0, 245
vpmuldq ymm3, ymm0, ymm7
vpmuldq ymm2, ymm2, ymm7
vpshufd ymm3, ymm3, 245
vpblendd ymm2, ymm3, ymm2, 170
vpmulld ymm0, ymm0, ymm5
vpmulld ymm2, ymm2, ymm15
vpsubd ymm2, ymm0, ymm2
vmovdqu ymm0, YMMWORD PTR [r9+160]
vpshufd ymm5, ymm0, 245
vpsubd ymm3, ymm4, ymm6
vpaddd ymm6, ymm6, ymm4
vpshufd ymm4, ymm3, 245
vpmuldq ymm7, ymm3, ymm0
vpmuldq ymm0, ymm4, ymm0
vpshufd ymm7, ymm7, 245
vpblendd ymm0, ymm7, ymm0, 170
vpmulld ymm5, ymm3, ymm5
vpmulld ymm0, ymm0, ymm15
vpsubd ymm5, ymm5, ymm0
vmovdqu ymm0, YMMWORD PTR [r9+192]
vpshufd ymm3, ymm0, 245
vpshufd ymm7, ymm1, 245
vpmuldq ymm4, ymm1, ymm0
vpmuldq ymm0, ymm7, ymm0
vpshufd ymm4, ymm4, 245
vpblendd ymm0, ymm4, ymm0, 170
vpmulld ymm3, ymm1, ymm3
vpmulld ymm0, ymm0, ymm15
vpsubd ymm3, ymm3, ymm0
vpaddd ymm0, ymm3, ymm15
vpminud ymm3, ymm3, ymm0
vpsubd ymm0, ymm3, ymm15
vpminud ymm3, ymm3, ymm0
vpsubd ymm6, ymm6, ymm15
vpaddd ymm0, ymm6, ymm15
vpminud ymm6, ymm6, ymm0
vpsubd ymm0, ymm6, ymm15
vpminud ymm0, ymm6, ymm0
vpaddd ymm6, ymm2, ymm15
vpminud ymm6, ymm2, ymm6
vpsubd ymm2, ymm6, ymm15
vpminud ymm6, ymm6, ymm2
vpaddd ymm2, ymm5, ymm15
vpminud ymm5, ymm5, ymm2
vpsubd ymm2, ymm5, ymm15
vpminud ymm2, ymm5, ymm2
vmovdqu YMMWORD PTR [rdi+0], ymm3
vmovdqu YMMWORD PTR [rdi+256], ymm0
vmovdqu YMMWORD PTR [rdi+512], ymm6
vmovdqu YMMWORD PTR [rdi+768], ymm2
add rdi,32
sub rcx,1
jne r5_b
vzeroupper
ret
.globl r5l
.p2align 6
r5l:
lea r9,[rip+r5l_t]
vmovdqu ymm15,[r9]
vmovdqu ymm14,[r9+32]
push rdi
lea r8,[r9+224]
mov ecx,4
r5l_a:
vmovdqu ymm0, YMMWORD PTR [rsi+0]
vmovdqu ymm1, YMMWORD PTR [rsi+4]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+0]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+4]
vmovdqu ymm2, YMMWORD PTR [rsi+1024]
vmovdqu ymm3, YMMWORD PTR [rsi+1028]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+1024]
vpmuludq ymm3, ymm3, YMMWORD PTR [rdx+1028]
vpaddq ymm0, ymm0, ymm2
vpaddq ymm3, ymm1, ymm3
vmovdqu ymm1, YMMWORD PTR [rsi+2048]
vmovdqu ymm2, YMMWORD PTR [rsi+2052]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+2048]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+2052]
vpaddq ymm0, ymm0, ymm1
vpaddq ymm3, ymm3, ymm2
vmovdqu ymm2, YMMWORD PTR [rsi+3072]
vmovdqu ymm1, YMMWORD PTR [rsi+3076]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+3072]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+3076]
vpaddq ymm2, ymm0, ymm2
vpaddq ymm1, ymm3, ymm1
vmovdqu ymm3, YMMWORD PTR [rsi+4096]
vmovdqu ymm0, YMMWORD PTR [rsi+4100]
vpmuludq ymm3, ymm3, YMMWORD PTR [rdx+4096]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+4100]
vpaddq ymm3, ymm2, ymm3
vpaddq ymm0, ymm1, ymm0
vpaddq ymm1, ymm3, ymm0
vpsubq ymm3, ymm0, ymm3
vpmuludq ymm0, ymm1, ymm14
vpmuldq ymm0, ymm0, ymm15
vpsubq ymm1, ymm1, ymm0
vpshufd ymm1, ymm1, 245
vpmuludq ymm0, ymm3, ymm14
vpmuldq ymm0, ymm0, ymm15
vpsubq ymm3, ymm3, ymm0
vpshufd ymm3, ymm3, 245
vmovdqu ymm0, YMMWORD PTR [r8+0]
vpmuldq ymm0, ymm3, ymm0
vpmuludq ymm3, ymm0, ymm14
vpmuldq ymm3, ymm3, ymm15
vpsubq ymm3, ymm0, ymm3
vpblendd ymm3, ymm1, ymm3, 170
vmovdqu ymm1, YMMWORD PTR [rsi+32]
vmovdqu ymm0, YMMWORD PTR [rsi+36]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+32]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+36]
vmovdqu ymm2, YMMWORD PTR [rsi+1056]
vmovdqu ymm4, YMMWORD PTR [rsi+1060]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+1056]
vpmuludq ymm4, ymm4, YMMWORD PTR [rdx+1060]
vpaddq ymm1, ymm1, ymm2
vpaddq ymm4, ymm0, ymm4
vmovdqu ymm0, YMMWORD PTR [rsi+2080]
vmovdqu ymm2, YMMWORD PTR [rsi+2084]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+2080]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+2084]
vpaddq ymm1, ymm1, ymm0
vpaddq ymm4, ymm4, ymm2
vmovdqu ymm2, YMMWORD PTR [rsi+3104]
vmovdqu ymm0, YMMWORD PTR [rsi+3108]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+3104]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+3108]
vpaddq ymm1, ymm1, ymm2
vpaddq ymm4, ymm4, ymm0
vmovdqu ymm0, YMMWORD PTR [rsi+4128]
vmovdqu ymm2, YMMWORD PTR [rsi+4132]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+4128]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+4132]
vpaddq ymm0, ymm1, ymm0
vpaddq ymm2, ymm4, ymm2
vpaddq ymm4, ymm0, ymm2
vpsubq ymm2, ymm2, ymm0
vpmuludq ymm0, ymm4, ymm14
vpmuldq ymm0, ymm0, ymm15
vpsubq ymm4, ymm4, ymm0
vpshufd ymm4, ymm4, 245
vpmuludq ymm0, ymm2, ymm14
vpmuldq ymm0, ymm0, ymm15
vpsubq ymm2, ymm2, ymm0
vpshufd ymm2, ymm2, 245
vmovdqu ymm0, YMMWORD PTR [r8+32]
vpmuldq ymm0, ymm2, ymm0
vpmuludq ymm2, ymm0, ymm14
vpmuldq ymm2, ymm2, ymm15
vpsubq ymm2, ymm0, ymm2
vpblendd ymm4, ymm4, ymm2, 170
vmovdqu ymm2, YMMWORD PTR [rsi+64]
vmovdqu ymm0, YMMWORD PTR [rsi+68]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+64]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+68]
vmovdqu ymm1, YMMWORD PTR [rsi+1088]
vmovdqu ymm5, YMMWORD PTR [rsi+1092]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+1088]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+1092]
vpaddq ymm2, ymm2, ymm1
vpaddq ymm5, ymm0, ymm5
vmovdqu ymm0, YMMWORD PTR [rsi+2112]
vmovdqu ymm1, YMMWORD PTR [rsi+2116]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+2112]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+2116]
vpaddq ymm0, ymm2, ymm0
vpaddq ymm1, ymm5, ymm1
vmovdqu ymm5, YMMWORD PTR [rsi+3136]
vmovdqu ymm2, YMMWORD PTR [rsi+3140]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+3136]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+3140]
vpaddq ymm0, ymm0, ymm5
vpaddq ymm2, ymm1, ymm2
vmovdqu ymm1, YMMWORD PTR [rsi+4160]
vmovdqu ymm5, YMMWORD PTR [rsi+4164]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+4160]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+4164]
vpaddq ymm0, ymm0, ymm1
vpaddq ymm5, ymm2, ymm5
vpaddq ymm2, ymm0, ymm5
vpsubq ymm0, ymm5, ymm0
vpmuludq ymm5, ymm2, ymm14
vpmuldq ymm5, ymm5, ymm15
vpsubq ymm2, ymm2, ymm5
vpshufd ymm2, ymm2, 245
vpmuludq ymm5, ymm0, ymm14
vpmuldq ymm5, ymm5, ymm15
vpsubq ymm5, ymm0, ymm5
vpshufd ymm5, ymm5, 245
vmovdqu ymm0, YMMWORD PTR [r8+64]
vpmuldq ymm5, ymm5, ymm0
vpmuludq ymm0, ymm5, ymm14
vpmuldq ymm0, ymm0, ymm15
vpsubq ymm5, ymm5, ymm0
vpblendd ymm2, ymm2, ymm5, 170
vmovdqu ymm5, YMMWORD PTR [rsi+96]
vmovdqu ymm0, YMMWORD PTR [rsi+100]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+96]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+100]
vmovdqu ymm1, YMMWORD PTR [rsi+1120]
vmovdqu ymm6, YMMWORD PTR [rsi+1124]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+1120]
vpmuludq ymm6, ymm6, YMMWORD PTR [rdx+1124]
vpaddq ymm1, ymm5, ymm1
vpaddq ymm0, ymm0, ymm6
vmovdqu ymm6, YMMWORD PTR [rsi+2144]
vmovdqu ymm5, YMMWORD PTR [rsi+2148]
vpmuludq ymm6, ymm6, YMMWORD PTR [rdx+2144]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+2148]
vpaddq ymm1, ymm1, ymm6
vpaddq ymm0, ymm0, ymm5
vmovdqu ymm5, YMMWORD PTR [rsi+3168]
vmovdqu ymm6, YMMWORD PTR [rsi+3172]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+3168]
vpmuludq ymm6, ymm6, YMMWORD PTR [rdx+3172]
vpaddq ymm1, ymm1, ymm5
vpaddq ymm6, ymm0, ymm6
vmovdqu ymm0, YMMWORD PTR [rsi+4192]
vmovdqu ymm5, YMMWORD PTR [rsi+4196]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+4192]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+4196]
vpaddq ymm1, ymm1, ymm0
vpaddq ymm6, ymm6, ymm5
vpaddq ymm5, ymm1, ymm6
vpsubq ymm6, ymm6, ymm1
vpmuludq ymm1, ymm5, ymm14
vpmuldq ymm1, ymm1, ymm15
vpsubq ymm5, ymm5, ymm1
vpshufd ymm5, ymm5, 245
vpmuludq ymm1, ymm6, ymm14
vpmuldq ymm1, ymm1, ymm15
vpsubq ymm6, ymm6, ymm1
vpshufd ymm6, ymm6, 245
vmovdqu ymm1, YMMWORD PTR [r8+96]
vpmuldq ymm6, ymm6, ymm1
vpmuludq ymm1, ymm6, ymm14
vpmuldq ymm1, ymm1, ymm15
vpsubq ymm1, ymm6, ymm1
vpblendd ymm5, ymm5, ymm1, 170
vmovdqu ymm1, YMMWORD PTR [rsi+128]
vmovdqu ymm6, YMMWORD PTR [rsi+132]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+128]
vpmuludq ymm6, ymm6, YMMWORD PTR [rdx+132]
vmovdqu ymm0, YMMWORD PTR [rsi+1152]
vmovdqu ymm7, YMMWORD PTR [rsi+1156]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+1152]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+1156]
vpaddq ymm0, ymm1, ymm0
vpaddq ymm7, ymm6, ymm7
vmovdqu ymm6, YMMWORD PTR [rsi+2176]
vmovdqu ymm1, YMMWORD PTR [rsi+2180]
vpmuludq ymm6, ymm6, YMMWORD PTR [rdx+2176]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+2180]
vpaddq ymm6, ymm0, ymm6
vpaddq ymm1, ymm7, ymm1
vmovdqu ymm7, YMMWORD PTR [rsi+3200]
vmovdqu ymm0, YMMWORD PTR [rsi+3204]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+3200]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+3204]
vpaddq ymm7, ymm6, ymm7
vpaddq ymm0, ymm1, ymm0
vmovdqu ymm1, YMMWORD PTR [rsi+4224]
vmovdqu ymm6, YMMWORD PTR [rsi+4228]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+4224]
vpmuludq ymm6, ymm6, YMMWORD PTR [rdx+4228]
vpaddq ymm1, ymm7, ymm1
vpaddq ymm6, ymm0, ymm6
vpaddq ymm0, ymm1, ymm6
vpsubq ymm1, ymm6, ymm1
vpmuludq ymm6, ymm0, ymm14
vpmuldq ymm6, ymm6, ymm15
vpsubq ymm6, ymm0, ymm6
vpshufd ymm6, ymm6, 245
vpmuludq ymm0, ymm1, ymm14
vpmuldq ymm0, ymm0, ymm15
vpsubq ymm1, ymm1, ymm0
vpshufd ymm1, ymm1, 245
vmovdqu ymm0, YMMWORD PTR [r8+128]
vpmuldq ymm1, ymm1, ymm0
vpmuludq ymm0, ymm1, ymm14
vpmuldq ymm0, ymm0, ymm15
vpsubq ymm0, ymm1, ymm0
vpblendd ymm0, ymm6, ymm0, 170
vmovdqu ymm6, YMMWORD PTR [rsi+160]
vmovdqu ymm1, YMMWORD PTR [rsi+164]
vpmuludq ymm6, ymm6, YMMWORD PTR [rdx+160]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+164]
vmovdqu ymm7, YMMWORD PTR [rsi+1184]
vmovdqu ymm8, YMMWORD PTR [rsi+1188]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+1184]
vpmuludq ymm8, ymm8, YMMWORD PTR [rdx+1188]
vpaddq ymm7, ymm6, ymm7
vpaddq ymm1, ymm1, ymm8
vmovdqu ymm8, YMMWORD PTR [rsi+2208]
vmovdqu ymm6, YMMWORD PTR [rsi+2212]
vpmuludq ymm8, ymm8, YMMWORD PTR [rdx+2208]
vpmuludq ymm6, ymm6, YMMWORD PTR [rdx+2212]
vpaddq ymm8, ymm7, ymm8
vpaddq ymm6, ymm1, ymm6
vmovdqu ymm1, YMMWORD PTR [rsi+3232]
vmovdqu ymm7, YMMWORD PTR [rsi+3236]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+3232]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+3236]
vpaddq ymm1, ymm8, ymm1
vpaddq ymm7, ymm6, ymm7
vmovdqu ymm6, YMMWORD PTR [rsi+4256]
vmovdqu ymm8, YMMWORD PTR [rsi+4260]
vpmuludq ymm6, ymm6, YMMWORD PTR [rdx+4256]
vpmuludq ymm8, ymm8, YMMWORD PTR [rdx+4260]
vpaddq ymm6, ymm1, ymm6
vpaddq ymm7, ymm7, ymm8
vpaddq ymm8, ymm6, ymm7
vpsubq ymm6, ymm7, ymm6
vpmuludq ymm7, ymm8, ymm14
vpmuldq ymm7, ymm7, ymm15
vpsubq ymm8, ymm8, ymm7
vpshufd ymm8, ymm8, 245
vpmuludq ymm7, ymm6, ymm14
vpmuldq ymm7, ymm7, ymm15
vpsubq ymm6, ymm6, ymm7
vpshufd ymm6, ymm6, 245
vmovdqu ymm7, YMMWORD PTR [r8+160]
vpmuldq ymm6, ymm6, ymm7
vpmuludq ymm7, ymm6, ymm14
vpmuldq ymm7, ymm7, ymm15
vpsubq ymm6, ymm6, ymm7
vpblendd ymm8, ymm8, ymm6, 170
vmovdqu ymm6, YMMWORD PTR [rsi+192]
vmovdqu ymm7, YMMWORD PTR [rsi+196]
vpmuludq ymm6, ymm6, YMMWORD PTR [rdx+192]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+196]
vmovdqu ymm1, YMMWORD PTR [rsi+1216]
vmovdqu ymm9, YMMWORD PTR [rsi+1220]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+1216]
vpmuludq ymm9, ymm9, YMMWORD PTR [rdx+1220]
vpaddq ymm6, ymm6, ymm1
vpaddq ymm9, ymm7, ymm9
vmovdqu ymm7, YMMWORD PTR [rsi+2240]
vmovdqu ymm1, YMMWORD PTR [rsi+2244]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+2240]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+2244]
vpaddq ymm6, ymm6, ymm7
vpaddq ymm1, ymm9, ymm1
vmovdqu ymm9, YMMWORD PTR [rsi+3264]
vmovdqu ymm7, YMMWORD PTR [rsi+3268]
vpmuludq ymm9, ymm9, YMMWORD PTR [rdx+3264]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+3268]
vpaddq ymm6, ymm6, ymm9
vpaddq ymm1, ymm1, ymm7
vmovdqu ymm7, YMMWORD PTR [rsi+4288]
vmovdqu ymm9, YMMWORD PTR [rsi+4292]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+4288]
vpmuludq ymm9, ymm9, YMMWORD PTR [rdx+4292]
vpaddq ymm6, ymm6, ymm7
vpaddq ymm9, ymm1, ymm9
vpaddq ymm1, ymm6, ymm9
vpsubq ymm9, ymm9, ymm6
vpmuludq ymm6, ymm1, ymm14
vpmuldq ymm6, ymm6, ymm15
vpsubq ymm6, ymm1, ymm6
vpshufd ymm6, ymm6, 245
vpmuludq ymm1, ymm9, ymm14
vpmuldq ymm1, ymm1, ymm15
vpsubq ymm9, ymm9, ymm1
vpshufd ymm9, ymm9, 245
vmovdqu ymm1, YMMWORD PTR [r8+192]
vpmuldq ymm9, ymm9, ymm1
vpmuludq ymm1, ymm9, ymm14
vpmuldq ymm1, ymm1, ymm15
vpsubq ymm1, ymm9, ymm1
vpblendd ymm1, ymm6, ymm1, 170
vmovdqu ymm6, YMMWORD PTR [rsi+224]
vmovdqu ymm9, YMMWORD PTR [rsi+228]
vpmuludq ymm6, ymm6, YMMWORD PTR [rdx+224]
vpmuludq ymm9, ymm9, YMMWORD PTR [rdx+228]
vmovdqu ymm7, YMMWORD PTR [rsi+1248]
vmovdqu ymm10, YMMWORD PTR [rsi+1252]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+1248]
vpmuludq ymm10, ymm10, YMMWORD PTR [rdx+1252]
vpaddq ymm7, ymm6, ymm7
vpaddq ymm9, ymm9, ymm10
vmovdqu ymm10, YMMWORD PTR [rsi+2272]
vmovdqu ymm6, YMMWORD PTR [rsi+2276]
vpmuludq ymm10, ymm10, YMMWORD PTR [rdx+2272]
vpmuludq ymm6, ymm6, YMMWORD PTR [rdx+2276]
vpaddq ymm10, ymm7, ymm10
vpaddq ymm6, ymm9, ymm6
vmovdqu ymm9, YMMWORD PTR [rsi+3296]
vmovdqu ymm7, YMMWORD PTR [rsi+3300]
vpmuludq ymm9, ymm9, YMMWORD PTR [rdx+3296]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+3300]
vpaddq ymm10, ymm10, ymm9
vpaddq ymm7, ymm6, ymm7
vmovdqu ymm6, YMMWORD PTR [rsi+4320]
vmovdqu ymm9, YMMWORD PTR [rsi+4324]
vpmuludq ymm6, ymm6, YMMWORD PTR [rdx+4320]
vpmuludq ymm9, ymm9, YMMWORD PTR [rdx+4324]
vpaddq ymm6, ymm10, ymm6
vpaddq ymm9, ymm7, ymm9
vpaddq ymm7, ymm6, ymm9
vpsubq ymm9, ymm9, ymm6
vpmuludq ymm6, ymm7, ymm14
vpmuldq ymm6, ymm6, ymm15
vpsubq ymm7, ymm7, ymm6
vpshufd ymm7, ymm7, 245
vpmuludq ymm6, ymm9, ymm14
vpmuldq ymm6, ymm6, ymm15
vpsubq ymm9, ymm9, ymm6
vpshufd ymm9, ymm9, 245
vmovdqu ymm6, YMMWORD PTR [r8+224]
vpmuldq ymm9, ymm9, ymm6
vpmuludq ymm6, ymm9, ymm14
vpmuldq ymm6, ymm6, ymm15
vpsubq ymm9, ymm9, ymm6
vpblendd ymm9, ymm7, ymm9, 170
vperm2i128 ymm7, ymm3, ymm4, 32
vperm2i128 ymm3, ymm3, ymm4, 49
vpunpcklqdq ymm4, ymm7, ymm3
vpunpckhqdq ymm7, ymm7, ymm3
vmovdqu ymm3, YMMWORD PTR [r8+256]
vpshufd ymm6, ymm3, 245
vpsubd ymm10, ymm7, ymm4
vpaddd ymm7, ymm4, ymm7
vpshufd ymm4, ymm10, 245
vpmuldq ymm11, ymm10, ymm3
vpmuldq ymm3, ymm4, ymm3
vpshufd ymm11, ymm11, 245
vpblendd ymm11, ymm11, ymm3, 170
vpmulld ymm6, ymm10, ymm6
vpmulld ymm11, ymm11, ymm15
vpsubd ymm6, ymm6, ymm11
vpunpcklqdq ymm11, ymm7, ymm6
vpunpckhqdq ymm6, ymm7, ymm6
vmovdqu ymm7, YMMWORD PTR [r8+288]
vpshufd ymm10, ymm7, 245
vpsubd ymm3, ymm6, ymm11
vpaddd ymm11, ymm11, ymm6
vpshufd ymm6, ymm3, 245
vpmuldq ymm4, ymm3, ymm7
vpmuldq ymm7, ymm6, ymm7
vpshufd ymm4, ymm4, 245
vpblendd ymm7, ymm4, ymm7, 170
vpmulld ymm3, ymm3, ymm10
vpmulld ymm7, ymm7, ymm15
vpsubd ymm7, ymm3, ymm7
vperm2i128 ymm3, ymm11, ymm7, 32
vperm2i128 ymm11, ymm11, ymm7, 49
vperm2i128 ymm7, ymm2, ymm5, 32
vperm2i128 ymm5, ymm2, ymm5, 49
vpunpcklqdq ymm2, ymm7, ymm5
vpunpckhqdq ymm7, ymm7, ymm5
vmovdqu ymm5, YMMWORD PTR [r8+320]
vpshufd ymm10, ymm5, 245
vpsubd ymm4, ymm7, ymm2
vpaddd ymm7, ymm2, ymm7
vpshufd ymm2, ymm4, 245
vpmuldq ymm6, ymm4, ymm5
vpmuldq ymm5, ymm2, ymm5
vpshufd ymm6, ymm6, 245
vpblendd ymm6, ymm6, ymm5, 170
vpmulld ymm10, ymm4, ymm10
vpmulld ymm6, ymm6, ymm15
vpsubd ymm6, ymm10, ymm6
vpunpcklqdq ymm10, ymm7, ymm6
vpunpckhqdq ymm6, ymm7, ymm6
vmovdqu ymm7, YMMWORD PTR [r8+352]
vpshufd ymm4, ymm7, 245
vpsubd ymm5, ymm6, ymm10
vpaddd ymm6, ymm10, ymm6
vpshufd ymm10, ymm5, 245
vpmuldq ymm2, ymm5, ymm7
vpmuldq ymm10, ymm10, ymm7
vpshufd ymm2, ymm2, 245
vpblendd ymm2, ymm2, ymm10, 170
vpmulld ymm5, ymm5, ymm4
vpmulld ymm2, ymm2, ymm15
vpsubd ymm5, ymm5, ymm2
vperm2i128 ymm2, ymm6, ymm5, 32
vperm2i128 ymm6, ymm6, ymm5, 49
vperm2i128 ymm5, ymm0, ymm8, 32
vperm2i128 ymm0, ymm0, ymm8, 49
vpunpcklqdq ymm8, ymm5, ymm0
vpunpckhqdq ymm5, ymm5, ymm0
vmovdqu ymm0, YMMWORD PTR [r8+384]
vpshufd ymm4, ymm0, 245
vpsubd ymm10, ymm5, ymm8
vpaddd ymm8, ymm8, ymm5
vpshufd ymm5, ymm10, 245
vpmuldq ymm7, ymm10, ymm0
vpmuldq ymm0, ymm5, ymm0
vpshufd ymm7, ymm7, 245
vpblendd ymm7, ymm7, ymm0, 170
vpmulld ymm10, ymm10, ymm4
vpmulld ymm7, ymm7, ymm15
vpsubd ymm7, ymm10, ymm7
vpunpcklqdq ymm10, ymm8, ymm7
vpunpckhqdq ymm8, ymm8, ymm7
vmovdqu ymm7, YMMWORD PTR [r8+416]
vpshufd ymm4, ymm7, 245
vpsubd ymm0, ymm8, ymm10
vpaddd ymm8, ymm10, ymm8
vpshufd ymm10, ymm0, 245
vpmuldq ymm5, ymm0, ymm7
vpmuldq ymm7, ymm10, ymm7
vpshufd ymm5, ymm5, 245
vpblendd ymm5, ymm5, ymm7, 170
vpmulld ymm4, ymm0, ymm4
vpmulld ymm5, ymm5, ymm15
vpsubd ymm5, ymm4, ymm5
vperm2i128 ymm4, ymm8, ymm5, 32
vperm2i128 ymm8, ymm8, ymm5, 49
vperm2i128 ymm5, ymm1, ymm9, 32
vperm2i128 ymm9, ymm1, ymm9, 49
vpunpcklqdq ymm1, ymm5, ymm9
vpunpckhqdq ymm9, ymm5, ymm9
vmovdqu ymm5, YMMWORD PTR [r8+448]
vpshufd ymm0, ymm5, 245
vpsubd ymm7, ymm9, ymm1
vpaddd ymm1, ymm1, ymm9
vpshufd ymm9, ymm7, 245
vpmuldq ymm10, ymm7, ymm5
vpmuldq ymm9, ymm9, ymm5
vpshufd ymm10, ymm10, 245
vpblendd ymm10, ymm10, ymm9, 170
vpmulld ymm7, ymm7, ymm0
vpmulld ymm10, ymm10, ymm15
vpsubd ymm10, ymm7, ymm10
vpunpcklqdq ymm7, ymm1, ymm10
vpunpckhqdq ymm10, ymm1, ymm10
vmovdqu ymm1, YMMWORD PTR [r8+480]
vpshufd ymm0, ymm1, 245
vpsubd ymm9, ymm10, ymm7
vpaddd ymm7, ymm7, ymm10
vpshufd ymm10, ymm9, 245
vpmuldq ymm5, ymm9, ymm1
vpmuldq ymm10, ymm10, ymm1
vpshufd ymm5, ymm5, 245
vpblendd ymm10, ymm5, ymm10, 170
vpmulld ymm9, ymm9, ymm0
vpmulld ymm10, ymm10, ymm15
vpsubd ymm10, ymm9, ymm10
vperm2i128 ymm9, ymm7, ymm10, 32
vperm2i128 ymm10, ymm7, ymm10, 49
vmovdqu ymm7, YMMWORD PTR [r8+512]
vpshufd ymm0, ymm7, 245
vpsubd ymm5, ymm11, ymm3
vpaddd ymm11, ymm3, ymm11
vpshufd ymm3, ymm5, 245
vpmuldq ymm1, ymm5, ymm7
vpmuldq ymm7, ymm3, ymm7
vpshufd ymm1, ymm1, 245
vpblendd ymm1, ymm1, ymm7, 170
vpmulld ymm0, ymm5, ymm0
vpmulld ymm1, ymm1, ymm15
vpsubd ymm0, ymm0, ymm1
vmovdqu ymm1, YMMWORD PTR [r8+544]
vpshufd ymm5, ymm1, 245
vpsubd ymm7, ymm6, ymm2
vpaddd ymm6, ymm2, ymm6
vpshufd ymm2, ymm7, 245
vpmuldq ymm3, ymm7, ymm1
vpmuldq ymm2, ymm2, ymm1
vpshufd ymm3, ymm3, 245
vpblendd ymm2, ymm3, ymm2, 170
vpmulld ymm5, ymm7, ymm5
vpmulld ymm2, ymm2, ymm15
vpsubd ymm5, ymm5, ymm2
vmovdqu ymm2, YMMWORD PTR [r8+576]
vpshufd ymm7, ymm2, 245
vpsubd ymm3, ymm8, ymm4
vpaddd ymm4, ymm4, ymm8
vpshufd ymm8, ymm3, 245
vpmuldq ymm1, ymm3, ymm2
vpmuldq ymm2, ymm8, ymm2
vpshufd ymm1, ymm1, 245
vpblendd ymm1, ymm1, ymm2, 170
vpmulld ymm3, ymm3, ymm7
vpmulld ymm1, ymm1, ymm15
vpsubd ymm1, ymm3, ymm1
vmovdqu ymm3, YMMWORD PTR [r8+608]
vpshufd ymm7, ymm3, 245
vpsubd ymm2, ymm10, ymm9
vpaddd ymm9, ymm9, ymm10
vpshufd ymm10, ymm2, 245
vpmuldq ymm8, ymm2, ymm3
vpmuldq ymm3, ymm10, ymm3
vpshufd ymm8, ymm8, 245
vpblendd ymm8, ymm8, ymm3, 170
vpmulld ymm2, ymm2, ymm7
vpmulld ymm8, ymm8, ymm15
vpsubd ymm2, ymm2, ymm8
vmovdqu ymm8, YMMWORD PTR [r8+640]
vpshufd ymm7, ymm8, 245
vpsubd ymm3, ymm6, ymm11
vpaddd ymm11, ymm11, ymm6
vpshufd ymm6, ymm3, 245
vpmuldq ymm10, ymm3, ymm8
vpmuldq ymm6, ymm6, ymm8
vpshufd ymm10, ymm10, 245
vpblendd ymm6, ymm10, ymm6, 170
vpmulld ymm3, ymm3, ymm7
vpmulld ymm6, ymm6, ymm15
vpsubd ymm6, ymm3, ymm6
vpsubd ymm3, ymm5, ymm0
vpaddd ymm0, ymm0, ymm5
vpshufd ymm5, ymm3, 245
vpmuldq ymm10, ymm3, ymm8
vpmuldq ymm5, ymm5, ymm8
vpshufd ymm10, ymm10, 245
vpblendd ymm10, ymm10, ymm5, 170
vpmulld ymm3, ymm3, ymm7
vpmulld ymm10, ymm10, ymm15
vpsubd ymm3, ymm3, ymm10
vmovdqu ymm10, YMMWORD PTR [r8+672]
vpshufd ymm7, ymm10, 245
vpsubd ymm5, ymm9, ymm4
vpaddd ymm9, ymm4, ymm9
vpshufd ymm4, ymm5, 245
vpmuldq ymm8, ymm5, ymm10
vpmuldq ymm4, ymm4, ymm10
vpshufd ymm8, ymm8, 245
vpblendd ymm4, ymm8, ymm4, 170
vpmulld ymm5, ymm5, ymm7
vpmulld ymm4, ymm4, ymm15
vpsubd ymm5, ymm5, ymm4
vpsubd ymm4, ymm2, ymm1
vpaddd ymm2, ymm1, ymm2
vpshufd ymm1, ymm4, 245
vpmuldq ymm8, ymm4, ymm10
vpmuldq ymm1, ymm1, ymm10
vpshufd ymm8, ymm8, 245
vpblendd ymm8, ymm8, ymm1, 170
vpmulld ymm4, ymm4, ymm7
vpmulld ymm8, ymm8, ymm15
vpsubd ymm8, ymm4, ymm8
vmovdqu ymm4, YMMWORD PTR [r8+704]
vpshufd ymm7, ymm4, 245
vpsubd ymm1, ymm9, ymm11
vpaddd ymm11, ymm11, ymm9
vpshufd ymm9, ymm1, 245
vpmuldq ymm10, ymm1, ymm4
vpmuldq ymm9, ymm9, ymm4
vpshufd ymm10, ymm10, 245
vpblendd ymm9, ymm10, ymm9, 170
vpmulld ymm1, ymm1, ymm7
vpmulld ymm9, ymm9, ymm15
vpsubd ymm9, ymm1, ymm9
vpsubd ymm1, ymm2, ymm0
vpaddd ymm2, ymm0, ymm2
vpshufd ymm0, ymm1, 245
vpmuldq ymm10, ymm1, ymm4
vpmuldq ymm0, ymm0, ymm4
vpshufd ymm10, ymm10, 245
vpblendd ymm0, ymm10, ymm0, 170
vpmulld ymm1, ymm1, ymm7
vpmulld ymm0, ymm0, ymm15
vpsubd ymm0, ymm1, ymm0
vpsubd ymm1, ymm5, ymm6
vpaddd ymm5, ymm6, ymm5
vpshufd ymm6, ymm1, 245
vpmuldq ymm10, ymm1, ymm4
vpmuldq ymm6, ymm6, ymm4
vpshufd ymm10, ymm10, 245
vpblendd ymm6, ymm10, ymm6, 170
vpmulld ymm1, ymm1, ymm7
vpmulld ymm6, ymm6, ymm15
vpsubd ymm1, ymm1, ymm6
vpsubd ymm6, ymm8, ymm3
vpaddd ymm3, ymm3, ymm8
vpshufd ymm8, ymm6, 245
vpmuldq ymm10, ymm6, ymm4
vpmuldq ymm4, ymm8, ymm4
vpshufd ymm10, ymm10, 245
vpblendd ymm10, ymm10, ymm4, 170
vpmulld ymm6, ymm6, ymm7
vpmulld ymm10, ymm10, ymm15
vpsubd ymm10, ymm6, ymm10
vmovdqu YMMWORD PTR [rdi+0], ymm11
vmovdqu YMMWORD PTR [rdi+32], ymm2
vmovdqu YMMWORD PTR [rdi+64], ymm5
vmovdqu YMMWORD PTR [rdi+96], ymm3
vmovdqu YMMWORD PTR [rdi+128], ymm9
vmovdqu YMMWORD PTR [rdi+160], ymm0
vmovdqu YMMWORD PTR [rdi+192], ymm1
vmovdqu YMMWORD PTR [rdi+224], ymm10
add rdi,256
add rsi,256
add rdx,256
add r8,736
sub rcx,1
jne r5l_a
pop rdi
mov ecx,8
r5l_b:
vmovdqu ymm0, YMMWORD PTR [rdi+0]
vmovdqu ymm1, YMMWORD PTR [rdi+256]
vmovdqu ymm2, YMMWORD PTR [rdi+512]
vmovdqu ymm3, YMMWORD PTR [rdi+768]
vmovdqu ymm4, YMMWORD PTR [r9+64]
vpshufd ymm5, ymm4, 245
vpsubd ymm6, ymm1, ymm0
vpaddd ymm1, ymm0, ymm1
vpshufd ymm0, ymm6, 245
vpmuldq ymm7, ymm6, ymm4
vpmuldq ymm4, ymm0, ymm4
vpshufd ymm7, ymm7, 245
vpblendd ymm4, ymm7, ymm4, 170
vpmulld ymm6, ymm6, ymm5
vpmulld ymm4, ymm4, ymm15
vpsubd ymm6, ymm6, ymm4
vmovdqu ymm4, YMMWORD PTR [r9+96]
vpshufd ymm5, ymm4, 245
vpsubd ymm7, ymm3, ymm2
vpaddd ymm2, ymm2, ymm3
vpshufd ymm3, ymm7, 245
vpmuldq ymm0, ymm7, ymm4
vpmuldq ymm4, ymm3, ymm4
vpshufd ymm0, ymm0, 245
vpblendd ymm4, ymm0, ymm4, 170
vpmulld ymm7, ymm7, ymm5
vpmulld ymm4, ymm4, ymm15
vpsubd ymm4, ymm7, ymm4
vmovdqu ymm7, YMMWORD PTR [r9+128]
vpshufd ymm5, ymm7, 245
vpsubd ymm0, ymm2, ymm1
vpaddd ymm1, ymm1, ymm2
vpshufd ymm2, ymm0, 245
vpmuldq ymm3, ymm0, ymm7
vpmuldq ymm2, ymm2, ymm7
vpshufd ymm3, ymm3, 245
vpblendd ymm2, ymm3, ymm2, 170
vpmulld ymm0, ymm0, ymm5
vpmulld ymm2, ymm2, ymm15
vpsubd ymm2, ymm0, ymm2
vmovdqu ymm0, YMMWORD PTR [r9+160]
vpshufd ymm5, ymm0, 245
vpsubd ymm3, ymm4, ymm6
vpaddd ymm6, ymm6, ymm4
vpshufd ymm4, ymm3, 245
vpmuldq ymm7, ymm3, ymm0
vpmuldq ymm0, ymm4, ymm0
vpshufd ymm7, ymm7, 245
vpblendd ymm0, ymm7, ymm0, 170
vpmulld ymm5, ymm3, ymm5
vpmulld ymm0, ymm0, ymm15
vpsubd ymm5, ymm5, ymm0
vmovdqu ymm0, YMMWORD PTR [r9+192]
vpshufd ymm3, ymm0, 245
vpshufd ymm7, ymm1, 245
vpmuldq ymm4, ymm1, ymm0
vpmuldq ymm0, ymm7, ymm0
vpshufd ymm4, ymm4, 245
vpblendd ymm0, ymm4, ymm0, 170
vpmulld ymm3, ymm1, ymm3
vpmulld ymm0, ymm0, ymm15
vpsubd ymm3, ymm3, ymm0
vpaddd ymm0, ymm3, ymm15
vpminud ymm3, ymm3, ymm0
vpsubd ymm0, ymm3, ymm15
vpminud ymm3, ymm3, ymm0
vpsubd ymm6, ymm6, ymm15
vpaddd ymm0, ymm6, ymm15
vpminud ymm6, ymm6, ymm0
vpsubd ymm0, ymm6, ymm15
vpminud ymm0, ymm6, ymm0
vpaddd ymm6, ymm2, ymm15
vpminud ymm6, ymm2, ymm6
vpsubd ymm2, ymm6, ymm15
vpminud ymm6, ymm6, ymm2
vpaddd ymm2, ymm5, ymm15
vpminud ymm5, ymm5, ymm2
vpsubd ymm2, ymm5, ymm15
vpminud ymm2, ymm5, ymm2
vmovdqu YMMWORD PTR [rdi+0], ymm3
vmovdqu YMMWORD PTR [rdi+256], ymm0
vmovdqu YMMWORD PTR [rdi+512], ymm6
vmovdqu YMMWORD PTR [rdi+768], ymm2
add rdi,32
sub rcx,1
jne r5l_b
vzeroupper
ret
.globl r7l
.p2align 6
r7l:
lea r9,[rip+r7l_t]
vmovdqu ymm15,[r9]
vmovdqu ymm14,[r9+32]
push rdi
lea r8,[r9+224]
mov ecx,4
r7l_a:
vmovdqu ymm0, YMMWORD PTR [rsi+0]
vmovdqu ymm1, YMMWORD PTR [rsi+4]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+0]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+4]
vmovdqu ymm2, YMMWORD PTR [rsi+1024]
vmovdqu ymm3, YMMWORD PTR [rsi+1028]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+1024]
vpmuludq ymm3, ymm3, YMMWORD PTR [rdx+1028]
vpaddq ymm0, ymm0, ymm2
vpaddq ymm3, ymm1, ymm3
vmovdqu ymm1, YMMWORD PTR [rsi+2048]
vmovdqu ymm2, YMMWORD PTR [rsi+2052]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+2048]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+2052]
vpaddq ymm0, ymm0, ymm1
vpaddq ymm3, ymm3, ymm2
vmovdqu ymm2, YMMWORD PTR [rsi+3072]
vmovdqu ymm1, YMMWORD PTR [rsi+3076]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+3072]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+3076]
vpaddq ymm2, ymm0, ymm2
vpaddq ymm1, ymm3, ymm1
vmovdqu ymm3, YMMWORD PTR [rsi+4096]
vmovdqu ymm0, YMMWORD PTR [rsi+4100]
vpmuludq ymm3, ymm3, YMMWORD PTR [rdx+4096]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+4100]
vpaddq ymm3, ymm2, ymm3
vpaddq ymm0, ymm1, ymm0
vmovdqu ymm1, YMMWORD PTR [rsi+5120]
vmovdqu ymm2, YMMWORD PTR [rsi+5124]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+5120]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+5124]
vpaddq ymm3, ymm3, ymm1
vpaddq ymm0, ymm0, ymm2
vmovdqu ymm2, YMMWORD PTR [rsi+6144]
vmovdqu ymm1, YMMWORD PTR [rsi+6148]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+6144]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+6148]
vpaddq ymm3, ymm3, ymm2
vpaddq ymm1, ymm0, ymm1
vpaddq ymm0, ymm3, ymm1
vpsubq ymm1, ymm1, ymm3
vpmuludq ymm3, ymm0, ymm14
vpmuldq ymm3, ymm3, ymm15
vpsubq ymm3, ymm0, ymm3
vpshufd ymm3, ymm3, 245
vpmuludq ymm0, ymm1, ymm14
vpmuldq ymm0, ymm0, ymm15
vpsubq ymm1, ymm1, ymm0
vpshufd ymm1, ymm1, 245
vmovdqu ymm0, YMMWORD PTR [r8+0]
vpmuldq ymm1, ymm1, ymm0
vpmuludq ymm0, ymm1, ymm14
vpmuldq ymm0, ymm0, ymm15
vpsubq ymm1, ymm1, ymm0
vpblendd ymm3, ymm3, ymm1, 170
vmovdqu ymm1, YMMWORD PTR [rsi+32]
vmovdqu ymm0, YMMWORD PTR [rsi+36]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+32]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+36]
vmovdqu ymm2, YMMWORD PTR [rsi+1056]
vmovdqu ymm4, YMMWORD PTR [rsi+1060]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+1056]
vpmuludq ymm4, ymm4, YMMWORD PTR [rdx+1060]
vpaddq ymm1, ymm1, ymm2
vpaddq ymm0, ymm0, ymm4
vmovdqu ymm4, YMMWORD PTR [rsi+2080]
vmovdqu ymm2, YMMWORD PTR [rsi+2084]
vpmuludq ymm4, ymm4, YMMWORD PTR [rdx+2080]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+2084]
vpaddq ymm4, ymm1, ymm4
vpaddq ymm2, ymm0, ymm2
vmovdqu ymm0, YMMWORD PTR [rsi+3104]
vmovdqu ymm1, YMMWORD PTR [rsi+3108]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+3104]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+3108]
vpaddq ymm4, ymm4, ymm0
vpaddq ymm2, ymm2, ymm1
vmovdqu ymm1, YMMWORD PTR [rsi+4128]
vmovdqu ymm0, YMMWORD PTR [rsi+4132]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+4128]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+4132]
vpaddq ymm1, ymm4, ymm1
vpaddq ymm0, ymm2, ymm0
vmovdqu ymm2, YMMWORD PTR [rsi+5152]
vmovdqu ymm4, YMMWORD PTR [rsi+5156]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+5152]
vpmuludq ymm4, ymm4, YMMWORD PTR [rdx+5156]
vpaddq ymm1, ymm1, ymm2
vpaddq ymm4, ymm0, ymm4
vmovdqu ymm0, YMMWORD PTR [rsi+6176]
vmovdqu ymm2, YMMWORD PTR [rsi+6180]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+6176]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+6180]
vpaddq ymm0, ymm1, ymm0
vpaddq ymm2, ymm4, ymm2
vpaddq ymm4, ymm0, ymm2
vpsubq ymm0, ymm2, ymm0
vpmuludq ymm2, ymm4, ymm14
vpmuldq ymm2, ymm2, ymm15
vpsubq ymm2, ymm4, ymm2
vpshufd ymm2, ymm2, 245
vpmuludq ymm4, ymm0, ymm14
vpmuldq ymm4, ymm4, ymm15
vpsubq ymm0, ymm0, ymm4
vpshufd ymm0, ymm0, 245
vmovdqu ymm4, YMMWORD PTR [r8+32]
vpmuldq ymm4, ymm0, ymm4
vpmuludq ymm0, ymm4, ymm14
vpmuldq ymm0, ymm0, ymm15
vpsubq ymm4, ymm4, ymm0
vpblendd ymm4, ymm2, ymm4, 170
vmovdqu ymm2, YMMWORD PTR [rsi+64]
vmovdqu ymm0, YMMWORD PTR [rsi+68]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+64]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+68]
vmovdqu ymm1, YMMWORD PTR [rsi+1088]
vmovdqu ymm5, YMMWORD PTR [rsi+1092]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+1088]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+1092]
vpaddq ymm2, ymm2, ymm1
vpaddq ymm5, ymm0, ymm5
vmovdqu ymm0, YMMWORD PTR [rsi+2112]
vmovdqu ymm1, YMMWORD PTR [rsi+2116]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+2112]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+2116]
vpaddq ymm2, ymm2, ymm0
vpaddq ymm5, ymm5, ymm1
vmovdqu ymm1, YMMWORD PTR [rsi+3136]
vmovdqu ymm0, YMMWORD PTR [rsi+3140]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+3136]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+3140]
vpaddq ymm1, ymm2, ymm1
vpaddq ymm5, ymm5, ymm0
vmovdqu ymm0, YMMWORD PTR [rsi+4160]
vmovdqu ymm2, YMMWORD PTR [rsi+4164]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+4160]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+4164]
vpaddq ymm0, ymm1, ymm0
vpaddq ymm5, ymm5, ymm2
vmovdqu ymm2, YMMWORD PTR [rsi+5184]
vmovdqu ymm1, YMMWORD PTR [rsi+5188]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+5184]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+5188]
vpaddq ymm0, ymm0, ymm2
vpaddq ymm5, ymm5, ymm1
vmovdqu ymm1, YMMWORD PTR [rsi+6208]
vmovdqu ymm2, YMMWORD PTR [rsi+6212]
vpmuludq ymm1, ymm1, YMMWORD PTR [rdx+6208]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+6212]
vpaddq ymm1, ymm0, ymm1
vpaddq ymm2, ymm5, ymm2
vpaddq ymm5, ymm1, ymm2
vpsubq ymm2, ymm2, ymm1
vpmuludq ymm1, ymm5, ymm14
vpmuldq ymm1, ymm1, ymm15
vpsubq ymm5, ymm5, ymm1
vpshufd ymm5, ymm5, 245
vpmuludq ymm1, ymm2, ymm14
vpmuldq ymm1, ymm1, ymm15
vpsubq ymm2, ymm2, ymm1
vpshufd ymm2, ymm2, 245
vmovdqu ymm1, YMMWORD PTR [r8+64]
vpmuldq ymm2, ymm2, ymm1
vpmuludq ymm1, ymm2, ymm14
vpmuldq ymm1, ymm1, ymm15
vpsubq ymm1, ymm2, ymm1
vpblendd ymm1, ymm5, ymm1, 170
vmovdqu ymm5, YMMWORD PTR [rsi+96]
vmovdqu ymm2, YMMWORD PTR [rsi+100]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+96]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+100]
vmovdqu ymm0, YMMWORD PTR [rsi+1120]
vmovdqu ymm6, YMMWORD PTR [rsi+1124]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+1120]
vpmuludq ymm6, ymm6, YMMWORD PTR [rdx+1124]
vpaddq ymm5, ymm5, ymm0
vpaddq ymm6, ymm2, ymm6
vmovdqu ymm2, YMMWORD PTR [rsi+2144]
vmovdqu ymm0, YMMWORD PTR [rsi+2148]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+2144]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+2148]
vpaddq ymm5, ymm5, ymm2
vpaddq ymm0, ymm6, ymm0
vmovdqu ymm6, YMMWORD PTR [rsi+3168]
vmovdqu ymm2, YMMWORD PTR [rsi+3172]
vpmuludq ymm6, ymm6, YMMWORD PTR [rdx+3168]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+3172]
vpaddq ymm5, ymm5, ymm6
vpaddq ymm0, ymm0, ymm2
vmovdqu ymm2, YMMWORD PTR [rsi+4192]
vmovdqu ymm6, YMMWORD PTR [rsi+4196]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+4192]
vpmuludq ymm6, ymm6, YMMWORD PTR [rdx+4196]
vpaddq ymm5, ymm5, ymm2
vpaddq ymm6, ymm0, ymm6
vmovdqu ymm0, YMMWORD PTR [rsi+5216]
vmovdqu ymm2, YMMWORD PTR [rsi+5220]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+5216]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+5220]
vpaddq ymm5, ymm5, ymm0
vpaddq ymm6, ymm6, ymm2
vmovdqu ymm2, YMMWORD PTR [rsi+6240]
vmovdqu ymm0, YMMWORD PTR [rsi+6244]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+6240]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+6244]
vpaddq ymm5, ymm5, ymm2
vpaddq ymm0, ymm6, ymm0
vpaddq ymm6, ymm5, ymm0
vpsubq ymm0, ymm0, ymm5
vpmuludq ymm5, ymm6, ymm14
vpmuldq ymm5, ymm5, ymm15
vpsubq ymm6, ymm6, ymm5
vpshufd ymm6, ymm6, 245
vpmuludq ymm5, ymm0, ymm14
vpmuldq ymm5, ymm5, ymm15
vpsubq ymm5, ymm0, ymm5
vpshufd ymm5, ymm5, 245
vmovdqu ymm0, YMMWORD PTR [r8+96]
vpmuldq ymm5, ymm5, ymm0
vpmuludq ymm0, ymm5, ymm14
vpmuldq ymm0, ymm0, ymm15
vpsubq ymm0, ymm5, ymm0
vpblendd ymm6, ymm6, ymm0, 170
vmovdqu ymm0, YMMWORD PTR [rsi+128]
vmovdqu ymm5, YMMWORD PTR [rsi+132]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+128]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+132]
vmovdqu ymm2, YMMWORD PTR [rsi+1152]
vmovdqu ymm7, YMMWORD PTR [rsi+1156]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+1152]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+1156]
vpaddq ymm0, ymm0, ymm2
vpaddq ymm7, ymm5, ymm7
vmovdqu ymm5, YMMWORD PTR [rsi+2176]
vmovdqu ymm2, YMMWORD PTR [rsi+2180]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+2176]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+2180]
vpaddq ymm5, ymm0, ymm5
vpaddq ymm7, ymm7, ymm2
vmovdqu ymm2, YMMWORD PTR [rsi+3200]
vmovdqu ymm0, YMMWORD PTR [rsi+3204]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+3200]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+3204]
vpaddq ymm2, ymm5, ymm2
vpaddq ymm0, ymm7, ymm0
vmovdqu ymm7, YMMWORD PTR [rsi+4224]
vmovdqu ymm5, YMMWORD PTR [rsi+4228]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+4224]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+4228]
vpaddq ymm7, ymm2, ymm7
vpaddq ymm5, ymm0, ymm5
vmovdqu ymm0, YMMWORD PTR [rsi+5248]
vmovdqu ymm2, YMMWORD PTR [rsi+5252]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+5248]
vpmuludq ymm2, ymm2, YMMWORD PTR [rdx+5252]
vpaddq ymm0, ymm7, ymm0
vpaddq ymm2, ymm5, ymm2
vmovdqu ymm5, YMMWORD PTR [rsi+6272]
vmovdqu ymm7, YMMWORD PTR [rsi+6276]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+6272]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+6276]
vpaddq ymm5, ymm0, ymm5
vpaddq ymm7, ymm2, ymm7
vpaddq ymm2, ymm5, ymm7
vpsubq ymm5, ymm7, ymm5
vpmuludq ymm7, ymm2, ymm14
vpmuldq ymm7, ymm7, ymm15
vpsubq ymm7, ymm2, ymm7
vpshufd ymm7, ymm7, 245
vpmuludq ymm2, ymm5, ymm14
vpmuldq ymm2, ymm2, ymm15
vpsubq ymm2, ymm5, ymm2
vpshufd ymm2, ymm2, 245
vmovdqu ymm5, YMMWORD PTR [r8+128]
vpmuldq ymm5, ymm2, ymm5
vpmuludq ymm2, ymm5, ymm14
vpmuldq ymm2, ymm2, ymm15
vpsubq ymm2, ymm5, ymm2
vpblendd ymm2, ymm7, ymm2, 170
vmovdqu ymm7, YMMWORD PTR [rsi+160]
vmovdqu ymm5, YMMWORD PTR [rsi+164]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+160]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+164]
vmovdqu ymm0, YMMWORD PTR [rsi+1184]
vmovdqu ymm8, YMMWORD PTR [rsi+1188]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+1184]
vpmuludq ymm8, ymm8, YMMWORD PTR [rdx+1188]
vpaddq ymm0, ymm7, ymm0
vpaddq ymm5, ymm5, ymm8
vmovdqu ymm8, YMMWORD PTR [rsi+2208]
vmovdqu ymm7, YMMWORD PTR [rsi+2212]
vpmuludq ymm8, ymm8, YMMWORD PTR [rdx+2208]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+2212]
vpaddq ymm0, ymm0, ymm8
vpaddq ymm7, ymm5, ymm7
vmovdqu ymm5, YMMWORD PTR [rsi+3232]
vmovdqu ymm8, YMMWORD PTR [rsi+3236]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+3232]
vpmuludq ymm8, ymm8, YMMWORD PTR [rdx+3236]
vpaddq ymm0, ymm0, ymm5
vpaddq ymm7, ymm7, ymm8
vmovdqu ymm8, YMMWORD PTR [rsi+4256]
vmovdqu ymm5, YMMWORD PTR [rsi+4260]
vpmuludq ymm8, ymm8, YMMWORD PTR [rdx+4256]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+4260]
vpaddq ymm8, ymm0, ymm8
vpaddq ymm7, ymm7, ymm5
vmovdqu ymm5, YMMWORD PTR [rsi+5280]
vmovdqu ymm0, YMMWORD PTR [rsi+5284]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+5280]
vpmuludq ymm0, ymm0, YMMWORD PTR [rdx+5284]
vpaddq ymm8, ymm8, ymm5
vpaddq ymm0, ymm7, ymm0
vmovdqu ymm7, YMMWORD PTR [rsi+6304]
vmovdqu ymm5, YMMWORD PTR [rsi+6308]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+6304]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+6308]
vpaddq ymm8, ymm8, ymm7
vpaddq ymm5, ymm0, ymm5
vpaddq ymm0, ymm8, ymm5
vpsubq ymm8, ymm5, ymm8
vpmuludq ymm5, ymm0, ymm14
vpmuldq ymm5, ymm5, ymm15
vpsubq ymm0, ymm0, ymm5
vpshufd ymm0, ymm0, 245
vpmuludq ymm5, ymm8, ymm14
vpmuldq ymm5, ymm5, ymm15
vpsubq ymm8, ymm8, ymm5
vpshufd ymm8, ymm8, 245
vmovdqu ymm5, YMMWORD PTR [r8+160]
vpmuldq ymm5, ymm8, ymm5
vpmuludq ymm8, ymm5, ymm14
vpmuldq ymm8, ymm8, ymm15
vpsubq ymm5, ymm5, ymm8
vpblendd ymm0, ymm0, ymm5, 170
vmovdqu ymm5, YMMWORD PTR [rsi+192]
vmovdqu ymm8, YMMWORD PTR [rsi+196]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+192]
vpmuludq ymm8, ymm8, YMMWORD PTR [rdx+196]
vmovdqu ymm7, YMMWORD PTR [rsi+1216]
vmovdqu ymm9, YMMWORD PTR [rsi+1220]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+1216]
vpmuludq ymm9, ymm9, YMMWORD PTR [rdx+1220]
vpaddq ymm7, ymm5, ymm7
vpaddq ymm8, ymm8, ymm9
vmovdqu ymm9, YMMWORD PTR [rsi+2240]
vmovdqu ymm5, YMMWORD PTR [rsi+2244]
vpmuludq ymm9, ymm9, YMMWORD PTR [rdx+2240]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+2244]
vpaddq ymm9, ymm7, ymm9
vpaddq ymm8, ymm8, ymm5
vmovdqu ymm5, YMMWORD PTR [rsi+3264]
vmovdqu ymm7, YMMWORD PTR [rsi+3268]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+3264]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+3268]
vpaddq ymm9, ymm9, ymm5
vpaddq ymm7, ymm8, ymm7
vmovdqu ymm8, YMMWORD PTR [rsi+4288]
vmovdqu ymm5, YMMWORD PTR [rsi+4292]
vpmuludq ymm8, ymm8, YMMWORD PTR [rdx+4288]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+4292]
vpaddq ymm8, ymm9, ymm8
vpaddq ymm7, ymm7, ymm5
vmovdqu ymm5, YMMWORD PTR [rsi+5312]
vmovdqu ymm9, YMMWORD PTR [rsi+5316]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+5312]
vpmuludq ymm9, ymm9, YMMWORD PTR [rdx+5316]
vpaddq ymm5, ymm8, ymm5
vpaddq ymm7, ymm7, ymm9
vmovdqu ymm9, YMMWORD PTR [rsi+6336]
vmovdqu ymm8, YMMWORD PTR [rsi+6340]
vpmuludq ymm9, ymm9, YMMWORD PTR [rdx+6336]
vpmuludq ymm8, ymm8, YMMWORD PTR [rdx+6340]
vpaddq ymm9, ymm5, ymm9
vpaddq ymm7, ymm7, ymm8
vpaddq ymm8, ymm9, ymm7
vpsubq ymm7, ymm7, ymm9
vpmuludq ymm9, ymm8, ymm14
vpmuldq ymm9, ymm9, ymm15
vpsubq ymm8, ymm8, ymm9
vpshufd ymm8, ymm8, 245
vpmuludq ymm9, ymm7, ymm14
vpmuldq ymm9, ymm9, ymm15
vpsubq ymm9, ymm7, ymm9
vpshufd ymm9, ymm9, 245
vmovdqu ymm7, YMMWORD PTR [r8+192]
vpmuldq ymm7, ymm9, ymm7
vpmuludq ymm9, ymm7, ymm14
vpmuldq ymm9, ymm9, ymm15
vpsubq ymm9, ymm7, ymm9
vpblendd ymm8, ymm8, ymm9, 170
vmovdqu ymm9, YMMWORD PTR [rsi+224]
vmovdqu ymm7, YMMWORD PTR [rsi+228]
vpmuludq ymm9, ymm9, YMMWORD PTR [rdx+224]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+228]
vmovdqu ymm5, YMMWORD PTR [rsi+1248]
vmovdqu ymm10, YMMWORD PTR [rsi+1252]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+1248]
vpmuludq ymm10, ymm10, YMMWORD PTR [rdx+1252]
vpaddq ymm9, ymm9, ymm5
vpaddq ymm10, ymm7, ymm10
vmovdqu ymm7, YMMWORD PTR [rsi+2272]
vmovdqu ymm5, YMMWORD PTR [rsi+2276]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+2272]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+2276]
vpaddq ymm7, ymm9, ymm7
vpaddq ymm10, ymm10, ymm5
vmovdqu ymm5, YMMWORD PTR [rsi+3296]
vmovdqu ymm9, YMMWORD PTR [rsi+3300]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+3296]
vpmuludq ymm9, ymm9, YMMWORD PTR [rdx+3300]
vpaddq ymm7, ymm7, ymm5
vpaddq ymm9, ymm10, ymm9
vmovdqu ymm10, YMMWORD PTR [rsi+4320]
vmovdqu ymm5, YMMWORD PTR [rsi+4324]
vpmuludq ymm10, ymm10, YMMWORD PTR [rdx+4320]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+4324]
vpaddq ymm10, ymm7, ymm10
vpaddq ymm5, ymm9, ymm5
vmovdqu ymm9, YMMWORD PTR [rsi+5344]
vmovdqu ymm7, YMMWORD PTR [rsi+5348]
vpmuludq ymm9, ymm9, YMMWORD PTR [rdx+5344]
vpmuludq ymm7, ymm7, YMMWORD PTR [rdx+5348]
vpaddq ymm10, ymm10, ymm9
vpaddq ymm7, ymm5, ymm7
vmovdqu ymm5, YMMWORD PTR [rsi+6368]
vmovdqu ymm9, YMMWORD PTR [rsi+6372]
vpmuludq ymm5, ymm5, YMMWORD PTR [rdx+6368]
vpmuludq ymm9, ymm9, YMMWORD PTR [rdx+6372]
vpaddq ymm10, ymm10, ymm5
vpaddq ymm7, ymm7, ymm9
vpaddq ymm9, ymm10, ymm7
vpsubq ymm10, ymm7, ymm10
vpmuludq ymm7, ymm9, ymm14
vpmuldq ymm7, ymm7, ymm15
vpsubq ymm7, ymm9, ymm7
vpshufd ymm7, ymm7, 245
vpmuludq ymm9, ymm10, ymm14
vpmuldq ymm9, ymm9, ymm15
vpsubq ymm10, ymm10, ymm9
vpshufd ymm10, ymm10, 245
vmovdqu ymm9, YMMWORD PTR [r8+224]
vpmuldq ymm10, ymm10, ymm9
vpmuludq ymm9, ymm10, ymm14
vpmuldq ymm9, ymm9, ymm15
vpsubq ymm10, ymm10, ymm9
vpblendd ymm10, ymm7, ymm10, 170
vperm2i128 ymm7, ymm3, ymm4, 32
vperm2i128 ymm4, ymm3, ymm4, 49
vpunpcklqdq ymm3, ymm7, ymm4
vpunpckhqdq ymm4, ymm7, ymm4
vmovdqu ymm7, YMMWORD PTR [r8+256]
vpshufd ymm9, ymm7, 245
vpsubd ymm5, ymm4, ymm3
vpaddd ymm3, ymm3, ymm4
vpshufd ymm4, ymm5, 245
vpmuldq ymm11, ymm5, ymm7
vpmuldq ymm4, ymm4, ymm7
vpshufd ymm11, ymm11, 245
vpblendd ymm11, ymm11, ymm4, 170
vpmulld ymm5, ymm5, ymm9
vpmulld ymm11, ymm11, ymm15
vpsubd ymm11, ymm5, ymm11
vpunpcklqdq ymm5, ymm3, ymm11
vpunpckhqdq ymm11, ymm3, ymm11
vmovdqu ymm3, YMMWORD PTR [r8+288]
vpshufd ymm9, ymm3, 245
vpsubd ymm4, ymm11, ymm5
vpaddd ymm5, ymm5, ymm11
vpshufd ymm11, ymm4, 245
vpmuldq ymm7, ymm4, ymm3
vpmuldq ymm11, ymm11, ymm3
vpshufd ymm7, ymm7, 245
vpblendd ymm11, ymm7, ymm11, 170
vpmulld ymm4, ymm4, ymm9
vpmulld ymm11, ymm11, ymm15
vpsubd ymm11, ymm4, ymm11
vperm2i128 ymm4, ymm5, ymm11, 32
vperm2i128 ymm11, ymm5, ymm11, 49
vperm2i128 ymm5, ymm1, ymm6, 32
vperm2i128 ymm1, ymm1, ymm6, 49
vpunpcklqdq ymm6, ymm5, ymm1
vpunpckhqdq ymm5, ymm5, ymm1
vmovdqu ymm1, YMMWORD PTR [r8+320]
vpshufd ymm9, ymm1, 245
vpsubd ymm7, ymm5, ymm6
vpaddd ymm5, ymm6, ymm5
vpshufd ymm6, ymm7, 245
vpmuldq ymm3, ymm7, ymm1
vpmuldq ymm6, ymm6, ymm1
vpshufd ymm3, ymm3, 245
vpblendd ymm3, ymm3, ymm6, 170
vpmulld ymm7, ymm7, ymm9
vpmulld ymm3, ymm3, ymm15
vpsubd ymm3, ymm7, ymm3
vpunpcklqdq ymm7, ymm5, ymm3
vpunpckhqdq ymm5, ymm5, ymm3
vmovdqu ymm3, YMMWORD PTR [r8+352]
vpshufd ymm9, ymm3, 245
vpsubd ymm6, ymm5, ymm7
vpaddd ymm7, ymm7, ymm5
vpshufd ymm5, ymm6, 245
vpmuldq ymm1, ymm6, ymm3
vpmuldq ymm5, ymm5, ymm3
vpshufd ymm1, ymm1, 245
vpblendd ymm1, ymm1, ymm5, 170
vpmulld ymm6, ymm6, ymm9
vpmulld ymm1, ymm1, ymm15
vpsubd ymm6, ymm6, ymm1
vperm2i128 ymm1, ymm7, ymm6, 32
vperm2i128 ymm7, ymm7, ymm6, 49
vperm2i128 ymm6, ymm2, ymm0, 32
vperm2i128 ymm2, ymm2, ymm0, 49
vpunpcklqdq ymm0, ymm6, ymm2
vpunpckhqdq ymm2, ymm6, ymm2
vmovdqu ymm6, YMMWORD PTR [r8+384]
vpshufd ymm9, ymm6, 245
vpsubd ymm5, ymm2, ymm0
vpaddd ymm0, ymm0, ymm2
vpshufd ymm2, ymm5, 245
vpmuldq ymm3, ymm5, ymm6
vpmuldq ymm6, ymm2, ymm6
vpshufd ymm3, ymm3, 245
vpblendd ymm3, ymm3, ymm6, 170
vpmulld ymm5, ymm5, ymm9
vpmulld ymm3, ymm3, ymm15
vpsubd ymm5, ymm5, ymm3
vpunpcklqdq ymm3, ymm0, ymm5
vpunpckhqdq ymm5, ymm0, ymm5
vmovdqu ymm0, YMMWORD PTR [r8+416]
vpshufd ymm9, ymm0, 245
vpsubd ymm6, ymm5, ymm3
vpaddd ymm3, ymm3, ymm5
vpshufd ymm5, ymm6, 245
vpmuldq ymm2, ymm6, ymm0
vpmuldq ymm5, ymm5, ymm0
vpshufd ymm2, ymm2, 245
vpblendd ymm5, ymm2, ymm5, 170
vpmulld ymm9, ymm6, ymm9
vpmulld ymm5, ymm5, ymm15
vpsubd ymm5, ymm9, ymm5
vperm2i128 ymm9, ymm3, ymm5, 32
vperm2i128 ymm5, ymm3, ymm5, 49
vperm2i128 ymm3, ymm8, ymm10, 32
vperm2i128 ymm8, ymm8, ymm10, 49
vpunpcklqdq ymm10, ymm3, ymm8
vpunpckhqdq ymm8, ymm3, ymm8
vmovdqu ymm3, YMMWORD PTR [r8+448]
vpshufd ymm6, ymm3, 245
vpsubd ymm2, ymm8, ymm10
vpaddd ymm10, ymm10, ymm8
vpshufd ymm8, ymm2, 245
vpmuldq ymm0, ymm2, ymm3
vpmuldq ymm8, ymm8, ymm3
vpshufd ymm0, ymm0, 245
vpblendd ymm0, ymm0, ymm8, 170
vpmulld ymm2, ymm2, ymm6
vpmulld ymm0, ymm0, ymm15
vpsubd ymm2, ymm2, ymm0
vpunpcklqdq ymm0, ymm10, ymm2
vpunpckhqdq ymm2, ymm10, ymm2
vmovdqu ymm10, YMMWORD PTR [r8+480]
vpshufd ymm6, ymm10, 245
vpsubd ymm8, ymm2, ymm0
vpaddd ymm2, ymm0, ymm2
vpshufd ymm0, ymm8, 245
vpmuldq ymm3, ymm8, ymm10
vpmuldq ymm10, ymm0, ymm10
vpshufd ymm3, ymm3, 245
vpblendd ymm3, ymm3, ymm10, 170
vpmulld ymm8, ymm8, ymm6
vpmulld ymm3, ymm3, ymm15
vpsubd ymm3, ymm8, ymm3
vperm2i128 ymm8, ymm2, ymm3, 32
vperm2i128 ymm2, ymm2, ymm3, 49
vmovdqu ymm3, YMMWORD PTR [r8+512]
vpshufd ymm6, ymm3, 245
vpsubd ymm10, ymm11, ymm4
vpaddd ymm4, ymm4, ymm11
vpshufd ymm11, ymm10, 245
vpmuldq ymm0, ymm10, ymm3
vpmuldq ymm11, ymm11, ymm3
vpshufd ymm0, ymm0, 245
vpblendd ymm11, ymm0, ymm11, 170
vpmulld ymm10, ymm10, ymm6
vpmulld ymm11, ymm11, ymm15
vpsubd ymm11, ymm10, ymm11
vmovdqu ymm10, YMMWORD PTR [r8+544]
vpshufd ymm6, ymm10, 245
vpsubd ymm0, ymm7, ymm1
vpaddd ymm7, ymm1, ymm7
vpshufd ymm1, ymm0, 245
vpmuldq ymm3, ymm0, ymm10
vpmuldq ymm10, ymm1, ymm10
vpshufd ymm3, ymm3, 245
vpblendd ymm10, ymm3, ymm10, 170
vpmulld ymm0, ymm0, ymm6
vpmulld ymm10, ymm10, ymm15
vpsubd ymm0, ymm0, ymm10
vmovdqu ymm10, YMMWORD PTR [r8+576]
vpshufd ymm6, ymm10, 245
vpsubd ymm3, ymm5, ymm9
vpaddd ymm5, ymm9, ymm5
vpshufd ymm9, ymm3, 245
vpmuldq ymm1, ymm3, ymm10
vpmuldq ymm9, ymm9, ymm10
vpshufd ymm1, ymm1, 245
vpblendd ymm9, ymm1, ymm9, 170
vpmulld ymm6, ymm3, ymm6
vpmulld ymm9, ymm9, ymm15
vpsubd ymm6, ymm6, ymm9
vmovdqu ymm9, YMMWORD PTR [r8+608]
vpshufd ymm3, ymm9, 245
vpsubd ymm1, ymm2, ymm8
vpaddd ymm8, ymm8, ymm2
vpshufd ymm2, ymm1, 245
vpmuldq ymm10, ymm1, ymm9
vpmuldq ymm9, ymm2, ymm9
vpshufd ymm10, ymm10, 245
vpblendd ymm9, ymm10, ymm9, 170
vpmulld ymm3, ymm1, ymm3
vpmulld ymm9, ymm9, ymm15
vpsubd ymm9, ymm3, ymm9
vmovdqu ymm3, YMMWORD PTR [r8+640]
vpshufd ymm1, ymm3, 245
vpsubd ymm10, ymm7, ymm4
vpaddd ymm7, ymm4, ymm7
vpshufd ymm4, ymm10, 245
vpmuldq ymm2, ymm10, ymm3
vpmuldq ymm4, ymm4, ymm3
vpshufd ymm2, ymm2, 245
vpblendd ymm2, ymm2, ymm4, 170
vpmulld ymm10, ymm10, ymm1
vpmulld ymm2, ymm2, ymm15
vpsubd ymm10, ymm10, ymm2
vpsubd ymm2, ymm0, ymm11
vpaddd ymm11, ymm11, ymm0
vpshufd ymm0, ymm2, 245
vpmuldq ymm4, ymm2, ymm3
vpmuldq ymm0, ymm0, ymm3
vpshufd ymm4, ymm4, 245
vpblendd ymm4, ymm4, ymm0, 170
vpmulld ymm2, ymm2, ymm1
vpmulld ymm4, ymm4, ymm15
vpsubd ymm4, ymm2, ymm4
vmovdqu ymm2, YMMWORD PTR [r8+672]
vpshufd ymm1, ymm2, 245
vpsubd ymm0, ymm8, ymm5
vpaddd ymm5, ymm5, ymm8
vpshufd ymm8, ymm0, 245
vpmuldq ymm3, ymm0, ymm2
vpmuldq ymm8, ymm8, ymm2
vpshufd ymm3, ymm3, 245
vpblendd ymm8, ymm3, ymm8, 170
vpmulld ymm0, ymm0, ymm1
vpmulld ymm8, ymm8, ymm15
vpsubd ymm0, ymm0, ymm8
vpsubd ymm8, ymm9, ymm6
vpaddd ymm6, ymm6, ymm9
vpshufd ymm9, ymm8, 245
vpmuldq ymm3, ymm8, ymm2
vpmuldq ymm2, ymm9, ymm2
vpshufd ymm3, ymm3, 245
vpblendd ymm2, ymm3, ymm2, 170
vpmulld ymm8, ymm8, ymm1
vpmulld ymm2, ymm2, ymm15
vpsubd ymm8, ymm8, ymm2
vmovdqu ymm2, YMMWORD PTR [r8+704]
vpshufd ymm1, ymm2, 245
vpsubd ymm3, ymm5, ymm7
vpaddd ymm7, ymm7, ymm5
vpshufd ymm5, ymm3, 245
vpmuldq ymm9, ymm3, ymm2
vpmuldq ymm5, ymm5, ymm2
vpshufd ymm9, ymm9, 245
vpblendd ymm5, ymm9, ymm5, 170
vpmulld ymm3, ymm3, ymm1
vpmulld ymm5, ymm5, ymm15
vpsubd ymm5, ymm3, ymm5
vpsubd ymm3, ymm6, ymm11
vpaddd ymm11, ymm11, ymm6
vpshufd ymm6, ymm3, 245
vpmuldq ymm9, ymm3, ymm2
vpmuldq ymm6, ymm6, ymm2
vpshufd ymm9, ymm9, 245
vpblendd ymm6, ymm9, ymm6, 170
vpmulld ymm3, ymm3, ymm1
vpmulld ymm6, ymm6, ymm15
vpsubd ymm6, ymm3, ymm6
vpsubd ymm3, ymm0, ymm10
vpaddd ymm0, ymm10, ymm0
vpshufd ymm10, ymm3, 245
vpmuldq ymm9, ymm3, ymm2
vpmuldq ymm10, ymm10, ymm2
vpshufd ymm9, ymm9, 245
vpblendd ymm9, ymm9, ymm10, 170
vpmulld ymm3, ymm3, ymm1
vpmulld ymm9, ymm9, ymm15
vpsubd ymm3, ymm3, ymm9
vpsubd ymm9, ymm8, ymm4
vpaddd ymm4, ymm4, ymm8
vpshufd ymm8, ymm9, 245
vpmuldq ymm10, ymm9, ymm2
vpmuldq ymm2, ymm8, ymm2
vpshufd ymm10, ymm10, 245
vpblendd ymm10, ymm10, ymm2, 170
vpmulld ymm9, ymm9, ymm1
vpmulld ymm10, ymm10, ymm15
vpsubd ymm9, ymm9, ymm10
vmovdqu YMMWORD PTR [rdi+0], ymm7
vmovdqu YMMWORD PTR [rdi+32], ymm11
vmovdqu YMMWORD PTR [rdi+64], ymm0
vmovdqu YMMWORD PTR [rdi+96], ymm4
vmovdqu YMMWORD PTR [rdi+128], ymm5
vmovdqu YMMWORD PTR [rdi+160], ymm6
vmovdqu YMMWORD PTR [rdi+192], ymm3
vmovdqu YMMWORD PTR [rdi+224], ymm9
add rdi,256
add rsi,256
add rdx,256
add r8,736
sub rcx,1
jne r7l_a
pop rdi
mov ecx,8
r7l_b:
vmovdqu ymm0, YMMWORD PTR [rdi+0]
vmovdqu ymm1, YMMWORD PTR [rdi+256]
vmovdqu ymm2, YMMWORD PTR [rdi+512]
vmovdqu ymm3, YMMWORD PTR [rdi+768]
vmovdqu ymm4, YMMWORD PTR [r9+64]
vpshufd ymm5, ymm4, 245
vpsubd ymm6, ymm1, ymm0
vpaddd ymm1, ymm0, ymm1
vpshufd ymm0, ymm6, 245
vpmuldq ymm7, ymm6, ymm4
vpmuldq ymm4, ymm0, ymm4
vpshufd ymm7, ymm7, 245
vpblendd ymm4, ymm7, ymm4, 170
vpmulld ymm6, ymm6, ymm5
vpmulld ymm4, ymm4, ymm15
vpsubd ymm6, ymm6, ymm4
vmovdqu ymm4, YMMWORD PTR [r9+96]
vpshufd ymm5, ymm4, 245
vpsubd ymm7, ymm3, ymm2
vpaddd ymm2, ymm2, ymm3
vpshufd ymm3, ymm7, 245
vpmuldq ymm0, ymm7, ymm4
vpmuldq ymm4, ymm3, ymm4
vpshufd ymm0, ymm0, 245
vpblendd ymm4, ymm0, ymm4, 170
vpmulld ymm7, ymm7, ymm5
vpmulld ymm4, ymm4, ymm15
vpsubd ymm4, ymm7, ymm4
vmovdqu ymm7, YMMWORD PTR [r9+128]
vpshufd ymm5, ymm7, 245
vpsubd ymm0, ymm2, ymm1
vpaddd ymm1, ymm1, ymm2
vpshufd ymm2, ymm0, 245
vpmuldq ymm3, ymm0, ymm7
vpmuldq ymm2, ymm2, ymm7
vpshufd ymm3, ymm3, 245
vpblendd ymm2, ymm3, ymm2, 170
vpmulld ymm0, ymm0, ymm5
vpmulld ymm2, ymm2, ymm15
vpsubd ymm2, ymm0, ymm2
vmovdqu ymm0, YMMWORD PTR [r9+160]
vpshufd ymm5, ymm0, 245
vpsubd ymm3, ymm4, ymm6
vpaddd ymm6, ymm6, ymm4
vpshufd ymm4, ymm3, 245
vpmuldq ymm7, ymm3, ymm0
vpmuldq ymm0, ymm4, ymm0
vpshufd ymm7, ymm7, 245
vpblendd ymm0, ymm7, ymm0, 170
vpmulld ymm5, ymm3, ymm5
vpmulld ymm0, ymm0, ymm15
vpsubd ymm5, ymm5, ymm0
vmovdqu ymm0, YMMWORD PTR [r9+192]
vpshufd ymm3, ymm0, 245
vpshufd ymm7, ymm1, 245
vpmuldq ymm4, ymm1, ymm0
vpmuldq ymm0, ymm7, ymm0
vpshufd ymm4, ymm4, 245
vpblendd ymm0, ymm4, ymm0, 170
vpmulld ymm3, ymm1, ymm3
vpmulld ymm0, ymm0, ymm15
vpsubd ymm3, ymm3, ymm0
vpaddd ymm0, ymm3, ymm15
vpminud ymm3, ymm3, ymm0
vpsubd ymm0, ymm3, ymm15
vpminud ymm3, ymm3, ymm0
vpsubd ymm6, ymm6, ymm15
vpaddd ymm0, ymm6, ymm15
vpminud ymm6, ymm6, ymm0
vpsubd ymm0, ymm6, ymm15
vpminud ymm0, ymm6, ymm0
vpaddd ymm6, ymm2, ymm15
vpminud ymm6, ymm2, ymm6
vpsubd ymm2, ymm6, ymm15
vpminud ymm6, ymm6, ymm2
vpaddd ymm2, ymm5, ymm15
vpminud ymm5, ymm5, ymm2
vpsubd ymm2, ymm5, ymm15
vpminud ymm2, ymm5, ymm2
vmovdqu YMMWORD PTR [rdi+0], ymm3
vmovdqu YMMWORD PTR [rdi+256], ymm0
vmovdqu YMMWORD PTR [rdi+512], ymm6
vmovdqu YMMWORD PTR [rdi+768], ymm2
add rdi,32
sub rcx,1
jne r7l_b
vzeroupper
ret
.section .rodata.mb,"a",@progbits
.p2align 6
zt2:
.long 8380417,8380417,8380417,8380417,8380417,8380417,8380417,8380417
.long 92184587,92184587,92184587,92184587,92184587,92184587,92184587,92184587
.long 8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607
.long 2464201481,4291395073,2464201481,4291395073,2464201481,4291395073,2464201481,4291395073
.long 1929875198,3765607,1929875198,3765607,1929875198,3765607,1929875198,3765607
.long 1927777021,3761513,1927777021,3761513,1927777021,3761513,1927777021,3761513
.long 2654200252,4291765802,2654200252,4291765802,2654200252,4291765802,2654200252,4291765802
.long 3986604501,4294365613,3986604501,4294365613,3986604501,4294365613,3986604501,4294365613
.long 1815525077,3542485,1815525077,3542485,1815525077,3542485,1815525077,3542485
.long 2817056488,4292083570,2817056488,4292083570,2817056488,4292083570,2817056488,4292083570
.long 1374673747,2682288,1374673747,2682288,1374673747,2682288,1374673747,2682288
.long 1091570561,2129892,1091570561,2129892,1091570561,2129892,1091570561,2129892
.long 2682805976,4291821618,2682805976,4291821618,2682805976,4291821618,2682805976,4291821618
.long 1929495947,3764867,1929495947,3764867,1929495947,3764867,1929495947,3764867
.long 3779781879,4293962057,3779781879,4293962057,3779781879,4293962057,3779781879,4293962057
.long 2654233052,4291765866,2654233052,4291765866,2654233052,4291765866,2654233052,4291765866
.long 285697463,557458,285697463,557458,285697463,557458,285697463,557458
.long 3669113561,4293746119,3669113561,4293746119,3669113561,4293746119,3669113561,4293746119
.long 2567661992,4291596947,2567661992,4291596947,2567661992,4291596947,2567661992,4291596947
.long 2212650896,4290904243,2212650896,4290904243,2212650896,4290904243,2212650896,4290904243
.long 1364982364,2663378,1364982364,2663378,1364982364,2663378,1364982364,2663378
.long 3436726392,4293292681,3436726392,4293292681,3436726392,4293292681,3436726392,4293292681
.long 2488689264,4291442854,2488689264,4291442854,2488689264,4291442854,2488689264,4291442854
.long 4072478048,4294533171,4072478048,4294533171,4072478048,4294533171,4072478048,4294533171
.long 346752664,676590,346752664,676590,346752664,676590,346752664,676590
.long 3610299525,4293631360,3610299525,4293631360,3610299525,4293631360,3610299525,4293631360
.long 2640679466,4291739420,2640679466,4291739420,2640679466,4291739420,2640679466,4291739420
.long 878576921,1714295,878576921,1714295,878576921,1714295,878576921,1714295
.long 1257667337,2453983,1257667337,2453983,1257667337,2453983,1257667337,2453983
.long 748618600,1460718,748618600,1460718,748618600,1460718,748618600,1460718
.long 3965620171,4294324668,3965620171,4294324668,3965620171,4294324668,3965620171,4294324668
.long 2457603038,4291382198,2457603038,4291382198,2457603038,4291382198,2457603038,4291382198
.long 1443016191,2815639,1443016191,2815639,1443016191,2815639,1443016191,2815639
.long 1170414139,2283733,1170414139,2283733,1170414139,2283733,1170414139,2283733
.long 1846138265,3602218,1846138265,3602218,1631226336,3182878,1631226336,3182878
.long 1404529459,2740543,1404529459,2740543,2456912187,4291380850,2456912187,4291380850
.long 2700671741,4291856478,2700671741,4291856478,1076973524,2101410,1076973524,2101410
.long 1898723372,3704823,1898723372,3704823,594436433,1159875,594436433,1159875
.long 202001019,394148,202001019,394148,475984260,928749,475984260,928749
.long 561427818,1095468,561427818,1095468,2497946047,4291460916,2497946047,4291460916
.long 1061813248,2071829,1061813248,2071829,2235233715,4290948307,2235233715,4290948307
.long 1661512036,3241972,1661512036,3241972,1104976547,2156050,1104976547,2156050
.long 1750224323,3415069,1750224323,3415069,901666090,1759347,901666090,1759347
.long 3875979746,4294149760,3875979746,4294149760,2463051943,4291392830,2463051943,4291392830
.long 1925356481,3756790,1925356481,3756790,3302869481,4293031497,3302869481,4293031497
.long 3415010212,4293250308,3415010212,4293250308,2270563444,4291017243,2270563444,4291017243
.long 2810092632,4292069982,2810092632,4292069982,1636082790,3192354,1636082790,3192354
.long 285388938,556856,285388938,556856,1983539117,3870317,1983539117,3870317
.long 1495136972,2917338,1495136972,2917338,950076368,1853806,950076368,1853806
.long 1714807468,3345963,1714807468,3345963,952438995,1858416,952438995,1858416
.long 1574918427,3073009,654783359,1277625,2944286257,4292331823,1974159335,3852015
.long 2143979939,4183372,2643277330,4291744489,2695227961,4291845856,4154511429,4294693236
.long 1285853323,2508980,1039411342,2028118,993005454,1937570,2339406602,4291151571
.long 1440787840,2811291,2765778258,4291983515,3726339872,4293857780,2131021878,4158088
.long 783134478,1528066,247357819,482649,588790216,1148858,2776805729,4292005032
.long 4005095517,4294401693,86965173,169688,1262003603,2462444,2586094583,4291632913
.long 2159672702,4290800871,2507169517,4291478913,1018755525,1987814,2656376329,4291770048
.long 889861155,1736313,120646188,235407,2629261981,4291717142,1669960606,3258457
.long 2973099031,4292388043,916321552,1787943,3069533161,4292576207,3139418744,4292712569
.long 1784632064,3482206,2151221570,4290784381,3628708540,4293667280,3084408998,4292605233
.long 3619656758,4293649618,1261461890,2461387,1555941048,3035980,318346816,621164
.long 1999506068,3901472,3666303009,4293740635,1499481951,2925816,1729304568,3374250
.long 695180180,1356448,2872391672,4292191541,1375177022,2683270,2870837258,4292188508
.long 2517787501,4291499631,1185330464,2312838,3960163579,4294314021,4059646062,4294508133
.long 178766299,348812,4126945056,4294639448,518252220,1011223,3088431102,4292613081
.long 2337919326,4291148669,3309811812,4293045043,3148644265,4292730570,894060583,1744507
.long 1753,4293031876,4292307771,4293511406,2660408,4293187069,4294908148,2772600
.long 898413,3303063718,2931959596,3548823048,1363460238,3382600197,4264653921,1420958686
.long 1182243,87208,636927,4291001990,4291010551,4292670899,4291682381,4291250350
.long 605900043,44694137,326425360,2262746275,2267133792,3118062852,2611446954,2390030882
.long 4294939484,822541,1009365,4292513151,4292987799,1596822,4291010352,4291207831
.long 4280713634,421552614,517299994,3037216934,3280474237,818371958,2267031804,2368239876
.long 4293282143,4291556728,2678278,4291198348,4291416290,635956,4294716850,4292511919
.long 3431325663,2547049738,1372618620,2363379834,2475075203,325927722,4166613614,3036585534
.long 4290821032,4293194708,2192938,4293240208,2387513,4291355546,4294698840,4291786840
.long 2170005223,3386515188,1123881663,3409833957,1223601433,2443943877,4157383481,2664982236
.long 3747250,2296099,1239911,4291128817,3195676,2642980,1254190,4294954879
.long 1920467227,1176751719,635454918,2327745167,1637785316,1354528380,642772911,4288603578
.long 2998219,141835,4294877995,2513018,4293612404,613238,4293657035,4292748829
.long 1536588520,72690498,4249200495,1287922800,3600584567,314284737,3623457973,3158002010
.long 4294508556,4293045302,4040196,4291495227,2039144,4293087418,4294148535,4292788331
.long 4059862850,3309944549,2070602178,2515530449,1045062172,3331529017,3875351933,3178246802
.long 4293343942,2105286,4292592894,4292933489,586241,4293787683,527981,4292223885
.long 3462997677,1078959975,3078085256,3252640339,300448763,3690415129,270590488,2888967985
.long 4293490311,1994046,2491325,4293574137,507927,4293779411,4294242492,4293132770
.long 3538011852,1021949428,1276805128,3580972713,260312805,3686175726,3923504936,3354771937
.long 4291933554,4294628876,2647994,3009748,4292354443,4148469,749577,4290944546
.long 2740173224,4121526901,1357098057,1542497137,2955879016,2126092136,384158533,2233306201
.long 3980599,2569011,4293351766,1723229,1665318,2028038,1163598,4291598023
.long 2040058690,1316619236,3467007480,883155599,853476187,1039370342,596344473,2568213443
.long 3994671,4294955417,4293596779,3020393,3363542,214880,545376,4294196855
.long 2047270596,4288879303,3592576747,1547952704,1723816713,110126092,279505433,3900115954
.long 3105558,4293863952,508145,4294413578,860144,3430436,140244,4293453144
.long 1591599803,3729503024,260424530,4011186584,440824168,1758099917,71875110,3518963749
.long 4292782212,3123762,2358373,4292774209,4291952876,4293250482,2926054,4294574589
.long 3175110812,1600929361,1208667171,3171009271,2750075757,3415099387,1499603926,4093704791
.long 4294664291,3531229,4290992811,4291193565,1900052,4294185421,1054478,4294235862
.long 4139677104,1809756372,2258042034,2360928545,973777462,3894256024,540420426,3920107058
.long 151046689,294725,151046689,294725,151046689,294725,151046689,294725
.long 8395782,16382,8395782,16382,8395782,16382,8395782,16382
.p2align 6
i26_t:
.long 8380417,8380417,8380417,8380417,8380417,8380417,8380417,8380417
.long 58728449,58728449,58728449,58728449,58728449,58728449,58728449,58728449
.long 4243596816,4294867061,4243596816,4294867061,4243596816,4294867061,4243596816,4294867061
.long 4256189976,4294891633,4256189976,4294891633,4256189976,4294891633,4256189976,4294891633
.long 151046689,294725,151046689,294725,151046689,294725,151046689,294725
.long 2464201481,4291395073,2464201481,4291395073,2464201481,4291395073,2464201481,4291395073
.long 8395782,16382,8395782,16382,8395782,16382,8395782,16382
.long 4294235862,4291193565,1054478,4290992811,4294185421,3531229,1900052,4294664291
.long 3920107058,2360928545,540420426,2258042034,3894256024,1809756372,973777462,4139677104
.long 4294574589,4292774209,2926054,2358373,4293250482,3123762,4291952876,4292782212
.long 4093704791,3171009271,1499603926,1208667171,3415099387,1600929361,2750075757,3175110812
.long 4293453144,4294413578,140244,508145,3430436,4293863952,860144,3105558
.long 3518963749,4011186584,71875110,260424530,1758099917,3729503024,440824168,1591599803
.long 4294196855,3020393,545376,4293596779,214880,4294955417,3363542,3994671
.long 3900115954,1547952704,279505433,3592576747,110126092,4288879303,1723816713,2047270596
.long 894060583,1744507,3148644265,4292730570,3309811812,4293045043,2337919326,4291148669
.long 952438995,1858416,952438995,1858416,1714807468,3345963,1714807468,3345963
.long 3088431102,4292613081,518252220,1011223,4126945056,4294639448,178766299,348812
.long 950076368,1853806,950076368,1853806,1495136972,2917338,1495136972,2917338
.long 4059646062,4294508133,3960163579,4294314021,1185330464,2312838,2517787501,4291499631
.long 1983539117,3870317,1983539117,3870317,285388938,556856,285388938,556856
.long 2870837258,4292188508,1375177022,2683270,2872391672,4292191541,695180180,1356448
.long 1636082790,3192354,1636082790,3192354,2810092632,4292069982,2810092632,4292069982
.long 1170414139,2283733,1170414139,2283733,1170414139,2283733,1170414139,2283733
.long 1443016191,2815639,1443016191,2815639,1443016191,2815639,1443016191,2815639
.long 2457603038,4291382198,2457603038,4291382198,2457603038,4291382198,2457603038,4291382198
.long 3965620171,4294324668,3965620171,4294324668,3965620171,4294324668,3965620171,4294324668
.long 3669113561,4293746119,3669113561,4293746119,3669113561,4293746119,3669113561,4293746119
.long 285697463,557458,285697463,557458,285697463,557458,285697463,557458
.long 2654233052,4291765866,2654233052,4291765866,2654233052,4291765866,2654233052,4291765866
.long 4291598023,1723229,1163598,4293351766,2028038,2569011,1665318,3980599
.long 2568213443,883155599,596344473,3467007480,1039370342,1316619236,853476187,2040058690
.long 4290944546,3009748,749577,2647994,4148469,4294628876,4292354443,4291933554
.long 2233306201,1542497137,384158533,1357098057,2126092136,4121526901,2955879016,2740173224
.long 4293132770,4293574137,4294242492,2491325,4293779411,1994046,507927,4293490311
.long 3354771937,3580972713,3923504936,1276805128,3686175726,1021949428,260312805,3538011852
.long 4292223885,4292933489,527981,4292592894,4293787683,2105286,586241,4293343942
.long 2888967985,3252640339,270590488,3078085256,3690415129,1078959975,300448763,3462997677
.long 1729304568,3374250,1499481951,2925816,3666303009,4293740635,1999506068,3901472
.long 2270563444,4291017243,2270563444,4291017243,3415010212,4293250308,3415010212,4293250308
.long 318346816,621164,1555941048,3035980,1261461890,2461387,3619656758,4293649618
.long 3302869481,4293031497,3302869481,4293031497,1925356481,3756790,1925356481,3756790
.long 3084408998,4292605233,3628708540,4293667280,2151221570,4290784381,1784632064,3482206
.long 2463051943,4291392830,2463051943,4291392830,3875979746,4294149760,3875979746,4294149760
.long 3139418744,4292712569,3069533161,4292576207,916321552,1787943,2973099031,4292388043
.long 901666090,1759347,901666090,1759347,1750224323,3415069,1750224323,3415069
.long 748618600,1460718,748618600,1460718,748618600,1460718,748618600,1460718
.long 1257667337,2453983,1257667337,2453983,1257667337,2453983,1257667337,2453983
.long 878576921,1714295,878576921,1714295,878576921,1714295,878576921,1714295
.long 2640679466,4291739420,2640679466,4291739420,2640679466,4291739420,2640679466,4291739420
.long 3779781879,4293962057,3779781879,4293962057,3779781879,4293962057,3779781879,4293962057
.long 1929495947,3764867,1929495947,3764867,1929495947,3764867,1929495947,3764867
.long 2682805976,4291821618,2682805976,4291821618,2682805976,4291821618,2682805976,4291821618
.long 4292788331,4291495227,4294148535,4040196,4293087418,4293045302,2039144,4294508556
.long 3178246802,2515530449,3875351933,2070602178,3331529017,3309944549,1045062172,4059862850
.long 4292748829,2513018,4293657035,4294877995,613238,141835,4293612404,2998219
.long 3158002010,1287922800,3623457973,4249200495,314284737,72690498,3600584567,1536588520
.long 4294954879,4291128817,1254190,1239911,2642980,2296099,3195676,3747250
.long 4288603578,2327745167,642772911,635454918,1354528380,1176751719,1637785316,1920467227
.long 4291786840,4293240208,4294698840,2192938,4291355546,4293194708,2387513,4290821032
.long 2664982236,3409833957,4157383481,1123881663,2443943877,3386515188,1223601433,2170005223
.long 1669960606,3258457,2629261981,4291717142,120646188,235407,889861155,1736313
.long 1104976547,2156050,1104976547,2156050,1661512036,3241972,1661512036,3241972
.long 2656376329,4291770048,1018755525,1987814,2507169517,4291478913,2159672702,4290800871
.long 2235233715,4290948307,2235233715,4290948307,1061813248,2071829,1061813248,2071829
.long 2586094583,4291632913,1262003603,2462444,86965173,169688,4005095517,4294401693
.long 2497946047,4291460916,2497946047,4291460916,561427818,1095468,561427818,1095468
.long 2776805729,4292005032,588790216,1148858,247357819,482649,783134478,1528066
.long 475984260,928749,475984260,928749,202001019,394148,202001019,394148
.long 3610299525,4293631360,3610299525,4293631360,3610299525,4293631360,3610299525,4293631360
.long 346752664,676590,346752664,676590,346752664,676590,346752664,676590
.long 4072478048,4294533171,4072478048,4294533171,4072478048,4294533171,4072478048,4294533171
.long 2488689264,4291442854,2488689264,4291442854,2488689264,4291442854,2488689264,4291442854
.long 1091570561,2129892,1091570561,2129892,1091570561,2129892,1091570561,2129892
.long 1374673747,2682288,1374673747,2682288,1374673747,2682288,1374673747,2682288
.long 2817056488,4292083570,2817056488,4292083570,2817056488,4292083570,2817056488,4292083570
.long 4292511919,4291198348,4294716850,2678278,635956,4291556728,4291416290,4293282143
.long 3036585534,2363379834,4166613614,1372618620,325927722,2547049738,2475075203,3431325663
.long 4291207831,4292513151,4291010352,1009365,1596822,822541,4292987799,4294939484
.long 2368239876,3037216934,2267031804,517299994,818371958,421552614,3280474237,4280713634
.long 4291250350,4291001990,4291682381,636927,4292670899,87208,4291010551,1182243
.long 2390030882,2262746275,2611446954,326425360,3118062852,44694137,2267133792,605900043
.long 2772600,4293511406,4294908148,4292307771,4293187069,4293031876,2660408,1753
.long 1420958686,3548823048,4264653921,2931959596,3382600197,3303063718,1363460238,898413
.long 2131021878,4158088,3726339872,4293857780,2765778258,4291983515,1440787840,2811291
.long 594436433,1159875,594436433,1159875,1898723372,3704823,1898723372,3704823
.long 2339406602,4291151571,993005454,1937570,1039411342,2028118,1285853323,2508980
.long 1076973524,2101410,1076973524,2101410,2700671741,4291856478,2700671741,4291856478
.long 4154511429,4294693236,2695227961,4291845856,2643277330,4291744489,2143979939,4183372
.long 2456912187,4291380850,2456912187,4291380850,1404529459,2740543,1404529459,2740543
.long 1974159335,3852015,2944286257,4292331823,654783359,1277625,1574918427,3073009
.long 1631226336,3182878,1631226336,3182878,1846138265,3602218,1846138265,3602218
.long 3436726392,4293292681,3436726392,4293292681,3436726392,4293292681,3436726392,4293292681
.long 1364982364,2663378,1364982364,2663378,1364982364,2663378,1364982364,2663378
.long 2212650896,4290904243,2212650896,4290904243,2212650896,4290904243,2212650896,4290904243
.long 2567661992,4291596947,2567661992,4291596947,2567661992,4291596947,2567661992,4291596947
.long 1815525077,3542485,1815525077,3542485,1815525077,3542485,1815525077,3542485
.long 3986604501,4294365613,3986604501,4294365613,3986604501,4294365613,3986604501,4294365613
.long 2654200252,4291765802,2654200252,4291765802,2654200252,4291765802,2654200252,4291765802
.p2align 6
i26z_t:
.long 8380417,8380417,8380417,8380417,8380417,8380417,8380417,8380417
.long 58728449,58728449,58728449,58728449,58728449,58728449,58728449,58728449
.long 4243596816,4294867061,4243596816,4294867061,4243596816,4294867061,4243596816,4294867061
.long 4256189976,4294891633,4256189976,4294891633,4256189976,4294891633,4256189976,4294891633
.long 151046689,294725,151046689,294725,151046689,294725,151046689,294725
.long 2464201481,4291395073,2464201481,4291395073,2464201481,4291395073,2464201481,4291395073
.long 8395782,16382,8395782,16382,8395782,16382,8395782,16382
.long 4294235862,4291193565,1054478,4290992811,4294185421,3531229,1900052,4294664291
.long 3920107058,2360928545,540420426,2258042034,3894256024,1809756372,973777462,4139677104
.long 4294574589,4292774209,2926054,2358373,4293250482,3123762,4291952876,4292782212
.long 4093704791,3171009271,1499603926,1208667171,3415099387,1600929361,2750075757,3175110812
.long 4293453144,4294413578,140244,508145,3430436,4293863952,860144,3105558
.long 3518963749,4011186584,71875110,260424530,1758099917,3729503024,440824168,1591599803
.long 4294196855,3020393,545376,4293596779,214880,4294955417,3363542,3994671
.long 3900115954,1547952704,279505433,3592576747,110126092,4288879303,1723816713,2047270596
.long 894060583,1744507,3148644265,4292730570,3309811812,4293045043,2337919326,4291148669
.long 952438995,1858416,952438995,1858416,1714807468,3345963,1714807468,3345963
.long 3088431102,4292613081,518252220,1011223,4126945056,4294639448,178766299,348812
.long 950076368,1853806,950076368,1853806,1495136972,2917338,1495136972,2917338
.long 4059646062,4294508133,3960163579,4294314021,1185330464,2312838,2517787501,4291499631
.long 1983539117,3870317,1983539117,3870317,285388938,556856,285388938,556856
.long 2870837258,4292188508,1375177022,2683270,2872391672,4292191541,695180180,1356448
.long 1636082790,3192354,1636082790,3192354,2810092632,4292069982,2810092632,4292069982
.long 1170414139,2283733,1170414139,2283733,1170414139,2283733,1170414139,2283733
.long 1443016191,2815639,1443016191,2815639,1443016191,2815639,1443016191,2815639
.long 2457603038,4291382198,2457603038,4291382198,2457603038,4291382198,2457603038,4291382198
.long 3965620171,4294324668,3965620171,4294324668,3965620171,4294324668,3965620171,4294324668
.long 3669113561,4293746119,3669113561,4293746119,3669113561,4293746119,3669113561,4293746119
.long 285697463,557458,285697463,557458,285697463,557458,285697463,557458
.long 2654233052,4291765866,2654233052,4291765866,2654233052,4291765866,2654233052,4291765866
.long 4291598023,1723229,1163598,4293351766,2028038,2569011,1665318,3980599
.long 2568213443,883155599,596344473,3467007480,1039370342,1316619236,853476187,2040058690
.long 4290944546,3009748,749577,2647994,4148469,4294628876,4292354443,4291933554
.long 2233306201,1542497137,384158533,1357098057,2126092136,4121526901,2955879016,2740173224
.long 4293132770,4293574137,4294242492,2491325,4293779411,1994046,507927,4293490311
.long 3354771937,3580972713,3923504936,1276805128,3686175726,1021949428,260312805,3538011852
.long 4292223885,4292933489,527981,4292592894,4293787683,2105286,586241,4293343942
.long 2888967985,3252640339,270590488,3078085256,3690415129,1078959975,300448763,3462997677
.long 1729304568,3374250,1499481951,2925816,3666303009,4293740635,1999506068,3901472
.long 2270563444,4291017243,2270563444,4291017243,3415010212,4293250308,3415010212,4293250308
.long 318346816,621164,1555941048,3035980,1261461890,2461387,3619656758,4293649618
.long 3302869481,4293031497,3302869481,4293031497,1925356481,3756790,1925356481,3756790
.long 3084408998,4292605233,3628708540,4293667280,2151221570,4290784381,1784632064,3482206
.long 2463051943,4291392830,2463051943,4291392830,3875979746,4294149760,3875979746,4294149760
.long 3139418744,4292712569,3069533161,4292576207,916321552,1787943,2973099031,4292388043
.long 901666090,1759347,901666090,1759347,1750224323,3415069,1750224323,3415069
.long 748618600,1460718,748618600,1460718,748618600,1460718,748618600,1460718
.long 1257667337,2453983,1257667337,2453983,1257667337,2453983,1257667337,2453983
.long 878576921,1714295,878576921,1714295,878576921,1714295,878576921,1714295
.long 2640679466,4291739420,2640679466,4291739420,2640679466,4291739420,2640679466,4291739420
.long 3779781879,4293962057,3779781879,4293962057,3779781879,4293962057,3779781879,4293962057
.long 1929495947,3764867,1929495947,3764867,1929495947,3764867,1929495947,3764867
.long 2682805976,4291821618,2682805976,4291821618,2682805976,4291821618,2682805976,4291821618
.long 4292788331,4291495227,4294148535,4040196,4293087418,4293045302,2039144,4294508556
.long 3178246802,2515530449,3875351933,2070602178,3331529017,3309944549,1045062172,4059862850
.long 4292748829,2513018,4293657035,4294877995,613238,141835,4293612404,2998219
.long 3158002010,1287922800,3623457973,4249200495,314284737,72690498,3600584567,1536588520
.long 4294954879,4291128817,1254190,1239911,2642980,2296099,3195676,3747250
.long 4288603578,2327745167,642772911,635454918,1354528380,1176751719,1637785316,1920467227
.long 4291786840,4293240208,4294698840,2192938,4291355546,4293194708,2387513,4290821032
.long 2664982236,3409833957,4157383481,1123881663,2443943877,3386515188,1223601433,2170005223
.long 1669960606,3258457,2629261981,4291717142,120646188,235407,889861155,1736313
.long 1104976547,2156050,1104976547,2156050,1661512036,3241972,1661512036,3241972
.long 2656376329,4291770048,1018755525,1987814,2507169517,4291478913,2159672702,4290800871
.long 2235233715,4290948307,2235233715,4290948307,1061813248,2071829,1061813248,2071829
.long 2586094583,4291632913,1262003603,2462444,86965173,169688,4005095517,4294401693
.long 2497946047,4291460916,2497946047,4291460916,561427818,1095468,561427818,1095468
.long 2776805729,4292005032,588790216,1148858,247357819,482649,783134478,1528066
.long 475984260,928749,475984260,928749,202001019,394148,202001019,394148
.long 3610299525,4293631360,3610299525,4293631360,3610299525,4293631360,3610299525,4293631360
.long 346752664,676590,346752664,676590,346752664,676590,346752664,676590
.long 4072478048,4294533171,4072478048,4294533171,4072478048,4294533171,4072478048,4294533171
.long 2488689264,4291442854,2488689264,4291442854,2488689264,4291442854,2488689264,4291442854
.long 1091570561,2129892,1091570561,2129892,1091570561,2129892,1091570561,2129892
.long 1374673747,2682288,1374673747,2682288,1374673747,2682288,1374673747,2682288
.long 2817056488,4292083570,2817056488,4292083570,2817056488,4292083570,2817056488,4292083570
.long 4292511919,4291198348,4294716850,2678278,635956,4291556728,4291416290,4293282143
.long 3036585534,2363379834,4166613614,1372618620,325927722,2547049738,2475075203,3431325663
.long 4291207831,4292513151,4291010352,1009365,1596822,822541,4292987799,4294939484
.long 2368239876,3037216934,2267031804,517299994,818371958,421552614,3280474237,4280713634
.long 4291250350,4291001990,4291682381,636927,4292670899,87208,4291010551,1182243
.long 2390030882,2262746275,2611446954,326425360,3118062852,44694137,2267133792,605900043
.long 2772600,4293511406,4294908148,4292307771,4293187069,4293031876,2660408,1753
.long 1420958686,3548823048,4264653921,2931959596,3382600197,3303063718,1363460238,898413
.long 2131021878,4158088,3726339872,4293857780,2765778258,4291983515,1440787840,2811291
.long 594436433,1159875,594436433,1159875,1898723372,3704823,1898723372,3704823
.long 2339406602,4291151571,993005454,1937570,1039411342,2028118,1285853323,2508980
.long 1076973524,2101410,1076973524,2101410,2700671741,4291856478,2700671741,4291856478
.long 4154511429,4294693236,2695227961,4291845856,2643277330,4291744489,2143979939,4183372
.long 2456912187,4291380850,2456912187,4291380850,1404529459,2740543,1404529459,2740543
.long 1974159335,3852015,2944286257,4292331823,654783359,1277625,1574918427,3073009
.long 1631226336,3182878,1631226336,3182878,1846138265,3602218,1846138265,3602218
.long 3436726392,4293292681,3436726392,4293292681,3436726392,4293292681,3436726392,4293292681
.long 1364982364,2663378,1364982364,2663378,1364982364,2663378,1364982364,2663378
.long 2212650896,4290904243,2212650896,4290904243,2212650896,4290904243,2212650896,4290904243
.long 2567661992,4291596947,2567661992,4291596947,2567661992,4291596947,2567661992,4291596947
.long 1815525077,3542485,1815525077,3542485,1815525077,3542485,1815525077,3542485
.long 3986604501,4294365613,3986604501,4294365613,3986604501,4294365613,3986604501,4294365613
.long 2654200252,4291765802,2654200252,4291765802,2654200252,4291765802,2654200252,4291765802
.p2align 6
r5_t:
.long 8380417,8380417,8380417,8380417,8380417,8380417,8380417,8380417
.long 58728449,58728449,58728449,58728449,58728449,58728449,58728449,58728449
.long 4243596816,4294867061,4243596816,4294867061,4243596816,4294867061,4243596816,4294867061
.long 4256189976,4294891633,4256189976,4294891633,4256189976,4294891633,4256189976,4294891633
.long 151046689,294725,151046689,294725,151046689,294725,151046689,294725
.long 2464201481,4291395073,2464201481,4291395073,2464201481,4291395073,2464201481,4291395073
.long 8395782,16382,8395782,16382,8395782,16382,8395782,16382
.long 1976782,0,4294121142,0,1400424,0,3937738,0
.long 4293605087,0,4294918990,0,3919660,0,4294412880,0
.long 4291421609,0,1612842,0,4293990405,0,183443,0
.long 4292680969,0,4294546397,0,4292731311,0,4292028260,0
.long 4291133403,0,4294706650,0,4293862963,0,4293299864,0
.long 1910376,0,4293164206,0,1723600,0,4294540613,0
.long 472078,0,1717735,0,4293991412,0,2213111,0
.long 269760,0,3866901,0,3523897,0,4291928380,0
.long 894060583,1744507,3148644265,4292730570,3309811812,4293045043,2337919326,4291148669
.long 952438995,1858416,952438995,1858416,1714807468,3345963,1714807468,3345963
.long 3088431102,4292613081,518252220,1011223,4126945056,4294639448,178766299,348812
.long 950076368,1853806,950076368,1853806,1495136972,2917338,1495136972,2917338
.long 4059646062,4294508133,3960163579,4294314021,1185330464,2312838,2517787501,4291499631
.long 1983539117,3870317,1983539117,3870317,285388938,556856,285388938,556856
.long 2870837258,4292188508,1375177022,2683270,2872391672,4292191541,695180180,1356448
.long 1636082790,3192354,1636082790,3192354,2810092632,4292069982,2810092632,4292069982
.long 1170414139,2283733,1170414139,2283733,1170414139,2283733,1170414139,2283733
.long 1443016191,2815639,1443016191,2815639,1443016191,2815639,1443016191,2815639
.long 2457603038,4291382198,2457603038,4291382198,2457603038,4291382198,2457603038,4291382198
.long 3965620171,4294324668,3965620171,4294324668,3965620171,4294324668,3965620171,4294324668
.long 3669113561,4293746119,3669113561,4293746119,3669113561,4293746119,3669113561,4293746119
.long 285697463,557458,285697463,557458,285697463,557458,285697463,557458
.long 2654233052,4291765866,2654233052,4291765866,2654233052,4291765866,2654233052,4291765866
.long 4293168189,0,4291273063,0,1652634,0,810149,0
.long 3014001,0,1616392,0,162844,0,4291783870,0
.long 4293759911,0,185531,0,3369112,0,1957272,0
.long 4294802575,0,2454455,0,2432395,0,4292953688,0
.long 4291190303,0,594136,0,4291243026,0,4292383003,0
.long 4293120343,0,4293296120,0,4292135436,0,4294424884,0
.long 3406031,0,2235880,0,777191,0,1500165,0
.long 4293592493,0,4292420984,0,1917081,0,4293687635,0
.long 1729304568,3374250,1499481951,2925816,3666303009,4293740635,1999506068,3901472
.long 2270563444,4291017243,2270563444,4291017243,3415010212,4293250308,3415010212,4293250308
.long 318346816,621164,1555941048,3035980,1261461890,2461387,3619656758,4293649618
.long 3302869481,4293031497,3302869481,4293031497,1925356481,3756790,1925356481,3756790
.long 3084408998,4292605233,3628708540,4293667280,2151221570,4290784381,1784632064,3482206
.long 2463051943,4291392830,2463051943,4291392830,3875979746,4294149760,3875979746,4294149760
.long 3139418744,4292712569,3069533161,4292576207,916321552,1787943,2973099031,4292388043
.long 901666090,1759347,901666090,1759347,1750224323,3415069,1750224323,3415069
.long 748618600,1460718,748618600,1460718,748618600,1460718,748618600,1460718
.long 1257667337,2453983,1257667337,2453983,1257667337,2453983,1257667337,2453983
.long 878576921,1714295,878576921,1714295,878576921,1714295,878576921,1714295
.long 2640679466,4291739420,2640679466,4291739420,2640679466,4291739420,2640679466,4291739420
.long 3779781879,4293962057,3779781879,4293962057,3779781879,4293962057,3779781879,4293962057
.long 1929495947,3764867,1929495947,3764867,1929495947,3764867,1929495947,3764867
.long 2682805976,4291821618,2682805976,4291821618,2682805976,4291821618,2682805976,4291821618
.long 4293004654,0,3306115,0,1312455,0,4294516196,0
.long 4293537071,0,4291649086,0,1237275,0,4293634238,0
.long 4293916326,0,1903435,0,1869119,0,4291973257,0
.long 4291419024,0,2635921,0,1250494,0,4291200280,0
.long 1595974,0,2486353,0,1247620,0,4055324,0
.long 1265009,0,4292377146,0,2691481,0,2842341,0
.long 203044,0,1735879,0,4291625019,0,3437287,0
.long 4108315,0,4292529473,0,286988,0,342297,0
.long 1669960606,3258457,2629261981,4291717142,120646188,235407,889861155,1736313
.long 1104976547,2156050,1104976547,2156050,1661512036,3241972,1661512036,3241972
.long 2656376329,4291770048,1018755525,1987814,2507169517,4291478913,2159672702,4290800871
.long 2235233715,4290948307,2235233715,4290948307,1061813248,2071829,1061813248,2071829
.long 2586094583,4291632913,1262003603,2462444,86965173,169688,4005095517,4294401693
.long 2497946047,4291460916,2497946047,4291460916,561427818,1095468,561427818,1095468
.long 2776805729,4292005032,588790216,1148858,247357819,482649,783134478,1528066
.long 475984260,928749,475984260,928749,202001019,394148,202001019,394148
.long 3610299525,4293631360,3610299525,4293631360,3610299525,4293631360,3610299525,4293631360
.long 346752664,676590,346752664,676590,346752664,676590,346752664,676590
.long 4072478048,4294533171,4072478048,4294533171,4072478048,4294533171,4072478048,4294533171
.long 2488689264,4291442854,2488689264,4291442854,2488689264,4291442854,2488689264,4291442854
.long 1091570561,2129892,1091570561,2129892,1091570561,2129892,1091570561,2129892
.long 1374673747,2682288,1374673747,2682288,1374673747,2682288,1374673747,2682288
.long 2817056488,4292083570,2817056488,4292083570,2817056488,4292083570,2817056488,4292083570
.long 4291371458,0,4294198674,0,4294442198,0,4291410301,0
.long 3207046,0,2031748,0,4291844854,0,4294311969,0
.long 4294444796,0,4294924036,0,4293354122,0,495491,0
.long 819034,0,909542,0,1859098,0,900702,0
.long 4291773918,0,4293770070,0,4291207932,0,4291446944,0
.long 3513181,0,4293731568,0,2434439,0,266997,0
.long 4291404834,0,4292520863,0,2244091,0,4291624818,0
.long 3817976,0,2316500,0,3407706,0,2091667,0
.long 2131021878,4158088,3726339872,4293857780,2765778258,4291983515,1440787840,2811291
.long 594436433,1159875,594436433,1159875,1898723372,3704823,1898723372,3704823
.long 2339406602,4291151571,993005454,1937570,1039411342,2028118,1285853323,2508980
.long 1076973524,2101410,1076973524,2101410,2700671741,4291856478,2700671741,4291856478
.long 4154511429,4294693236,2695227961,4291845856,2643277330,4291744489,2143979939,4183372
.long 2456912187,4291380850,2456912187,4291380850,1404529459,2740543,1404529459,2740543
.long 1974159335,3852015,2944286257,4292331823,654783359,1277625,1574918427,3073009
.long 1631226336,3182878,1631226336,3182878,1846138265,3602218,1846138265,3602218
.long 3436726392,4293292681,3436726392,4293292681,3436726392,4293292681,3436726392,4293292681
.long 1364982364,2663378,1364982364,2663378,1364982364,2663378,1364982364,2663378
.long 2212650896,4290904243,2212650896,4290904243,2212650896,4290904243,2212650896,4290904243
.long 2567661992,4291596947,2567661992,4291596947,2567661992,4291596947,2567661992,4291596947
.long 1815525077,3542485,1815525077,3542485,1815525077,3542485,1815525077,3542485
.long 3986604501,4294365613,3986604501,4294365613,3986604501,4294365613,3986604501,4294365613
.long 2654200252,4291765802,2654200252,4291765802,2654200252,4291765802,2654200252,4291765802
.p2align 6
r5l_t:
.long 8380417,8380417,8380417,8380417,8380417,8380417,8380417,8380417
.long 58728449,58728449,58728449,58728449,58728449,58728449,58728449,58728449
.long 4243596816,4294867061,4243596816,4294867061,4243596816,4294867061,4243596816,4294867061
.long 4256189976,4294891633,4256189976,4294891633,4256189976,4294891633,4256189976,4294891633
.long 151046689,294725,151046689,294725,151046689,294725,151046689,294725
.long 2464201481,4291395073,2464201481,4291395073,2464201481,4291395073,2464201481,4291395073
.long 8395782,16382,8395782,16382,8395782,16382,8395782,16382
.long 1976782,0,4294121142,0,1400424,0,3937738,0
.long 4293605087,0,4294918990,0,3919660,0,4294412880,0
.long 4291421609,0,1612842,0,4293990405,0,183443,0
.long 4292680969,0,4294546397,0,4292731311,0,4292028260,0
.long 4291133403,0,4294706650,0,4293862963,0,4293299864,0
.long 1910376,0,4293164206,0,1723600,0,4294540613,0
.long 472078,0,1717735,0,4293991412,0,2213111,0
.long 269760,0,3866901,0,3523897,0,4291928380,0
.long 894060583,1744507,3148644265,4292730570,3309811812,4293045043,2337919326,4291148669
.long 952438995,1858416,952438995,1858416,1714807468,3345963,1714807468,3345963
.long 3088431102,4292613081,518252220,1011223,4126945056,4294639448,178766299,348812
.long 950076368,1853806,950076368,1853806,1495136972,2917338,1495136972,2917338
.long 4059646062,4294508133,3960163579,4294314021,1185330464,2312838,2517787501,4291499631
.long 1983539117,3870317,1983539117,3870317,285388938,556856,285388938,556856
.long 2870837258,4292188508,1375177022,2683270,2872391672,4292191541,695180180,1356448
.long 1636082790,3192354,1636082790,3192354,2810092632,4292069982,2810092632,4292069982
.long 1170414139,2283733,1170414139,2283733,1170414139,2283733,1170414139,2283733
.long 1443016191,2815639,1443016191,2815639,1443016191,2815639,1443016191,2815639
.long 2457603038,4291382198,2457603038,4291382198,2457603038,4291382198,2457603038,4291382198
.long 3965620171,4294324668,3965620171,4294324668,3965620171,4294324668,3965620171,4294324668
.long 3669113561,4293746119,3669113561,4293746119,3669113561,4293746119,3669113561,4293746119
.long 285697463,557458,285697463,557458,285697463,557458,285697463,557458
.long 2654233052,4291765866,2654233052,4291765866,2654233052,4291765866,2654233052,4291765866
.long 4293168189,0,4291273063,0,1652634,0,810149,0
.long 3014001,0,1616392,0,162844,0,4291783870,0
.long 4293759911,0,185531,0,3369112,0,1957272,0
.long 4294802575,0,2454455,0,2432395,0,4292953688,0
.long 4291190303,0,594136,0,4291243026,0,4292383003,0
.long 4293120343,0,4293296120,0,4292135436,0,4294424884,0
.long 3406031,0,2235880,0,777191,0,1500165,0
.long 4293592493,0,4292420984,0,1917081,0,4293687635,0
.long 1729304568,3374250,1499481951,2925816,3666303009,4293740635,1999506068,3901472
.long 2270563444,4291017243,2270563444,4291017243,3415010212,4293250308,3415010212,4293250308
.long 318346816,621164,1555941048,3035980,1261461890,2461387,3619656758,4293649618
.long 3302869481,4293031497,3302869481,4293031497,1925356481,3756790,1925356481,3756790
.long 3084408998,4292605233,3628708540,4293667280,2151221570,4290784381,1784632064,3482206
.long 2463051943,4291392830,2463051943,4291392830,3875979746,4294149760,3875979746,4294149760
.long 3139418744,4292712569,3069533161,4292576207,916321552,1787943,2973099031,4292388043
.long 901666090,1759347,901666090,1759347,1750224323,3415069,1750224323,3415069
.long 748618600,1460718,748618600,1460718,748618600,1460718,748618600,1460718
.long 1257667337,2453983,1257667337,2453983,1257667337,2453983,1257667337,2453983
.long 878576921,1714295,878576921,1714295,878576921,1714295,878576921,1714295
.long 2640679466,4291739420,2640679466,4291739420,2640679466,4291739420,2640679466,4291739420
.long 3779781879,4293962057,3779781879,4293962057,3779781879,4293962057,3779781879,4293962057
.long 1929495947,3764867,1929495947,3764867,1929495947,3764867,1929495947,3764867
.long 2682805976,4291821618,2682805976,4291821618,2682805976,4291821618,2682805976,4291821618
.long 4293004654,0,3306115,0,1312455,0,4294516196,0
.long 4293537071,0,4291649086,0,1237275,0,4293634238,0
.long 4293916326,0,1903435,0,1869119,0,4291973257,0
.long 4291419024,0,2635921,0,1250494,0,4291200280,0
.long 1595974,0,2486353,0,1247620,0,4055324,0
.long 1265009,0,4292377146,0,2691481,0,2842341,0
.long 203044,0,1735879,0,4291625019,0,3437287,0
.long 4108315,0,4292529473,0,286988,0,342297,0
.long 1669960606,3258457,2629261981,4291717142,120646188,235407,889861155,1736313
.long 1104976547,2156050,1104976547,2156050,1661512036,3241972,1661512036,3241972
.long 2656376329,4291770048,1018755525,1987814,2507169517,4291478913,2159672702,4290800871
.long 2235233715,4290948307,2235233715,4290948307,1061813248,2071829,1061813248,2071829
.long 2586094583,4291632913,1262003603,2462444,86965173,169688,4005095517,4294401693
.long 2497946047,4291460916,2497946047,4291460916,561427818,1095468,561427818,1095468
.long 2776805729,4292005032,588790216,1148858,247357819,482649,783134478,1528066
.long 475984260,928749,475984260,928749,202001019,394148,202001019,394148
.long 3610299525,4293631360,3610299525,4293631360,3610299525,4293631360,3610299525,4293631360
.long 346752664,676590,346752664,676590,346752664,676590,346752664,676590
.long 4072478048,4294533171,4072478048,4294533171,4072478048,4294533171,4072478048,4294533171
.long 2488689264,4291442854,2488689264,4291442854,2488689264,4291442854,2488689264,4291442854
.long 1091570561,2129892,1091570561,2129892,1091570561,2129892,1091570561,2129892
.long 1374673747,2682288,1374673747,2682288,1374673747,2682288,1374673747,2682288
.long 2817056488,4292083570,2817056488,4292083570,2817056488,4292083570,2817056488,4292083570
.long 4291371458,0,4294198674,0,4294442198,0,4291410301,0
.long 3207046,0,2031748,0,4291844854,0,4294311969,0
.long 4294444796,0,4294924036,0,4293354122,0,495491,0
.long 819034,0,909542,0,1859098,0,900702,0
.long 4291773918,0,4293770070,0,4291207932,0,4291446944,0
.long 3513181,0,4293731568,0,2434439,0,266997,0
.long 4291404834,0,4292520863,0,2244091,0,4291624818,0
.long 3817976,0,2316500,0,3407706,0,2091667,0
.long 2131021878,4158088,3726339872,4293857780,2765778258,4291983515,1440787840,2811291
.long 594436433,1159875,594436433,1159875,1898723372,3704823,1898723372,3704823
.long 2339406602,4291151571,993005454,1937570,1039411342,2028118,1285853323,2508980
.long 1076973524,2101410,1076973524,2101410,2700671741,4291856478,2700671741,4291856478
.long 4154511429,4294693236,2695227961,4291845856,2643277330,4291744489,2143979939,4183372
.long 2456912187,4291380850,2456912187,4291380850,1404529459,2740543,1404529459,2740543
.long 1974159335,3852015,2944286257,4292331823,654783359,1277625,1574918427,3073009
.long 1631226336,3182878,1631226336,3182878,1846138265,3602218,1846138265,3602218
.long 3436726392,4293292681,3436726392,4293292681,3436726392,4293292681,3436726392,4293292681
.long 1364982364,2663378,1364982364,2663378,1364982364,2663378,1364982364,2663378
.long 2212650896,4290904243,2212650896,4290904243,2212650896,4290904243,2212650896,4290904243
.long 2567661992,4291596947,2567661992,4291596947,2567661992,4291596947,2567661992,4291596947
.long 1815525077,3542485,1815525077,3542485,1815525077,3542485,1815525077,3542485
.long 3986604501,4294365613,3986604501,4294365613,3986604501,4294365613,3986604501,4294365613
.long 2654200252,4291765802,2654200252,4291765802,2654200252,4291765802,2654200252,4291765802
.p2align 6
r7l_t:
.long 8380417,8380417,8380417,8380417,8380417,8380417,8380417,8380417
.long 58728449,58728449,58728449,58728449,58728449,58728449,58728449,58728449
.long 4243596816,4294867061,4243596816,4294867061,4243596816,4294867061,4243596816,4294867061
.long 4256189976,4294891633,4256189976,4294891633,4256189976,4294891633,4256189976,4294891633
.long 151046689,294725,151046689,294725,151046689,294725,151046689,294725
.long 2464201481,4291395073,2464201481,4291395073,2464201481,4291395073,2464201481,4291395073
.long 8395782,16382,8395782,16382,8395782,16382,8395782,16382
.long 1976782,0,4294121142,0,1400424,0,3937738,0
.long 4293605087,0,4294918990,0,3919660,0,4294412880,0
.long 4291421609,0,1612842,0,4293990405,0,183443,0
.long 4292680969,0,4294546397,0,4292731311,0,4292028260,0
.long 4291133403,0,4294706650,0,4293862963,0,4293299864,0
.long 1910376,0,4293164206,0,1723600,0,4294540613,0
.long 472078,0,1717735,0,4293991412,0,2213111,0
.long 269760,0,3866901,0,3523897,0,4291928380,0
.long 894060583,1744507,3148644265,4292730570,3309811812,4293045043,2337919326,4291148669
.long 952438995,1858416,952438995,1858416,1714807468,3345963,1714807468,3345963
.long 3088431102,4292613081,518252220,1011223,4126945056,4294639448,178766299,348812
.long 950076368,1853806,950076368,1853806,1495136972,2917338,1495136972,2917338
.long 4059646062,4294508133,3960163579,4294314021,1185330464,2312838,2517787501,4291499631
.long 1983539117,3870317,1983539117,3870317,285388938,556856,285388938,556856
.long 2870837258,4292188508,1375177022,2683270,2872391672,4292191541,695180180,1356448
.long 1636082790,3192354,1636082790,3192354,2810092632,4292069982,2810092632,4292069982
.long 1170414139,2283733,1170414139,2283733,1170414139,2283733,1170414139,2283733
.long 1443016191,2815639,1443016191,2815639,1443016191,2815639,1443016191,2815639
.long 2457603038,4291382198,2457603038,4291382198,2457603038,4291382198,2457603038,4291382198
.long 3965620171,4294324668,3965620171,4294324668,3965620171,4294324668,3965620171,4294324668
.long 3669113561,4293746119,3669113561,4293746119,3669113561,4293746119,3669113561,4293746119
.long 285697463,557458,285697463,557458,285697463,557458,285697463,557458
.long 2654233052,4291765866,2654233052,4291765866,2654233052,4291765866,2654233052,4291765866
.long 4293168189,0,4291273063,0,1652634,0,810149,0
.long 3014001,0,1616392,0,162844,0,4291783870,0
.long 4293759911,0,185531,0,3369112,0,1957272,0
.long 4294802575,0,2454455,0,2432395,0,4292953688,0
.long 4291190303,0,594136,0,4291243026,0,4292383003,0
.long 4293120343,0,4293296120,0,4292135436,0,4294424884,0
.long 3406031,0,2235880,0,777191,0,1500165,0
.long 4293592493,0,4292420984,0,1917081,0,4293687635,0
.long 1729304568,3374250,1499481951,2925816,3666303009,4293740635,1999506068,3901472
.long 2270563444,4291017243,2270563444,4291017243,3415010212,4293250308,3415010212,4293250308
.long 318346816,621164,1555941048,3035980,1261461890,2461387,3619656758,4293649618
.long 3302869481,4293031497,3302869481,4293031497,1925356481,3756790,1925356481,3756790
.long 3084408998,4292605233,3628708540,4293667280,2151221570,4290784381,1784632064,3482206
.long 2463051943,4291392830,2463051943,4291392830,3875979746,4294149760,3875979746,4294149760
.long 3139418744,4292712569,3069533161,4292576207,916321552,1787943,2973099031,4292388043
.long 901666090,1759347,901666090,1759347,1750224323,3415069,1750224323,3415069
.long 748618600,1460718,748618600,1460718,748618600,1460718,748618600,1460718
.long 1257667337,2453983,1257667337,2453983,1257667337,2453983,1257667337,2453983
.long 878576921,1714295,878576921,1714295,878576921,1714295,878576921,1714295
.long 2640679466,4291739420,2640679466,4291739420,2640679466,4291739420,2640679466,4291739420
.long 3779781879,4293962057,3779781879,4293962057,3779781879,4293962057,3779781879,4293962057
.long 1929495947,3764867,1929495947,3764867,1929495947,3764867,1929495947,3764867
.long 2682805976,4291821618,2682805976,4291821618,2682805976,4291821618,2682805976,4291821618
.long 4293004654,0,3306115,0,1312455,0,4294516196,0
.long 4293537071,0,4291649086,0,1237275,0,4293634238,0
.long 4293916326,0,1903435,0,1869119,0,4291973257,0
.long 4291419024,0,2635921,0,1250494,0,4291200280,0
.long 1595974,0,2486353,0,1247620,0,4055324,0
.long 1265009,0,4292377146,0,2691481,0,2842341,0
.long 203044,0,1735879,0,4291625019,0,3437287,0
.long 4108315,0,4292529473,0,286988,0,342297,0
.long 1669960606,3258457,2629261981,4291717142,120646188,235407,889861155,1736313
.long 1104976547,2156050,1104976547,2156050,1661512036,3241972,1661512036,3241972
.long 2656376329,4291770048,1018755525,1987814,2507169517,4291478913,2159672702,4290800871
.long 2235233715,4290948307,2235233715,4290948307,1061813248,2071829,1061813248,2071829
.long 2586094583,4291632913,1262003603,2462444,86965173,169688,4005095517,4294401693
.long 2497946047,4291460916,2497946047,4291460916,561427818,1095468,561427818,1095468
.long 2776805729,4292005032,588790216,1148858,247357819,482649,783134478,1528066
.long 475984260,928749,475984260,928749,202001019,394148,202001019,394148
.long 3610299525,4293631360,3610299525,4293631360,3610299525,4293631360,3610299525,4293631360
.long 346752664,676590,346752664,676590,346752664,676590,346752664,676590
.long 4072478048,4294533171,4072478048,4294533171,4072478048,4294533171,4072478048,4294533171
.long 2488689264,4291442854,2488689264,4291442854,2488689264,4291442854,2488689264,4291442854
.long 1091570561,2129892,1091570561,2129892,1091570561,2129892,1091570561,2129892
.long 1374673747,2682288,1374673747,2682288,1374673747,2682288,1374673747,2682288
.long 2817056488,4292083570,2817056488,4292083570,2817056488,4292083570,2817056488,4292083570
.long 4291371458,0,4294198674,0,4294442198,0,4291410301,0
.long 3207046,0,2031748,0,4291844854,0,4294311969,0
.long 4294444796,0,4294924036,0,4293354122,0,495491,0
.long 819034,0,909542,0,1859098,0,900702,0
.long 4291773918,0,4293770070,0,4291207932,0,4291446944,0
.long 3513181,0,4293731568,0,2434439,0,266997,0
.long 4291404834,0,4292520863,0,2244091,0,4291624818,0
.long 3817976,0,2316500,0,3407706,0,2091667,0
.long 2131021878,4158088,3726339872,4293857780,2765778258,4291983515,1440787840,2811291
.long 594436433,1159875,594436433,1159875,1898723372,3704823,1898723372,3704823
.long 2339406602,4291151571,993005454,1937570,1039411342,2028118,1285853323,2508980
.long 1076973524,2101410,1076973524,2101410,2700671741,4291856478,2700671741,4291856478
.long 4154511429,4294693236,2695227961,4291845856,2643277330,4291744489,2143979939,4183372
.long 2456912187,4291380850,2456912187,4291380850,1404529459,2740543,1404529459,2740543
.long 1974159335,3852015,2944286257,4292331823,654783359,1277625,1574918427,3073009
.long 1631226336,3182878,1631226336,3182878,1846138265,3602218,1846138265,3602218
.long 3436726392,4293292681,3436726392,4293292681,3436726392,4293292681,3436726392,4293292681
.long 1364982364,2663378,1364982364,2663378,1364982364,2663378,1364982364,2663378
.long 2212650896,4290904243,2212650896,4290904243,2212650896,4290904243,2212650896,4290904243
.long 2567661992,4291596947,2567661992,4291596947,2567661992,4291596947,2567661992,4291596947
.long 1815525077,3542485,1815525077,3542485,1815525077,3542485,1815525077,3542485
.long 3986604501,4294365613,3986604501,4294365613,3986604501,4294365613,3986604501,4294365613
.long 2654200252,4291765802,2654200252,4291765802,2654200252,4291765802,2654200252,4291765802

.text

.globl k_cur
.p2align 6
k_cur:
	mov QWORD PTR [rsi+392], rbx
	mov QWORD PTR [rsi+408], r12
	mov QWORD PTR [rsi+416], r13
	mov QWORD PTR [rsi+424], r14
	mov QWORD PTR [rsi+432], r15
	mov rax, 1
	mov QWORD PTR [rsi+200], rax
	mov rax, 32898
	mov QWORD PTR [rsi+208], rax
	movabs rax, -9223372036854742902
	mov QWORD PTR [rsi+216], rax
	movabs rax, -9223372034707259392
	mov QWORD PTR [rsi+224], rax
	mov rax, 32907
	mov QWORD PTR [rsi+232], rax
	movabs rax, 2147483649
	mov QWORD PTR [rsi+240], rax
	movabs rax, -9223372034707259263
	mov QWORD PTR [rsi+248], rax
	movabs rax, -9223372036854743031
	mov QWORD PTR [rsi+256], rax
	mov rax, 138
	mov QWORD PTR [rsi+264], rax
	mov rax, 136
	mov QWORD PTR [rsi+272], rax
	movabs rax, 2147516425
	mov QWORD PTR [rsi+280], rax
	movabs rax, 2147483658
	mov QWORD PTR [rsi+288], rax
	movabs rax, 2147516555
	mov QWORD PTR [rsi+296], rax
	movabs rax, -9223372036854775669
	mov QWORD PTR [rsi+304], rax
	movabs rax, -9223372036854742903
	mov QWORD PTR [rsi+312], rax
	movabs rax, -9223372036854743037
	mov QWORD PTR [rsi+320], rax
	movabs rax, -9223372036854743038
	mov QWORD PTR [rsi+328], rax
	movabs rax, -9223372036854775680
	mov QWORD PTR [rsi+336], rax
	mov rax, 32778
	mov QWORD PTR [rsi+344], rax
	movabs rax, -9223372034707292150
	mov QWORD PTR [rsi+352], rax
	movabs rax, -9223372034707259263
	mov QWORD PTR [rsi+360], rax
	movabs rax, -9223372036854742912
	mov QWORD PTR [rsi+368], rax
	movabs rax, 2147483649
	mov QWORD PTR [rsi+376], rax
	movabs rax, -9223372034707259384
	mov QWORD PTR [rsi+384], rax
	mov r14, -192
	mov rax, QWORD PTR [rdi+8]
	xor rax, -1
	mov QWORD PTR [rdi+8], rax
	mov rax, QWORD PTR [rdi+16]
	xor rax, -1
	mov QWORD PTR [rdi+16], rax
	mov rax, QWORD PTR [rdi+64]
	xor rax, -1
	mov QWORD PTR [rdi+64], rax
	mov rax, QWORD PTR [rdi+96]
	xor rax, -1
	mov QWORD PTR [rdi+96], rax
	mov rax, QWORD PTR [rdi+136]
	xor rax, -1
	mov QWORD PTR [rdi+136], rax
	mov rax, QWORD PTR [rdi+160]
	xor rax, -1
	mov QWORD PTR [rdi+160], rax
	mov rbx, QWORD PTR [rdi+168]
	mov rcx, QWORD PTR [rdi+176]
	mov rdx, QWORD PTR [rdi+184]
	mov r15, QWORD PTR [rdi+192]
20:
	mov r8, QWORD PTR [rdi]
	mov r9, QWORD PTR [rdi+48]
	mov r10, QWORD PTR [rdi+96]
	mov r11, QWORD PTR [rdi+144]
	xor rcx, QWORD PTR [rdi+16]
	xor rdx, QWORD PTR [rdi+24]
	xor rax, r8
	xor rbx, QWORD PTR [rdi+8]
	xor rcx, QWORD PTR [rdi+56]
	xor rax, QWORD PTR [rdi+40]
	mov r12, r15
	xor r15, QWORD PTR [rdi+32]
	xor rcx, r10
	xor rax, QWORD PTR [rdi+80]
	xor rdx, QWORD PTR [rdi+64]
	xor rbx, r9
	xor r15, QWORD PTR [rdi+72]
	xor rcx, QWORD PTR [rdi+136]
	xor rax, QWORD PTR [rdi+120]
	xor rdx, QWORD PTR [rdi+104]
	xor rbx, QWORD PTR [rdi+88]
	xor r15, QWORD PTR [rdi+112]
	mov r13, rcx
	ror rcx, 63
	xor rcx, rax
	xor rdx, r11
	ror rax, 63
	xor rax, rdx
	xor rbx, QWORD PTR [rdi+128]
	ror rdx, 63
	xor rdx, rbx
	xor r15, QWORD PTR [rdi+152]
	ror rbx, 63
	xor rbx, r15
	ror r15, 63
	xor r15, r13
	mov QWORD PTR [rsi+192], r15
	xor r9, rcx
	xor r10, rdx
	ror r9, 20
	xor r11, r15
	xor r12, rax
	ror r10, 21
	xor r8, rbx
	mov r13, r9
	ror r11, 43
	or r9, r10
	xor r9, r8
	ror r12, 50
	xor r9, QWORD PTR [rsi+r14*1+392]
	mov r15, r12
	and r12, r11
	mov QWORD PTR [rsi], r9
	xor r12, r10
	xor r10, -1
	mov QWORD PTR [rsi+16], r12
	or r10, r11
	mov r12, QWORD PTR [rdi+176]
	xor r10, r13
	mov QWORD PTR [rsi+8], r10
	and r13, r8
	mov r9, QWORD PTR [rdi+72]
	xor r13, r15
	mov r10, QWORD PTR [rdi+80]
	mov QWORD PTR [rsi+32], r13
	or r15, r8
	mov r8, QWORD PTR [rdi+24]
	xor r15, r11
	mov r11, QWORD PTR [rdi+128]
	mov QWORD PTR [rsi+24], r15
	xor r8, QWORD PTR [rsi+192]
	xor r12, rdx
	ror r8, 36
	xor r11, rcx
	xor r9, rax
	ror r12, 3
	ror r11, 19
	xor r10, rbx
	ror r9, 44
	mov r13, r8
	or r8, r12
	ror r10, 61
	xor r8, r11
	mov QWORD PTR [rsi+64], r8
	mov r15, r9
	and r9, r13
	mov r8, QWORD PTR [rdi+8]
	xor r9, r12
	xor r12, -1
	mov QWORD PTR [rsi+72], r9
	or r12, r11
	mov r9, QWORD PTR [rdi+56]
	xor r12, r10
	mov QWORD PTR [rsi+56], r12
	and r11, r10
	mov r12, QWORD PTR [rdi+160]
	xor r11, r15
	mov QWORD PTR [rsi+48], r11
	or r15, r10
	mov r10, QWORD PTR [rdi+104]
	xor r15, r13
	mov r11, QWORD PTR [rdi+152]
	mov QWORD PTR [rsi+40], r15
	xor r10, QWORD PTR [rsi+192]
	xor r11, rax
	ror r10, 39
	xor r9, rdx
	ror r11, 56
	xor r12, rbx
	ror r9, 58
	xor r8, rcx
	ror r12, 46
	mov r13, r10
	and r10, r11
	ror r8, 63
	xor r11, -1
	xor r10, r9
	mov QWORD PTR [rsi+88], r10
	mov r15, r12
	and r12, r11
	mov r10, QWORD PTR [rdi+88]
	xor r12, r13
	mov QWORD PTR [rsi+96], r12
	or r13, r9
	mov r12, QWORD PTR [rdi+184]
	xor r13, r8
	mov QWORD PTR [rsi+80], r13
	and r9, r8
	xor r9, r15
	mov QWORD PTR [rsi+112], r9
	or r15, r8
	mov r9, QWORD PTR [rdi+40]
	xor r15, r11
	mov r11, QWORD PTR [rdi+136]
	mov QWORD PTR [rsi+104], r15
	mov r8, QWORD PTR [rdi+32]
	xor r10, rcx
	xor r11, rdx
	ror r10, 54
	xor r9, rbx
	ror r11, 49
	xor r12, QWORD PTR [rsi+192]
	ror r9, 28
	xor r8, rax
	ror r12, 8
	mov r13, r10
	or r10, r11
	ror r8, 37
	xor r11, -1
	xor r10, r9
	mov QWORD PTR [rsi+128], r10
	mov r15, r12
	or r12, r11
	xor r12, r13
	mov QWORD PTR [rsi+136], r12
	and r13, r9
	xor r13, r8
	mov QWORD PTR [rsi+120], r13
	or r9, r8
	xor r9, r15
	mov QWORD PTR [rsi+152], r9
	and r8, r15
	xor r8, r11
	mov QWORD PTR [rsi+144], r8
	xor rdx, QWORD PTR [rdi+16]
	mov r8, QWORD PTR [rsi+192]
	xor r8, QWORD PTR [rdi+64]
	ror rdx, 2
	xor rcx, QWORD PTR [rdi+168]
	ror r8, 9
	xor rax, QWORD PTR [rdi+112]
	ror rcx, 62
	xor rbx, QWORD PTR [rdi+120]
	ror rax, 25
	ror rbx, 23
	mov r13, rdx
	and rdx, r8
	xor r8, -1
	xor rdx, rcx
	mov QWORD PTR [rsi+192], rdx
	mov r15, rax
	and rax, r8
	xor rax, r13
	mov QWORD PTR [rsi+160], rax
	or r13, rcx
	xor r13, rbx
	mov QWORD PTR [rsi+184], r13
	and rcx, rbx
	xor rcx, r15
	mov QWORD PTR [rsi+176], rcx
	or rbx, r15
	xor rbx, r8
	mov QWORD PTR [rsi+168], rbx
	mov r15, rdx
	mov rdx, r13
	mov r8, QWORD PTR [rsi]
	mov r9, QWORD PTR [rsi+48]
	mov r10, QWORD PTR [rsi+96]
	mov r11, QWORD PTR [rsi+144]
	xor rcx, QWORD PTR [rsi+16]
	xor rdx, QWORD PTR [rsi+24]
	xor rax, r8
	xor rbx, QWORD PTR [rsi+8]
	xor rcx, QWORD PTR [rsi+56]
	xor rax, QWORD PTR [rsi+40]
	mov r12, r15
	xor r15, QWORD PTR [rsi+32]
	xor rcx, r10
	xor rax, QWORD PTR [rsi+80]
	xor rdx, QWORD PTR [rsi+64]
	xor rbx, r9
	xor r15, QWORD PTR [rsi+72]
	xor rcx, QWORD PTR [rsi+136]
	xor rax, QWORD PTR [rsi+120]
	xor rdx, QWORD PTR [rsi+104]
	xor rbx, QWORD PTR [rsi+88]
	xor r15, QWORD PTR [rsi+112]
	mov r13, rcx
	ror rcx, 63
	xor rcx, rax
	xor rdx, r11
	ror rax, 63
	xor rax, rdx
	xor rbx, QWORD PTR [rsi+128]
	ror rdx, 63
	xor rdx, rbx
	xor r15, QWORD PTR [rsi+152]
	ror rbx, 63
	xor rbx, r15
	ror r15, 63
	xor r15, r13
	mov QWORD PTR [rdi+192], r15
	xor r9, rcx
	xor r10, rdx
	ror r9, 20
	xor r11, r15
	xor r12, rax
	ror r10, 21
	xor r8, rbx
	mov r13, r9
	ror r11, 43
	or r9, r10
	xor r9, r8
	ror r12, 50
	xor r9, QWORD PTR [rsi+r14*1+400]
	mov r15, r12
	and r12, r11
	mov QWORD PTR [rdi], r9
	xor r12, r10
	xor r10, -1
	mov QWORD PTR [rdi+16], r12
	or r10, r11
	mov r12, QWORD PTR [rsi+176]
	xor r10, r13
	mov QWORD PTR [rdi+8], r10
	and r13, r8
	mov r9, QWORD PTR [rsi+72]
	xor r13, r15
	mov r10, QWORD PTR [rsi+80]
	mov QWORD PTR [rdi+32], r13
	or r15, r8
	mov r8, QWORD PTR [rsi+24]
	xor r15, r11
	mov r11, QWORD PTR [rsi+128]
	mov QWORD PTR [rdi+24], r15
	xor r8, QWORD PTR [rdi+192]
	xor r12, rdx
	ror r8, 36
	xor r11, rcx
	xor r9, rax
	ror r12, 3
	ror r11, 19
	xor r10, rbx
	ror r9, 44
	mov r13, r8
	or r8, r12
	ror r10, 61
	xor r8, r11
	mov QWORD PTR [rdi+64], r8
	mov r15, r9
	and r9, r13
	mov r8, QWORD PTR [rsi+8]
	xor r9, r12
	xor r12, -1
	mov QWORD PTR [rdi+72], r9
	or r12, r11
	mov r9, QWORD PTR [rsi+56]
	xor r12, r10
	mov QWORD PTR [rdi+56], r12
	and r11, r10
	mov r12, QWORD PTR [rsi+160]
	xor r11, r15
	mov QWORD PTR [rdi+48], r11
	or r15, r10
	mov r10, QWORD PTR [rsi+104]
	xor r15, r13
	mov r11, QWORD PTR [rsi+152]
	mov QWORD PTR [rdi+40], r15
	xor r10, QWORD PTR [rdi+192]
	xor r11, rax
	ror r10, 39
	xor r9, rdx
	ror r11, 56
	xor r12, rbx
	ror r9, 58
	xor r8, rcx
	ror r12, 46
	mov r13, r10
	and r10, r11
	ror r8, 63
	xor r11, -1
	xor r10, r9
	mov QWORD PTR [rdi+88], r10
	mov r15, r12
	and r12, r11
	mov r10, QWORD PTR [rsi+88]
	xor r12, r13
	mov QWORD PTR [rdi+96], r12
	or r13, r9
	mov r12, QWORD PTR [rsi+184]
	xor r13, r8
	mov QWORD PTR [rdi+80], r13
	and r9, r8
	xor r9, r15
	mov QWORD PTR [rdi+112], r9
	or r15, r8
	mov r9, QWORD PTR [rsi+40]
	xor r15, r11
	mov r11, QWORD PTR [rsi+136]
	mov QWORD PTR [rdi+104], r15
	mov r8, QWORD PTR [rsi+32]
	xor r10, rcx
	xor r11, rdx
	ror r10, 54
	xor r9, rbx
	ror r11, 49
	xor r12, QWORD PTR [rdi+192]
	ror r9, 28
	xor r8, rax
	ror r12, 8
	mov r13, r10
	or r10, r11
	ror r8, 37
	xor r11, -1
	xor r10, r9
	mov QWORD PTR [rdi+128], r10
	mov r15, r12
	or r12, r11
	xor r12, r13
	mov QWORD PTR [rdi+136], r12
	and r13, r9
	xor r13, r8
	mov QWORD PTR [rdi+120], r13
	or r9, r8
	xor r9, r15
	mov QWORD PTR [rdi+152], r9
	and r8, r15
	xor r8, r11
	mov QWORD PTR [rdi+144], r8
	xor rdx, QWORD PTR [rsi+16]
	mov r8, QWORD PTR [rdi+192]
	xor r8, QWORD PTR [rsi+64]
	ror rdx, 2
	xor rcx, QWORD PTR [rsi+168]
	ror r8, 9
	xor rax, QWORD PTR [rsi+112]
	ror rcx, 62
	xor rbx, QWORD PTR [rsi+120]
	ror rax, 25
	ror rbx, 23
	mov r13, rdx
	and rdx, r8
	xor r8, -1
	xor rdx, rcx
	mov QWORD PTR [rdi+192], rdx
	mov r15, rax
	and rax, r8
	xor rax, r13
	mov QWORD PTR [rdi+160], rax
	or r13, rcx
	xor r13, rbx
	mov QWORD PTR [rdi+184], r13
	and rcx, rbx
	xor rcx, r15
	mov QWORD PTR [rdi+176], rcx
	or rbx, r15
	xor rbx, r8
	mov QWORD PTR [rdi+168], rbx
	mov r15, rdx
	mov rdx, r13
	add r14, 16
	jne 20b
	mov rax, QWORD PTR [rdi+8]
	xor rax, -1
	mov QWORD PTR [rdi+8], rax
	mov rax, QWORD PTR [rdi+16]
	xor rax, -1
	mov QWORD PTR [rdi+16], rax
	mov rax, QWORD PTR [rdi+64]
	xor rax, -1
	mov QWORD PTR [rdi+64], rax
	mov rax, QWORD PTR [rdi+96]
	xor rax, -1
	mov QWORD PTR [rdi+96], rax
	mov rax, QWORD PTR [rdi+136]
	xor rax, -1
	mov QWORD PTR [rdi+136], rax
	mov rax, QWORD PTR [rdi+160]
	xor rax, -1
	mov QWORD PTR [rdi+160], rax
	mov rbx, QWORD PTR [rsi+392]
	mov r12, QWORD PTR [rsi+408]
	mov r13, QWORD PTR [rsi+416]
	mov r14, QWORD PTR [rsi+424]
	mov r15, QWORD PTR [rsi+432]
	ret
	.p2align 6

.globl k_bmi
.p2align 6
k_bmi:
	mov QWORD PTR [rsi+392], rbx
	mov QWORD PTR [rsi+408], r12
	mov QWORD PTR [rsi+416], r13
	mov QWORD PTR [rsi+424], r14
	mov QWORD PTR [rsi+432], r15
	mov rax, 1
	mov QWORD PTR [rsi+200], rax
	mov rax, 32898
	mov QWORD PTR [rsi+208], rax
	movabs rax, -9223372036854742902
	mov QWORD PTR [rsi+216], rax
	movabs rax, -9223372034707259392
	mov QWORD PTR [rsi+224], rax
	mov rax, 32907
	mov QWORD PTR [rsi+232], rax
	movabs rax, 2147483649
	mov QWORD PTR [rsi+240], rax
	movabs rax, -9223372034707259263
	mov QWORD PTR [rsi+248], rax
	movabs rax, -9223372036854743031
	mov QWORD PTR [rsi+256], rax
	mov rax, 138
	mov QWORD PTR [rsi+264], rax
	mov rax, 136
	mov QWORD PTR [rsi+272], rax
	movabs rax, 2147516425
	mov QWORD PTR [rsi+280], rax
	movabs rax, 2147483658
	mov QWORD PTR [rsi+288], rax
	movabs rax, 2147516555
	mov QWORD PTR [rsi+296], rax
	movabs rax, -9223372036854775669
	mov QWORD PTR [rsi+304], rax
	movabs rax, -9223372036854742903
	mov QWORD PTR [rsi+312], rax
	movabs rax, -9223372036854743037
	mov QWORD PTR [rsi+320], rax
	movabs rax, -9223372036854743038
	mov QWORD PTR [rsi+328], rax
	movabs rax, -9223372036854775680
	mov QWORD PTR [rsi+336], rax
	mov rax, 32778
	mov QWORD PTR [rsi+344], rax
	movabs rax, -9223372034707292150
	mov QWORD PTR [rsi+352], rax
	movabs rax, -9223372034707259263
	mov QWORD PTR [rsi+360], rax
	movabs rax, -9223372036854742912
	mov QWORD PTR [rsi+368], rax
	movabs rax, 2147483649
	mov QWORD PTR [rsi+376], rax
	movabs rax, -9223372034707259384
	mov QWORD PTR [rsi+384], rax
	mov r14, -192
mov rax, [rdi+160]
mov rbx, [rdi+168]
mov rcx, [rdi+176]
mov rdx, [rdi+184]
mov r15, [rdi+192]
.p2align 5
20:
xor rax, [rdi+0]
xor rbx, [rdi+8]
xor rcx, [rdi+16]
xor rdx, [rdi+24]
xor r15, [rdi+32]
xor rax, [rdi+40]
xor rcx, [rdi+56]
xor rbx, [rdi+48]
xor r15, [rdi+72]
xor rdx, [rdi+64]
xor rax, [rdi+80]
xor r15, [rdi+112]
xor rbx, [rdi+88]
xor rcx, [rdi+96]
xor rdx, [rdi+104]
xor rax, [rdi+120]
xor rcx, [rdi+136]
xor rdx, [rdi+144]
xor rbx, [rdi+128]
xor r15, [rdi+152]
rorx r13, rcx, 63
rorx r8, r15, 63
rorx r9, rbx, 63
rorx r11, rax, 63
rorx r10, rdx, 63
xor rax, r13
xor rdx, r11
xor r15, r9
xor rbx, r10
xor rcx, r8
mov r8, [rdi+0]
mov r11, [rdi+144]
xor r8, r15
mov r10, [rdi+96]
mov r9, [rdi+48]
xor r9, rax
rorx r9, r9, 20
xor r10, rbx
rorx r10, r10, 21
xor r11, rcx
mov r12, [rdi+192]
xor r12, rdx
andn r13, r9, r10
rorx r11, r11, 43
xor r13, r8
xor r13, [rsi+r14+392]
mov [rsi+0], r13
andn r13, r10, r11
rorx r12, r12, 50
xor r13, r9
mov [rsi+8], r13
andn r13, r11, r12
xor r13, r10
mov [rsi+16], r13
andn r13, r12, r8
xor r13, r11
mov [rsi+24], r13
mov r10, [rdi+80]
andn r13, r8, r9
mov r9, [rdi+72]
xor r13, r12
mov [rsi+32], r13
mov r8, [rdi+24]
mov r11, [rdi+128]
xor r8, rcx
xor r11, rax
xor r9, rdx
xor r10, r15
rorx r10, r10, 61
mov r12, [rdi+176]
rorx r9, r9, 44
xor r12, rbx
rorx r8, r8, 36
rorx r11, r11, 19
andn r13, r9, r10
rorx r12, r12, 3
xor r13, r8
mov [rsi+40], r13
andn r13, r10, r11
xor r13, r9
mov [rsi+48], r13
andn r13, r11, r12
xor r13, r10
mov [rsi+56], r13
andn r13, r12, r8
xor r13, r11
mov [rsi+64], r13
mov r11, [rdi+152]
andn r13, r8, r9
mov r10, [rdi+104]
xor r13, r12
mov [rsi+72], r13
mov r8, [rdi+8]
xor r8, rax
mov r9, [rdi+56]
rorx r8, r8, 63
xor r9, rbx
rorx r9, r9, 58
xor r10, rcx
xor r11, rdx
rorx r11, r11, 56
rorx r10, r10, 39
mov r12, [rdi+160]
xor r12, r15
rorx r12, r12, 46
andn r13, r9, r10
xor r13, r8
mov [rsi+80], r13
andn r13, r10, r11
xor r13, r9
mov [rsi+88], r13
andn r13, r11, r12
xor r13, r10
mov [rsi+96], r13
andn r13, r12, r8
xor r13, r11
mov [rsi+104], r13
andn r13, r8, r9
xor r13, r12
mov r8, [rdi+32]
xor r8, rdx
rorx r8, r8, 37
mov r9, [rdi+40]
mov r12, [rdi+184]
xor r9, r15
mov r11, [rdi+136]
mov r10, [rdi+88]
xor r10, rax
mov [rsi+112], r13
rorx r9, r9, 28
rorx r10, r10, 54
andn r13, r9, r10
xor rax, [rdi+168]
xor r11, rbx
rorx r11, r11, 49
xor r12, rcx
rorx r12, r12, 8
xor r13, r8
mov [rsi+120], r13
andn r13, r10, r11
xor r13, r9
xor rcx, [rdi+64]
mov [rsi+128], r13
andn r13, r11, r12
xor r15, [rdi+120]
xor r13, r10
mov [rsi+136], r13
andn r13, r12, r8
xor r13, r11
xor rbx, [rdi+16]
mov [rsi+144], r13
andn r13, r8, r9
rorx rbx, rbx, 2
rorx rcx, rcx, 9
xor rdx, [rdi+112]
rorx rdx, rdx, 25
rorx rax, rax, 62
rorx r15, r15, 23
andn r8, rcx, rdx
andn r9, rdx, r15
xor r8, rbx
andn r11, rax, rbx
xor r9, rcx
xor r13, r12
andn r10, r15, rax
xor r10, rdx
mov [rsi+176], r10
xor r11, r15
mov [rsi+184], r11
andn r12, rbx, rcx
xor r12, rax
mov rdx, r11
mov [rsi+192], r12
mov rax, r8
mov [rsi+152], r13
mov r15, r12
mov [rsi+160], r8
mov rcx, r10
mov rbx, r9
mov [rsi+168], r9
xor rax, [rsi+0]
xor rbx, [rsi+8]
xor rcx, [rsi+16]
xor rdx, [rsi+24]
xor r15, [rsi+32]
xor rax, [rsi+40]
xor rcx, [rsi+56]
xor rbx, [rsi+48]
xor r15, [rsi+72]
xor rdx, [rsi+64]
xor rax, [rsi+80]
xor r15, [rsi+112]
xor rbx, [rsi+88]
xor rcx, [rsi+96]
xor rdx, [rsi+104]
xor rax, [rsi+120]
xor rcx, [rsi+136]
xor rdx, [rsi+144]
xor rbx, [rsi+128]
xor r15, [rsi+152]
rorx r13, rcx, 63
rorx r8, r15, 63
rorx r9, rbx, 63
rorx r11, rax, 63
rorx r10, rdx, 63
xor rax, r13
xor rdx, r11
xor r15, r9
xor rbx, r10
xor rcx, r8
mov r8, [rsi+0]
mov r11, [rsi+144]
xor r8, r15
mov r10, [rsi+96]
mov r9, [rsi+48]
xor r9, rax
rorx r9, r9, 20
xor r10, rbx
rorx r10, r10, 21
xor r11, rcx
mov r12, [rsi+192]
xor r12, rdx
andn r13, r9, r10
rorx r11, r11, 43
xor r13, r8
xor r13, [rsi+r14+400]
mov [rdi+0], r13
andn r13, r10, r11
rorx r12, r12, 50
xor r13, r9
mov [rdi+8], r13
andn r13, r11, r12
xor r13, r10
mov [rdi+16], r13
andn r13, r12, r8
xor r13, r11
mov [rdi+24], r13
mov r10, [rsi+80]
andn r13, r8, r9
mov r9, [rsi+72]
xor r13, r12
mov [rdi+32], r13
mov r8, [rsi+24]
mov r11, [rsi+128]
xor r8, rcx
xor r11, rax
xor r9, rdx
xor r10, r15
rorx r10, r10, 61
mov r12, [rsi+176]
rorx r9, r9, 44
xor r12, rbx
rorx r8, r8, 36
rorx r11, r11, 19
andn r13, r9, r10
rorx r12, r12, 3
xor r13, r8
mov [rdi+40], r13
andn r13, r10, r11
xor r13, r9
mov [rdi+48], r13
andn r13, r11, r12
xor r13, r10
mov [rdi+56], r13
andn r13, r12, r8
xor r13, r11
mov [rdi+64], r13
mov r11, [rsi+152]
andn r13, r8, r9
mov r10, [rsi+104]
xor r13, r12
mov [rdi+72], r13
mov r8, [rsi+8]
xor r8, rax
mov r9, [rsi+56]
rorx r8, r8, 63
xor r9, rbx
rorx r9, r9, 58
xor r10, rcx
xor r11, rdx
rorx r11, r11, 56
rorx r10, r10, 39
mov r12, [rsi+160]
xor r12, r15
rorx r12, r12, 46
andn r13, r9, r10
xor r13, r8
mov [rdi+80], r13
andn r13, r10, r11
xor r13, r9
mov [rdi+88], r13
andn r13, r11, r12
xor r13, r10
mov [rdi+96], r13
andn r13, r12, r8
xor r13, r11
mov [rdi+104], r13
andn r13, r8, r9
xor r13, r12
mov r8, [rsi+32]
xor r8, rdx
rorx r8, r8, 37
mov r9, [rsi+40]
mov r12, [rsi+184]
xor r9, r15
mov r11, [rsi+136]
mov r10, [rsi+88]
xor r10, rax
mov [rdi+112], r13
rorx r9, r9, 28
rorx r10, r10, 54
andn r13, r9, r10
xor rax, [rsi+168]
xor r11, rbx
rorx r11, r11, 49
xor r12, rcx
rorx r12, r12, 8
xor r13, r8
mov [rdi+120], r13
andn r13, r10, r11
xor r13, r9
xor rcx, [rsi+64]
mov [rdi+128], r13
andn r13, r11, r12
xor r15, [rsi+120]
xor r13, r10
mov [rdi+136], r13
andn r13, r12, r8
xor r13, r11
xor rbx, [rsi+16]
mov [rdi+144], r13
andn r13, r8, r9
rorx rbx, rbx, 2
rorx rcx, rcx, 9
xor rdx, [rsi+112]
rorx rdx, rdx, 25
rorx rax, rax, 62
rorx r15, r15, 23
andn r8, rcx, rdx
andn r9, rdx, r15
xor r8, rbx
andn r11, rax, rbx
xor r9, rcx
xor r13, r12
andn r10, r15, rax
xor r10, rdx
mov [rdi+176], r10
xor r11, r15
mov [rdi+184], r11
andn r12, rbx, rcx
xor r12, rax
mov rdx, r11
mov [rdi+192], r12
mov rax, r8
mov [rdi+152], r13
mov r15, r12
mov [rdi+160], r8
mov rcx, r10
mov rbx, r9
mov [rdi+168], r9
add r14, 16
jne 20b
mov rbx, [rsi+392]
mov r12, [rsi+408]
mov r13, [rsi+416]
mov r14, [rsi+424]
mov r15, [rsi+432]
ret
.p2align 6
.text

.globl cp16
.p2align 6
cp16:
mov ecx,16
xor eax,eax
20:
movdqu xmm0,XMMWORD PTR [rsi+rax+0]
movdqu XMMWORD PTR [rdi+rax+0],xmm0
movdqu xmm0,XMMWORD PTR [rsi+rax+16]
movdqu XMMWORD PTR [rdi+rax+16],xmm0
movdqu xmm0,XMMWORD PTR [rsi+rax+32]
movdqu XMMWORD PTR [rdi+rax+32],xmm0
movdqu xmm0,XMMWORD PTR [rsi+rax+48]
movdqu XMMWORD PTR [rdi+rax+48],xmm0
add rax,64
sub ecx,1
jne 20b
ret
.globl cp32
.p2align 6
cp32:
mov ecx,16
xor eax,eax
20:
vmovdqu ymm0,YMMWORD PTR [rsi+rax+0]
vmovdqu YMMWORD PTR [rdi+rax+0],ymm0
vmovdqu ymm0,YMMWORD PTR [rsi+rax+32]
vmovdqu YMMWORD PTR [rdi+rax+32],ymm0
add rax,64
sub ecx,1
jne 20b
vzeroupper
ret
.globl cp16_ntt
.p2align 6
cp16_ntt:
mov ecx,16
xor eax,eax
20:
movdqu xmm0,XMMWORD PTR [rsi+rax+0]
movdqu XMMWORD PTR [rdi+rax+0],xmm0
movdqu xmm0,XMMWORD PTR [rsi+rax+16]
movdqu XMMWORD PTR [rdi+rax+16],xmm0
movdqu xmm0,XMMWORD PTR [rsi+rax+32]
movdqu XMMWORD PTR [rdi+rax+32],xmm0
movdqu xmm0,XMMWORD PTR [rsi+rax+48]
movdqu XMMWORD PTR [rdi+rax+48],xmm0
add rax,64
sub ecx,1
jne 20b
jmp fwd_cur
.globl cp32_ntt
.p2align 6
cp32_ntt:
mov ecx,16
xor eax,eax
20:
vmovdqu ymm0,YMMWORD PTR [rsi+rax+0]
vmovdqu YMMWORD PTR [rdi+rax+0],ymm0
vmovdqu ymm0,YMMWORD PTR [rsi+rax+32]
vmovdqu YMMWORD PTR [rdi+rax+32],ymm0
add rax,64
sub ecx,1
jne 20b
jmp fwd_cur
.text
