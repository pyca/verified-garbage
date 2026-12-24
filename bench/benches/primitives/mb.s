.text
.globl fwd_cur
.p2align 6
fwd_cur:
	lea r9, [rip+zt]
	vmovdqu ymm15, YMMWORD PTR [r9]
	mov rdx, rdi
	mov r8d, 96
	vmovdqu ymm7, YMMWORD PTR [r9+r8*1]
	vmovdqu ymm9, YMMWORD PTR [r9+r8*1+32]
	vmovdqu ymm11, YMMWORD PTR [r9+r8*1+64]
	vpshufd ymm8, ymm7, 245
	vpshufd ymm10, ymm9, 245
	vpshufd ymm12, ymm11, 245
	mov ecx, 8
20:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+256]
	vmovdqu ymm5, YMMWORD PTR [rdx+512]
	vmovdqu ymm6, YMMWORD PTR [rdx+768]
	vpshufd ymm4, ymm5, 245
	vpmuldq ymm2, ymm5, ymm7
	vpmuldq ymm4, ymm4, ymm7
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm5, ymm5, ymm8
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm5, ymm5, ymm2
	vpsubd ymm3, ymm0, ymm5
	vpaddd ymm0, ymm0, ymm5
	vpshufd ymm4, ymm6, 245
	vpmuldq ymm2, ymm6, ymm7
	vpmuldq ymm4, ymm4, ymm7
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm6, ymm6, ymm8
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm6, ymm6, ymm2
	vpsubd ymm5, ymm1, ymm6
	vpaddd ymm1, ymm1, ymm6
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm2, ymm1, ymm9
	vpmuldq ymm4, ymm4, ymm9
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm1, ymm1, ymm10
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm1, ymm1, ymm2
	vpsubd ymm6, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm5, 245
	vpmuldq ymm2, ymm5, ymm11
	vpmuldq ymm4, ymm4, ymm11
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm5, ymm5, ymm12
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm5, ymm5, ymm2
	vpsubd ymm1, ymm3, ymm5
	vpaddd ymm3, ymm3, ymm5
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+256], ymm6
	vmovdqu YMMWORD PTR [rdx+512], ymm3
	vmovdqu YMMWORD PTR [rdx+768], ymm1
	add rdx, 32
	sub rcx, 1
	jne 20b
	mov rdx, rdi
	mov eax, 4
21:
	add r8, 96
	vmovdqu ymm7, YMMWORD PTR [r9+r8*1]
	vmovdqu ymm9, YMMWORD PTR [r9+r8*1+32]
	vmovdqu ymm11, YMMWORD PTR [r9+r8*1+64]
	vpshufd ymm8, ymm7, 245
	vpshufd ymm10, ymm9, 245
	vpshufd ymm12, ymm11, 245
	mov ecx, 2
22:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+64]
	vmovdqu ymm5, YMMWORD PTR [rdx+128]
	vmovdqu ymm6, YMMWORD PTR [rdx+192]
	vpshufd ymm4, ymm5, 245
	vpmuldq ymm2, ymm5, ymm7
	vpmuldq ymm4, ymm4, ymm7
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm5, ymm5, ymm8
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm5, ymm5, ymm2
	vpsubd ymm3, ymm0, ymm5
	vpaddd ymm0, ymm0, ymm5
	vpshufd ymm4, ymm6, 245
	vpmuldq ymm2, ymm6, ymm7
	vpmuldq ymm4, ymm4, ymm7
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm6, ymm6, ymm8
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm6, ymm6, ymm2
	vpsubd ymm5, ymm1, ymm6
	vpaddd ymm1, ymm1, ymm6
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm2, ymm1, ymm9
	vpmuldq ymm4, ymm4, ymm9
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm1, ymm1, ymm10
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm1, ymm1, ymm2
	vpsubd ymm6, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm5, 245
	vpmuldq ymm2, ymm5, ymm11
	vpmuldq ymm4, ymm4, ymm11
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm5, ymm5, ymm12
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm5, ymm5, ymm2
	vpsubd ymm1, ymm3, ymm5
	vpaddd ymm3, ymm3, ymm5
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+64], ymm6
	vmovdqu YMMWORD PTR [rdx+128], ymm3
	vmovdqu YMMWORD PTR [rdx+192], ymm1
	add rdx, 32
	sub rcx, 1
	jne 22b
	add rdx, 192
	sub rax, 1
	jne 21b
	mov rdx, rdi
	add r8, 96
	mov ecx, 16
23:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+32]
	vmovdqu ymm12, YMMWORD PTR [r9+r8*1]
	vpshufd ymm13, ymm12, 245
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm2, ymm1, ymm12
	vpmuldq ymm4, ymm4, ymm12
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm1, ymm1, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm1, ymm1, ymm2
	vpsubd ymm3, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm3
	add rdx, 64
	add r8, 32
	sub rcx, 1
	jne 23b
	mov rdx, rdi
	mov ecx, 16
24:
	vmovdqu ymm5, YMMWORD PTR [rdx]
	vmovdqu ymm6, YMMWORD PTR [rdx+32]
	vperm2i128 ymm0, ymm5, ymm6, 32
	vperm2i128 ymm1, ymm5, ymm6, 49
	vmovdqu ymm12, YMMWORD PTR [r9+r8*1]
	vpshufd ymm13, ymm12, 245
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm2, ymm1, ymm12
	vpmuldq ymm4, ymm4, ymm12
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm1, ymm1, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm1, ymm1, ymm2
	vpsubd ymm3, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm3
	add rdx, 64
	add r8, 32
	sub rcx, 1
	jne 24b
	mov rdx, rdi
	mov ecx, 16
25:
	vmovdqu ymm5, YMMWORD PTR [rdx]
	vmovdqu ymm6, YMMWORD PTR [rdx+32]
	vpunpcklqdq ymm0, ymm5, ymm6
	vpunpckhqdq ymm1, ymm5, ymm6
	vmovdqu ymm12, YMMWORD PTR [r9+r8*1]
	vpshufd ymm13, ymm12, 245
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm2, ymm1, ymm12
	vpmuldq ymm4, ymm4, ymm12
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm1, ymm1, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm1, ymm1, ymm2
	vpsubd ymm3, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm3
	add rdx, 64
	add r8, 32
	sub rcx, 1
	jne 25b
	mov rdx, rdi
	vmovdqu ymm11, YMMWORD PTR [r9+32]
	vmovdqu ymm10, YMMWORD PTR [r9+64]
	mov ecx, 16
26:
	vmovdqu ymm5, YMMWORD PTR [rdx]
	vmovdqu ymm6, YMMWORD PTR [rdx+32]
	vpslldq ymm2, ymm6, 4
	vpsrldq ymm4, ymm5, 4
	vpblendd ymm0, ymm5, ymm2, 170
	vpblendd ymm1, ymm4, ymm6, 170
	vmovdqu ymm13, YMMWORD PTR [r9+r8*1]
	vmovdqu ymm12, YMMWORD PTR [r9+r8*1+32]
	vpshufd ymm14, ymm12, 245
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm2, ymm1, ymm12
	vpmuldq ymm4, ymm4, ymm14
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm1, ymm1, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm1, ymm1, ymm2
	vpsubd ymm3, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm11
	vpsrld ymm2, ymm0, 23
	vpand ymm0, ymm0, ymm10
	vpmaddwd ymm2, ymm2, ymm15
	vpsubd ymm0, ymm0, ymm2
	vpsubd ymm2, ymm0, ymm15
	vpminud ymm0, ymm0, ymm2
	vpaddd ymm3, ymm3, ymm11
	vpsrld ymm2, ymm3, 23
	vpand ymm3, ymm3, ymm10
	vpmaddwd ymm2, ymm2, ymm15
	vpsubd ymm3, ymm3, ymm2
	vpsubd ymm2, ymm3, ymm15
	vpminud ymm3, ymm3, ymm2
	vpunpckldq ymm5, ymm0, ymm3
	vpunpckhdq ymm6, ymm0, ymm3
	vperm2i128 ymm0, ymm5, ymm6, 32
	vperm2i128 ymm1, ymm5, ymm6, 49
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm1
	add rdx, 64
	add r8, 64
	sub rcx, 1
	jne 26b
	vzeroupper
	ret
	.p2align 6

.globl f35
.p2align 6
f35:
lea r9,[rip+f35_t]
vmovdqu ymm15,[r9]
mov rdx,rdi
mov ecx,4
f35_a:
vmovdqu ymm0, YMMWORD PTR [rdx+0]
vmovdqu ymm1, YMMWORD PTR [rdx+128]
vmovdqu ymm2, YMMWORD PTR [rdx+256]
vmovdqu ymm3, YMMWORD PTR [rdx+384]
vmovdqu ymm4, YMMWORD PTR [rdx+512]
vmovdqu ymm5, YMMWORD PTR [rdx+640]
vmovdqu ymm6, YMMWORD PTR [rdx+768]
vmovdqu ymm7, YMMWORD PTR [rdx+896]
vmovdqu ymm8, YMMWORD PTR [r9+96]
vpshufd ymm9, ymm8, 245
vpshufd ymm10, ymm4, 245
vpmuldq ymm11, ymm4, ymm8
vpmuldq ymm10, ymm10, ymm8
vpshufd ymm11, ymm11, 245
vpblendd ymm11, ymm11, ymm10, 170
vpmulld ymm4, ymm4, ymm9
vpmulld ymm11, ymm11, ymm15
vpsubd ymm11, ymm4, ymm11
vpaddd ymm4, ymm0, ymm11
vpsubd ymm0, ymm0, ymm11
vpshufd ymm11, ymm5, 245
vpmuldq ymm10, ymm5, ymm8
vpmuldq ymm11, ymm11, ymm8
vpshufd ymm10, ymm10, 245
vpblendd ymm11, ymm10, ymm11, 170
vpmulld ymm5, ymm5, ymm9
vpmulld ymm11, ymm11, ymm15
vpsubd ymm11, ymm5, ymm11
vpaddd ymm5, ymm1, ymm11
vpsubd ymm1, ymm1, ymm11
vpshufd ymm11, ymm6, 245
vpmuldq ymm10, ymm6, ymm8
vpmuldq ymm11, ymm11, ymm8
vpshufd ymm10, ymm10, 245
vpblendd ymm11, ymm10, ymm11, 170
vpmulld ymm6, ymm6, ymm9
vpmulld ymm11, ymm11, ymm15
vpsubd ymm11, ymm6, ymm11
vpaddd ymm6, ymm2, ymm11
vpsubd ymm2, ymm2, ymm11
vpshufd ymm11, ymm7, 245
vpmuldq ymm10, ymm7, ymm8
vpmuldq ymm8, ymm11, ymm8
vpshufd ymm10, ymm10, 245
vpblendd ymm10, ymm10, ymm8, 170
vpmulld ymm7, ymm7, ymm9
vpmulld ymm10, ymm10, ymm15
vpsubd ymm10, ymm7, ymm10
vpaddd ymm7, ymm3, ymm10
vpsubd ymm3, ymm3, ymm10
vmovdqu ymm10, YMMWORD PTR [r9+128]
vpshufd ymm9, ymm10, 245
vpshufd ymm8, ymm6, 245
vpmuldq ymm11, ymm6, ymm10
vpmuldq ymm8, ymm8, ymm10
vpshufd ymm11, ymm11, 245
vpblendd ymm11, ymm11, ymm8, 170
vpmulld ymm6, ymm6, ymm9
vpmulld ymm11, ymm11, ymm15
vpsubd ymm11, ymm6, ymm11
vpaddd ymm6, ymm4, ymm11
vpsubd ymm4, ymm4, ymm11
vpshufd ymm11, ymm7, 245
vpmuldq ymm8, ymm7, ymm10
vpmuldq ymm10, ymm11, ymm10
vpshufd ymm8, ymm8, 245
vpblendd ymm10, ymm8, ymm10, 170
vpmulld ymm9, ymm7, ymm9
vpmulld ymm10, ymm10, ymm15
vpsubd ymm10, ymm9, ymm10
vpaddd ymm9, ymm5, ymm10
vpsubd ymm10, ymm5, ymm10
vmovdqu ymm5, YMMWORD PTR [r9+160]
vpshufd ymm7, ymm5, 245
vpshufd ymm8, ymm2, 245
vpmuldq ymm11, ymm2, ymm5
vpmuldq ymm8, ymm8, ymm5
vpshufd ymm11, ymm11, 245
vpblendd ymm11, ymm11, ymm8, 170
vpmulld ymm2, ymm2, ymm7
vpmulld ymm11, ymm11, ymm15
vpsubd ymm11, ymm2, ymm11
vpaddd ymm2, ymm0, ymm11
vpsubd ymm0, ymm0, ymm11
vpshufd ymm11, ymm3, 245
vpmuldq ymm8, ymm3, ymm5
vpmuldq ymm5, ymm11, ymm5
vpshufd ymm8, ymm8, 245
vpblendd ymm8, ymm8, ymm5, 170
vpmulld ymm7, ymm3, ymm7
vpmulld ymm8, ymm8, ymm15
vpsubd ymm8, ymm7, ymm8
vpaddd ymm7, ymm1, ymm8
vpsubd ymm1, ymm1, ymm8
vmovdqu ymm8, YMMWORD PTR [r9+192]
vpshufd ymm3, ymm8, 245
vpshufd ymm5, ymm9, 245
vpmuldq ymm11, ymm9, ymm8
vpmuldq ymm8, ymm5, ymm8
vpshufd ymm11, ymm11, 245
vpblendd ymm8, ymm11, ymm8, 170
vpmulld ymm9, ymm9, ymm3
vpmulld ymm8, ymm8, ymm15
vpsubd ymm8, ymm9, ymm8
vpaddd ymm9, ymm6, ymm8
vpsubd ymm8, ymm6, ymm8
vmovdqu ymm6, YMMWORD PTR [r9+224]
vpshufd ymm3, ymm6, 245
vpshufd ymm11, ymm10, 245
vpmuldq ymm5, ymm10, ymm6
vpmuldq ymm11, ymm11, ymm6
vpshufd ymm5, ymm5, 245
vpblendd ymm11, ymm5, ymm11, 170
vpmulld ymm3, ymm10, ymm3
vpmulld ymm11, ymm11, ymm15
vpsubd ymm11, ymm3, ymm11
vpaddd ymm3, ymm4, ymm11
vpsubd ymm4, ymm4, ymm11
vmovdqu ymm11, YMMWORD PTR [r9+256]
vpshufd ymm10, ymm11, 245
vpshufd ymm5, ymm7, 245
vpmuldq ymm6, ymm7, ymm11
vpmuldq ymm5, ymm5, ymm11
vpshufd ymm6, ymm6, 245
vpblendd ymm6, ymm6, ymm5, 170
vpmulld ymm10, ymm7, ymm10
vpmulld ymm6, ymm6, ymm15
vpsubd ymm10, ymm10, ymm6
vpaddd ymm6, ymm2, ymm10
vpsubd ymm10, ymm2, ymm10
vmovdqu ymm2, YMMWORD PTR [r9+288]
vpshufd ymm7, ymm2, 245
vpshufd ymm5, ymm1, 245
vpmuldq ymm11, ymm1, ymm2
vpmuldq ymm2, ymm5, ymm2
vpshufd ymm11, ymm11, 245
vpblendd ymm11, ymm11, ymm2, 170
vpmulld ymm1, ymm1, ymm7
vpmulld ymm11, ymm11, ymm15
vpsubd ymm11, ymm1, ymm11
vpaddd ymm1, ymm0, ymm11
vpsubd ymm11, ymm0, ymm11
vmovdqu YMMWORD PTR [rdx+0], ymm9
vmovdqu YMMWORD PTR [rdx+128], ymm8
vmovdqu YMMWORD PTR [rdx+256], ymm3
vmovdqu YMMWORD PTR [rdx+384], ymm4
vmovdqu YMMWORD PTR [rdx+512], ymm6
vmovdqu YMMWORD PTR [rdx+640], ymm10
vmovdqu YMMWORD PTR [rdx+768], ymm1
vmovdqu YMMWORD PTR [rdx+896], ymm11
add rdx,32
sub rcx,1
jne f35_a
mov rdx,rdi
lea r8,[r9+320]
mov ecx,8
vmovdqu ymm14,[r9+32]
vmovdqu ymm13,[r9+64]
f35_b:
vmovdqu ymm0, YMMWORD PTR [rdx+0]
vmovdqu ymm1, YMMWORD PTR [rdx+32]
vmovdqu ymm2, YMMWORD PTR [rdx+64]
vmovdqu ymm3, YMMWORD PTR [rdx+96]
vmovdqu ymm4, YMMWORD PTR [r8+0]
vpshufd ymm5, ymm4, 245
vpshufd ymm6, ymm2, 245
vpmuldq ymm7, ymm2, ymm4
vpmuldq ymm6, ymm6, ymm4
vpshufd ymm7, ymm7, 245
vpblendd ymm6, ymm7, ymm6, 170
vpmulld ymm2, ymm2, ymm5
vpmulld ymm6, ymm6, ymm15
vpsubd ymm2, ymm2, ymm6
vpaddd ymm6, ymm0, ymm2
vpsubd ymm2, ymm0, ymm2
vpshufd ymm0, ymm3, 245
vpmuldq ymm7, ymm3, ymm4
vpmuldq ymm0, ymm0, ymm4
vpshufd ymm7, ymm7, 245
vpblendd ymm7, ymm7, ymm0, 170
vpmulld ymm3, ymm3, ymm5
vpmulld ymm7, ymm7, ymm15
vpsubd ymm7, ymm3, ymm7
vpaddd ymm3, ymm1, ymm7
vpsubd ymm1, ymm1, ymm7
vmovdqu ymm7, YMMWORD PTR [r8+32]
vpshufd ymm5, ymm7, 245
vpshufd ymm0, ymm3, 245
vpmuldq ymm4, ymm3, ymm7
vpmuldq ymm7, ymm0, ymm7
vpshufd ymm4, ymm4, 245
vpblendd ymm7, ymm4, ymm7, 170
vpmulld ymm3, ymm3, ymm5
vpmulld ymm7, ymm7, ymm15
vpsubd ymm7, ymm3, ymm7
vpaddd ymm3, ymm6, ymm7
vpsubd ymm6, ymm6, ymm7
vmovdqu ymm7, YMMWORD PTR [r8+64]
vpshufd ymm5, ymm7, 245
vpshufd ymm4, ymm1, 245
vpmuldq ymm0, ymm1, ymm7
vpmuldq ymm4, ymm4, ymm7
vpshufd ymm0, ymm0, 245
vpblendd ymm0, ymm0, ymm4, 170
vpmulld ymm5, ymm1, ymm5
vpmulld ymm0, ymm0, ymm15
vpsubd ymm0, ymm5, ymm0
vpaddd ymm5, ymm2, ymm0
vpsubd ymm2, ymm2, ymm0
vmovdqu ymm0, YMMWORD PTR [r8+96]
vpshufd ymm1, ymm0, 245
vperm2i128 ymm4, ymm3, ymm6, 32
vperm2i128 ymm3, ymm3, ymm6, 49
vpshufd ymm6, ymm3, 245
vpmuldq ymm7, ymm3, ymm0
vpmuldq ymm0, ymm6, ymm0
vpshufd ymm7, ymm7, 245
vpblendd ymm0, ymm7, ymm0, 170
vpmulld ymm1, ymm3, ymm1
vpmulld ymm0, ymm0, ymm15
vpsubd ymm1, ymm1, ymm0
vpaddd ymm0, ymm4, ymm1
vpsubd ymm1, ymm4, ymm1
vmovdqu ymm4, YMMWORD PTR [r8+128]
vpshufd ymm3, ymm4, 245
vpunpcklqdq ymm7, ymm0, ymm1
vpunpckhqdq ymm1, ymm0, ymm1
vpshufd ymm0, ymm1, 245
vpmuldq ymm6, ymm1, ymm4
vpmuldq ymm0, ymm0, ymm4
vpshufd ymm6, ymm6, 245
vpblendd ymm6, ymm6, ymm0, 170
vpmulld ymm1, ymm1, ymm3
vpmulld ymm6, ymm6, ymm15
vpsubd ymm1, ymm1, ymm6
vpaddd ymm6, ymm7, ymm1
vpsubd ymm7, ymm7, ymm1
vpslldq ymm1, ymm7, 4
vpsrldq ymm3, ymm6, 4
vpblendd ymm1, ymm6, ymm1, 170
vpblendd ymm7, ymm3, ymm7, 170
vmovdqu ymm3, YMMWORD PTR [r8+160]
vmovdqu ymm6, YMMWORD PTR [r8+192]
vpshufd ymm0, ymm6, 245
vpshufd ymm4, ymm7, 245
vpmuldq ymm6, ymm7, ymm6
vpmuldq ymm4, ymm4, ymm0
vpshufd ymm6, ymm6, 245
vpblendd ymm4, ymm6, ymm4, 170
vpmulld ymm3, ymm7, ymm3
vpmulld ymm4, ymm4, ymm15
vpsubd ymm3, ymm3, ymm4
vpaddd ymm4, ymm1, ymm3
vpsubd ymm3, ymm1, ymm3
vpaddd ymm4, ymm4, ymm14
vpsrld ymm1, ymm4, 23
vpand ymm4, ymm4, ymm13
vpmaddwd ymm1, ymm1, ymm15
vpsubd ymm1, ymm4, ymm1
vpsubd ymm4, ymm1, ymm15
vpminud ymm4, ymm1, ymm4
vpaddd ymm3, ymm3, ymm14
vpsrld ymm1, ymm3, 23
vpand ymm3, ymm3, ymm13
vpmaddwd ymm1, ymm1, ymm15
vpsubd ymm3, ymm3, ymm1
vpsubd ymm1, ymm3, ymm15
vpminud ymm1, ymm3, ymm1
vpunpckldq ymm3, ymm4, ymm1
vpunpckhdq ymm1, ymm4, ymm1
vperm2i128 ymm4, ymm3, ymm1, 32
vperm2i128 ymm1, ymm3, ymm1, 49
vmovdqu YMMWORD PTR [rdx+0], ymm4
vmovdqu YMMWORD PTR [rdx+32], ymm1
vmovdqu ymm1, YMMWORD PTR [r8+224]
vpshufd ymm4, ymm1, 245
vperm2i128 ymm3, ymm5, ymm2, 32
vperm2i128 ymm2, ymm5, ymm2, 49
vpshufd ymm5, ymm2, 245
vpmuldq ymm7, ymm2, ymm1
vpmuldq ymm1, ymm5, ymm1
vpshufd ymm7, ymm7, 245
vpblendd ymm7, ymm7, ymm1, 170
vpmulld ymm2, ymm2, ymm4
vpmulld ymm7, ymm7, ymm15
vpsubd ymm2, ymm2, ymm7
vpaddd ymm7, ymm3, ymm2
vpsubd ymm2, ymm3, ymm2
vmovdqu ymm3, YMMWORD PTR [r8+256]
vpshufd ymm4, ymm3, 245
vpunpcklqdq ymm1, ymm7, ymm2
vpunpckhqdq ymm7, ymm7, ymm2
vpshufd ymm2, ymm7, 245
vpmuldq ymm5, ymm7, ymm3
vpmuldq ymm3, ymm2, ymm3
vpshufd ymm5, ymm5, 245
vpblendd ymm3, ymm5, ymm3, 170
vpmulld ymm7, ymm7, ymm4
vpmulld ymm3, ymm3, ymm15
vpsubd ymm7, ymm7, ymm3
vpaddd ymm3, ymm1, ymm7
vpsubd ymm1, ymm1, ymm7
vpslldq ymm7, ymm1, 4
vpsrldq ymm4, ymm3, 4
vpblendd ymm3, ymm3, ymm7, 170
vpblendd ymm1, ymm4, ymm1, 170
vmovdqu ymm4, YMMWORD PTR [r8+288]
vmovdqu ymm7, YMMWORD PTR [r8+320]
vpshufd ymm5, ymm7, 245
vpshufd ymm2, ymm1, 245
vpmuldq ymm7, ymm1, ymm7
vpmuldq ymm2, ymm2, ymm5
vpshufd ymm7, ymm7, 245
vpblendd ymm7, ymm7, ymm2, 170
vpmulld ymm1, ymm1, ymm4
vpmulld ymm7, ymm7, ymm15
vpsubd ymm1, ymm1, ymm7
vpaddd ymm7, ymm3, ymm1
vpsubd ymm1, ymm3, ymm1
vpaddd ymm7, ymm7, ymm14
vpsrld ymm3, ymm7, 23
vpand ymm7, ymm7, ymm13
vpmaddwd ymm3, ymm3, ymm15
vpsubd ymm3, ymm7, ymm3
vpsubd ymm7, ymm3, ymm15
vpminud ymm7, ymm3, ymm7
vpaddd ymm1, ymm1, ymm14
vpsrld ymm3, ymm1, 23
vpand ymm1, ymm1, ymm13
vpmaddwd ymm3, ymm3, ymm15
vpsubd ymm1, ymm1, ymm3
vpsubd ymm3, ymm1, ymm15
vpminud ymm1, ymm1, ymm3
vpunpckldq ymm3, ymm7, ymm1
vpunpckhdq ymm7, ymm7, ymm1
vperm2i128 ymm1, ymm3, ymm7, 32
vperm2i128 ymm3, ymm3, ymm7, 49
vmovdqu YMMWORD PTR [rdx+64], ymm1
vmovdqu YMMWORD PTR [rdx+96], ymm3
add rdx,128
add r8,352
sub rcx,1
jne f35_b
vzeroupper
ret
.globl f35i
.p2align 6
f35i:
lea r9,[rip+f35i_t]
vmovdqu ymm15,[r9]
mov rdx,rdi
mov ecx,4
f35i_a:
vmovdqu ymm0, YMMWORD PTR [rdx+896]
vmovdqu ymm1, YMMWORD PTR [r9+96]
vmovdqu ymm2, YMMWORD PTR [rdx+384]
vpshufd ymm3, ymm1, 245
vmovdqu ymm4, YMMWORD PTR [rdx+768]
vmovdqu ymm5, YMMWORD PTR [rdx+640]
vpshufd ymm6, ymm0, 245
vpmuldq ymm6, ymm6, ymm1
vpmuldq ymm7, ymm0, ymm1
vpmulld ymm0, ymm0, ymm3
vpshufd ymm7, ymm7, 245
vpblendd ymm7, ymm7, ymm6, 170
vpmulld ymm7, ymm7, ymm15
vpshufd ymm6, ymm5, 245
vpmuldq ymm6, ymm6, ymm1
vpmuldq ymm8, ymm5, ymm1
vmovdqu ymm9, YMMWORD PTR [rdx+128]
vpmulld ymm5, ymm5, ymm3
vpshufd ymm8, ymm8, 245
vmovdqu ymm10, YMMWORD PTR [rdx+256]
vpmuldq ymm11, ymm4, ymm1
vpblendd ymm6, ymm8, ymm6, 170
vmovdqu ymm8, YMMWORD PTR [rdx+512]
vpshufd ymm12, ymm4, 245
vpmuldq ymm12, ymm12, ymm1
vpsubd ymm7, ymm0, ymm7
vmovdqu ymm0, YMMWORD PTR [r9+128]
vpmulld ymm4, ymm4, ymm3
vpmulld ymm6, ymm6, ymm15
vpshufd ymm11, ymm11, 245
vpblendd ymm12, ymm11, ymm12, 170
vpmulld ymm12, ymm12, ymm15
vmovdqu ymm11, YMMWORD PTR [r9+160]
vpshufd ymm13, ymm8, 245
vpmuldq ymm13, ymm13, ymm1
vpmuldq ymm1, ymm8, ymm1
vpshufd ymm1, ymm1, 245
vpblendd ymm1, ymm1, ymm13, 170
vpmulld ymm8, ymm8, ymm3
vpaddd ymm3, ymm2, ymm7
vpsubd ymm2, ymm2, ymm7
vpsubd ymm6, ymm5, ymm6
vpmulld ymm1, ymm1, ymm15
vpshufd ymm5, ymm0, 245
vpsubd ymm12, ymm4, ymm12
vmovdqu ymm4, YMMWORD PTR [rdx+0]
vpmuldq ymm7, ymm3, ymm0
vpshufd ymm13, ymm3, 245
vpmuldq ymm13, ymm13, ymm0
vpmulld ymm3, ymm3, ymm5
vpshufd ymm7, ymm7, 245
vpblendd ymm13, ymm7, ymm13, 170
vpaddd ymm7, ymm9, ymm6
vpsubd ymm9, ymm9, ymm6
vpmulld ymm13, ymm13, ymm15
vpshufd ymm6, ymm11, 245
vpsubd ymm1, ymm8, ymm1
vpsubd ymm8, ymm10, ymm12
vpaddd ymm10, ymm10, ymm12
vpshufd ymm12, ymm2, 245
vpmuldq ymm14, ymm2, ymm11
vpmuldq ymm12, ymm12, ymm11
vpshufd ymm14, ymm14, 245
vpblendd ymm14, ymm14, ymm12, 170
vpshufd ymm12, ymm10, 245
vpmuldq ymm12, ymm12, ymm0
vpmuldq ymm0, ymm10, ymm0
vpmulld ymm2, ymm2, ymm6
vpshufd ymm0, ymm0, 245
vpsubd ymm13, ymm3, ymm13
vpblendd ymm0, ymm0, ymm12, 170
vpmulld ymm14, ymm14, ymm15
vpmulld ymm5, ymm10, ymm5
vpmulld ymm0, ymm0, ymm15
vpsubd ymm10, ymm4, ymm1
vpaddd ymm4, ymm4, ymm1
vpshufd ymm1, ymm8, 245
vpmuldq ymm1, ymm1, ymm11
vpmuldq ymm11, ymm8, ymm11
vpmulld ymm8, ymm8, ymm6
vmovdqu ymm6, YMMWORD PTR [r9+192]
vpshufd ymm11, ymm11, 245
vpsubd ymm14, ymm2, ymm14
vpaddd ymm2, ymm7, ymm13
vpsubd ymm13, ymm7, ymm13
vmovdqu ymm7, YMMWORD PTR [r9+224]
vpsubd ymm0, ymm5, ymm0
vpblendd ymm11, ymm11, ymm1, 170
vpmulld ymm11, ymm11, ymm15
vmovdqu ymm1, YMMWORD PTR [r9+256]
vpsubd ymm5, ymm9, ymm14
vpaddd ymm9, ymm9, ymm14
vmovdqu ymm14, YMMWORD PTR [r9+288]
vpshufd ymm12, ymm6, 245
vpshufd ymm3, ymm2, 245
vpsubd ymm11, ymm8, ymm11
vpmuldq ymm3, ymm3, ymm6
vpmuldq ymm6, ymm2, ymm6
vpmulld ymm2, ymm2, ymm12
vpshufd ymm6, ymm6, 245
vpblendd ymm3, ymm6, ymm3, 170
vpaddd ymm6, ymm4, ymm0
vpsubd ymm4, ymm4, ymm0
vpshufd ymm0, ymm7, 245
vpmuldq ymm12, ymm13, ymm7
vpshufd ymm8, ymm13, 245
vpmuldq ymm8, ymm8, ymm7
vpshufd ymm12, ymm12, 245
vpmulld ymm0, ymm13, ymm0
vpblendd ymm8, ymm12, ymm8, 170
vpmulld ymm3, ymm3, ymm15
vpshufd ymm12, ymm9, 245
vpmuldq ymm12, ymm12, ymm1
vpshufd ymm13, ymm1, 245
vpmuldq ymm1, ymm9, ymm1
vpmulld ymm13, ymm9, ymm13
vpaddd ymm9, ymm10, ymm11
vpsubd ymm10, ymm10, ymm11
vpmulld ymm8, ymm8, ymm15
vpshufd ymm11, ymm5, 245
vpmuldq ymm11, ymm11, ymm14
vpshufd ymm7, ymm14, 245
vpshufd ymm1, ymm1, 245
vpmuldq ymm14, ymm5, ymm14
vpblendd ymm1, ymm1, ymm12, 170
vpmulld ymm5, ymm5, ymm7
vpmulld ymm1, ymm1, ymm15
vpsubd ymm3, ymm2, ymm3
vpshufd ymm14, ymm14, 245
vpblendd ymm14, ymm14, ymm11, 170
vpsubd ymm8, ymm0, ymm8
vpmulld ymm14, ymm14, ymm15
vpaddd ymm0, ymm6, ymm3
vpsubd ymm3, ymm6, ymm3
vpsubd ymm13, ymm13, ymm1
vpaddd ymm1, ymm4, ymm8
vpsubd ymm4, ymm4, ymm8
vpsubd ymm14, ymm5, ymm14
vpaddd ymm5, ymm9, ymm13
vpsubd ymm13, ymm9, ymm13
vmovdqu YMMWORD PTR [rdx+0], ymm0
vmovdqu YMMWORD PTR [rdx+128], ymm3
vmovdqu YMMWORD PTR [rdx+384], ymm4
vmovdqu YMMWORD PTR [rdx+512], ymm5
vmovdqu YMMWORD PTR [rdx+256], ymm1
vpaddd ymm1, ymm10, ymm14
vpsubd ymm14, ymm10, ymm14
vmovdqu YMMWORD PTR [rdx+640], ymm13
vmovdqu YMMWORD PTR [rdx+768], ymm1
vmovdqu YMMWORD PTR [rdx+896], ymm14
add rdx,32
sub rcx,1
jne f35i_a
mov rdx,rdi
lea r8,[r9+320]
mov ecx,8
vmovdqu ymm14,[r9+32]
vmovdqu ymm13,[r9+64]
f35i_b:
vmovdqu ymm0, YMMWORD PTR [rdx+96]
vmovdqu ymm1, YMMWORD PTR [r8+0]
vpshufd ymm2, ymm0, 245
vpmuldq ymm2, ymm2, ymm1
vpmuldq ymm3, ymm0, ymm1
vpshufd ymm3, ymm3, 245
vpblendd ymm3, ymm3, ymm2, 170
vpshufd ymm2, ymm1, 245
vpmulld ymm0, ymm0, ymm2
vpmulld ymm3, ymm3, ymm15
vmovdqu ymm4, YMMWORD PTR [rdx+32]
vmovdqu ymm5, YMMWORD PTR [rdx+64]
vmovdqu ymm6, YMMWORD PTR [r8+64]
vmovdqu ymm7, YMMWORD PTR [r8+32]
vpsubd ymm3, ymm0, ymm3
vpshufd ymm0, ymm5, 245
vpmuldq ymm0, ymm0, ymm1
vpmuldq ymm1, ymm5, ymm1
vpshufd ymm1, ymm1, 245
vpmulld ymm5, ymm5, ymm2
vpblendd ymm0, ymm1, ymm0, 170
vpsubd ymm1, ymm4, ymm3
vpaddd ymm4, ymm4, ymm3
vpmulld ymm0, ymm0, ymm15
vpshufd ymm3, ymm6, 245
vpshufd ymm2, ymm1, 245
vpmuldq ymm2, ymm2, ymm6
vpmuldq ymm6, ymm1, ymm6
vpshufd ymm8, ymm7, 245
vpmulld ymm3, ymm1, ymm3
vpshufd ymm1, ymm4, 245
vpmuldq ymm1, ymm1, ymm7
vpmuldq ymm7, ymm4, ymm7
vpshufd ymm6, ymm6, 245
vpmulld ymm4, ymm4, ymm8
vmovdqu ymm8, YMMWORD PTR [rdx+0]
vpblendd ymm6, ymm6, ymm2, 170
vpshufd ymm7, ymm7, 245
vpblendd ymm1, ymm7, ymm1, 170
vpmulld ymm1, ymm1, ymm15
vpmulld ymm6, ymm6, ymm15
vmovdqu ymm7, YMMWORD PTR [r8+224]
vmovdqu ymm2, YMMWORD PTR [r8+96]
vpsubd ymm5, ymm5, ymm0
vpsubd ymm6, ymm3, ymm6
vpsubd ymm1, ymm4, ymm1
vpsubd ymm4, ymm8, ymm5
vpaddd ymm5, ymm8, ymm5
vpshufd ymm8, ymm7, 245
vpshufd ymm3, ymm2, 245
vpaddd ymm0, ymm5, ymm1
vpsubd ymm5, ymm5, ymm1
vpaddd ymm1, ymm4, ymm6
vpsubd ymm4, ymm4, ymm6
vperm2i128 ymm6, ymm1, ymm4, 49
vperm2i128 ymm9, ymm0, ymm5, 49
vpshufd ymm10, ymm9, 245
vpmuldq ymm10, ymm10, ymm2
vpmuldq ymm2, ymm9, ymm2
vpmuldq ymm11, ymm6, ymm7
vpshufd ymm2, ymm2, 245
vpmulld ymm3, ymm9, ymm3
vpshufd ymm11, ymm11, 245
vpshufd ymm9, ymm6, 245
vpmuldq ymm7, ymm9, ymm7
vpblendd ymm11, ymm11, ymm7, 170
vpmulld ymm6, ymm6, ymm8
vpblendd ymm10, ymm2, ymm10, 170
vmovdqu ymm2, YMMWORD PTR [r8+128]
vmovdqu ymm8, YMMWORD PTR [r8+256]
vperm2i128 ymm4, ymm1, ymm4, 32
vpmulld ymm11, ymm11, ymm15
vperm2i128 ymm0, ymm0, ymm5, 32
vpmulld ymm10, ymm10, ymm15
vpsubd ymm6, ymm6, ymm11
vpsubd ymm3, ymm3, ymm10
vpshufd ymm10, ymm2, 245
vpshufd ymm11, ymm8, 245
vmovdqu ymm5, YMMWORD PTR [r8+320]
vmovdqu ymm1, YMMWORD PTR [r8+192]
vpsubd ymm7, ymm4, ymm6
vpaddd ymm6, ymm4, ymm6
vpaddd ymm4, ymm0, ymm3
vpsubd ymm3, ymm0, ymm3
vpunpckhqdq ymm0, ymm4, ymm3
vpunpckhqdq ymm9, ymm6, ymm7
vpshufd ymm12, ymm0, 245
vpmuldq ymm12, ymm12, ymm2
vpmuldq ymm2, ymm0, ymm2
vpmulld ymm0, ymm0, ymm10
vpshufd ymm2, ymm2, 245
vpblendd ymm2, ymm2, ymm12, 170
vpshufd ymm12, ymm9, 245
vpmuldq ymm12, ymm12, ymm8
vpmuldq ymm8, ymm9, ymm8
vpmulld ymm9, ymm9, ymm11
vpshufd ymm8, ymm8, 245
vmovdqu ymm11, YMMWORD PTR [r8+288]
vpblendd ymm12, ymm8, ymm12, 170
vpmulld ymm2, ymm2, ymm15
vpmulld ymm12, ymm12, ymm15
vmovdqu ymm8, YMMWORD PTR [r8+160]
vpshufd ymm10, ymm5, 245
vpunpcklqdq ymm6, ymm6, ymm7
vpshufd ymm7, ymm1, 245
vpunpcklqdq ymm3, ymm4, ymm3
vpsubd ymm0, ymm0, ymm2
vpsubd ymm9, ymm9, ymm12
vpaddd ymm12, ymm3, ymm0
vpsubd ymm3, ymm3, ymm0
vpaddd ymm0, ymm6, ymm9
vpsubd ymm6, ymm6, ymm9
vpsrldq ymm9, ymm12, 4
vpblendd ymm9, ymm9, ymm3, 170
vpmuldq ymm1, ymm9, ymm1
vpsrldq ymm2, ymm0, 4
vpblendd ymm2, ymm2, ymm6, 170
vpmuldq ymm5, ymm2, ymm5
vpshufd ymm4, ymm9, 245
vpmuldq ymm4, ymm4, ymm7
vpshufd ymm1, ymm1, 245
vpmulld ymm8, ymm9, ymm8
vpshufd ymm9, ymm2, 245
vpmuldq ymm9, ymm9, ymm10
vpblendd ymm4, ymm1, ymm4, 170
vpmulld ymm2, ymm2, ymm11
vpshufd ymm5, ymm5, 245
vpblendd ymm5, ymm5, ymm9, 170
vpmulld ymm5, ymm5, ymm15
vpmulld ymm4, ymm4, ymm15
vpslldq ymm6, ymm6, 4
vpslldq ymm3, ymm3, 4
vpblendd ymm3, ymm12, ymm3, 170
vpblendd ymm0, ymm0, ymm6, 170
vpsubd ymm8, ymm8, ymm4
vpsubd ymm2, ymm2, ymm5
vpsubd ymm5, ymm3, ymm8
vpaddd ymm5, ymm5, ymm14
vpaddd ymm8, ymm3, ymm8
vpaddd ymm8, ymm8, ymm14
vpsubd ymm3, ymm0, ymm2
vpaddd ymm2, ymm0, ymm2
vpaddd ymm2, ymm2, ymm14
vpaddd ymm3, ymm3, ymm14
vpsrld ymm0, ymm3, 23
vpand ymm3, ymm3, ymm13
vpmaddwd ymm0, ymm0, ymm15
vpsubd ymm3, ymm3, ymm0
vpsrld ymm0, ymm5, 23
vpand ymm5, ymm5, ymm13
vpmaddwd ymm0, ymm0, ymm15
vpsubd ymm5, ymm5, ymm0
vpsrld ymm0, ymm2, 23
vpmaddwd ymm0, ymm0, ymm15
vpand ymm2, ymm2, ymm13
vpsubd ymm0, ymm2, ymm0
vpsrld ymm2, ymm8, 23
vpand ymm8, ymm8, ymm13
vpmaddwd ymm2, ymm2, ymm15
vpsubd ymm2, ymm8, ymm2
vpsubd ymm8, ymm5, ymm15
vpminud ymm8, ymm5, ymm8
vpsubd ymm5, ymm2, ymm15
vpminud ymm5, ymm2, ymm5
vpsubd ymm2, ymm0, ymm15
vpminud ymm2, ymm0, ymm2
vpsubd ymm0, ymm3, ymm15
vpminud ymm3, ymm3, ymm0
vpunpckldq ymm0, ymm5, ymm8
vpunpckhdq ymm8, ymm5, ymm8
vpunpckhdq ymm5, ymm2, ymm3
vpunpckldq ymm2, ymm2, ymm3
vperm2i128 ymm3, ymm0, ymm8, 49
vperm2i128 ymm8, ymm0, ymm8, 32
vmovdqu YMMWORD PTR [rdx+0], ymm8
vmovdqu YMMWORD PTR [rdx+32], ymm3
vperm2i128 ymm3, ymm2, ymm5, 49
vperm2i128 ymm2, ymm2, ymm5, 32
vmovdqu YMMWORD PTR [rdx+64], ymm2
vmovdqu YMMWORD PTR [rdx+96], ymm3
add rdx,128
add r8,352
sub rcx,1
jne f35i_b
vzeroupper
ret
.globl f35z
.p2align 6
f35z:
lea r9,[rip+f35z_t]
vmovdqu ymm15,[r9]
mov rdx,rdi
mov ecx,4
f35z_a:
vmovdqu ymm0, YMMWORD PTR [rdx+896]
vmovdqu ymm1, YMMWORD PTR [r9+96]
vmovdqu ymm2, YMMWORD PTR [rdx+768]
vmovdqu ymm3, YMMWORD PTR [rdx+640]
vmovdqu ymm4, YMMWORD PTR [rdx+384]
vpshufd ymm5, ymm0, 245
vpmuldq ymm5, ymm5, ymm1
vpshufd ymm6, ymm1, 245
vpmuldq ymm7, ymm0, ymm1
vpshufd ymm7, ymm7, 245
vpmulld ymm0, ymm0, ymm6
vmovdqu ymm8, YMMWORD PTR [r9+128]
vpblendd ymm7, ymm7, ymm5, 170
vpmulld ymm7, ymm7, ymm15
vmovdqu ymm5, YMMWORD PTR [rdx+512]
vpsubd ymm7, ymm0, ymm7
vmovdqu ymm0, YMMWORD PTR [r9+160]
vmovdqu ymm9, YMMWORD PTR [rdx+256]
vpshufd ymm10, ymm3, 245
vmovdqu ymm11, YMMWORD PTR [rdx+128]
vpmuldq ymm10, ymm10, ymm1
vpmuldq ymm12, ymm3, ymm1
vpmulld ymm3, ymm3, ymm6
vpmuldq ymm13, ymm2, ymm1
vpshufd ymm12, ymm12, 245
vpblendd ymm10, ymm12, ymm10, 170
vpshufd ymm13, ymm13, 245
vpshufd ymm12, ymm2, 245
vpmuldq ymm12, ymm12, ymm1
vpmulld ymm2, ymm2, ymm6
vpblendd ymm12, ymm13, ymm12, 170
vpmulld ymm10, ymm10, ymm15
vpsubd ymm10, ymm3, ymm10
vpmulld ymm12, ymm12, ymm15
vpmulld ymm6, ymm5, ymm6
vpaddd ymm3, ymm4, ymm7
vpsubd ymm4, ymm4, ymm7
vpmuldq ymm7, ymm3, ymm8
vpsubd ymm12, ymm2, ymm12
vpshufd ymm7, ymm7, 245
vpshufd ymm2, ymm8, 245
vpshufd ymm13, ymm5, 245
vpmuldq ymm13, ymm13, ymm1
vpshufd ymm14, ymm3, 245
vpmuldq ymm14, ymm14, ymm8
vpmuldq ymm5, ymm5, ymm1
vpblendd ymm14, ymm7, ymm14, 170
vpmulld ymm3, ymm3, ymm2
vpshufd ymm5, ymm5, 245
vpblendd ymm5, ymm5, ymm13, 170
vpmulld ymm14, ymm14, ymm15
vpsubd ymm14, ymm3, ymm14
vpshufd ymm3, ymm4, 245
vpmuldq ymm3, ymm3, ymm0
vmovdqu ymm13, YMMWORD PTR [rdx+0]
vpmuldq ymm7, ymm4, ymm0
vpshufd ymm7, ymm7, 245
vpblendd ymm7, ymm7, ymm3, 170
vpsubd ymm3, ymm9, ymm12
vpaddd ymm9, ymm9, ymm12
vpmulld ymm5, ymm5, ymm15
vpsubd ymm5, ymm6, ymm5
vpaddd ymm6, ymm11, ymm10
vpmulld ymm7, ymm7, ymm15
vpsubd ymm11, ymm11, ymm10
vpshufd ymm10, ymm0, 245
vpmulld ymm4, ymm4, ymm10
vmovdqu ymm12, YMMWORD PTR [r9+224]
vpsubd ymm7, ymm4, ymm7
vmovdqu ymm4, YMMWORD PTR [r9+192]
vpshufd ymm1, ymm9, 245
vpmuldq ymm1, ymm1, ymm8
vpmuldq ymm8, ymm9, ymm8
vpmulld ymm10, ymm3, ymm10
vpshufd ymm8, ymm8, 245
vpmulld ymm2, ymm9, ymm2
vmovdqu ymm9, YMMWORD PTR [r9+256]
vpblendd ymm8, ymm8, ymm1, 170
vpmulld ymm8, ymm8, ymm15
vmovdqu ymm1, YMMWORD PTR [r9+288]
vpsubd ymm8, ymm2, ymm8
vpmuldq ymm2, ymm3, ymm0
vpshufd ymm3, ymm3, 245
vpmuldq ymm0, ymm3, ymm0
vpshufd ymm2, ymm2, 245
vpblendd ymm2, ymm2, ymm0, 170
vpmulld ymm2, ymm2, ymm15
vpaddd ymm0, ymm6, ymm14
vpsubd ymm14, ymm6, ymm14
vpsubd ymm2, ymm10, ymm2
vpsubd ymm10, ymm11, ymm7
vpaddd ymm11, ymm11, ymm7
vpsubd ymm7, ymm13, ymm5
vpaddd ymm13, ymm13, ymm5
vpmuldq ymm5, ymm0, ymm4
vpshufd ymm5, ymm5, 245
vpshufd ymm6, ymm0, 245
vpmuldq ymm6, ymm6, ymm4
vpblendd ymm6, ymm5, ymm6, 170
vpshufd ymm5, ymm14, 245
vpmuldq ymm5, ymm5, ymm12
vpshufd ymm4, ymm4, 245
vpmulld ymm0, ymm0, ymm4
vpmuldq ymm4, ymm14, ymm12
vpshufd ymm12, ymm12, 245
vpmulld ymm6, ymm6, ymm15
vpshufd ymm4, ymm4, 245
vpblendd ymm5, ymm4, ymm5, 170
vpmulld ymm12, ymm14, ymm12
vpmulld ymm5, ymm5, ymm15
vpsubd ymm6, ymm0, ymm6
vpmuldq ymm0, ymm10, ymm1
vpmuldq ymm14, ymm11, ymm9
vpshufd ymm0, ymm0, 245
vpshufd ymm4, ymm10, 245
vpshufd ymm3, ymm11, 245
vpmuldq ymm3, ymm3, ymm9
vpmuldq ymm4, ymm4, ymm1
vpshufd ymm14, ymm14, 245
vpshufd ymm9, ymm9, 245
vpmulld ymm9, ymm11, ymm9
vpblendd ymm14, ymm14, ymm3, 170
vpshufd ymm1, ymm1, 245
vpblendd ymm0, ymm0, ymm4, 170
vpmulld ymm10, ymm10, ymm1
vpaddd ymm1, ymm13, ymm8
vpsubd ymm13, ymm13, ymm8
vpmulld ymm14, ymm14, ymm15
vpsubd ymm5, ymm12, ymm5
vpsubd ymm9, ymm9, ymm14
vpmulld ymm0, ymm0, ymm15
vpaddd ymm14, ymm7, ymm2
vpsubd ymm7, ymm7, ymm2
vpsubd ymm0, ymm10, ymm0
vpsubd ymm10, ymm1, ymm6
vpaddd ymm6, ymm1, ymm6
vmovdqu YMMWORD PTR [rdx+0], ymm6
vpaddd ymm6, ymm13, ymm5
vmovdqu YMMWORD PTR [rdx+128], ymm10
vpsubd ymm13, ymm13, ymm5
vmovdqu YMMWORD PTR [rdx+384], ymm13
vmovdqu YMMWORD PTR [rdx+256], ymm6
vpaddd ymm6, ymm7, ymm0
vpsubd ymm0, ymm7, ymm0
vmovdqu YMMWORD PTR [rdx+768], ymm6
vpaddd ymm6, ymm14, ymm9
vpsubd ymm9, ymm14, ymm9
vmovdqu YMMWORD PTR [rdx+640], ymm9
vmovdqu YMMWORD PTR [rdx+512], ymm6
vmovdqu YMMWORD PTR [rdx+896], ymm0
add rdx,32
sub rcx,1
jne f35z_a
mov rdx,rdi
lea r8,[r9+320]
mov ecx,8
vmovdqu ymm14,[r9+32]
vmovdqu ymm13,[r9+64]
f35z_b:
vmovdqu ymm0, YMMWORD PTR [rdx+96]
vmovdqu ymm1, YMMWORD PTR [r8+0]
vmovdqu ymm2, YMMWORD PTR [rdx+32]
vmovdqu ymm3, YMMWORD PTR [rdx+64]
vpshufd ymm4, ymm0, 245
vpmuldq ymm4, ymm4, ymm1
vpmuldq ymm5, ymm0, ymm1
vpshufd ymm5, ymm5, 245
vpblendd ymm5, ymm5, ymm4, 170
vpmulld ymm5, ymm5, ymm15
vmovdqu ymm4, YMMWORD PTR [r8+32]
vmovdqu ymm6, YMMWORD PTR [r8+64]
vpshufd ymm7, ymm1, 245
vpmulld ymm0, ymm0, ymm7
vpsubd ymm5, ymm0, ymm5
vpmulld ymm7, ymm3, ymm7
vpmuldq ymm0, ymm3, ymm1
vpshufd ymm3, ymm3, 245
vpmuldq ymm1, ymm3, ymm1
vpshufd ymm0, ymm0, 245
vpblendd ymm1, ymm0, ymm1, 170
vmovdqu ymm0, YMMWORD PTR [rdx+0]
vpmulld ymm1, ymm1, ymm15
vpsubd ymm7, ymm7, ymm1
vpaddd ymm1, ymm2, ymm5
vpsubd ymm2, ymm2, ymm5
vpmuldq ymm5, ymm1, ymm4
vpshufd ymm5, ymm5, 245
vpshufd ymm3, ymm2, 245
vpmuldq ymm3, ymm3, ymm6
vpshufd ymm8, ymm1, 245
vpmuldq ymm8, ymm8, ymm4
vpshufd ymm4, ymm4, 245
vpblendd ymm8, ymm5, ymm8, 170
vpmulld ymm1, ymm1, ymm4
vpmuldq ymm4, ymm2, ymm6
vpshufd ymm6, ymm6, 245
vpmulld ymm6, ymm2, ymm6
vpshufd ymm4, ymm4, 245
vpblendd ymm4, ymm4, ymm3, 170
vpmulld ymm4, ymm4, ymm15
vpmulld ymm8, ymm8, ymm15
vpsubd ymm4, ymm6, ymm4
vpsubd ymm8, ymm1, ymm8
vmovdqu ymm1, YMMWORD PTR [r8+96]
vpaddd ymm6, ymm0, ymm7
vpsubd ymm7, ymm0, ymm7
vmovdqu ymm0, YMMWORD PTR [r8+224]
vpaddd ymm3, ymm6, ymm8
vpsubd ymm6, ymm6, ymm8
vpaddd ymm8, ymm7, ymm4
vpsubd ymm7, ymm7, ymm4
vperm2i128 ymm4, ymm3, ymm6, 49
vperm2i128 ymm3, ymm3, ymm6, 32
vmovdqu ymm6, YMMWORD PTR [r8+128]
vpshufd ymm2, ymm4, 245
vpmuldq ymm2, ymm2, ymm1
vperm2i128 ymm5, ymm8, ymm7, 49
vpshufd ymm9, ymm1, 245
vpmuldq ymm1, ymm4, ymm1
vperm2i128 ymm7, ymm8, ymm7, 32
vpshufd ymm1, ymm1, 245
vpblendd ymm2, ymm1, ymm2, 170
vpmulld ymm9, ymm4, ymm9
vpmulld ymm2, ymm2, ymm15
vpmuldq ymm4, ymm5, ymm0
vmovdqu ymm1, YMMWORD PTR [r8+256]
vpshufd ymm4, ymm4, 245
vpsubd ymm9, ymm9, ymm2
vpshufd ymm2, ymm5, 245
vpmuldq ymm2, ymm2, ymm0
vpshufd ymm0, ymm0, 245
vpmulld ymm5, ymm5, ymm0
vpblendd ymm4, ymm4, ymm2, 170
vpmulld ymm4, ymm4, ymm15
vpsubd ymm5, ymm5, ymm4
vpshufd ymm4, ymm6, 245
vpaddd ymm2, ymm3, ymm9
vpsubd ymm9, ymm3, ymm9
vmovdqu ymm3, YMMWORD PTR [r8+192]
vpunpckhqdq ymm0, ymm2, ymm9
vpmulld ymm4, ymm0, ymm4
vpmuldq ymm8, ymm0, ymm6
vpshufd ymm0, ymm0, 245
vpmuldq ymm0, ymm0, ymm6
vpunpcklqdq ymm9, ymm2, ymm9
vpaddd ymm2, ymm7, ymm5
vpsubd ymm5, ymm7, ymm5
vpshufd ymm8, ymm8, 245
vpshufd ymm7, ymm1, 245
vpunpckhqdq ymm6, ymm2, ymm5
vpblendd ymm8, ymm8, ymm0, 170
vpmulld ymm8, ymm8, ymm15
vpunpcklqdq ymm2, ymm2, ymm5
vpsubd ymm4, ymm4, ymm8
vpshufd ymm8, ymm6, 245
vpmuldq ymm8, ymm8, ymm1
vpmuldq ymm1, ymm6, ymm1
vpmulld ymm6, ymm6, ymm7
vmovdqu ymm7, YMMWORD PTR [r8+320]
vpshufd ymm1, ymm1, 245
vpblendd ymm8, ymm1, ymm8, 170
vmovdqu ymm1, YMMWORD PTR [r8+160]
vpmulld ymm8, ymm8, ymm15
vpshufd ymm5, ymm3, 245
vpsubd ymm6, ymm6, ymm8
vmovdqu ymm8, YMMWORD PTR [r8+288]
vpaddd ymm0, ymm9, ymm4
vpsubd ymm9, ymm9, ymm4
vpshufd ymm4, ymm7, 245
vpsrldq ymm10, ymm0, 4
vpblendd ymm10, ymm10, ymm9, 170
vpmuldq ymm3, ymm10, ymm3
vpslldq ymm9, ymm9, 4
vpmulld ymm1, ymm10, ymm1
vpshufd ymm10, ymm10, 245
vpaddd ymm11, ymm2, ymm6
vpblendd ymm9, ymm0, ymm9, 170
vpsubd ymm2, ymm2, ymm6
vpshufd ymm3, ymm3, 245
vpmuldq ymm10, ymm10, ymm5
vpblendd ymm10, ymm3, ymm10, 170
vpsrldq ymm3, ymm11, 4
vpblendd ymm3, ymm3, ymm2, 170
vpmuldq ymm7, ymm3, ymm7
vpshufd ymm7, ymm7, 245
vpshufd ymm5, ymm3, 245
vpmuldq ymm5, ymm5, ymm4
vpblendd ymm7, ymm7, ymm5, 170
vpmulld ymm10, ymm10, ymm15
vpslldq ymm2, ymm2, 4
vpmulld ymm3, ymm3, ymm8
vpsubd ymm1, ymm1, ymm10
vpmulld ymm7, ymm7, ymm15
vpblendd ymm11, ymm11, ymm2, 170
vpsubd ymm3, ymm3, ymm7
vpsubd ymm7, ymm9, ymm1
vpaddd ymm7, ymm7, ymm14
vpaddd ymm1, ymm9, ymm1
vpaddd ymm1, ymm1, ymm14
vpsrld ymm9, ymm1, 23
vpmaddwd ymm9, ymm9, ymm15
vpand ymm1, ymm1, ymm13
vpsubd ymm9, ymm1, ymm9
vpsrld ymm1, ymm7, 23
vpand ymm7, ymm7, ymm13
vpmaddwd ymm1, ymm1, ymm15
vpsubd ymm7, ymm7, ymm1
vpsubd ymm1, ymm11, ymm3
vpaddd ymm3, ymm11, ymm3
vpaddd ymm1, ymm1, ymm14
vpaddd ymm3, ymm3, ymm14
vpsrld ymm11, ymm3, 23
vpmaddwd ymm11, ymm11, ymm15
vpand ymm3, ymm3, ymm13
vpsrld ymm2, ymm1, 23
vpsubd ymm11, ymm3, ymm11
vpmaddwd ymm2, ymm2, ymm15
vpand ymm1, ymm1, ymm13
vpsubd ymm1, ymm1, ymm2
vpsubd ymm2, ymm7, ymm15
vpminud ymm2, ymm7, ymm2
vpsubd ymm7, ymm9, ymm15
vpminud ymm7, ymm9, ymm7
vpsubd ymm9, ymm11, ymm15
vpminud ymm9, ymm11, ymm9
vpunpckhdq ymm11, ymm7, ymm2
vpunpckldq ymm2, ymm7, ymm2
vperm2i128 ymm7, ymm2, ymm11, 49
vperm2i128 ymm11, ymm2, ymm11, 32
vmovdqu YMMWORD PTR [rdx+0], ymm11
vmovdqu YMMWORD PTR [rdx+32], ymm7
vpsubd ymm7, ymm1, ymm15
vpminud ymm1, ymm1, ymm7
vpunpckldq ymm7, ymm9, ymm1
vpunpckhdq ymm9, ymm9, ymm1
vperm2i128 ymm1, ymm7, ymm9, 32
vperm2i128 ymm7, ymm7, ymm9, 49
vmovdqu YMMWORD PTR [rdx+64], ymm1
vmovdqu YMMWORD PTR [rdx+96], ymm7
add rdx,128
add r8,352
sub rcx,1
jne f35z_b
vzeroupper
ret
.globl f35iu
.p2align 6
f35iu:
lea r9,[rip+f35iu_t]
vmovdqu ymm15,[r9]
mov rdx,rdi
mov ecx,4
f35iu_a:
vmovdqu ymm0, YMMWORD PTR [rdx+896]
vmovdqu ymm1, YMMWORD PTR [r9+96]
vmovdqu ymm2, YMMWORD PTR [rdx+384]
vpshufd ymm3, ymm1, 245
vmovdqu ymm4, YMMWORD PTR [rdx+768]
vmovdqu ymm5, YMMWORD PTR [rdx+640]
vpshufd ymm6, ymm0, 245
vpmuldq ymm6, ymm6, ymm1
vpmuldq ymm7, ymm0, ymm1
vpmulld ymm0, ymm0, ymm3
vpshufd ymm7, ymm7, 245
vpblendd ymm7, ymm7, ymm6, 170
vpmulld ymm7, ymm7, ymm15
vpshufd ymm6, ymm5, 245
vpmuldq ymm6, ymm6, ymm1
vpmuldq ymm8, ymm5, ymm1
vmovdqu ymm9, YMMWORD PTR [rdx+128]
vpmulld ymm5, ymm5, ymm3
vpshufd ymm8, ymm8, 245
vmovdqu ymm10, YMMWORD PTR [rdx+256]
vpmuldq ymm11, ymm4, ymm1
vpblendd ymm6, ymm8, ymm6, 170
vmovdqu ymm8, YMMWORD PTR [rdx+512]
vpshufd ymm12, ymm4, 245
vpmuldq ymm12, ymm12, ymm1
vpsubd ymm7, ymm0, ymm7
vmovdqu ymm0, YMMWORD PTR [r9+128]
vpmulld ymm4, ymm4, ymm3
vpmulld ymm6, ymm6, ymm15
vpshufd ymm11, ymm11, 245
vpblendd ymm12, ymm11, ymm12, 170
vpmulld ymm12, ymm12, ymm15
vmovdqu ymm11, YMMWORD PTR [r9+160]
vpshufd ymm13, ymm8, 245
vpmuldq ymm13, ymm13, ymm1
vpmuldq ymm1, ymm8, ymm1
vpshufd ymm1, ymm1, 245
vpblendd ymm1, ymm1, ymm13, 170
vpmulld ymm8, ymm8, ymm3
vpaddd ymm3, ymm2, ymm7
vpsubd ymm2, ymm2, ymm7
vpsubd ymm6, ymm5, ymm6
vpmulld ymm1, ymm1, ymm15
vpshufd ymm5, ymm0, 245
vpsubd ymm12, ymm4, ymm12
vmovdqu ymm4, YMMWORD PTR [rdx+0]
vpmuldq ymm7, ymm3, ymm0
vpshufd ymm13, ymm3, 245
vpmuldq ymm13, ymm13, ymm0
vpmulld ymm3, ymm3, ymm5
vpshufd ymm7, ymm7, 245
vpblendd ymm13, ymm7, ymm13, 170
vpaddd ymm7, ymm9, ymm6
vpsubd ymm9, ymm9, ymm6
vpmulld ymm13, ymm13, ymm15
vpshufd ymm6, ymm11, 245
vpsubd ymm1, ymm8, ymm1
vpsubd ymm8, ymm10, ymm12
vpaddd ymm10, ymm10, ymm12
vpshufd ymm12, ymm2, 245
vpmuldq ymm14, ymm2, ymm11
vpmuldq ymm12, ymm12, ymm11
vpshufd ymm14, ymm14, 245
vpblendd ymm14, ymm14, ymm12, 170
vpshufd ymm12, ymm10, 245
vpmuldq ymm12, ymm12, ymm0
vpmuldq ymm0, ymm10, ymm0
vpmulld ymm2, ymm2, ymm6
vpshufd ymm0, ymm0, 245
vpsubd ymm13, ymm3, ymm13
vpblendd ymm0, ymm0, ymm12, 170
vpmulld ymm14, ymm14, ymm15
vpmulld ymm5, ymm10, ymm5
vpmulld ymm0, ymm0, ymm15
vpsubd ymm10, ymm4, ymm1
vpaddd ymm4, ymm4, ymm1
vpshufd ymm1, ymm8, 245
vpmuldq ymm1, ymm1, ymm11
vpmuldq ymm11, ymm8, ymm11
vpmulld ymm8, ymm8, ymm6
vmovdqu ymm6, YMMWORD PTR [r9+192]
vpshufd ymm11, ymm11, 245
vpsubd ymm14, ymm2, ymm14
vpaddd ymm2, ymm7, ymm13
vpsubd ymm13, ymm7, ymm13
vmovdqu ymm7, YMMWORD PTR [r9+224]
vpsubd ymm0, ymm5, ymm0
vpblendd ymm11, ymm11, ymm1, 170
vpmulld ymm11, ymm11, ymm15
vmovdqu ymm1, YMMWORD PTR [r9+256]
vpsubd ymm5, ymm9, ymm14
vpaddd ymm9, ymm9, ymm14
vmovdqu ymm14, YMMWORD PTR [r9+288]
vpshufd ymm12, ymm6, 245
vpshufd ymm3, ymm2, 245
vpsubd ymm11, ymm8, ymm11
vpmuldq ymm3, ymm3, ymm6
vpmuldq ymm6, ymm2, ymm6
vpmulld ymm2, ymm2, ymm12
vpshufd ymm6, ymm6, 245
vpblendd ymm3, ymm6, ymm3, 170
vpaddd ymm6, ymm4, ymm0
vpsubd ymm4, ymm4, ymm0
vpshufd ymm0, ymm7, 245
vpmuldq ymm12, ymm13, ymm7
vpshufd ymm8, ymm13, 245
vpmuldq ymm8, ymm8, ymm7
vpshufd ymm12, ymm12, 245
vpmulld ymm0, ymm13, ymm0
vpblendd ymm8, ymm12, ymm8, 170
vpmulld ymm3, ymm3, ymm15
vpshufd ymm12, ymm9, 245
vpmuldq ymm12, ymm12, ymm1
vpshufd ymm13, ymm1, 245
vpmuldq ymm1, ymm9, ymm1
vpmulld ymm13, ymm9, ymm13
vpaddd ymm9, ymm10, ymm11
vpsubd ymm10, ymm10, ymm11
vpmulld ymm8, ymm8, ymm15
vpshufd ymm11, ymm5, 245
vpmuldq ymm11, ymm11, ymm14
vpshufd ymm7, ymm14, 245
vpshufd ymm1, ymm1, 245
vpmuldq ymm14, ymm5, ymm14
vpblendd ymm1, ymm1, ymm12, 170
vpmulld ymm5, ymm5, ymm7
vpmulld ymm1, ymm1, ymm15
vpsubd ymm3, ymm2, ymm3
vpshufd ymm14, ymm14, 245
vpblendd ymm14, ymm14, ymm11, 170
vpsubd ymm8, ymm0, ymm8
vpmulld ymm14, ymm14, ymm15
vpaddd ymm0, ymm6, ymm3
vpsubd ymm3, ymm6, ymm3
vpsubd ymm13, ymm13, ymm1
vpaddd ymm1, ymm4, ymm8
vpsubd ymm4, ymm4, ymm8
vpsubd ymm14, ymm5, ymm14
vpaddd ymm5, ymm9, ymm13
vpsubd ymm13, ymm9, ymm13
vmovdqu YMMWORD PTR [rdx+0], ymm0
vmovdqu YMMWORD PTR [rdx+128], ymm3
vmovdqu YMMWORD PTR [rdx+384], ymm4
vmovdqu YMMWORD PTR [rdx+512], ymm5
vmovdqu YMMWORD PTR [rdx+256], ymm1
vpaddd ymm1, ymm10, ymm14
vpsubd ymm14, ymm10, ymm14
vmovdqu YMMWORD PTR [rdx+640], ymm13
vmovdqu YMMWORD PTR [rdx+768], ymm1
vmovdqu YMMWORD PTR [rdx+896], ymm14
add rdx,32
sub rcx,1
jne f35iu_a
mov rdx,rdi
lea r8,[r9+320]
mov ecx,8
f35iu_b:
vmovdqu ymm0, YMMWORD PTR [rdx+96]
vmovdqu ymm1, YMMWORD PTR [r8+0]
vpshufd ymm2, ymm0, 245
vpmuldq ymm2, ymm2, ymm1
vpmuldq ymm3, ymm0, ymm1
vmovdqu ymm4, YMMWORD PTR [rdx+32]
vmovdqu ymm5, YMMWORD PTR [rdx+64]
vpshufd ymm6, ymm1, 245
vpmulld ymm0, ymm0, ymm6
vpshufd ymm3, ymm3, 245
vpblendd ymm3, ymm3, ymm2, 170
vmovdqu ymm2, YMMWORD PTR [r8+64]
vmovdqu ymm7, YMMWORD PTR [r8+32]
vpmulld ymm3, ymm3, ymm15
vpmuldq ymm8, ymm5, ymm1
vpshufd ymm9, ymm5, 245
vpmuldq ymm1, ymm9, ymm1
vpmulld ymm5, ymm5, ymm6
vpshufd ymm8, ymm8, 245
vpblendd ymm1, ymm8, ymm1, 170
vpsubd ymm3, ymm0, ymm3
vmovdqu ymm0, YMMWORD PTR [rdx+0]
vpshufd ymm8, ymm7, 245
vpmulld ymm1, ymm1, ymm15
vpshufd ymm6, ymm2, 245
vmovdqu ymm9, YMMWORD PTR [r8+224]
vmovdqu ymm10, YMMWORD PTR [r8+96]
vpsubd ymm11, ymm4, ymm3
vpaddd ymm4, ymm4, ymm3
vpshufd ymm3, ymm4, 245
vpmuldq ymm3, ymm3, ymm7
vpmuldq ymm7, ymm4, ymm7
vpmulld ymm4, ymm4, ymm8
vpmuldq ymm8, ymm11, ymm2
vpshufd ymm12, ymm11, 245
vpmuldq ymm12, ymm12, ymm2
vpmulld ymm6, ymm11, ymm6
vpshufd ymm8, ymm8, 245
vpsubd ymm5, ymm5, ymm1
vpshufd ymm7, ymm7, 245
vpblendd ymm8, ymm8, ymm12, 170
vpblendd ymm3, ymm7, ymm3, 170
vpmulld ymm3, ymm3, ymm15
vpmulld ymm8, ymm8, ymm15
vpshufd ymm7, ymm10, 245
vpshufd ymm12, ymm9, 245
vpsubd ymm1, ymm0, ymm5
vpaddd ymm5, ymm0, ymm5
vmovdqu ymm0, YMMWORD PTR [r8+256]
vmovdqu ymm11, YMMWORD PTR [r8+128]
vpsubd ymm8, ymm6, ymm8
vpsubd ymm3, ymm4, ymm3
vpsubd ymm4, ymm5, ymm3
vpaddd ymm5, ymm5, ymm3
vpaddd ymm3, ymm1, ymm8
vpsubd ymm1, ymm1, ymm8
vperm2i128 ymm8, ymm5, ymm4, 49
vperm2i128 ymm6, ymm3, ymm1, 49
vpshufd ymm2, ymm11, 245
vpshufd ymm13, ymm0, 245
vpshufd ymm14, ymm8, 245
vpmuldq ymm14, ymm14, ymm10
vpmuldq ymm10, ymm8, ymm10
vpmulld ymm7, ymm8, ymm7
vpmuldq ymm8, ymm6, ymm9
vpmulld ymm12, ymm6, ymm12
vpshufd ymm6, ymm6, 245
vpmuldq ymm9, ymm6, ymm9
vperm2i128 ymm1, ymm3, ymm1, 32
vperm2i128 ymm5, ymm5, ymm4, 32
vmovdqu ymm4, YMMWORD PTR [r8+320]
vpshufd ymm10, ymm10, 245
vpshufd ymm8, ymm8, 245
vpblendd ymm8, ymm8, ymm9, 170
vpblendd ymm14, ymm10, ymm14, 170
vpmulld ymm8, ymm8, ymm15
vmovdqu ymm10, YMMWORD PTR [r8+192]
vpmulld ymm14, ymm14, ymm15
vmovdqu ymm9, YMMWORD PTR [r8+160]
vmovdqu ymm3, YMMWORD PTR [r8+288]
vpshufd ymm6, ymm4, 245
vpsubd ymm7, ymm7, ymm14
vpshufd ymm14, ymm10, 245
vpsubd ymm12, ymm12, ymm8
vpsubd ymm8, ymm1, ymm12
vpaddd ymm12, ymm1, ymm12
vpaddd ymm1, ymm5, ymm7
vpsubd ymm7, ymm5, ymm7
vpunpckhqdq ymm5, ymm12, ymm8
vpmulld ymm13, ymm5, ymm13
vpunpcklqdq ymm12, ymm12, ymm8
vpunpckhqdq ymm8, ymm1, ymm7
vpmulld ymm2, ymm8, ymm2
vpunpcklqdq ymm7, ymm1, ymm7
vpshufd ymm1, ymm5, 245
vpmuldq ymm5, ymm5, ymm0
vpmuldq ymm0, ymm1, ymm0
vpmuldq ymm1, ymm8, ymm11
vpshufd ymm8, ymm8, 245
vpmuldq ymm8, ymm8, ymm11
vpshufd ymm1, ymm1, 245
vpblendd ymm1, ymm1, ymm8, 170
vpshufd ymm5, ymm5, 245
vpblendd ymm5, ymm5, ymm0, 170
vpmulld ymm5, ymm5, ymm15
vpmulld ymm1, ymm1, ymm15
vpsubd ymm13, ymm13, ymm5
vpsubd ymm2, ymm2, ymm1
vpaddd ymm1, ymm12, ymm13
vpsubd ymm13, ymm12, ymm13
vpsubd ymm12, ymm7, ymm2
vpaddd ymm7, ymm7, ymm2
vpsrldq ymm2, ymm7, 4
vpblendd ymm2, ymm2, ymm12, 170
vpsrldq ymm5, ymm1, 4
vpblendd ymm5, ymm5, ymm13, 170
vpmuldq ymm10, ymm2, ymm10
vpmuldq ymm4, ymm5, ymm4
vpmulld ymm9, ymm2, ymm9
vpshufd ymm2, ymm2, 245
vpmuldq ymm2, ymm2, ymm14
vpshufd ymm14, ymm5, 245
vpmuldq ymm6, ymm14, ymm6
vpshufd ymm4, ymm4, 245
vpmulld ymm5, ymm5, ymm3
vpshufd ymm10, ymm10, 245
vpblendd ymm2, ymm10, ymm2, 170
vpblendd ymm6, ymm4, ymm6, 170
vpslldq ymm13, ymm13, 4
vpblendd ymm13, ymm1, ymm13, 170
vpmulld ymm2, ymm2, ymm15
vpslldq ymm12, ymm12, 4
vpmulld ymm6, ymm6, ymm15
vpblendd ymm12, ymm7, ymm12, 170
vpsubd ymm5, ymm5, ymm6
vpsubd ymm9, ymm9, ymm2
vpaddd ymm2, ymm12, ymm9
vpsubd ymm9, ymm12, ymm9
vpsubd ymm12, ymm13, ymm5
vpaddd ymm13, ymm13, ymm5
vpunpckldq ymm5, ymm13, ymm12
vpunpckhdq ymm12, ymm13, ymm12
vpunpckldq ymm13, ymm2, ymm9
vpunpckhdq ymm2, ymm2, ymm9
vperm2i128 ymm9, ymm5, ymm12, 32
vperm2i128 ymm5, ymm5, ymm12, 49
vmovdqu YMMWORD PTR [rdx+64], ymm9
vperm2i128 ymm9, ymm13, ymm2, 32
vperm2i128 ymm13, ymm13, ymm2, 49
vmovdqu YMMWORD PTR [rdx+0], ymm9
vmovdqu YMMWORD PTR [rdx+96], ymm5
vmovdqu YMMWORD PTR [rdx+32], ymm13
add rdx,128
add r8,352
sub rcx,1
jne f35iu_b
vzeroupper
ret
.globl f35zu
.p2align 6
f35zu:
lea r9,[rip+f35zu_t]
vmovdqu ymm15,[r9]
mov rdx,rdi
mov ecx,4
f35zu_a:
vmovdqu ymm0, YMMWORD PTR [rdx+896]
vmovdqu ymm1, YMMWORD PTR [r9+96]
vmovdqu ymm2, YMMWORD PTR [rdx+768]
vmovdqu ymm3, YMMWORD PTR [rdx+640]
vmovdqu ymm4, YMMWORD PTR [rdx+384]
vpshufd ymm5, ymm0, 245
vpmuldq ymm5, ymm5, ymm1
vpshufd ymm6, ymm1, 245
vpmuldq ymm7, ymm0, ymm1
vpshufd ymm7, ymm7, 245
vpmulld ymm0, ymm0, ymm6
vmovdqu ymm8, YMMWORD PTR [r9+128]
vpblendd ymm7, ymm7, ymm5, 170
vpmulld ymm7, ymm7, ymm15
vmovdqu ymm5, YMMWORD PTR [rdx+512]
vpsubd ymm7, ymm0, ymm7
vmovdqu ymm0, YMMWORD PTR [r9+160]
vmovdqu ymm9, YMMWORD PTR [rdx+256]
vpshufd ymm10, ymm3, 245
vmovdqu ymm11, YMMWORD PTR [rdx+128]
vpmuldq ymm10, ymm10, ymm1
vpmuldq ymm12, ymm3, ymm1
vpmulld ymm3, ymm3, ymm6
vpmuldq ymm13, ymm2, ymm1
vpshufd ymm12, ymm12, 245
vpblendd ymm10, ymm12, ymm10, 170
vpshufd ymm13, ymm13, 245
vpshufd ymm12, ymm2, 245
vpmuldq ymm12, ymm12, ymm1
vpmulld ymm2, ymm2, ymm6
vpblendd ymm12, ymm13, ymm12, 170
vpmulld ymm10, ymm10, ymm15
vpsubd ymm10, ymm3, ymm10
vpmulld ymm12, ymm12, ymm15
vpmulld ymm6, ymm5, ymm6
vpaddd ymm3, ymm4, ymm7
vpsubd ymm4, ymm4, ymm7
vpmuldq ymm7, ymm3, ymm8
vpsubd ymm12, ymm2, ymm12
vpshufd ymm7, ymm7, 245
vpshufd ymm2, ymm8, 245
vpshufd ymm13, ymm5, 245
vpmuldq ymm13, ymm13, ymm1
vpshufd ymm14, ymm3, 245
vpmuldq ymm14, ymm14, ymm8
vpmuldq ymm5, ymm5, ymm1
vpblendd ymm14, ymm7, ymm14, 170
vpmulld ymm3, ymm3, ymm2
vpshufd ymm5, ymm5, 245
vpblendd ymm5, ymm5, ymm13, 170
vpmulld ymm14, ymm14, ymm15
vpsubd ymm14, ymm3, ymm14
vpshufd ymm3, ymm4, 245
vpmuldq ymm3, ymm3, ymm0
vmovdqu ymm13, YMMWORD PTR [rdx+0]
vpmuldq ymm7, ymm4, ymm0
vpshufd ymm7, ymm7, 245
vpblendd ymm7, ymm7, ymm3, 170
vpsubd ymm3, ymm9, ymm12
vpaddd ymm9, ymm9, ymm12
vpmulld ymm5, ymm5, ymm15
vpsubd ymm5, ymm6, ymm5
vpaddd ymm6, ymm11, ymm10
vpmulld ymm7, ymm7, ymm15
vpsubd ymm11, ymm11, ymm10
vpshufd ymm10, ymm0, 245
vpmulld ymm4, ymm4, ymm10
vmovdqu ymm12, YMMWORD PTR [r9+224]
vpsubd ymm7, ymm4, ymm7
vmovdqu ymm4, YMMWORD PTR [r9+192]
vpshufd ymm1, ymm9, 245
vpmuldq ymm1, ymm1, ymm8
vpmuldq ymm8, ymm9, ymm8
vpmulld ymm10, ymm3, ymm10
vpshufd ymm8, ymm8, 245
vpmulld ymm2, ymm9, ymm2
vmovdqu ymm9, YMMWORD PTR [r9+256]
vpblendd ymm8, ymm8, ymm1, 170
vpmulld ymm8, ymm8, ymm15
vmovdqu ymm1, YMMWORD PTR [r9+288]
vpsubd ymm8, ymm2, ymm8
vpmuldq ymm2, ymm3, ymm0
vpshufd ymm3, ymm3, 245
vpmuldq ymm0, ymm3, ymm0
vpshufd ymm2, ymm2, 245
vpblendd ymm2, ymm2, ymm0, 170
vpmulld ymm2, ymm2, ymm15
vpaddd ymm0, ymm6, ymm14
vpsubd ymm14, ymm6, ymm14
vpsubd ymm2, ymm10, ymm2
vpsubd ymm10, ymm11, ymm7
vpaddd ymm11, ymm11, ymm7
vpsubd ymm7, ymm13, ymm5
vpaddd ymm13, ymm13, ymm5
vpmuldq ymm5, ymm0, ymm4
vpshufd ymm5, ymm5, 245
vpshufd ymm6, ymm0, 245
vpmuldq ymm6, ymm6, ymm4
vpblendd ymm6, ymm5, ymm6, 170
vpshufd ymm5, ymm14, 245
vpmuldq ymm5, ymm5, ymm12
vpshufd ymm4, ymm4, 245
vpmulld ymm0, ymm0, ymm4
vpmuldq ymm4, ymm14, ymm12
vpshufd ymm12, ymm12, 245
vpmulld ymm6, ymm6, ymm15
vpshufd ymm4, ymm4, 245
vpblendd ymm5, ymm4, ymm5, 170
vpmulld ymm12, ymm14, ymm12
vpmulld ymm5, ymm5, ymm15
vpsubd ymm6, ymm0, ymm6
vpmuldq ymm0, ymm10, ymm1
vpmuldq ymm14, ymm11, ymm9
vpshufd ymm0, ymm0, 245
vpshufd ymm4, ymm10, 245
vpshufd ymm3, ymm11, 245
vpmuldq ymm3, ymm3, ymm9
vpmuldq ymm4, ymm4, ymm1
vpshufd ymm14, ymm14, 245
vpshufd ymm9, ymm9, 245
vpmulld ymm9, ymm11, ymm9
vpblendd ymm14, ymm14, ymm3, 170
vpshufd ymm1, ymm1, 245
vpblendd ymm0, ymm0, ymm4, 170
vpmulld ymm10, ymm10, ymm1
vpaddd ymm1, ymm13, ymm8
vpsubd ymm13, ymm13, ymm8
vpmulld ymm14, ymm14, ymm15
vpsubd ymm5, ymm12, ymm5
vpsubd ymm9, ymm9, ymm14
vpmulld ymm0, ymm0, ymm15
vpaddd ymm14, ymm7, ymm2
vpsubd ymm7, ymm7, ymm2
vpsubd ymm0, ymm10, ymm0
vpsubd ymm10, ymm1, ymm6
vpaddd ymm6, ymm1, ymm6
vmovdqu YMMWORD PTR [rdx+0], ymm6
vpaddd ymm6, ymm13, ymm5
vmovdqu YMMWORD PTR [rdx+128], ymm10
vpsubd ymm13, ymm13, ymm5
vmovdqu YMMWORD PTR [rdx+384], ymm13
vmovdqu YMMWORD PTR [rdx+256], ymm6
vpaddd ymm6, ymm7, ymm0
vpsubd ymm0, ymm7, ymm0
vmovdqu YMMWORD PTR [rdx+768], ymm6
vpaddd ymm6, ymm14, ymm9
vpsubd ymm9, ymm14, ymm9
vmovdqu YMMWORD PTR [rdx+640], ymm9
vmovdqu YMMWORD PTR [rdx+512], ymm6
vmovdqu YMMWORD PTR [rdx+896], ymm0
add rdx,32
sub rcx,1
jne f35zu_a
mov rdx,rdi
lea r8,[r9+320]
mov ecx,8
f35zu_b:
vmovdqu ymm0, YMMWORD PTR [rdx+96]
vmovdqu ymm1, YMMWORD PTR [r8+0]
vmovdqu ymm2, YMMWORD PTR [rdx+32]
vmovdqu ymm3, YMMWORD PTR [rdx+64]
vmovdqu ymm4, YMMWORD PTR [r8+32]
vmovdqu ymm5, YMMWORD PTR [r8+64]
vpshufd ymm6, ymm0, 245
vpmuldq ymm6, ymm6, ymm1
vpmuldq ymm7, ymm0, ymm1
vpshufd ymm7, ymm7, 245
vpblendd ymm7, ymm7, ymm6, 170
vpmulld ymm7, ymm7, ymm15
vpshufd ymm6, ymm1, 245
vpmulld ymm0, ymm0, ymm6
vmovdqu ymm8, YMMWORD PTR [rdx+0]
vpsubd ymm7, ymm0, ymm7
vpmuldq ymm0, ymm3, ymm1
vpmulld ymm6, ymm3, ymm6
vpshufd ymm3, ymm3, 245
vpmuldq ymm1, ymm3, ymm1
vpshufd ymm0, ymm0, 245
vpblendd ymm1, ymm0, ymm1, 170
vmovdqu ymm0, YMMWORD PTR [r8+96]
vpshufd ymm3, ymm5, 245
vpmulld ymm1, ymm1, ymm15
vpshufd ymm9, ymm4, 245
vmovdqu ymm10, YMMWORD PTR [r8+224]
vpsubd ymm11, ymm2, ymm7
vpaddd ymm2, ymm2, ymm7
vpsubd ymm6, ymm6, ymm1
vpmuldq ymm1, ymm2, ymm4
vpmulld ymm9, ymm2, ymm9
vpshufd ymm2, ymm2, 245
vpmuldq ymm4, ymm2, ymm4
vpmulld ymm3, ymm11, ymm3
vpshufd ymm2, ymm11, 245
vpmuldq ymm11, ymm11, ymm5
vpmuldq ymm2, ymm2, ymm5
vpshufd ymm1, ymm1, 245
vpshufd ymm11, ymm11, 245
vpblendd ymm4, ymm1, ymm4, 170
vpblendd ymm11, ymm11, ymm2, 170
vpmulld ymm11, ymm11, ymm15
vpmulld ymm4, ymm4, ymm15
vpsubd ymm2, ymm8, ymm6
vpaddd ymm6, ymm8, ymm6
vpsubd ymm11, ymm3, ymm11
vmovdqu ymm3, YMMWORD PTR [r8+256]
vpsubd ymm4, ymm9, ymm4
vmovdqu ymm9, YMMWORD PTR [r8+128]
vpshufd ymm8, ymm0, 245
vpshufd ymm1, ymm10, 245
vpaddd ymm5, ymm6, ymm4
vpsubd ymm6, ymm6, ymm4
vpsubd ymm4, ymm2, ymm11
vpaddd ymm2, ymm2, ymm11
vperm2i128 ymm11, ymm5, ymm6, 49
vperm2i128 ymm7, ymm2, ymm4, 49
vperm2i128 ymm4, ymm2, ymm4, 32
vperm2i128 ymm5, ymm5, ymm6, 32
vpshufd ymm6, ymm7, 245
vpmuldq ymm6, ymm6, ymm10
vpmuldq ymm10, ymm7, ymm10
vpmulld ymm1, ymm7, ymm1
vpmuldq ymm7, ymm11, ymm0
vpmulld ymm8, ymm11, ymm8
vpshufd ymm11, ymm11, 245
vpmuldq ymm0, ymm11, ymm0
vpshufd ymm10, ymm10, 245
vpshufd ymm7, ymm7, 245
vpblendd ymm10, ymm10, ymm6, 170
vpblendd ymm0, ymm7, ymm0, 170
vpmulld ymm0, ymm0, ymm15
vpshufd ymm7, ymm9, 245
vpmulld ymm10, ymm10, ymm15
vpsubd ymm8, ymm8, ymm0
vpsubd ymm1, ymm1, ymm10
vpshufd ymm10, ymm3, 245
vmovdqu ymm0, YMMWORD PTR [r8+192]
vmovdqu ymm6, YMMWORD PTR [r8+320]
vmovdqu ymm11, YMMWORD PTR [r8+160]
vmovdqu ymm2, YMMWORD PTR [r8+288]
vpaddd ymm12, ymm5, ymm8
vpsubd ymm8, ymm5, ymm8
vpsubd ymm5, ymm4, ymm1
vpaddd ymm1, ymm4, ymm1
vpunpckhqdq ymm4, ymm1, ymm5
vpunpckhqdq ymm13, ymm12, ymm8
vpunpcklqdq ymm8, ymm12, ymm8
vpshufd ymm12, ymm0, 245
vpmulld ymm7, ymm13, ymm7
vpshufd ymm14, ymm4, 245
vpmuldq ymm14, ymm14, ymm3
vpunpcklqdq ymm1, ymm1, ymm5
vpmulld ymm10, ymm4, ymm10
vpmuldq ymm4, ymm4, ymm3
vpshufd ymm3, ymm13, 245
vpmuldq ymm3, ymm3, ymm9
vpmuldq ymm13, ymm13, ymm9
vpshufd ymm4, ymm4, 245
vpshufd ymm13, ymm13, 245
vpshufd ymm9, ymm6, 245
vpblendd ymm4, ymm4, ymm14, 170
vpmulld ymm4, ymm4, ymm15
vpblendd ymm13, ymm13, ymm3, 170
vpmulld ymm13, ymm13, ymm15
vpsubd ymm10, ymm10, ymm4
vpsubd ymm7, ymm7, ymm13
vpaddd ymm13, ymm1, ymm10
vpsubd ymm10, ymm1, ymm10
vpaddd ymm1, ymm8, ymm7
vpsubd ymm8, ymm8, ymm7
vpsrldq ymm7, ymm1, 4
vpblendd ymm7, ymm7, ymm8, 170
vpsrldq ymm4, ymm13, 4
vpblendd ymm4, ymm4, ymm10, 170
vpmuldq ymm0, ymm7, ymm0
vpmuldq ymm6, ymm4, ymm6
vpslldq ymm10, ymm10, 4
vpmulld ymm2, ymm4, ymm2
vpshufd ymm4, ymm4, 245
vpmuldq ymm9, ymm4, ymm9
vpblendd ymm10, ymm13, ymm10, 170
vpshufd ymm6, ymm6, 245
vpblendd ymm9, ymm6, ymm9, 170
vpshufd ymm6, ymm7, 245
vpmulld ymm11, ymm7, ymm11
vpmuldq ymm6, ymm6, ymm12
vpslldq ymm8, ymm8, 4
vpshufd ymm0, ymm0, 245
vpblendd ymm6, ymm0, ymm6, 170
vpblendd ymm8, ymm1, ymm8, 170
vpmulld ymm9, ymm9, ymm15
vpmulld ymm6, ymm6, ymm15
vpsubd ymm11, ymm11, ymm6
vpsubd ymm2, ymm2, ymm9
vpaddd ymm9, ymm8, ymm11
vpsubd ymm11, ymm8, ymm11
vpsubd ymm8, ymm10, ymm2
vpaddd ymm10, ymm10, ymm2
vpunpckldq ymm2, ymm10, ymm8
vpunpckhdq ymm8, ymm10, ymm8
vpunpckldq ymm10, ymm9, ymm11
vpunpckhdq ymm9, ymm9, ymm11
vperm2i128 ymm11, ymm10, ymm9, 32
vperm2i128 ymm10, ymm10, ymm9, 49
vperm2i128 ymm9, ymm2, ymm8, 49
vperm2i128 ymm2, ymm2, ymm8, 32
vmovdqu YMMWORD PTR [rdx+64], ymm2
vmovdqu YMMWORD PTR [rdx+96], ymm9
vmovdqu YMMWORD PTR [rdx+32], ymm10
vmovdqu YMMWORD PTR [rdx+0], ymm11
add rdx,128
add r8,352
sub rcx,1
jne f35zu_b
vzeroupper
ret
.globl f26iu
.p2align 6
f26iu:
lea r9,[rip+f26iu_t]
vmovdqu ymm15,[r9]
mov rdx,rdi
mov ecx,8
f26iu_a:
vmovdqu ymm0, YMMWORD PTR [rdx+768]
vmovdqu ymm1, YMMWORD PTR [r9+96]
vpshufd ymm2, ymm0, 245
vpmuldq ymm2, ymm2, ymm1
vpmuldq ymm3, ymm0, ymm1
vmovdqu ymm4, YMMWORD PTR [rdx+256]
vpshufd ymm3, ymm3, 245
vpblendd ymm3, ymm3, ymm2, 170
vmovdqu ymm2, YMMWORD PTR [rdx+512]
vmovdqu ymm5, YMMWORD PTR [r9+160]
vpshufd ymm6, ymm1, 245
vpmulld ymm0, ymm0, ymm6
vmovdqu ymm7, YMMWORD PTR [r9+128]
vpmulld ymm3, ymm3, ymm15
vpshufd ymm8, ymm2, 245
vpmuldq ymm8, ymm8, ymm1
vpmuldq ymm1, ymm2, ymm1
vpmulld ymm2, ymm2, ymm6
vpsubd ymm3, ymm0, ymm3
vpshufd ymm1, ymm1, 245
vpblendd ymm8, ymm1, ymm8, 170
vmovdqu ymm1, YMMWORD PTR [rdx+0]
vpshufd ymm0, ymm5, 245
vpshufd ymm6, ymm7, 245
vpmulld ymm8, ymm8, ymm15
vpsubd ymm9, ymm4, ymm3
vpaddd ymm4, ymm4, ymm3
vpmulld ymm0, ymm9, ymm0
vpmuldq ymm3, ymm9, ymm5
vpshufd ymm9, ymm9, 245
vpmuldq ymm9, ymm9, ymm5
vpshufd ymm5, ymm4, 245
vpmuldq ymm5, ymm5, ymm7
vpmuldq ymm7, ymm4, ymm7
vpmulld ymm4, ymm4, ymm6
vpshufd ymm3, ymm3, 245
vpshufd ymm7, ymm7, 245
vpblendd ymm3, ymm3, ymm9, 170
vpblendd ymm5, ymm7, ymm5, 170
vpmulld ymm5, ymm5, ymm15
vpsubd ymm2, ymm2, ymm8
vpmulld ymm3, ymm3, ymm15
vpaddd ymm8, ymm1, ymm2
vpsubd ymm2, ymm1, ymm2
vpsubd ymm5, ymm4, ymm5
vpsubd ymm3, ymm0, ymm3
vpaddd ymm0, ymm2, ymm3
vpsubd ymm2, ymm2, ymm3
vmovdqu YMMWORD PTR [rdx+512], ymm0
vmovdqu YMMWORD PTR [rdx+768], ymm2
vpaddd ymm2, ymm8, ymm5
vpsubd ymm8, ymm8, ymm5
vmovdqu YMMWORD PTR [rdx+256], ymm8
vmovdqu YMMWORD PTR [rdx+0], ymm2
add rdx,32
sub rcx,1
jne f26iu_a
mov rdx,rdi
lea r8,[r9+192]
mov ecx,4
f26iu_b:
vmovdqu ymm0, YMMWORD PTR [rdx+224]
vmovdqu ymm1, YMMWORD PTR [r8+0]
vmovdqu ymm2, YMMWORD PTR [rdx+96]
vpshufd ymm3, ymm1, 245
vmovdqu ymm4, YMMWORD PTR [rdx+160]
vmovdqu ymm5, YMMWORD PTR [rdx+192]
vpshufd ymm6, ymm0, 245
vpmuldq ymm6, ymm6, ymm1
vpmuldq ymm7, ymm0, ymm1
vpshufd ymm7, ymm7, 245
vpmulld ymm0, ymm0, ymm3
vpblendd ymm7, ymm7, ymm6, 170
vpmulld ymm7, ymm7, ymm15
vpshufd ymm6, ymm4, 245
vpmuldq ymm6, ymm6, ymm1
vpmuldq ymm8, ymm4, ymm1
vmovdqu ymm9, YMMWORD PTR [rdx+32]
vpshufd ymm8, ymm8, 245
vmovdqu ymm10, YMMWORD PTR [rdx+64]
vpmulld ymm4, ymm4, ymm3
vpblendd ymm6, ymm8, ymm6, 170
vmovdqu ymm8, YMMWORD PTR [rdx+128]
vpshufd ymm11, ymm5, 245
vpmuldq ymm11, ymm11, ymm1
vpmuldq ymm12, ymm5, ymm1
vmovdqu ymm13, YMMWORD PTR [r8+32]
vpshufd ymm12, ymm12, 245
vpmulld ymm5, ymm5, ymm3
vpsubd ymm7, ymm0, ymm7
vpblendd ymm11, ymm12, ymm11, 170
vpmulld ymm6, ymm6, ymm15
vpmulld ymm11, ymm11, ymm15
vmovdqu ymm12, YMMWORD PTR [r8+64]
vpshufd ymm0, ymm8, 245
vpmuldq ymm0, ymm0, ymm1
vpmuldq ymm1, ymm8, ymm1
vpshufd ymm1, ymm1, 245
vpblendd ymm1, ymm1, ymm0, 170
vpsubd ymm0, ymm2, ymm7
vpaddd ymm2, ymm2, ymm7
vpsubd ymm6, ymm4, ymm6
vpmulld ymm8, ymm8, ymm3
vpsubd ymm11, ymm5, ymm11
vpshufd ymm5, ymm13, 245
vmovdqu ymm3, YMMWORD PTR [rdx+0]
vpmulld ymm1, ymm1, ymm15
vpshufd ymm4, ymm2, 245
vpmuldq ymm4, ymm4, ymm13
vpmuldq ymm7, ymm2, ymm13
vpsubd ymm14, ymm9, ymm6
vpaddd ymm9, ymm9, ymm6
vpmulld ymm2, ymm2, ymm5
vpshufd ymm7, ymm7, 245
vpblendd ymm4, ymm7, ymm4, 170
vpmulld ymm4, ymm4, ymm15
vpshufd ymm7, ymm12, 245
vpsubd ymm6, ymm10, ymm11
vpaddd ymm10, ymm10, ymm11
vpshufd ymm11, ymm0, 245
vpmuldq ymm11, ymm11, ymm12
vpsubd ymm1, ymm8, ymm1
vpmuldq ymm8, ymm0, ymm12
vpmulld ymm0, ymm0, ymm7
vpshufd ymm8, ymm8, 245
vpblendd ymm8, ymm8, ymm11, 170
vpshufd ymm11, ymm10, 245
vpmuldq ymm11, ymm11, ymm13
vpmuldq ymm13, ymm10, ymm13
vpshufd ymm13, ymm13, 245
vpblendd ymm13, ymm13, ymm11, 170
vpmulld ymm5, ymm10, ymm5
vpmulld ymm8, ymm8, ymm15
vpaddd ymm10, ymm3, ymm1
vpsubd ymm3, ymm3, ymm1
vpmulld ymm13, ymm13, ymm15
vmovdqu ymm1, YMMWORD PTR [r8+96]
vpsubd ymm4, ymm2, ymm4
vpshufd ymm2, ymm6, 245
vpmuldq ymm2, ymm2, ymm12
vpmuldq ymm12, ymm6, ymm12
vpmulld ymm6, ymm6, ymm7
vpshufd ymm12, ymm12, 245
vmovdqu ymm7, YMMWORD PTR [r8+128]
vpblendd ymm12, ymm12, ymm2, 170
vpaddd ymm2, ymm9, ymm4
vpsubd ymm4, ymm9, ymm4
vpmulld ymm12, ymm12, ymm15
vpsubd ymm13, ymm5, ymm13
vpsubd ymm8, ymm0, ymm8
vmovdqu ymm0, YMMWORD PTR [r8+160]
vpaddd ymm5, ymm14, ymm8
vpsubd ymm14, ymm14, ymm8
vmovdqu ymm8, YMMWORD PTR [r8+192]
vpsubd ymm12, ymm6, ymm12
vpshufd ymm6, ymm1, 245
vpshufd ymm9, ymm2, 245
vpmuldq ymm9, ymm9, ymm1
vpmuldq ymm1, ymm2, ymm1
vpmulld ymm2, ymm2, ymm6
vpshufd ymm1, ymm1, 245
vpaddd ymm6, ymm10, ymm13
vpblendd ymm9, ymm1, ymm9, 170
vpsubd ymm10, ymm10, ymm13
vpshufd ymm13, ymm7, 245
vpshufd ymm1, ymm4, 245
vpmuldq ymm1, ymm1, ymm7
vpmuldq ymm7, ymm4, ymm7
vpmulld ymm13, ymm4, ymm13
vpmulld ymm9, ymm9, ymm15
vpshufd ymm7, ymm7, 245
vpshufd ymm4, ymm5, 245
vpmuldq ymm4, ymm4, ymm0
vpblendd ymm1, ymm7, ymm1, 170
vpshufd ymm7, ymm0, 245
vpmuldq ymm0, ymm5, ymm0
vpmulld ymm7, ymm5, ymm7
vpshufd ymm0, ymm0, 245
vpaddd ymm5, ymm3, ymm12
vpsubd ymm3, ymm3, ymm12
vpblendd ymm0, ymm0, ymm4, 170
vpmulld ymm1, ymm1, ymm15
vpshufd ymm4, ymm14, 245
vpmuldq ymm4, ymm4, ymm8
vpmuldq ymm12, ymm14, ymm8
vpshufd ymm8, ymm8, 245
vpshufd ymm12, ymm12, 245
vpmulld ymm14, ymm14, ymm8
vpmulld ymm0, ymm0, ymm15
vpblendd ymm12, ymm12, ymm4, 170
vpsubd ymm9, ymm2, ymm9
vpmulld ymm12, ymm12, ymm15
vpaddd ymm2, ymm6, ymm9
vpsubd ymm9, ymm6, ymm9
vpsubd ymm1, ymm13, ymm1
vpsubd ymm7, ymm7, ymm0
vpsubd ymm12, ymm14, ymm12
vmovdqu ymm14, YMMWORD PTR [r8+224]
vpaddd ymm0, ymm10, ymm1
vpsubd ymm10, ymm10, ymm1
vpaddd ymm1, ymm5, ymm7
vpsubd ymm7, ymm5, ymm7
vpaddd ymm5, ymm3, ymm12
vpsubd ymm12, ymm3, ymm12
vperm2i128 ymm3, ymm2, ymm9, 49
vpshufd ymm13, ymm14, 245
vpmuldq ymm6, ymm3, ymm14
vpshufd ymm4, ymm3, 245
vpmuldq ymm4, ymm4, ymm14
vpshufd ymm6, ymm6, 245
vpmulld ymm13, ymm3, ymm13
vmovdqu ymm3, YMMWORD PTR [r8+352]
vperm2i128 ymm2, ymm2, ymm9, 32
vpblendd ymm4, ymm6, ymm4, 170
vpmulld ymm4, ymm4, ymm15
vmovdqu ymm6, YMMWORD PTR [r8+256]
vperm2i128 ymm9, ymm0, ymm10, 49
vpshufd ymm14, ymm3, 245
vpshufd ymm8, ymm9, 245
vpsubd ymm4, ymm13, ymm4
vpmuldq ymm8, ymm8, ymm3
vpmuldq ymm3, ymm9, ymm3
vpshufd ymm3, ymm3, 245
vpmulld ymm9, ymm9, ymm14
vpblendd ymm3, ymm3, ymm8, 170
vpshufd ymm8, ymm6, 245
vmovdqu ymm14, YMMWORD PTR [r8+480]
vperm2i128 ymm0, ymm0, ymm10, 32
vpmulld ymm3, ymm3, ymm15
vpaddd ymm10, ymm2, ymm4
vpsubd ymm4, ymm2, ymm4
vmovdqu ymm2, YMMWORD PTR [r8+384]
vpunpckhqdq ymm13, ymm10, ymm4
vpshufd ymm11, ymm13, 245
vpmuldq ymm11, ymm11, ymm6
vpmuldq ymm6, ymm13, ymm6
vpmulld ymm13, ymm13, ymm8
vperm2i128 ymm8, ymm1, ymm7, 49
vpsubd ymm9, ymm9, ymm3
vpshufd ymm6, ymm6, 245
vpblendd ymm6, ymm6, ymm11, 170
vmovdqu ymm11, YMMWORD PTR [r8+320]
vpmulld ymm6, ymm6, ymm15
vpshufd ymm3, ymm14, 245
vpunpcklqdq ymm4, ymm10, ymm4
vpshufd ymm10, ymm8, 245
vpmuldq ymm10, ymm10, ymm14
vpmuldq ymm14, ymm8, ymm14
vpshufd ymm14, ymm14, 245
vpmulld ymm8, ymm8, ymm3
vpblendd ymm10, ymm14, ymm10, 170
vpshufd ymm14, ymm2, 245
vperm2i128 ymm7, ymm1, ymm7, 32
vmovdqu ymm1, YMMWORD PTR [r8+288]
vmovdqu ymm3, YMMWORD PTR [r8+608]
vpmulld ymm10, ymm10, ymm15
vpsubd ymm13, ymm13, ymm6
vpaddd ymm6, ymm0, ymm9
vpsubd ymm0, ymm0, ymm9
vpshufd ymm9, ymm11, 245
vpsubd ymm8, ymm8, ymm10
vpunpckhqdq ymm10, ymm6, ymm0
vpmulld ymm14, ymm10, ymm14
vpunpcklqdq ymm6, ymm6, ymm0
vpshufd ymm0, ymm10, 245
vpmuldq ymm10, ymm10, ymm2
vpmuldq ymm2, ymm0, ymm2
vmovdqu ymm0, YMMWORD PTR [r8+512]
vpshufd ymm10, ymm10, 245
vpblendd ymm2, ymm10, ymm2, 170
vperm2i128 ymm10, ymm5, ymm12, 49
vpmulld ymm2, ymm2, ymm15
vperm2i128 ymm5, ymm5, ymm12, 32
vpshufd ymm12, ymm10, 245
vpmuldq ymm12, ymm12, ymm3
vpsubd ymm14, ymm14, ymm2
vpmuldq ymm2, ymm10, ymm3
vpshufd ymm3, ymm3, 245
vpmulld ymm3, ymm10, ymm3
vpaddd ymm10, ymm4, ymm13
vpsubd ymm13, ymm4, ymm13
vmovdqu ymm4, YMMWORD PTR [r8+448]
vpshufd ymm2, ymm2, 245
vpblendd ymm12, ymm2, ymm12, 170
vpsrldq ymm2, ymm10, 4
vpblendd ymm2, ymm2, ymm13, 170
vpmuldq ymm11, ymm2, ymm11
vpmulld ymm12, ymm12, ymm15
vpmulld ymm1, ymm2, ymm1
vpshufd ymm2, ymm2, 245
vpmuldq ymm9, ymm2, ymm9
vpaddd ymm2, ymm7, ymm8
vpsubd ymm7, ymm7, ymm8
vpshufd ymm8, ymm0, 245
vpshufd ymm11, ymm11, 245
vpblendd ymm9, ymm11, ymm9, 170
vpunpckhqdq ymm11, ymm2, ymm7
vpslldq ymm13, ymm13, 4
vpblendd ymm13, ymm10, ymm13, 170
vmovdqu ymm10, YMMWORD PTR [r8+416]
vpmulld ymm9, ymm9, ymm15
vpsubd ymm12, ymm3, ymm12
vpshufd ymm3, ymm11, 245
vpmuldq ymm3, ymm3, ymm0
vpmuldq ymm0, ymm11, ymm0
vpshufd ymm0, ymm0, 245
vpmulld ymm11, ymm11, ymm8
vpshufd ymm8, ymm4, 245
vpblendd ymm3, ymm0, ymm3, 170
vpmulld ymm3, ymm3, ymm15
vmovdqu ymm0, YMMWORD PTR [r8+640]
vpunpcklqdq ymm7, ymm2, ymm7
vpaddd ymm2, ymm6, ymm14
vpsubd ymm6, ymm6, ymm14
vpsrldq ymm14, ymm2, 4
vpblendd ymm14, ymm14, ymm6, 170
vpmuldq ymm4, ymm14, ymm4
vpsubd ymm3, ymm11, ymm3
vpsubd ymm1, ymm1, ymm9
vmovdqu ymm9, YMMWORD PTR [r8+576]
vpaddd ymm11, ymm5, ymm12
vpsubd ymm5, ymm5, ymm12
vpshufd ymm12, ymm14, 245
vpmuldq ymm12, ymm12, ymm8
vpmulld ymm10, ymm14, ymm10
vpshufd ymm4, ymm4, 245
vpunpckhqdq ymm14, ymm11, ymm5
vpshufd ymm8, ymm14, 245
vpblendd ymm4, ymm4, ymm12, 170
vpmuldq ymm8, ymm8, ymm0
vpmuldq ymm12, ymm14, ymm0
vpshufd ymm0, ymm0, 245
vpmulld ymm4, ymm4, ymm15
vpslldq ymm6, ymm6, 4
vpshufd ymm12, ymm12, 245
vpmulld ymm0, ymm14, ymm0
vmovdqu ymm14, YMMWORD PTR [r8+544]
vpblendd ymm2, ymm2, ymm6, 170
vpaddd ymm6, ymm13, ymm1
vpsubd ymm13, ymm13, ymm1
vpblendd ymm8, ymm12, ymm8, 170
vpshufd ymm12, ymm9, 245
vpunpckldq ymm1, ymm6, ymm13
vpunpckhdq ymm13, ymm6, ymm13
vpunpcklqdq ymm11, ymm11, ymm5
vpmulld ymm8, ymm8, ymm15
vpaddd ymm5, ymm7, ymm3
vpsubd ymm3, ymm7, ymm3
vperm2i128 ymm7, ymm1, ymm13, 32
vperm2i128 ymm13, ymm1, ymm13, 49
vmovdqu YMMWORD PTR [rdx+0], ymm7
vmovdqu YMMWORD PTR [rdx+32], ymm13
vpsrldq ymm13, ymm5, 4
vpblendd ymm13, ymm13, ymm3, 170
vpmuldq ymm9, ymm13, ymm9
vpsubd ymm10, ymm10, ymm4
vpshufd ymm4, ymm13, 245
vpmuldq ymm4, ymm4, ymm12
vpmulld ymm14, ymm13, ymm14
vpsubd ymm0, ymm0, ymm8
vmovdqu ymm8, YMMWORD PTR [r8+704]
vpshufd ymm9, ymm9, 245
vpblendd ymm9, ymm9, ymm4, 170
vpmulld ymm9, ymm9, ymm15
vpslldq ymm3, ymm3, 4
vpaddd ymm4, ymm2, ymm10
vpblendd ymm5, ymm5, ymm3, 170
vpsubd ymm10, ymm2, ymm10
vpunpckldq ymm2, ymm4, ymm10
vpunpckhdq ymm10, ymm4, ymm10
vmovdqu ymm4, YMMWORD PTR [r8+672]
vpaddd ymm3, ymm11, ymm0
vpsubd ymm11, ymm11, ymm0
vperm2i128 ymm0, ymm2, ymm10, 49
vperm2i128 ymm10, ymm2, ymm10, 32
vmovdqu YMMWORD PTR [rdx+64], ymm10
vmovdqu YMMWORD PTR [rdx+96], ymm0
vpshufd ymm0, ymm8, 245
vpsrldq ymm10, ymm3, 4
vpblendd ymm10, ymm10, ymm11, 170
vpsubd ymm9, ymm14, ymm9
vpmuldq ymm8, ymm10, ymm8
vpshufd ymm14, ymm10, 245
vpmuldq ymm0, ymm14, ymm0
vpmulld ymm10, ymm10, ymm4
vpshufd ymm8, ymm8, 245
vpblendd ymm8, ymm8, ymm0, 170
vpmulld ymm8, ymm8, ymm15
vpslldq ymm11, ymm11, 4
vpblendd ymm3, ymm3, ymm11, 170
vpaddd ymm11, ymm5, ymm9
vpsubd ymm9, ymm5, ymm9
vpunpckldq ymm5, ymm11, ymm9
vpunpckhdq ymm11, ymm11, ymm9
vperm2i128 ymm9, ymm5, ymm11, 32
vperm2i128 ymm11, ymm5, ymm11, 49
vmovdqu YMMWORD PTR [rdx+160], ymm11
vmovdqu YMMWORD PTR [rdx+128], ymm9
vpsubd ymm8, ymm10, ymm8
vpaddd ymm10, ymm3, ymm8
vpsubd ymm8, ymm3, ymm8
vpunpckldq ymm3, ymm10, ymm8
vpunpckhdq ymm10, ymm10, ymm8
vperm2i128 ymm8, ymm3, ymm10, 32
vperm2i128 ymm10, ymm3, ymm10, 49
vmovdqu YMMWORD PTR [rdx+224], ymm10
vmovdqu YMMWORD PTR [rdx+192], ymm8
add rdx,256
add r8,736
sub rcx,1
jne f26iu_b
vzeroupper
ret
.globl f26zu
.p2align 6
f26zu:
lea r9,[rip+f26zu_t]
vmovdqu ymm15,[r9]
mov rdx,rdi
mov ecx,8
f26zu_a:
vmovdqu ymm0, YMMWORD PTR [rdx+768]
vmovdqu ymm1, YMMWORD PTR [r9+96]
vmovdqu ymm2, YMMWORD PTR [rdx+512]
vmovdqu ymm3, YMMWORD PTR [rdx+256]
vmovdqu ymm4, YMMWORD PTR [r9+128]
vmovdqu ymm5, YMMWORD PTR [r9+160]
vpmuldq ymm6, ymm0, ymm1
vpshufd ymm6, ymm6, 245
vpshufd ymm7, ymm0, 245
vpmuldq ymm7, ymm7, ymm1
vpblendd ymm6, ymm6, ymm7, 170
vpmulld ymm6, ymm6, ymm15
vpshufd ymm7, ymm1, 245
vpmulld ymm0, ymm0, ymm7
vpmuldq ymm8, ymm2, ymm1
vmovdqu ymm9, YMMWORD PTR [rdx+0]
vpsubd ymm6, ymm0, ymm6
vpshufd ymm0, ymm2, 245
vpshufd ymm8, ymm8, 245
vpmuldq ymm1, ymm0, ymm1
vpmulld ymm2, ymm2, ymm7
vpblendd ymm1, ymm8, ymm1, 170
vpmulld ymm1, ymm1, ymm15
vpshufd ymm8, ymm4, 245
vpshufd ymm7, ymm5, 245
vpsubd ymm0, ymm3, ymm6
vpaddd ymm3, ymm3, ymm6
vpmulld ymm7, ymm0, ymm7
vpsubd ymm2, ymm2, ymm1
vpmulld ymm8, ymm3, ymm8
vpmuldq ymm1, ymm0, ymm5
vpshufd ymm0, ymm0, 245
vpmuldq ymm0, ymm0, ymm5
vpshufd ymm1, ymm1, 245
vpmuldq ymm5, ymm3, ymm4
vpshufd ymm3, ymm3, 245
vpmuldq ymm4, ymm3, ymm4
vpshufd ymm5, ymm5, 245
vpblendd ymm4, ymm5, ymm4, 170
vpblendd ymm1, ymm1, ymm0, 170
vpmulld ymm1, ymm1, ymm15
vpmulld ymm4, ymm4, ymm15
vpsubd ymm4, ymm8, ymm4
vpsubd ymm1, ymm7, ymm1
vpsubd ymm7, ymm9, ymm2
vpaddd ymm2, ymm9, ymm2
vpaddd ymm9, ymm7, ymm1
vpsubd ymm7, ymm7, ymm1
vmovdqu YMMWORD PTR [rdx+768], ymm7
vmovdqu YMMWORD PTR [rdx+512], ymm9
vpaddd ymm9, ymm2, ymm4
vmovdqu YMMWORD PTR [rdx+0], ymm9
vpsubd ymm2, ymm2, ymm4
vmovdqu YMMWORD PTR [rdx+256], ymm2
add rdx,32
sub rcx,1
jne f26zu_a
mov rdx,rdi
lea r8,[r9+192]
mov ecx,4
f26zu_b:
vmovdqu ymm0, YMMWORD PTR [r8+0]
vmovdqu ymm1, YMMWORD PTR [rdx+224]
vmovdqu ymm2, YMMWORD PTR [rdx+96]
vmovdqu ymm3, YMMWORD PTR [rdx+160]
vmovdqu ymm4, YMMWORD PTR [rdx+192]
vmovdqu ymm5, YMMWORD PTR [r8+32]
vpmuldq ymm6, ymm1, ymm0
vpshufd ymm6, ymm6, 245
vmovdqu ymm7, YMMWORD PTR [r8+64]
vpshufd ymm8, ymm1, 245
vpmuldq ymm8, ymm8, ymm0
vpblendd ymm6, ymm6, ymm8, 170
vpshufd ymm8, ymm0, 245
vpmulld ymm1, ymm1, ymm8
vmovdqu ymm9, YMMWORD PTR [rdx+128]
vmovdqu ymm10, YMMWORD PTR [rdx+32]
vmovdqu ymm11, YMMWORD PTR [rdx+64]
vpmulld ymm6, ymm6, ymm15
vpsubd ymm6, ymm1, ymm6
vpshufd ymm1, ymm3, 245
vpmuldq ymm1, ymm1, ymm0
vpmuldq ymm12, ymm3, ymm0
vpshufd ymm12, ymm12, 245
vpshufd ymm13, ymm4, 245
vpmuldq ymm13, ymm13, ymm0
vpmulld ymm3, ymm3, ymm8
vpmuldq ymm14, ymm4, ymm0
vpmulld ymm4, ymm4, ymm8
vpshufd ymm14, ymm14, 245
vpblendd ymm13, ymm14, ymm13, 170
vpblendd ymm1, ymm12, ymm1, 170
vpmulld ymm13, ymm13, ymm15
vpmulld ymm1, ymm1, ymm15
vpshufd ymm12, ymm5, 245
vpsubd ymm1, ymm3, ymm1
vpshufd ymm3, ymm9, 245
vpsubd ymm13, ymm4, ymm13
vpmuldq ymm3, ymm3, ymm0
vpmuldq ymm0, ymm9, ymm0
vpmulld ymm9, ymm9, ymm8
vpaddd ymm8, ymm2, ymm6
vpsubd ymm2, ymm2, ymm6
vpshufd ymm0, ymm0, 245
vmovdqu ymm6, YMMWORD PTR [rdx+0]
vpshufd ymm4, ymm7, 245
vpshufd ymm14, ymm8, 245
vpblendd ymm0, ymm0, ymm3, 170
vpmuldq ymm14, ymm14, ymm5
vpmuldq ymm3, ymm8, ymm5
vpmulld ymm8, ymm8, ymm12
vpmulld ymm0, ymm0, ymm15
vpshufd ymm3, ymm3, 245
vpblendd ymm14, ymm3, ymm14, 170
vpmuldq ymm3, ymm2, ymm7
vpshufd ymm3, ymm3, 245
vpsubd ymm0, ymm9, ymm0
vpshufd ymm9, ymm2, 245
vpmuldq ymm9, ymm9, ymm7
vpmulld ymm2, ymm2, ymm4
vpblendd ymm3, ymm3, ymm9, 170
vpsubd ymm9, ymm10, ymm1
vpaddd ymm10, ymm10, ymm1
vpsubd ymm1, ymm11, ymm13
vpaddd ymm11, ymm11, ymm13
vpmulld ymm3, ymm3, ymm15
vmovdqu ymm13, YMMWORD PTR [r8+96]
vpmulld ymm14, ymm14, ymm15
vpsubd ymm3, ymm2, ymm3
vpmulld ymm12, ymm11, ymm12
vpsubd ymm14, ymm8, ymm14
vmovdqu ymm8, YMMWORD PTR [r8+128]
vpmuldq ymm2, ymm11, ymm5
vpshufd ymm11, ymm11, 245
vpmuldq ymm11, ymm11, ymm5
vpshufd ymm2, ymm2, 245
vpblendd ymm2, ymm2, ymm11, 170
vmovdqu ymm11, YMMWORD PTR [r8+160]
vmovdqu ymm5, YMMWORD PTR [r8+192]
vpmulld ymm4, ymm1, ymm4
vpmulld ymm2, ymm2, ymm15
vpsubd ymm2, ymm12, ymm2
vpmuldq ymm12, ymm1, ymm7
vpshufd ymm1, ymm1, 245
vpmuldq ymm7, ymm1, ymm7
vpshufd ymm12, ymm12, 245
vpaddd ymm1, ymm10, ymm14
vpsubd ymm14, ymm10, ymm14
vpblendd ymm12, ymm12, ymm7, 170
vpaddd ymm7, ymm6, ymm0
vpsubd ymm6, ymm6, ymm0
vpmulld ymm12, ymm12, ymm15
vpaddd ymm0, ymm9, ymm3
vpsubd ymm9, ymm9, ymm3
vpmuldq ymm3, ymm1, ymm13
vpshufd ymm10, ymm1, 245
vpshufd ymm3, ymm3, 245
vpmuldq ymm10, ymm10, ymm13
vpshufd ymm13, ymm13, 245
vpmulld ymm1, ymm1, ymm13
vpshufd ymm13, ymm14, 245
vpblendd ymm10, ymm3, ymm10, 170
vpsubd ymm12, ymm4, ymm12
vpmuldq ymm13, ymm13, ymm8
vpmuldq ymm4, ymm14, ymm8
vpshufd ymm8, ymm8, 245
vpmulld ymm8, ymm14, ymm8
vpshufd ymm4, ymm4, 245
vpmuldq ymm14, ymm0, ymm11
vpblendd ymm13, ymm4, ymm13, 170
vpshufd ymm4, ymm0, 245
vpshufd ymm14, ymm14, 245
vpmuldq ymm4, ymm4, ymm11
vpmulld ymm10, ymm10, ymm15
vpshufd ymm11, ymm11, 245
vpblendd ymm14, ymm14, ymm4, 170
vpmulld ymm13, ymm13, ymm15
vpshufd ymm4, ymm9, 245
vpmuldq ymm4, ymm4, ymm5
vpmulld ymm11, ymm0, ymm11
vpsubd ymm13, ymm8, ymm13
vpsubd ymm10, ymm1, ymm10
vpmuldq ymm1, ymm9, ymm5
vpshufd ymm5, ymm5, 245
vpmulld ymm14, ymm14, ymm15
vpmulld ymm9, ymm9, ymm5
vpshufd ymm1, ymm1, 245
vpblendd ymm1, ymm1, ymm4, 170
vpaddd ymm4, ymm7, ymm2
vpsubd ymm7, ymm7, ymm2
vpsubd ymm2, ymm6, ymm12
vpaddd ymm6, ymm6, ymm12
vpsubd ymm11, ymm11, ymm14
vpmulld ymm1, ymm1, ymm15
vpsubd ymm14, ymm4, ymm10
vpaddd ymm10, ymm4, ymm10
vmovdqu ymm4, YMMWORD PTR [r8+224]
vpsubd ymm1, ymm9, ymm1
vpaddd ymm9, ymm7, ymm13
vpsubd ymm7, ymm7, ymm13
vpaddd ymm13, ymm6, ymm11
vpsubd ymm11, ymm6, ymm11
vperm2i128 ymm6, ymm10, ymm14, 49
vmovdqu ymm12, YMMWORD PTR [r8+352]
vpsubd ymm5, ymm2, ymm1
vpaddd ymm1, ymm2, ymm1
vperm2i128 ymm2, ymm9, ymm7, 49
vperm2i128 ymm9, ymm9, ymm7, 32
vpshufd ymm7, ymm6, 245
vpmuldq ymm7, ymm7, ymm4
vperm2i128 ymm10, ymm10, ymm14, 32
vmovdqu ymm14, YMMWORD PTR [r8+480]
vpmuldq ymm8, ymm6, ymm4
vpshufd ymm4, ymm4, 245
vpshufd ymm8, ymm8, 245
vpblendd ymm7, ymm8, ymm7, 170
vpmulld ymm4, ymm6, ymm4
vpshufd ymm6, ymm2, 245
vmovdqu ymm8, YMMWORD PTR [r8+256]
vpmuldq ymm6, ymm6, ymm12
vpmulld ymm7, ymm7, ymm15
vpsubd ymm7, ymm4, ymm7
vmovdqu ymm4, YMMWORD PTR [r8+608]
vperm2i128 ymm0, ymm13, ymm11, 49
vpmuldq ymm3, ymm2, ymm12
vpshufd ymm12, ymm12, 245
vpmulld ymm2, ymm2, ymm12
vperm2i128 ymm11, ymm13, ymm11, 32
vpshufd ymm3, ymm3, 245
vpblendd ymm3, ymm3, ymm6, 170
vmovdqu ymm6, YMMWORD PTR [r8+384]
vpmulld ymm3, ymm3, ymm15
vpmuldq ymm13, ymm0, ymm14
vpsubd ymm2, ymm2, ymm3
vpshufd ymm3, ymm0, 245
vpmuldq ymm3, ymm3, ymm14
vpshufd ymm14, ymm14, 245
vpshufd ymm13, ymm13, 245
vpmulld ymm0, ymm0, ymm14
vperm2i128 ymm14, ymm1, ymm5, 49
vpblendd ymm3, ymm13, ymm3, 170
vpaddd ymm13, ymm10, ymm7
vpsubd ymm7, ymm10, ymm7
vpunpckhqdq ymm10, ymm13, ymm7
vperm2i128 ymm1, ymm1, ymm5, 32
vpmulld ymm3, ymm3, ymm15
vpunpcklqdq ymm7, ymm13, ymm7
vmovdqu ymm13, YMMWORD PTR [r8+512]
vpshufd ymm5, ymm10, 245
vpmuldq ymm5, ymm5, ymm8
vpshufd ymm12, ymm14, 245
vpsubd ymm0, ymm0, ymm3
vpmuldq ymm12, ymm12, ymm4
vpmuldq ymm3, ymm10, ymm8
vpshufd ymm8, ymm8, 245
vpmulld ymm10, ymm10, ymm8
vpmuldq ymm8, ymm14, ymm4
vpshufd ymm4, ymm4, 245
vpshufd ymm3, ymm3, 245
vpmulld ymm4, ymm14, ymm4
vpaddd ymm14, ymm9, ymm2
vpsubd ymm9, ymm9, ymm2
vpshufd ymm8, ymm8, 245
vpblendd ymm3, ymm3, ymm5, 170
vpmulld ymm3, ymm3, ymm15
vpunpckhqdq ymm5, ymm14, ymm9
vpsubd ymm10, ymm10, ymm3
vpblendd ymm12, ymm8, ymm12, 170
vpunpcklqdq ymm14, ymm14, ymm9
vpmulld ymm12, ymm12, ymm15
vpmuldq ymm9, ymm5, ymm6
vpshufd ymm8, ymm5, 245
vpmuldq ymm8, ymm8, ymm6
vpshufd ymm6, ymm6, 245
vpshufd ymm9, ymm9, 245
vpblendd ymm8, ymm9, ymm8, 170
vpmulld ymm6, ymm5, ymm6
vpsubd ymm12, ymm4, ymm12
vmovdqu ymm4, YMMWORD PTR [r8+320]
vmovdqu ymm5, YMMWORD PTR [r8+640]
vpsubd ymm9, ymm11, ymm0
vpaddd ymm11, ymm11, ymm0
vpunpckhqdq ymm0, ymm11, ymm9
vpmulld ymm8, ymm8, ymm15
vpsubd ymm6, ymm6, ymm8
vpunpcklqdq ymm9, ymm11, ymm9
vpmuldq ymm11, ymm0, ymm13
vpaddd ymm8, ymm7, ymm10
vpsubd ymm10, ymm7, ymm10
vpshufd ymm7, ymm0, 245
vpmuldq ymm7, ymm7, ymm13
vpshufd ymm13, ymm13, 245
vpsrldq ymm3, ymm8, 4
vpmulld ymm0, ymm0, ymm13
vpblendd ymm3, ymm3, ymm10, 170
vpshufd ymm11, ymm11, 245
vpblendd ymm7, ymm11, ymm7, 170
vmovdqu ymm11, YMMWORD PTR [r8+288]
vmovdqu ymm13, YMMWORD PTR [r8+448]
vpmulld ymm7, ymm7, ymm15
vpaddd ymm2, ymm1, ymm12
vpsubd ymm1, ymm1, ymm12
vpslldq ymm10, ymm10, 4
vpsubd ymm7, ymm0, ymm7
vpblendd ymm10, ymm8, ymm10, 170
vpmuldq ymm8, ymm3, ymm4
vpshufd ymm4, ymm4, 245
vpshufd ymm8, ymm8, 245
vpshufd ymm0, ymm3, 245
vpmuldq ymm4, ymm0, ymm4
vpmulld ymm3, ymm3, ymm11
vpunpckhqdq ymm11, ymm2, ymm1
vpblendd ymm4, ymm8, ymm4, 170
vpaddd ymm8, ymm14, ymm6
vpsubd ymm14, ymm14, ymm6
vpunpcklqdq ymm2, ymm2, ymm1
vpmuldq ymm1, ymm11, ymm5
vpmulld ymm4, ymm4, ymm15
vpshufd ymm6, ymm11, 245
vpmuldq ymm6, ymm6, ymm5
vpshufd ymm5, ymm5, 245
vpmulld ymm5, ymm11, ymm5
vpsubd ymm3, ymm3, ymm4
vmovdqu ymm4, YMMWORD PTR [r8+576]
vpshufd ymm1, ymm1, 245
vpsrldq ymm11, ymm8, 4
vpblendd ymm6, ymm1, ymm6, 170
vpblendd ymm11, ymm11, ymm14, 170
vmovdqu ymm1, YMMWORD PTR [r8+416]
vpmulld ymm6, ymm6, ymm15
vpshufd ymm0, ymm13, 245
vpmuldq ymm13, ymm11, ymm13
vpsubd ymm5, ymm5, ymm6
vpshufd ymm6, ymm11, 245
vpmuldq ymm6, ymm6, ymm0
vpshufd ymm13, ymm13, 245
vpmulld ymm1, ymm11, ymm1
vpblendd ymm13, ymm13, ymm6, 170
vpslldq ymm14, ymm14, 4
vpblendd ymm8, ymm8, ymm14, 170
vpaddd ymm14, ymm9, ymm7
vpsubd ymm7, ymm9, ymm7
vpmulld ymm13, ymm13, ymm15
vmovdqu ymm9, YMMWORD PTR [r8+544]
vpsrldq ymm6, ymm14, 4
vpblendd ymm6, ymm6, ymm7, 170
vmovdqu ymm11, YMMWORD PTR [r8+704]
vpaddd ymm0, ymm10, ymm3
vpsubd ymm10, ymm10, ymm3
vpslldq ymm7, ymm7, 4
vpshufd ymm3, ymm4, 245
vpmuldq ymm4, ymm6, ymm4
vpshufd ymm4, ymm4, 245
vpblendd ymm14, ymm14, ymm7, 170
vpsubd ymm1, ymm1, ymm13
vpunpckldq ymm13, ymm0, ymm10
vpunpckhdq ymm10, ymm0, ymm10
vpshufd ymm0, ymm6, 245
vpmuldq ymm0, ymm0, ymm3
vpaddd ymm3, ymm2, ymm5
vpblendd ymm4, ymm4, ymm0, 170
vpmulld ymm9, ymm6, ymm9
vpsubd ymm2, ymm2, ymm5
vperm2i128 ymm5, ymm13, ymm10, 32
vperm2i128 ymm10, ymm13, ymm10, 49
vmovdqu YMMWORD PTR [rdx+0], ymm5
vmovdqu ymm5, YMMWORD PTR [r8+672]
vpsrldq ymm13, ymm3, 4
vmovdqu YMMWORD PTR [rdx+32], ymm10
vpmulld ymm4, ymm4, ymm15
vpblendd ymm13, ymm13, ymm2, 170
vpsubd ymm4, ymm9, ymm4
vpshufd ymm9, ymm11, 245
vpmuldq ymm11, ymm13, ymm11
vpshufd ymm10, ymm13, 245
vpmuldq ymm9, ymm10, ymm9
vpsubd ymm10, ymm8, ymm1
vpaddd ymm1, ymm8, ymm1
vpmulld ymm13, ymm13, ymm5
vpshufd ymm11, ymm11, 245
vpslldq ymm2, ymm2, 4
vpunpckldq ymm5, ymm1, ymm10
vpblendd ymm3, ymm3, ymm2, 170
vpunpckhdq ymm10, ymm1, ymm10
vperm2i128 ymm1, ymm5, ymm10, 32
vperm2i128 ymm10, ymm5, ymm10, 49
vpblendd ymm11, ymm11, ymm9, 170
vpmulld ymm11, ymm11, ymm15
vmovdqu YMMWORD PTR [rdx+96], ymm10
vmovdqu YMMWORD PTR [rdx+64], ymm1
vpsubd ymm11, ymm13, ymm11
vpsubd ymm13, ymm14, ymm4
vpaddd ymm4, ymm14, ymm4
vpunpckldq ymm14, ymm4, ymm13
vpunpckhdq ymm4, ymm4, ymm13
vperm2i128 ymm13, ymm14, ymm4, 32
vperm2i128 ymm4, ymm14, ymm4, 49
vmovdqu YMMWORD PTR [rdx+160], ymm4
vmovdqu YMMWORD PTR [rdx+128], ymm13
vpaddd ymm13, ymm3, ymm11
vpsubd ymm11, ymm3, ymm11
vpunpckhdq ymm3, ymm13, ymm11
vpunpckldq ymm13, ymm13, ymm11
vperm2i128 ymm11, ymm13, ymm3, 49
vperm2i128 ymm3, ymm13, ymm3, 32
vmovdqu YMMWORD PTR [rdx+224], ymm11
vmovdqu YMMWORD PTR [rdx+192], ymm3
add rdx,256
add r8,736
sub rcx,1
jne f26zu_b
vzeroupper
ret
.globl f26z
.p2align 6
f26z:
lea r9,[rip+f26z_t]
vmovdqu ymm15,[r9]
mov rdx,rdi
mov ecx,8
f26z_a:
vmovdqu ymm0, YMMWORD PTR [rdx+768]
vmovdqu ymm1, YMMWORD PTR [r9+96]
vmovdqu ymm2, YMMWORD PTR [rdx+512]
vmovdqu ymm3, YMMWORD PTR [rdx+256]
vmovdqu ymm4, YMMWORD PTR [r9+128]
vmovdqu ymm5, YMMWORD PTR [r9+160]
vpmuldq ymm6, ymm0, ymm1
vpshufd ymm6, ymm6, 245
vpshufd ymm7, ymm0, 245
vpmuldq ymm7, ymm7, ymm1
vpblendd ymm6, ymm6, ymm7, 170
vpmulld ymm6, ymm6, ymm15
vpshufd ymm7, ymm1, 245
vpmulld ymm0, ymm0, ymm7
vpmuldq ymm8, ymm2, ymm1
vmovdqu ymm9, YMMWORD PTR [rdx+0]
vpsubd ymm6, ymm0, ymm6
vpshufd ymm0, ymm2, 245
vpshufd ymm8, ymm8, 245
vpmuldq ymm1, ymm0, ymm1
vpmulld ymm2, ymm2, ymm7
vpblendd ymm1, ymm8, ymm1, 170
vpmulld ymm1, ymm1, ymm15
vpshufd ymm8, ymm4, 245
vpshufd ymm7, ymm5, 245
vpsubd ymm0, ymm3, ymm6
vpaddd ymm3, ymm3, ymm6
vpmulld ymm7, ymm0, ymm7
vpsubd ymm2, ymm2, ymm1
vpmulld ymm8, ymm3, ymm8
vpmuldq ymm1, ymm0, ymm5
vpshufd ymm0, ymm0, 245
vpmuldq ymm0, ymm0, ymm5
vpshufd ymm1, ymm1, 245
vpmuldq ymm5, ymm3, ymm4
vpshufd ymm3, ymm3, 245
vpmuldq ymm4, ymm3, ymm4
vpshufd ymm5, ymm5, 245
vpblendd ymm4, ymm5, ymm4, 170
vpblendd ymm1, ymm1, ymm0, 170
vpmulld ymm1, ymm1, ymm15
vpmulld ymm4, ymm4, ymm15
vpsubd ymm4, ymm8, ymm4
vpsubd ymm1, ymm7, ymm1
vpsubd ymm7, ymm9, ymm2
vpaddd ymm2, ymm9, ymm2
vpaddd ymm9, ymm7, ymm1
vpsubd ymm7, ymm7, ymm1
vmovdqu YMMWORD PTR [rdx+768], ymm7
vmovdqu YMMWORD PTR [rdx+512], ymm9
vpaddd ymm9, ymm2, ymm4
vmovdqu YMMWORD PTR [rdx+0], ymm9
vpsubd ymm2, ymm2, ymm4
vmovdqu YMMWORD PTR [rdx+256], ymm2
add rdx,32
sub rcx,1
jne f26z_a
mov rdx,rdi
lea r8,[r9+192]
mov ecx,4
f26z_b:
vmovdqu ymm0, YMMWORD PTR [rdx+224]
vmovdqu ymm1, YMMWORD PTR [r8+0]
vmovdqu ymm2, YMMWORD PTR [rdx+96]
vmovdqu ymm3, YMMWORD PTR [rdx+192]
vmovdqu ymm4, YMMWORD PTR [rdx+160]
vmovdqu ymm5, YMMWORD PTR [r8+32]
vmovdqu ymm6, YMMWORD PTR [r8+64]
vmovdqu ymm7, YMMWORD PTR [rdx+32]
vmovdqu ymm8, YMMWORD PTR [rdx+64]
vmovdqu ymm9, YMMWORD PTR [rdx+128]
vpshufd ymm10, ymm0, 245
vpmuldq ymm11, ymm0, ymm1
vpmuldq ymm10, ymm10, ymm1
vpshufd ymm12, ymm1, 245
vpmulld ymm0, ymm0, ymm12
vpshufd ymm11, ymm11, 245
vpblendd ymm11, ymm11, ymm10, 170
vpmuldq ymm10, ymm4, ymm1
vpshufd ymm13, ymm4, 245
vpmuldq ymm13, ymm13, ymm1
vpmuldq ymm14, ymm3, ymm1
vpmulld ymm4, ymm4, ymm12
vpmulld ymm11, ymm11, ymm15
vpsubd ymm11, ymm0, ymm11
vpshufd ymm0, ymm3, 245
vpmuldq ymm0, ymm0, ymm1
vpmulld ymm3, ymm3, ymm12
vpshufd ymm14, ymm14, 245
vpblendd ymm0, ymm14, ymm0, 170
vpshufd ymm10, ymm10, 245
vpshufd ymm14, ymm5, 245
vpblendd ymm13, ymm10, ymm13, 170
vpmulld ymm12, ymm9, ymm12
vpmulld ymm13, ymm13, ymm15
vpshufd ymm10, ymm9, 245
vpmuldq ymm9, ymm9, ymm1
vpmuldq ymm1, ymm10, ymm1
vpmulld ymm0, ymm0, ymm15
vmovdqu ymm10, YMMWORD PTR [rdx+0]
vpsubd ymm13, ymm4, ymm13
vpsubd ymm0, ymm3, ymm0
vpshufd ymm9, ymm9, 245
vpblendd ymm9, ymm9, ymm1, 170
vpshufd ymm1, ymm6, 245
vpsubd ymm3, ymm2, ymm11
vpaddd ymm2, ymm2, ymm11
vmovdqu ymm11, YMMWORD PTR [r8+96]
vpmulld ymm9, ymm9, ymm15
vpmuldq ymm4, ymm2, ymm5
vpsubd ymm9, ymm12, ymm9
vpshufd ymm12, ymm2, 245
vpmuldq ymm12, ymm12, ymm5
vpmulld ymm2, ymm2, ymm14
vpshufd ymm4, ymm4, 245
vpblendd ymm12, ymm4, ymm12, 170
vpshufd ymm4, ymm3, 245
vpmuldq ymm4, ymm4, ymm6
vpmulld ymm12, ymm12, ymm15
vpsubd ymm12, ymm2, ymm12
vpmuldq ymm2, ymm3, ymm6
vpmulld ymm3, ymm3, ymm1
vpshufd ymm2, ymm2, 245
vpblendd ymm2, ymm2, ymm4, 170
vpaddd ymm4, ymm7, ymm13
vpsubd ymm7, ymm7, ymm13
vpsubd ymm13, ymm8, ymm0
vpaddd ymm8, ymm8, ymm0
vmovdqu ymm0, YMMWORD PTR [r8+128]
vpmulld ymm14, ymm8, ymm14
vpmulld ymm1, ymm13, ymm1
vpmulld ymm2, ymm2, ymm15
vpsubd ymm2, ymm3, ymm2
vpshufd ymm3, ymm8, 245
vpmuldq ymm8, ymm8, ymm5
vpmuldq ymm3, ymm3, ymm5
vmovdqu ymm5, YMMWORD PTR [r8+160]
vpshufd ymm8, ymm8, 245
vpblendd ymm8, ymm8, ymm3, 170
vpshufd ymm3, ymm13, 245
vpmuldq ymm13, ymm13, ymm6
vpmuldq ymm6, ymm3, ymm6
vmovdqu ymm3, YMMWORD PTR [r8+192]
vpshufd ymm13, ymm13, 245
vpblendd ymm13, ymm13, ymm6, 170
vpmulld ymm8, ymm8, ymm15
vpsubd ymm6, ymm10, ymm9
vpaddd ymm10, ymm10, ymm9
vpsubd ymm9, ymm4, ymm12
vpaddd ymm12, ymm4, ymm12
vpsubd ymm8, ymm14, ymm8
vpaddd ymm14, ymm7, ymm2
vpsubd ymm7, ymm7, ymm2
vpmulld ymm13, ymm13, ymm15
vpshufd ymm2, ymm12, 245
vpmuldq ymm2, ymm2, ymm11
vpshufd ymm4, ymm9, 245
vpmuldq ymm4, ymm4, ymm0
vpsubd ymm13, ymm1, ymm13
vpmuldq ymm1, ymm12, ymm11
vpshufd ymm11, ymm11, 245
vpmulld ymm12, ymm12, ymm11
vpshufd ymm1, ymm1, 245
vpmuldq ymm11, ymm9, ymm0
vpshufd ymm0, ymm0, 245
vpmulld ymm0, ymm9, ymm0
vpmuldq ymm9, ymm14, ymm5
vpblendd ymm2, ymm1, ymm2, 170
vpmuldq ymm1, ymm7, ymm3
vpshufd ymm9, ymm9, 245
vpshufd ymm11, ymm11, 245
vpblendd ymm4, ymm11, ymm4, 170
vpshufd ymm11, ymm14, 245
vpmuldq ymm11, ymm11, ymm5
vpshufd ymm5, ymm5, 245
vpmulld ymm2, ymm2, ymm15
vpmulld ymm5, ymm14, ymm5
vpblendd ymm9, ymm9, ymm11, 170
vpsubd ymm2, ymm12, ymm2
vpshufd ymm1, ymm1, 245
vpmulld ymm4, ymm4, ymm15
vpshufd ymm12, ymm7, 245
vpmuldq ymm12, ymm12, ymm3
vpshufd ymm3, ymm3, 245
vpmulld ymm9, ymm9, ymm15
vpmulld ymm7, ymm7, ymm3
vpsubd ymm4, ymm0, ymm4
vpblendd ymm1, ymm1, ymm12, 170
vpaddd ymm12, ymm10, ymm8
vpsubd ymm10, ymm10, ymm8
vpsubd ymm8, ymm6, ymm13
vpaddd ymm6, ymm6, ymm13
vpmulld ymm1, ymm1, ymm15
vpsubd ymm13, ymm12, ymm2
vpaddd ymm2, ymm12, ymm2
vmovdqu ymm12, YMMWORD PTR [r8+224]
vpsubd ymm5, ymm5, ymm9
vpsubd ymm9, ymm10, ymm4
vpaddd ymm10, ymm10, ymm4
vpsubd ymm1, ymm7, ymm1
vperm2i128 ymm7, ymm2, ymm13, 49
vperm2i128 ymm2, ymm2, ymm13, 32
vpaddd ymm13, ymm6, ymm5
vpsubd ymm5, ymm6, ymm5
vmovdqu ymm6, YMMWORD PTR [r8+352]
vpsubd ymm4, ymm8, ymm1
vpaddd ymm1, ymm8, ymm1
vpshufd ymm8, ymm7, 245
vperm2i128 ymm0, ymm10, ymm9, 49
vperm2i128 ymm10, ymm10, ymm9, 32
vpmuldq ymm8, ymm8, ymm12
vpmuldq ymm9, ymm7, ymm12
vpshufd ymm12, ymm12, 245
vmovdqu ymm3, YMMWORD PTR [r8+480]
vpmulld ymm12, ymm7, ymm12
vmovdqu ymm7, YMMWORD PTR [r8+256]
vpshufd ymm9, ymm9, 245
vpblendd ymm9, ymm9, ymm8, 170
vpshufd ymm8, ymm0, 245
vpmuldq ymm8, ymm8, ymm6
vperm2i128 ymm11, ymm13, ymm5, 49
vperm2i128 ymm5, ymm13, ymm5, 32
vpmuldq ymm13, ymm0, ymm6
vpmulld ymm9, ymm9, ymm15
vpshufd ymm6, ymm6, 245
vmovdqu ymm14, YMMWORD PTR [r8+384]
vpmulld ymm0, ymm0, ymm6
vpsubd ymm12, ymm12, ymm9
vmovdqu ymm9, YMMWORD PTR [r8+608]
vpshufd ymm13, ymm13, 245
vpshufd ymm6, ymm11, 245
vpblendd ymm8, ymm13, ymm8, 170
vpmuldq ymm6, ymm6, ymm3
vpmulld ymm8, ymm8, ymm15
vpmuldq ymm13, ymm11, ymm3
vpshufd ymm3, ymm3, 245
vpmulld ymm3, ymm11, ymm3
vperm2i128 ymm11, ymm1, ymm4, 49
vpshufd ymm13, ymm13, 245
vpblendd ymm13, ymm13, ymm6, 170
vperm2i128 ymm1, ymm1, ymm4, 32
vpsubd ymm8, ymm0, ymm8
vpaddd ymm0, ymm2, ymm12
vpsubd ymm2, ymm2, ymm12
vpshufd ymm12, ymm7, 245
vpunpckhqdq ymm4, ymm0, ymm2
vpmulld ymm13, ymm13, ymm15
vpunpcklqdq ymm0, ymm0, ymm2
vpmulld ymm12, ymm4, ymm12
vpmuldq ymm2, ymm4, ymm7
vpshufd ymm4, ymm4, 245
vpmuldq ymm7, ymm4, ymm7
vmovdqu ymm4, YMMWORD PTR [r8+512]
vpsubd ymm3, ymm3, ymm13
vmovdqu ymm13, YMMWORD PTR [r8+320]
vpshufd ymm2, ymm2, 245
vpblendd ymm2, ymm2, ymm7, 170
vpsubd ymm7, ymm10, ymm8
vpaddd ymm8, ymm10, ymm8
vpmuldq ymm10, ymm11, ymm9
vpshufd ymm6, ymm11, 245
vpmuldq ymm6, ymm6, ymm9
vpshufd ymm9, ymm9, 245
vpmulld ymm2, ymm2, ymm15
vpshufd ymm10, ymm10, 245
vpmulld ymm11, ymm11, ymm9
vpunpckhqdq ymm9, ymm8, ymm7
vpblendd ymm6, ymm10, ymm6, 170
vpunpcklqdq ymm7, ymm8, ymm7
vpmuldq ymm8, ymm9, ymm14
vpshufd ymm10, ymm9, 245
vpmuldq ymm10, ymm10, ymm14
vpshufd ymm14, ymm14, 245
vpmulld ymm9, ymm9, ymm14
vpsubd ymm12, ymm12, ymm2
vpshufd ymm8, ymm8, 245
vpblendd ymm8, ymm8, ymm10, 170
vpmulld ymm6, ymm6, ymm15
vpaddd ymm10, ymm5, ymm3
vpsubd ymm5, ymm5, ymm3
vpmulld ymm8, ymm8, ymm15
vmovdqu ymm3, YMMWORD PTR [r8+288]
vpsubd ymm11, ymm11, ymm6
vmovdqu ymm6, YMMWORD PTR [r8+640]
vpunpckhqdq ymm2, ymm10, ymm5
vpunpcklqdq ymm5, ymm10, ymm5
vpaddd ymm10, ymm0, ymm12
vpsubd ymm12, ymm0, ymm12
vmovdqu ymm0, YMMWORD PTR [r9+32]
vpmuldq ymm14, ymm2, ymm4
vpsubd ymm8, ymm9, ymm8
vpshufd ymm9, ymm2, 245
vpmuldq ymm9, ymm9, ymm4
vpshufd ymm4, ymm4, 245
vpmulld ymm4, ymm2, ymm4
vpsrldq ymm2, ymm10, 4
vpblendd ymm2, ymm2, ymm12, 170
vpshufd ymm14, ymm14, 245
vpblendd ymm14, ymm14, ymm9, 170
vpslldq ymm12, ymm12, 4
vmovdqu ymm9, YMMWORD PTR [r8+448]
vpblendd ymm12, ymm10, ymm12, 170
vpshufd ymm10, ymm13, 245
vpmuldq ymm13, ymm2, ymm13
vpmulld ymm3, ymm2, ymm3
vpshufd ymm2, ymm2, 245
vpmuldq ymm2, ymm2, ymm10
vpmulld ymm14, ymm14, ymm15
vmovdqu ymm10, YMMWORD PTR [r9+64]
vpshufd ymm13, ymm13, 245
vpblendd ymm13, ymm13, ymm2, 170
vpaddd ymm2, ymm7, ymm8
vpsubd ymm8, ymm7, ymm8
vpaddd ymm7, ymm1, ymm11
vpsubd ymm1, ymm1, ymm11
vpsubd ymm4, ymm4, ymm14
vmovdqu ymm14, YMMWORD PTR [r8+416]
vpsrldq ymm11, ymm2, 4
vpblendd ymm11, ymm11, ymm8, 170
vpmulld ymm13, ymm13, ymm15
vpslldq ymm8, ymm8, 4
vpblendd ymm2, ymm2, ymm8, 170
vpunpckhqdq ymm8, ymm7, ymm1
vpsubd ymm13, ymm3, ymm13
vmovdqu ymm3, YMMWORD PTR [r8+576]
vpunpcklqdq ymm7, ymm7, ymm1
vpshufd ymm1, ymm9, 245
vpmuldq ymm9, ymm11, ymm9
vpshufd ymm9, ymm9, 245
vpmulld ymm14, ymm11, ymm14
vpshufd ymm11, ymm11, 245
vpmuldq ymm1, ymm11, ymm1
vpmuldq ymm11, ymm8, ymm6
vpshufd ymm11, ymm11, 245
vpblendd ymm9, ymm9, ymm1, 170
vpshufd ymm1, ymm8, 245
vpmuldq ymm1, ymm1, ymm6
vpshufd ymm6, ymm6, 245
vpmulld ymm8, ymm8, ymm6
vpaddd ymm6, ymm5, ymm4
vpblendd ymm11, ymm11, ymm1, 170
vpsubd ymm4, ymm5, ymm4
vpsubd ymm5, ymm12, ymm13
vpaddd ymm13, ymm12, ymm13
vpaddd ymm5, ymm5, ymm0
vpaddd ymm13, ymm13, ymm0
vpmulld ymm9, ymm9, ymm15
vpmulld ymm11, ymm11, ymm15
vpsrldq ymm12, ymm6, 4
vpblendd ymm12, ymm12, ymm4, 170
vmovdqu ymm1, YMMWORD PTR [r8+544]
vpsubd ymm9, ymm14, ymm9
vpsrld ymm14, ymm13, 23
vpsubd ymm11, ymm8, ymm11
vpand ymm13, ymm13, ymm10
vpmaddwd ymm14, ymm14, ymm15
vpsubd ymm13, ymm13, ymm14
vpsrld ymm14, ymm5, 23
vpand ymm5, ymm5, ymm10
vmovdqu ymm8, YMMWORD PTR [r8+704]
vpmaddwd ymm14, ymm14, ymm15
vpsubd ymm5, ymm5, ymm14
vpmuldq ymm14, ymm12, ymm3
vpshufd ymm3, ymm3, 245
vpslldq ymm4, ymm4, 4
vpshufd ymm14, ymm14, 245
vpblendd ymm4, ymm6, ymm4, 170
vpshufd ymm6, ymm12, 245
vpmuldq ymm6, ymm6, ymm3
vpmulld ymm12, ymm12, ymm1
vpblendd ymm14, ymm14, ymm6, 170
vpsubd ymm6, ymm13, ymm15
vpminud ymm13, ymm13, ymm6
vpsubd ymm6, ymm7, ymm11
vpaddd ymm11, ymm7, ymm11
vpaddd ymm7, ymm2, ymm9
vpaddd ymm7, ymm7, ymm0
vpsubd ymm9, ymm2, ymm9
vpaddd ymm9, ymm9, ymm0
vpsubd ymm2, ymm5, ymm15
vpminud ymm5, ymm5, ymm2
vpmulld ymm14, ymm14, ymm15
vpsrldq ymm2, ymm11, 4
vpblendd ymm2, ymm2, ymm6, 170
vmovdqu ymm1, YMMWORD PTR [r8+672]
vpsrld ymm3, ymm7, 23
vpmaddwd ymm3, ymm3, ymm15
vpand ymm7, ymm7, ymm10
vpslldq ymm6, ymm6, 4
vpsubd ymm7, ymm7, ymm3
vpsubd ymm14, ymm12, ymm14
vpunpckhdq ymm12, ymm13, ymm5
vpunpckldq ymm5, ymm13, ymm5
vpshufd ymm13, ymm8, 245
vpmuldq ymm8, ymm2, ymm8
vpblendd ymm6, ymm11, ymm6, 170
vpsrld ymm11, ymm9, 23
vpand ymm9, ymm9, ymm10
vpmaddwd ymm11, ymm11, ymm15
vpsubd ymm9, ymm9, ymm11
vpshufd ymm8, ymm8, 245
vperm2i128 ymm11, ymm5, ymm12, 32
vperm2i128 ymm5, ymm5, ymm12, 49
vpshufd ymm12, ymm2, 245
vpmuldq ymm12, ymm12, ymm13
vpaddd ymm13, ymm4, ymm14
vpmulld ymm2, ymm2, ymm1
vpsubd ymm14, ymm4, ymm14
vpaddd ymm13, ymm13, ymm0
vmovdqu YMMWORD PTR [rdx+32], ymm5
vmovdqu YMMWORD PTR [rdx+0], ymm11
vpaddd ymm14, ymm14, ymm0
vpblendd ymm12, ymm8, ymm12, 170
vpsubd ymm8, ymm9, ymm15
vpminud ymm8, ymm9, ymm8
vpsubd ymm9, ymm7, ymm15
vpminud ymm9, ymm7, ymm9
vpsrld ymm7, ymm13, 23
vpmulld ymm12, ymm12, ymm15
vpmaddwd ymm7, ymm7, ymm15
vpand ymm13, ymm13, ymm10
vpsubd ymm7, ymm13, ymm7
vpsubd ymm2, ymm2, ymm12
vpunpckldq ymm12, ymm9, ymm8
vpunpckhdq ymm8, ymm9, ymm8
vpsrld ymm9, ymm14, 23
vpand ymm14, ymm14, ymm10
vpmaddwd ymm9, ymm9, ymm15
vpsubd ymm14, ymm14, ymm9
vperm2i128 ymm9, ymm12, ymm8, 49
vperm2i128 ymm12, ymm12, ymm8, 32
vpsubd ymm8, ymm7, ymm15
vpminud ymm8, ymm7, ymm8
vmovdqu YMMWORD PTR [rdx+96], ymm9
vmovdqu YMMWORD PTR [rdx+64], ymm12
vpaddd ymm12, ymm6, ymm2
vpsubd ymm6, ymm6, ymm2
vpaddd ymm12, ymm12, ymm0
vpaddd ymm6, ymm6, ymm0
vpsubd ymm0, ymm14, ymm15
vpminud ymm0, ymm14, ymm0
vpsrld ymm14, ymm12, 23
vpand ymm12, ymm12, ymm10
vpmaddwd ymm14, ymm14, ymm15
vpand ymm10, ymm6, ymm10
vpsrld ymm6, ymm6, 23
vpsubd ymm12, ymm12, ymm14
vpmaddwd ymm6, ymm6, ymm15
vpsubd ymm6, ymm10, ymm6
vpunpckldq ymm10, ymm8, ymm0
vpunpckhdq ymm8, ymm8, ymm0
vperm2i128 ymm0, ymm10, ymm8, 32
vperm2i128 ymm8, ymm10, ymm8, 49
vpsubd ymm10, ymm12, ymm15
vpminud ymm10, ymm12, ymm10
vpsubd ymm12, ymm6, ymm15
vmovdqu YMMWORD PTR [rdx+160], ymm8
vmovdqu YMMWORD PTR [rdx+128], ymm0
vpminud ymm6, ymm6, ymm12
vpunpckhdq ymm12, ymm10, ymm6
vpunpckldq ymm6, ymm10, ymm6
vperm2i128 ymm10, ymm6, ymm12, 49
vperm2i128 ymm6, ymm6, ymm12, 32
vmovdqu YMMWORD PTR [rdx+192], ymm6
vmovdqu YMMWORD PTR [rdx+224], ymm10
add rdx,256
add r8,736
sub rcx,1
jne f26z_b
vzeroupper
ret
.section .rodata.mb,"a",@progbits
.p2align 6
zt:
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
f35_t:
.long 8380417,8380417,8380417,8380417,8380417,8380417,8380417,8380417
.long 92184587,92184587,92184587,92184587,92184587,92184587,92184587,92184587
.long 8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607
.long 2464201481,4291395073,2464201481,4291395073,2464201481,4291395073,2464201481,4291395073
.long 1929875198,3765607,1929875198,3765607,1929875198,3765607,1929875198,3765607
.long 1927777021,3761513,1927777021,3761513,1927777021,3761513,1927777021,3761513
.long 2654200252,4291765802,2654200252,4291765802,2654200252,4291765802,2654200252,4291765802
.long 2817056488,4292083570,2817056488,4292083570,2817056488,4292083570,2817056488,4292083570
.long 2682805976,4291821618,2682805976,4291821618,2682805976,4291821618,2682805976,4291821618
.long 2654233052,4291765866,2654233052,4291765866,2654233052,4291765866,2654233052,4291765866
.long 3986604501,4294365613,3986604501,4294365613,3986604501,4294365613,3986604501,4294365613
.long 2567661992,4291596947,2567661992,4291596947,2567661992,4291596947,2567661992,4291596947
.long 2212650896,4290904243,2212650896,4290904243,2212650896,4290904243,2212650896,4290904243
.long 1846138265,3602218,1846138265,3602218,1631226336,3182878,1631226336,3182878
.long 1574918427,3073009,654783359,1277625,2944286257,4292331823,1974159335,3852015
.long 1753,4293031876,4292307771,4293511406,2660408,4293187069,4294908148,2772600
.long 898413,3303063718,2931959596,3548823048,1363460238,3382600197,4264653921,1420958686
.long 1404529459,2740543,1404529459,2740543,2456912187,4291380850,2456912187,4291380850
.long 2143979939,4183372,2643277330,4291744489,2695227961,4291845856,4154511429,4294693236
.long 1182243,87208,636927,4291001990,4291010551,4292670899,4291682381,4291250350
.long 605900043,44694137,326425360,2262746275,2267133792,3118062852,2611446954,2390030882
.long 1815525077,3542485,1815525077,3542485,1815525077,3542485,1815525077,3542485
.long 1364982364,2663378,1364982364,2663378,1364982364,2663378,1364982364,2663378
.long 3436726392,4293292681,3436726392,4293292681,3436726392,4293292681,3436726392,4293292681
.long 2700671741,4291856478,2700671741,4291856478,1076973524,2101410,1076973524,2101410
.long 1285853323,2508980,1039411342,2028118,993005454,1937570,2339406602,4291151571
.long 4294939484,822541,1009365,4292513151,4292987799,1596822,4291010352,4291207831
.long 4280713634,421552614,517299994,3037216934,3280474237,818371958,2267031804,2368239876
.long 1898723372,3704823,1898723372,3704823,594436433,1159875,594436433,1159875
.long 1440787840,2811291,2765778258,4291983515,3726339872,4293857780,2131021878,4158088
.long 4293282143,4291556728,2678278,4291198348,4291416290,635956,4294716850,4292511919
.long 3431325663,2547049738,1372618620,2363379834,2475075203,325927722,4166613614,3036585534
.long 1374673747,2682288,1374673747,2682288,1374673747,2682288,1374673747,2682288
.long 2488689264,4291442854,2488689264,4291442854,2488689264,4291442854,2488689264,4291442854
.long 4072478048,4294533171,4072478048,4294533171,4072478048,4294533171,4072478048,4294533171
.long 202001019,394148,202001019,394148,475984260,928749,475984260,928749
.long 783134478,1528066,247357819,482649,588790216,1148858,2776805729,4292005032
.long 4290821032,4293194708,2192938,4293240208,2387513,4291355546,4294698840,4291786840
.long 2170005223,3386515188,1123881663,3409833957,1223601433,2443943877,4157383481,2664982236
.long 561427818,1095468,561427818,1095468,2497946047,4291460916,2497946047,4291460916
.long 4005095517,4294401693,86965173,169688,1262003603,2462444,2586094583,4291632913
.long 3747250,2296099,1239911,4291128817,3195676,2642980,1254190,4294954879
.long 1920467227,1176751719,635454918,2327745167,1637785316,1354528380,642772911,4288603578
.long 1091570561,2129892,1091570561,2129892,1091570561,2129892,1091570561,2129892
.long 346752664,676590,346752664,676590,346752664,676590,346752664,676590
.long 3610299525,4293631360,3610299525,4293631360,3610299525,4293631360,3610299525,4293631360
.long 1061813248,2071829,1061813248,2071829,2235233715,4290948307,2235233715,4290948307
.long 2159672702,4290800871,2507169517,4291478913,1018755525,1987814,2656376329,4291770048
.long 2998219,141835,4294877995,2513018,4293612404,613238,4293657035,4292748829
.long 1536588520,72690498,4249200495,1287922800,3600584567,314284737,3623457973,3158002010
.long 1661512036,3241972,1661512036,3241972,1104976547,2156050,1104976547,2156050
.long 889861155,1736313,120646188,235407,2629261981,4291717142,1669960606,3258457
.long 4294508556,4293045302,4040196,4291495227,2039144,4293087418,4294148535,4292788331
.long 4059862850,3309944549,2070602178,2515530449,1045062172,3331529017,3875351933,3178246802
.long 1929495947,3764867,1929495947,3764867,1929495947,3764867,1929495947,3764867
.long 2640679466,4291739420,2640679466,4291739420,2640679466,4291739420,2640679466,4291739420
.long 878576921,1714295,878576921,1714295,878576921,1714295,878576921,1714295
.long 1750224323,3415069,1750224323,3415069,901666090,1759347,901666090,1759347
.long 2973099031,4292388043,916321552,1787943,3069533161,4292576207,3139418744,4292712569
.long 4293343942,2105286,4292592894,4292933489,586241,4293787683,527981,4292223885
.long 3462997677,1078959975,3078085256,3252640339,300448763,3690415129,270590488,2888967985
.long 3875979746,4294149760,3875979746,4294149760,2463051943,4291392830,2463051943,4291392830
.long 1784632064,3482206,2151221570,4290784381,3628708540,4293667280,3084408998,4292605233
.long 4293490311,1994046,2491325,4293574137,507927,4293779411,4294242492,4293132770
.long 3538011852,1021949428,1276805128,3580972713,260312805,3686175726,3923504936,3354771937
.long 3779781879,4293962057,3779781879,4293962057,3779781879,4293962057,3779781879,4293962057
.long 1257667337,2453983,1257667337,2453983,1257667337,2453983,1257667337,2453983
.long 748618600,1460718,748618600,1460718,748618600,1460718,748618600,1460718
.long 1925356481,3756790,1925356481,3756790,3302869481,4293031497,3302869481,4293031497
.long 3619656758,4293649618,1261461890,2461387,1555941048,3035980,318346816,621164
.long 4291933554,4294628876,2647994,3009748,4292354443,4148469,749577,4290944546
.long 2740173224,4121526901,1357098057,1542497137,2955879016,2126092136,384158533,2233306201
.long 3415010212,4293250308,3415010212,4293250308,2270563444,4291017243,2270563444,4291017243
.long 1999506068,3901472,3666303009,4293740635,1499481951,2925816,1729304568,3374250
.long 3980599,2569011,4293351766,1723229,1665318,2028038,1163598,4291598023
.long 2040058690,1316619236,3467007480,883155599,853476187,1039370342,596344473,2568213443
.long 285697463,557458,285697463,557458,285697463,557458,285697463,557458
.long 3965620171,4294324668,3965620171,4294324668,3965620171,4294324668,3965620171,4294324668
.long 2457603038,4291382198,2457603038,4291382198,2457603038,4291382198,2457603038,4291382198
.long 2810092632,4292069982,2810092632,4292069982,1636082790,3192354,1636082790,3192354
.long 695180180,1356448,2872391672,4292191541,1375177022,2683270,2870837258,4292188508
.long 3994671,4294955417,4293596779,3020393,3363542,214880,545376,4294196855
.long 2047270596,4288879303,3592576747,1547952704,1723816713,110126092,279505433,3900115954
.long 285388938,556856,285388938,556856,1983539117,3870317,1983539117,3870317
.long 2517787501,4291499631,1185330464,2312838,3960163579,4294314021,4059646062,4294508133
.long 3105558,4293863952,508145,4294413578,860144,3430436,140244,4293453144
.long 1591599803,3729503024,260424530,4011186584,440824168,1758099917,71875110,3518963749
.long 3669113561,4293746119,3669113561,4293746119,3669113561,4293746119,3669113561,4293746119
.long 1443016191,2815639,1443016191,2815639,1443016191,2815639,1443016191,2815639
.long 1170414139,2283733,1170414139,2283733,1170414139,2283733,1170414139,2283733
.long 1495136972,2917338,1495136972,2917338,950076368,1853806,950076368,1853806
.long 178766299,348812,4126945056,4294639448,518252220,1011223,3088431102,4292613081
.long 4292782212,3123762,2358373,4292774209,4291952876,4293250482,2926054,4294574589
.long 3175110812,1600929361,1208667171,3171009271,2750075757,3415099387,1499603926,4093704791
.long 1714807468,3345963,1714807468,3345963,952438995,1858416,952438995,1858416
.long 2337919326,4291148669,3309811812,4293045043,3148644265,4292730570,894060583,1744507
.long 4294664291,3531229,4290992811,4291193565,1900052,4294185421,1054478,4294235862
.long 4139677104,1809756372,2258042034,2360928545,973777462,3894256024,540420426,3920107058
.p2align 6
f35i_t:
.long 8380417,8380417,8380417,8380417,8380417,8380417,8380417,8380417
.long 92184587,92184587,92184587,92184587,92184587,92184587,92184587,92184587
.long 8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607
.long 2464201481,4291395073,2464201481,4291395073,2464201481,4291395073,2464201481,4291395073
.long 1929875198,3765607,1929875198,3765607,1929875198,3765607,1929875198,3765607
.long 1927777021,3761513,1927777021,3761513,1927777021,3761513,1927777021,3761513
.long 2654200252,4291765802,2654200252,4291765802,2654200252,4291765802,2654200252,4291765802
.long 2817056488,4292083570,2817056488,4292083570,2817056488,4292083570,2817056488,4292083570
.long 2682805976,4291821618,2682805976,4291821618,2682805976,4291821618,2682805976,4291821618
.long 2654233052,4291765866,2654233052,4291765866,2654233052,4291765866,2654233052,4291765866
.long 3986604501,4294365613,3986604501,4294365613,3986604501,4294365613,3986604501,4294365613
.long 2567661992,4291596947,2567661992,4291596947,2567661992,4291596947,2567661992,4291596947
.long 2212650896,4290904243,2212650896,4290904243,2212650896,4290904243,2212650896,4290904243
.long 1846138265,3602218,1846138265,3602218,1631226336,3182878,1631226336,3182878
.long 1574918427,3073009,654783359,1277625,2944286257,4292331823,1974159335,3852015
.long 1753,4293031876,4292307771,4293511406,2660408,4293187069,4294908148,2772600
.long 898413,3303063718,2931959596,3548823048,1363460238,3382600197,4264653921,1420958686
.long 1404529459,2740543,1404529459,2740543,2456912187,4291380850,2456912187,4291380850
.long 2143979939,4183372,2643277330,4291744489,2695227961,4291845856,4154511429,4294693236
.long 1182243,87208,636927,4291001990,4291010551,4292670899,4291682381,4291250350
.long 605900043,44694137,326425360,2262746275,2267133792,3118062852,2611446954,2390030882
.long 1815525077,3542485,1815525077,3542485,1815525077,3542485,1815525077,3542485
.long 1364982364,2663378,1364982364,2663378,1364982364,2663378,1364982364,2663378
.long 3436726392,4293292681,3436726392,4293292681,3436726392,4293292681,3436726392,4293292681
.long 2700671741,4291856478,2700671741,4291856478,1076973524,2101410,1076973524,2101410
.long 1285853323,2508980,1039411342,2028118,993005454,1937570,2339406602,4291151571
.long 4294939484,822541,1009365,4292513151,4292987799,1596822,4291010352,4291207831
.long 4280713634,421552614,517299994,3037216934,3280474237,818371958,2267031804,2368239876
.long 1898723372,3704823,1898723372,3704823,594436433,1159875,594436433,1159875
.long 1440787840,2811291,2765778258,4291983515,3726339872,4293857780,2131021878,4158088
.long 4293282143,4291556728,2678278,4291198348,4291416290,635956,4294716850,4292511919
.long 3431325663,2547049738,1372618620,2363379834,2475075203,325927722,4166613614,3036585534
.long 1374673747,2682288,1374673747,2682288,1374673747,2682288,1374673747,2682288
.long 2488689264,4291442854,2488689264,4291442854,2488689264,4291442854,2488689264,4291442854
.long 4072478048,4294533171,4072478048,4294533171,4072478048,4294533171,4072478048,4294533171
.long 202001019,394148,202001019,394148,475984260,928749,475984260,928749
.long 783134478,1528066,247357819,482649,588790216,1148858,2776805729,4292005032
.long 4290821032,4293194708,2192938,4293240208,2387513,4291355546,4294698840,4291786840
.long 2170005223,3386515188,1123881663,3409833957,1223601433,2443943877,4157383481,2664982236
.long 561427818,1095468,561427818,1095468,2497946047,4291460916,2497946047,4291460916
.long 4005095517,4294401693,86965173,169688,1262003603,2462444,2586094583,4291632913
.long 3747250,2296099,1239911,4291128817,3195676,2642980,1254190,4294954879
.long 1920467227,1176751719,635454918,2327745167,1637785316,1354528380,642772911,4288603578
.long 1091570561,2129892,1091570561,2129892,1091570561,2129892,1091570561,2129892
.long 346752664,676590,346752664,676590,346752664,676590,346752664,676590
.long 3610299525,4293631360,3610299525,4293631360,3610299525,4293631360,3610299525,4293631360
.long 1061813248,2071829,1061813248,2071829,2235233715,4290948307,2235233715,4290948307
.long 2159672702,4290800871,2507169517,4291478913,1018755525,1987814,2656376329,4291770048
.long 2998219,141835,4294877995,2513018,4293612404,613238,4293657035,4292748829
.long 1536588520,72690498,4249200495,1287922800,3600584567,314284737,3623457973,3158002010
.long 1661512036,3241972,1661512036,3241972,1104976547,2156050,1104976547,2156050
.long 889861155,1736313,120646188,235407,2629261981,4291717142,1669960606,3258457
.long 4294508556,4293045302,4040196,4291495227,2039144,4293087418,4294148535,4292788331
.long 4059862850,3309944549,2070602178,2515530449,1045062172,3331529017,3875351933,3178246802
.long 1929495947,3764867,1929495947,3764867,1929495947,3764867,1929495947,3764867
.long 2640679466,4291739420,2640679466,4291739420,2640679466,4291739420,2640679466,4291739420
.long 878576921,1714295,878576921,1714295,878576921,1714295,878576921,1714295
.long 1750224323,3415069,1750224323,3415069,901666090,1759347,901666090,1759347
.long 2973099031,4292388043,916321552,1787943,3069533161,4292576207,3139418744,4292712569
.long 4293343942,2105286,4292592894,4292933489,586241,4293787683,527981,4292223885
.long 3462997677,1078959975,3078085256,3252640339,300448763,3690415129,270590488,2888967985
.long 3875979746,4294149760,3875979746,4294149760,2463051943,4291392830,2463051943,4291392830
.long 1784632064,3482206,2151221570,4290784381,3628708540,4293667280,3084408998,4292605233
.long 4293490311,1994046,2491325,4293574137,507927,4293779411,4294242492,4293132770
.long 3538011852,1021949428,1276805128,3580972713,260312805,3686175726,3923504936,3354771937
.long 3779781879,4293962057,3779781879,4293962057,3779781879,4293962057,3779781879,4293962057
.long 1257667337,2453983,1257667337,2453983,1257667337,2453983,1257667337,2453983
.long 748618600,1460718,748618600,1460718,748618600,1460718,748618600,1460718
.long 1925356481,3756790,1925356481,3756790,3302869481,4293031497,3302869481,4293031497
.long 3619656758,4293649618,1261461890,2461387,1555941048,3035980,318346816,621164
.long 4291933554,4294628876,2647994,3009748,4292354443,4148469,749577,4290944546
.long 2740173224,4121526901,1357098057,1542497137,2955879016,2126092136,384158533,2233306201
.long 3415010212,4293250308,3415010212,4293250308,2270563444,4291017243,2270563444,4291017243
.long 1999506068,3901472,3666303009,4293740635,1499481951,2925816,1729304568,3374250
.long 3980599,2569011,4293351766,1723229,1665318,2028038,1163598,4291598023
.long 2040058690,1316619236,3467007480,883155599,853476187,1039370342,596344473,2568213443
.long 285697463,557458,285697463,557458,285697463,557458,285697463,557458
.long 3965620171,4294324668,3965620171,4294324668,3965620171,4294324668,3965620171,4294324668
.long 2457603038,4291382198,2457603038,4291382198,2457603038,4291382198,2457603038,4291382198
.long 2810092632,4292069982,2810092632,4292069982,1636082790,3192354,1636082790,3192354
.long 695180180,1356448,2872391672,4292191541,1375177022,2683270,2870837258,4292188508
.long 3994671,4294955417,4293596779,3020393,3363542,214880,545376,4294196855
.long 2047270596,4288879303,3592576747,1547952704,1723816713,110126092,279505433,3900115954
.long 285388938,556856,285388938,556856,1983539117,3870317,1983539117,3870317
.long 2517787501,4291499631,1185330464,2312838,3960163579,4294314021,4059646062,4294508133
.long 3105558,4293863952,508145,4294413578,860144,3430436,140244,4293453144
.long 1591599803,3729503024,260424530,4011186584,440824168,1758099917,71875110,3518963749
.long 3669113561,4293746119,3669113561,4293746119,3669113561,4293746119,3669113561,4293746119
.long 1443016191,2815639,1443016191,2815639,1443016191,2815639,1443016191,2815639
.long 1170414139,2283733,1170414139,2283733,1170414139,2283733,1170414139,2283733
.long 1495136972,2917338,1495136972,2917338,950076368,1853806,950076368,1853806
.long 178766299,348812,4126945056,4294639448,518252220,1011223,3088431102,4292613081
.long 4292782212,3123762,2358373,4292774209,4291952876,4293250482,2926054,4294574589
.long 3175110812,1600929361,1208667171,3171009271,2750075757,3415099387,1499603926,4093704791
.long 1714807468,3345963,1714807468,3345963,952438995,1858416,952438995,1858416
.long 2337919326,4291148669,3309811812,4293045043,3148644265,4292730570,894060583,1744507
.long 4294664291,3531229,4290992811,4291193565,1900052,4294185421,1054478,4294235862
.long 4139677104,1809756372,2258042034,2360928545,973777462,3894256024,540420426,3920107058
.p2align 6
f35z_t:
.long 8380417,8380417,8380417,8380417,8380417,8380417,8380417,8380417
.long 92184587,92184587,92184587,92184587,92184587,92184587,92184587,92184587
.long 8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607
.long 2464201481,4291395073,2464201481,4291395073,2464201481,4291395073,2464201481,4291395073
.long 1929875198,3765607,1929875198,3765607,1929875198,3765607,1929875198,3765607
.long 1927777021,3761513,1927777021,3761513,1927777021,3761513,1927777021,3761513
.long 2654200252,4291765802,2654200252,4291765802,2654200252,4291765802,2654200252,4291765802
.long 2817056488,4292083570,2817056488,4292083570,2817056488,4292083570,2817056488,4292083570
.long 2682805976,4291821618,2682805976,4291821618,2682805976,4291821618,2682805976,4291821618
.long 2654233052,4291765866,2654233052,4291765866,2654233052,4291765866,2654233052,4291765866
.long 3986604501,4294365613,3986604501,4294365613,3986604501,4294365613,3986604501,4294365613
.long 2567661992,4291596947,2567661992,4291596947,2567661992,4291596947,2567661992,4291596947
.long 2212650896,4290904243,2212650896,4290904243,2212650896,4290904243,2212650896,4290904243
.long 1846138265,3602218,1846138265,3602218,1631226336,3182878,1631226336,3182878
.long 1574918427,3073009,654783359,1277625,2944286257,4292331823,1974159335,3852015
.long 1753,4293031876,4292307771,4293511406,2660408,4293187069,4294908148,2772600
.long 898413,3303063718,2931959596,3548823048,1363460238,3382600197,4264653921,1420958686
.long 1404529459,2740543,1404529459,2740543,2456912187,4291380850,2456912187,4291380850
.long 2143979939,4183372,2643277330,4291744489,2695227961,4291845856,4154511429,4294693236
.long 1182243,87208,636927,4291001990,4291010551,4292670899,4291682381,4291250350
.long 605900043,44694137,326425360,2262746275,2267133792,3118062852,2611446954,2390030882
.long 1815525077,3542485,1815525077,3542485,1815525077,3542485,1815525077,3542485
.long 1364982364,2663378,1364982364,2663378,1364982364,2663378,1364982364,2663378
.long 3436726392,4293292681,3436726392,4293292681,3436726392,4293292681,3436726392,4293292681
.long 2700671741,4291856478,2700671741,4291856478,1076973524,2101410,1076973524,2101410
.long 1285853323,2508980,1039411342,2028118,993005454,1937570,2339406602,4291151571
.long 4294939484,822541,1009365,4292513151,4292987799,1596822,4291010352,4291207831
.long 4280713634,421552614,517299994,3037216934,3280474237,818371958,2267031804,2368239876
.long 1898723372,3704823,1898723372,3704823,594436433,1159875,594436433,1159875
.long 1440787840,2811291,2765778258,4291983515,3726339872,4293857780,2131021878,4158088
.long 4293282143,4291556728,2678278,4291198348,4291416290,635956,4294716850,4292511919
.long 3431325663,2547049738,1372618620,2363379834,2475075203,325927722,4166613614,3036585534
.long 1374673747,2682288,1374673747,2682288,1374673747,2682288,1374673747,2682288
.long 2488689264,4291442854,2488689264,4291442854,2488689264,4291442854,2488689264,4291442854
.long 4072478048,4294533171,4072478048,4294533171,4072478048,4294533171,4072478048,4294533171
.long 202001019,394148,202001019,394148,475984260,928749,475984260,928749
.long 783134478,1528066,247357819,482649,588790216,1148858,2776805729,4292005032
.long 4290821032,4293194708,2192938,4293240208,2387513,4291355546,4294698840,4291786840
.long 2170005223,3386515188,1123881663,3409833957,1223601433,2443943877,4157383481,2664982236
.long 561427818,1095468,561427818,1095468,2497946047,4291460916,2497946047,4291460916
.long 4005095517,4294401693,86965173,169688,1262003603,2462444,2586094583,4291632913
.long 3747250,2296099,1239911,4291128817,3195676,2642980,1254190,4294954879
.long 1920467227,1176751719,635454918,2327745167,1637785316,1354528380,642772911,4288603578
.long 1091570561,2129892,1091570561,2129892,1091570561,2129892,1091570561,2129892
.long 346752664,676590,346752664,676590,346752664,676590,346752664,676590
.long 3610299525,4293631360,3610299525,4293631360,3610299525,4293631360,3610299525,4293631360
.long 1061813248,2071829,1061813248,2071829,2235233715,4290948307,2235233715,4290948307
.long 2159672702,4290800871,2507169517,4291478913,1018755525,1987814,2656376329,4291770048
.long 2998219,141835,4294877995,2513018,4293612404,613238,4293657035,4292748829
.long 1536588520,72690498,4249200495,1287922800,3600584567,314284737,3623457973,3158002010
.long 1661512036,3241972,1661512036,3241972,1104976547,2156050,1104976547,2156050
.long 889861155,1736313,120646188,235407,2629261981,4291717142,1669960606,3258457
.long 4294508556,4293045302,4040196,4291495227,2039144,4293087418,4294148535,4292788331
.long 4059862850,3309944549,2070602178,2515530449,1045062172,3331529017,3875351933,3178246802
.long 1929495947,3764867,1929495947,3764867,1929495947,3764867,1929495947,3764867
.long 2640679466,4291739420,2640679466,4291739420,2640679466,4291739420,2640679466,4291739420
.long 878576921,1714295,878576921,1714295,878576921,1714295,878576921,1714295
.long 1750224323,3415069,1750224323,3415069,901666090,1759347,901666090,1759347
.long 2973099031,4292388043,916321552,1787943,3069533161,4292576207,3139418744,4292712569
.long 4293343942,2105286,4292592894,4292933489,586241,4293787683,527981,4292223885
.long 3462997677,1078959975,3078085256,3252640339,300448763,3690415129,270590488,2888967985
.long 3875979746,4294149760,3875979746,4294149760,2463051943,4291392830,2463051943,4291392830
.long 1784632064,3482206,2151221570,4290784381,3628708540,4293667280,3084408998,4292605233
.long 4293490311,1994046,2491325,4293574137,507927,4293779411,4294242492,4293132770
.long 3538011852,1021949428,1276805128,3580972713,260312805,3686175726,3923504936,3354771937
.long 3779781879,4293962057,3779781879,4293962057,3779781879,4293962057,3779781879,4293962057
.long 1257667337,2453983,1257667337,2453983,1257667337,2453983,1257667337,2453983
.long 748618600,1460718,748618600,1460718,748618600,1460718,748618600,1460718
.long 1925356481,3756790,1925356481,3756790,3302869481,4293031497,3302869481,4293031497
.long 3619656758,4293649618,1261461890,2461387,1555941048,3035980,318346816,621164
.long 4291933554,4294628876,2647994,3009748,4292354443,4148469,749577,4290944546
.long 2740173224,4121526901,1357098057,1542497137,2955879016,2126092136,384158533,2233306201
.long 3415010212,4293250308,3415010212,4293250308,2270563444,4291017243,2270563444,4291017243
.long 1999506068,3901472,3666303009,4293740635,1499481951,2925816,1729304568,3374250
.long 3980599,2569011,4293351766,1723229,1665318,2028038,1163598,4291598023
.long 2040058690,1316619236,3467007480,883155599,853476187,1039370342,596344473,2568213443
.long 285697463,557458,285697463,557458,285697463,557458,285697463,557458
.long 3965620171,4294324668,3965620171,4294324668,3965620171,4294324668,3965620171,4294324668
.long 2457603038,4291382198,2457603038,4291382198,2457603038,4291382198,2457603038,4291382198
.long 2810092632,4292069982,2810092632,4292069982,1636082790,3192354,1636082790,3192354
.long 695180180,1356448,2872391672,4292191541,1375177022,2683270,2870837258,4292188508
.long 3994671,4294955417,4293596779,3020393,3363542,214880,545376,4294196855
.long 2047270596,4288879303,3592576747,1547952704,1723816713,110126092,279505433,3900115954
.long 285388938,556856,285388938,556856,1983539117,3870317,1983539117,3870317
.long 2517787501,4291499631,1185330464,2312838,3960163579,4294314021,4059646062,4294508133
.long 3105558,4293863952,508145,4294413578,860144,3430436,140244,4293453144
.long 1591599803,3729503024,260424530,4011186584,440824168,1758099917,71875110,3518963749
.long 3669113561,4293746119,3669113561,4293746119,3669113561,4293746119,3669113561,4293746119
.long 1443016191,2815639,1443016191,2815639,1443016191,2815639,1443016191,2815639
.long 1170414139,2283733,1170414139,2283733,1170414139,2283733,1170414139,2283733
.long 1495136972,2917338,1495136972,2917338,950076368,1853806,950076368,1853806
.long 178766299,348812,4126945056,4294639448,518252220,1011223,3088431102,4292613081
.long 4292782212,3123762,2358373,4292774209,4291952876,4293250482,2926054,4294574589
.long 3175110812,1600929361,1208667171,3171009271,2750075757,3415099387,1499603926,4093704791
.long 1714807468,3345963,1714807468,3345963,952438995,1858416,952438995,1858416
.long 2337919326,4291148669,3309811812,4293045043,3148644265,4292730570,894060583,1744507
.long 4294664291,3531229,4290992811,4291193565,1900052,4294185421,1054478,4294235862
.long 4139677104,1809756372,2258042034,2360928545,973777462,3894256024,540420426,3920107058
.p2align 6
f35iu_t:
.long 8380417,8380417,8380417,8380417,8380417,8380417,8380417,8380417
.long 92184587,92184587,92184587,92184587,92184587,92184587,92184587,92184587
.long 8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607
.long 2464201481,4291395073,2464201481,4291395073,2464201481,4291395073,2464201481,4291395073
.long 1929875198,3765607,1929875198,3765607,1929875198,3765607,1929875198,3765607
.long 1927777021,3761513,1927777021,3761513,1927777021,3761513,1927777021,3761513
.long 2654200252,4291765802,2654200252,4291765802,2654200252,4291765802,2654200252,4291765802
.long 2817056488,4292083570,2817056488,4292083570,2817056488,4292083570,2817056488,4292083570
.long 2682805976,4291821618,2682805976,4291821618,2682805976,4291821618,2682805976,4291821618
.long 2654233052,4291765866,2654233052,4291765866,2654233052,4291765866,2654233052,4291765866
.long 3986604501,4294365613,3986604501,4294365613,3986604501,4294365613,3986604501,4294365613
.long 2567661992,4291596947,2567661992,4291596947,2567661992,4291596947,2567661992,4291596947
.long 2212650896,4290904243,2212650896,4290904243,2212650896,4290904243,2212650896,4290904243
.long 1846138265,3602218,1846138265,3602218,1631226336,3182878,1631226336,3182878
.long 1574918427,3073009,654783359,1277625,2944286257,4292331823,1974159335,3852015
.long 1753,4293031876,4292307771,4293511406,2660408,4293187069,4294908148,2772600
.long 898413,3303063718,2931959596,3548823048,1363460238,3382600197,4264653921,1420958686
.long 1404529459,2740543,1404529459,2740543,2456912187,4291380850,2456912187,4291380850
.long 2143979939,4183372,2643277330,4291744489,2695227961,4291845856,4154511429,4294693236
.long 1182243,87208,636927,4291001990,4291010551,4292670899,4291682381,4291250350
.long 605900043,44694137,326425360,2262746275,2267133792,3118062852,2611446954,2390030882
.long 1815525077,3542485,1815525077,3542485,1815525077,3542485,1815525077,3542485
.long 1364982364,2663378,1364982364,2663378,1364982364,2663378,1364982364,2663378
.long 3436726392,4293292681,3436726392,4293292681,3436726392,4293292681,3436726392,4293292681
.long 2700671741,4291856478,2700671741,4291856478,1076973524,2101410,1076973524,2101410
.long 1285853323,2508980,1039411342,2028118,993005454,1937570,2339406602,4291151571
.long 4294939484,822541,1009365,4292513151,4292987799,1596822,4291010352,4291207831
.long 4280713634,421552614,517299994,3037216934,3280474237,818371958,2267031804,2368239876
.long 1898723372,3704823,1898723372,3704823,594436433,1159875,594436433,1159875
.long 1440787840,2811291,2765778258,4291983515,3726339872,4293857780,2131021878,4158088
.long 4293282143,4291556728,2678278,4291198348,4291416290,635956,4294716850,4292511919
.long 3431325663,2547049738,1372618620,2363379834,2475075203,325927722,4166613614,3036585534
.long 1374673747,2682288,1374673747,2682288,1374673747,2682288,1374673747,2682288
.long 2488689264,4291442854,2488689264,4291442854,2488689264,4291442854,2488689264,4291442854
.long 4072478048,4294533171,4072478048,4294533171,4072478048,4294533171,4072478048,4294533171
.long 202001019,394148,202001019,394148,475984260,928749,475984260,928749
.long 783134478,1528066,247357819,482649,588790216,1148858,2776805729,4292005032
.long 4290821032,4293194708,2192938,4293240208,2387513,4291355546,4294698840,4291786840
.long 2170005223,3386515188,1123881663,3409833957,1223601433,2443943877,4157383481,2664982236
.long 561427818,1095468,561427818,1095468,2497946047,4291460916,2497946047,4291460916
.long 4005095517,4294401693,86965173,169688,1262003603,2462444,2586094583,4291632913
.long 3747250,2296099,1239911,4291128817,3195676,2642980,1254190,4294954879
.long 1920467227,1176751719,635454918,2327745167,1637785316,1354528380,642772911,4288603578
.long 1091570561,2129892,1091570561,2129892,1091570561,2129892,1091570561,2129892
.long 346752664,676590,346752664,676590,346752664,676590,346752664,676590
.long 3610299525,4293631360,3610299525,4293631360,3610299525,4293631360,3610299525,4293631360
.long 1061813248,2071829,1061813248,2071829,2235233715,4290948307,2235233715,4290948307
.long 2159672702,4290800871,2507169517,4291478913,1018755525,1987814,2656376329,4291770048
.long 2998219,141835,4294877995,2513018,4293612404,613238,4293657035,4292748829
.long 1536588520,72690498,4249200495,1287922800,3600584567,314284737,3623457973,3158002010
.long 1661512036,3241972,1661512036,3241972,1104976547,2156050,1104976547,2156050
.long 889861155,1736313,120646188,235407,2629261981,4291717142,1669960606,3258457
.long 4294508556,4293045302,4040196,4291495227,2039144,4293087418,4294148535,4292788331
.long 4059862850,3309944549,2070602178,2515530449,1045062172,3331529017,3875351933,3178246802
.long 1929495947,3764867,1929495947,3764867,1929495947,3764867,1929495947,3764867
.long 2640679466,4291739420,2640679466,4291739420,2640679466,4291739420,2640679466,4291739420
.long 878576921,1714295,878576921,1714295,878576921,1714295,878576921,1714295
.long 1750224323,3415069,1750224323,3415069,901666090,1759347,901666090,1759347
.long 2973099031,4292388043,916321552,1787943,3069533161,4292576207,3139418744,4292712569
.long 4293343942,2105286,4292592894,4292933489,586241,4293787683,527981,4292223885
.long 3462997677,1078959975,3078085256,3252640339,300448763,3690415129,270590488,2888967985
.long 3875979746,4294149760,3875979746,4294149760,2463051943,4291392830,2463051943,4291392830
.long 1784632064,3482206,2151221570,4290784381,3628708540,4293667280,3084408998,4292605233
.long 4293490311,1994046,2491325,4293574137,507927,4293779411,4294242492,4293132770
.long 3538011852,1021949428,1276805128,3580972713,260312805,3686175726,3923504936,3354771937
.long 3779781879,4293962057,3779781879,4293962057,3779781879,4293962057,3779781879,4293962057
.long 1257667337,2453983,1257667337,2453983,1257667337,2453983,1257667337,2453983
.long 748618600,1460718,748618600,1460718,748618600,1460718,748618600,1460718
.long 1925356481,3756790,1925356481,3756790,3302869481,4293031497,3302869481,4293031497
.long 3619656758,4293649618,1261461890,2461387,1555941048,3035980,318346816,621164
.long 4291933554,4294628876,2647994,3009748,4292354443,4148469,749577,4290944546
.long 2740173224,4121526901,1357098057,1542497137,2955879016,2126092136,384158533,2233306201
.long 3415010212,4293250308,3415010212,4293250308,2270563444,4291017243,2270563444,4291017243
.long 1999506068,3901472,3666303009,4293740635,1499481951,2925816,1729304568,3374250
.long 3980599,2569011,4293351766,1723229,1665318,2028038,1163598,4291598023
.long 2040058690,1316619236,3467007480,883155599,853476187,1039370342,596344473,2568213443
.long 285697463,557458,285697463,557458,285697463,557458,285697463,557458
.long 3965620171,4294324668,3965620171,4294324668,3965620171,4294324668,3965620171,4294324668
.long 2457603038,4291382198,2457603038,4291382198,2457603038,4291382198,2457603038,4291382198
.long 2810092632,4292069982,2810092632,4292069982,1636082790,3192354,1636082790,3192354
.long 695180180,1356448,2872391672,4292191541,1375177022,2683270,2870837258,4292188508
.long 3994671,4294955417,4293596779,3020393,3363542,214880,545376,4294196855
.long 2047270596,4288879303,3592576747,1547952704,1723816713,110126092,279505433,3900115954
.long 285388938,556856,285388938,556856,1983539117,3870317,1983539117,3870317
.long 2517787501,4291499631,1185330464,2312838,3960163579,4294314021,4059646062,4294508133
.long 3105558,4293863952,508145,4294413578,860144,3430436,140244,4293453144
.long 1591599803,3729503024,260424530,4011186584,440824168,1758099917,71875110,3518963749
.long 3669113561,4293746119,3669113561,4293746119,3669113561,4293746119,3669113561,4293746119
.long 1443016191,2815639,1443016191,2815639,1443016191,2815639,1443016191,2815639
.long 1170414139,2283733,1170414139,2283733,1170414139,2283733,1170414139,2283733
.long 1495136972,2917338,1495136972,2917338,950076368,1853806,950076368,1853806
.long 178766299,348812,4126945056,4294639448,518252220,1011223,3088431102,4292613081
.long 4292782212,3123762,2358373,4292774209,4291952876,4293250482,2926054,4294574589
.long 3175110812,1600929361,1208667171,3171009271,2750075757,3415099387,1499603926,4093704791
.long 1714807468,3345963,1714807468,3345963,952438995,1858416,952438995,1858416
.long 2337919326,4291148669,3309811812,4293045043,3148644265,4292730570,894060583,1744507
.long 4294664291,3531229,4290992811,4291193565,1900052,4294185421,1054478,4294235862
.long 4139677104,1809756372,2258042034,2360928545,973777462,3894256024,540420426,3920107058
.p2align 6
f35zu_t:
.long 8380417,8380417,8380417,8380417,8380417,8380417,8380417,8380417
.long 92184587,92184587,92184587,92184587,92184587,92184587,92184587,92184587
.long 8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607
.long 2464201481,4291395073,2464201481,4291395073,2464201481,4291395073,2464201481,4291395073
.long 1929875198,3765607,1929875198,3765607,1929875198,3765607,1929875198,3765607
.long 1927777021,3761513,1927777021,3761513,1927777021,3761513,1927777021,3761513
.long 2654200252,4291765802,2654200252,4291765802,2654200252,4291765802,2654200252,4291765802
.long 2817056488,4292083570,2817056488,4292083570,2817056488,4292083570,2817056488,4292083570
.long 2682805976,4291821618,2682805976,4291821618,2682805976,4291821618,2682805976,4291821618
.long 2654233052,4291765866,2654233052,4291765866,2654233052,4291765866,2654233052,4291765866
.long 3986604501,4294365613,3986604501,4294365613,3986604501,4294365613,3986604501,4294365613
.long 2567661992,4291596947,2567661992,4291596947,2567661992,4291596947,2567661992,4291596947
.long 2212650896,4290904243,2212650896,4290904243,2212650896,4290904243,2212650896,4290904243
.long 1846138265,3602218,1846138265,3602218,1631226336,3182878,1631226336,3182878
.long 1574918427,3073009,654783359,1277625,2944286257,4292331823,1974159335,3852015
.long 1753,4293031876,4292307771,4293511406,2660408,4293187069,4294908148,2772600
.long 898413,3303063718,2931959596,3548823048,1363460238,3382600197,4264653921,1420958686
.long 1404529459,2740543,1404529459,2740543,2456912187,4291380850,2456912187,4291380850
.long 2143979939,4183372,2643277330,4291744489,2695227961,4291845856,4154511429,4294693236
.long 1182243,87208,636927,4291001990,4291010551,4292670899,4291682381,4291250350
.long 605900043,44694137,326425360,2262746275,2267133792,3118062852,2611446954,2390030882
.long 1815525077,3542485,1815525077,3542485,1815525077,3542485,1815525077,3542485
.long 1364982364,2663378,1364982364,2663378,1364982364,2663378,1364982364,2663378
.long 3436726392,4293292681,3436726392,4293292681,3436726392,4293292681,3436726392,4293292681
.long 2700671741,4291856478,2700671741,4291856478,1076973524,2101410,1076973524,2101410
.long 1285853323,2508980,1039411342,2028118,993005454,1937570,2339406602,4291151571
.long 4294939484,822541,1009365,4292513151,4292987799,1596822,4291010352,4291207831
.long 4280713634,421552614,517299994,3037216934,3280474237,818371958,2267031804,2368239876
.long 1898723372,3704823,1898723372,3704823,594436433,1159875,594436433,1159875
.long 1440787840,2811291,2765778258,4291983515,3726339872,4293857780,2131021878,4158088
.long 4293282143,4291556728,2678278,4291198348,4291416290,635956,4294716850,4292511919
.long 3431325663,2547049738,1372618620,2363379834,2475075203,325927722,4166613614,3036585534
.long 1374673747,2682288,1374673747,2682288,1374673747,2682288,1374673747,2682288
.long 2488689264,4291442854,2488689264,4291442854,2488689264,4291442854,2488689264,4291442854
.long 4072478048,4294533171,4072478048,4294533171,4072478048,4294533171,4072478048,4294533171
.long 202001019,394148,202001019,394148,475984260,928749,475984260,928749
.long 783134478,1528066,247357819,482649,588790216,1148858,2776805729,4292005032
.long 4290821032,4293194708,2192938,4293240208,2387513,4291355546,4294698840,4291786840
.long 2170005223,3386515188,1123881663,3409833957,1223601433,2443943877,4157383481,2664982236
.long 561427818,1095468,561427818,1095468,2497946047,4291460916,2497946047,4291460916
.long 4005095517,4294401693,86965173,169688,1262003603,2462444,2586094583,4291632913
.long 3747250,2296099,1239911,4291128817,3195676,2642980,1254190,4294954879
.long 1920467227,1176751719,635454918,2327745167,1637785316,1354528380,642772911,4288603578
.long 1091570561,2129892,1091570561,2129892,1091570561,2129892,1091570561,2129892
.long 346752664,676590,346752664,676590,346752664,676590,346752664,676590
.long 3610299525,4293631360,3610299525,4293631360,3610299525,4293631360,3610299525,4293631360
.long 1061813248,2071829,1061813248,2071829,2235233715,4290948307,2235233715,4290948307
.long 2159672702,4290800871,2507169517,4291478913,1018755525,1987814,2656376329,4291770048
.long 2998219,141835,4294877995,2513018,4293612404,613238,4293657035,4292748829
.long 1536588520,72690498,4249200495,1287922800,3600584567,314284737,3623457973,3158002010
.long 1661512036,3241972,1661512036,3241972,1104976547,2156050,1104976547,2156050
.long 889861155,1736313,120646188,235407,2629261981,4291717142,1669960606,3258457
.long 4294508556,4293045302,4040196,4291495227,2039144,4293087418,4294148535,4292788331
.long 4059862850,3309944549,2070602178,2515530449,1045062172,3331529017,3875351933,3178246802
.long 1929495947,3764867,1929495947,3764867,1929495947,3764867,1929495947,3764867
.long 2640679466,4291739420,2640679466,4291739420,2640679466,4291739420,2640679466,4291739420
.long 878576921,1714295,878576921,1714295,878576921,1714295,878576921,1714295
.long 1750224323,3415069,1750224323,3415069,901666090,1759347,901666090,1759347
.long 2973099031,4292388043,916321552,1787943,3069533161,4292576207,3139418744,4292712569
.long 4293343942,2105286,4292592894,4292933489,586241,4293787683,527981,4292223885
.long 3462997677,1078959975,3078085256,3252640339,300448763,3690415129,270590488,2888967985
.long 3875979746,4294149760,3875979746,4294149760,2463051943,4291392830,2463051943,4291392830
.long 1784632064,3482206,2151221570,4290784381,3628708540,4293667280,3084408998,4292605233
.long 4293490311,1994046,2491325,4293574137,507927,4293779411,4294242492,4293132770
.long 3538011852,1021949428,1276805128,3580972713,260312805,3686175726,3923504936,3354771937
.long 3779781879,4293962057,3779781879,4293962057,3779781879,4293962057,3779781879,4293962057
.long 1257667337,2453983,1257667337,2453983,1257667337,2453983,1257667337,2453983
.long 748618600,1460718,748618600,1460718,748618600,1460718,748618600,1460718
.long 1925356481,3756790,1925356481,3756790,3302869481,4293031497,3302869481,4293031497
.long 3619656758,4293649618,1261461890,2461387,1555941048,3035980,318346816,621164
.long 4291933554,4294628876,2647994,3009748,4292354443,4148469,749577,4290944546
.long 2740173224,4121526901,1357098057,1542497137,2955879016,2126092136,384158533,2233306201
.long 3415010212,4293250308,3415010212,4293250308,2270563444,4291017243,2270563444,4291017243
.long 1999506068,3901472,3666303009,4293740635,1499481951,2925816,1729304568,3374250
.long 3980599,2569011,4293351766,1723229,1665318,2028038,1163598,4291598023
.long 2040058690,1316619236,3467007480,883155599,853476187,1039370342,596344473,2568213443
.long 285697463,557458,285697463,557458,285697463,557458,285697463,557458
.long 3965620171,4294324668,3965620171,4294324668,3965620171,4294324668,3965620171,4294324668
.long 2457603038,4291382198,2457603038,4291382198,2457603038,4291382198,2457603038,4291382198
.long 2810092632,4292069982,2810092632,4292069982,1636082790,3192354,1636082790,3192354
.long 695180180,1356448,2872391672,4292191541,1375177022,2683270,2870837258,4292188508
.long 3994671,4294955417,4293596779,3020393,3363542,214880,545376,4294196855
.long 2047270596,4288879303,3592576747,1547952704,1723816713,110126092,279505433,3900115954
.long 285388938,556856,285388938,556856,1983539117,3870317,1983539117,3870317
.long 2517787501,4291499631,1185330464,2312838,3960163579,4294314021,4059646062,4294508133
.long 3105558,4293863952,508145,4294413578,860144,3430436,140244,4293453144
.long 1591599803,3729503024,260424530,4011186584,440824168,1758099917,71875110,3518963749
.long 3669113561,4293746119,3669113561,4293746119,3669113561,4293746119,3669113561,4293746119
.long 1443016191,2815639,1443016191,2815639,1443016191,2815639,1443016191,2815639
.long 1170414139,2283733,1170414139,2283733,1170414139,2283733,1170414139,2283733
.long 1495136972,2917338,1495136972,2917338,950076368,1853806,950076368,1853806
.long 178766299,348812,4126945056,4294639448,518252220,1011223,3088431102,4292613081
.long 4292782212,3123762,2358373,4292774209,4291952876,4293250482,2926054,4294574589
.long 3175110812,1600929361,1208667171,3171009271,2750075757,3415099387,1499603926,4093704791
.long 1714807468,3345963,1714807468,3345963,952438995,1858416,952438995,1858416
.long 2337919326,4291148669,3309811812,4293045043,3148644265,4292730570,894060583,1744507
.long 4294664291,3531229,4290992811,4291193565,1900052,4294185421,1054478,4294235862
.long 4139677104,1809756372,2258042034,2360928545,973777462,3894256024,540420426,3920107058
.p2align 6
f26iu_t:
.long 8380417,8380417,8380417,8380417,8380417,8380417,8380417,8380417
.long 92184587,92184587,92184587,92184587,92184587,92184587,92184587,92184587
.long 8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607
.long 2464201481,4291395073,2464201481,4291395073,2464201481,4291395073,2464201481,4291395073
.long 1929875198,3765607,1929875198,3765607,1929875198,3765607,1929875198,3765607
.long 1927777021,3761513,1927777021,3761513,1927777021,3761513,1927777021,3761513
.long 2654200252,4291765802,2654200252,4291765802,2654200252,4291765802,2654200252,4291765802
.long 3986604501,4294365613,3986604501,4294365613,3986604501,4294365613,3986604501,4294365613
.long 1815525077,3542485,1815525077,3542485,1815525077,3542485,1815525077,3542485
.long 2567661992,4291596947,2567661992,4291596947,2567661992,4291596947,2567661992,4291596947
.long 2212650896,4290904243,2212650896,4290904243,2212650896,4290904243,2212650896,4290904243
.long 1364982364,2663378,1364982364,2663378,1364982364,2663378,1364982364,2663378
.long 3436726392,4293292681,3436726392,4293292681,3436726392,4293292681,3436726392,4293292681
.long 1846138265,3602218,1846138265,3602218,1631226336,3182878,1631226336,3182878
.long 1574918427,3073009,654783359,1277625,2944286257,4292331823,1974159335,3852015
.long 1753,4293031876,4292307771,4293511406,2660408,4293187069,4294908148,2772600
.long 898413,3303063718,2931959596,3548823048,1363460238,3382600197,4264653921,1420958686
.long 1404529459,2740543,1404529459,2740543,2456912187,4291380850,2456912187,4291380850
.long 2143979939,4183372,2643277330,4291744489,2695227961,4291845856,4154511429,4294693236
.long 1182243,87208,636927,4291001990,4291010551,4292670899,4291682381,4291250350
.long 605900043,44694137,326425360,2262746275,2267133792,3118062852,2611446954,2390030882
.long 2700671741,4291856478,2700671741,4291856478,1076973524,2101410,1076973524,2101410
.long 1285853323,2508980,1039411342,2028118,993005454,1937570,2339406602,4291151571
.long 4294939484,822541,1009365,4292513151,4292987799,1596822,4291010352,4291207831
.long 4280713634,421552614,517299994,3037216934,3280474237,818371958,2267031804,2368239876
.long 1898723372,3704823,1898723372,3704823,594436433,1159875,594436433,1159875
.long 1440787840,2811291,2765778258,4291983515,3726339872,4293857780,2131021878,4158088
.long 4293282143,4291556728,2678278,4291198348,4291416290,635956,4294716850,4292511919
.long 3431325663,2547049738,1372618620,2363379834,2475075203,325927722,4166613614,3036585534
.long 2817056488,4292083570,2817056488,4292083570,2817056488,4292083570,2817056488,4292083570
.long 1374673747,2682288,1374673747,2682288,1374673747,2682288,1374673747,2682288
.long 1091570561,2129892,1091570561,2129892,1091570561,2129892,1091570561,2129892
.long 2488689264,4291442854,2488689264,4291442854,2488689264,4291442854,2488689264,4291442854
.long 4072478048,4294533171,4072478048,4294533171,4072478048,4294533171,4072478048,4294533171
.long 346752664,676590,346752664,676590,346752664,676590,346752664,676590
.long 3610299525,4293631360,3610299525,4293631360,3610299525,4293631360,3610299525,4293631360
.long 202001019,394148,202001019,394148,475984260,928749,475984260,928749
.long 783134478,1528066,247357819,482649,588790216,1148858,2776805729,4292005032
.long 4290821032,4293194708,2192938,4293240208,2387513,4291355546,4294698840,4291786840
.long 2170005223,3386515188,1123881663,3409833957,1223601433,2443943877,4157383481,2664982236
.long 561427818,1095468,561427818,1095468,2497946047,4291460916,2497946047,4291460916
.long 4005095517,4294401693,86965173,169688,1262003603,2462444,2586094583,4291632913
.long 3747250,2296099,1239911,4291128817,3195676,2642980,1254190,4294954879
.long 1920467227,1176751719,635454918,2327745167,1637785316,1354528380,642772911,4288603578
.long 1061813248,2071829,1061813248,2071829,2235233715,4290948307,2235233715,4290948307
.long 2159672702,4290800871,2507169517,4291478913,1018755525,1987814,2656376329,4291770048
.long 2998219,141835,4294877995,2513018,4293612404,613238,4293657035,4292748829
.long 1536588520,72690498,4249200495,1287922800,3600584567,314284737,3623457973,3158002010
.long 1661512036,3241972,1661512036,3241972,1104976547,2156050,1104976547,2156050
.long 889861155,1736313,120646188,235407,2629261981,4291717142,1669960606,3258457
.long 4294508556,4293045302,4040196,4291495227,2039144,4293087418,4294148535,4292788331
.long 4059862850,3309944549,2070602178,2515530449,1045062172,3331529017,3875351933,3178246802
.long 2682805976,4291821618,2682805976,4291821618,2682805976,4291821618,2682805976,4291821618
.long 1929495947,3764867,1929495947,3764867,1929495947,3764867,1929495947,3764867
.long 3779781879,4293962057,3779781879,4293962057,3779781879,4293962057,3779781879,4293962057
.long 2640679466,4291739420,2640679466,4291739420,2640679466,4291739420,2640679466,4291739420
.long 878576921,1714295,878576921,1714295,878576921,1714295,878576921,1714295
.long 1257667337,2453983,1257667337,2453983,1257667337,2453983,1257667337,2453983
.long 748618600,1460718,748618600,1460718,748618600,1460718,748618600,1460718
.long 1750224323,3415069,1750224323,3415069,901666090,1759347,901666090,1759347
.long 2973099031,4292388043,916321552,1787943,3069533161,4292576207,3139418744,4292712569
.long 4293343942,2105286,4292592894,4292933489,586241,4293787683,527981,4292223885
.long 3462997677,1078959975,3078085256,3252640339,300448763,3690415129,270590488,2888967985
.long 3875979746,4294149760,3875979746,4294149760,2463051943,4291392830,2463051943,4291392830
.long 1784632064,3482206,2151221570,4290784381,3628708540,4293667280,3084408998,4292605233
.long 4293490311,1994046,2491325,4293574137,507927,4293779411,4294242492,4293132770
.long 3538011852,1021949428,1276805128,3580972713,260312805,3686175726,3923504936,3354771937
.long 1925356481,3756790,1925356481,3756790,3302869481,4293031497,3302869481,4293031497
.long 3619656758,4293649618,1261461890,2461387,1555941048,3035980,318346816,621164
.long 4291933554,4294628876,2647994,3009748,4292354443,4148469,749577,4290944546
.long 2740173224,4121526901,1357098057,1542497137,2955879016,2126092136,384158533,2233306201
.long 3415010212,4293250308,3415010212,4293250308,2270563444,4291017243,2270563444,4291017243
.long 1999506068,3901472,3666303009,4293740635,1499481951,2925816,1729304568,3374250
.long 3980599,2569011,4293351766,1723229,1665318,2028038,1163598,4291598023
.long 2040058690,1316619236,3467007480,883155599,853476187,1039370342,596344473,2568213443
.long 2654233052,4291765866,2654233052,4291765866,2654233052,4291765866,2654233052,4291765866
.long 285697463,557458,285697463,557458,285697463,557458,285697463,557458
.long 3669113561,4293746119,3669113561,4293746119,3669113561,4293746119,3669113561,4293746119
.long 3965620171,4294324668,3965620171,4294324668,3965620171,4294324668,3965620171,4294324668
.long 2457603038,4291382198,2457603038,4291382198,2457603038,4291382198,2457603038,4291382198
.long 1443016191,2815639,1443016191,2815639,1443016191,2815639,1443016191,2815639
.long 1170414139,2283733,1170414139,2283733,1170414139,2283733,1170414139,2283733
.long 2810092632,4292069982,2810092632,4292069982,1636082790,3192354,1636082790,3192354
.long 695180180,1356448,2872391672,4292191541,1375177022,2683270,2870837258,4292188508
.long 3994671,4294955417,4293596779,3020393,3363542,214880,545376,4294196855
.long 2047270596,4288879303,3592576747,1547952704,1723816713,110126092,279505433,3900115954
.long 285388938,556856,285388938,556856,1983539117,3870317,1983539117,3870317
.long 2517787501,4291499631,1185330464,2312838,3960163579,4294314021,4059646062,4294508133
.long 3105558,4293863952,508145,4294413578,860144,3430436,140244,4293453144
.long 1591599803,3729503024,260424530,4011186584,440824168,1758099917,71875110,3518963749
.long 1495136972,2917338,1495136972,2917338,950076368,1853806,950076368,1853806
.long 178766299,348812,4126945056,4294639448,518252220,1011223,3088431102,4292613081
.long 4292782212,3123762,2358373,4292774209,4291952876,4293250482,2926054,4294574589
.long 3175110812,1600929361,1208667171,3171009271,2750075757,3415099387,1499603926,4093704791
.long 1714807468,3345963,1714807468,3345963,952438995,1858416,952438995,1858416
.long 2337919326,4291148669,3309811812,4293045043,3148644265,4292730570,894060583,1744507
.long 4294664291,3531229,4290992811,4291193565,1900052,4294185421,1054478,4294235862
.long 4139677104,1809756372,2258042034,2360928545,973777462,3894256024,540420426,3920107058
.p2align 6
f26zu_t:
.long 8380417,8380417,8380417,8380417,8380417,8380417,8380417,8380417
.long 92184587,92184587,92184587,92184587,92184587,92184587,92184587,92184587
.long 8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607
.long 2464201481,4291395073,2464201481,4291395073,2464201481,4291395073,2464201481,4291395073
.long 1929875198,3765607,1929875198,3765607,1929875198,3765607,1929875198,3765607
.long 1927777021,3761513,1927777021,3761513,1927777021,3761513,1927777021,3761513
.long 2654200252,4291765802,2654200252,4291765802,2654200252,4291765802,2654200252,4291765802
.long 3986604501,4294365613,3986604501,4294365613,3986604501,4294365613,3986604501,4294365613
.long 1815525077,3542485,1815525077,3542485,1815525077,3542485,1815525077,3542485
.long 2567661992,4291596947,2567661992,4291596947,2567661992,4291596947,2567661992,4291596947
.long 2212650896,4290904243,2212650896,4290904243,2212650896,4290904243,2212650896,4290904243
.long 1364982364,2663378,1364982364,2663378,1364982364,2663378,1364982364,2663378
.long 3436726392,4293292681,3436726392,4293292681,3436726392,4293292681,3436726392,4293292681
.long 1846138265,3602218,1846138265,3602218,1631226336,3182878,1631226336,3182878
.long 1574918427,3073009,654783359,1277625,2944286257,4292331823,1974159335,3852015
.long 1753,4293031876,4292307771,4293511406,2660408,4293187069,4294908148,2772600
.long 898413,3303063718,2931959596,3548823048,1363460238,3382600197,4264653921,1420958686
.long 1404529459,2740543,1404529459,2740543,2456912187,4291380850,2456912187,4291380850
.long 2143979939,4183372,2643277330,4291744489,2695227961,4291845856,4154511429,4294693236
.long 1182243,87208,636927,4291001990,4291010551,4292670899,4291682381,4291250350
.long 605900043,44694137,326425360,2262746275,2267133792,3118062852,2611446954,2390030882
.long 2700671741,4291856478,2700671741,4291856478,1076973524,2101410,1076973524,2101410
.long 1285853323,2508980,1039411342,2028118,993005454,1937570,2339406602,4291151571
.long 4294939484,822541,1009365,4292513151,4292987799,1596822,4291010352,4291207831
.long 4280713634,421552614,517299994,3037216934,3280474237,818371958,2267031804,2368239876
.long 1898723372,3704823,1898723372,3704823,594436433,1159875,594436433,1159875
.long 1440787840,2811291,2765778258,4291983515,3726339872,4293857780,2131021878,4158088
.long 4293282143,4291556728,2678278,4291198348,4291416290,635956,4294716850,4292511919
.long 3431325663,2547049738,1372618620,2363379834,2475075203,325927722,4166613614,3036585534
.long 2817056488,4292083570,2817056488,4292083570,2817056488,4292083570,2817056488,4292083570
.long 1374673747,2682288,1374673747,2682288,1374673747,2682288,1374673747,2682288
.long 1091570561,2129892,1091570561,2129892,1091570561,2129892,1091570561,2129892
.long 2488689264,4291442854,2488689264,4291442854,2488689264,4291442854,2488689264,4291442854
.long 4072478048,4294533171,4072478048,4294533171,4072478048,4294533171,4072478048,4294533171
.long 346752664,676590,346752664,676590,346752664,676590,346752664,676590
.long 3610299525,4293631360,3610299525,4293631360,3610299525,4293631360,3610299525,4293631360
.long 202001019,394148,202001019,394148,475984260,928749,475984260,928749
.long 783134478,1528066,247357819,482649,588790216,1148858,2776805729,4292005032
.long 4290821032,4293194708,2192938,4293240208,2387513,4291355546,4294698840,4291786840
.long 2170005223,3386515188,1123881663,3409833957,1223601433,2443943877,4157383481,2664982236
.long 561427818,1095468,561427818,1095468,2497946047,4291460916,2497946047,4291460916
.long 4005095517,4294401693,86965173,169688,1262003603,2462444,2586094583,4291632913
.long 3747250,2296099,1239911,4291128817,3195676,2642980,1254190,4294954879
.long 1920467227,1176751719,635454918,2327745167,1637785316,1354528380,642772911,4288603578
.long 1061813248,2071829,1061813248,2071829,2235233715,4290948307,2235233715,4290948307
.long 2159672702,4290800871,2507169517,4291478913,1018755525,1987814,2656376329,4291770048
.long 2998219,141835,4294877995,2513018,4293612404,613238,4293657035,4292748829
.long 1536588520,72690498,4249200495,1287922800,3600584567,314284737,3623457973,3158002010
.long 1661512036,3241972,1661512036,3241972,1104976547,2156050,1104976547,2156050
.long 889861155,1736313,120646188,235407,2629261981,4291717142,1669960606,3258457
.long 4294508556,4293045302,4040196,4291495227,2039144,4293087418,4294148535,4292788331
.long 4059862850,3309944549,2070602178,2515530449,1045062172,3331529017,3875351933,3178246802
.long 2682805976,4291821618,2682805976,4291821618,2682805976,4291821618,2682805976,4291821618
.long 1929495947,3764867,1929495947,3764867,1929495947,3764867,1929495947,3764867
.long 3779781879,4293962057,3779781879,4293962057,3779781879,4293962057,3779781879,4293962057
.long 2640679466,4291739420,2640679466,4291739420,2640679466,4291739420,2640679466,4291739420
.long 878576921,1714295,878576921,1714295,878576921,1714295,878576921,1714295
.long 1257667337,2453983,1257667337,2453983,1257667337,2453983,1257667337,2453983
.long 748618600,1460718,748618600,1460718,748618600,1460718,748618600,1460718
.long 1750224323,3415069,1750224323,3415069,901666090,1759347,901666090,1759347
.long 2973099031,4292388043,916321552,1787943,3069533161,4292576207,3139418744,4292712569
.long 4293343942,2105286,4292592894,4292933489,586241,4293787683,527981,4292223885
.long 3462997677,1078959975,3078085256,3252640339,300448763,3690415129,270590488,2888967985
.long 3875979746,4294149760,3875979746,4294149760,2463051943,4291392830,2463051943,4291392830
.long 1784632064,3482206,2151221570,4290784381,3628708540,4293667280,3084408998,4292605233
.long 4293490311,1994046,2491325,4293574137,507927,4293779411,4294242492,4293132770
.long 3538011852,1021949428,1276805128,3580972713,260312805,3686175726,3923504936,3354771937
.long 1925356481,3756790,1925356481,3756790,3302869481,4293031497,3302869481,4293031497
.long 3619656758,4293649618,1261461890,2461387,1555941048,3035980,318346816,621164
.long 4291933554,4294628876,2647994,3009748,4292354443,4148469,749577,4290944546
.long 2740173224,4121526901,1357098057,1542497137,2955879016,2126092136,384158533,2233306201
.long 3415010212,4293250308,3415010212,4293250308,2270563444,4291017243,2270563444,4291017243
.long 1999506068,3901472,3666303009,4293740635,1499481951,2925816,1729304568,3374250
.long 3980599,2569011,4293351766,1723229,1665318,2028038,1163598,4291598023
.long 2040058690,1316619236,3467007480,883155599,853476187,1039370342,596344473,2568213443
.long 2654233052,4291765866,2654233052,4291765866,2654233052,4291765866,2654233052,4291765866
.long 285697463,557458,285697463,557458,285697463,557458,285697463,557458
.long 3669113561,4293746119,3669113561,4293746119,3669113561,4293746119,3669113561,4293746119
.long 3965620171,4294324668,3965620171,4294324668,3965620171,4294324668,3965620171,4294324668
.long 2457603038,4291382198,2457603038,4291382198,2457603038,4291382198,2457603038,4291382198
.long 1443016191,2815639,1443016191,2815639,1443016191,2815639,1443016191,2815639
.long 1170414139,2283733,1170414139,2283733,1170414139,2283733,1170414139,2283733
.long 2810092632,4292069982,2810092632,4292069982,1636082790,3192354,1636082790,3192354
.long 695180180,1356448,2872391672,4292191541,1375177022,2683270,2870837258,4292188508
.long 3994671,4294955417,4293596779,3020393,3363542,214880,545376,4294196855
.long 2047270596,4288879303,3592576747,1547952704,1723816713,110126092,279505433,3900115954
.long 285388938,556856,285388938,556856,1983539117,3870317,1983539117,3870317
.long 2517787501,4291499631,1185330464,2312838,3960163579,4294314021,4059646062,4294508133
.long 3105558,4293863952,508145,4294413578,860144,3430436,140244,4293453144
.long 1591599803,3729503024,260424530,4011186584,440824168,1758099917,71875110,3518963749
.long 1495136972,2917338,1495136972,2917338,950076368,1853806,950076368,1853806
.long 178766299,348812,4126945056,4294639448,518252220,1011223,3088431102,4292613081
.long 4292782212,3123762,2358373,4292774209,4291952876,4293250482,2926054,4294574589
.long 3175110812,1600929361,1208667171,3171009271,2750075757,3415099387,1499603926,4093704791
.long 1714807468,3345963,1714807468,3345963,952438995,1858416,952438995,1858416
.long 2337919326,4291148669,3309811812,4293045043,3148644265,4292730570,894060583,1744507
.long 4294664291,3531229,4290992811,4291193565,1900052,4294185421,1054478,4294235862
.long 4139677104,1809756372,2258042034,2360928545,973777462,3894256024,540420426,3920107058
.p2align 6
f26z_t:
.long 8380417,8380417,8380417,8380417,8380417,8380417,8380417,8380417
.long 92184587,92184587,92184587,92184587,92184587,92184587,92184587,92184587
.long 8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607
.long 2464201481,4291395073,2464201481,4291395073,2464201481,4291395073,2464201481,4291395073
.long 1929875198,3765607,1929875198,3765607,1929875198,3765607,1929875198,3765607
.long 1927777021,3761513,1927777021,3761513,1927777021,3761513,1927777021,3761513
.long 2654200252,4291765802,2654200252,4291765802,2654200252,4291765802,2654200252,4291765802
.long 3986604501,4294365613,3986604501,4294365613,3986604501,4294365613,3986604501,4294365613
.long 1815525077,3542485,1815525077,3542485,1815525077,3542485,1815525077,3542485
.long 2567661992,4291596947,2567661992,4291596947,2567661992,4291596947,2567661992,4291596947
.long 2212650896,4290904243,2212650896,4290904243,2212650896,4290904243,2212650896,4290904243
.long 1364982364,2663378,1364982364,2663378,1364982364,2663378,1364982364,2663378
.long 3436726392,4293292681,3436726392,4293292681,3436726392,4293292681,3436726392,4293292681
.long 1846138265,3602218,1846138265,3602218,1631226336,3182878,1631226336,3182878
.long 1574918427,3073009,654783359,1277625,2944286257,4292331823,1974159335,3852015
.long 1753,4293031876,4292307771,4293511406,2660408,4293187069,4294908148,2772600
.long 898413,3303063718,2931959596,3548823048,1363460238,3382600197,4264653921,1420958686
.long 1404529459,2740543,1404529459,2740543,2456912187,4291380850,2456912187,4291380850
.long 2143979939,4183372,2643277330,4291744489,2695227961,4291845856,4154511429,4294693236
.long 1182243,87208,636927,4291001990,4291010551,4292670899,4291682381,4291250350
.long 605900043,44694137,326425360,2262746275,2267133792,3118062852,2611446954,2390030882
.long 2700671741,4291856478,2700671741,4291856478,1076973524,2101410,1076973524,2101410
.long 1285853323,2508980,1039411342,2028118,993005454,1937570,2339406602,4291151571
.long 4294939484,822541,1009365,4292513151,4292987799,1596822,4291010352,4291207831
.long 4280713634,421552614,517299994,3037216934,3280474237,818371958,2267031804,2368239876
.long 1898723372,3704823,1898723372,3704823,594436433,1159875,594436433,1159875
.long 1440787840,2811291,2765778258,4291983515,3726339872,4293857780,2131021878,4158088
.long 4293282143,4291556728,2678278,4291198348,4291416290,635956,4294716850,4292511919
.long 3431325663,2547049738,1372618620,2363379834,2475075203,325927722,4166613614,3036585534
.long 2817056488,4292083570,2817056488,4292083570,2817056488,4292083570,2817056488,4292083570
.long 1374673747,2682288,1374673747,2682288,1374673747,2682288,1374673747,2682288
.long 1091570561,2129892,1091570561,2129892,1091570561,2129892,1091570561,2129892
.long 2488689264,4291442854,2488689264,4291442854,2488689264,4291442854,2488689264,4291442854
.long 4072478048,4294533171,4072478048,4294533171,4072478048,4294533171,4072478048,4294533171
.long 346752664,676590,346752664,676590,346752664,676590,346752664,676590
.long 3610299525,4293631360,3610299525,4293631360,3610299525,4293631360,3610299525,4293631360
.long 202001019,394148,202001019,394148,475984260,928749,475984260,928749
.long 783134478,1528066,247357819,482649,588790216,1148858,2776805729,4292005032
.long 4290821032,4293194708,2192938,4293240208,2387513,4291355546,4294698840,4291786840
.long 2170005223,3386515188,1123881663,3409833957,1223601433,2443943877,4157383481,2664982236
.long 561427818,1095468,561427818,1095468,2497946047,4291460916,2497946047,4291460916
.long 4005095517,4294401693,86965173,169688,1262003603,2462444,2586094583,4291632913
.long 3747250,2296099,1239911,4291128817,3195676,2642980,1254190,4294954879
.long 1920467227,1176751719,635454918,2327745167,1637785316,1354528380,642772911,4288603578
.long 1061813248,2071829,1061813248,2071829,2235233715,4290948307,2235233715,4290948307
.long 2159672702,4290800871,2507169517,4291478913,1018755525,1987814,2656376329,4291770048
.long 2998219,141835,4294877995,2513018,4293612404,613238,4293657035,4292748829
.long 1536588520,72690498,4249200495,1287922800,3600584567,314284737,3623457973,3158002010
.long 1661512036,3241972,1661512036,3241972,1104976547,2156050,1104976547,2156050
.long 889861155,1736313,120646188,235407,2629261981,4291717142,1669960606,3258457
.long 4294508556,4293045302,4040196,4291495227,2039144,4293087418,4294148535,4292788331
.long 4059862850,3309944549,2070602178,2515530449,1045062172,3331529017,3875351933,3178246802
.long 2682805976,4291821618,2682805976,4291821618,2682805976,4291821618,2682805976,4291821618
.long 1929495947,3764867,1929495947,3764867,1929495947,3764867,1929495947,3764867
.long 3779781879,4293962057,3779781879,4293962057,3779781879,4293962057,3779781879,4293962057
.long 2640679466,4291739420,2640679466,4291739420,2640679466,4291739420,2640679466,4291739420
.long 878576921,1714295,878576921,1714295,878576921,1714295,878576921,1714295
.long 1257667337,2453983,1257667337,2453983,1257667337,2453983,1257667337,2453983
.long 748618600,1460718,748618600,1460718,748618600,1460718,748618600,1460718
.long 1750224323,3415069,1750224323,3415069,901666090,1759347,901666090,1759347
.long 2973099031,4292388043,916321552,1787943,3069533161,4292576207,3139418744,4292712569
.long 4293343942,2105286,4292592894,4292933489,586241,4293787683,527981,4292223885
.long 3462997677,1078959975,3078085256,3252640339,300448763,3690415129,270590488,2888967985
.long 3875979746,4294149760,3875979746,4294149760,2463051943,4291392830,2463051943,4291392830
.long 1784632064,3482206,2151221570,4290784381,3628708540,4293667280,3084408998,4292605233
.long 4293490311,1994046,2491325,4293574137,507927,4293779411,4294242492,4293132770
.long 3538011852,1021949428,1276805128,3580972713,260312805,3686175726,3923504936,3354771937
.long 1925356481,3756790,1925356481,3756790,3302869481,4293031497,3302869481,4293031497
.long 3619656758,4293649618,1261461890,2461387,1555941048,3035980,318346816,621164
.long 4291933554,4294628876,2647994,3009748,4292354443,4148469,749577,4290944546
.long 2740173224,4121526901,1357098057,1542497137,2955879016,2126092136,384158533,2233306201
.long 3415010212,4293250308,3415010212,4293250308,2270563444,4291017243,2270563444,4291017243
.long 1999506068,3901472,3666303009,4293740635,1499481951,2925816,1729304568,3374250
.long 3980599,2569011,4293351766,1723229,1665318,2028038,1163598,4291598023
.long 2040058690,1316619236,3467007480,883155599,853476187,1039370342,596344473,2568213443
.long 2654233052,4291765866,2654233052,4291765866,2654233052,4291765866,2654233052,4291765866
.long 285697463,557458,285697463,557458,285697463,557458,285697463,557458
.long 3669113561,4293746119,3669113561,4293746119,3669113561,4293746119,3669113561,4293746119
.long 3965620171,4294324668,3965620171,4294324668,3965620171,4294324668,3965620171,4294324668
.long 2457603038,4291382198,2457603038,4291382198,2457603038,4291382198,2457603038,4291382198
.long 1443016191,2815639,1443016191,2815639,1443016191,2815639,1443016191,2815639
.long 1170414139,2283733,1170414139,2283733,1170414139,2283733,1170414139,2283733
.long 2810092632,4292069982,2810092632,4292069982,1636082790,3192354,1636082790,3192354
.long 695180180,1356448,2872391672,4292191541,1375177022,2683270,2870837258,4292188508
.long 3994671,4294955417,4293596779,3020393,3363542,214880,545376,4294196855
.long 2047270596,4288879303,3592576747,1547952704,1723816713,110126092,279505433,3900115954
.long 285388938,556856,285388938,556856,1983539117,3870317,1983539117,3870317
.long 2517787501,4291499631,1185330464,2312838,3960163579,4294314021,4059646062,4294508133
.long 3105558,4293863952,508145,4294413578,860144,3430436,140244,4293453144
.long 1591599803,3729503024,260424530,4011186584,440824168,1758099917,71875110,3518963749
.long 1495136972,2917338,1495136972,2917338,950076368,1853806,950076368,1853806
.long 178766299,348812,4126945056,4294639448,518252220,1011223,3088431102,4292613081
.long 4292782212,3123762,2358373,4292774209,4291952876,4293250482,2926054,4294574589
.long 3175110812,1600929361,1208667171,3171009271,2750075757,3415099387,1499603926,4093704791
.long 1714807468,3345963,1714807468,3345963,952438995,1858416,952438995,1858416
.long 2337919326,4291148669,3309811812,4293045043,3148644265,4292730570,894060583,1744507
.long 4294664291,3531229,4290992811,4291193565,1900052,4294185421,1054478,4294235862
.long 4139677104,1809756372,2258042034,2360928545,973777462,3894256024,540420426,3920107058

.text
