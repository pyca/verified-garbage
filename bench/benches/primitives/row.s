.text
.p2align 6
.globl vg_mldsa_dot5_avx2, vg_mldsa_montgomery_inv_ntt_avx2
vg_mldsa_dot5_avx2:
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
	vpmuldq ymm6, ymm6, ymm3
	vpmuldq ymm0, ymm0, ymm1
	vmovdqa ymm5, ymm0
	vmovdqu ymm0, YMMWORD PTR [r10+1024]
	vmovdqu ymm1, YMMWORD PTR [rdx+1024]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuldq ymm2, ymm2, ymm3
	vpmuldq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+2048]
	vmovdqu ymm1, YMMWORD PTR [rdx+2048]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuldq ymm2, ymm2, ymm3
	vpmuldq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+3072]
	vmovdqu ymm1, YMMWORD PTR [rdx+3072]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuldq ymm2, ymm2, ymm3
	vpmuldq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+4096]
	vmovdqu ymm1, YMMWORD PTR [rdx+4096]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuldq ymm2, ymm2, ymm3
	vpmuldq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vpmuludq ymm2, ymm5, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm5, ymm5, ymm2
	vpsrlq ymm5, ymm5, 32
	vpmuludq ymm2, ymm6, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm6, ymm6, ymm2
	vpor ymm5, ymm5, ymm6
	vmovdqu YMMWORD PTR [r8], ymm5
	add r8, 32
	add r10, 32
	add rdx, 32
	sub rcx, 1
	jne 20b
	vzeroupper
	ret
	.p2align 6
vg_mldsa_montgomery_inv_ntt_avx2:
	lea r9, [rip+zet]
	vmovdqu ymm15, YMMWORD PTR [r9]
	mov rdx, rdi
	mov r8d, 3008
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
	vmovdqu ymm7, YMMWORD PTR [r9+3072]
	vmovdqu ymm9, YMMWORD PTR [r9+64]
	vmovdqu ymm11, YMMWORD PTR [r9+96]
	vmovdqu ymm13, YMMWORD PTR [r9+3104]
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

.section .rodata
.p2align 6
.globl zet
zet:
.byte 0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00,0x01,0xe0,0x7f,0x00
.byte 0x09,0xbb,0xe0,0x92,0x01,0x7e,0xc9,0xff,0x09,0xbb,0xe0,0x92,0x01,0x7e,0xc9,0xff,0x09,0xbb,0xe0,0x92,0x01,0x7e,0xc9,0xff,0x09,0xbb,0xe0,0x92,0x01,0x7e,0xc9,0xff
.byte 0xfe,0x8e,0x07,0x73,0x67,0x75,0x39,0x00,0xfe,0x8e,0x07,0x73,0x67,0x75,0x39,0x00,0xfe,0x8e,0x07,0x73,0x67,0x75,0x39,0x00,0xfe,0x8e,0x07,0x73,0x67,0x75,0x39,0x00
.byte 0xfd,0x8a,0xe7,0x72,0x69,0x65,0x39,0x00,0xfd,0x8a,0xe7,0x72,0x69,0x65,0x39,0x00,0xfd,0x8a,0xe7,0x72,0x69,0x65,0x39,0x00,0xfd,0x8a,0xe7,0x72,0x69,0x65,0x39,0x00
.byte 0xbc,0xe1,0x33,0x9e,0x2a,0x26,0xcf,0xff,0xbc,0xe1,0x33,0x9e,0x2a,0x26,0xcf,0xff,0xbc,0xe1,0x33,0x9e,0x2a,0x26,0xcf,0xff,0xbc,0xe1,0x33,0x9e,0x2a,0x26,0xcf,0xff
.byte 0xd5,0xc1,0x9e,0xed,0xad,0xd1,0xf6,0xff,0xd5,0xc1,0x9e,0xed,0xad,0xd1,0xf6,0xff,0xd5,0xc1,0x9e,0xed,0xad,0xd1,0xf6,0xff,0xd5,0xc1,0x9e,0xed,0xad,0xd1,0xf6,0xff
.byte 0xd5,0xb6,0x36,0x6c,0xd5,0x0d,0x36,0x00,0xd5,0xb6,0x36,0x6c,0xd5,0x0d,0x36,0x00,0xd5,0xb6,0x36,0x6c,0xd5,0x0d,0x36,0x00,0xd5,0xb6,0x36,0x6c,0xd5,0x0d,0x36,0x00
.byte 0xe8,0xde,0xe8,0xa7,0x72,0xff,0xd3,0xff,0xe8,0xde,0xe8,0xa7,0x72,0xff,0xd3,0xff,0xe8,0xde,0xe8,0xa7,0x72,0xff,0xd3,0xff,0xe8,0xde,0xe8,0xa7,0x72,0xff,0xd3,0xff
.byte 0x53,0xdb,0xef,0x51,0xb0,0xed,0x28,0x00,0x53,0xdb,0xef,0x51,0xb0,0xed,0x28,0x00,0x53,0xdb,0xef,0x51,0xb0,0xed,0x28,0x00,0x53,0xdb,0xef,0x51,0xb0,0xed,0x28,0x00
.byte 0x81,0x0b,0x10,0x41,0xe4,0x7f,0x20,0x00,0x81,0x0b,0x10,0x41,0xe4,0x7f,0x20,0x00,0x81,0x0b,0x10,0x41,0xe4,0x7f,0x20,0x00,0x81,0x0b,0x10,0x41,0xe4,0x7f,0x20,0x00
.byte 0xd8,0x5e,0xe8,0x9f,0x32,0x00,0xd0,0xff,0xd8,0x5e,0xe8,0x9f,0x32,0x00,0xd0,0xff,0xd8,0x5e,0xe8,0x9f,0x32,0x00,0xd0,0xff,0xd8,0x5e,0xe8,0x9f,0x32,0x00,0xd0,0xff
.byte 0x8b,0xc5,0x01,0x73,0x83,0x72,0x39,0x00,0x8b,0xc5,0x01,0x73,0x83,0x72,0x39,0x00,0x8b,0xc5,0x01,0x73,0x83,0x72,0x39,0x00,0x8b,0xc5,0x01,0x73,0x83,0x72,0x39,0x00
.byte 0xf7,0xe4,0x4a,0xe1,0x49,0xa9,0xf0,0xff,0xf7,0xe4,0x4a,0xe1,0x49,0xa9,0xf0,0xff,0xf7,0xe4,0x4a,0xe1,0x49,0xa9,0xf0,0xff,0xf7,0xe4,0x4a,0xe1,0x49,0xa9,0xf0,0xff
.byte 0xdc,0x61,0x34,0x9e,0x6a,0x26,0xcf,0xff,0xdc,0x61,0x34,0x9e,0x6a,0x26,0xcf,0xff,0xdc,0x61,0x34,0x9e,0x6a,0x26,0xcf,0xff,0xdc,0x61,0x34,0x9e,0x6a,0x26,0xcf,0xff
.byte 0xb7,0x65,0x07,0x11,0x92,0x81,0x08,0x00,0xb7,0x65,0x07,0x11,0x92,0x81,0x08,0x00,0xb7,0x65,0x07,0x11,0x92,0x81,0x08,0x00,0xb7,0x65,0x07,0x11,0x92,0x81,0x08,0x00
.byte 0xd9,0x3a,0xb2,0xda,0xc7,0x5d,0xed,0xff,0xd9,0x3a,0xb2,0xda,0xc7,0x5d,0xed,0xff,0xd9,0x3a,0xb2,0xda,0xc7,0x5d,0xed,0xff,0xd9,0x3a,0xb2,0xda,0xc7,0x5d,0xed,0xff
.byte 0xa8,0x69,0x0b,0x99,0x93,0x92,0xcc,0xff,0xa8,0x69,0x0b,0x99,0x93,0x92,0xcc,0xff,0xa8,0x69,0x0b,0x99,0x93,0x92,0xcc,0xff,0xa8,0x69,0x0b,0x99,0x93,0x92,0xcc,0xff
.byte 0x90,0x5f,0xe2,0x83,0xb3,0x00,0xc2,0xff,0x90,0x5f,0xe2,0x83,0xb3,0x00,0xc2,0xff,0x90,0x5f,0xe2,0x83,0xb3,0x00,0xc2,0xff,0x90,0x5f,0xe2,0x83,0xb3,0x00,0xc2,0xff
.byte 0x5c,0xfa,0x5b,0x51,0xd2,0xa3,0x28,0x00,0x5c,0xfa,0x5b,0x51,0xd2,0xa3,0x28,0x00,0x5c,0xfa,0x5b,0x51,0xd2,0xa3,0x28,0x00,0x5c,0xfa,0x5b,0x51,0xd2,0xa3,0x28,0x00
.byte 0x78,0x48,0xd8,0xcc,0x89,0x72,0xe6,0xff,0x78,0x48,0xd8,0xcc,0x89,0x72,0xe6,0xff,0x78,0x48,0xd8,0xcc,0x89,0x72,0xe6,0xff,0x78,0x48,0xd8,0xcc,0x89,0x72,0xe6,0xff
.byte 0x70,0x62,0x56,0x94,0xa6,0x38,0xca,0xff,0x70,0x62,0x56,0x94,0xa6,0x38,0xca,0xff,0x70,0x62,0x56,0x94,0xa6,0x38,0xca,0xff,0x70,0x62,0x56,0x94,0xa6,0x38,0xca,0xff
.byte 0x60,0x15,0xbd,0xf2,0x33,0x60,0xf9,0xff,0x60,0x15,0xbd,0xf2,0x33,0x60,0xf9,0xff,0x60,0x15,0xbd,0xf2,0x33,0x60,0xf9,0xff,0x60,0x15,0xbd,0xf2,0x33,0x60,0xf9,0xff
.byte 0x98,0x06,0xab,0x14,0xee,0x52,0x0a,0x00,0x98,0x06,0xab,0x14,0xee,0x52,0x0a,0x00,0x98,0x06,0xab,0x14,0xee,0x52,0x0a,0x00,0x98,0x06,0xab,0x14,0xee,0x52,0x0a,0x00
.byte 0x85,0xcc,0x30,0xd7,0x80,0x9d,0xeb,0xff,0x85,0xcc,0x30,0xd7,0x80,0x9d,0xeb,0xff,0x85,0xcc,0x30,0xd7,0x80,0x9d,0xeb,0xff,0x85,0xcc,0x30,0xd7,0x80,0x9d,0xeb,0xff
.byte 0x2a,0x92,0x65,0x9d,0x1c,0xbf,0xce,0xff,0x2a,0x92,0x65,0x9d,0x1c,0xbf,0xce,0xff,0x2a,0x92,0x65,0x9d,0x1c,0xbf,0xce,0xff,0x2a,0x92,0x65,0x9d,0x1c,0xbf,0xce,0xff
.byte 0x19,0x05,0x5e,0x34,0x77,0x28,0x1a,0x00,0x19,0x05,0x5e,0x34,0x77,0x28,0x1a,0x00,0x19,0x05,0x5e,0x34,0x77,0x28,0x1a,0x00,0x19,0x05,0x5e,0x34,0x77,0x28,0x1a,0x00
.byte 0x09,0x7b,0xf6,0x4a,0xdf,0x71,0x25,0x00,0x09,0x7b,0xf6,0x4a,0xdf,0x71,0x25,0x00,0x09,0x7b,0xf6,0x4a,0xdf,0x71,0x25,0x00,0x09,0x7b,0xf6,0x4a,0xdf,0x71,0x25,0x00
.byte 0x68,0x03,0x9f,0x2c,0xee,0x49,0x16,0x00,0x68,0x03,0x9f,0x2c,0xee,0x49,0x16,0x00,0x68,0x03,0x9f,0x2c,0xee,0x49,0x16,0x00,0x68,0x03,0x9f,0x2c,0xee,0x49,0x16,0x00
.byte 0xcb,0x8f,0x5e,0xec,0xbc,0x31,0xf6,0xff,0xcb,0x8f,0x5e,0xec,0xbc,0x31,0xf6,0xff,0xcb,0x8f,0x5e,0xec,0xbc,0x31,0xf6,0xff,0xcb,0x8f,0x5e,0xec,0xbc,0x31,0xf6,0xff
.byte 0xde,0x0b,0x7c,0x92,0xb6,0x4b,0xc9,0xff,0xde,0x0b,0x7c,0x92,0xb6,0x4b,0xc9,0xff,0xde,0x0b,0x7c,0x92,0xb6,0x4b,0xc9,0xff,0xde,0x0b,0x7c,0x92,0xb6,0x4b,0xc9,0xff
.byte 0xff,0xad,0x02,0x56,0x97,0xf6,0x2a,0x00,0xff,0xad,0x02,0x56,0x97,0xf6,0x2a,0x00,0xff,0xad,0x02,0x56,0x97,0xf6,0x2a,0x00,0xff,0xad,0x02,0x56,0x97,0xf6,0x2a,0x00
.byte 0x3b,0x1a,0xc3,0x45,0xd5,0xd8,0x22,0x00,0x3b,0x1a,0xc3,0x45,0xd5,0xd8,0x22,0x00,0x3b,0x1a,0xc3,0x45,0xd5,0xd8,0x22,0x00,0x3b,0x1a,0xc3,0x45,0xd5,0xd8,0x22,0x00
.byte 0x99,0xd5,0x09,0x6e,0x2a,0xf7,0x36,0x00,0x99,0xd5,0x09,0x6e,0x2a,0xf7,0x36,0x00,0xe0,0x89,0x3a,0x61,0x1e,0x91,0x30,0x00,0xe0,0x89,0x3a,0x61,0x1e,0x91,0x30,0x00
.byte 0x33,0x6b,0xb7,0x53,0x3f,0xd1,0x29,0x00,0x33,0x6b,0xb7,0x53,0x3f,0xd1,0x29,0x00,0x3b,0x81,0x71,0x92,0x72,0x46,0xc9,0xff,0x3b,0x81,0x71,0x92,0x72,0x46,0xc9,0xff
.byte 0xfd,0xfa,0xf8,0xa0,0x5e,0x88,0xd0,0xff,0xfd,0xfa,0xf8,0xa0,0x5e,0x88,0xd0,0xff,0xd4,0x4f,0x31,0x40,0xa2,0x10,0x20,0x00,0xd4,0x4f,0x31,0x40,0xa2,0x10,0x20,0x00
.byte 0x2c,0x38,0x2c,0x71,0xf7,0x87,0x38,0x00,0x2c,0x38,0x2c,0x71,0xf7,0x87,0x38,0x00,0x51,0x61,0x6e,0x23,0xc3,0xb2,0x11,0x00,0x51,0x61,0x6e,0x23,0xc3,0xb2,0x11,0x00
.byte 0x7b,0x4a,0x0a,0x0c,0xa4,0x03,0x06,0x00,0x7b,0x4a,0x0a,0x0c,0xa4,0x03,0x06,0x00,0x84,0xf1,0x5e,0x1c,0xed,0x2b,0x0e,0x00,0x84,0xf1,0x5e,0x1c,0xed,0x2b,0x0e,0x00
.byte 0x6a,0xb5,0x76,0x21,0x2c,0xb7,0x10,0x00,0x6a,0xb5,0x76,0x21,0x2c,0xb7,0x10,0x00,0xbf,0xa1,0xe3,0x94,0x34,0x7f,0xca,0xff,0xbf,0xa1,0xe3,0x94,0x34,0x7f,0xca,0xff
.byte 0x00,0xfc,0x49,0x3f,0x15,0x9d,0x1f,0x00,0x00,0xfc,0x49,0x3f,0x15,0x9d,0x1f,0x00,0xb3,0xf5,0x3a,0x85,0xd3,0xac,0xc2,0xff,0xb3,0xf5,0x3a,0x85,0xd3,0xac,0xc2,0xff
.byte 0x64,0xa9,0x08,0x63,0xf4,0x77,0x31,0x00,0x64,0xa9,0x08,0x63,0xf4,0x77,0x31,0x00,0xa3,0x9a,0xdc,0x41,0x12,0xe6,0x20,0x00,0xa3,0x9a,0xdc,0x41,0x12,0xe6,0x20,0x00
.byte 0xc3,0x4d,0x52,0x68,0x1d,0x1c,0x34,0x00,0xc3,0x4d,0x52,0x68,0x1d,0x1c,0x34,0x00,0x2a,0x55,0xbe,0x35,0x73,0xd8,0x1a,0x00,0x2a,0x55,0xbe,0x35,0x73,0xd8,0x1a,0x00
.byte 0xe2,0xc1,0x06,0xe7,0x80,0x86,0xf3,0xff,0xe2,0xc1,0x06,0xe7,0x80,0x86,0xf3,0xff,0xa7,0x30,0xcf,0x92,0x3e,0x75,0xc9,0xff,0xa7,0x30,0xcf,0x92,0x3e,0x75,0xc9,0xff
.byte 0xc1,0x9b,0xc2,0x72,0xf6,0x52,0x39,0x00,0xc1,0x9b,0xc2,0x72,0xf6,0x52,0x39,0x00,0xe9,0xc9,0xdd,0xc4,0x49,0x76,0xe2,0xff,0xe9,0xc9,0xdd,0xc4,0x49,0x76,0xe2,0xff
.byte 0xa4,0xeb,0x8c,0xcb,0x04,0xcd,0xe5,0xff,0xa4,0xeb,0x8c,0xcb,0x04,0xcd,0xe5,0xff,0x74,0x0c,0x56,0x87,0x1b,0xba,0xc3,0xff,0x74,0x0c,0x56,0x87,0x1b,0xba,0xc3,0xff
.byte 0x58,0x9c,0x7e,0xa7,0x5e,0xca,0xd3,0xff,0x58,0x9c,0x7e,0xa7,0x5e,0xca,0xd3,0xff,0x66,0xa4,0x84,0x61,0x22,0xb6,0x30,0x00,0x66,0xa4,0x84,0x61,0x22,0xb6,0x30,0x00
.byte 0x8a,0xb0,0x02,0x11,0x38,0x7f,0x08,0x00,0x8a,0xb0,0x02,0x11,0x38,0x7f,0x08,0x00,0xad,0x67,0x3a,0x76,0x6d,0x0e,0x3b,0x00,0xad,0x67,0x3a,0x76,0x6d,0x0e,0x3b,0x00
.byte 0xcc,0xfa,0x1d,0x59,0xda,0x83,0x2c,0x00,0xcc,0xfa,0x1d,0x59,0xda,0x83,0x2c,0x00,0xd0,0x03,0xa1,0x38,0x6e,0x49,0x1c,0x00,0xd0,0x03,0xa1,0x38,0x6e,0x49,0x1c,0x00
.byte 0xac,0xe2,0x35,0x66,0x2b,0x0e,0x33,0x00,0xac,0xe2,0x35,0x66,0x2b,0x0e,0x33,0x00,0xd3,0x10,0xc5,0x38,0x70,0x5b,0x1c,0x00,0xd3,0x10,0xc5,0x38,0x70,0x5b,0x1c,0x00
.byte 0x1b,0x59,0xdf,0x5d,0xf1,0xe3,0x2e,0x00,0x7f,0x33,0x07,0x27,0xb9,0x7e,0x13,0x00,0x31,0x3e,0x7e,0xaf,0x2f,0xc9,0xd7,0xff,0xe7,0x47,0xab,0x75,0xef,0xc6,0x3a,0x00
.byte 0xa3,0x89,0xca,0x7f,0x4c,0xd5,0x3f,0x00,0x12,0x36,0x8d,0x9d,0xe9,0xd2,0xce,0xff,0x39,0xea,0xa5,0xa0,0xe0,0x5e,0xd0,0xff,0x45,0xd0,0xa0,0xf7,0x74,0xd1,0xfb,0xff
.byte 0x8b,0x90,0xa4,0x4c,0xb4,0x48,0x26,0x00,0x8e,0x28,0xf4,0x3d,0x56,0xf2,0x1e,0x00,0x8e,0x0f,0x30,0x3b,0xa2,0x90,0x1d,0x00,0x0a,0x83,0x70,0x8b,0xd3,0xc6,0xc5,0xff
.byte 0x80,0xad,0xe0,0x55,0x9b,0xe5,0x2a,0x00,0x52,0x6d,0xda,0xa4,0x9b,0x78,0xd2,0xff,0x20,0x6f,0x1b,0xde,0xf4,0x11,0xef,0xff,0x36,0xd0,0x04,0x7f,0x88,0x72,0x3f,0x00
.byte 0x0e,0xaf,0xad,0x2e,0x02,0x51,0x17,0x00,0x7b,0x61,0xbe,0x0e,0x59,0x5d,0x07,0x00,0xc8,0x39,0x18,0x23,0xba,0x87,0x11,0x00,0x61,0xb1,0x82,0xa5,0xa8,0xcc,0xd2,0xff
.byte 0x5d,0xe8,0xb8,0xee,0x9d,0x5e,0xf7,0xff,0xb5,0xfb,0x2e,0x05,0xd8,0x96,0x02,0x00,0x93,0xa5,0x38,0x4b,0xec,0x92,0x25,0x00,0xf7,0xab,0x24,0x9a,0x11,0x1f,0xcd,0xff
.byte 0x7e,0xfd,0xb9,0x80,0xe7,0x6c,0xc0,0xff,0xed,0x5e,0x70,0x95,0x81,0xc5,0xca,0xff,0xc5,0xf9,0xb8,0x3c,0xe6,0x54,0x1e,0x00,0x09,0x16,0x55,0x9e,0xc0,0x36,0xcf,0xff
.byte 0x23,0x34,0x0a,0x35,0x79,0x7e,0x1a,0x00,0x2c,0xea,0x30,0x07,0x8f,0x97,0x03,0x00,0x9d,0x5a,0xb7,0x9c,0x16,0x68,0xce,0xff,0x9e,0x93,0x89,0x63,0x59,0xb8,0x31,0x00
.byte 0x17,0xe4,0x35,0xb1,0xcb,0xa4,0xd8,0xff,0x10,0xf5,0x9d,0x36,0x27,0x48,0x1b,0x00,0xe9,0x5b,0xf5,0xb6,0xcf,0x83,0xdb,0xff,0x78,0xba,0x1f,0xbb,0x79,0x98,0xdd,0xff
.byte 0x00,0x53,0x5f,0x6a,0x5e,0x22,0x35,0x00,0x42,0x09,0x39,0x80,0x7d,0x2c,0xc0,0xff,0xbc,0xb2,0x49,0xd8,0xd0,0x29,0xec,0xff,0xa6,0x58,0xd8,0xb7,0x31,0xf5,0xdb,0xff
.byte 0x36,0x94,0xbf,0xd7,0xd2,0xe4,0xeb,0xff,0x82,0x61,0x30,0x4b,0xcb,0x8e,0x25,0x00,0xb8,0xc6,0xbd,0x5c,0x4c,0x53,0x2e,0x00,0x40,0x96,0xf9,0x12,0x6c,0x7a,0x09,0x00
.byte 0x94,0x0a,0x2e,0x77,0x20,0x88,0x3b,0x00,0x21,0x58,0x87,0xda,0x5b,0x48,0xed,0xff,0x5f,0x47,0x60,0x59,0xf8,0xa4,0x2c,0x00,0xf8,0x17,0x13,0x67,0xaa,0x7c,0x33,0x00
.byte 0x94,0x9b,0x6f,0x29,0xa0,0xb2,0x14,0x00,0xf8,0x37,0x35,0xab,0x35,0xa5,0xd5,0xff,0x3e,0x89,0xf7,0x51,0x86,0xf1,0x28,0x00,0x0a,0x80,0x1d,0xab,0x5c,0x99,0xd5,0xff
.byte 0x6d,0x63,0x12,0x96,0x6f,0x16,0xcb,0xff,0x20,0xb5,0xa6,0x46,0x86,0x4a,0x23,0x00,0xfb,0x4c,0x0b,0xec,0x25,0x08,0xf6,0xff,0x6e,0x48,0xf9,0xf1,0x65,0xfe,0xf8,0xff
.byte 0xdb,0xc1,0xa7,0x0a,0x8c,0x52,0x05,0x00,0x20,0x2f,0xfc,0xf5,0x58,0xff,0xfa,0xff,0xbc,0xe6,0xe3,0x1e,0x17,0x6e,0x0f,0x00,0xfe,0xb7,0x15,0xb8,0xd9,0x13,0xdc,0xff
.byte 0x5e,0xd1,0x59,0x8b,0x7d,0xbb,0xc5,0xff,0x64,0xb8,0x47,0xc5,0x33,0xab,0xe2,0xff,0xa9,0x7f,0xac,0xbb,0xca,0xde,0xdd,0xff,0x27,0x48,0x4a,0x35,0x7b,0x9e,0x1a,0x00
.byte 0xd9,0x06,0x00,0x00,0xc4,0x77,0xe2,0xff,0x3b,0x6b,0xd7,0xff,0xee,0xc8,0xe9,0xff,0x38,0x98,0x28,0x00,0xfd,0xd5,0xe4,0xff,0xf4,0x18,0xff,0xff,0x78,0x4e,0x2a,0x00
.byte 0x6d,0xb5,0x0d,0x00,0xa6,0xc0,0xe0,0xc4,0x2c,0x27,0xc2,0xae,0x08,0xbe,0x86,0xd3,0x8e,0xc0,0x44,0x51,0x05,0x62,0x9e,0xc9,0x61,0x74,0x31,0xfe,0xde,0x1b,0xb2,0x54
.byte 0x23,0x0a,0x12,0x00,0xa8,0x54,0x01,0x00,0xff,0xb7,0x09,0x00,0x86,0x7e,0xc3,0xff,0xf7,0x9f,0xc3,0xff,0xb3,0xf5,0xdc,0xff,0x4d,0xe0,0xcd,0xff,0xae,0x48,0xc7,0xff
.byte 0x0b,0x4d,0x1d,0x24,0x79,0xfa,0xa9,0x02,0x10,0xdb,0x74,0x13,0xa3,0xc4,0xde,0x86,0x60,0xb7,0x21,0x87,0x04,0xdd,0xd9,0xb9,0xaa,0x84,0xa7,0x9b,0x22,0xfa,0x74,0x8e
.byte 0x5c,0x93,0xff,0xff,0x0d,0x8d,0x0c,0x00,0xd5,0x66,0x0f,0x00,0x7f,0x8d,0xda,0xff,0x97,0xcb,0xe1,0xff,0x96,0x5d,0x18,0x00,0x30,0x9f,0xc3,0xff,0x97,0xa2,0xc6,0xff
.byte 0xa2,0x81,0x26,0xff,0xe6,0x61,0x20,0x19,0x1a,0x5f,0xd5,0x1e,0xa6,0x40,0x08,0xb5,0x7d,0x10,0x88,0xc3,0x76,0x5d,0xc7,0x30,0xfc,0x28,0x20,0x87,0x04,0x79,0x28,0x8d
.byte 0x5f,0x49,0xe6,0xff,0x78,0xf5,0xcb,0xff,0x06,0xde,0x28,0x00,0x8c,0x7d,0xc6,0xff,0xe2,0xd0,0xc9,0xff,0x34,0xb4,0x09,0x00,0xb2,0x2d,0xfc,0xff,0xaf,0x88,0xda,0xff
.byte 0xdf,0xdf,0x85,0xcc,0x0a,0xe5,0xd0,0x97,0x7c,0x7f,0xd0,0x51,0x7a,0x50,0xde,0x8c,0x83,0xa6,0x86,0x93,0x2a,0x43,0x6d,0x13,0x6e,0x7a,0x59,0xf8,0x3e,0x9e,0xfe,0xb4
.byte 0xa8,0xbb,0xc0,0xff,0xd4,0xf3,0xe4,0xff,0x2a,0x76,0x21,0x00,0x90,0xa5,0xe5,0xff,0x39,0x6e,0x24,0x00,0x9a,0xe3,0xc8,0xff,0x58,0xe7,0xfb,0xff,0x58,0x78,0xcf,0xff
.byte 0xe7,0xa6,0x57,0x81,0xf4,0x1e,0xda,0xc9,0xbf,0x12,0xfd,0x42,0xe5,0xef,0x3d,0xcb,0x19,0xad,0xee,0x48,0xc5,0x9f,0xab,0x91,0x39,0xa3,0xcc,0xf7,0xdc,0x66,0xd8,0x9e
.byte 0xb2,0x2d,0x39,0x00,0x23,0x09,0x23,0x00,0x67,0xeb,0x12,0x00,0xf1,0x6d,0xc5,0xff,0x1c,0xc3,0x30,0x00,0x24,0x54,0x28,0x00,0x2e,0x23,0x13,0x00,0x7f,0xcf,0xff,0xff
.byte 0x1b,0x01,0x78,0x72,0x67,0xce,0x23,0x46,0xc6,0x45,0xe0,0x25,0x8f,0x92,0xbe,0x8a,0xe4,0x9e,0x9e,0x61,0x7c,0x76,0xbc,0x50,0xaf,0xef,0x4f,0x26,0xba,0xe5,0x9e,0xff
.byte 0xcb,0xbf,0x2d,0x00,0x0b,0x2a,0x02,0x00,0x2b,0xa3,0xfe,0xff,0x7a,0x58,0x26,0x00,0x74,0x53,0xeb,0xff,0x76,0x5b,0x09,0x00,0xcb,0x01,0xec,0xff,0x1d,0x26,0xde,0xff
.byte 0xe8,0x7a,0x96,0x5b,0x42,0x2b,0x55,0x04,0x6f,0xa7,0x45,0xfd,0x70,0x24,0xc4,0x4c,0x77,0x8f,0x9c,0xd6,0xc1,0x9a,0xbb,0x12,0xb5,0x94,0xf9,0xd7,0x5a,0x49,0x3b,0xbc
.byte 0x0c,0x00,0xf9,0xff,0x36,0xac,0xe2,0xff,0x04,0xa6,0x3d,0x00,0x3b,0x05,0xcb,0xff,0x68,0x1d,0x1f,0x00,0xba,0x50,0xe3,0xff,0xb7,0x81,0xf3,0xff,0x6b,0xc0,0xde,0xff
.byte 0x42,0x97,0xfc,0xf1,0xe5,0xbe,0x49,0xc5,0xc2,0xe1,0x6a,0x7b,0xd1,0xf2,0xef,0x95,0x1c,0x62,0x4a,0x3e,0x39,0x19,0x93,0xc6,0x7d,0x2d,0xfd,0xe6,0x92,0x32,0x70,0xbd
.byte 0xc6,0x3a,0xe7,0xff,0xc6,0x1f,0x20,0x00,0xfe,0xc4,0xdb,0xff,0x71,0xf7,0xe0,0xff,0x01,0xf2,0x08,0x00,0x23,0x00,0xee,0xff,0x6d,0x0e,0x08,0x00,0x8d,0x23,0xd6,0xff
.byte 0xad,0x26,0x69,0xce,0x67,0x9f,0x4f,0x40,0x88,0xda,0x77,0xb7,0x53,0x5a,0xdf,0xc1,0xfb,0x7b,0xe8,0x11,0x19,0x44,0xf7,0xdb,0x18,0xe2,0x20,0x10,0x31,0x27,0x32,0xac
.byte 0x87,0x76,0xe9,0xff,0x3e,0x6d,0x1e,0x00,0xbd,0x03,0x26,0x00,0xf9,0xbd,0xea,0xff,0x17,0xc0,0x07,0x00,0xd3,0xdf,0xed,0xff,0xbc,0xf0,0xf4,0xff,0xe2,0x01,0xe4,0xff
.byte 0xcc,0xc6,0xe1,0xd2,0xf4,0xb5,0xe9,0x3c,0x08,0x80,0x1a,0x4c,0xa9,0x4e,0x71,0xd5,0xe5,0x0e,0x84,0x0f,0xee,0x93,0xb6,0xdb,0x28,0xef,0xdb,0xe9,0xe1,0xc1,0xf5,0xc7
.byte 0x72,0xb5,0xd1,0xff,0x0c,0xd6,0xfa,0xff,0xba,0x67,0x28,0x00,0xd4,0xec,0x2d,0x00,0x8b,0x21,0xd8,0xff,0xf5,0x4c,0x3f,0x00,0x09,0x70,0x0b,0x00,0x22,0x9e,0xc2,0xff
.byte 0xa8,0xb9,0x53,0xa3,0x75,0x82,0xa9,0xf5,0x49,0xac,0xe3,0x50,0x71,0xa3,0xf0,0x5b,0x68,0x22,0x2f,0xb0,0x68,0x97,0xb9,0x7e,0x45,0xcb,0xe5,0x16,0x59,0x8c,0x1d,0x85
.byte 0x37,0xbd,0x3c,0x00,0x33,0x33,0x27,0x00,0x56,0x59,0xe7,0xff,0x5d,0x4b,0x1a,0x00,0x26,0x69,0x19,0x00,0x06,0xf2,0x1e,0x00,0x4e,0xc1,0x11,0x00,0xc7,0x96,0xcc,0xff
.byte 0x42,0xd3,0x98,0x79,0xe4,0x03,0x7a,0x4e,0xf8,0x55,0xa6,0xce,0x8f,0xe2,0xa3,0x34,0x5b,0x03,0xdf,0x32,0x66,0x88,0xf3,0x3d,0x99,0x7e,0x8b,0x23,0xc3,0xd3,0x13,0x99
.byte 0x2f,0xf4,0x3c,0x00,0x99,0xd1,0xff,0xff,0x6b,0x16,0xeb,0xff,0x69,0x16,0x2e,0x00,0xd6,0x52,0x33,0x00,0x60,0x47,0x03,0x00,0x60,0x52,0x08,0x00,0x77,0x3e,0xf4,0xff
.byte 0xc4,0xde,0x06,0x7a,0xc7,0x1a,0xa3,0xff,0xeb,0x5e,0x22,0xd6,0x40,0xe2,0x43,0x5c,0x09,0x5b,0xbf,0x66,0x0c,0x64,0x90,0x06,0x19,0xea,0xa8,0x10,0xf2,0x0b,0x77,0xe8
.byte 0x16,0x63,0x2f,0x00,0x10,0x2a,0xef,0xff,0xf1,0xc0,0x07,0x00,0x0a,0x8d,0xf7,0xff,0xf0,0x1f,0x0d,0x00,0x24,0x58,0x34,0x00,0xd4,0x23,0x02,0x00,0x58,0xe5,0xe8,0xff
.byte 0xbb,0xe2,0xdd,0x5e,0x30,0xb3,0x4b,0xde,0x52,0xc3,0x85,0x0f,0x98,0xd9,0x15,0xef,0x68,0x71,0x46,0x1a,0xcd,0x79,0xca,0x68,0x26,0xba,0x48,0x04,0x25,0x20,0xbf,0xd1
.byte 0x84,0xa8,0xde,0xff,0x32,0xaa,0x2f,0x00,0x65,0xfc,0x23,0x00,0x41,0x89,0xde,0xff,0xec,0x00,0xd2,0xff,0xb2,0xcd,0xe5,0xff,0xe6,0xa5,0x2c,0x00,0xfd,0x01,0xfa,0xff
.byte 0x9c,0x58,0x40,0xbd,0x51,0x3e,0x6c,0x5f,0x23,0xcc,0x0a,0x48,0xf7,0xc2,0x01,0xbd,0x6d,0xd3,0xea,0xa3,0xfb,0x47,0x8e,0xcb,0xd6,0x23,0x62,0x59,0x57,0xfa,0x00,0xf4
.byte 0x63,0x60,0xfb,0xff,0xdd,0xe1,0x35,0x00,0xab,0x5a,0xc3,0xff,0xdd,0x6a,0xc6,0xff,0x14,0xfe,0x1c,0x00,0xcd,0x11,0xf4,0xff,0x0e,0x17,0x10,0x00,0xd6,0xd6,0xf4,0xff
.byte 0xb0,0x75,0xbe,0xf6,0xd4,0xb0,0xde,0x6b,0xb2,0xfc,0x96,0x86,0x21,0xe9,0xb8,0x8c,0x36,0xaa,0x0a,0x3a,0x98,0xa1,0x1d,0xe8,0x4a,0x29,0x36,0x20,0x32,0x16,0xa8,0xe9
.byte 0x21,0xca,0x00,0x09,0x45,0x7f,0x04,0x00,0x21,0xca,0x00,0x09,0x45,0x7f,0x04,0x00,0x21,0xca,0x00,0x09,0x45,0x7f,0x04,0x00,0x21,0xca,0x00,0x09,0x45,0x7f,0x04,0x00
.byte 0x06,0x1c,0x80,0x00,0xfe,0x3f,0x00,0x00,0x06,0x1c,0x80,0x00,0xfe,0x3f,0x00,0x00,0x06,0x1c,0x80,0x00,0xfe,0x3f,0x00,0x00,0x06,0x1c,0x80,0x00,0xfe,0x3f,0x00,0x00
.section .note.GNU-stack,"",@progbits
.text
.globl row_a
.p2align 6
row_a:
	lea r9, [rip+row_a_t]
	vmovdqu ymm15, YMMWORD PTR [r9]
	vmovdqu ymm14, YMMWORD PTR [r9+32]
	mov r8, rdi
	lea r10, [r9+64]
	mov ecx, 16
20:
	vmovdqu ymm0, YMMWORD PTR [rsi+0]
	vmovdqu ymm1, YMMWORD PTR [rdx+0]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuldq ymm5, ymm0, ymm1
	vpmuldq ymm6, ymm2, ymm3
	vmovdqu ymm0, YMMWORD PTR [rsi+32]
	vmovdqu ymm1, YMMWORD PTR [rdx+32]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuldq ymm7, ymm0, ymm1
	vpmuldq ymm8, ymm2, ymm3
	vmovdqu ymm0, YMMWORD PTR [rsi+1024]
	vmovdqu ymm1, YMMWORD PTR [rdx+1024]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuldq ymm0, ymm0, ymm1
	vpmuldq ymm2, ymm2, ymm3
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+1056]
	vmovdqu ymm1, YMMWORD PTR [rdx+1056]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuldq ymm0, ymm0, ymm1
	vpmuldq ymm2, ymm2, ymm3
	vpaddq ymm7, ymm7, ymm0
	vpaddq ymm8, ymm8, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+2048]
	vmovdqu ymm1, YMMWORD PTR [rdx+2048]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuldq ymm0, ymm0, ymm1
	vpmuldq ymm2, ymm2, ymm3
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+2080]
	vmovdqu ymm1, YMMWORD PTR [rdx+2080]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuldq ymm0, ymm0, ymm1
	vpmuldq ymm2, ymm2, ymm3
	vpaddq ymm7, ymm7, ymm0
	vpaddq ymm8, ymm8, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+3072]
	vmovdqu ymm1, YMMWORD PTR [rdx+3072]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuldq ymm0, ymm0, ymm1
	vpmuldq ymm2, ymm2, ymm3
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+3104]
	vmovdqu ymm1, YMMWORD PTR [rdx+3104]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuldq ymm0, ymm0, ymm1
	vpmuldq ymm2, ymm2, ymm3
	vpaddq ymm7, ymm7, ymm0
	vpaddq ymm8, ymm8, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+4096]
	vmovdqu ymm1, YMMWORD PTR [rdx+4096]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuldq ymm0, ymm0, ymm1
	vpmuldq ymm2, ymm2, ymm3
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+4128]
	vmovdqu ymm1, YMMWORD PTR [rdx+4128]
	vpshufd ymm2, ymm0, 245
	vpshufd ymm3, ymm1, 245
	vpmuldq ymm0, ymm0, ymm1
	vpmuldq ymm2, ymm2, ymm3
	vpaddq ymm7, ymm7, ymm0
	vpaddq ymm8, ymm8, ymm2
	vpsubq ymm9, ymm6, ymm5
	vpaddq ymm5, ymm5, ymm6
	vpsubq ymm10, ymm8, ymm7
	vpaddq ymm7, ymm7, ymm8
	vpmuldq ymm0, ymm5, ymm14
	vpmuldq ymm0, ymm0, ymm15
	vpsubq ymm5, ymm5, ymm0
	vpmuldq ymm1, ymm7, ymm14
	vpmuldq ymm1, ymm1, ymm15
	vpsubq ymm7, ymm7, ymm1
	vpmuldq ymm2, ymm9, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpsubq ymm9, ymm9, ymm2
	vpmuldq ymm3, ymm10, ymm14
	vpmuldq ymm3, ymm3, ymm15
	vpsubq ymm10, ymm10, ymm3
	vshufps ymm5, ymm5, ymm7, 0xDD
	vshufps ymm6, ymm9, ymm10, 0xDD
	vmovdqu ymm13, YMMWORD PTR [r10]
	vmovdqu ymm12, YMMWORD PTR [r10+32]
	vpshufd ymm11, ymm12, 245
	vpshufd ymm4, ymm6, 245
	vpmuldq ymm2, ymm6, ymm12
	vpmuldq ymm4, ymm4, ymm11
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm6, ymm6, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm6, ymm6, ymm2
	vshufps ymm0, ymm5, ymm6, 0x88
	vshufps ymm1, ymm5, ymm6, 0xDD
	vmovdqu ymm13, YMMWORD PTR [r10+64]
	vmovdqu ymm12, YMMWORD PTR [r10+96]
	vpshufd ymm11, ymm12, 245
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm2, ymm3, ymm12
	vpmuldq ymm4, ymm4, ymm11
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm3, ymm3, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm3, ymm3, ymm2
	vmovdqu YMMWORD PTR [r8], ymm0
	vmovdqu YMMWORD PTR [r8+32], ymm3
	add r8, 64
	add rsi, 64
	add rdx, 64
	add r10, 128
	sub ecx, 1
	jne 20b
	mov rdx, rdi
	mov ecx, 16
21:
	vmovdqu ymm5, YMMWORD PTR [rdx]
	vmovdqu ymm6, YMMWORD PTR [rdx+32]
	vperm2i128 ymm0, ymm5, ymm6, 0x20
	vperm2i128 ymm1, ymm5, ymm6, 0x31
	vmovdqu ymm13, YMMWORD PTR [r10]
	vmovdqu ymm12, YMMWORD PTR [r10+32]
	vpshufd ymm11, ymm12, 245
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm2, ymm3, ymm12
	vpmuldq ymm4, ymm4, ymm11
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm3, ymm3, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm3, ymm3, ymm2
	vshufps ymm5, ymm0, ymm3, 0x88
	vshufps ymm6, ymm0, ymm3, 0xDD
	vmovdqu ymm12, YMMWORD PTR [r10+64]
	vpshufd ymm13, ymm12, 245
	vpsubd ymm3, ymm6, ymm5
	vpaddd ymm5, ymm5, ymm6
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm2, ymm3, ymm12
	vpmuldq ymm4, ymm4, ymm12
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm3, ymm3, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm3, ymm3, ymm2
	vpermq ymm5, ymm5, 0xD8
	vpermq ymm3, ymm3, 0xD8
	vmovdqu YMMWORD PTR [rdx], ymm5
	vmovdqu YMMWORD PTR [rdx+32], ymm3
	add rdx, 64
	add r10, 96
	sub ecx, 1
	jne 21b
	mov rdx, rdi
	mov eax, 4
24:
	vmovdqu ymm7, YMMWORD PTR [r10+0]
	vpshufd ymm8, ymm7, 245
	vmovdqu ymm9, YMMWORD PTR [r10+32]
	vpshufd ymm10, ymm9, 245
	vmovdqu ymm11, YMMWORD PTR [r10+64]
	vpshufd ymm12, ymm11, 245
	mov ecx, 2
25:
	vmovdqu ymm0, YMMWORD PTR [rdx+0]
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
	vmovdqu YMMWORD PTR [rdx+0], ymm0
	vmovdqu YMMWORD PTR [rdx+64], ymm3
	vmovdqu YMMWORD PTR [rdx+128], ymm6
	vmovdqu YMMWORD PTR [rdx+192], ymm5
	add rdx, 32
	sub ecx, 1
	jne 25b
	add rdx, 192
	add r10, 96
	sub eax, 1
	jne 24b
	mov rdx, rdi
	vmovdqu ymm7, YMMWORD PTR [r10+0]
	vpshufd ymm8, ymm7, 245
	vmovdqu ymm9, YMMWORD PTR [r10+32]
	vpshufd ymm10, ymm9, 245
	vmovdqu ymm11, YMMWORD PTR [r10+64]
	vpshufd ymm12, ymm11, 245
	vmovdqu ymm13, YMMWORD PTR [r10+96]
	vpshufd ymm14, ymm13, 245
	mov ecx, 8
26:
	vmovdqu ymm0, YMMWORD PTR [rdx+0]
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
	vmovdqu YMMWORD PTR [rdx+0], ymm0
	vmovdqu YMMWORD PTR [rdx+256], ymm3
	vmovdqu YMMWORD PTR [rdx+512], ymm6
	vmovdqu YMMWORD PTR [rdx+768], ymm5
	add rdx, 32
	sub ecx, 1
	jne 26b
	vzeroupper
	ret
.section .rodata
.p2align 6
row_a_t:
.long 8380417,8380417,8380417,8380417,8380417,8380417,8380417,8380417
.long 58728449,58728449,58728449,58728449,58728449,58728449,58728449,58728449
.long 4294235862,1054478,4291193565,4290992811,4294185421,1900052,3531229,4294664291
.long 3920107058,540420426,2360928545,2258042034,3894256024,973777462,1809756372,4139677104
.long 1744507,4293045043,1744507,4293045043,4292730570,4291148669,4292730570,4291148669
.long 894060583,3309811812,894060583,3309811812,3148644265,2337919326,3148644265,2337919326
.long 4294574589,2926054,4292774209,2358373,4293250482,4291952876,3123762,4292782212
.long 4093704791,1499603926,3171009271,1208667171,3415099387,2750075757,1600929361,3175110812
.long 4292613081,4294639448,4292613081,4294639448,1011223,348812,1011223,348812
.long 3088431102,4126945056,3088431102,4126945056,518252220,178766299,518252220,178766299
.long 4293453144,140244,4294413578,508145,3430436,860144,4293863952,3105558
.long 3518963749,71875110,4011186584,260424530,1758099917,440824168,3729503024,1591599803
.long 4294508133,2312838,4294508133,2312838,4294314021,4291499631,4294314021,4291499631
.long 4059646062,1185330464,4059646062,1185330464,3960163579,2517787501,3960163579,2517787501
.long 4294196855,545376,3020393,4293596779,214880,3363542,4294955417,3994671
.long 3900115954,279505433,1547952704,3592576747,110126092,1723816713,4288879303,2047270596
.long 4292188508,4292191541,4292188508,4292191541,2683270,1356448,2683270,1356448
.long 2870837258,2872391672,2870837258,2872391672,1375177022,695180180,1375177022,695180180
.long 4291598023,1163598,1723229,4293351766,2028038,1665318,2569011,3980599
.long 2568213443,596344473,883155599,3467007480,1039370342,853476187,1316619236,2040058690
.long 3374250,4293740635,3374250,4293740635,2925816,3901472,2925816,3901472
.long 1729304568,3666303009,1729304568,3666303009,1499481951,1999506068,1499481951,1999506068
.long 4290944546,749577,3009748,2647994,4148469,4292354443,4294628876,4291933554
.long 2233306201,384158533,1542497137,1357098057,2126092136,2955879016,4121526901,2740173224
.long 621164,2461387,621164,2461387,3035980,4293649618,3035980,4293649618
.long 318346816,1261461890,318346816,1261461890,1555941048,3619656758,1555941048,3619656758
.long 4293132770,4294242492,4293574137,2491325,4293779411,507927,1994046,4293490311
.long 3354771937,3923504936,3580972713,1276805128,3686175726,260312805,1021949428,3538011852
.long 4292605233,4290784381,4292605233,4290784381,4293667280,3482206,4293667280,3482206
.long 3084408998,2151221570,3084408998,2151221570,3628708540,1784632064,3628708540,1784632064
.long 4292223885,527981,4292933489,4292592894,4293787683,586241,2105286,4293343942
.long 2888967985,270590488,3252640339,3078085256,3690415129,300448763,1078959975,3462997677
.long 4292712569,1787943,4292712569,1787943,4292576207,4292388043,4292576207,4292388043
.long 3139418744,916321552,3139418744,916321552,3069533161,2973099031,3069533161,2973099031
.long 4292788331,4294148535,4291495227,4040196,4293087418,2039144,4293045302,4294508556
.long 3178246802,3875351933,2515530449,2070602178,3331529017,1045062172,3309944549,4059862850
.long 3258457,235407,3258457,235407,4291717142,1736313,4291717142,1736313
.long 1669960606,120646188,1669960606,120646188,2629261981,889861155,2629261981,889861155
.long 4292748829,4293657035,2513018,4294877995,613238,4293612404,141835,2998219
.long 3158002010,3623457973,1287922800,4249200495,314284737,3600584567,72690498,1536588520
.long 4291770048,4291478913,4291770048,4291478913,1987814,4290800871,1987814,4290800871
.long 2656376329,2507169517,2656376329,2507169517,1018755525,2159672702,1018755525,2159672702
.long 4294954879,1254190,4291128817,1239911,2642980,3195676,2296099,3747250
.long 4288603578,642772911,2327745167,635454918,1354528380,1637785316,1176751719,1920467227
.long 4291632913,169688,4291632913,169688,2462444,4294401693,2462444,4294401693
.long 2586094583,86965173,2586094583,86965173,1262003603,4005095517,1262003603,4005095517
.long 4291786840,4294698840,4293240208,2192938,4291355546,2387513,4293194708,4290821032
.long 2664982236,4157383481,3409833957,1123881663,2443943877,1223601433,3386515188,2170005223
.long 4292005032,482649,4292005032,482649,1148858,1528066,1148858,1528066
.long 2776805729,247357819,2776805729,247357819,588790216,783134478,588790216,783134478
.long 4292511919,4294716850,4291198348,2678278,635956,4291416290,4291556728,4293282143
.long 3036585534,4166613614,2363379834,1372618620,325927722,2475075203,2547049738,3431325663
.long 4158088,4291983515,4158088,4291983515,4293857780,2811291,4293857780,2811291
.long 2131021878,2765778258,2131021878,2765778258,3726339872,1440787840,3726339872,1440787840
.long 4291207831,4291010352,4292513151,1009365,1596822,4292987799,822541,4294939484
.long 2368239876,2267031804,3037216934,517299994,818371958,3280474237,421552614,4280713634
.long 4291151571,2028118,4291151571,2028118,1937570,2508980,1937570,2508980
.long 2339406602,1039411342,2339406602,1039411342,993005454,1285853323,993005454,1285853323
.long 4291250350,4291682381,4291001990,636927,4292670899,4291010551,87208,1182243
.long 2390030882,2611446954,2262746275,326425360,3118062852,2267133792,44694137,605900043
.long 4294693236,4291744489,4294693236,4291744489,4291845856,4183372,4291845856,4183372
.long 4154511429,2643277330,4154511429,2643277330,2695227961,2143979939,2695227961,2143979939
.long 2772600,4294908148,4293511406,4292307771,4293187069,2660408,4293031876,1753
.long 1420958686,4264653921,3548823048,2931959596,3382600197,1363460238,3303063718,898413
.long 3852015,1277625,3852015,1277625,4292331823,3073009,4292331823,3073009
.long 1974159335,654783359,1974159335,654783359,2944286257,1574918427,2944286257,1574918427
.long 1858416,3345963,1858416,3345963,1858416,3345963,1858416,3345963
.long 952438995,1714807468,952438995,1714807468,952438995,1714807468,952438995,1714807468
.long 1170414139,2283733,1170414139,2283733,1170414139,2283733,1170414139,2283733
.long 1853806,2917338,1853806,2917338,1853806,2917338,1853806,2917338
.long 950076368,1495136972,950076368,1495136972,950076368,1495136972,950076368,1495136972
.long 1443016191,2815639,1443016191,2815639,1443016191,2815639,1443016191,2815639
.long 3870317,556856,3870317,556856,3870317,556856,3870317,556856
.long 1983539117,285388938,1983539117,285388938,1983539117,285388938,1983539117,285388938
.long 2457603038,4291382198,2457603038,4291382198,2457603038,4291382198,2457603038,4291382198
.long 3192354,4292069982,3192354,4292069982,3192354,4292069982,3192354,4292069982
.long 1636082790,2810092632,1636082790,2810092632,1636082790,2810092632,1636082790,2810092632
.long 3965620171,4294324668,3965620171,4294324668,3965620171,4294324668,3965620171,4294324668
.long 4291017243,4293250308,4291017243,4293250308,4291017243,4293250308,4291017243,4293250308
.long 2270563444,3415010212,2270563444,3415010212,2270563444,3415010212,2270563444,3415010212
.long 748618600,1460718,748618600,1460718,748618600,1460718,748618600,1460718
.long 4293031497,3756790,4293031497,3756790,4293031497,3756790,4293031497,3756790
.long 3302869481,1925356481,3302869481,1925356481,3302869481,1925356481,3302869481,1925356481
.long 1257667337,2453983,1257667337,2453983,1257667337,2453983,1257667337,2453983
.long 4291392830,4294149760,4291392830,4294149760,4291392830,4294149760,4291392830,4294149760
.long 2463051943,3875979746,2463051943,3875979746,2463051943,3875979746,2463051943,3875979746
.long 878576921,1714295,878576921,1714295,878576921,1714295,878576921,1714295
.long 1759347,3415069,1759347,3415069,1759347,3415069,1759347,3415069
.long 901666090,1750224323,901666090,1750224323,901666090,1750224323,901666090,1750224323
.long 2640679466,4291739420,2640679466,4291739420,2640679466,4291739420,2640679466,4291739420
.long 2156050,3241972,2156050,3241972,2156050,3241972,2156050,3241972
.long 1104976547,1661512036,1104976547,1661512036,1104976547,1661512036,1104976547,1661512036
.long 3610299525,4293631360,3610299525,4293631360,3610299525,4293631360,3610299525,4293631360
.long 4290948307,2071829,4290948307,2071829,4290948307,2071829,4290948307,2071829
.long 2235233715,1061813248,2235233715,1061813248,2235233715,1061813248,2235233715,1061813248
.long 346752664,676590,346752664,676590,346752664,676590,346752664,676590
.long 4291460916,1095468,4291460916,1095468,4291460916,1095468,4291460916,1095468
.long 2497946047,561427818,2497946047,561427818,2497946047,561427818,2497946047,561427818
.long 4072478048,4294533171,4072478048,4294533171,4072478048,4294533171,4072478048,4294533171
.long 928749,394148,928749,394148,928749,394148,928749,394148
.long 475984260,202001019,475984260,202001019,475984260,202001019,475984260,202001019
.long 2488689264,4291442854,2488689264,4291442854,2488689264,4291442854,2488689264,4291442854
.long 1159875,3704823,1159875,3704823,1159875,3704823,1159875,3704823
.long 594436433,1898723372,594436433,1898723372,594436433,1898723372,594436433,1898723372
.long 3436726392,4293292681,3436726392,4293292681,3436726392,4293292681,3436726392,4293292681
.long 2101410,4291856478,2101410,4291856478,2101410,4291856478,2101410,4291856478
.long 1076973524,2700671741,1076973524,2700671741,1076973524,2700671741,1076973524,2700671741
.long 1364982364,2663378,1364982364,2663378,1364982364,2663378,1364982364,2663378
.long 4291380850,2740543,4291380850,2740543,4291380850,2740543,4291380850,2740543
.long 2456912187,1404529459,2456912187,1404529459,2456912187,1404529459,2456912187,1404529459
.long 2212650896,4290904243,2212650896,4290904243,2212650896,4290904243,2212650896,4290904243
.long 3182878,3602218,3182878,3602218,3182878,3602218,3182878,3602218
.long 1631226336,1846138265,1631226336,1846138265,1631226336,1846138265,1631226336,1846138265
.long 2567661992,4291596947,2567661992,4291596947,2567661992,4291596947,2567661992,4291596947
.long 2654233052,4291765866,2654233052,4291765866,2654233052,4291765866,2654233052,4291765866
.long 285697463,557458,285697463,557458,285697463,557458,285697463,557458
.long 3669113561,4293746119,3669113561,4293746119,3669113561,4293746119,3669113561,4293746119
.long 2682805976,4291821618,2682805976,4291821618,2682805976,4291821618,2682805976,4291821618
.long 1929495947,3764867,1929495947,3764867,1929495947,3764867,1929495947,3764867
.long 3779781879,4293962057,3779781879,4293962057,3779781879,4293962057,3779781879,4293962057
.long 2817056488,4292083570,2817056488,4292083570,2817056488,4292083570,2817056488,4292083570
.long 1374673747,2682288,1374673747,2682288,1374673747,2682288,1374673747,2682288
.long 1091570561,2129892,1091570561,2129892,1091570561,2129892,1091570561,2129892
.long 2654200252,4291765802,2654200252,4291765802,2654200252,4291765802,2654200252,4291765802
.long 3986604501,4294365613,3986604501,4294365613,3986604501,4294365613,3986604501,4294365613
.long 1815525077,3542485,1815525077,3542485,1815525077,3542485,1815525077,3542485
.long 151046689,294725,151046689,294725,151046689,294725,151046689,294725
.long 1929875198,3765607,1929875198,3765607,1929875198,3765607,1929875198,3765607
.long 1927777021,3761513,1927777021,3761513,1927777021,3761513,1927777021,3761513
.long 8395782,16382,8395782,16382,8395782,16382,8395782,16382
.text
.globl row_b
.p2align 6
row_b:
	lea r9, [rip+row_b_t]
	vmovdqu ymm15, YMMWORD PTR [r9]
	vmovdqu ymm14, YMMWORD PTR [r9+32]
	mov r8, rdi
	lea r10, [r9+64]
	mov ecx, 16
20:
	vmovdqu ymm0, YMMWORD PTR [rsi+0]
	vmovdqu ymm1, YMMWORD PTR [rdx+0]
	vmovshdup ymm2, YMMWORD PTR [rsi+0]
	vmovshdup ymm3, YMMWORD PTR [rdx+0]
	vpmuldq ymm5, ymm0, ymm1
	vpmuldq ymm6, ymm2, ymm3
	vmovdqu ymm0, YMMWORD PTR [rsi+32]
	vmovdqu ymm1, YMMWORD PTR [rdx+32]
	vmovshdup ymm2, YMMWORD PTR [rsi+32]
	vmovshdup ymm3, YMMWORD PTR [rdx+32]
	vpmuldq ymm7, ymm0, ymm1
	vpmuldq ymm8, ymm2, ymm3
	vmovdqu ymm0, YMMWORD PTR [rsi+1024]
	vmovdqu ymm1, YMMWORD PTR [rdx+1024]
	vmovshdup ymm2, YMMWORD PTR [rsi+1024]
	vmovshdup ymm3, YMMWORD PTR [rdx+1024]
	vpmuldq ymm0, ymm0, ymm1
	vpmuldq ymm2, ymm2, ymm3
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+1056]
	vmovdqu ymm1, YMMWORD PTR [rdx+1056]
	vmovshdup ymm2, YMMWORD PTR [rsi+1056]
	vmovshdup ymm3, YMMWORD PTR [rdx+1056]
	vpmuldq ymm0, ymm0, ymm1
	vpmuldq ymm2, ymm2, ymm3
	vpaddq ymm7, ymm7, ymm0
	vpaddq ymm8, ymm8, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+2048]
	vmovdqu ymm1, YMMWORD PTR [rdx+2048]
	vmovshdup ymm2, YMMWORD PTR [rsi+2048]
	vmovshdup ymm3, YMMWORD PTR [rdx+2048]
	vpmuldq ymm0, ymm0, ymm1
	vpmuldq ymm2, ymm2, ymm3
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+2080]
	vmovdqu ymm1, YMMWORD PTR [rdx+2080]
	vmovshdup ymm2, YMMWORD PTR [rsi+2080]
	vmovshdup ymm3, YMMWORD PTR [rdx+2080]
	vpmuldq ymm0, ymm0, ymm1
	vpmuldq ymm2, ymm2, ymm3
	vpaddq ymm7, ymm7, ymm0
	vpaddq ymm8, ymm8, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+3072]
	vmovdqu ymm1, YMMWORD PTR [rdx+3072]
	vmovshdup ymm2, YMMWORD PTR [rsi+3072]
	vmovshdup ymm3, YMMWORD PTR [rdx+3072]
	vpmuldq ymm0, ymm0, ymm1
	vpmuldq ymm2, ymm2, ymm3
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+3104]
	vmovdqu ymm1, YMMWORD PTR [rdx+3104]
	vmovshdup ymm2, YMMWORD PTR [rsi+3104]
	vmovshdup ymm3, YMMWORD PTR [rdx+3104]
	vpmuldq ymm0, ymm0, ymm1
	vpmuldq ymm2, ymm2, ymm3
	vpaddq ymm7, ymm7, ymm0
	vpaddq ymm8, ymm8, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+4096]
	vmovdqu ymm1, YMMWORD PTR [rdx+4096]
	vmovshdup ymm2, YMMWORD PTR [rsi+4096]
	vmovshdup ymm3, YMMWORD PTR [rdx+4096]
	vpmuldq ymm0, ymm0, ymm1
	vpmuldq ymm2, ymm2, ymm3
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+4128]
	vmovdqu ymm1, YMMWORD PTR [rdx+4128]
	vmovshdup ymm2, YMMWORD PTR [rsi+4128]
	vmovshdup ymm3, YMMWORD PTR [rdx+4128]
	vpmuldq ymm0, ymm0, ymm1
	vpmuldq ymm2, ymm2, ymm3
	vpaddq ymm7, ymm7, ymm0
	vpaddq ymm8, ymm8, ymm2
	vpsubq ymm9, ymm6, ymm5
	vpaddq ymm5, ymm5, ymm6
	vpsubq ymm10, ymm8, ymm7
	vpaddq ymm7, ymm7, ymm8
	vpmuldq ymm0, ymm5, ymm14
	vpmuldq ymm0, ymm0, ymm15
	vpsubq ymm5, ymm5, ymm0
	vpmuldq ymm1, ymm7, ymm14
	vpmuldq ymm1, ymm1, ymm15
	vpsubq ymm7, ymm7, ymm1
	vpmuldq ymm2, ymm9, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpsubq ymm9, ymm9, ymm2
	vpmuldq ymm3, ymm10, ymm14
	vpmuldq ymm3, ymm3, ymm15
	vpsubq ymm10, ymm10, ymm3
	vshufps ymm5, ymm5, ymm7, 0xDD
	vshufps ymm6, ymm9, ymm10, 0xDD
	vmovdqu ymm13, YMMWORD PTR [r10]
	vmovdqu ymm12, YMMWORD PTR [r10+32]
	vmovshdup ymm11, YMMWORD PTR [r10+32]
	vpshufd ymm4, ymm6, 245
	vpmuldq ymm2, ymm6, ymm12
	vpmuldq ymm4, ymm4, ymm11
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm6, ymm6, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm6, ymm6, ymm2
	vshufps ymm0, ymm5, ymm6, 0x88
	vshufps ymm1, ymm5, ymm6, 0xDD
	vmovdqu ymm13, YMMWORD PTR [r10+64]
	vmovdqu ymm12, YMMWORD PTR [r10+96]
	vmovshdup ymm11, YMMWORD PTR [r10+96]
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm2, ymm3, ymm12
	vpmuldq ymm4, ymm4, ymm11
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm3, ymm3, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm3, ymm3, ymm2
	vmovdqu YMMWORD PTR [r8], ymm0
	vmovdqu YMMWORD PTR [r8+32], ymm3
	add r8, 64
	add rsi, 64
	add rdx, 64
	add r10, 128
	sub ecx, 1
	jne 20b
	mov rdx, rdi
	mov ecx, 16
21:
	vmovdqu ymm5, YMMWORD PTR [rdx]
	vmovdqu ymm6, YMMWORD PTR [rdx+32]
	vperm2i128 ymm0, ymm5, ymm6, 0x20
	vperm2i128 ymm1, ymm5, ymm6, 0x31
	vmovdqu ymm13, YMMWORD PTR [r10]
	vmovdqu ymm12, YMMWORD PTR [r10+32]
	vmovshdup ymm11, YMMWORD PTR [r10+32]
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm2, ymm3, ymm12
	vpmuldq ymm4, ymm4, ymm11
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm3, ymm3, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm3, ymm3, ymm2
	vshufps ymm5, ymm0, ymm3, 0x88
	vshufps ymm6, ymm0, ymm3, 0xDD
	vmovdqu ymm12, YMMWORD PTR [r10+64]
	vmovshdup ymm13, YMMWORD PTR [r10+64]
	vpsubd ymm3, ymm6, ymm5
	vpaddd ymm5, ymm5, ymm6
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm2, ymm3, ymm12
	vpmuldq ymm4, ymm4, ymm12
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm3, ymm3, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm3, ymm3, ymm2
	vpermq ymm5, ymm5, 0xD8
	vpermq ymm3, ymm3, 0xD8
	vmovdqu YMMWORD PTR [rdx], ymm5
	vmovdqu YMMWORD PTR [rdx+32], ymm3
	add rdx, 64
	add r10, 96
	sub ecx, 1
	jne 21b
	mov rdx, rdi
	mov eax, 4
24:
	vmovdqu ymm7, YMMWORD PTR [r10+0]
	vmovshdup ymm8, YMMWORD PTR [r10+0]
	vmovdqu ymm9, YMMWORD PTR [r10+32]
	vmovshdup ymm10, YMMWORD PTR [r10+32]
	vmovdqu ymm11, YMMWORD PTR [r10+64]
	vmovshdup ymm12, YMMWORD PTR [r10+64]
	mov ecx, 2
25:
	vmovdqu ymm0, YMMWORD PTR [rdx+0]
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
	vmovdqu YMMWORD PTR [rdx+0], ymm0
	vmovdqu YMMWORD PTR [rdx+64], ymm3
	vmovdqu YMMWORD PTR [rdx+128], ymm6
	vmovdqu YMMWORD PTR [rdx+192], ymm5
	add rdx, 32
	sub ecx, 1
	jne 25b
	add rdx, 192
	add r10, 96
	sub eax, 1
	jne 24b
	mov rdx, rdi
	vmovdqu ymm7, YMMWORD PTR [r10+0]
	vmovshdup ymm8, YMMWORD PTR [r10+0]
	vmovdqu ymm9, YMMWORD PTR [r10+32]
	vmovshdup ymm10, YMMWORD PTR [r10+32]
	vmovdqu ymm11, YMMWORD PTR [r10+64]
	vmovshdup ymm12, YMMWORD PTR [r10+64]
	vmovdqu ymm13, YMMWORD PTR [r10+96]
	vmovshdup ymm14, YMMWORD PTR [r10+96]
	mov ecx, 8
26:
	vmovdqu ymm0, YMMWORD PTR [rdx+0]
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
	vmovdqu YMMWORD PTR [rdx+0], ymm0
	vmovdqu YMMWORD PTR [rdx+256], ymm3
	vmovdqu YMMWORD PTR [rdx+512], ymm6
	vmovdqu YMMWORD PTR [rdx+768], ymm5
	add rdx, 32
	sub ecx, 1
	jne 26b
	vzeroupper
	ret
.section .rodata
.p2align 6
row_b_t:
.long 8380417,8380417,8380417,8380417,8380417,8380417,8380417,8380417
.long 58728449,58728449,58728449,58728449,58728449,58728449,58728449,58728449
.long 4294235862,1054478,4291193565,4290992811,4294185421,1900052,3531229,4294664291
.long 3920107058,540420426,2360928545,2258042034,3894256024,973777462,1809756372,4139677104
.long 1744507,4293045043,1744507,4293045043,4292730570,4291148669,4292730570,4291148669
.long 894060583,3309811812,894060583,3309811812,3148644265,2337919326,3148644265,2337919326
.long 4294574589,2926054,4292774209,2358373,4293250482,4291952876,3123762,4292782212
.long 4093704791,1499603926,3171009271,1208667171,3415099387,2750075757,1600929361,3175110812
.long 4292613081,4294639448,4292613081,4294639448,1011223,348812,1011223,348812
.long 3088431102,4126945056,3088431102,4126945056,518252220,178766299,518252220,178766299
.long 4293453144,140244,4294413578,508145,3430436,860144,4293863952,3105558
.long 3518963749,71875110,4011186584,260424530,1758099917,440824168,3729503024,1591599803
.long 4294508133,2312838,4294508133,2312838,4294314021,4291499631,4294314021,4291499631
.long 4059646062,1185330464,4059646062,1185330464,3960163579,2517787501,3960163579,2517787501
.long 4294196855,545376,3020393,4293596779,214880,3363542,4294955417,3994671
.long 3900115954,279505433,1547952704,3592576747,110126092,1723816713,4288879303,2047270596
.long 4292188508,4292191541,4292188508,4292191541,2683270,1356448,2683270,1356448
.long 2870837258,2872391672,2870837258,2872391672,1375177022,695180180,1375177022,695180180
.long 4291598023,1163598,1723229,4293351766,2028038,1665318,2569011,3980599
.long 2568213443,596344473,883155599,3467007480,1039370342,853476187,1316619236,2040058690
.long 3374250,4293740635,3374250,4293740635,2925816,3901472,2925816,3901472
.long 1729304568,3666303009,1729304568,3666303009,1499481951,1999506068,1499481951,1999506068
.long 4290944546,749577,3009748,2647994,4148469,4292354443,4294628876,4291933554
.long 2233306201,384158533,1542497137,1357098057,2126092136,2955879016,4121526901,2740173224
.long 621164,2461387,621164,2461387,3035980,4293649618,3035980,4293649618
.long 318346816,1261461890,318346816,1261461890,1555941048,3619656758,1555941048,3619656758
.long 4293132770,4294242492,4293574137,2491325,4293779411,507927,1994046,4293490311
.long 3354771937,3923504936,3580972713,1276805128,3686175726,260312805,1021949428,3538011852
.long 4292605233,4290784381,4292605233,4290784381,4293667280,3482206,4293667280,3482206
.long 3084408998,2151221570,3084408998,2151221570,3628708540,1784632064,3628708540,1784632064
.long 4292223885,527981,4292933489,4292592894,4293787683,586241,2105286,4293343942
.long 2888967985,270590488,3252640339,3078085256,3690415129,300448763,1078959975,3462997677
.long 4292712569,1787943,4292712569,1787943,4292576207,4292388043,4292576207,4292388043
.long 3139418744,916321552,3139418744,916321552,3069533161,2973099031,3069533161,2973099031
.long 4292788331,4294148535,4291495227,4040196,4293087418,2039144,4293045302,4294508556
.long 3178246802,3875351933,2515530449,2070602178,3331529017,1045062172,3309944549,4059862850
.long 3258457,235407,3258457,235407,4291717142,1736313,4291717142,1736313
.long 1669960606,120646188,1669960606,120646188,2629261981,889861155,2629261981,889861155
.long 4292748829,4293657035,2513018,4294877995,613238,4293612404,141835,2998219
.long 3158002010,3623457973,1287922800,4249200495,314284737,3600584567,72690498,1536588520
.long 4291770048,4291478913,4291770048,4291478913,1987814,4290800871,1987814,4290800871
.long 2656376329,2507169517,2656376329,2507169517,1018755525,2159672702,1018755525,2159672702
.long 4294954879,1254190,4291128817,1239911,2642980,3195676,2296099,3747250
.long 4288603578,642772911,2327745167,635454918,1354528380,1637785316,1176751719,1920467227
.long 4291632913,169688,4291632913,169688,2462444,4294401693,2462444,4294401693
.long 2586094583,86965173,2586094583,86965173,1262003603,4005095517,1262003603,4005095517
.long 4291786840,4294698840,4293240208,2192938,4291355546,2387513,4293194708,4290821032
.long 2664982236,4157383481,3409833957,1123881663,2443943877,1223601433,3386515188,2170005223
.long 4292005032,482649,4292005032,482649,1148858,1528066,1148858,1528066
.long 2776805729,247357819,2776805729,247357819,588790216,783134478,588790216,783134478
.long 4292511919,4294716850,4291198348,2678278,635956,4291416290,4291556728,4293282143
.long 3036585534,4166613614,2363379834,1372618620,325927722,2475075203,2547049738,3431325663
.long 4158088,4291983515,4158088,4291983515,4293857780,2811291,4293857780,2811291
.long 2131021878,2765778258,2131021878,2765778258,3726339872,1440787840,3726339872,1440787840
.long 4291207831,4291010352,4292513151,1009365,1596822,4292987799,822541,4294939484
.long 2368239876,2267031804,3037216934,517299994,818371958,3280474237,421552614,4280713634
.long 4291151571,2028118,4291151571,2028118,1937570,2508980,1937570,2508980
.long 2339406602,1039411342,2339406602,1039411342,993005454,1285853323,993005454,1285853323
.long 4291250350,4291682381,4291001990,636927,4292670899,4291010551,87208,1182243
.long 2390030882,2611446954,2262746275,326425360,3118062852,2267133792,44694137,605900043
.long 4294693236,4291744489,4294693236,4291744489,4291845856,4183372,4291845856,4183372
.long 4154511429,2643277330,4154511429,2643277330,2695227961,2143979939,2695227961,2143979939
.long 2772600,4294908148,4293511406,4292307771,4293187069,2660408,4293031876,1753
.long 1420958686,4264653921,3548823048,2931959596,3382600197,1363460238,3303063718,898413
.long 3852015,1277625,3852015,1277625,4292331823,3073009,4292331823,3073009
.long 1974159335,654783359,1974159335,654783359,2944286257,1574918427,2944286257,1574918427
.long 1858416,3345963,1858416,3345963,1858416,3345963,1858416,3345963
.long 952438995,1714807468,952438995,1714807468,952438995,1714807468,952438995,1714807468
.long 1170414139,2283733,1170414139,2283733,1170414139,2283733,1170414139,2283733
.long 1853806,2917338,1853806,2917338,1853806,2917338,1853806,2917338
.long 950076368,1495136972,950076368,1495136972,950076368,1495136972,950076368,1495136972
.long 1443016191,2815639,1443016191,2815639,1443016191,2815639,1443016191,2815639
.long 3870317,556856,3870317,556856,3870317,556856,3870317,556856
.long 1983539117,285388938,1983539117,285388938,1983539117,285388938,1983539117,285388938
.long 2457603038,4291382198,2457603038,4291382198,2457603038,4291382198,2457603038,4291382198
.long 3192354,4292069982,3192354,4292069982,3192354,4292069982,3192354,4292069982
.long 1636082790,2810092632,1636082790,2810092632,1636082790,2810092632,1636082790,2810092632
.long 3965620171,4294324668,3965620171,4294324668,3965620171,4294324668,3965620171,4294324668
.long 4291017243,4293250308,4291017243,4293250308,4291017243,4293250308,4291017243,4293250308
.long 2270563444,3415010212,2270563444,3415010212,2270563444,3415010212,2270563444,3415010212
.long 748618600,1460718,748618600,1460718,748618600,1460718,748618600,1460718
.long 4293031497,3756790,4293031497,3756790,4293031497,3756790,4293031497,3756790
.long 3302869481,1925356481,3302869481,1925356481,3302869481,1925356481,3302869481,1925356481
.long 1257667337,2453983,1257667337,2453983,1257667337,2453983,1257667337,2453983
.long 4291392830,4294149760,4291392830,4294149760,4291392830,4294149760,4291392830,4294149760
.long 2463051943,3875979746,2463051943,3875979746,2463051943,3875979746,2463051943,3875979746
.long 878576921,1714295,878576921,1714295,878576921,1714295,878576921,1714295
.long 1759347,3415069,1759347,3415069,1759347,3415069,1759347,3415069
.long 901666090,1750224323,901666090,1750224323,901666090,1750224323,901666090,1750224323
.long 2640679466,4291739420,2640679466,4291739420,2640679466,4291739420,2640679466,4291739420
.long 2156050,3241972,2156050,3241972,2156050,3241972,2156050,3241972
.long 1104976547,1661512036,1104976547,1661512036,1104976547,1661512036,1104976547,1661512036
.long 3610299525,4293631360,3610299525,4293631360,3610299525,4293631360,3610299525,4293631360
.long 4290948307,2071829,4290948307,2071829,4290948307,2071829,4290948307,2071829
.long 2235233715,1061813248,2235233715,1061813248,2235233715,1061813248,2235233715,1061813248
.long 346752664,676590,346752664,676590,346752664,676590,346752664,676590
.long 4291460916,1095468,4291460916,1095468,4291460916,1095468,4291460916,1095468
.long 2497946047,561427818,2497946047,561427818,2497946047,561427818,2497946047,561427818
.long 4072478048,4294533171,4072478048,4294533171,4072478048,4294533171,4072478048,4294533171
.long 928749,394148,928749,394148,928749,394148,928749,394148
.long 475984260,202001019,475984260,202001019,475984260,202001019,475984260,202001019
.long 2488689264,4291442854,2488689264,4291442854,2488689264,4291442854,2488689264,4291442854
.long 1159875,3704823,1159875,3704823,1159875,3704823,1159875,3704823
.long 594436433,1898723372,594436433,1898723372,594436433,1898723372,594436433,1898723372
.long 3436726392,4293292681,3436726392,4293292681,3436726392,4293292681,3436726392,4293292681
.long 2101410,4291856478,2101410,4291856478,2101410,4291856478,2101410,4291856478
.long 1076973524,2700671741,1076973524,2700671741,1076973524,2700671741,1076973524,2700671741
.long 1364982364,2663378,1364982364,2663378,1364982364,2663378,1364982364,2663378
.long 4291380850,2740543,4291380850,2740543,4291380850,2740543,4291380850,2740543
.long 2456912187,1404529459,2456912187,1404529459,2456912187,1404529459,2456912187,1404529459
.long 2212650896,4290904243,2212650896,4290904243,2212650896,4290904243,2212650896,4290904243
.long 3182878,3602218,3182878,3602218,3182878,3602218,3182878,3602218
.long 1631226336,1846138265,1631226336,1846138265,1631226336,1846138265,1631226336,1846138265
.long 2567661992,4291596947,2567661992,4291596947,2567661992,4291596947,2567661992,4291596947
.long 2654233052,4291765866,2654233052,4291765866,2654233052,4291765866,2654233052,4291765866
.long 285697463,557458,285697463,557458,285697463,557458,285697463,557458
.long 3669113561,4293746119,3669113561,4293746119,3669113561,4293746119,3669113561,4293746119
.long 2682805976,4291821618,2682805976,4291821618,2682805976,4291821618,2682805976,4291821618
.long 1929495947,3764867,1929495947,3764867,1929495947,3764867,1929495947,3764867
.long 3779781879,4293962057,3779781879,4293962057,3779781879,4293962057,3779781879,4293962057
.long 2817056488,4292083570,2817056488,4292083570,2817056488,4292083570,2817056488,4292083570
.long 1374673747,2682288,1374673747,2682288,1374673747,2682288,1374673747,2682288
.long 1091570561,2129892,1091570561,2129892,1091570561,2129892,1091570561,2129892
.long 2654200252,4291765802,2654200252,4291765802,2654200252,4291765802,2654200252,4291765802
.long 3986604501,4294365613,3986604501,4294365613,3986604501,4294365613,3986604501,4294365613
.long 1815525077,3542485,1815525077,3542485,1815525077,3542485,1815525077,3542485
.long 151046689,294725,151046689,294725,151046689,294725,151046689,294725
.long 1929875198,3765607,1929875198,3765607,1929875198,3765607,1929875198,3765607
.long 1927777021,3761513,1927777021,3761513,1927777021,3761513,1927777021,3761513
.long 8395782,16382,8395782,16382,8395782,16382,8395782,16382
.text
.globl dot_sh
.p2align 6
dot_sh:
	push rdi
	call dot_sh_d
	pop rdi
	jmp dot_sh_i
.p2align 6
dot_sh_d:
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
	vmovshdup ymm6, YMMWORD PTR [r10]
	vmovshdup ymm3, YMMWORD PTR [rdx]
	vpmuldq ymm6, ymm6, ymm3
	vpmuldq ymm0, ymm0, ymm1
	vmovdqa ymm5, ymm0
	vmovdqu ymm0, YMMWORD PTR [r10+1024]
	vmovdqu ymm1, YMMWORD PTR [rdx+1024]
	vmovshdup ymm2, YMMWORD PTR [r10+1024]
	vmovshdup ymm3, YMMWORD PTR [rdx+1024]
	vpmuldq ymm2, ymm2, ymm3
	vpmuldq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+2048]
	vmovdqu ymm1, YMMWORD PTR [rdx+2048]
	vmovshdup ymm2, YMMWORD PTR [r10+2048]
	vmovshdup ymm3, YMMWORD PTR [rdx+2048]
	vpmuldq ymm2, ymm2, ymm3
	vpmuldq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+3072]
	vmovdqu ymm1, YMMWORD PTR [rdx+3072]
	vmovshdup ymm2, YMMWORD PTR [r10+3072]
	vmovshdup ymm3, YMMWORD PTR [rdx+3072]
	vpmuldq ymm2, ymm2, ymm3
	vpmuldq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+4096]
	vmovdqu ymm1, YMMWORD PTR [rdx+4096]
	vmovshdup ymm2, YMMWORD PTR [r10+4096]
	vmovshdup ymm3, YMMWORD PTR [rdx+4096]
	vpmuldq ymm2, ymm2, ymm3
	vpmuldq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vpmuludq ymm2, ymm5, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm5, ymm5, ymm2
	vpsrlq ymm5, ymm5, 32
	vpmuludq ymm2, ymm6, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm6, ymm6, ymm2
	vpor ymm5, ymm5, ymm6
	vmovdqu YMMWORD PTR [r8], ymm5
	add r8, 32
	add r10, 32
	add rdx, 32
	sub rcx, 1
	jne 20b
	vzeroupper
	ret
	.p2align 6
dot_sh_i:
	lea r9, [rip+zet]
	vmovdqu ymm15, YMMWORD PTR [r9]
	mov rdx, rdi
	mov r8d, 3008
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
	vmovdqu ymm7, YMMWORD PTR [r9+3072]
	vmovdqu ymm9, YMMWORD PTR [r9+64]
	vmovdqu ymm11, YMMWORD PTR [r9+96]
	vmovdqu ymm13, YMMWORD PTR [r9+3104]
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

.globl both_sh
.p2align 6
both_sh:
	push rdi
	call both_sh_d
	pop rdi
	jmp both_sh_i
.p2align 6
both_sh_d:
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
	vmovshdup ymm6, YMMWORD PTR [r10]
	vmovshdup ymm3, YMMWORD PTR [rdx]
	vpmuldq ymm6, ymm6, ymm3
	vpmuldq ymm0, ymm0, ymm1
	vmovdqa ymm5, ymm0
	vmovdqu ymm0, YMMWORD PTR [r10+1024]
	vmovdqu ymm1, YMMWORD PTR [rdx+1024]
	vmovshdup ymm2, YMMWORD PTR [r10+1024]
	vmovshdup ymm3, YMMWORD PTR [rdx+1024]
	vpmuldq ymm2, ymm2, ymm3
	vpmuldq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+2048]
	vmovdqu ymm1, YMMWORD PTR [rdx+2048]
	vmovshdup ymm2, YMMWORD PTR [r10+2048]
	vmovshdup ymm3, YMMWORD PTR [rdx+2048]
	vpmuldq ymm2, ymm2, ymm3
	vpmuldq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+3072]
	vmovdqu ymm1, YMMWORD PTR [rdx+3072]
	vmovshdup ymm2, YMMWORD PTR [r10+3072]
	vmovshdup ymm3, YMMWORD PTR [rdx+3072]
	vpmuldq ymm2, ymm2, ymm3
	vpmuldq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+4096]
	vmovdqu ymm1, YMMWORD PTR [rdx+4096]
	vmovshdup ymm2, YMMWORD PTR [r10+4096]
	vmovshdup ymm3, YMMWORD PTR [rdx+4096]
	vpmuldq ymm2, ymm2, ymm3
	vpmuldq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vpmuludq ymm2, ymm5, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm5, ymm5, ymm2
	vpsrlq ymm5, ymm5, 32
	vpmuludq ymm2, ymm6, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm6, ymm6, ymm2
	vpor ymm5, ymm5, ymm6
	vmovdqu YMMWORD PTR [r8], ymm5
	add r8, 32
	add r10, 32
	add rdx, 32
	sub rcx, 1
	jne 20b
	vzeroupper
	ret
	.p2align 6
both_sh_i:
	lea r9, [rip+zet]
	vmovdqu ymm15, YMMWORD PTR [r9]
	mov rdx, rdi
	mov r8d, 3008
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
	vmovshdup ymm14, YMMWORD PTR [r9+r8*1+32]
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
	vmovshdup ymm13, YMMWORD PTR [r9+r8*1]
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
	vmovshdup ymm13, YMMWORD PTR [r9+r8*1]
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
	vmovshdup ymm13, YMMWORD PTR [r9+r8*1]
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
	vmovshdup ymm8, YMMWORD PTR [r9+r8*1]
	vmovshdup ymm10, YMMWORD PTR [r9+r8*1+32]
	vmovshdup ymm12, YMMWORD PTR [r9+r8*1+64]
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
	vmovdqu ymm7, YMMWORD PTR [r9+3072]
	vmovdqu ymm9, YMMWORD PTR [r9+64]
	vmovdqu ymm11, YMMWORD PTR [r9+96]
	vmovdqu ymm13, YMMWORD PTR [r9+3104]
	vmovshdup ymm8, YMMWORD PTR [r9+3072]
	vmovshdup ymm10, YMMWORD PTR [r9+64]
	vmovshdup ymm12, YMMWORD PTR [r9+96]
	vmovshdup ymm14, YMMWORD PTR [r9+3104]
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

.text
