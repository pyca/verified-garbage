	mov QWORD PTR [rdi+0x5b0],rbx
	mov QWORD PTR [rdi+0x5b8],rbp
	mov QWORD PTR [rdi+0x5c0],r12
	mov QWORD PTR [rdi+0x5c8],r13
	mov QWORD PTR [rdi+0x5d0],r14
	mov QWORD PTR [rdi+0x5d8],r15
	movabs rax,0x8989f34a999d6b46
	mov QWORD PTR [rdi+0x370],rax
	movabs rax,0x53f2f926dba7ac42
	mov QWORD PTR [rdi+0x378],rax
	movabs rax,0x1c4e593f05e46910
	mov QWORD PTR [rdi+0x380],rax
	xor eax,eax
	mov QWORD PTR [rdi+0x388],rax
	mov QWORD PTR [rdi+0x390],rax
	mov QWORD PTR [rdi+0x398],rax
	mov QWORD PTR [rdi+0x3a0],rax
	mov r8,QWORD PTR [rdi+0x370]
	add r8,QWORD PTR [rdi+0x610]
	mov QWORD PTR [rdi+0x370],r8
	mov r8,QWORD PTR [rdi+0x378]
	adc r8,QWORD PTR [rdi+0x618]
	mov QWORD PTR [rdi+0x378],r8
	mov r8,QWORD PTR [rdi+0x380]
	adc r8,QWORD PTR [rdi+0x620]
	mov QWORD PTR [rdi+0x380],r8
	mov r8,QWORD PTR [rdi+0x388]
	adc r8,QWORD PTR [rdi+0x628]
	mov QWORD PTR [rdi+0x388],r8
	mov r8,QWORD PTR [rdi+0x390]
	adc r8,QWORD PTR [rdi+0x630]
	mov QWORD PTR [rdi+0x390],r8
	mov r8,QWORD PTR [rdi+0x398]
	adc r8,QWORD PTR [rdi+0x638]
	mov QWORD PTR [rdi+0x398],r8
	mov r8,QWORD PTR [rdi+0x3a0]
	adc r8,0x0
	mov QWORD PTR [rdi+0x3a0],r8
	xor ebx,ebx
20:
	movzx eax,BYTE PTR [rdi+rbx*1+0x370]
	mov rdx,rax
	and rdx,0x1
	mov BYTE PTR [rdi+rbx*8+0x8b0],dl
	mov rdx,rax
	shr rdx,1
	and rdx,0x1
	mov BYTE PTR [rdi+rbx*8+0x8b1],dl
	mov rdx,rax
	shr rdx,0x2
	and rdx,0x1
	mov BYTE PTR [rdi+rbx*8+0x8b2],dl
	mov rdx,rax
	shr rdx,0x3
	and rdx,0x1
	mov BYTE PTR [rdi+rbx*8+0x8b3],dl
	mov rdx,rax
	shr rdx,0x4
	and rdx,0x1
	mov BYTE PTR [rdi+rbx*8+0x8b4],dl
	mov rdx,rax
	shr rdx,0x5
	and rdx,0x1
	mov BYTE PTR [rdi+rbx*8+0x8b5],dl
	mov rdx,rax
	shr rdx,0x6
	and rdx,0x1
	mov BYTE PTR [rdi+rbx*8+0x8b6],dl
	mov rdx,rax
	shr rdx,0x7
	and rdx,0x1
	mov BYTE PTR [rdi+rbx*8+0x8b7],dl
	add rbx,0x1
	cmp rbx,0x30
	jne 20b
	movabs rax,0x81188719d412dcc
	mov QWORD PTR [rdi+0x7c0],rax
	movabs rax,0xf729add87a4c32ec
	mov QWORD PTR [rdi+0x7c8],rax
	movabs rax,0x77f2209b1920022e
	mov QWORD PTR [rdi+0x7d0],rax
	movabs rax,0xe3374bee94938ae2
	mov QWORD PTR [rdi+0x7d8],rax
	movabs rax,0xb62b21f41f022094
	mov QWORD PTR [rdi+0x7e0],rax
	movabs rax,0xcd08114b604fbff9
	mov QWORD PTR [rdi+0x7e8],rax
	mov ebx,0xf
	mov rax,rbx
	mov ecx,0x18
	mul rcx
	mov rcx,rax
	xor eax,eax
	add rax,rax
	movzx edx,BYTE PTR [rdi+rcx*1+0x8c3]
	add rax,rdx
	add rax,rax
	movzx edx,BYTE PTR [rdi+rcx*1+0x8bf]
	add rax,rdx
	add rax,rax
	movzx edx,BYTE PTR [rdi+rcx*1+0x8bb]
	add rax,rdx
	add rax,rax
	movzx edx,BYTE PTR [rdi+rcx*1+0x8b7]
	add rax,rdx
	add rax,rax
	movzx edx,BYTE PTR [rdi+rcx*1+0x8b3]
	add rax,rdx
	movzx edx,BYTE PTR [rdi+rcx*1+0x8c7]
	sub rdx,0x1
	and rdx,0x1f
	xor rax,rdx
	add rax,0x1
	mov r8,rax
	mov rax,rbx
	mov ecx,0xc00
	mul rcx
	lea rdx, [rip + {VG_P384_HCOMB4T}]
	add rdx,rax
	pxor xmm12, xmm12
	movdqu XMMWORD PTR [rdi+4864], xmm12
	movdqu XMMWORD PTR [rdi+4880], xmm12
	movdqu XMMWORD PTR [rdi+4896], xmm12
	movdqu XMMWORD PTR [rdi+4912], xmm12
	movdqu XMMWORD PTR [rdi+4928], xmm12
	movdqu XMMWORD PTR [rdi+4944], xmm12
	movdqu XMMWORD PTR [rdi+4960], xmm12
	movdqu XMMWORD PTR [rdi+4976], xmm12
	movdqu XMMWORD PTR [rdi+4992], xmm12
	movdqu XMMWORD PTR [rdi+5008], xmm12
	movdqu XMMWORD PTR [rdi+5024], xmm12
	movdqu XMMWORD PTR [rdi+5040], xmm12
	movdqu XMMWORD PTR [rdi+5056], xmm12
	movdqu XMMWORD PTR [rdi+5072], xmm12
	movdqu XMMWORD PTR [rdi+5088], xmm12
	movdqu XMMWORD PTR [rdi+5104], xmm12
	movdqu XMMWORD PTR [rdi+5120], xmm12
	movdqu XMMWORD PTR [rdi+5136], xmm12
	movdqu XMMWORD PTR [rdi+5152], xmm12
	movdqu XMMWORD PTR [rdi+5168], xmm12
	movdqu XMMWORD PTR [rdi+5184], xmm12
	movdqu XMMWORD PTR [rdi+5200], xmm12
	movdqu XMMWORD PTR [rdi+5216], xmm12
	movdqu XMMWORD PTR [rdi+5232], xmm12
	movdqu XMMWORD PTR [rdi+5248], xmm12
	movdqu XMMWORD PTR [rdi+5264], xmm12
	movdqu XMMWORD PTR [rdi+5280], xmm12
	movdqu XMMWORD PTR [rdi+5296], xmm12
	movdqu XMMWORD PTR [rdi+5312], xmm12
	movdqu XMMWORD PTR [rdi+5328], xmm12
	movdqu XMMWORD PTR [rdi+5344], xmm12
	movdqu XMMWORD PTR [rdi+5360], xmm12
	movq xmm15, r8
	pshufd xmm15, xmm15, 0
	mov rax, 0x100000001
	movq xmm14, rax
	mov rax, 0x200000002
	movq xmm13, rax
	punpcklqdq xmm14, xmm13
	pshufd xmm13, xmm13, 0
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4608], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4624], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4640], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4656], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4672], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4688], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4704], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4720], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4736], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4752], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4768], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4784], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4800], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4816], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4832], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4848], xmm12
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	mov r10, rdx
	mov r11, rdi
	add r11, 4608
	mov ecx, 16
78:
	movdqu xmm12, XMMWORD PTR [r11]
	movdqu xmm13, XMMWORD PTR [r10+0]
	pand xmm13, xmm12
	por xmm0, xmm13
	movdqu xmm13, XMMWORD PTR [r10+256]
	pand xmm13, xmm12
	por xmm1, xmm13
	movdqu xmm13, XMMWORD PTR [r10+512]
	pand xmm13, xmm12
	por xmm2, xmm13
	movdqu xmm13, XMMWORD PTR [r10+768]
	pand xmm13, xmm12
	por xmm3, xmm13
	movdqu xmm13, XMMWORD PTR [r10+1024]
	pand xmm13, xmm12
	por xmm4, xmm13
	movdqu xmm13, XMMWORD PTR [r10+1280]
	pand xmm13, xmm12
	por xmm5, xmm13
	movdqu xmm13, XMMWORD PTR [r10+1536]
	pand xmm13, xmm12
	por xmm6, xmm13
	movdqu xmm13, XMMWORD PTR [r10+1792]
	pand xmm13, xmm12
	por xmm7, xmm13
	movdqu xmm13, XMMWORD PTR [r10+2048]
	pand xmm13, xmm12
	por xmm8, xmm13
	movdqu xmm13, XMMWORD PTR [r10+2304]
	pand xmm13, xmm12
	por xmm9, xmm13
	movdqu xmm13, XMMWORD PTR [r10+2560]
	pand xmm13, xmm12
	por xmm10, xmm13
	movdqu xmm13, XMMWORD PTR [r10+2816]
	pand xmm13, xmm12
	por xmm11, xmm13
	add r10, 16
	add r11, 16
	sub ecx, 1
	jne 78b
	pshufd xmm12, xmm0, 0x4e
	por xmm0, xmm12
	pshufd xmm12, xmm1, 0x4e
	por xmm1, xmm12
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi+1024], xmm0
	pshufd xmm12, xmm2, 0x4e
	por xmm2, xmm12
	pshufd xmm12, xmm3, 0x4e
	por xmm3, xmm12
	punpcklqdq xmm2, xmm3
	movdqu XMMWORD PTR [rdi+1040], xmm2
	pshufd xmm12, xmm4, 0x4e
	por xmm4, xmm12
	pshufd xmm12, xmm5, 0x4e
	por xmm5, xmm12
	punpcklqdq xmm4, xmm5
	movdqu XMMWORD PTR [rdi+1056], xmm4
	pshufd xmm12, xmm6, 0x4e
	por xmm6, xmm12
	pshufd xmm12, xmm7, 0x4e
	por xmm7, xmm12
	punpcklqdq xmm6, xmm7
	movdqu XMMWORD PTR [rdi+1072], xmm6
	pshufd xmm12, xmm8, 0x4e
	por xmm8, xmm12
	pshufd xmm12, xmm9, 0x4e
	por xmm9, xmm12
	punpcklqdq xmm8, xmm9
	movdqu XMMWORD PTR [rdi+1088], xmm8
	pshufd xmm12, xmm10, 0x4e
	por xmm10, xmm12
	pshufd xmm12, xmm11, 0x4e
	por xmm11, xmm12
	punpcklqdq xmm10, xmm11
	movdqu XMMWORD PTR [rdi+1104], xmm10
	mov rcx,r8
	cmp rcx,0x1
	sbb rcx,rcx
	movabs rax,0xffffffff00000001
	and rax,rcx
	or rax,QWORD PTR [rdi+0x430]
	mov QWORD PTR [rdi+0x430],rax
	mov eax,0xffffffff
	and rax,rcx
	or rax,QWORD PTR [rdi+0x438]
	mov QWORD PTR [rdi+0x438],rax
	mov eax,0x1
	and rax,rcx
	or rax,QWORD PTR [rdi+0x440]
	mov QWORD PTR [rdi+0x440],rax
	xor eax,eax
	and rax,rcx
	or rax,QWORD PTR [rdi+0x448]
	mov QWORD PTR [rdi+0x448],rax
	xor eax,eax
	and rax,rcx
	or rax,QWORD PTR [rdi+0x450]
	mov QWORD PTR [rdi+0x450],rax
	xor eax,eax
	and rax,rcx
	or rax,QWORD PTR [rdi+0x458]
	mov QWORD PTR [rdi+0x458],rax
	xor rcx,0xffffffffffffffff
	movabs rax,0xffffffff00000001
	and rax,rcx
	mov QWORD PTR [rdi+0x460],rax
	mov eax,0xffffffff
	and rax,rcx
	mov QWORD PTR [rdi+0x468],rax
	mov eax,0x1
	and rax,rcx
	mov QWORD PTR [rdi+0x470],rax
	xor eax,eax
	and rax,rcx
	mov QWORD PTR [rdi+0x478],rax
	xor eax,eax
	and rax,rcx
	mov QWORD PTR [rdi+0x480],rax
	xor eax,eax
	and rax,rcx
	mov QWORD PTR [rdi+0x488],rax
	mov r8,QWORD PTR [rdi+0xd0]
	mov r9,QWORD PTR [rdi+0xd8]
	mov r10,QWORD PTR [rdi+0xe0]
	mov r11,QWORD PTR [rdi+0xe8]
	mov r12,QWORD PTR [rdi+0xf0]
	mov r13,QWORD PTR [rdi+0xf8]
	sub r8,QWORD PTR [rdi+0x430]
	sbb r9,QWORD PTR [rdi+0x438]
	sbb r10,QWORD PTR [rdi+0x440]
	sbb r11,QWORD PTR [rdi+0x448]
	sbb r12,QWORD PTR [rdi+0x450]
	sbb r13,QWORD PTR [rdi+0x458]
	sbb rax,rax
	mov ecx,eax
	mov rdx,rax
	shl rdx,0x20
	mov rbp,rax
	shl rbp,1
	add r8,rcx
	adc r9,rdx
	adc r10,rbp
	adc r11,rax
	adc r12,rax
	adc r13,rax
	mov QWORD PTR [rdi+0x5e0],r8
	mov QWORD PTR [rdi+0x5e8],r9
	mov QWORD PTR [rdi+0x5f0],r10
	mov QWORD PTR [rdi+0x5f8],r11
	mov QWORD PTR [rdi+0x600],r12
	mov QWORD PTR [rdi+0x608],r13
	mov rax,rbx
	mov ecx,0x18
	mul rcx
	mov rcx,rax
	movzx eax,BYTE PTR [rdi+rcx*1+0x8c7]
	sub rax,0x1
	mov rcx,rax
	mov rax,QWORD PTR [rdi+0x430]
	mov rdx,QWORD PTR [rdi+0x5e0]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x430],rax
	mov rax,QWORD PTR [rdi+0x438]
	mov rdx,QWORD PTR [rdi+0x5e8]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x438],rax
	mov rax,QWORD PTR [rdi+0x440]
	mov rdx,QWORD PTR [rdi+0x5f0]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x440],rax
	mov rax,QWORD PTR [rdi+0x448]
	mov rdx,QWORD PTR [rdi+0x5f8]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x448],rax
	mov rax,QWORD PTR [rdi+0x450]
	mov rdx,QWORD PTR [rdi+0x600]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x450],rax
	mov rax,QWORD PTR [rdi+0x458]
	mov rdx,QWORD PTR [rdi+0x608]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x458],rax
	mov rax,QWORD PTR [rdi+0x400]
	mov QWORD PTR [rdi+0x2e0],rax
	mov rax,QWORD PTR [rdi+0x408]
	mov QWORD PTR [rdi+0x2e8],rax
	mov rax,QWORD PTR [rdi+0x410]
	mov QWORD PTR [rdi+0x2f0],rax
	mov rax,QWORD PTR [rdi+0x418]
	mov QWORD PTR [rdi+0x2f8],rax
	mov rax,QWORD PTR [rdi+0x420]
	mov QWORD PTR [rdi+0x300],rax
	mov rax,QWORD PTR [rdi+0x428]
	mov QWORD PTR [rdi+0x308],rax
	mov rax,QWORD PTR [rdi+0x430]
	mov QWORD PTR [rdi+0x310],rax
	mov rax,QWORD PTR [rdi+0x438]
	mov QWORD PTR [rdi+0x318],rax
	mov rax,QWORD PTR [rdi+0x440]
	mov QWORD PTR [rdi+0x320],rax
	mov rax,QWORD PTR [rdi+0x448]
	mov QWORD PTR [rdi+0x328],rax
	mov rax,QWORD PTR [rdi+0x450]
	mov QWORD PTR [rdi+0x330],rax
	mov rax,QWORD PTR [rdi+0x458]
	mov QWORD PTR [rdi+0x338],rax
	mov rax,QWORD PTR [rdi+0x460]
	mov QWORD PTR [rdi+0x340],rax
	mov rax,QWORD PTR [rdi+0x468]
	mov QWORD PTR [rdi+0x348],rax
	mov rax,QWORD PTR [rdi+0x470]
	mov QWORD PTR [rdi+0x350],rax
	mov rax,QWORD PTR [rdi+0x478]
	mov QWORD PTR [rdi+0x358],rax
	mov rax,QWORD PTR [rdi+0x480]
	mov QWORD PTR [rdi+0x360],rax
	mov rax,QWORD PTR [rdi+0x488]
	mov QWORD PTR [rdi+0x368],rax
	mov rax,QWORD PTR [rdi+0x460]
	mov QWORD PTR [rdi+0x580],rax
	mov rax,QWORD PTR [rdi+0x468]
	mov QWORD PTR [rdi+0x588],rax
	mov rax,QWORD PTR [rdi+0x470]
	mov QWORD PTR [rdi+0x590],rax
	mov rax,QWORD PTR [rdi+0x478]
	mov QWORD PTR [rdi+0x598],rax
	mov rax,QWORD PTR [rdi+0x480]
	mov QWORD PTR [rdi+0x5a0],rax
	mov rax,QWORD PTR [rdi+0x488]
	mov QWORD PTR [rdi+0x5a8],rax
	sub rsp, 424
	mov QWORD PTR [rsp], rsi
	mov QWORD PTR [rsp+8], 15
	mov QWORD PTR [rsp+16], 3
	mov QWORD PTR [rsp+32], 14
	imul rcx, QWORD PTR [rsp+32], 24
	add rcx, QWORD PTR [rsp+16]
	movzx eax, BYTE PTR [rdi+rcx+2240]
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx+2236]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx+2232]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx+2228]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx+2224]
	add rax, rdx
	movzx r9d, BYTE PTR [rdi+rcx+2244]
	lea rdx, [r9-1]
	and edx, 31
	xor rax, rdx
	lea r8, [rax+1]
	imul rax, QWORD PTR [rsp+32], 3072
	lea rdx, [rip + {VG_P384_HCOMB4T}]
	add rdx, rax
	mov QWORD PTR [rsp+40], r9
	movq xmm15, r8
	pshufd xmm15, xmm15, 0
	mov rax, 0x100000001
	movq xmm14, rax
	mov rax, 0x200000002
	movq xmm13, rax
	punpcklqdq xmm14, xmm13
	pshufd xmm13, xmm13, 0
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4608], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4624], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4640], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4656], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4672], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4688], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4704], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4720], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4736], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4752], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4768], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4784], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4800], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4816], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4832], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4848], xmm12
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	mov QWORD PTR [rsp+24], rdx
	mov rax, rdi
	add rax, 4608
	mov QWORD PTR [rsp+416], rax
	mov ecx, 16
79:
	mov rax, QWORD PTR [rsp+24]
	mov rdx, QWORD PTR [rsp+416]
	movdqu xmm12, XMMWORD PTR [rdx]
	movdqu xmm13, XMMWORD PTR [rax+0]
	pand xmm13, xmm12
	por xmm0, xmm13
	movdqu xmm13, XMMWORD PTR [rax+256]
	pand xmm13, xmm12
	por xmm1, xmm13
	movdqu xmm13, XMMWORD PTR [rax+512]
	pand xmm13, xmm12
	por xmm2, xmm13
	movdqu xmm13, XMMWORD PTR [rax+768]
	pand xmm13, xmm12
	por xmm3, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1024]
	pand xmm13, xmm12
	por xmm4, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1280]
	pand xmm13, xmm12
	por xmm5, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1536]
	pand xmm13, xmm12
	por xmm6, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1792]
	pand xmm13, xmm12
	por xmm7, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2048]
	pand xmm13, xmm12
	por xmm8, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2304]
	pand xmm13, xmm12
	por xmm9, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2560]
	pand xmm13, xmm12
	por xmm10, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2816]
	pand xmm13, xmm12
	por xmm11, xmm13
	add rax, 16
	add rdx, 16
	mov QWORD PTR [rsp+24], rax
	mov QWORD PTR [rsp+416], rdx
	sub ecx, 1
	jne 79b
	mov rax, 0xfffffffe00000001
	mov QWORD PTR [rsp+312], rax
	mov rax, 0x200000000
	mov QWORD PTR [rsp+320], rax
	mov rax, 0xfffffffe00000000
	mov QWORD PTR [rsp+328], rax
	mov rax, 0x200000000
	mov QWORD PTR [rsp+336], rax
	mov rax, 0x1
	mov QWORD PTR [rsp+344], rax
	mov rax, 0x0
	mov QWORD PTR [rsp+352], rax
	lea rsi, [rdi+736]
	lea rbp, [rsp+312]
	lea rbx, [rdi+736]
	lea r14, [rdi+784]
	lea r15, [rsp+312]
	lea r13, [rdi+784]
	call 90f
	mov r8, QWORD PTR [rsp+312]
	mov r9, QWORD PTR [rsp+320]
	mov r10, QWORD PTR [rsp+328]
	mov r11, QWORD PTR [rsp+336]
	mov r12, QWORD PTR [rsp+344]
	mov r13, QWORD PTR [rsp+352]
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
22:
	sub QWORD PTR [rsp+8], 1
	pshufd xmm12, xmm0, 0x4e
	por xmm0, xmm12
	pshufd xmm12, xmm1, 0x4e
	por xmm1, xmm12
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi+1024], xmm0
	pshufd xmm12, xmm2, 0x4e
	por xmm2, xmm12
	pshufd xmm12, xmm3, 0x4e
	por xmm3, xmm12
	punpcklqdq xmm2, xmm3
	movdqu XMMWORD PTR [rdi+1040], xmm2
	pshufd xmm12, xmm4, 0x4e
	por xmm4, xmm12
	pshufd xmm12, xmm5, 0x4e
	por xmm5, xmm12
	punpcklqdq xmm4, xmm5
	movdqu XMMWORD PTR [rdi+1056], xmm4
	pshufd xmm12, xmm6, 0x4e
	por xmm6, xmm12
	pshufd xmm12, xmm7, 0x4e
	por xmm7, xmm12
	punpcklqdq xmm6, xmm7
	movdqu XMMWORD PTR [rdi+1072], xmm6
	pshufd xmm12, xmm8, 0x4e
	por xmm8, xmm12
	pshufd xmm12, xmm9, 0x4e
	por xmm9, xmm12
	punpcklqdq xmm8, xmm9
	movdqu XMMWORD PTR [rdi+1088], xmm8
	pshufd xmm12, xmm10, 0x4e
	por xmm10, xmm12
	pshufd xmm12, xmm11, 0x4e
	por xmm11, xmm12
	punpcklqdq xmm10, xmm11
	movdqu XMMWORD PTR [rdi+1104], xmm10
	mov r9, QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rdi+64]
	mov rbx, QWORD PTR [rdi+72]
	mov rcx, QWORD PTR [rdi+80]
	mov rdx, QWORD PTR [rdi+88]
	mov rsi, QWORD PTR [rdi+96]
	mov rbp, QWORD PTR [rdi+104]
	sub rax, QWORD PTR [rdi+1072]
	sbb rbx, QWORD PTR [rdi+1080]
	sbb rcx, QWORD PTR [rdi+1088]
	sbb rdx, QWORD PTR [rdi+1096]
	sbb rsi, QWORD PTR [rdi+1104]
	sbb rbp, QWORD PTR [rdi+1112]
	mov r10, QWORD PTR [rdi+1072]
	mov r11, QWORD PTR [rdi+1080]
	mov r12, QWORD PTR [rdi+1088]
	mov r13, QWORD PTR [rdi+1096]
	mov r14, QWORD PTR [rdi+1104]
	mov r15, QWORD PTR [rdi+1112]
	test r9, r9
	cmovz r10, rax
	cmovz r11, rbx
	cmovz r12, rcx
	cmovz r13, rdx
	cmovz r14, rsi
	cmovz r15, rbp
	mov QWORD PTR [rdi+1072], r10
	mov QWORD PTR [rdi+1080], r11
	mov QWORD PTR [rdi+1088], r12
	mov QWORD PTR [rdi+1096], r13
	mov QWORD PTR [rdi+1104], r14
	mov QWORD PTR [rdi+1112], r15
	mov rax, QWORD PTR [rsp+8]
	mov rcx, QWORD PTR [rsp+16]
	lea rdx, [rax-1]
	lea rsi, [rcx-1]
	test rax, rax
	mov r8d, 15
	cmovz rdx, r8
	cmovnz rsi, rcx
	xor r8d, r8d
	test rsi, rsi
	cmovs rsi, r8
	mov QWORD PTR [rsp+32], rdx
	mov QWORD PTR [rsp+48], rsi
	imul rcx, QWORD PTR [rsp+32], 24
	add rcx, QWORD PTR [rsp+48]
	movzx eax, BYTE PTR [rdi+rcx+2240]
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx+2236]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx+2232]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx+2228]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx+2224]
	add rax, rdx
	movzx r9d, BYTE PTR [rdi+rcx+2244]
	lea rdx, [r9-1]
	and edx, 31
	xor rax, rdx
	lea r8, [rax+1]
	imul rax, QWORD PTR [rsp+32], 3072
	lea rdx, [rip + {VG_P384_HCOMB4T}]
	add rdx, rax
	mov QWORD PTR [rsp+40], r9
	movq xmm15, r8
	pshufd xmm15, xmm15, 0
	mov rax, 0x100000001
	movq xmm14, rax
	mov rax, 0x200000002
	movq xmm13, rax
	punpcklqdq xmm14, xmm13
	pshufd xmm13, xmm13, 0
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4608], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4624], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4640], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4656], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4672], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4688], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4704], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4720], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4736], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4752], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4768], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4784], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4800], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4816], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4832], xmm12
	movdqa xmm12, xmm14
	pcmpeqd xmm12, xmm15
	paddd xmm14, xmm13
	movdqu XMMWORD PTR [rdi+4848], xmm12
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	mov QWORD PTR [rsp+24], rdx
	mov rax, rdi
	add rax, 4608
	mov QWORD PTR [rsp+416], rax
	lea rsi, [rdi+1024]
	lea rbp, [rdi+832]
	lea rbx, [rdi+1120]
	lea r14, [rdi+1072]
	lea r15, [rdi+1408]
	lea r13, [rdi+1168]
	call 90f
	mov r8, QWORD PTR [rdi+1120]
	mov r9, QWORD PTR [rdi+1128]
	mov r10, QWORD PTR [rdi+1136]
	mov r11, QWORD PTR [rdi+1144]
	mov r12, QWORD PTR [rdi+1152]
	mov r13, QWORD PTR [rdi+1160]
	sub r8, QWORD PTR [rdi+736]
	sbb r9, QWORD PTR [rdi+744]
	sbb r10, QWORD PTR [rdi+752]
	sbb r11, QWORD PTR [rdi+760]
	sbb r12, QWORD PTR [rdi+768]
	sbb r13, QWORD PTR [rdi+776]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	lea rbp, [rax+rax]
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1120], r8
	mov QWORD PTR [rdi+1128], r9
	mov QWORD PTR [rdi+1136], r10
	mov QWORD PTR [rdi+1144], r11
	mov QWORD PTR [rdi+1152], r12
	mov QWORD PTR [rdi+1160], r13
	mov r8, QWORD PTR [rdi+1168]
	mov r9, QWORD PTR [rdi+1176]
	mov r10, QWORD PTR [rdi+1184]
	mov r11, QWORD PTR [rdi+1192]
	mov r12, QWORD PTR [rdi+1200]
	mov r13, QWORD PTR [rdi+1208]
	sub r8, QWORD PTR [rdi+784]
	sbb r9, QWORD PTR [rdi+792]
	sbb r10, QWORD PTR [rdi+800]
	sbb r11, QWORD PTR [rdi+808]
	sbb r12, QWORD PTR [rdi+816]
	sbb r13, QWORD PTR [rdi+824]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	lea rbp, [rax+rax]
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1168], r8
	mov QWORD PTR [rdi+1176], r9
	mov QWORD PTR [rdi+1184], r10
	mov QWORD PTR [rdi+1192], r11
	mov QWORD PTR [rdi+1200], r12
	mov QWORD PTR [rdi+1208], r13
	lea rsi, [rdi+1120]
	lea rbx, [rdi+1216]
	lea r14, [rdi+1168]
	lea r13, [rdi+1264]
	call 91f
	lea rsi, [rdi+1120]
	lea rbp, [rdi+1216]
	lea rbx, [rdi+1312]
	lea r14, [rdi+736]
	lea r15, [rdi+1216]
	lea r13, [rdi+1360]
	call 90f
	lea rsi, [rdi+1408]
	lea rbp, [rdi+1312]
	lea rbx, [rdi+1408]
	lea r14, [rdi+784]
	lea r15, [rdi+1312]
	lea r13, [rdi+1504]
	call 90f
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	sub r8, QWORD PTR [rdi+1312]
	sbb r9, QWORD PTR [rdi+1320]
	sbb r10, QWORD PTR [rdi+1328]
	sbb r11, QWORD PTR [rdi+1336]
	sbb r12, QWORD PTR [rdi+1344]
	sbb r13, QWORD PTR [rdi+1352]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	lea rbp, [rax+rax]
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	sub r8, QWORD PTR [rdi+1360]
	sbb r9, QWORD PTR [rdi+1368]
	sbb r10, QWORD PTR [rdi+1376]
	sbb r11, QWORD PTR [rdi+1384]
	sbb r12, QWORD PTR [rdi+1392]
	sbb r13, QWORD PTR [rdi+1400]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	lea rbp, [rax+rax]
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	sub r8, QWORD PTR [rdi+1360]
	sbb r9, QWORD PTR [rdi+1368]
	sbb r10, QWORD PTR [rdi+1376]
	sbb r11, QWORD PTR [rdi+1384]
	sbb r12, QWORD PTR [rdi+1392]
	sbb r13, QWORD PTR [rdi+1400]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	lea rbp, [rax+rax]
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], r9
	mov QWORD PTR [rdi+752], r10
	mov QWORD PTR [rdi+760], r11
	mov QWORD PTR [rdi+768], r12
	mov QWORD PTR [rdi+776], r13
	mov r8, QWORD PTR [rdi+1360]
	mov r9, QWORD PTR [rdi+1368]
	mov r10, QWORD PTR [rdi+1376]
	mov r11, QWORD PTR [rdi+1384]
	mov r12, QWORD PTR [rdi+1392]
	mov r13, QWORD PTR [rdi+1400]
	sub r8, QWORD PTR [rdi+736]
	sbb r9, QWORD PTR [rdi+744]
	sbb r10, QWORD PTR [rdi+752]
	sbb r11, QWORD PTR [rdi+760]
	sbb r12, QWORD PTR [rdi+768]
	sbb r13, QWORD PTR [rdi+776]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	lea rbp, [rax+rax]
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	lea rsi, [rdi+832]
	lea rbp, [rdi+1216]
	lea rbx, [rdi+832]
	lea r14, [rdi+1168]
	lea r15, [rdi+1264]
	lea r13, [rdi+1360]
	call 90f
	mov r8, QWORD PTR [rdi+1360]
	mov r9, QWORD PTR [rdi+1368]
	mov r10, QWORD PTR [rdi+1376]
	mov r11, QWORD PTR [rdi+1384]
	mov r12, QWORD PTR [rdi+1392]
	mov r13, QWORD PTR [rdi+1400]
	sub r8, QWORD PTR [rdi+1504]
	sbb r9, QWORD PTR [rdi+1512]
	sbb r10, QWORD PTR [rdi+1520]
	sbb r11, QWORD PTR [rdi+1528]
	sbb r12, QWORD PTR [rdi+1536]
	sbb r13, QWORD PTR [rdi+1544]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	lea rbp, [rax+rax]
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], r9
	mov QWORD PTR [rdi+800], r10
	mov QWORD PTR [rdi+808], r11
	mov QWORD PTR [rdi+816], r12
	mov QWORD PTR [rdi+824], r13
	cmp QWORD PTR [rsp+8], 0
	jne 22b
	cmp QWORD PTR [rsp+16], 0
	je 23f
	sub QWORD PTR [rsp+16], 1
	mov QWORD PTR [rsp+8], 16
	lea rax, [rip + {VG_P384_HCOMB4T}]
	mov QWORD PTR [rsp+24], rax
	mov rax, rdi
	add rax, 4864
	mov QWORD PTR [rsp+416], rax
	mov r8, QWORD PTR [rdi+784]
	mov r9, QWORD PTR [rdi+792]
	mov r10, QWORD PTR [rdi+800]
	mov r11, QWORD PTR [rdi+808]
	mov r12, QWORD PTR [rdi+816]
	mov r13, QWORD PTR [rdi+824]
	xor eax, eax
	add r8, QWORD PTR [rdi+784]
	adc r9, QWORD PTR [rdi+792]
	adc r10, QWORD PTR [rdi+800]
	adc r11, QWORD PTR [rdi+808]
	adc r12, QWORD PTR [rdi+816]
	adc r13, QWORD PTR [rdi+824]
	adc eax, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb rax, 0
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	lea rbp, [rax+rax]
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1120], r8
	mov QWORD PTR [rdi+1128], r9
	mov QWORD PTR [rdi+1136], r10
	mov QWORD PTR [rdi+1144], r11
	mov QWORD PTR [rdi+1152], r12
	mov QWORD PTR [rdi+1160], r13
	lea rsi, [rdi+832]
	lea rbp, [rdi+256]
	lea rbx, [rsp+360]
	lea r14, [rdi+1120]
	lea r15, [rdi+1120]
	lea r13, [rdi+1168]
	call 90f
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rsp+360]
	sbb r9, QWORD PTR [rsp+368]
	sbb r10, QWORD PTR [rsp+376]
	sbb r11, QWORD PTR [rsp+384]
	sbb r12, QWORD PTR [rsp+392]
	sbb r13, QWORD PTR [rsp+400]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	lea rbp, [rax+rax]
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	xor eax, eax
	add r8, QWORD PTR [rsp+360]
	adc r9, QWORD PTR [rsp+368]
	adc r10, QWORD PTR [rsp+376]
	adc r11, QWORD PTR [rsp+384]
	adc r12, QWORD PTR [rsp+392]
	adc r13, QWORD PTR [rsp+400]
	adc eax, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb rax, 0
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	lea rbp, [rax+rax]
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1360], r8
	mov QWORD PTR [rdi+1368], r9
	mov QWORD PTR [rdi+1376], r10
	mov QWORD PTR [rdi+1384], r11
	mov QWORD PTR [rdi+1392], r12
	mov QWORD PTR [rdi+1400], r13
	lea rsi, [rdi+1120]
	lea rbp, [rdi+1168]
	lea rbx, [rdi+1216]
	lea r14, [rdi+736]
	lea r15, [rdi+1168]
	lea r13, [rdi+1264]
	call 90f
	lea rsi, [rdi+1312]
	lea rbp, [rdi+1360]
	lea rbx, [rdi+1504]
	lea r14, [rdi+1168]
	lea r15, [rdi+832]
	lea r13, [rdi+832]
	call 90f
	mov r8, QWORD PTR [rdi+1504]
	mov r9, QWORD PTR [rdi+1512]
	mov r10, QWORD PTR [rdi+1520]
	mov r11, QWORD PTR [rdi+1528]
	mov r12, QWORD PTR [rdi+1536]
	mov r13, QWORD PTR [rdi+1544]
	xor eax, eax
	add r8, QWORD PTR [rdi+1504]
	adc r9, QWORD PTR [rdi+1512]
	adc r10, QWORD PTR [rdi+1520]
	adc r11, QWORD PTR [rdi+1528]
	adc r12, QWORD PTR [rdi+1536]
	adc r13, QWORD PTR [rdi+1544]
	adc eax, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb rax, 0
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	lea rbp, [rax+rax]
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	xor eax, eax
	add r8, QWORD PTR [rdi+1504]
	adc r9, QWORD PTR [rdi+1512]
	adc r10, QWORD PTR [rdi+1520]
	adc r11, QWORD PTR [rdi+1528]
	adc r12, QWORD PTR [rdi+1536]
	adc r13, QWORD PTR [rdi+1544]
	adc eax, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb rax, 0
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	lea rbp, [rax+rax]
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	lea rsi, [rdi+1216]
	lea rbp, [rdi+1408]
	lea rbx, [rdi+1408]
	lea r14, [rdi+1216]
	lea r15, [rdi+784]
	lea r13, [rdi+1360]
	call 90f
	lea rsi, [rdi+1312]
	lea rbx, [rdi+1504]
	lea r14, [rdi+1312]
	lea r13, [rsp+264]
	call 91f
	mov r8, QWORD PTR [rdi+1504]
	mov r9, QWORD PTR [rdi+1512]
	mov r10, QWORD PTR [rdi+1520]
	mov r11, QWORD PTR [rdi+1528]
	mov r12, QWORD PTR [rdi+1536]
	mov r13, QWORD PTR [rdi+1544]
	sub r8, QWORD PTR [rdi+1264]
	sbb r9, QWORD PTR [rdi+1272]
	sbb r10, QWORD PTR [rdi+1280]
	sbb r11, QWORD PTR [rdi+1288]
	sbb r12, QWORD PTR [rdi+1296]
	sbb r13, QWORD PTR [rdi+1304]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	lea rbp, [rax+rax]
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	sub r8, QWORD PTR [rdi+1264]
	sbb r9, QWORD PTR [rdi+1272]
	sbb r10, QWORD PTR [rdi+1280]
	sbb r11, QWORD PTR [rdi+1288]
	sbb r12, QWORD PTR [rdi+1296]
	sbb r13, QWORD PTR [rdi+1304]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	lea rbp, [rax+rax]
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], r9
	mov QWORD PTR [rdi+752], r10
	mov QWORD PTR [rdi+760], r11
	mov QWORD PTR [rdi+768], r12
	mov QWORD PTR [rdi+776], r13
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	sub r8, QWORD PTR [rdi+736]
	sbb r9, QWORD PTR [rdi+744]
	sbb r10, QWORD PTR [rdi+752]
	sbb r11, QWORD PTR [rdi+760]
	sbb r12, QWORD PTR [rdi+768]
	sbb r13, QWORD PTR [rdi+776]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	lea rbp, [rax+rax]
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	lea rsi, [rdi+1312]
	lea rbp, [rdi+1264]
	lea rbx, [rdi+1504]
	lea r14, [rdi+1312]
	lea r15, [rdi+1264]
	lea r13, [rsp+264]
	call 90f
	mov r8, QWORD PTR [rdi+1504]
	mov r9, QWORD PTR [rdi+1512]
	mov r10, QWORD PTR [rdi+1520]
	mov r11, QWORD PTR [rdi+1528]
	mov r12, QWORD PTR [rdi+1536]
	mov r13, QWORD PTR [rdi+1544]
	sub r8, QWORD PTR [rdi+1360]
	sbb r9, QWORD PTR [rdi+1368]
	sbb r10, QWORD PTR [rdi+1376]
	sbb r11, QWORD PTR [rdi+1384]
	sbb r12, QWORD PTR [rdi+1392]
	sbb r13, QWORD PTR [rdi+1400]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	lea rbp, [rax+rax]
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], r9
	mov QWORD PTR [rdi+800], r10
	mov QWORD PTR [rdi+808], r11
	mov QWORD PTR [rdi+816], r12
	mov QWORD PTR [rdi+824], r13
	jmp 22b
23:
	lea rax, [rip + {VG_P384_HCOMB4T}]
	mov QWORD PTR [rsp+24], rax
	mov rax, rdi
	add rax, 4864
	mov QWORD PTR [rsp+416], rax
	lea rsi, [rdi+832]
	lea rbp, [rdi+256]
	lea rbx, [rdi+832]
	lea r14, [rdi+1408]
	lea r15, [rdi+256]
	lea r13, [rdi+1408]
	call 90f
	mov rsi, QWORD PTR [rsp]
	add rsp, 424
	mov r12,rsi
	mov esi,0x2e0
	mov edx,0x2e0
	mov ecx,0x580
	call {vg_p384_mul_mod_p}
	mov rsi,r12
	mov r12,rsi
	mov esi,0x310
	mov edx,0x310
	mov ecx,0x340
	call {vg_p384_mul_mod_p}
	mov rsi,r12
	mov r12,rsi
	mov esi,0x340
	mov edx,0x340
	mov ecx,0x580
	call {vg_p384_mul_mod_p}
	mov rsi,r12
	mov rax,QWORD PTR [rdi+0x340]
	or rax,QWORD PTR [rdi+0x348]
	or rax,QWORD PTR [rdi+0x350]
	or rax,QWORD PTR [rdi+0x358]
	or rax,QWORD PTR [rdi+0x360]
	or rax,QWORD PTR [rdi+0x368]
	xor ecx,ecx
	sub rcx,rax
	sbb rcx,rcx
	mov rax,QWORD PTR [rdi+0xd0]
	mov rdx,QWORD PTR [rdi+0x310]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x310],rax
	mov rax,QWORD PTR [rdi+0xd8]
	mov rdx,QWORD PTR [rdi+0x318]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x318],rax
	mov rax,QWORD PTR [rdi+0xe0]
	mov rdx,QWORD PTR [rdi+0x320]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x320],rax
	mov rax,QWORD PTR [rdi+0xe8]
	mov rdx,QWORD PTR [rdi+0x328]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x328],rax
	mov rax,QWORD PTR [rdi+0xf0]
	mov rdx,QWORD PTR [rdi+0x330]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x330],rax
	mov rax,QWORD PTR [rdi+0xf8]
	mov rdx,QWORD PTR [rdi+0x338]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x338],rax
	xor rcx,0xffffffffffffffff
	movabs rax,0xffffffff00000001
	and rax,rcx
	or rax,QWORD PTR [rdi+0x310]
	mov QWORD PTR [rdi+0x310],rax
	mov eax,0xffffffff
	and rax,rcx
	or rax,QWORD PTR [rdi+0x318]
	mov QWORD PTR [rdi+0x318],rax
	mov eax,0x1
	and rax,rcx
	or rax,QWORD PTR [rdi+0x320]
	mov QWORD PTR [rdi+0x320],rax
	xor eax,eax
	and rax,rcx
	or rax,QWORD PTR [rdi+0x328]
	mov QWORD PTR [rdi+0x328],rax
	xor eax,eax
	and rax,rcx
	or rax,QWORD PTR [rdi+0x330]
	mov QWORD PTR [rdi+0x330],rax
	xor eax,eax
	and rax,rcx
	or rax,QWORD PTR [rdi+0x338]
	mov QWORD PTR [rdi+0x338],rax
	mov rax,0xfffffffffffffd33
	mov QWORD PTR [rdi+0x370],rax
	mov rax,0xffffffffffffffff
	mov QWORD PTR [rdi+0x378],rax
	mov QWORD PTR [rdi+0x380],rax
	mov QWORD PTR [rdi+0x388],rax
	mov QWORD PTR [rdi+0x390],rax
	mov QWORD PTR [rdi+0x398],rax
	xor eax,eax
	mov QWORD PTR [rdi+0x3a0],rax
	mov r8,QWORD PTR [rdi+0x370]
	add r8,QWORD PTR [rdi+0x610]
	mov QWORD PTR [rdi+0x370],r8
	mov r8,QWORD PTR [rdi+0x378]
	adc r8,QWORD PTR [rdi+0x618]
	mov QWORD PTR [rdi+0x378],r8
	mov r8,QWORD PTR [rdi+0x380]
	adc r8,QWORD PTR [rdi+0x620]
	mov QWORD PTR [rdi+0x380],r8
	mov r8,QWORD PTR [rdi+0x388]
	adc r8,QWORD PTR [rdi+0x628]
	mov QWORD PTR [rdi+0x388],r8
	mov r8,QWORD PTR [rdi+0x390]
	adc r8,QWORD PTR [rdi+0x630]
	mov QWORD PTR [rdi+0x390],r8
	mov r8,QWORD PTR [rdi+0x398]
	adc r8,QWORD PTR [rdi+0x638]
	mov QWORD PTR [rdi+0x398],r8
	mov r8,QWORD PTR [rdi+0x3a0]
	adc r8,0x0
	mov QWORD PTR [rdi+0x3a0],r8
	mov rax,QWORD PTR [rdi+0x370]
	or rax,QWORD PTR [rdi+0x378]
	or rax,QWORD PTR [rdi+0x380]
	or rax,QWORD PTR [rdi+0x388]
	or rax,QWORD PTR [rdi+0x390]
	or rax,QWORD PTR [rdi+0x398]
	xor ecx,ecx
	sub rcx,rax
	sbb rcx,rcx
	movabs rax,0xa351ac34381642b1
	mov QWORD PTR [rdi+0x400],rax
	movabs rax,0x837365ca4540b2b9
	mov QWORD PTR [rdi+0x408],rax
	movabs rax,0x7770ffe9c3944e11
	mov QWORD PTR [rdi+0x410],rax
	movabs rax,0xb652223adddf90ec
	mov QWORD PTR [rdi+0x418],rax
	movabs rax,0xcbd3cf46fd153a39
	mov QWORD PTR [rdi+0x420],rax
	movabs rax,0xddc461e76b6559ce
	mov QWORD PTR [rdi+0x428],rax
	movabs rax,0xea934bbaf1c54eaf
	mov QWORD PTR [rdi+0x430],rax
	movabs rax,0xf24fe50157a7efd4
	mov QWORD PTR [rdi+0x438],rax
	movabs rax,0x11d9679782433e41
	mov QWORD PTR [rdi+0x440],rax
	movabs rax,0x41a32ab240fb0296
	mov QWORD PTR [rdi+0x448],rax
	movabs rax,0x409cf3c280214a84
	mov QWORD PTR [rdi+0x450],rax
	movabs rax,0x25a96b0529097cb
	mov QWORD PTR [rdi+0x458],rax
	movabs rax,0xffffffff00000001
	mov QWORD PTR [rdi+0x460],rax
	mov eax,0xffffffff
	mov QWORD PTR [rdi+0x468],rax
	mov eax,0x1
	mov QWORD PTR [rdi+0x470],rax
	xor eax,eax
	mov QWORD PTR [rdi+0x478],rax
	mov QWORD PTR [rdi+0x480],rax
	mov QWORD PTR [rdi+0x488],rax
	mov rax,QWORD PTR [rdi+0x400]
	mov rdx,QWORD PTR [rdi+0x2e0]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x2e0],rax
	mov rax,QWORD PTR [rdi+0x408]
	mov rdx,QWORD PTR [rdi+0x2e8]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x2e8],rax
	mov rax,QWORD PTR [rdi+0x410]
	mov rdx,QWORD PTR [rdi+0x2f0]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x2f0],rax
	mov rax,QWORD PTR [rdi+0x418]
	mov rdx,QWORD PTR [rdi+0x2f8]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x2f8],rax
	mov rax,QWORD PTR [rdi+0x420]
	mov rdx,QWORD PTR [rdi+0x300]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x300],rax
	mov rax,QWORD PTR [rdi+0x428]
	mov rdx,QWORD PTR [rdi+0x308]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x308],rax
	mov rax,QWORD PTR [rdi+0x430]
	mov rdx,QWORD PTR [rdi+0x310]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x310],rax
	mov rax,QWORD PTR [rdi+0x438]
	mov rdx,QWORD PTR [rdi+0x318]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x318],rax
	mov rax,QWORD PTR [rdi+0x440]
	mov rdx,QWORD PTR [rdi+0x320]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x320],rax
	mov rax,QWORD PTR [rdi+0x448]
	mov rdx,QWORD PTR [rdi+0x328]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x328],rax
	mov rax,QWORD PTR [rdi+0x450]
	mov rdx,QWORD PTR [rdi+0x330]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x330],rax
	mov rax,QWORD PTR [rdi+0x458]
	mov rdx,QWORD PTR [rdi+0x338]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x338],rax
	mov rax,QWORD PTR [rdi+0x460]
	mov rdx,QWORD PTR [rdi+0x340]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x340],rax
	mov rax,QWORD PTR [rdi+0x468]
	mov rdx,QWORD PTR [rdi+0x348]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x348],rax
	mov rax,QWORD PTR [rdi+0x470]
	mov rdx,QWORD PTR [rdi+0x350]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x350],rax
	mov rax,QWORD PTR [rdi+0x478]
	mov rdx,QWORD PTR [rdi+0x358]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x358],rax
	mov rax,QWORD PTR [rdi+0x480]
	mov rdx,QWORD PTR [rdi+0x360]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x360],rax
	mov rax,QWORD PTR [rdi+0x488]
	mov rdx,QWORD PTR [rdi+0x368]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x368],rax
	movabs rax,0x1313e695333ad95a
	mov QWORD PTR [rdi+0x370],rax
	movabs rax,0xa7e5f24db74f5885
	mov QWORD PTR [rdi+0x378],rax
	movabs rax,0x389cb27e0bc8d220
	mov QWORD PTR [rdi+0x380],rax
	xor eax,eax
	mov QWORD PTR [rdi+0x388],rax
	mov QWORD PTR [rdi+0x390],rax
	mov QWORD PTR [rdi+0x398],rax
	mov QWORD PTR [rdi+0x3a0],rax
	mov r8,QWORD PTR [rdi+0x370]
	add r8,QWORD PTR [rdi+0x610]
	mov QWORD PTR [rdi+0x370],r8
	mov r8,QWORD PTR [rdi+0x378]
	adc r8,QWORD PTR [rdi+0x618]
	mov QWORD PTR [rdi+0x378],r8
	mov r8,QWORD PTR [rdi+0x380]
	adc r8,QWORD PTR [rdi+0x620]
	mov QWORD PTR [rdi+0x380],r8
	mov r8,QWORD PTR [rdi+0x388]
	adc r8,QWORD PTR [rdi+0x628]
	mov QWORD PTR [rdi+0x388],r8
	mov r8,QWORD PTR [rdi+0x390]
	adc r8,QWORD PTR [rdi+0x630]
	mov QWORD PTR [rdi+0x390],r8
	mov r8,QWORD PTR [rdi+0x398]
	adc r8,QWORD PTR [rdi+0x638]
	mov QWORD PTR [rdi+0x398],r8
	mov r8,QWORD PTR [rdi+0x3a0]
	adc r8,0x0
	mov QWORD PTR [rdi+0x3a0],r8
	mov rax,QWORD PTR [rdi+0x370]
	or rax,QWORD PTR [rdi+0x378]
	or rax,QWORD PTR [rdi+0x380]
	or rax,QWORD PTR [rdi+0x388]
	or rax,QWORD PTR [rdi+0x390]
	or rax,QWORD PTR [rdi+0x398]
	xor ecx,ecx
	sub rcx,rax
	sbb rcx,rcx
	movabs rax,0xa351ac34381642b1
	mov QWORD PTR [rdi+0x400],rax
	movabs rax,0x837365ca4540b2b9
	mov QWORD PTR [rdi+0x408],rax
	movabs rax,0x7770ffe9c3944e11
	mov QWORD PTR [rdi+0x410],rax
	movabs rax,0xb652223adddf90ec
	mov QWORD PTR [rdi+0x418],rax
	movabs rax,0xcbd3cf46fd153a39
	mov QWORD PTR [rdi+0x420],rax
	movabs rax,0xddc461e76b6559ce
	mov QWORD PTR [rdi+0x428],rax
	movabs rax,0x156cb4460e3ab150
	mov QWORD PTR [rdi+0x430],rax
	movabs rax,0xdb01afda858102b
	mov QWORD PTR [rdi+0x438],rax
	movabs rax,0xee2698687dbcc1bd
	mov QWORD PTR [rdi+0x440],rax
	movabs rax,0xbe5cd54dbf04fd69
	mov QWORD PTR [rdi+0x448],rax
	movabs rax,0xbf630c3d7fdeb57b
	mov QWORD PTR [rdi+0x450],rax
	movabs rax,0xfda5694fad6f6834
	mov QWORD PTR [rdi+0x458],rax
	movabs rax,0xffffffff00000001
	mov QWORD PTR [rdi+0x460],rax
	mov eax,0xffffffff
	mov QWORD PTR [rdi+0x468],rax
	mov eax,0x1
	mov QWORD PTR [rdi+0x470],rax
	xor eax,eax
	mov QWORD PTR [rdi+0x478],rax
	mov QWORD PTR [rdi+0x480],rax
	mov QWORD PTR [rdi+0x488],rax
	mov rax,QWORD PTR [rdi+0x400]
	mov rdx,QWORD PTR [rdi+0x2e0]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x2e0],rax
	mov rax,QWORD PTR [rdi+0x408]
	mov rdx,QWORD PTR [rdi+0x2e8]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x2e8],rax
	mov rax,QWORD PTR [rdi+0x410]
	mov rdx,QWORD PTR [rdi+0x2f0]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x2f0],rax
	mov rax,QWORD PTR [rdi+0x418]
	mov rdx,QWORD PTR [rdi+0x2f8]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x2f8],rax
	mov rax,QWORD PTR [rdi+0x420]
	mov rdx,QWORD PTR [rdi+0x300]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x300],rax
	mov rax,QWORD PTR [rdi+0x428]
	mov rdx,QWORD PTR [rdi+0x308]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x308],rax
	mov rax,QWORD PTR [rdi+0x430]
	mov rdx,QWORD PTR [rdi+0x310]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x310],rax
	mov rax,QWORD PTR [rdi+0x438]
	mov rdx,QWORD PTR [rdi+0x318]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x318],rax
	mov rax,QWORD PTR [rdi+0x440]
	mov rdx,QWORD PTR [rdi+0x320]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x320],rax
	mov rax,QWORD PTR [rdi+0x448]
	mov rdx,QWORD PTR [rdi+0x328]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x328],rax
	mov rax,QWORD PTR [rdi+0x450]
	mov rdx,QWORD PTR [rdi+0x330]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x330],rax
	mov rax,QWORD PTR [rdi+0x458]
	mov rdx,QWORD PTR [rdi+0x338]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x338],rax
	mov rax,QWORD PTR [rdi+0x460]
	mov rdx,QWORD PTR [rdi+0x340]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x340],rax
	mov rax,QWORD PTR [rdi+0x468]
	mov rdx,QWORD PTR [rdi+0x348]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x348],rax
	mov rax,QWORD PTR [rdi+0x470]
	mov rdx,QWORD PTR [rdi+0x350]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x350],rax
	mov rax,QWORD PTR [rdi+0x478]
	mov rdx,QWORD PTR [rdi+0x358]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x358],rax
	mov rax,QWORD PTR [rdi+0x480]
	mov rdx,QWORD PTR [rdi+0x360]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x360],rax
	mov rax,QWORD PTR [rdi+0x488]
	mov rdx,QWORD PTR [rdi+0x368]
	xor rdx,rax
	and rdx,rcx
	xor rax,rdx
	mov QWORD PTR [rdi+0x368],rax
	mov rbx,QWORD PTR [rdi+0x5b0]
	mov rbp,QWORD PTR [rdi+0x5b8]
	mov r12,QWORD PTR [rdi+0x5c0]
	mov r13,QWORD PTR [rdi+0x5c8]
	mov r14,QWORD PTR [rdi+0x5d0]
	mov r15,QWORD PTR [rdi+0x5d8]
	ret
	.p2align 6
	.p2align 4
90:
	mov QWORD PTR [rsp+64], rbx
	mov QWORD PTR [rsp+72], r13
	mov rax, QWORD PTR [rsi+0]
	mul QWORD PTR [rbp+0]
	mov rcx, rax
	mov r8, rdx
	mov QWORD PTR [rsp+80], rcx
	xor r9d, r9d
	xor ecx, ecx
	mov rax, QWORD PTR [rsi+0]
	mul QWORD PTR [rbp+8]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+8]
	mul QWORD PTR [rbp+0]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rsp+88], r8
	xor r8d, r8d
	mov rax, QWORD PTR [rsi+0]
	mul QWORD PTR [rbp+16]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rsi+8]
	mul QWORD PTR [rbp+8]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rsi+16]
	mul QWORD PTR [rbp+0]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rsp+96], r9
	xor r9d, r9d
	mov rax, QWORD PTR [rsi+0]
	mul QWORD PTR [rbp+24]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rsi+8]
	mul QWORD PTR [rbp+16]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rsi+16]
	mul QWORD PTR [rbp+8]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rsi+24]
	mul QWORD PTR [rbp+0]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rsp+104], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rsi+0]
	mul QWORD PTR [rbp+32]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+8]
	mul QWORD PTR [rbp+24]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+16]
	mul QWORD PTR [rbp+16]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+24]
	mul QWORD PTR [rbp+8]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+32]
	mul QWORD PTR [rbp+0]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rsp+112], r8
	xor r8d, r8d
	mov rax, QWORD PTR [rsi+0]
	mul QWORD PTR [rbp+40]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rsi+8]
	mul QWORD PTR [rbp+32]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rsi+16]
	mul QWORD PTR [rbp+24]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rsi+24]
	mul QWORD PTR [rbp+16]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rsi+32]
	mul QWORD PTR [rbp+8]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rsi+40]
	mul QWORD PTR [rbp+0]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+424]
	movdqu xmm12, XMMWORD PTR [rdx]
	movdqu xmm13, XMMWORD PTR [rax+0]
	pand xmm13, xmm12
	por xmm0, xmm13
	movdqu xmm13, XMMWORD PTR [rax+256]
	pand xmm13, xmm12
	por xmm1, xmm13
	movdqu xmm13, XMMWORD PTR [rax+512]
	pand xmm13, xmm12
	por xmm2, xmm13
	movdqu xmm13, XMMWORD PTR [rax+768]
	pand xmm13, xmm12
	por xmm3, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1024]
	pand xmm13, xmm12
	por xmm4, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1280]
	pand xmm13, xmm12
	por xmm5, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1536]
	pand xmm13, xmm12
	por xmm6, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1792]
	pand xmm13, xmm12
	por xmm7, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2048]
	pand xmm13, xmm12
	por xmm8, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2304]
	pand xmm13, xmm12
	por xmm9, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2560]
	pand xmm13, xmm12
	por xmm10, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2816]
	pand xmm13, xmm12
	por xmm11, xmm13
	add rax, 16
	add rdx, 16
	mov QWORD PTR [rsp+32], rax
	mov QWORD PTR [rsp+424], rdx
	mov QWORD PTR [rsp+120], r9
	xor r9d, r9d
	mov rax, QWORD PTR [rsi+8]
	mul QWORD PTR [rbp+40]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rsi+16]
	mul QWORD PTR [rbp+32]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rsi+24]
	mul QWORD PTR [rbp+24]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rsi+32]
	mul QWORD PTR [rbp+16]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rsi+40]
	mul QWORD PTR [rbp+8]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rsp+128], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rsi+16]
	mul QWORD PTR [rbp+40]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+24]
	mul QWORD PTR [rbp+32]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+32]
	mul QWORD PTR [rbp+24]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+40]
	mul QWORD PTR [rbp+16]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rsp+136], r8
	xor r8d, r8d
	mov rax, QWORD PTR [rsi+24]
	mul QWORD PTR [rbp+40]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rsi+32]
	mul QWORD PTR [rbp+32]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rsi+40]
	mul QWORD PTR [rbp+24]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rsp+144], r9
	xor r9d, r9d
	mov rax, QWORD PTR [rsi+32]
	mul QWORD PTR [rbp+40]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rsi+40]
	mul QWORD PTR [rbp+32]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rsp+152], rcx
	mov rax, QWORD PTR [rsi+40]
	mul QWORD PTR [rbp+40]
	add r8, rax
	adc r9, rdx
	mov QWORD PTR [rsp+160], r8
	mov QWORD PTR [rsp+168], r9
	mov rax, QWORD PTR [r14+0]
	mul QWORD PTR [r15+0]
	mov rcx, rax
	mov r8, rdx
	mov rbx, QWORD PTR [rsp+80]
	mov rbp, QWORD PTR [rsp+88]
	mov rsi, QWORD PTR [rsp+96]
	mov r10, QWORD PTR [rsp+104]
	mov r11, QWORD PTR [rsp+112]
	mov r12, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+176], rcx
	xor r9d, r9d
	xor ecx, ecx
	mov rax, QWORD PTR [r14+0]
	mul QWORD PTR [r15+8]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov r13, rbx
	shl r13, 32
	add r13, rbx
	movabs rax, 0xffffffff00000001
	mul r13
	mov rbx, rdx
	mov eax, 0xffffffff
	mul r13
	add rbx, rax
	adc rdx, r13
	mov eax, 0
	adc eax, eax
	sub rbp, rbx
	sbb rsi, rdx
	sbb r10, rax
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	mov rax, QWORD PTR [r14+8]
	mul QWORD PTR [r15+0]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rsp+184], r8
	xor r8d, r8d
	mov rax, QWORD PTR [r14+0]
	mul QWORD PTR [r15+16]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [r14+8]
	mul QWORD PTR [r15+8]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rbx, rbp
	shl rbx, 32
	add rbx, rbp
	movabs rax, 0xffffffff00000001
	mul rbx
	mov rbp, rdx
	mov rax, QWORD PTR [r14+16]
	mul QWORD PTR [r15+0]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov eax, 0xffffffff
	mul rbx
	add rbp, rax
	adc rdx, rbx
	mov eax, 0
	adc eax, eax
	sub rsi, rbp
	sbb r10, rdx
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb rbx, 0
	mov QWORD PTR [rsp+192], r9
	xor r9d, r9d
	mov rax, QWORD PTR [r14+0]
	mul QWORD PTR [r15+24]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [r14+8]
	mul QWORD PTR [r15+16]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rbp, rsi
	shl rbp, 32
	add rbp, rsi
	movabs rax, 0xffffffff00000001
	mul rbp
	mov rsi, rdx
	mov rax, QWORD PTR [r14+16]
	mul QWORD PTR [r15+8]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov eax, 0xffffffff
	mul rbp
	add rsi, rax
	adc rdx, rbp
	mov eax, 0
	adc eax, eax
	sub r10, rsi
	sbb r11, rdx
	sbb r12, rax
	sbb r13, 0
	sbb rbx, 0
	sbb rbp, 0
	mov rax, QWORD PTR [r14+24]
	mul QWORD PTR [r15+0]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rsp+200], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [r14+0]
	mul QWORD PTR [r15+32]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rsi, r10
	shl rsi, 32
	add rsi, r10
	movabs rax, 0xffffffff00000001
	mul rsi
	mov r10, rdx
	mov rax, QWORD PTR [r14+8]
	mul QWORD PTR [r15+24]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov eax, 0xffffffff
	mul rsi
	add r10, rax
	adc rdx, rsi
	mov eax, 0
	adc eax, eax
	sub r11, r10
	sbb r12, rdx
	sbb r13, rax
	sbb rbx, 0
	sbb rbp, 0
	sbb rsi, 0
	mov rax, QWORD PTR [r14+16]
	mul QWORD PTR [r15+16]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+424]
	movdqu xmm12, XMMWORD PTR [rdx]
	movdqu xmm13, XMMWORD PTR [rax+0]
	pand xmm13, xmm12
	por xmm0, xmm13
	movdqu xmm13, XMMWORD PTR [rax+256]
	pand xmm13, xmm12
	por xmm1, xmm13
	movdqu xmm13, XMMWORD PTR [rax+512]
	pand xmm13, xmm12
	por xmm2, xmm13
	movdqu xmm13, XMMWORD PTR [rax+768]
	pand xmm13, xmm12
	por xmm3, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1024]
	pand xmm13, xmm12
	por xmm4, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1280]
	pand xmm13, xmm12
	por xmm5, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1536]
	pand xmm13, xmm12
	por xmm6, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1792]
	pand xmm13, xmm12
	por xmm7, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2048]
	pand xmm13, xmm12
	por xmm8, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2304]
	pand xmm13, xmm12
	por xmm9, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2560]
	pand xmm13, xmm12
	por xmm10, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2816]
	pand xmm13, xmm12
	por xmm11, xmm13
	add rax, 16
	add rdx, 16
	mov QWORD PTR [rsp+32], rax
	mov QWORD PTR [rsp+424], rdx
	mov rax, QWORD PTR [r14+24]
	mul QWORD PTR [r15+8]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [r14+32]
	mul QWORD PTR [r15+0]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov r10, r11
	shl r10, 32
	add r10, r11
	movabs rax, 0xffffffff00000001
	mul r10
	mov r11, rdx
	mov QWORD PTR [rsp+208], r8
	xor r8d, r8d
	mov rax, QWORD PTR [r14+0]
	mul QWORD PTR [r15+40]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov eax, 0xffffffff
	mul r10
	add r11, rax
	adc rdx, r10
	mov eax, 0
	adc eax, eax
	sub r12, r11
	sbb r13, rdx
	sbb rbx, rax
	sbb rbp, 0
	sbb rsi, 0
	sbb r10, 0
	mov rax, QWORD PTR [r14+8]
	mul QWORD PTR [r15+32]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [r14+16]
	mul QWORD PTR [r15+24]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov r11, r12
	shl r11, 32
	add r11, r12
	movabs rax, 0xffffffff00000001
	mul r11
	mov r12, rdx
	mov rax, QWORD PTR [r14+24]
	mul QWORD PTR [r15+16]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov eax, 0xffffffff
	mul r11
	add r12, rax
	adc rdx, r11
	mov eax, 0
	adc eax, eax
	sub r13, r12
	sbb rbx, rdx
	sbb rbp, rax
	sbb rsi, 0
	sbb r10, 0
	sbb r11, 0
	mov rax, QWORD PTR [r14+32]
	mul QWORD PTR [r15+8]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [r14+40]
	mul QWORD PTR [r15+0]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	xor r12d, r12d
	add r13, QWORD PTR [rsp+128]
	adc rbx, QWORD PTR [rsp+136]
	adc rbp, QWORD PTR [rsp+144]
	adc rsi, QWORD PTR [rsp+152]
	adc r10, QWORD PTR [rsp+160]
	adc r11, QWORD PTR [rsp+168]
	adc r12, 0
	mov QWORD PTR [rsp+216], r9
	xor r9d, r9d
	mov rax, QWORD PTR [r14+8]
	mul QWORD PTR [r15+40]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [r14+16]
	mul QWORD PTR [r15+32]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rax+0], r13
	mov QWORD PTR [rax+8], rbx
	mov QWORD PTR [rax+16], rbp
	mov QWORD PTR [rax+24], rsi
	mov QWORD PTR [rax+32], r10
	mov QWORD PTR [rax+40], r11
	sub r13, QWORD PTR [rdi+64]
	sbb rbx, QWORD PTR [rdi+72]
	sbb rbp, QWORD PTR [rdi+80]
	sbb rsi, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	cmovc r13, QWORD PTR [rax+0]
	cmovc rbx, QWORD PTR [rax+8]
	cmovc rbp, QWORD PTR [rax+16]
	cmovc rsi, QWORD PTR [rax+24]
	cmovc r10, QWORD PTR [rax+32]
	cmovc r11, QWORD PTR [rax+40]
	mov QWORD PTR [rax+0], r13
	mov QWORD PTR [rax+8], rbx
	mov QWORD PTR [rax+16], rbp
	mov QWORD PTR [rax+24], rsi
	mov QWORD PTR [rax+32], r10
	mov QWORD PTR [rax+40], r11
	mov rax, QWORD PTR [r14+24]
	mul QWORD PTR [r15+24]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [r14+32]
	mul QWORD PTR [r15+16]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [r14+40]
	mul QWORD PTR [r15+8]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rsp+224], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [r14+16]
	mul QWORD PTR [r15+40]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [r14+24]
	mul QWORD PTR [r15+32]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [r14+32]
	mul QWORD PTR [r15+24]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [r14+40]
	mul QWORD PTR [r15+16]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rsp+232], r8
	xor r8d, r8d
	mov rax, QWORD PTR [r14+24]
	mul QWORD PTR [r15+40]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [r14+32]
	mul QWORD PTR [r15+32]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [r14+40]
	mul QWORD PTR [r15+24]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rsp+240], r9
	xor r9d, r9d
	mov rax, QWORD PTR [r14+32]
	mul QWORD PTR [r15+40]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [r14+40]
	mul QWORD PTR [r15+32]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rsp+248], rcx
	mov rax, QWORD PTR [r14+40]
	mul QWORD PTR [r15+40]
	add r8, rax
	adc r9, rdx
	mov QWORD PTR [rsp+256], r8
	mov QWORD PTR [rsp+264], r9
	mov rbx, QWORD PTR [rsp+176]
	mov rbp, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+192]
	mov r10, QWORD PTR [rsp+200]
	mov r11, QWORD PTR [rsp+208]
	mov r12, QWORD PTR [rsp+216]
	mov r13, rbx
	shl r13, 32
	add r13, rbx
	movabs rax, 0xffffffff00000001
	mul r13
	mov rbx, rdx
	mov eax, 0xffffffff
	mul r13
	add rbx, rax
	adc rdx, r13
	mov eax, 0
	adc eax, eax
	sub rbp, rbx
	sbb rsi, rdx
	sbb r10, rax
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	mov rbx, rbp
	shl rbx, 32
	add rbx, rbp
	movabs rax, 0xffffffff00000001
	mul rbx
	mov rbp, rdx
	mov eax, 0xffffffff
	mul rbx
	add rbp, rax
	adc rdx, rbx
	mov eax, 0
	adc eax, eax
	sub rsi, rbp
	sbb r10, rdx
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb rbx, 0
	mov rax, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+424]
	movdqu xmm12, XMMWORD PTR [rdx]
	movdqu xmm13, XMMWORD PTR [rax+0]
	pand xmm13, xmm12
	por xmm0, xmm13
	movdqu xmm13, XMMWORD PTR [rax+256]
	pand xmm13, xmm12
	por xmm1, xmm13
	movdqu xmm13, XMMWORD PTR [rax+512]
	pand xmm13, xmm12
	por xmm2, xmm13
	movdqu xmm13, XMMWORD PTR [rax+768]
	pand xmm13, xmm12
	por xmm3, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1024]
	pand xmm13, xmm12
	por xmm4, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1280]
	pand xmm13, xmm12
	por xmm5, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1536]
	pand xmm13, xmm12
	por xmm6, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1792]
	pand xmm13, xmm12
	por xmm7, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2048]
	pand xmm13, xmm12
	por xmm8, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2304]
	pand xmm13, xmm12
	por xmm9, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2560]
	pand xmm13, xmm12
	por xmm10, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2816]
	pand xmm13, xmm12
	por xmm11, xmm13
	add rax, 16
	add rdx, 16
	mov QWORD PTR [rsp+32], rax
	mov QWORD PTR [rsp+424], rdx
	mov rbp, rsi
	shl rbp, 32
	add rbp, rsi
	movabs rax, 0xffffffff00000001
	mul rbp
	mov rsi, rdx
	mov eax, 0xffffffff
	mul rbp
	add rsi, rax
	adc rdx, rbp
	mov eax, 0
	adc eax, eax
	sub r10, rsi
	sbb r11, rdx
	sbb r12, rax
	sbb r13, 0
	sbb rbx, 0
	sbb rbp, 0
	mov rsi, r10
	shl rsi, 32
	add rsi, r10
	movabs rax, 0xffffffff00000001
	mul rsi
	mov r10, rdx
	mov eax, 0xffffffff
	mul rsi
	add r10, rax
	adc rdx, rsi
	mov eax, 0
	adc eax, eax
	sub r11, r10
	sbb r12, rdx
	sbb r13, rax
	sbb rbx, 0
	sbb rbp, 0
	sbb rsi, 0
	mov r10, r11
	shl r10, 32
	add r10, r11
	movabs rax, 0xffffffff00000001
	mul r10
	mov r11, rdx
	mov eax, 0xffffffff
	mul r10
	add r11, rax
	adc rdx, r10
	mov eax, 0
	adc eax, eax
	sub r12, r11
	sbb r13, rdx
	sbb rbx, rax
	sbb rbp, 0
	sbb rsi, 0
	sbb r10, 0
	mov r11, r12
	shl r11, 32
	add r11, r12
	movabs rax, 0xffffffff00000001
	mul r11
	mov r12, rdx
	mov eax, 0xffffffff
	mul r11
	add r12, rax
	adc rdx, r11
	mov eax, 0
	adc eax, eax
	sub r13, r12
	sbb rbx, rdx
	sbb rbp, rax
	sbb rsi, 0
	sbb r10, 0
	sbb r11, 0
	xor r12d, r12d
	add r13, QWORD PTR [rsp+224]
	adc rbx, QWORD PTR [rsp+232]
	adc rbp, QWORD PTR [rsp+240]
	adc rsi, QWORD PTR [rsp+248]
	adc r10, QWORD PTR [rsp+256]
	adc r11, QWORD PTR [rsp+264]
	adc r12, 0
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rax+0], r13
	mov QWORD PTR [rax+8], rbx
	mov QWORD PTR [rax+16], rbp
	mov QWORD PTR [rax+24], rsi
	mov QWORD PTR [rax+32], r10
	mov QWORD PTR [rax+40], r11
	sub r13, QWORD PTR [rdi+64]
	sbb rbx, QWORD PTR [rdi+72]
	sbb rbp, QWORD PTR [rdi+80]
	sbb rsi, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	cmovc r13, QWORD PTR [rax+0]
	cmovc rbx, QWORD PTR [rax+8]
	cmovc rbp, QWORD PTR [rax+16]
	cmovc rsi, QWORD PTR [rax+24]
	cmovc r10, QWORD PTR [rax+32]
	cmovc r11, QWORD PTR [rax+40]
	mov QWORD PTR [rax+0], r13
	mov QWORD PTR [rax+8], rbx
	mov QWORD PTR [rax+16], rbp
	mov QWORD PTR [rax+24], rsi
	mov QWORD PTR [rax+32], r10
	mov QWORD PTR [rax+40], r11
	ret
	.p2align 4
91:
	mov QWORD PTR [rsp+64], rbx
	mov QWORD PTR [rsp+72], r13
	mov rax, QWORD PTR [rsi+0]
	mul QWORD PTR [rsi+8]
	mov rcx, rax
	mov r8, rdx
	mov QWORD PTR [rsp+88], rcx
	xor r9d, r9d
	xor ecx, ecx
	mov rax, QWORD PTR [rsi+0]
	mul QWORD PTR [rsi+16]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rsp+96], r8
	xor r8d, r8d
	mov rax, QWORD PTR [rsi+0]
	mul QWORD PTR [rsi+24]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rsi+8]
	mul QWORD PTR [rsi+16]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rsp+104], r9
	xor r9d, r9d
	mov rax, QWORD PTR [rsi+0]
	mul QWORD PTR [rsi+32]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rsi+8]
	mul QWORD PTR [rsi+24]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rsp+112], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rsi+0]
	mul QWORD PTR [rsi+40]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+8]
	mul QWORD PTR [rsi+32]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rsi+16]
	mul QWORD PTR [rsi+24]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rsp+120], r8
	xor r8d, r8d
	mov rax, QWORD PTR [rsi+8]
	mul QWORD PTR [rsi+40]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [rsi+16]
	mul QWORD PTR [rsi+32]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rsp+128], r9
	xor r9d, r9d
	mov rax, QWORD PTR [rsi+16]
	mul QWORD PTR [rsi+40]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rsi+24]
	mul QWORD PTR [rsi+32]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov rax, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+424]
	movdqu xmm12, XMMWORD PTR [rdx]
	movdqu xmm13, XMMWORD PTR [rax+0]
	pand xmm13, xmm12
	por xmm0, xmm13
	movdqu xmm13, XMMWORD PTR [rax+256]
	pand xmm13, xmm12
	por xmm1, xmm13
	movdqu xmm13, XMMWORD PTR [rax+512]
	pand xmm13, xmm12
	por xmm2, xmm13
	movdqu xmm13, XMMWORD PTR [rax+768]
	pand xmm13, xmm12
	por xmm3, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1024]
	pand xmm13, xmm12
	por xmm4, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1280]
	pand xmm13, xmm12
	por xmm5, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1536]
	pand xmm13, xmm12
	por xmm6, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1792]
	pand xmm13, xmm12
	por xmm7, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2048]
	pand xmm13, xmm12
	por xmm8, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2304]
	pand xmm13, xmm12
	por xmm9, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2560]
	pand xmm13, xmm12
	por xmm10, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2816]
	pand xmm13, xmm12
	por xmm11, xmm13
	add rax, 16
	add rdx, 16
	mov QWORD PTR [rsp+32], rax
	mov QWORD PTR [rsp+424], rdx
	mov QWORD PTR [rsp+136], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rsi+24]
	mul QWORD PTR [rsi+40]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rsp+144], r8
	xor r8d, r8d
	mov rax, QWORD PTR [rsi+32]
	mul QWORD PTR [rsi+40]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rsp+152], r9
	mov QWORD PTR [rsp+160], rcx
	mov QWORD PTR [rsp+168], r8
	mov rcx, QWORD PTR [rsp+88]
	add rcx, rcx
	mov QWORD PTR [rsp+88], rcx
	mov rcx, QWORD PTR [rsp+96]
	adc rcx, rcx
	mov QWORD PTR [rsp+96], rcx
	mov rcx, QWORD PTR [rsp+104]
	adc rcx, rcx
	mov QWORD PTR [rsp+104], rcx
	mov rcx, QWORD PTR [rsp+112]
	adc rcx, rcx
	mov QWORD PTR [rsp+112], rcx
	mov rcx, QWORD PTR [rsp+120]
	adc rcx, rcx
	mov QWORD PTR [rsp+120], rcx
	mov rcx, QWORD PTR [rsp+128]
	adc rcx, rcx
	mov QWORD PTR [rsp+128], rcx
	mov rcx, QWORD PTR [rsp+136]
	adc rcx, rcx
	mov QWORD PTR [rsp+136], rcx
	mov rcx, QWORD PTR [rsp+144]
	adc rcx, rcx
	mov QWORD PTR [rsp+144], rcx
	mov rcx, QWORD PTR [rsp+152]
	adc rcx, rcx
	mov QWORD PTR [rsp+152], rcx
	mov rcx, QWORD PTR [rsp+160]
	adc rcx, rcx
	mov QWORD PTR [rsp+160], rcx
	mov rcx, QWORD PTR [rsp+168]
	adc rcx, rcx
	mov QWORD PTR [rsp+168], rcx
	mov rax, QWORD PTR [rsi+0]
	mul rax
	mov QWORD PTR [rsp+80], rax
	add QWORD PTR [rsp+88], rdx
	sbb r8, r8
	mov rax, QWORD PTR [rsi+8]
	mul rax
	neg r8
	adc QWORD PTR [rsp+96], rax
	adc QWORD PTR [rsp+104], rdx
	sbb r8, r8
	mov rax, QWORD PTR [rsi+16]
	mul rax
	neg r8
	adc QWORD PTR [rsp+112], rax
	adc QWORD PTR [rsp+120], rdx
	sbb r8, r8
	mov rax, QWORD PTR [rsi+24]
	mul rax
	neg r8
	adc QWORD PTR [rsp+128], rax
	adc QWORD PTR [rsp+136], rdx
	sbb r8, r8
	mov rax, QWORD PTR [rsi+32]
	mul rax
	neg r8
	adc QWORD PTR [rsp+144], rax
	adc QWORD PTR [rsp+152], rdx
	sbb r8, r8
	mov rax, QWORD PTR [rsi+40]
	mul rax
	neg r8
	adc QWORD PTR [rsp+160], rax
	adc QWORD PTR [rsp+168], rdx
	mov rax, QWORD PTR [r14+0]
	mul QWORD PTR [r14+8]
	mov rcx, rax
	mov r8, rdx
	mov rbx, QWORD PTR [rsp+80]
	mov rbp, QWORD PTR [rsp+88]
	mov rsi, QWORD PTR [rsp+96]
	mov r10, QWORD PTR [rsp+104]
	mov r11, QWORD PTR [rsp+112]
	mov r12, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+184], rcx
	xor r9d, r9d
	xor ecx, ecx
	mov rax, QWORD PTR [r14+0]
	mul QWORD PTR [r14+16]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov r13, rbx
	shl r13, 32
	add r13, rbx
	movabs rax, 0xffffffff00000001
	mul r13
	mov rbx, rdx
	mov eax, 0xffffffff
	mul r13
	add rbx, rax
	adc rdx, r13
	mov eax, 0
	adc eax, eax
	sub rbp, rbx
	sbb rsi, rdx
	sbb r10, rax
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	mov QWORD PTR [rsp+192], r8
	xor r8d, r8d
	mov rax, QWORD PTR [r14+0]
	mul QWORD PTR [r14+24]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [r14+8]
	mul QWORD PTR [r14+16]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rsp+200], r9
	mov rbx, rbp
	shl rbx, 32
	add rbx, rbp
	xor r9d, r9d
	mov rax, QWORD PTR [r14+0]
	mul QWORD PTR [r14+32]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	movabs rax, 0xffffffff00000001
	mul rbx
	mov rbp, rdx
	mov eax, 0xffffffff
	mul rbx
	add rbp, rax
	adc rdx, rbx
	mov eax, 0
	adc eax, eax
	sub rsi, rbp
	sbb r10, rdx
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb rbx, 0
	mov rax, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+424]
	movdqu xmm12, XMMWORD PTR [rdx]
	movdqu xmm13, XMMWORD PTR [rax+0]
	pand xmm13, xmm12
	por xmm0, xmm13
	movdqu xmm13, XMMWORD PTR [rax+256]
	pand xmm13, xmm12
	por xmm1, xmm13
	movdqu xmm13, XMMWORD PTR [rax+512]
	pand xmm13, xmm12
	por xmm2, xmm13
	movdqu xmm13, XMMWORD PTR [rax+768]
	pand xmm13, xmm12
	por xmm3, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1024]
	pand xmm13, xmm12
	por xmm4, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1280]
	pand xmm13, xmm12
	por xmm5, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1536]
	pand xmm13, xmm12
	por xmm6, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1792]
	pand xmm13, xmm12
	por xmm7, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2048]
	pand xmm13, xmm12
	por xmm8, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2304]
	pand xmm13, xmm12
	por xmm9, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2560]
	pand xmm13, xmm12
	por xmm10, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2816]
	pand xmm13, xmm12
	por xmm11, xmm13
	add rax, 16
	add rdx, 16
	mov QWORD PTR [rsp+32], rax
	mov QWORD PTR [rsp+424], rdx
	mov rax, QWORD PTR [r14+8]
	mul QWORD PTR [r14+24]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rsp+208], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [r14+0]
	mul QWORD PTR [r14+40]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov rbp, rsi
	shl rbp, 32
	add rbp, rsi
	mov rax, QWORD PTR [r14+8]
	mul QWORD PTR [r14+32]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	movabs rax, 0xffffffff00000001
	mul rbp
	mov rsi, rdx
	mov eax, 0xffffffff
	mul rbp
	add rsi, rax
	adc rdx, rbp
	mov eax, 0
	adc eax, eax
	sub r10, rsi
	sbb r11, rdx
	sbb r12, rax
	sbb r13, 0
	sbb rbx, 0
	sbb rbp, 0
	mov rax, QWORD PTR [r14+16]
	mul QWORD PTR [r14+24]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov QWORD PTR [rsp+216], r8
	xor r8d, r8d
	mov rax, QWORD PTR [r14+8]
	mul QWORD PTR [r14+40]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rax, QWORD PTR [r14+16]
	mul QWORD PTR [r14+32]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov rsi, r10
	shl rsi, 32
	add rsi, r10
	movabs rax, 0xffffffff00000001
	mul rsi
	mov r10, rdx
	mov QWORD PTR [rsp+224], r9
	xor r9d, r9d
	mov rax, QWORD PTR [r14+16]
	mul QWORD PTR [r14+40]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov eax, 0xffffffff
	mul rsi
	add r10, rax
	adc rdx, rsi
	mov eax, 0
	adc eax, eax
	sub r11, r10
	sbb r12, rdx
	sbb r13, rax
	sbb rbx, 0
	sbb rbp, 0
	sbb rsi, 0
	mov rax, QWORD PTR [r14+24]
	mul QWORD PTR [r14+32]
	add rcx, rax
	adc r8, rdx
	adc r9, 0
	mov QWORD PTR [rsp+232], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [r14+24]
	mul QWORD PTR [r14+40]
	add r8, rax
	adc r9, rdx
	adc rcx, 0
	mov r10, r11
	shl r10, 32
	add r10, r11
	movabs rax, 0xffffffff00000001
	mul r10
	mov r11, rdx
	mov eax, 0xffffffff
	mul r10
	add r11, rax
	adc rdx, r10
	mov eax, 0
	adc eax, eax
	sub r12, r11
	sbb r13, rdx
	sbb rbx, rax
	sbb rbp, 0
	sbb rsi, 0
	sbb r10, 0
	mov QWORD PTR [rsp+240], r8
	xor r8d, r8d
	mov rax, QWORD PTR [r14+32]
	mul QWORD PTR [r14+40]
	add r9, rax
	adc rcx, rdx
	adc r8, 0
	mov QWORD PTR [rsp+248], r9
	mov QWORD PTR [rsp+256], rcx
	mov QWORD PTR [rsp+264], r8
	mov rcx, QWORD PTR [rsp+184]
	add rcx, rcx
	mov QWORD PTR [rsp+184], rcx
	mov rcx, QWORD PTR [rsp+192]
	adc rcx, rcx
	mov QWORD PTR [rsp+192], rcx
	mov rcx, QWORD PTR [rsp+200]
	adc rcx, rcx
	mov QWORD PTR [rsp+200], rcx
	mov rcx, QWORD PTR [rsp+208]
	adc rcx, rcx
	mov QWORD PTR [rsp+208], rcx
	mov rcx, QWORD PTR [rsp+216]
	adc rcx, rcx
	mov QWORD PTR [rsp+216], rcx
	mov rcx, QWORD PTR [rsp+224]
	adc rcx, rcx
	mov QWORD PTR [rsp+224], rcx
	mov rcx, QWORD PTR [rsp+232]
	adc rcx, rcx
	mov QWORD PTR [rsp+232], rcx
	mov rcx, QWORD PTR [rsp+240]
	adc rcx, rcx
	mov QWORD PTR [rsp+240], rcx
	mov rcx, QWORD PTR [rsp+248]
	adc rcx, rcx
	mov QWORD PTR [rsp+248], rcx
	mov rcx, QWORD PTR [rsp+256]
	adc rcx, rcx
	mov QWORD PTR [rsp+256], rcx
	mov rcx, QWORD PTR [rsp+264]
	adc rcx, rcx
	mov QWORD PTR [rsp+264], rcx
	mov r11, r12
	shl r11, 32
	add r11, r12
	mov rax, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+424]
	movdqu xmm12, XMMWORD PTR [rdx]
	movdqu xmm13, XMMWORD PTR [rax+0]
	pand xmm13, xmm12
	por xmm0, xmm13
	movdqu xmm13, XMMWORD PTR [rax+256]
	pand xmm13, xmm12
	por xmm1, xmm13
	movdqu xmm13, XMMWORD PTR [rax+512]
	pand xmm13, xmm12
	por xmm2, xmm13
	movdqu xmm13, XMMWORD PTR [rax+768]
	pand xmm13, xmm12
	por xmm3, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1024]
	pand xmm13, xmm12
	por xmm4, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1280]
	pand xmm13, xmm12
	por xmm5, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1536]
	pand xmm13, xmm12
	por xmm6, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1792]
	pand xmm13, xmm12
	por xmm7, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2048]
	pand xmm13, xmm12
	por xmm8, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2304]
	pand xmm13, xmm12
	por xmm9, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2560]
	pand xmm13, xmm12
	por xmm10, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2816]
	pand xmm13, xmm12
	por xmm11, xmm13
	add rax, 16
	add rdx, 16
	mov QWORD PTR [rsp+32], rax
	mov QWORD PTR [rsp+424], rdx
	movabs rax, 0xffffffff00000001
	mul r11
	mov r12, rdx
	mov eax, 0xffffffff
	mul r11
	add r12, rax
	adc rdx, r11
	mov eax, 0
	adc eax, eax
	sub r13, r12
	sbb rbx, rdx
	sbb rbp, rax
	sbb rsi, 0
	sbb r10, 0
	sbb r11, 0
	xor r12d, r12d
	add r13, QWORD PTR [rsp+128]
	adc rbx, QWORD PTR [rsp+136]
	adc rbp, QWORD PTR [rsp+144]
	adc rsi, QWORD PTR [rsp+152]
	adc r10, QWORD PTR [rsp+160]
	adc r11, QWORD PTR [rsp+168]
	adc r12, 0
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rax+0], r13
	mov QWORD PTR [rax+8], rbx
	mov QWORD PTR [rax+16], rbp
	mov QWORD PTR [rax+24], rsi
	mov QWORD PTR [rax+32], r10
	mov QWORD PTR [rax+40], r11
	sub r13, QWORD PTR [rdi+64]
	sbb rbx, QWORD PTR [rdi+72]
	sbb rbp, QWORD PTR [rdi+80]
	sbb rsi, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	cmovc r13, QWORD PTR [rax+0]
	cmovc rbx, QWORD PTR [rax+8]
	cmovc rbp, QWORD PTR [rax+16]
	cmovc rsi, QWORD PTR [rax+24]
	cmovc r10, QWORD PTR [rax+32]
	cmovc r11, QWORD PTR [rax+40]
	mov QWORD PTR [rax+0], r13
	mov QWORD PTR [rax+8], rbx
	mov QWORD PTR [rax+16], rbp
	mov QWORD PTR [rax+24], rsi
	mov QWORD PTR [rax+32], r10
	mov QWORD PTR [rax+40], r11
	mov rax, QWORD PTR [r14+0]
	mul rax
	mov QWORD PTR [rsp+176], rax
	add QWORD PTR [rsp+184], rdx
	sbb r8, r8
	mov rax, QWORD PTR [r14+8]
	mul rax
	neg r8
	adc QWORD PTR [rsp+192], rax
	adc QWORD PTR [rsp+200], rdx
	sbb r8, r8
	mov rax, QWORD PTR [r14+16]
	mul rax
	neg r8
	adc QWORD PTR [rsp+208], rax
	adc QWORD PTR [rsp+216], rdx
	sbb r8, r8
	mov rax, QWORD PTR [r14+24]
	mul rax
	neg r8
	adc QWORD PTR [rsp+224], rax
	adc QWORD PTR [rsp+232], rdx
	sbb r8, r8
	mov rax, QWORD PTR [r14+32]
	mul rax
	neg r8
	adc QWORD PTR [rsp+240], rax
	adc QWORD PTR [rsp+248], rdx
	sbb r8, r8
	mov rax, QWORD PTR [r14+40]
	mul rax
	neg r8
	adc QWORD PTR [rsp+256], rax
	adc QWORD PTR [rsp+264], rdx
	mov rbx, QWORD PTR [rsp+176]
	mov rbp, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+192]
	mov r10, QWORD PTR [rsp+200]
	mov r11, QWORD PTR [rsp+208]
	mov r12, QWORD PTR [rsp+216]
	mov r13, rbx
	shl r13, 32
	add r13, rbx
	movabs rax, 0xffffffff00000001
	mul r13
	mov rbx, rdx
	mov eax, 0xffffffff
	mul r13
	add rbx, rax
	adc rdx, r13
	mov eax, 0
	adc eax, eax
	sub rbp, rbx
	sbb rsi, rdx
	sbb r10, rax
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	mov rbx, rbp
	shl rbx, 32
	add rbx, rbp
	movabs rax, 0xffffffff00000001
	mul rbx
	mov rbp, rdx
	mov eax, 0xffffffff
	mul rbx
	add rbp, rax
	adc rdx, rbx
	mov eax, 0
	adc eax, eax
	sub rsi, rbp
	sbb r10, rdx
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb rbx, 0
	mov rbp, rsi
	shl rbp, 32
	add rbp, rsi
	movabs rax, 0xffffffff00000001
	mul rbp
	mov rsi, rdx
	mov eax, 0xffffffff
	mul rbp
	add rsi, rax
	adc rdx, rbp
	mov eax, 0
	adc eax, eax
	sub r10, rsi
	sbb r11, rdx
	sbb r12, rax
	sbb r13, 0
	sbb rbx, 0
	sbb rbp, 0
	mov rsi, r10
	shl rsi, 32
	add rsi, r10
	movabs rax, 0xffffffff00000001
	mul rsi
	mov r10, rdx
	mov eax, 0xffffffff
	mul rsi
	add r10, rax
	adc rdx, rsi
	mov eax, 0
	adc eax, eax
	sub r11, r10
	sbb r12, rdx
	sbb r13, rax
	sbb rbx, 0
	sbb rbp, 0
	sbb rsi, 0
	mov rax, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+424]
	movdqu xmm12, XMMWORD PTR [rdx]
	movdqu xmm13, XMMWORD PTR [rax+0]
	pand xmm13, xmm12
	por xmm0, xmm13
	movdqu xmm13, XMMWORD PTR [rax+256]
	pand xmm13, xmm12
	por xmm1, xmm13
	movdqu xmm13, XMMWORD PTR [rax+512]
	pand xmm13, xmm12
	por xmm2, xmm13
	movdqu xmm13, XMMWORD PTR [rax+768]
	pand xmm13, xmm12
	por xmm3, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1024]
	pand xmm13, xmm12
	por xmm4, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1280]
	pand xmm13, xmm12
	por xmm5, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1536]
	pand xmm13, xmm12
	por xmm6, xmm13
	movdqu xmm13, XMMWORD PTR [rax+1792]
	pand xmm13, xmm12
	por xmm7, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2048]
	pand xmm13, xmm12
	por xmm8, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2304]
	pand xmm13, xmm12
	por xmm9, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2560]
	pand xmm13, xmm12
	por xmm10, xmm13
	movdqu xmm13, XMMWORD PTR [rax+2816]
	pand xmm13, xmm12
	por xmm11, xmm13
	add rax, 16
	add rdx, 16
	mov QWORD PTR [rsp+32], rax
	mov QWORD PTR [rsp+424], rdx
	mov r10, r11
	shl r10, 32
	add r10, r11
	movabs rax, 0xffffffff00000001
	mul r10
	mov r11, rdx
	mov eax, 0xffffffff
	mul r10
	add r11, rax
	adc rdx, r10
	mov eax, 0
	adc eax, eax
	sub r12, r11
	sbb r13, rdx
	sbb rbx, rax
	sbb rbp, 0
	sbb rsi, 0
	sbb r10, 0
	mov r11, r12
	shl r11, 32
	add r11, r12
	movabs rax, 0xffffffff00000001
	mul r11
	mov r12, rdx
	mov eax, 0xffffffff
	mul r11
	add r12, rax
	adc rdx, r11
	mov eax, 0
	adc eax, eax
	sub r13, r12
	sbb rbx, rdx
	sbb rbp, rax
	sbb rsi, 0
	sbb r10, 0
	sbb r11, 0
	xor r12d, r12d
	add r13, QWORD PTR [rsp+224]
	adc rbx, QWORD PTR [rsp+232]
	adc rbp, QWORD PTR [rsp+240]
	adc rsi, QWORD PTR [rsp+248]
	adc r10, QWORD PTR [rsp+256]
	adc r11, QWORD PTR [rsp+264]
	adc r12, 0
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rax+0], r13
	mov QWORD PTR [rax+8], rbx
	mov QWORD PTR [rax+16], rbp
	mov QWORD PTR [rax+24], rsi
	mov QWORD PTR [rax+32], r10
	mov QWORD PTR [rax+40], r11
	sub r13, QWORD PTR [rdi+64]
	sbb rbx, QWORD PTR [rdi+72]
	sbb rbp, QWORD PTR [rdi+80]
	sbb rsi, QWORD PTR [rdi+88]
	sbb r10, QWORD PTR [rdi+96]
	sbb r11, QWORD PTR [rdi+104]
	sbb r12, 0
	cmovc r13, QWORD PTR [rax+0]
	cmovc rbx, QWORD PTR [rax+8]
	cmovc rbp, QWORD PTR [rax+16]
	cmovc rsi, QWORD PTR [rax+24]
	cmovc r10, QWORD PTR [rax+32]
	cmovc r11, QWORD PTR [rax+40]
	mov QWORD PTR [rax+0], r13
	mov QWORD PTR [rax+8], rbx
	mov QWORD PTR [rax+16], rbp
	mov QWORD PTR [rax+24], rsi
	mov QWORD PTR [rax+32], r10
	mov QWORD PTR [rax+40], r11
	ret
