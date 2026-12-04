	.file	"k.c"
	.text
	.p2align 4
	.type	intt.constprop.0, @function
intt.constprop.0:
.LFB6485:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movl	$3329, %eax
	vpbroadcastw	%eax, %zmm15
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	andq	$-64, %rsp
	vmovdqu64	o(%rip), %zmm3
	vmovdqa32	64+ixI(%rip), %zmm13
	vmovdqa32	ixI(%rip), %zmm9
	vmovdqu64	64+o(%rip), %zmm0
	vmovdqa32	%zmm3, %zmm2
	vmovdqa32	192+ixI(%rip), %zmm12
	vmovdqa32	128+ixI(%rip), %zmm7
	vpermt2d	%zmm0, %zmm13, %zmm3
	vpermt2d	%zmm0, %zmm9, %zmm2
	vmovdqa32	320+ixI(%rip), %zmm11
	vmovdqa32	256+ixI(%rip), %zmm5
	vpsubw	%zmm2, %zmm3, %zmm0
	vpaddw	%zmm3, %zmm2, %zmm2
	vmovdqa32	384+ixI(%rip), %zmm4
	vmovdqa32	448+ixI(%rip), %zmm6
	vpmulhw	1536+liz(%rip), %zmm0, %zmm1
	vpmullw	1600+liz(%rip), %zmm0, %zmm0
	vpmulhw	%zmm15, %zmm0, %zmm0
	vmovdqa32	512+ixI(%rip), %zmm10
	vpsubw	%zmm0, %zmm1, %zmm1
	vmovdqa32	%zmm2, %zmm0
	vpermt2d	%zmm1, %zmm7, %zmm0
	vpermt2d	%zmm1, %zmm12, %zmm2
	vpsubw	%zmm0, %zmm2, %zmm1
	vpaddw	%zmm2, %zmm0, %zmm0
	vpmulhw	1024+liz(%rip), %zmm1, %zmm3
	vpmullw	1088+liz(%rip), %zmm1, %zmm1
	vpmulhw	%zmm15, %zmm1, %zmm1
	vpsubw	%zmm1, %zmm3, %zmm1
	vmovdqa32	%zmm0, %zmm3
	vpermt2d	%zmm1, %zmm5, %zmm3
	vpermt2d	%zmm1, %zmm11, %zmm0
	vpaddw	%zmm0, %zmm3, %zmm2
	vpsubw	%zmm3, %zmm0, %zmm0
	vpmulhw	R1(%rip), %zmm2, %zmm1
	vpmullw	64+R1(%rip), %zmm2, %zmm2
	vpmulhw	%zmm15, %zmm2, %zmm2
	vpmulhw	512+liz(%rip), %zmm0, %zmm3
	vpmullw	576+liz(%rip), %zmm0, %zmm0
	vpmulhw	%zmm15, %zmm0, %zmm0
	vpsubw	%zmm2, %zmm1, %zmm1
	vpsubw	%zmm0, %zmm3, %zmm0
	vmovdqa32	%zmm1, %zmm3
	vpermt2d	%zmm0, %zmm6, %zmm1
	vmovdqa32	576+ixI(%rip), %zmm6
	vpermt2d	%zmm0, %zmm4, %zmm3
	vpsubw	%zmm3, %zmm1, %zmm2
	vpaddw	%zmm1, %zmm3, %zmm3
	vpmulhw	liz(%rip), %zmm2, %zmm0
	vpmullw	64+liz(%rip), %zmm2, %zmm2
	vpmulhw	%zmm15, %zmm2, %zmm2
	vpsubw	%zmm2, %zmm0, %zmm0
	vpermi2d	%zmm0, %zmm3, %zmm10
	vpermt2d	%zmm0, %zmm6, %zmm3
	vmovdqu64	128+o(%rip), %zmm6
	vmovdqu64	192+o(%rip), %zmm0
	vmovdqa32	%zmm6, %zmm2
	vpermt2d	%zmm0, %zmm13, %zmm6
	vpermt2d	%zmm0, %zmm9, %zmm2
	vpsubw	%zmm2, %zmm6, %zmm0
	vpaddw	%zmm6, %zmm2, %zmm2
	vpmulhw	1664+liz(%rip), %zmm0, %zmm1
	vpmullw	1728+liz(%rip), %zmm0, %zmm0
	vpmulhw	%zmm15, %zmm0, %zmm0
	vpsubw	%zmm0, %zmm1, %zmm1
	vmovdqa32	%zmm2, %zmm0
	vpermt2d	%zmm1, %zmm7, %zmm0
	vpermt2d	%zmm1, %zmm12, %zmm2
	vpsubw	%zmm0, %zmm2, %zmm1
	vpaddw	%zmm2, %zmm0, %zmm0
	vpmulhw	1152+liz(%rip), %zmm1, %zmm6
	vpmullw	1216+liz(%rip), %zmm1, %zmm1
	vpmulhw	%zmm15, %zmm1, %zmm1
	vmovdqa32	%zmm0, %zmm2
	vpsubw	%zmm1, %zmm6, %zmm1
	vpermt2d	%zmm1, %zmm5, %zmm2
	vpermt2d	%zmm1, %zmm11, %zmm0
	vpaddw	%zmm0, %zmm2, %zmm1
	vpsubw	%zmm2, %zmm0, %zmm0
	vpmulhw	640+liz(%rip), %zmm0, %zmm6
	vpmulhw	R1(%rip), %zmm1, %zmm2
	vpmullw	704+liz(%rip), %zmm0, %zmm0
	vpmullw	64+R1(%rip), %zmm1, %zmm1
	vpmulhw	%zmm15, %zmm0, %zmm0
	vpmulhw	%zmm15, %zmm1, %zmm1
	vpsubw	%zmm0, %zmm6, %zmm0
	vpsubw	%zmm1, %zmm2, %zmm2
	vmovdqa32	448+ixI(%rip), %zmm6
	vmovdqa32	%zmm2, %zmm1
	vpermt2d	%zmm0, %zmm4, %zmm1
	vpermt2d	%zmm0, %zmm6, %zmm2
	vpsubw	%zmm1, %zmm2, %zmm6
	vpaddw	%zmm1, %zmm2, %zmm2
	vmovdqa32	576+ixI(%rip), %zmm1
	vpmulhw	128+liz(%rip), %zmm6, %zmm0
	vpmullw	192+liz(%rip), %zmm6, %zmm6
	vpmulhw	%zmm15, %zmm6, %zmm6
	vpsubw	%zmm6, %zmm0, %zmm0
	vmovdqa32	512+ixI(%rip), %zmm6
	vpermi2d	%zmm0, %zmm2, %zmm6
	vpermt2d	%zmm0, %zmm1, %zmm2
	vmovdqu64	256+o(%rip), %zmm0
	vmovdqu64	320+o(%rip), %zmm1
	vmovdqa32	%zmm0, %zmm8
	vpermt2d	%zmm1, %zmm13, %zmm0
	vpermt2d	%zmm1, %zmm9, %zmm8
	vpsubw	%zmm8, %zmm0, %zmm1
	vpaddw	%zmm8, %zmm0, %zmm0
	vpmulhw	1792+liz(%rip), %zmm1, %zmm14
	vpmullw	1856+liz(%rip), %zmm1, %zmm1
	vpmulhw	%zmm15, %zmm1, %zmm1
	vmovdqa32	%zmm0, %zmm8
	vpsubw	%zmm1, %zmm14, %zmm1
	vpermt2d	%zmm1, %zmm7, %zmm8
	vpermt2d	%zmm1, %zmm12, %zmm0
	vpsubw	%zmm8, %zmm0, %zmm1
	vpaddw	%zmm8, %zmm0, %zmm0
	vpmulhw	1280+liz(%rip), %zmm1, %zmm14
	vpmullw	1344+liz(%rip), %zmm1, %zmm1
	vpmulhw	%zmm15, %zmm1, %zmm1
	vpsubw	%zmm1, %zmm14, %zmm1
	vmovdqa32	%zmm0, %zmm14
	vpermt2d	%zmm1, %zmm5, %zmm14
	vpermt2d	%zmm1, %zmm11, %zmm0
	vpaddw	%zmm14, %zmm0, %zmm8
	vpsubw	%zmm14, %zmm0, %zmm0
	vpmulhw	768+liz(%rip), %zmm0, %zmm14
	vpmulhw	R1(%rip), %zmm8, %zmm1
	vpmullw	832+liz(%rip), %zmm0, %zmm0
	vpmullw	64+R1(%rip), %zmm8, %zmm8
	vpmulhw	%zmm15, %zmm0, %zmm0
	vpmulhw	%zmm15, %zmm8, %zmm8
	vpsubw	%zmm0, %zmm14, %zmm0
	vpsubw	%zmm8, %zmm1, %zmm1
	vmovdqa32	448+ixI(%rip), %zmm14
	vmovdqa32	%zmm1, %zmm8
	vpermt2d	%zmm0, %zmm4, %zmm8
	vpermt2d	%zmm0, %zmm14, %zmm1
	vpsubw	%zmm8, %zmm1, %zmm14
	vpaddw	%zmm8, %zmm1, %zmm1
	vmovdqa32	512+ixI(%rip), %zmm8
	vpmulhw	256+liz(%rip), %zmm14, %zmm0
	vpmullw	320+liz(%rip), %zmm14, %zmm14
	vpmulhw	%zmm15, %zmm14, %zmm14
	vpsubw	%zmm14, %zmm0, %zmm0
	vmovdqa32	576+ixI(%rip), %zmm14
	vpermi2d	%zmm0, %zmm1, %zmm8
	vpermt2d	%zmm0, %zmm14, %zmm1
	vmovdqu64	448+o(%rip), %zmm14
	vmovdqu64	384+o(%rip), %zmm0
	vpermi2d	%zmm14, %zmm0, %zmm9
	vpermt2d	%zmm14, %zmm13, %zmm0
	vpsubw	%zmm9, %zmm0, %zmm13
	vpaddw	%zmm9, %zmm0, %zmm0
	vpmulhw	1920+liz(%rip), %zmm13, %zmm14
	vpmullw	1984+liz(%rip), %zmm13, %zmm13
	vpmulhw	%zmm15, %zmm13, %zmm13
	vpsubw	%zmm13, %zmm14, %zmm14
	vpermi2d	%zmm14, %zmm0, %zmm7
	vpermt2d	%zmm14, %zmm12, %zmm0
	vpsubw	%zmm7, %zmm0, %zmm9
	vpaddw	%zmm7, %zmm0, %zmm0
	vpmulhw	1408+liz(%rip), %zmm9, %zmm12
	vpmullw	1472+liz(%rip), %zmm9, %zmm9
	vpmulhw	%zmm15, %zmm9, %zmm9
	vpsubw	%zmm9, %zmm12, %zmm12
	vpermi2d	%zmm12, %zmm0, %zmm5
	vpermt2d	%zmm12, %zmm11, %zmm0
	vpaddw	%zmm3, %zmm10, %zmm12
	vpaddw	%zmm5, %zmm0, %zmm7
	vpsubw	%zmm5, %zmm0, %zmm0
	vpmulhw	896+liz(%rip), %zmm0, %zmm5
	vpmullw	960+liz(%rip), %zmm0, %zmm0
	vpmulhw	R1(%rip), %zmm7, %zmm9
	vpmulhw	%zmm15, %zmm0, %zmm0
	vpmullw	64+R1(%rip), %zmm7, %zmm7
	vpmulhw	%zmm15, %zmm7, %zmm7
	vpsubw	%zmm10, %zmm3, %zmm3
	vpbroadcastw	16+biz(%rip), %zmm11
	vpbroadcastw	18+biz(%rip), %zmm10
	vpmulhw	%zmm11, %zmm3, %zmm11
	vpmullw	%zmm3, %zmm10, %zmm10
	vpbroadcastw	22+biz(%rip), %zmm3
	vpsubw	%zmm0, %zmm5, %zmm5
	vpsubw	%zmm7, %zmm9, %zmm0
	vmovdqa32	448+ixI(%rip), %zmm7
	vpbroadcastw	8+biz(%rip), %zmm9
	vpermi2d	%zmm5, %zmm0, %zmm4
	vpermt2d	%zmm5, %zmm7, %zmm0
	vpsubw	%zmm4, %zmm0, %zmm5
	vpaddw	%zmm4, %zmm0, %zmm0
	vmovdqa32	512+ixI(%rip), %zmm4
	vpmulhw	%zmm15, %zmm10, %zmm10
	vpmulhw	384+liz(%rip), %zmm5, %zmm7
	vpmullw	448+liz(%rip), %zmm5, %zmm5
	vpmulhw	%zmm15, %zmm5, %zmm5
	vpsubw	%zmm5, %zmm7, %zmm5
	vmovdqa32	576+ixI(%rip), %zmm7
	vpermi2d	%zmm5, %zmm0, %zmm4
	vpermt2d	%zmm5, %zmm7, %zmm0
	vpsubw	%zmm6, %zmm2, %zmm5
	vpaddw	%zmm2, %zmm6, %zmm7
	vpbroadcastw	20+biz(%rip), %zmm2
	vpmullw	%zmm5, %zmm3, %zmm3
	vpaddw	%zmm1, %zmm8, %zmm6
	vpsubw	%zmm8, %zmm1, %zmm1
	vpbroadcastw	24+biz(%rip), %zmm8
	vpmulhw	%zmm2, %zmm5, %zmm2
	vpbroadcastw	26+biz(%rip), %zmm5
	vpaddw	%zmm12, %zmm7, %zmm14
	vpsubw	%zmm12, %zmm7, %zmm7
	vpmulhw	%zmm8, %zmm1, %zmm8
	vpmulhw	%zmm9, %zmm7, %zmm13
	vpmullw	%zmm1, %zmm5, %zmm5
	vpsubw	%zmm4, %zmm0, %zmm1
	vpmulhw	%zmm15, %zmm3, %zmm3
	vpmulhw	%zmm15, %zmm5, %zmm5
	vpsubw	%zmm3, %zmm2, %zmm2
	vpaddw	%zmm4, %zmm0, %zmm3
	vpbroadcastw	30+biz(%rip), %zmm0
	vpbroadcastw	28+biz(%rip), %zmm4
	vpsubw	%zmm10, %zmm2, %zmm12
	vpmullw	%zmm1, %zmm0, %zmm0
	vpmulhw	%zmm4, %zmm1, %zmm4
	vpsubw	%zmm11, %zmm2, %zmm1
	vpaddw	%zmm10, %zmm1, %zmm1
	vpbroadcastw	14+biz(%rip), %zmm10
	vpaddw	%zmm6, %zmm3, %zmm2
	vpmulhw	%zmm9, %zmm1, %zmm9
	vpsubw	%zmm6, %zmm3, %zmm3
	vpaddw	%zmm11, %zmm12, %zmm12
	vpmulhw	%zmm15, %zmm0, %zmm0
	vpsubw	%zmm0, %zmm4, %zmm4
	vpbroadcastw	10+biz(%rip), %zmm0
	vpmullw	%zmm7, %zmm0, %zmm7
	vpmullw	%zmm0, %zmm1, %zmm1
	vpbroadcastw	12+biz(%rip), %zmm0
	vpmulhw	%zmm0, %zmm3, %zmm11
	vpmullw	%zmm10, %zmm3, %zmm3
	vpmulhw	%zmm15, %zmm7, %zmm7
	vpmulhw	%zmm15, %zmm1, %zmm1
	vpmulhw	%zmm15, %zmm3, %zmm6
	vpsubw	%zmm6, %zmm11, %zmm3
	vpsubw	%zmm5, %zmm4, %zmm6
	vpbroadcastw	2+fin(%rip), %zmm11
	vpsubw	%zmm8, %zmm4, %zmm4
	vpaddw	%zmm8, %zmm6, %zmm6
	vpaddw	%zmm5, %zmm4, %zmm4
	vpbroadcastw	fin(%rip), %zmm5
	vpaddw	%zmm14, %zmm2, %zmm8
	vpmullw	%zmm4, %zmm10, %zmm10
	vpmulhw	%zmm0, %zmm4, %zmm0
	vpsubw	%zmm14, %zmm2, %zmm2
	vpmulhw	%zmm15, %zmm10, %zmm10
	vpsubw	%zmm10, %zmm0, %zmm4
	vpbroadcastw	2+finz(%rip), %zmm10
	vpmulhw	%zmm5, %zmm8, %zmm0
	vmovdqa64	%zmm4, -64(%rsp)
	vpbroadcastw	finz(%rip), %zmm4
	vpmullw	%zmm8, %zmm11, %zmm8
	vpmulhw	%zmm4, %zmm2, %zmm14
	vpmullw	%zmm2, %zmm10, %zmm2
	vpmulhw	%zmm15, %zmm8, %zmm8
	vpmulhw	%zmm15, %zmm2, %zmm2
	vpsubw	%zmm8, %zmm0, %zmm8
	vpsubw	%zmm2, %zmm14, %zmm2
	vpaddw	%zmm15, %zmm8, %zmm14
	vpminuw	%zmm14, %zmm8, %zmm8
	vpaddw	%zmm15, %zmm2, %zmm14
	vpminuw	%zmm14, %zmm2, %zmm2
	vmovdqu64	%zmm8, o(%rip)
	vpaddw	%zmm12, %zmm6, %zmm8
	vmovdqu64	%zmm2, 256+o(%rip)
	vpmulhw	%zmm5, %zmm8, %zmm2
	vpmullw	%zmm8, %zmm11, %zmm8
	vpsubw	%zmm12, %zmm6, %zmm6
	vpmulhw	%zmm15, %zmm8, %zmm8
	vpsubw	%zmm8, %zmm2, %zmm2
	vpmulhw	%zmm4, %zmm6, %zmm8
	vpmullw	%zmm6, %zmm10, %zmm6
	vpmulhw	%zmm15, %zmm6, %zmm6
	vpsubw	%zmm6, %zmm8, %zmm6
	vpaddw	%zmm15, %zmm2, %zmm8
	vpminuw	%zmm8, %zmm2, %zmm2
	vpaddw	%zmm15, %zmm6, %zmm8
	vmovdqu64	%zmm2, 64+o(%rip)
	vpsubw	%zmm7, %zmm3, %zmm2
	vpminuw	%zmm8, %zmm6, %zmm6
	vpaddw	%zmm13, %zmm2, %zmm2
	vmovdqu64	%zmm6, 320+o(%rip)
	vpsubw	%zmm13, %zmm3, %zmm3
	vpmulhw	%zmm5, %zmm2, %zmm6
	vpmullw	%zmm2, %zmm11, %zmm2
	vpaddw	%zmm7, %zmm3, %zmm3
	vmovdqa64	-64(%rsp), %zmm7
	vpsubw	%zmm9, %zmm7, %zmm0
	vpaddw	%zmm1, %zmm0, %zmm0
	vpmulhw	%zmm15, %zmm2, %zmm2
	vpsubw	%zmm2, %zmm6, %zmm2
	vpmulhw	%zmm4, %zmm3, %zmm6
	vpmullw	%zmm3, %zmm10, %zmm3
	vpmulhw	%zmm4, %zmm0, %zmm4
	vpmullw	%zmm10, %zmm0, %zmm0
	vpmulhw	%zmm15, %zmm3, %zmm3
	vpmulhw	%zmm15, %zmm0, %zmm0
	vpsubw	%zmm3, %zmm6, %zmm3
	vpaddw	%zmm15, %zmm2, %zmm6
	vpminuw	%zmm6, %zmm2, %zmm2
	vpsubw	%zmm0, %zmm4, %zmm4
	vmovdqu64	%zmm2, 128+o(%rip)
	vpsubw	%zmm1, %zmm7, %zmm2
	vpaddw	%zmm15, %zmm3, %zmm6
	vpaddw	%zmm9, %zmm2, %zmm2
	vpminuw	%zmm6, %zmm3, %zmm3
	vpmulhw	%zmm5, %zmm2, %zmm5
	vpmullw	%zmm11, %zmm2, %zmm2
	vmovdqu64	%zmm3, 384+o(%rip)
	vpmulhw	%zmm15, %zmm2, %zmm2
	vpsubw	%zmm2, %zmm5, %zmm5
	vpaddw	%zmm15, %zmm5, %zmm0
	vpminuw	%zmm0, %zmm5, %zmm5
	vpaddw	%zmm15, %zmm4, %zmm0
	vpminuw	%zmm0, %zmm4, %zmm4
	vmovdqu64	%zmm5, 192+o(%rip)
	vmovdqu64	%zmm4, 448+o(%rip)
	vzeroupper
	leave
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE6485:
	.size	intt.constprop.0, .-intt.constprop.0
	.p2align 4
	.type	row.constprop.0, @function
row.constprop.0:
.LFB6486:
	.cfi_startproc
	movl	$-3327, %r8d
	leaq	MT(%rip), %rax
	vmovdqa64	.LC2(%rip), %zmm4
	leaq	A(%rip), %rcx
	vpbroadcastw	%r8d, %zmm3
	leaq	Bb(%rip), %rdx
	leaq	o(%rip), %rsi
	movl	$-65536, %r8d
	leaq	512(%rax), %rdi
	vpbroadcastd	%r8d, %zmm5
	.p2align 4,,10
	.p2align 3
.L5:
	vmovdqu64	512(%rax), %zmm2
	vmovdqu64	(%rax), %zmm1
	addq	$64, %rax
	addq	$64, %rcx
	addq	$64, %rdx
	addq	$64, %rsi
	vpmaddwd	448(%rdx), %zmm2, %zmm6
	vpmaddwd	448(%rcx), %zmm2, %zmm8
	vmovdqu64	960(%rax), %zmm2
	vpmaddwd	-64(%rcx), %zmm1, %zmm0
	vpmaddwd	-64(%rdx), %zmm1, %zmm1
	vpmaddwd	960(%rcx), %zmm2, %zmm7
	vpaddd	%zmm8, %zmm0, %zmm0
	vpmaddwd	960(%rdx), %zmm2, %zmm2
	vpaddd	%zmm6, %zmm1, %zmm1
	vpaddd	%zmm7, %zmm0, %zmm0
	vpmullw	%zmm3, %zmm0, %zmm6
	vpaddd	%zmm2, %zmm1, %zmm1
	vpmullw	%zmm3, %zmm1, %zmm2
	vpmaddwd	%zmm4, %zmm6, %zmm6
	vpmaddwd	%zmm4, %zmm2, %zmm2
	vpsubd	%zmm6, %zmm0, %zmm0
	vpsrld	$16, %zmm0, %zmm0
	vpsubd	%zmm2, %zmm1, %zmm1
	vpternlogd	$248, %zmm5, %zmm1, %zmm0
	vmovdqu64	%zmm0, -64(%rsi)
	cmpq	%rax, %rdi
	jne	.L5
	vzeroupper
	ret
	.cfi_endproc
.LFE6486:
	.size	row.constprop.0, .-row.constprop.0
	.p2align 4
	.type	row.constprop.1, @function
row.constprop.1:
.LFB6487:
	.cfi_startproc
	movl	$-3327, %r8d
	vmovdqa64	.LC2(%rip), %zmm4
	leaq	A(%rip), %rcx
	leaq	Bb(%rip), %rdx
	vpbroadcastw	%r8d, %zmm3
	movl	$-65536, %r8d
	xorl	%eax, %eax
	vpbroadcastd	%r8d, %zmm5
	.p2align 4,,10
	.p2align 3
.L8:
	vmovdqu64	512(%rsi,%rax), %zmm2
	vmovdqu64	(%rsi,%rax), %zmm1
	addq	$64, %rcx
	addq	$64, %rdx
	vpmaddwd	448(%rdx), %zmm2, %zmm6
	vpmaddwd	448(%rcx), %zmm2, %zmm8
	vmovdqu64	1024(%rsi,%rax), %zmm2
	vpmaddwd	-64(%rcx), %zmm1, %zmm0
	vpmaddwd	-64(%rdx), %zmm1, %zmm1
	vpmaddwd	960(%rcx), %zmm2, %zmm7
	vpaddd	%zmm8, %zmm0, %zmm0
	vpmaddwd	960(%rdx), %zmm2, %zmm2
	vpaddd	%zmm6, %zmm1, %zmm1
	vpaddd	%zmm7, %zmm0, %zmm0
	vpmullw	%zmm3, %zmm0, %zmm6
	vpaddd	%zmm2, %zmm1, %zmm1
	vpmullw	%zmm3, %zmm1, %zmm2
	vpmaddwd	%zmm4, %zmm6, %zmm6
	vpmaddwd	%zmm4, %zmm2, %zmm2
	vpsubd	%zmm6, %zmm0, %zmm0
	vpsrld	$16, %zmm0, %zmm0
	vpsubd	%zmm2, %zmm1, %zmm1
	vpternlogd	$248, %zmm5, %zmm1, %zmm0
	vmovdqu64	%zmm0, (%rdi,%rax)
	addq	$64, %rax
	cmpq	$512, %rax
	jne	.L8
	vzeroupper
	ret
	.cfi_endproc
.LFE6487:
	.size	row.constprop.1, .-row.constprop.1
	.p2align 4
	.type	prep.constprop.0, @function
prep.constprop.0:
.LFB6488:
	.cfi_startproc
	vmovdqa64	yh(%rip), %zmm3
	movl	$3329, %eax
	vmovdqa64	64+R1(%rip), %zmm2
	vpbroadcastw	%eax, %zmm0
	vmovdqa64	R1(%rip), %zmm1
	vpmullw	64+gam(%rip), %zmm3, %zmm5
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpmulhw	gam(%rip), %zmm3, %zmm4
	vpsubw	%zmm5, %zmm4, %zmm4
	vmovdqa64	%zmm4, A(%rip)
	vpmulhw	%zmm1, %zmm3, %zmm4
	vpmullw	%zmm3, %zmm2, %zmm3
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpsubw	%zmm3, %zmm4, %zmm3
	vprold	$16, %zmm3, %zmm3
	vmovdqa32	%zmm3, Bb(%rip)
	vmovdqa64	64+yh(%rip), %zmm3
	vpmullw	192+gam(%rip), %zmm3, %zmm5
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpmulhw	128+gam(%rip), %zmm3, %zmm4
	vpsubw	%zmm5, %zmm4, %zmm4
	vmovdqa64	%zmm4, 64+A(%rip)
	vpmulhw	%zmm1, %zmm3, %zmm4
	vpmullw	%zmm3, %zmm2, %zmm3
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpsubw	%zmm3, %zmm4, %zmm3
	vprold	$16, %zmm3, %zmm3
	vmovdqa32	%zmm3, 64+Bb(%rip)
	vmovdqa64	128+yh(%rip), %zmm3
	vpmullw	320+gam(%rip), %zmm3, %zmm5
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpmulhw	256+gam(%rip), %zmm3, %zmm4
	vpsubw	%zmm5, %zmm4, %zmm4
	vmovdqa64	%zmm4, 128+A(%rip)
	vpmulhw	%zmm1, %zmm3, %zmm4
	vpmullw	%zmm3, %zmm2, %zmm3
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpsubw	%zmm3, %zmm4, %zmm3
	vprold	$16, %zmm3, %zmm3
	vmovdqa32	%zmm3, 128+Bb(%rip)
	vmovdqa64	192+yh(%rip), %zmm3
	vpmullw	448+gam(%rip), %zmm3, %zmm5
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpmulhw	384+gam(%rip), %zmm3, %zmm4
	vpsubw	%zmm5, %zmm4, %zmm4
	vmovdqa64	%zmm4, 192+A(%rip)
	vpmulhw	%zmm1, %zmm3, %zmm4
	vpmullw	%zmm3, %zmm2, %zmm3
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpsubw	%zmm3, %zmm4, %zmm3
	vprold	$16, %zmm3, %zmm3
	vmovdqa32	%zmm3, 192+Bb(%rip)
	vmovdqa64	256+yh(%rip), %zmm3
	vpmullw	576+gam(%rip), %zmm3, %zmm5
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpmulhw	512+gam(%rip), %zmm3, %zmm4
	vpsubw	%zmm5, %zmm4, %zmm4
	vmovdqa64	%zmm4, 256+A(%rip)
	vpmulhw	%zmm1, %zmm3, %zmm4
	vpmullw	%zmm3, %zmm2, %zmm3
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpsubw	%zmm3, %zmm4, %zmm3
	vprold	$16, %zmm3, %zmm3
	vmovdqa32	%zmm3, 256+Bb(%rip)
	vmovdqa64	320+yh(%rip), %zmm3
	vpmullw	704+gam(%rip), %zmm3, %zmm5
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpmulhw	640+gam(%rip), %zmm3, %zmm4
	vpsubw	%zmm5, %zmm4, %zmm4
	vmovdqa64	%zmm4, 320+A(%rip)
	vpmulhw	%zmm1, %zmm3, %zmm4
	vpmullw	%zmm3, %zmm2, %zmm3
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpsubw	%zmm3, %zmm4, %zmm3
	vprold	$16, %zmm3, %zmm3
	vmovdqa32	%zmm3, 320+Bb(%rip)
	vmovdqa64	384+yh(%rip), %zmm3
	vpmullw	832+gam(%rip), %zmm3, %zmm5
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpmulhw	768+gam(%rip), %zmm3, %zmm4
	vpsubw	%zmm5, %zmm4, %zmm4
	vmovdqa64	%zmm4, 384+A(%rip)
	vpmulhw	%zmm1, %zmm3, %zmm4
	vpmullw	%zmm3, %zmm2, %zmm3
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpsubw	%zmm3, %zmm4, %zmm3
	vprold	$16, %zmm3, %zmm3
	vmovdqa32	%zmm3, 384+Bb(%rip)
	vmovdqa64	448+yh(%rip), %zmm3
	vpmullw	%zmm3, %zmm2, %zmm2
	vpmulhw	%zmm1, %zmm3, %zmm1
	vpmullw	960+gam(%rip), %zmm3, %zmm5
	vpmulhw	896+gam(%rip), %zmm3, %zmm4
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpmulhw	%zmm0, %zmm2, %zmm2
	vpsubw	%zmm5, %zmm4, %zmm4
	vmovdqa64	%zmm4, 448+A(%rip)
	vpsubw	%zmm2, %zmm1, %zmm1
	vprold	$16, %zmm1, %zmm1
	vmovdqa32	%zmm1, 448+Bb(%rip)
	vzeroupper
	ret
	.cfi_endproc
.LFE6488:
	.size	prep.constprop.0, .-prep.constprop.0
	.p2align 4
	.type	ntt.constprop.0, @function
ntt.constprop.0:
.LFB6489:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	andq	$-64, %rsp
	subq	$576, %rsp
	movq	%fs:40, %rax
	movq	%rax, 568(%rsp)
	xorl	%eax, %eax
	vpbroadcastw	4+bz(%rip), %zmm1
	vpbroadcastw	6+bz(%rip), %zmm2
	movl	$3329, %eax
	vmovdqu64	256+y(%rip), %zmm3
	vpbroadcastw	%eax, %zmm0
	vmovdqu16	y(%rip), %zmm4
	vmovdqu64	320+y(%rip), %zmm7
	vmovdqu16	64+y(%rip), %zmm8
	vpmulhw	%zmm1, %zmm3, %zmm6
	vpmullw	%zmm3, %zmm2, %zmm3
	vmovdqu64	384+y(%rip), %zmm5
	vmovdqu64	448+y(%rip), %zmm11
	vmovdqu16	128+y(%rip), %zmm12
	vmovdqu16	192+y(%rip), %zmm10
	vpbroadcastw	18+bz(%rip), %zmm15
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpaddw	%zmm4, %zmm3, %zmm9
	vpsubw	%zmm6, %zmm9, %zmm9
	vpaddw	%zmm4, %zmm6, %zmm6
	vpmulhw	%zmm1, %zmm7, %zmm4
	vpmullw	%zmm7, %zmm2, %zmm7
	vpsubw	%zmm3, %zmm6, %zmm6
	vpmulhw	%zmm0, %zmm7, %zmm7
	vpaddw	%zmm8, %zmm7, %zmm3
	vpsubw	%zmm4, %zmm3, %zmm3
	vpaddw	%zmm8, %zmm4, %zmm4
	vpmulhw	%zmm1, %zmm5, %zmm8
	vpmullw	%zmm5, %zmm2, %zmm5
	vpmullw	%zmm11, %zmm2, %zmm2
	vpsubw	%zmm7, %zmm4, %zmm4
	vpmulhw	%zmm1, %zmm11, %zmm1
	vpbroadcastw	22+bz(%rip), %zmm11
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpmulhw	%zmm0, %zmm2, %zmm2
	vpaddw	%zmm12, %zmm5, %zmm7
	vpsubw	%zmm8, %zmm7, %zmm7
	vpaddw	%zmm12, %zmm8, %zmm8
	vpsubw	%zmm5, %zmm8, %zmm8
	vpaddw	%zmm10, %zmm2, %zmm5
	vpsubw	%zmm1, %zmm5, %zmm5
	vpaddw	%zmm10, %zmm1, %zmm1
	vpbroadcastw	10+bz(%rip), %zmm10
	vpsubw	%zmm2, %zmm1, %zmm1
	vpbroadcastw	8+bz(%rip), %zmm2
	vpmulhw	%zmm2, %zmm8, %zmm14
	vpmullw	%zmm8, %zmm10, %zmm8
	vpmulhw	%zmm2, %zmm1, %zmm2
	vpmullw	%zmm10, %zmm1, %zmm1
	vpbroadcastw	14+bz(%rip), %zmm10
	vpmulhw	%zmm0, %zmm8, %zmm8
	vpmulhw	%zmm0, %zmm1, %zmm1
	vpsubw	%zmm14, %zmm8, %zmm13
	vpsubw	%zmm8, %zmm14, %zmm14
	vpaddw	%zmm6, %zmm14, %zmm14
	vpaddw	%zmm6, %zmm13, %zmm13
	vpsubw	%zmm2, %zmm1, %zmm6
	vpsubw	%zmm1, %zmm2, %zmm1
	vpmullw	%zmm7, %zmm10, %zmm2
	vpaddw	%zmm4, %zmm6, %zmm6
	vpaddw	%zmm4, %zmm1, %zmm1
	vpbroadcastw	12+bz(%rip), %zmm4
	vpmullw	%zmm1, %zmm15, %zmm15
	vpmullw	%zmm6, %zmm11, %zmm11
	vpmulhw	%zmm4, %zmm7, %zmm8
	vpmulhw	%zmm4, %zmm5, %zmm4
	vmovdqa32	ixA(%rip), %zmm7
	vpmulhw	%zmm0, %zmm2, %zmm2
	vpmulhw	%zmm0, %zmm15, %zmm15
	vpmulhw	%zmm0, %zmm11, %zmm11
	vpsubw	%zmm8, %zmm2, %zmm12
	vpsubw	%zmm2, %zmm8, %zmm8
	vpmullw	%zmm10, %zmm5, %zmm2
	vpbroadcastw	26+bz(%rip), %zmm10
	vpaddw	%zmm9, %zmm12, %zmm12
	vpaddw	%zmm9, %zmm8, %zmm8
	vpbroadcastw	30+bz(%rip), %zmm9
	vpmulhw	%zmm0, %zmm2, %zmm2
	vpsubw	%zmm4, %zmm2, %zmm5
	vpsubw	%zmm2, %zmm4, %zmm4
	vpbroadcastw	20+bz(%rip), %zmm2
	vpaddw	%zmm3, %zmm5, %zmm5
	vpaddw	%zmm3, %zmm4, %zmm4
	vpbroadcastw	16+bz(%rip), %zmm3
	vpmulhw	%zmm2, %zmm6, %zmm2
	vpbroadcastw	28+bz(%rip), %zmm6
	vpmullw	%zmm4, %zmm10, %zmm10
	vpmulhw	%zmm3, %zmm1, %zmm3
	vpbroadcastw	24+bz(%rip), %zmm1
	vpmullw	%zmm5, %zmm9, %zmm9
	vpmulhw	%zmm6, %zmm5, %zmm6
	vmovdqa32	64+ixA(%rip), %zmm5
	vpmulhw	%zmm1, %zmm4, %zmm1
	vpmulhw	%zmm0, %zmm10, %zmm10
	vpsubw	%zmm3, %zmm15, %zmm4
	vpsubw	%zmm15, %zmm3, %zmm3
	vpmulhw	%zmm0, %zmm9, %zmm9
	vpaddw	%zmm14, %zmm4, %zmm4
	vpaddw	%zmm14, %zmm3, %zmm3
	vmovdqa32	%zmm3, %zmm15
	vpermt2d	%zmm4, %zmm5, %zmm3
	vpermt2d	%zmm4, %zmm7, %zmm15
	vpmulhw	lz(%rip), %zmm3, %zmm4
	vpmullw	64+lz(%rip), %zmm3, %zmm3
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpaddw	%zmm15, %zmm3, %zmm14
	vpsubw	%zmm4, %zmm14, %zmm14
	vpaddw	%zmm15, %zmm4, %zmm4
	vmovdqa32	128+ixA(%rip), %zmm15
	vpsubw	%zmm3, %zmm4, %zmm3
	vmovdqa32	192+ixA(%rip), %zmm4
	vpermi2d	%zmm14, %zmm3, %zmm15
	vpermt2d	%zmm14, %zmm4, %zmm3
	vpmulhw	512+lz(%rip), %zmm3, %zmm4
	vpmullw	576+lz(%rip), %zmm3, %zmm3
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpaddw	%zmm15, %zmm3, %zmm14
	vpsubw	%zmm4, %zmm14, %zmm14
	vpaddw	%zmm15, %zmm4, %zmm4
	vmovdqa32	256+ixA(%rip), %zmm15
	vpsubw	%zmm3, %zmm4, %zmm4
	vmovdqa32	320+ixA(%rip), %zmm3
	vpermi2d	%zmm14, %zmm4, %zmm15
	vpermt2d	%zmm14, %zmm3, %zmm4
	vpmulhw	1024+lz(%rip), %zmm4, %zmm3
	vpmullw	1088+lz(%rip), %zmm4, %zmm4
	vpmulhw	%zmm0, %zmm4, %zmm4
	vpaddw	%zmm15, %zmm4, %zmm14
	vpsubw	%zmm3, %zmm14, %zmm14
	vpaddw	%zmm15, %zmm3, %zmm3
	vmovdqa32	448+ixA(%rip), %zmm15
	vpsubw	%zmm4, %zmm3, %zmm3
	vmovdqa32	384+ixA(%rip), %zmm4
	vpermi2d	%zmm14, %zmm3, %zmm4
	vpermt2d	%zmm14, %zmm15, %zmm3
	vpmulhw	1536+lz(%rip), %zmm3, %zmm14
	vpmullw	1600+lz(%rip), %zmm3, %zmm3
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpaddw	%zmm4, %zmm3, %zmm15
	vpsubw	%zmm14, %zmm15, %zmm15
	vpaddw	%zmm4, %zmm14, %zmm14
	vmovdqa32	576+ixA(%rip), %zmm4
	vpsubw	%zmm3, %zmm14, %zmm14
	vmovdqa32	512+ixA(%rip), %zmm3
	vpermi2d	%zmm15, %zmm14, %zmm3
	vpermt2d	%zmm15, %zmm4, %zmm14
	vmovdqa32	%zmm3, yh(%rip)
	vpsubw	%zmm2, %zmm11, %zmm3
	vpsubw	%zmm11, %zmm2, %zmm2
	vpaddw	%zmm13, %zmm3, %zmm3
	vpaddw	%zmm13, %zmm2, %zmm2
	vmovdqa32	%zmm14, 64+yh(%rip)
	vmovdqa32	%zmm2, %zmm4
	vpermt2d	%zmm3, %zmm5, %zmm2
	vpmulhw	128+lz(%rip), %zmm2, %zmm11
	vpmullw	192+lz(%rip), %zmm2, %zmm2
	vpmulhw	%zmm0, %zmm2, %zmm2
	vpermt2d	%zmm3, %zmm7, %zmm4
	vpaddw	%zmm4, %zmm2, %zmm3
	vpsubw	%zmm11, %zmm3, %zmm3
	vpaddw	%zmm4, %zmm11, %zmm11
	vmovdqa32	192+ixA(%rip), %zmm4
	vpsubw	%zmm2, %zmm11, %zmm2
	vmovdqa32	128+ixA(%rip), %zmm11
	vpermi2d	%zmm3, %zmm2, %zmm11
	vpermt2d	%zmm3, %zmm4, %zmm2
	vpmulhw	640+lz(%rip), %zmm2, %zmm4
	vpmullw	704+lz(%rip), %zmm2, %zmm2
	vpmulhw	%zmm0, %zmm2, %zmm2
	vpaddw	%zmm11, %zmm2, %zmm3
	vpsubw	%zmm4, %zmm3, %zmm3
	vpaddw	%zmm11, %zmm4, %zmm4
	vmovdqa32	256+ixA(%rip), %zmm11
	vpsubw	%zmm2, %zmm4, %zmm2
	vmovdqa32	320+ixA(%rip), %zmm4
	vpermi2d	%zmm3, %zmm2, %zmm11
	vpermt2d	%zmm3, %zmm4, %zmm2
	vpmulhw	1152+lz(%rip), %zmm2, %zmm3
	vpmullw	1216+lz(%rip), %zmm2, %zmm2
	vpmulhw	%zmm0, %zmm2, %zmm2
	vpaddw	%zmm11, %zmm2, %zmm4
	vpsubw	%zmm3, %zmm4, %zmm4
	vpaddw	%zmm11, %zmm3, %zmm3
	vmovdqa32	384+ixA(%rip), %zmm11
	vpsubw	%zmm2, %zmm3, %zmm2
	vmovdqa32	448+ixA(%rip), %zmm3
	vpermi2d	%zmm4, %zmm2, %zmm11
	vpermt2d	%zmm4, %zmm3, %zmm2
	vpmulhw	1664+lz(%rip), %zmm2, %zmm3
	vpmullw	1728+lz(%rip), %zmm2, %zmm2
	vpmulhw	%zmm0, %zmm2, %zmm2
	vpaddw	%zmm11, %zmm2, %zmm4
	vpsubw	%zmm3, %zmm4, %zmm4
	vpaddw	%zmm11, %zmm3, %zmm3
	vpsubw	%zmm2, %zmm3, %zmm3
	vmovdqa32	512+ixA(%rip), %zmm2
	vpermi2d	%zmm4, %zmm3, %zmm2
	vmovdqa32	%zmm2, 128+yh(%rip)
	vmovdqa32	576+ixA(%rip), %zmm2
	vpermt2d	%zmm4, %zmm2, %zmm3
	vpsubw	%zmm1, %zmm10, %zmm2
	vpsubw	%zmm10, %zmm1, %zmm1
	vpaddw	%zmm8, %zmm2, %zmm2
	vpaddw	%zmm8, %zmm1, %zmm1
	vmovdqa32	%zmm3, 192+yh(%rip)
	vmovdqa32	%zmm1, %zmm3
	vpermt2d	%zmm2, %zmm5, %zmm1
	vpmulhw	256+lz(%rip), %zmm1, %zmm4
	vpmullw	320+lz(%rip), %zmm1, %zmm1
	vpmulhw	%zmm0, %zmm1, %zmm1
	vpermt2d	%zmm2, %zmm7, %zmm3
	vpaddw	%zmm3, %zmm1, %zmm2
	vpsubw	%zmm4, %zmm2, %zmm2
	vpaddw	%zmm3, %zmm4, %zmm4
	vmovdqa32	192+ixA(%rip), %zmm3
	vpsubw	%zmm1, %zmm4, %zmm1
	vmovdqa32	128+ixA(%rip), %zmm4
	vpermi2d	%zmm2, %zmm1, %zmm4
	vpermt2d	%zmm2, %zmm3, %zmm1
	vpmulhw	768+lz(%rip), %zmm1, %zmm3
	vpmullw	832+lz(%rip), %zmm1, %zmm1
	vpmulhw	%zmm0, %zmm1, %zmm1
	vpaddw	%zmm4, %zmm1, %zmm2
	vpsubw	%zmm3, %zmm2, %zmm2
	vpaddw	%zmm4, %zmm3, %zmm3
	vmovdqa32	256+ixA(%rip), %zmm4
	vpsubw	%zmm1, %zmm3, %zmm1
	vmovdqa32	320+ixA(%rip), %zmm3
	vpermi2d	%zmm2, %zmm1, %zmm4
	vpermt2d	%zmm2, %zmm3, %zmm1
	vpmulhw	1280+lz(%rip), %zmm1, %zmm2
	vpmullw	1344+lz(%rip), %zmm1, %zmm1
	vpmulhw	%zmm0, %zmm1, %zmm1
	vpaddw	%zmm4, %zmm1, %zmm3
	vpsubw	%zmm2, %zmm3, %zmm3
	vpaddw	%zmm4, %zmm2, %zmm2
	vmovdqa32	384+ixA(%rip), %zmm4
	vpsubw	%zmm1, %zmm2, %zmm1
	vmovdqa32	448+ixA(%rip), %zmm2
	vpermi2d	%zmm3, %zmm1, %zmm4
	vpermt2d	%zmm3, %zmm2, %zmm1
	vpmulhw	1792+lz(%rip), %zmm1, %zmm2
	vpmullw	1856+lz(%rip), %zmm1, %zmm1
	vpmulhw	%zmm0, %zmm1, %zmm1
	vpaddw	%zmm4, %zmm1, %zmm3
	vpsubw	%zmm2, %zmm3, %zmm3
	vpaddw	%zmm4, %zmm2, %zmm2
	vmovdqa32	576+ixA(%rip), %zmm4
	vpsubw	%zmm1, %zmm2, %zmm2
	vmovdqa32	512+ixA(%rip), %zmm1
	vpermi2d	%zmm3, %zmm2, %zmm1
	vpermt2d	%zmm3, %zmm4, %zmm2
	vmovdqa32	128+ixA(%rip), %zmm3
	vmovdqa32	%zmm1, 256+yh(%rip)
	vpsubw	%zmm6, %zmm9, %zmm1
	vpsubw	%zmm9, %zmm6, %zmm6
	vpaddw	%zmm12, %zmm1, %zmm1
	vpaddw	%zmm12, %zmm6, %zmm6
	vmovdqa32	%zmm2, 320+yh(%rip)
	vpermi2d	%zmm1, %zmm6, %zmm5
	vpermi2d	%zmm1, %zmm6, %zmm7
	vmovdqa32	320+ixA(%rip), %zmm6
	vpmulhw	384+lz(%rip), %zmm5, %zmm1
	vpmullw	448+lz(%rip), %zmm5, %zmm5
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpaddw	%zmm7, %zmm5, %zmm2
	vpsubw	%zmm1, %zmm2, %zmm2
	vpaddw	%zmm7, %zmm1, %zmm1
	vmovdqa32	192+ixA(%rip), %zmm7
	vpsubw	%zmm5, %zmm1, %zmm1
	vpermi2d	%zmm2, %zmm1, %zmm3
	vpermt2d	%zmm2, %zmm7, %zmm1
	vmovdqa32	448+ixA(%rip), %zmm7
	vpmulhw	896+lz(%rip), %zmm1, %zmm2
	vpmullw	960+lz(%rip), %zmm1, %zmm1
	vpmulhw	%zmm0, %zmm1, %zmm1
	vpaddw	%zmm3, %zmm1, %zmm4
	vpsubw	%zmm2, %zmm4, %zmm4
	vpaddw	%zmm3, %zmm2, %zmm2
	vmovdqa32	256+ixA(%rip), %zmm3
	vpsubw	%zmm1, %zmm2, %zmm1
	vpermi2d	%zmm4, %zmm1, %zmm3
	vpermt2d	%zmm4, %zmm6, %zmm1
	vpmulhw	1408+lz(%rip), %zmm1, %zmm2
	vpmullw	1472+lz(%rip), %zmm1, %zmm1
	vpmulhw	%zmm0, %zmm1, %zmm1
	vpaddw	%zmm3, %zmm1, %zmm4
	vpsubw	%zmm2, %zmm4, %zmm4
	vpaddw	%zmm3, %zmm2, %zmm2
	vmovdqa32	384+ixA(%rip), %zmm3
	vpsubw	%zmm1, %zmm2, %zmm1
	vpermi2d	%zmm4, %zmm1, %zmm3
	vpermt2d	%zmm4, %zmm7, %zmm1
	vpmulhw	1920+lz(%rip), %zmm1, %zmm2
	vpmullw	1984+lz(%rip), %zmm1, %zmm1
	vpmulhw	%zmm0, %zmm1, %zmm0
	vmovdqa32	576+ixA(%rip), %zmm6
	vmovdqa32	512+ixA(%rip), %zmm1
	vpaddw	%zmm3, %zmm0, %zmm4
	vpsubw	%zmm2, %zmm4, %zmm4
	vpaddw	%zmm3, %zmm2, %zmm2
	vpsubw	%zmm0, %zmm2, %zmm0
	vpermi2d	%zmm4, %zmm0, %zmm1
	vpermt2d	%zmm4, %zmm6, %zmm0
	vmovdqa32	%zmm1, 384+yh(%rip)
	vmovdqa32	%zmm0, 448+yh(%rip)
	movq	568(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L15
	vzeroupper
	leave
	.cfi_remember_state
	.cfi_def_cfa 7, 8
	ret
.L15:
	.cfi_restore_state
	vzeroupper
	call	__stack_chk_fail@PLT
	.cfi_endproc
.LFE6489:
	.size	ntt.constprop.0, .-ntt.constprop.0
	.p2align 4
	.globl	ntt
	.type	ntt, @function
ntt:
.LFB6476:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	leaq	ixA(%rip), %rcx
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	andq	$-64, %rsp
	subq	$576, %rsp
	movq	%fs:40, %rax
	movq	%rax, 568(%rsp)
	xorl	%eax, %eax
	vpbroadcastw	4+bz(%rip), %zmm3
	vpbroadcastw	6+bz(%rip), %zmm0
	movl	$3329, %eax
	vmovdqu64	256(%rsi), %zmm10
	vpbroadcastw	%eax, %zmm2
	vmovdqu16	(%rsi), %zmm8
	movq	%rsp, %rdx
	vmovdqu64	320(%rsi), %zmm5
	vmovdqu16	64(%rsi), %zmm4
	leaq	lz(%rip), %rax
	vpmulhw	%zmm3, %zmm10, %zmm12
	vpmullw	%zmm10, %zmm0, %zmm10
	vmovdqu64	384(%rsi), %zmm7
	vmovdqu64	448(%rsi), %zmm9
	vmovdqu16	128(%rsi), %zmm6
	vmovdqu16	192(%rsi), %zmm1
	leaq	512(%rsp), %rsi
	vpmulhw	%zmm2, %zmm10, %zmm10
	vpaddw	%zmm10, %zmm8, %zmm11
	vpaddw	%zmm12, %zmm8, %zmm8
	vpsubw	%zmm12, %zmm11, %zmm11
	vpmulhw	%zmm3, %zmm5, %zmm12
	vpsubw	%zmm10, %zmm8, %zmm8
	vpmullw	%zmm5, %zmm0, %zmm5
	vpmulhw	%zmm2, %zmm5, %zmm5
	vpaddw	%zmm5, %zmm4, %zmm10
	vpaddw	%zmm12, %zmm4, %zmm4
	vpsubw	%zmm12, %zmm10, %zmm10
	vpmulhw	%zmm3, %zmm7, %zmm12
	vpsubw	%zmm5, %zmm4, %zmm4
	vpmullw	%zmm7, %zmm0, %zmm7
	vpmullw	%zmm9, %zmm0, %zmm0
	vpmulhw	%zmm2, %zmm7, %zmm7
	vpmulhw	%zmm2, %zmm0, %zmm0
	vpaddw	%zmm7, %zmm6, %zmm5
	vpaddw	%zmm12, %zmm6, %zmm6
	vpsubw	%zmm7, %zmm6, %zmm6
	vpmulhw	%zmm3, %zmm9, %zmm7
	vpaddw	%zmm0, %zmm1, %zmm3
	vpsubw	%zmm12, %zmm5, %zmm5
	vpbroadcastw	10+bz(%rip), %zmm12
	vpaddw	%zmm7, %zmm1, %zmm1
	vpsubw	%zmm7, %zmm3, %zmm3
	vpsubw	%zmm0, %zmm1, %zmm0
	vpbroadcastw	8+bz(%rip), %zmm1
	vpmulhw	%zmm1, %zmm6, %zmm9
	vpmullw	%zmm12, %zmm6, %zmm6
	vpmulhw	%zmm1, %zmm0, %zmm1
	vpmullw	%zmm12, %zmm0, %zmm0
	vpbroadcastw	14+bz(%rip), %zmm12
	vpmulhw	%zmm2, %zmm6, %zmm6
	vpmulhw	%zmm2, %zmm0, %zmm0
	vpsubw	%zmm9, %zmm6, %zmm7
	vpsubw	%zmm6, %zmm9, %zmm9
	vpaddw	%zmm8, %zmm7, %zmm7
	vpaddw	%zmm8, %zmm9, %zmm9
	vpsubw	%zmm1, %zmm0, %zmm8
	vpsubw	%zmm0, %zmm1, %zmm1
	vpbroadcastw	12+bz(%rip), %zmm0
	vpaddw	%zmm4, %zmm8, %zmm8
	vpaddw	%zmm4, %zmm1, %zmm1
	vpmulhw	%zmm0, %zmm5, %zmm6
	vpmulhw	%zmm0, %zmm3, %zmm0
	vpmullw	%zmm5, %zmm12, %zmm5
	vpmullw	%zmm12, %zmm3, %zmm3
	vpmulhw	%zmm2, %zmm5, %zmm5
	vpmulhw	%zmm2, %zmm3, %zmm3
	vpsubw	%zmm6, %zmm5, %zmm4
	vpsubw	%zmm5, %zmm6, %zmm6
	vpsubw	%zmm0, %zmm3, %zmm5
	vpsubw	%zmm3, %zmm0, %zmm0
	vpbroadcastw	16+bz(%rip), %zmm3
	vpaddw	%zmm10, %zmm5, %zmm5
	vpaddw	%zmm10, %zmm0, %zmm0
	vpbroadcastw	18+bz(%rip), %zmm10
	vpmulhw	%zmm3, %zmm1, %zmm3
	vpaddw	%zmm11, %zmm6, %zmm6
	vpaddw	%zmm11, %zmm4, %zmm4
	vpmullw	%zmm1, %zmm10, %zmm1
	vpmulhw	%zmm2, %zmm1, %zmm1
	vpsubw	%zmm3, %zmm1, %zmm10
	vpsubw	%zmm1, %zmm3, %zmm3
	vpbroadcastw	20+bz(%rip), %zmm1
	vpaddw	%zmm9, %zmm3, %zmm3
	vpaddw	%zmm9, %zmm10, %zmm10
	vmovdqa64	%zmm3, (%rsp)
	vpbroadcastw	22+bz(%rip), %zmm3
	vpmulhw	%zmm1, %zmm8, %zmm1
	vmovdqa64	%zmm10, 64(%rsp)
	vpmullw	%zmm8, %zmm3, %zmm3
	vpmulhw	%zmm2, %zmm3, %zmm3
	vpsubw	%zmm1, %zmm3, %zmm8
	vpsubw	%zmm3, %zmm1, %zmm1
	vpbroadcastw	26+bz(%rip), %zmm3
	vpaddw	%zmm7, %zmm1, %zmm1
	vpaddw	%zmm7, %zmm8, %zmm8
	vmovdqa64	%zmm1, 128(%rsp)
	vpbroadcastw	24+bz(%rip), %zmm1
	vmovdqa64	%zmm8, 192(%rsp)
	vpmulhw	%zmm1, %zmm0, %zmm1
	vpmullw	%zmm0, %zmm3, %zmm0
	vpmulhw	%zmm2, %zmm0, %zmm0
	vpsubw	%zmm1, %zmm0, %zmm3
	vpsubw	%zmm0, %zmm1, %zmm1
	vpaddw	%zmm6, %zmm3, %zmm3
	vpaddw	%zmm6, %zmm1, %zmm1
	vmovdqa64	%zmm3, 320(%rsp)
	vmovdqa64	%zmm1, 256(%rsp)
	vpbroadcastw	30+bz(%rip), %zmm1
	vpbroadcastw	28+bz(%rip), %zmm0
	vpmullw	%zmm5, %zmm1, %zmm1
	vpmulhw	%zmm0, %zmm5, %zmm0
	vpmulhw	%zmm2, %zmm1, %zmm1
	vpsubw	%zmm0, %zmm1, %zmm3
	vpsubw	%zmm1, %zmm0, %zmm0
	vpaddw	%zmm4, %zmm3, %zmm3
	vpaddw	%zmm4, %zmm0, %zmm0
	vmovdqa64	%zmm3, 448(%rsp)
	vmovdqa64	%zmm0, 384(%rsp)
.L17:
	vmovdqa32	64(%rdx), %zmm1
	vmovdqa32	64+ixA(%rip), %zmm7
	subq	$-128, %rdx
	subq	$-128, %rax
	vmovdqa32	(%rcx), %zmm4
	vmovdqa32	-128(%rdx), %zmm0
	subq	$-128, %rdi
	vmovdqa32	192+ixA(%rip), %zmm6
	vmovdqa32	320+ixA(%rip), %zmm5
	vpermi2d	%zmm1, %zmm0, %zmm4
	vpermt2d	%zmm1, %zmm7, %zmm0
	vmovdqa32	448+ixA(%rip), %zmm7
	vpmulhw	-128(%rax), %zmm0, %zmm1
	vpmullw	-64(%rax), %zmm0, %zmm0
	vpmulhw	%zmm2, %zmm0, %zmm0
	vpaddw	%zmm4, %zmm0, %zmm3
	vpsubw	%zmm1, %zmm3, %zmm3
	vpaddw	%zmm4, %zmm1, %zmm1
	vmovdqa32	128+ixA(%rip), %zmm4
	vpsubw	%zmm0, %zmm1, %zmm0
	vpermi2d	%zmm3, %zmm0, %zmm4
	vpermt2d	%zmm3, %zmm6, %zmm0
	vpmulhw	384(%rax), %zmm0, %zmm1
	vpmullw	448(%rax), %zmm0, %zmm0
	vpmulhw	%zmm2, %zmm0, %zmm0
	vpaddw	%zmm4, %zmm0, %zmm3
	vpsubw	%zmm1, %zmm3, %zmm3
	vpaddw	%zmm4, %zmm1, %zmm1
	vmovdqa32	256+ixA(%rip), %zmm4
	vpsubw	%zmm0, %zmm1, %zmm0
	vpermi2d	%zmm3, %zmm0, %zmm4
	vpermt2d	%zmm3, %zmm5, %zmm0
	vpmulhw	896(%rax), %zmm0, %zmm1
	vpmullw	960(%rax), %zmm0, %zmm0
	vpmulhw	%zmm2, %zmm0, %zmm0
	vpaddw	%zmm4, %zmm0, %zmm3
	vpsubw	%zmm1, %zmm3, %zmm3
	vpaddw	%zmm4, %zmm1, %zmm1
	vmovdqa32	384+ixA(%rip), %zmm4
	vpsubw	%zmm0, %zmm1, %zmm0
	vpermi2d	%zmm3, %zmm0, %zmm4
	vpermt2d	%zmm3, %zmm7, %zmm0
	vpmulhw	1408(%rax), %zmm0, %zmm1
	vpmullw	1472(%rax), %zmm0, %zmm0
	vpmulhw	%zmm2, %zmm0, %zmm0
	vpaddw	%zmm4, %zmm0, %zmm3
	vpsubw	%zmm1, %zmm3, %zmm3
	vpaddw	%zmm4, %zmm1, %zmm1
	vpsubw	%zmm0, %zmm1, %zmm0
	vmovdqa32	512+ixA(%rip), %zmm1
	vpermi2d	%zmm3, %zmm0, %zmm1
	vmovdqu64	%zmm1, -128(%rdi)
	vmovdqa32	576+ixA(%rip), %zmm6
	vpermt2d	%zmm3, %zmm6, %zmm0
	vmovdqu64	%zmm0, -64(%rdi)
	cmpq	%rsi, %rdx
	jne	.L17
	movq	568(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L22
	vzeroupper
	leave
	.cfi_remember_state
	.cfi_def_cfa 7, 8
	ret
.L22:
	.cfi_restore_state
	vzeroupper
	call	__stack_chk_fail@PLT
	.cfi_endproc
.LFE6476:
	.size	ntt, .-ntt
	.p2align 4
	.globl	prep
	.type	prep, @function
prep:
.LFB6477:
	.cfi_startproc
	endbr64
	vmovdqu64	(%rdx), %zmm3
	movl	$3329, %eax
	vmovdqa64	64+R1(%rip), %zmm2
	vpbroadcastw	%eax, %zmm0
	vmovdqa64	R1(%rip), %zmm1
	vpmullw	64+gam(%rip), %zmm3, %zmm5
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpmulhw	gam(%rip), %zmm3, %zmm4
	vpsubw	%zmm5, %zmm4, %zmm4
	vmovdqa64	%zmm4, (%rdi)
	vpmulhw	%zmm1, %zmm3, %zmm4
	vpmullw	%zmm3, %zmm2, %zmm3
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpsubw	%zmm3, %zmm4, %zmm3
	vprold	$16, %zmm3, %zmm3
	vmovdqa32	%zmm3, (%rsi)
	vmovdqu64	64(%rdx), %zmm3
	vpmullw	192+gam(%rip), %zmm3, %zmm5
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpmulhw	128+gam(%rip), %zmm3, %zmm4
	vpsubw	%zmm5, %zmm4, %zmm4
	vmovdqa64	%zmm4, 64(%rdi)
	vpmulhw	%zmm1, %zmm3, %zmm4
	vpmullw	%zmm3, %zmm2, %zmm3
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpsubw	%zmm3, %zmm4, %zmm3
	vprold	$16, %zmm3, %zmm3
	vmovdqa32	%zmm3, 64(%rsi)
	vmovdqu64	128(%rdx), %zmm3
	vpmullw	320+gam(%rip), %zmm3, %zmm5
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpmulhw	256+gam(%rip), %zmm3, %zmm4
	vpsubw	%zmm5, %zmm4, %zmm4
	vmovdqa64	%zmm4, 128(%rdi)
	vpmulhw	%zmm1, %zmm3, %zmm4
	vpmullw	%zmm3, %zmm2, %zmm3
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpsubw	%zmm3, %zmm4, %zmm3
	vprold	$16, %zmm3, %zmm3
	vmovdqa32	%zmm3, 128(%rsi)
	vmovdqu64	192(%rdx), %zmm3
	vpmullw	448+gam(%rip), %zmm3, %zmm5
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpmulhw	384+gam(%rip), %zmm3, %zmm4
	vpsubw	%zmm5, %zmm4, %zmm4
	vmovdqa64	%zmm4, 192(%rdi)
	vpmulhw	%zmm1, %zmm3, %zmm4
	vpmullw	%zmm3, %zmm2, %zmm3
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpsubw	%zmm3, %zmm4, %zmm3
	vprold	$16, %zmm3, %zmm3
	vmovdqa32	%zmm3, 192(%rsi)
	vmovdqu64	256(%rdx), %zmm3
	vpmullw	576+gam(%rip), %zmm3, %zmm5
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpmulhw	512+gam(%rip), %zmm3, %zmm4
	vpsubw	%zmm5, %zmm4, %zmm4
	vmovdqa64	%zmm4, 256(%rdi)
	vpmulhw	%zmm1, %zmm3, %zmm4
	vpmullw	%zmm3, %zmm2, %zmm3
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpsubw	%zmm3, %zmm4, %zmm3
	vprold	$16, %zmm3, %zmm3
	vmovdqa32	%zmm3, 256(%rsi)
	vmovdqu64	320(%rdx), %zmm3
	vpmullw	704+gam(%rip), %zmm3, %zmm5
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpmulhw	640+gam(%rip), %zmm3, %zmm4
	vpsubw	%zmm5, %zmm4, %zmm4
	vmovdqa64	%zmm4, 320(%rdi)
	vpmulhw	%zmm1, %zmm3, %zmm4
	vpmullw	%zmm3, %zmm2, %zmm3
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpsubw	%zmm3, %zmm4, %zmm3
	vprold	$16, %zmm3, %zmm3
	vmovdqa32	%zmm3, 320(%rsi)
	vmovdqu64	384(%rdx), %zmm3
	vpmullw	832+gam(%rip), %zmm3, %zmm5
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpmulhw	768+gam(%rip), %zmm3, %zmm4
	vpsubw	%zmm5, %zmm4, %zmm4
	vmovdqa64	%zmm4, 384(%rdi)
	vpmulhw	%zmm1, %zmm3, %zmm4
	vpmullw	%zmm3, %zmm2, %zmm3
	vpmulhw	%zmm0, %zmm3, %zmm3
	vpsubw	%zmm3, %zmm4, %zmm3
	vprold	$16, %zmm3, %zmm3
	vmovdqa32	%zmm3, 384(%rsi)
	vmovdqu64	448(%rdx), %zmm3
	vpmullw	%zmm3, %zmm2, %zmm2
	vpmulhw	%zmm1, %zmm3, %zmm1
	vpmullw	960+gam(%rip), %zmm3, %zmm5
	vpmulhw	896+gam(%rip), %zmm3, %zmm4
	vpmulhw	%zmm0, %zmm5, %zmm5
	vpmulhw	%zmm0, %zmm2, %zmm2
	vpsubw	%zmm5, %zmm4, %zmm4
	vmovdqa64	%zmm4, 448(%rdi)
	vpsubw	%zmm2, %zmm1, %zmm1
	vprold	$16, %zmm1, %zmm1
	vmovdqa32	%zmm1, 448(%rsi)
	vzeroupper
	ret
	.cfi_endproc
.LFE6477:
	.size	prep, .-prep
	.p2align 4
	.globl	row
	.type	row, @function
row:
.LFB6478:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movl	$-3327, %eax
	movslq	%edx, %rdx
	vmovdqa64	.LC2(%rip), %zmm5
	vpbroadcastw	%eax, %zmm4
	movl	$-65536, %eax
	movq	%rsi, %r10
	movq	%rcx, %r11
	leaq	(%rdx,%rdx), %rsi
	vpbroadcastd	%eax, %zmm6
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	pushq	%r12
	.cfi_offset 12, -24
	xorl	%r12d, %r12d
	pushq	%rbx
	.cfi_offset 3, -32
	xorl	%ebx, %ebx
	.p2align 4,,10
	.p2align 3
.L25:
	testl	%r9d, %r9d
	jle	.L38
	vpxor	%xmm1, %xmm1, %xmm1
	leaq	(%r10,%rbx), %rcx
	movq	%rbx, %rax
	xorl	%edx, %edx
	vmovdqa64	%zmm1, %zmm2
	.p2align 4,,10
	.p2align 3
.L29:
	vmovdqu64	(%rcx), %zmm0
	vpmaddwd	(%r11,%rax), %zmm0, %zmm3
	vpmaddwd	(%r8,%rax), %zmm0, %zmm0
	testl	%edx, %edx
	je	.L26
	incl	%edx
	vpaddd	%zmm2, %zmm3, %zmm2
	vpaddd	%zmm1, %zmm0, %zmm1
	addq	%rsi, %rcx
	addq	$512, %rax
	cmpl	%edx, %r9d
	jne	.L29
.L28:
	vmovdqa32	%zmm1, %zmm3
	vpmullw	%zmm4, %zmm1, %zmm1
	vmovdqa32	%zmm2, %zmm0
	vpmullw	%zmm4, %zmm2, %zmm2
.L32:
	vpmaddwd	%zmm5, %zmm2, %zmm2
	vpmaddwd	%zmm5, %zmm1, %zmm1
	addq	$32, %r12
	vpsubd	%zmm2, %zmm0, %zmm0
	vpsubd	%zmm1, %zmm3, %zmm1
	vpsrld	$16, %zmm0, %zmm0
	vpternlogd	$248, %zmm6, %zmm1, %zmm0
	vmovdqu64	%zmm0, (%rdi,%rbx)
	addq	$64, %rbx
	cmpq	$256, %r12
	jne	.L25
	vzeroupper
	popq	%rbx
	popq	%r12
	popq	%rbp
	.cfi_remember_state
	.cfi_def_cfa 7, 8
	ret
	.p2align 4,,10
	.p2align 3
.L26:
	.cfi_restore_state
	vmovdqa64	%zmm3, %zmm2
	vmovdqa64	%zmm0, %zmm1
	addq	%rsi, %rcx
	addq	$512, %rax
	cmpl	$1, %r9d
	je	.L28
	movl	$1, %edx
	jmp	.L29
	.p2align 4,,10
	.p2align 3
.L38:
	vpxor	%xmm2, %xmm2, %xmm2
	vpxor	%xmm0, %xmm0, %xmm0
	vmovdqa64	%zmm2, %zmm1
	vmovdqa32	%zmm0, %zmm3
	jmp	.L32
	.cfi_endproc
.LFE6478:
	.size	row, .-row
	.p2align 4
	.globl	intt
	.type	intt, @function
intt:
.LFB6479:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movl	$3329, %eax
	vpbroadcastw	%eax, %zmm15
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	andq	$-64, %rsp
	vmovdqu64	(%rsi), %zmm3
	vmovdqa32	64+ixI(%rip), %zmm13
	vmovdqa32	ixI(%rip), %zmm9
	vmovdqu64	64(%rsi), %zmm0
	vmovdqa32	%zmm3, %zmm2
	vmovdqa32	192+ixI(%rip), %zmm12
	vmovdqa32	128+ixI(%rip), %zmm7
	vpermt2d	%zmm0, %zmm13, %zmm3
	vpermt2d	%zmm0, %zmm9, %zmm2
	vmovdqa32	320+ixI(%rip), %zmm11
	vmovdqa32	256+ixI(%rip), %zmm5
	vpsubw	%zmm2, %zmm3, %zmm0
	vpaddw	%zmm3, %zmm2, %zmm2
	vmovdqa32	384+ixI(%rip), %zmm4
	vmovdqa32	448+ixI(%rip), %zmm6
	vpmulhw	1536+liz(%rip), %zmm0, %zmm1
	vpmullw	1600+liz(%rip), %zmm0, %zmm0
	vpmulhw	%zmm15, %zmm0, %zmm0
	vmovdqa32	512+ixI(%rip), %zmm10
	vpsubw	%zmm0, %zmm1, %zmm1
	vmovdqa32	%zmm2, %zmm0
	vpermt2d	%zmm1, %zmm7, %zmm0
	vpermt2d	%zmm1, %zmm12, %zmm2
	vpsubw	%zmm0, %zmm2, %zmm1
	vpaddw	%zmm2, %zmm0, %zmm0
	vpmulhw	1024+liz(%rip), %zmm1, %zmm3
	vpmullw	1088+liz(%rip), %zmm1, %zmm1
	vpmulhw	%zmm15, %zmm1, %zmm1
	vpsubw	%zmm1, %zmm3, %zmm1
	vmovdqa32	%zmm0, %zmm3
	vpermt2d	%zmm1, %zmm5, %zmm3
	vpermt2d	%zmm1, %zmm11, %zmm0
	vpaddw	%zmm0, %zmm3, %zmm2
	vpsubw	%zmm3, %zmm0, %zmm0
	vpmulhw	R1(%rip), %zmm2, %zmm1
	vpmullw	64+R1(%rip), %zmm2, %zmm2
	vpmulhw	%zmm15, %zmm2, %zmm2
	vpmulhw	512+liz(%rip), %zmm0, %zmm3
	vpmullw	576+liz(%rip), %zmm0, %zmm0
	vpmulhw	%zmm15, %zmm0, %zmm0
	vpsubw	%zmm2, %zmm1, %zmm1
	vpsubw	%zmm0, %zmm3, %zmm0
	vmovdqa32	%zmm1, %zmm3
	vpermt2d	%zmm0, %zmm6, %zmm1
	vmovdqa32	576+ixI(%rip), %zmm6
	vpermt2d	%zmm0, %zmm4, %zmm3
	vpsubw	%zmm3, %zmm1, %zmm2
	vpaddw	%zmm1, %zmm3, %zmm3
	vpmulhw	liz(%rip), %zmm2, %zmm0
	vpmullw	64+liz(%rip), %zmm2, %zmm2
	vpmulhw	%zmm15, %zmm2, %zmm2
	vpsubw	%zmm2, %zmm0, %zmm0
	vpermi2d	%zmm0, %zmm3, %zmm10
	vpermt2d	%zmm0, %zmm6, %zmm3
	vmovdqu64	128(%rsi), %zmm6
	vmovdqu64	192(%rsi), %zmm0
	vmovdqa32	%zmm6, %zmm2
	vpermt2d	%zmm0, %zmm13, %zmm6
	vpermt2d	%zmm0, %zmm9, %zmm2
	vpsubw	%zmm2, %zmm6, %zmm0
	vpaddw	%zmm6, %zmm2, %zmm2
	vpmulhw	1664+liz(%rip), %zmm0, %zmm1
	vpmullw	1728+liz(%rip), %zmm0, %zmm0
	vpmulhw	%zmm15, %zmm0, %zmm0
	vpsubw	%zmm0, %zmm1, %zmm1
	vmovdqa32	%zmm2, %zmm0
	vpermt2d	%zmm1, %zmm7, %zmm0
	vpermt2d	%zmm1, %zmm12, %zmm2
	vpsubw	%zmm0, %zmm2, %zmm1
	vpaddw	%zmm2, %zmm0, %zmm0
	vpmulhw	1152+liz(%rip), %zmm1, %zmm6
	vpmullw	1216+liz(%rip), %zmm1, %zmm1
	vpmulhw	%zmm15, %zmm1, %zmm1
	vmovdqa32	%zmm0, %zmm2
	vpsubw	%zmm1, %zmm6, %zmm1
	vpermt2d	%zmm1, %zmm5, %zmm2
	vpermt2d	%zmm1, %zmm11, %zmm0
	vpaddw	%zmm0, %zmm2, %zmm1
	vpsubw	%zmm2, %zmm0, %zmm0
	vpmulhw	640+liz(%rip), %zmm0, %zmm6
	vpmulhw	R1(%rip), %zmm1, %zmm2
	vpmullw	704+liz(%rip), %zmm0, %zmm0
	vpmullw	64+R1(%rip), %zmm1, %zmm1
	vpmulhw	%zmm15, %zmm0, %zmm0
	vpmulhw	%zmm15, %zmm1, %zmm1
	vpsubw	%zmm0, %zmm6, %zmm0
	vpsubw	%zmm1, %zmm2, %zmm2
	vmovdqa32	448+ixI(%rip), %zmm6
	vmovdqa32	%zmm2, %zmm1
	vpermt2d	%zmm0, %zmm4, %zmm1
	vpermt2d	%zmm0, %zmm6, %zmm2
	vpsubw	%zmm1, %zmm2, %zmm6
	vpaddw	%zmm1, %zmm2, %zmm2
	vmovdqa32	576+ixI(%rip), %zmm1
	vpmulhw	128+liz(%rip), %zmm6, %zmm0
	vpmullw	192+liz(%rip), %zmm6, %zmm6
	vpmulhw	%zmm15, %zmm6, %zmm6
	vpsubw	%zmm6, %zmm0, %zmm0
	vmovdqa32	512+ixI(%rip), %zmm6
	vpermi2d	%zmm0, %zmm2, %zmm6
	vpermt2d	%zmm0, %zmm1, %zmm2
	vmovdqu64	256(%rsi), %zmm0
	vmovdqu64	320(%rsi), %zmm1
	vmovdqa32	%zmm0, %zmm8
	vpermt2d	%zmm1, %zmm13, %zmm0
	vpermt2d	%zmm1, %zmm9, %zmm8
	vpsubw	%zmm8, %zmm0, %zmm1
	vpaddw	%zmm8, %zmm0, %zmm0
	vpmulhw	1792+liz(%rip), %zmm1, %zmm14
	vpmullw	1856+liz(%rip), %zmm1, %zmm1
	vpmulhw	%zmm15, %zmm1, %zmm1
	vmovdqa32	%zmm0, %zmm8
	vpsubw	%zmm1, %zmm14, %zmm1
	vpermt2d	%zmm1, %zmm7, %zmm8
	vpermt2d	%zmm1, %zmm12, %zmm0
	vpsubw	%zmm8, %zmm0, %zmm1
	vpaddw	%zmm8, %zmm0, %zmm0
	vpmulhw	1280+liz(%rip), %zmm1, %zmm14
	vpmullw	1344+liz(%rip), %zmm1, %zmm1
	vpmulhw	%zmm15, %zmm1, %zmm1
	vpsubw	%zmm1, %zmm14, %zmm1
	vmovdqa32	%zmm0, %zmm14
	vpermt2d	%zmm1, %zmm5, %zmm14
	vpermt2d	%zmm1, %zmm11, %zmm0
	vpaddw	%zmm14, %zmm0, %zmm8
	vpsubw	%zmm14, %zmm0, %zmm0
	vpmulhw	768+liz(%rip), %zmm0, %zmm14
	vpmulhw	R1(%rip), %zmm8, %zmm1
	vpmullw	832+liz(%rip), %zmm0, %zmm0
	vpmullw	64+R1(%rip), %zmm8, %zmm8
	vpmulhw	%zmm15, %zmm0, %zmm0
	vpmulhw	%zmm15, %zmm8, %zmm8
	vpsubw	%zmm0, %zmm14, %zmm0
	vpsubw	%zmm8, %zmm1, %zmm1
	vmovdqa32	448+ixI(%rip), %zmm14
	vmovdqa32	%zmm1, %zmm8
	vpermt2d	%zmm0, %zmm4, %zmm8
	vpermt2d	%zmm0, %zmm14, %zmm1
	vpsubw	%zmm8, %zmm1, %zmm14
	vpaddw	%zmm8, %zmm1, %zmm1
	vmovdqa32	512+ixI(%rip), %zmm8
	vpmulhw	256+liz(%rip), %zmm14, %zmm0
	vpmullw	320+liz(%rip), %zmm14, %zmm14
	vpmulhw	%zmm15, %zmm14, %zmm14
	vpsubw	%zmm14, %zmm0, %zmm0
	vmovdqa32	576+ixI(%rip), %zmm14
	vpermi2d	%zmm0, %zmm1, %zmm8
	vpermt2d	%zmm0, %zmm14, %zmm1
	vmovdqu64	448(%rsi), %zmm14
	vmovdqu64	384(%rsi), %zmm0
	vpermi2d	%zmm14, %zmm0, %zmm9
	vpermt2d	%zmm14, %zmm13, %zmm0
	vpsubw	%zmm9, %zmm0, %zmm13
	vpaddw	%zmm9, %zmm0, %zmm0
	vpmulhw	1920+liz(%rip), %zmm13, %zmm14
	vpmullw	1984+liz(%rip), %zmm13, %zmm13
	vpmulhw	%zmm15, %zmm13, %zmm13
	vpsubw	%zmm13, %zmm14, %zmm14
	vpermi2d	%zmm14, %zmm0, %zmm7
	vpermt2d	%zmm14, %zmm12, %zmm0
	vpsubw	%zmm7, %zmm0, %zmm9
	vpaddw	%zmm7, %zmm0, %zmm0
	vpmulhw	1408+liz(%rip), %zmm9, %zmm12
	vpmullw	1472+liz(%rip), %zmm9, %zmm9
	vpmulhw	%zmm15, %zmm9, %zmm9
	vpsubw	%zmm9, %zmm12, %zmm12
	vpermi2d	%zmm12, %zmm0, %zmm5
	vpermt2d	%zmm12, %zmm11, %zmm0
	vpaddw	%zmm3, %zmm10, %zmm12
	vpaddw	%zmm5, %zmm0, %zmm7
	vpsubw	%zmm5, %zmm0, %zmm0
	vpmulhw	896+liz(%rip), %zmm0, %zmm5
	vpmullw	960+liz(%rip), %zmm0, %zmm0
	vpmulhw	R1(%rip), %zmm7, %zmm9
	vpmulhw	%zmm15, %zmm0, %zmm0
	vpmullw	64+R1(%rip), %zmm7, %zmm7
	vpmulhw	%zmm15, %zmm7, %zmm7
	vpsubw	%zmm10, %zmm3, %zmm3
	vpbroadcastw	16+biz(%rip), %zmm11
	vpbroadcastw	18+biz(%rip), %zmm10
	vpmulhw	%zmm11, %zmm3, %zmm11
	vpmullw	%zmm3, %zmm10, %zmm10
	vpbroadcastw	22+biz(%rip), %zmm3
	vpsubw	%zmm0, %zmm5, %zmm5
	vpsubw	%zmm7, %zmm9, %zmm0
	vmovdqa32	448+ixI(%rip), %zmm7
	vpbroadcastw	8+biz(%rip), %zmm9
	vpermi2d	%zmm5, %zmm0, %zmm4
	vpermt2d	%zmm5, %zmm7, %zmm0
	vpsubw	%zmm4, %zmm0, %zmm5
	vpaddw	%zmm4, %zmm0, %zmm0
	vmovdqa32	512+ixI(%rip), %zmm4
	vpmulhw	%zmm15, %zmm10, %zmm10
	vpmulhw	384+liz(%rip), %zmm5, %zmm7
	vpmullw	448+liz(%rip), %zmm5, %zmm5
	vpmulhw	%zmm15, %zmm5, %zmm5
	vpsubw	%zmm5, %zmm7, %zmm5
	vmovdqa32	576+ixI(%rip), %zmm7
	vpermi2d	%zmm5, %zmm0, %zmm4
	vpermt2d	%zmm5, %zmm7, %zmm0
	vpsubw	%zmm6, %zmm2, %zmm5
	vpaddw	%zmm2, %zmm6, %zmm7
	vpbroadcastw	20+biz(%rip), %zmm2
	vpmullw	%zmm5, %zmm3, %zmm3
	vpaddw	%zmm1, %zmm8, %zmm6
	vpsubw	%zmm8, %zmm1, %zmm1
	vpbroadcastw	24+biz(%rip), %zmm8
	vpmulhw	%zmm2, %zmm5, %zmm2
	vpbroadcastw	26+biz(%rip), %zmm5
	vpaddw	%zmm12, %zmm7, %zmm14
	vpsubw	%zmm12, %zmm7, %zmm7
	vpmulhw	%zmm8, %zmm1, %zmm8
	vpmulhw	%zmm9, %zmm7, %zmm13
	vpmullw	%zmm1, %zmm5, %zmm5
	vpsubw	%zmm4, %zmm0, %zmm1
	vpmulhw	%zmm15, %zmm3, %zmm3
	vpmulhw	%zmm15, %zmm5, %zmm5
	vpsubw	%zmm3, %zmm2, %zmm2
	vpaddw	%zmm4, %zmm0, %zmm3
	vpbroadcastw	30+biz(%rip), %zmm0
	vpbroadcastw	28+biz(%rip), %zmm4
	vpsubw	%zmm10, %zmm2, %zmm12
	vpmullw	%zmm1, %zmm0, %zmm0
	vpmulhw	%zmm4, %zmm1, %zmm4
	vpsubw	%zmm11, %zmm2, %zmm1
	vpaddw	%zmm10, %zmm1, %zmm1
	vpbroadcastw	14+biz(%rip), %zmm10
	vpaddw	%zmm6, %zmm3, %zmm2
	vpmulhw	%zmm9, %zmm1, %zmm9
	vpsubw	%zmm6, %zmm3, %zmm3
	vpaddw	%zmm11, %zmm12, %zmm12
	vpmulhw	%zmm15, %zmm0, %zmm0
	vpsubw	%zmm0, %zmm4, %zmm4
	vpbroadcastw	10+biz(%rip), %zmm0
	vpmullw	%zmm7, %zmm0, %zmm7
	vpmullw	%zmm0, %zmm1, %zmm1
	vpbroadcastw	12+biz(%rip), %zmm0
	vpmulhw	%zmm0, %zmm3, %zmm11
	vpmullw	%zmm10, %zmm3, %zmm3
	vpmulhw	%zmm15, %zmm7, %zmm7
	vpmulhw	%zmm15, %zmm1, %zmm1
	vpmulhw	%zmm15, %zmm3, %zmm6
	vpsubw	%zmm6, %zmm11, %zmm3
	vpsubw	%zmm5, %zmm4, %zmm6
	vpbroadcastw	2+fin(%rip), %zmm11
	vpsubw	%zmm8, %zmm4, %zmm4
	vpaddw	%zmm8, %zmm6, %zmm6
	vpaddw	%zmm5, %zmm4, %zmm4
	vpbroadcastw	fin(%rip), %zmm5
	vpaddw	%zmm14, %zmm2, %zmm8
	vpmullw	%zmm4, %zmm10, %zmm10
	vpmulhw	%zmm0, %zmm4, %zmm0
	vpsubw	%zmm14, %zmm2, %zmm2
	vpmulhw	%zmm15, %zmm10, %zmm10
	vpsubw	%zmm10, %zmm0, %zmm4
	vpbroadcastw	2+finz(%rip), %zmm10
	vpmulhw	%zmm5, %zmm8, %zmm0
	vmovdqa64	%zmm4, -64(%rsp)
	vpbroadcastw	finz(%rip), %zmm4
	vpmullw	%zmm8, %zmm11, %zmm8
	vpmulhw	%zmm4, %zmm2, %zmm14
	vpmullw	%zmm2, %zmm10, %zmm2
	vpmulhw	%zmm15, %zmm8, %zmm8
	vpmulhw	%zmm15, %zmm2, %zmm2
	vpsubw	%zmm8, %zmm0, %zmm8
	vpsubw	%zmm2, %zmm14, %zmm2
	vpaddw	%zmm15, %zmm8, %zmm14
	vpminuw	%zmm14, %zmm8, %zmm8
	vpaddw	%zmm15, %zmm2, %zmm14
	vpminuw	%zmm14, %zmm2, %zmm2
	vmovdqu64	%zmm8, (%rdi)
	vpaddw	%zmm12, %zmm6, %zmm8
	vmovdqu64	%zmm2, 256(%rdi)
	vpmulhw	%zmm5, %zmm8, %zmm2
	vpmullw	%zmm8, %zmm11, %zmm8
	vpsubw	%zmm12, %zmm6, %zmm6
	vpmulhw	%zmm15, %zmm8, %zmm8
	vpsubw	%zmm8, %zmm2, %zmm2
	vpmulhw	%zmm4, %zmm6, %zmm8
	vpmullw	%zmm6, %zmm10, %zmm6
	vpmulhw	%zmm15, %zmm6, %zmm6
	vpsubw	%zmm6, %zmm8, %zmm6
	vpaddw	%zmm15, %zmm2, %zmm8
	vpminuw	%zmm8, %zmm2, %zmm2
	vpaddw	%zmm15, %zmm6, %zmm8
	vmovdqu64	%zmm2, 64(%rdi)
	vpsubw	%zmm7, %zmm3, %zmm2
	vpminuw	%zmm8, %zmm6, %zmm6
	vpaddw	%zmm13, %zmm2, %zmm2
	vmovdqu64	%zmm6, 320(%rdi)
	vpsubw	%zmm13, %zmm3, %zmm3
	vpmulhw	%zmm5, %zmm2, %zmm6
	vpmullw	%zmm2, %zmm11, %zmm2
	vpaddw	%zmm7, %zmm3, %zmm3
	vmovdqa64	-64(%rsp), %zmm7
	vpsubw	%zmm9, %zmm7, %zmm0
	vpaddw	%zmm1, %zmm0, %zmm0
	vpmulhw	%zmm15, %zmm2, %zmm2
	vpsubw	%zmm2, %zmm6, %zmm2
	vpmulhw	%zmm4, %zmm3, %zmm6
	vpmullw	%zmm3, %zmm10, %zmm3
	vpmulhw	%zmm4, %zmm0, %zmm4
	vpmullw	%zmm10, %zmm0, %zmm0
	vpmulhw	%zmm15, %zmm3, %zmm3
	vpmulhw	%zmm15, %zmm0, %zmm0
	vpsubw	%zmm3, %zmm6, %zmm3
	vpaddw	%zmm15, %zmm2, %zmm6
	vpminuw	%zmm6, %zmm2, %zmm2
	vpsubw	%zmm0, %zmm4, %zmm4
	vmovdqu64	%zmm2, 128(%rdi)
	vpsubw	%zmm1, %zmm7, %zmm2
	vpaddw	%zmm15, %zmm3, %zmm6
	vpaddw	%zmm9, %zmm2, %zmm2
	vpminuw	%zmm6, %zmm3, %zmm3
	vpmulhw	%zmm5, %zmm2, %zmm5
	vpmullw	%zmm11, %zmm2, %zmm2
	vmovdqu64	%zmm3, 384(%rdi)
	vpmulhw	%zmm15, %zmm2, %zmm2
	vpsubw	%zmm2, %zmm5, %zmm5
	vpaddw	%zmm15, %zmm5, %zmm0
	vpminuw	%zmm0, %zmm5, %zmm5
	vpaddw	%zmm15, %zmm4, %zmm0
	vpminuw	%zmm0, %zmm4, %zmm4
	vmovdqu64	%zmm5, 192(%rdi)
	vmovdqu64	%zmm4, 448(%rdi)
	vzeroupper
	leave
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE6479:
	.size	intt, .-intt
	.p2align 4
	.globl	enc
	.type	enc, @function
enc:
.LFB6483:
	.cfi_startproc
	endbr64
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	leaq	yh(%rip), %r15
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	leaq	y(%rip), %r14
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	leaq	Bb(%rip), %r13
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	leaq	A(%rip), %r12
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	xorl	%ebx, %ebx
	subq	$536, %rsp
	.cfi_def_cfa_offset 592
	movq	%fs:40, %rax
	movq	%rax, 520(%rsp)
	xorl	%eax, %eax
.L42:
	leaq	(%r15,%rbx), %rbp
	leaq	(%r14,%rbx), %rsi
	movq	%rbp, %rdi
	call	ntt
	leaq	0(%r13,%rbx), %rsi
	leaq	(%r12,%rbx), %rdi
	movq	%rbp, %rdx
	call	prep
	addq	$512, %rbx
	cmpq	$1536, %rbx
	jne	.L42
	leaq	MT(%rip), %r9
	leaq	o(%rip), %r10
	movq	%rsp, %r11
	leaq	6144(%r9), %rbx
	.p2align 4,,10
	.p2align 3
.L43:
	movq	%r9, %rsi
	movq	%r11, %rdi
	addq	$1536, %r9
	call	row.constprop.1
	movq	%r10, %rdi
	movq	%r11, %rsi
	addq	$512, %r10
	call	intt
	cmpq	%r9, %rbx
	jne	.L43
	movq	520(%rsp), %rax
	subq	%fs:40, %rax
	jne	.L49
	addq	$536, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%rbp
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	ret
.L49:
	.cfi_restore_state
	call	__stack_chk_fail@PLT
	.cfi_endproc
.LFE6483:
	.size	enc, .-enc
	.section	.rodata.str1.1,"aMS",@progbits,1
.LC20:
	.string	"ntt bad %d\n"
.LC22:
	.string	"enc bad %d\n"
.LC25:
	.string	"ntt(yh[0],y[0])"
.LC26:
	.string	"%-6s %.1f ns\n"
.LC27:
	.string	"prep(A[0],Bb[0],yh[0])"
	.section	.rodata.str1.8,"aMS",@progbits,1
	.align 8
.LC28:
	.string	"row(o[0],(int16_t*)MT[0],256,(int16_t*)A,(int16_t*)Bb,K)"
	.section	.rodata.str1.1
.LC29:
	.string	"intt(o[0],o[0])"
.LC30:
	.string	"enc()"
	.section	.text.startup,"ax",@progbits
	.p2align 4
	.globl	main
	.type	main, @function
main:
.LFB6484:
	.cfi_startproc
	endbr64
	leaq	8(%rsp), %r10
	.cfi_def_cfa 10, 0
	andq	$-32, %rsp
	pushq	-8(%r10)
	pushq	%rbp
	movq	%rsp, %rbp
	.cfi_escape 0x10,0x6,0x2,0x76,0
	pushq	%r15
	pushq	%r14
	pushq	%r13
	pushq	%r12
	pushq	%r10
	.cfi_escape 0xf,0x3,0x76,0x58,0x6
	.cfi_escape 0x10,0xf,0x2,0x76,0x78
	.cfi_escape 0x10,0xe,0x2,0x76,0x70
	.cfi_escape 0x10,0xd,0x2,0x76,0x68
	.cfi_escape 0x10,0xc,0x2,0x76,0x60
	pushq	%rbx
	subq	$4096, %rsp
	orq	$0, (%rsp)
	subq	$224, %rsp
	.cfi_escape 0x10,0x3,0x2,0x76,0x50
	xorl	%esi, %esi
	leaq	Z(%rip), %r12
	movabsq	$-7098311552544889041, %rdi
	movq	%fs:40, %rax
	movq	%rax, -56(%rbp)
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L51:
	movl	%esi, %r9d
	movl	%esi, %eax
	xorl	%r8d, %r8d
	movl	$1, %edx
	sarl	$6, %eax
	andl	$8, %r9d
	orl	%eax, %r9d
	movl	%esi, %eax
	sall	$6, %eax
	andl	$64, %eax
	orl	%eax, %r9d
	movl	%esi, %eax
	sall	$4, %eax
	andl	$32, %eax
	orl	%eax, %r9d
	leal	0(,%rsi,4), %eax
	andl	$16, %eax
	orl	%eax, %r9d
	movl	%esi, %eax
	shrl	$2, %eax
	andl	$4, %eax
	orl	%eax, %r9d
	movl	%esi, %eax
	shrl	$4, %eax
	andl	$2, %eax
	orl	%eax, %r9d
	je	.L54
	.p2align 4,,10
	.p2align 3
.L52:
	movq	%rdx, %rcx
	incl	%r8d
	salq	$4, %rcx
	addq	%rdx, %rcx
	movq	%rcx, %rax
	imulq	%rdi
	movq	%rcx, %rax
	sarq	$63, %rax
	addq	%rcx, %rdx
	sarq	$11, %rdx
	subq	%rax, %rdx
	imulq	$3329, %rdx, %rax
	subq	%rax, %rcx
	movq	%rcx, %rdx
	cmpl	%r9d, %r8d
	jne	.L52
.L54:
	movl	%edx, (%r12,%rsi,4)
	incq	%rsi
	cmpq	$128, %rsi
	jne	.L51
	movslq	4+Z(%rip), %rax
	movabsq	$-7098311552544889041, %r14
	movslq	12+Z(%rip), %rsi
	leaq	-3152(%rbp), %rbx
	movslq	16+Z(%rip), %r8
	movslq	20+Z(%rip), %r9
	leaq	-3088(%rbp), %r15
	leaq	-4224(%rbp), %r13
	movslq	24+Z(%rip), %r10
	movslq	28+Z(%rip), %r11
	movl	%eax, -4300(%rbp)
	vmovdqa	.LC7(%rip), %ymm5
	vmovdqa	.LC8(%rip), %ymm4
	movq	%rax, -4272(%rbp)
	salq	$16, %rax
	movq	%rax, %rcx
	imulq	%r14
	vmovdqa	.LC9(%rip), %ymm3
	vmovdqa	%ymm5, -4176(%rbp)
	vmovdqa	%ymm4, -4144(%rbp)
	leaq	(%rdx,%rcx), %rax
	movq	%rcx, %rdx
	sarq	$63, %rdx
	sarq	$11, %rax
	subq	%rdx, %rax
	imulq	$3329, %rax, %rdx
	movq	%rcx, %rax
	movslq	8+Z(%rip), %rcx
	subq	%rdx, %rax
	leaq	3329(%rax), %rdx
	cmovs	%rdx, %rax
	cmpq	$1664, %rax
	leaq	-3329(%rax), %rdx
	cmovg	%rdx, %rax
	salq	$16, %rcx
	imulw	$-3327, %ax, %di
	movzwl	%ax, %eax
	sall	$16, %edi
	orl	%eax, %edi
	movq	%rcx, %rax
	imulq	%r14
	movl	%edi, 4+bz(%rip)
	movl	%edi, 4+biz(%rip)
	leaq	(%rdx,%rcx), %rax
	movq	%rcx, %rdx
	sarq	$63, %rdx
	sarq	$11, %rax
	subq	%rdx, %rax
	imulq	$3329, %rax, %rdx
	movq	%rcx, %rax
	subq	%rdx, %rax
	leaq	3329(%rax), %rdx
	cmovs	%rdx, %rax
	cmpq	$1664, %rax
	leaq	-3329(%rax), %rdx
	cmovg	%rdx, %rax
	salq	$16, %rsi
	imulw	$-3327, %ax, %cx
	movzwl	%ax, %eax
	sall	$16, %ecx
	orl	%eax, %ecx
	movq	%rsi, %rax
	imulq	%r14
	movl	%ecx, 8+bz(%rip)
	movl	%ecx, 12+biz(%rip)
	leaq	(%rdx,%rsi), %rax
	movq	%rsi, %rdx
	sarq	$63, %rdx
	sarq	$11, %rax
	subq	%rdx, %rax
	imulq	$3329, %rax, %rdx
	movq	%rsi, %rax
	subq	%rdx, %rax
	leaq	3329(%rax), %rdx
	cmovs	%rdx, %rax
	cmpq	$1664, %rax
	leaq	-3329(%rax), %rdx
	cmovg	%rdx, %rax
	salq	$16, %r8
	imulw	$-3327, %ax, %si
	movzwl	%ax, %eax
	sall	$16, %esi
	orl	%eax, %esi
	movq	%r8, %rax
	imulq	%r14
	movl	%esi, 12+bz(%rip)
	movl	%esi, 8+biz(%rip)
	leaq	lz(%rip), %rsi
	leaq	(%rdx,%r8), %rax
	movq	%r8, %rdx
	sarq	$63, %rdx
	sarq	$11, %rax
	subq	%rdx, %rax
	imulq	$3329, %rax, %rdx
	movq	%r8, %rax
	subq	%rdx, %rax
	leaq	3329(%rax), %rdx
	cmovs	%rdx, %rax
	cmpq	$1664, %rax
	leaq	-3329(%rax), %rdx
	cmovg	%rdx, %rax
	salq	$16, %r9
	imulw	$-3327, %ax, %r8w
	movzwl	%ax, %eax
	sall	$16, %r8d
	orl	%eax, %r8d
	movq	%r9, %rax
	imulq	%r14
	movl	%r8d, 16+bz(%rip)
	movl	%r8d, 28+biz(%rip)
	leaq	(%rdx,%r9), %rax
	movq	%r9, %rdx
	sarq	$63, %rdx
	sarq	$11, %rax
	subq	%rdx, %rax
	imulq	$3329, %rax, %rdx
	movq	%r9, %rax
	subq	%rdx, %rax
	leaq	3329(%rax), %rdx
	cmovs	%rdx, %rax
	cmpq	$1664, %rax
	leaq	-3329(%rax), %rdx
	cmovg	%rdx, %rax
	salq	$16, %r10
	imulw	$-3327, %ax, %r9w
	movzwl	%ax, %eax
	sall	$16, %r9d
	orl	%eax, %r9d
	movq	%r10, %rax
	imulq	%r14
	movl	%r9d, 20+bz(%rip)
	movl	%r9d, 24+biz(%rip)
	leaq	(%rdx,%r10), %rax
	movq	%r10, %rdx
	sarq	$63, %rdx
	sarq	$11, %rax
	subq	%rdx, %rax
	imulq	$3329, %rax, %rdx
	movq	%r10, %rax
	subq	%rdx, %rax
	leaq	3329(%rax), %rdx
	cmovs	%rdx, %rax
	cmpq	$1664, %rax
	leaq	-3329(%rax), %rdx
	cmovg	%rdx, %rax
	salq	$16, %r11
	imulw	$-3327, %ax, %r10w
	movzwl	%ax, %eax
	sall	$16, %r10d
	orl	%eax, %r10d
	movq	%r11, %rax
	imulq	%r14
	movl	%r10d, 24+bz(%rip)
	movl	%r10d, 20+biz(%rip)
	movq	%rsi, %r10
	leaq	(%rdx,%r11), %rax
	movq	%r11, %rdx
	sarq	$63, %rdx
	sarq	$11, %rax
	subq	%rdx, %rax
	imulq	$3329, %rax, %rdx
	movq	%r11, %rax
	subq	%rdx, %rax
	leaq	3329(%rax), %rdx
	cmovs	%rdx, %rax
	cmpq	$1664, %rax
	leaq	-3329(%rax), %rdx
	cmovg	%rdx, %rax
	xorl	%r8d, %r8d
	movq	%r8, %r9
	imulw	$-3327, %ax, %dx
	movzwl	%ax, %eax
	sall	$16, %edx
	orl	%edx, %eax
	movl	%eax, 28+bz(%rip)
	movl	%eax, 16+biz(%rip)
	movl	$-1044, %eax
	vpbroadcastw	%eax, %ymm1
	movl	$-20, %eax
	vpbroadcastw	%eax, %ymm0
	leaq	liz(%rip), %rax
	vmovdqa	%ymm1, R1(%rip)
	vmovdqa	%ymm0, 64+R1(%rip)
	vmovdqa	%ymm0, 96+R1(%rip)
	vmovdqa	%ymm1, 32+R1(%rip)
	vmovdqa	%ymm3, -4112(%rbp)
	vmovdqa	.LC10(%rip), %ymm2
	vmovdqa	.LC11(%rip), %xmm0
	movq	%rax, -4264(%rbp)
	leaq	-4176(%rbp), %rax
	movq	%rax, -4296(%rbp)
	movq	%rax, %r8
	movq	%rbx, -4248(%rbp)
	movq	%r15, -4280(%rbp)
	movq	%r13, %r15
	vmovdqa	%ymm2, -4080(%rbp)
	vmovdqa	%xmm0, -4224(%rbp)
.L81:
	movl	(%r15,%r9,4), %esi
	movslq	%r9d, %r11
	xorl	%edx, %edx
	xorl	%eax, %eax
	movl	%esi, %edi
	shrl	$31, %edi
	addl	%esi, %edi
	sarl	%edi
	.p2align 4,,10
	.p2align 3
.L70:
	testl	%eax, %edi
	jne	.L69
	movslq	%edx, %rcx
	leal	(%rdi,%rax), %ebx
	movl	%eax, -3152(%rbp,%rcx,4)
	leal	16(%rdx), %ecx
	incl	%edx
	movslq	%ecx, %rcx
	movl	%ebx, -3152(%rbp,%rcx,4)
.L69:
	incl	%eax
	cmpl	$32, %eax
	jne	.L70
	movq	%r10, -4256(%rbp)
	movl	-4176(%rbp), %ebx
	xorl	%edi, %edi
	addq	%r11, %r11
	movq	-4248(%rbp), %r13
	.p2align 4,,10
	.p2align 3
.L73:
	movl	0(%r13,%rdi,4), %r10d
	movl	%edi, %edx
	movl	$1, %eax
	xorl	%ecx, %ecx
	cmpl	%r10d, %ebx
	je	.L75
	.p2align 4,,10
	.p2align 3
.L72:
	movq	%rax, %rcx
	incq	%rax
	cmpl	%r10d, -4(%r8,%rax,4)
	jne	.L72
.L75:
	movl	%edx, %r10d
	sarl	$4, %edx
	incq	%rdi
	movslq	%edx, %rax
	andl	$15, %r10d
	leaq	ixA(%rip), %rdx
	addq	%r11, %rax
	salq	$4, %rax
	addq	%r10, %rax
	movl	%ecx, (%rdx,%rax,4)
	cmpq	$32, %rdi
	jne	.L73
	movl	$128, %eax
	xorl	%edx, %edx
	movq	-4256(%rbp), %r10
	movq	-4264(%rbp), %rcx
	idivl	%esi
	movq	%r9, -4312(%rbp)
	movq	%r8, -4328(%rbp)
	movq	%r15, -4320(%rbp)
	movq	-4280(%rbp), %r15
	movq	%r10, -4288(%rbp)
	xorl	%edx, %edx
	movl	%eax, %r13d
	leal	(%rsi,%rsi), %eax
	movl	%eax, -4256(%rbp)
	movl	$256, %eax
	idivl	%esi
	movq	%r10, %rsi
	movq	%rcx, %rdx
	movq	%rsi, %rcx
	leal	-1(%rax), %ebx
	xorl	%eax, %eax
	movl	%eax, %r10d
.L74:
	movl	%r10d, -4336(%rbp)
	movl	%r10d, %r11d
	movq	-4248(%rbp), %r9
	movq	%rdx, %r8
	movq	%rcx, -4344(%rbp)
	sall	$5, %r11d
	movq	%rcx, %rdi
	movq	%rdx, -4352(%rbp)
	.p2align 4,,10
	.p2align 3
.L80:
	movl	(%r9), %eax
	addl	%r11d, %eax
	addl	%eax, %eax
	cltd
	idivl	-4256(%rbp)
	movl	%eax, %esi
	leal	0(%r13,%rax), %eax
	cltq
	movslq	(%r12,%rax,4), %r10
	salq	$16, %r10
	movq	%r10, %rax
	imulq	%r14
	movq	%r10, %rax
	sarq	$63, %rax
	leaq	(%rdx,%r10), %rcx
	sarq	$11, %rcx
	subq	%rax, %rcx
	imulq	$3329, %rcx, %rax
	movq	%r10, %rcx
	subq	%rax, %rcx
	leaq	3329(%rcx), %rax
	cmovs	%rax, %rcx
	cmpq	$1664, %rcx
	leaq	-3329(%rcx), %rax
	cmovg	%rax, %rcx
	movl	%ebx, %eax
	subl	%esi, %eax
	cltq
	imulw	$-3327, %cx, %r10w
	movw	%cx, (%rdi)
	movslq	(%r12,%rax,4), %rsi
	movw	%cx, 2(%rdi)
	salq	$16, %rsi
	movw	%r10w, 64(%rdi)
	movq	%rsi, %rax
	movw	%r10w, 66(%rdi)
	imulq	%r14
	leaq	(%rdx,%rsi), %rax
	movq	%rsi, %rdx
	sarq	$63, %rdx
	sarq	$11, %rax
	subq	%rdx, %rax
	imulq	$3329, %rax, %rdx
	movq	%rsi, %rax
	subq	%rdx, %rax
	leaq	3329(%rax), %rdx
	cmovs	%rdx, %rax
	cmpq	$1664, %rax
	leaq	-3329(%rax), %rdx
	cmovg	%rdx, %rax
	addq	$4, %r9
	addq	$4, %rdi
	addq	$4, %r8
	vmovd	%eax, %xmm1
	imulw	$-3327, %ax, %ax
	vpshuflw	$0, %xmm1, %xmm1
	vmovd	%xmm1, -4(%r8)
	vmovd	%eax, %xmm0
	vpshuflw	$0, %xmm0, %xmm0
	vmovd	%xmm0, 60(%r8)
	cmpq	%r9, %r15
	jne	.L80
	movl	-4336(%rbp), %r10d
	movq	-4344(%rbp), %rcx
	movq	-4352(%rbp), %rdx
	incl	%r10d
	subq	$-128, %rcx
	subq	$-128, %rdx
	cmpl	$4, %r10d
	jne	.L74
	movq	-4312(%rbp), %r9
	movq	-4288(%rbp), %r10
	vmovdqu64	-3152(%rbp), %zmm7
	vmovdqu64	-3088(%rbp), %zmm6
	incq	%r9
	addq	$512, -4264(%rbp)
	movq	-4320(%rbp), %r15
	addq	$512, %r10
	movq	-4328(%rbp), %r8
	vmovdqu64	%zmm7, -4176(%rbp)
	vmovdqu64	%zmm6, -4112(%rbp)
	cmpq	$4, %r9
	jne	.L81
	movl	-4176(%rbp), %edi
	movq	-4296(%rbp), %rsi
	movq	%r15, %r13
	xorl	%edx, %edx
.L82:
	movl	$1, %eax
	xorl	%ecx, %ecx
	cmpl	%edx, %edi
	je	.L85
	.p2align 4,,10
	.p2align 3
.L83:
	movq	%rax, %rcx
	incq	%rax
	cmpl	%edx, -4(%rsi,%rax,4)
	jne	.L83
.L85:
	movl	%edx, %eax
	movl	%edx, %r8d
	leaq	ixA(%rip), %rbx
	incl	%edx
	sarl	$4, %eax
	andl	$15, %r8d
	cltq
	salq	$4, %rax
	leaq	128(%r8,%rax), %rax
	movl	%ecx, (%rbx,%rax,4)
	cmpl	$32, %edx
	jne	.L82
	vmovdqa	%ymm5, -2640(%rbp)
	xorl	%r9d, %r9d
	vmovdqa	%ymm4, -2608(%rbp)
	vmovdqa	%ymm3, -2576(%rbp)
	vmovdqa	%ymm2, -2544(%rbp)
.L88:
	movl	0(%r13,%r9,4), %eax
	movslq	%r9d, %rdi
	xorl	%ecx, %ecx
	salq	$5, %rdi
	movl	%eax, %esi
	shrl	$31, %esi
	addl	%eax, %esi
	xorl	%eax, %eax
	sarl	%esi
	.p2align 4,,10
	.p2align 3
.L87:
	testl	%eax, %esi
	jne	.L86
	movslq	%ecx, %rdx
	leal	(%rsi,%rax), %r8d
	addq	%rdi, %rdx
	movl	%eax, -3152(%rbp,%rdx,4)
	leal	16(%rcx), %edx
	incl	%ecx
	movslq	%edx, %rdx
	addq	%rdi, %rdx
	movl	%r8d, -3152(%rbp,%rdx,4)
.L86:
	incl	%eax
	cmpl	$32, %eax
	jne	.L87
	incq	%r9
	cmpq	$4, %r9
	jne	.L88
	movq	.LC13(%rip), %rax
	vmovdqa	.LC12(%rip), %xmm0
	xorl	%edi, %edi
	leaq	ixI(%rip), %rbx
	movq	%rax, -4192(%rbp)
	leaq	-4208(%rbp), %rax
	vmovdqa	%xmm0, -4208(%rbp)
.L89:
	movslq	(%rax), %r8
	movslq	4(%rax), %r11
	movslq	%edi, %r10
	xorl	%r9d, %r9d
	movq	-4248(%rbp), %rsi
	incl	%edi
	addq	%r10, %r10
	salq	$7, %r8
	salq	$7, %r11
	movl	-3152(%rbp,%r8), %r13d
	addq	%rsi, %r11
	addq	%rsi, %r8
	.p2align 4,,10
	.p2align 3
.L94:
	movl	(%r11,%r9,4), %esi
	movl	%r9d, %ecx
	movl	$1, %edx
	cmpl	%esi, %r13d
	je	.L209
	.p2align 4,,10
	.p2align 3
.L90:
	movq	%rdx, %r14
	incq	%rdx
	cmpl	%esi, -4(%r8,%rdx,4)
	jne	.L90
	movl	%r14d, %esi
.L92:
	movl	%ecx, %r14d
	sarl	$4, %ecx
	incq	%r9
	movslq	%ecx, %rdx
	andl	$15, %r14d
	addq	%r10, %rdx
	salq	$4, %rdx
	addq	%r14, %rdx
	movl	%esi, (%rbx,%rdx,4)
	cmpq	$32, %r9
	jne	.L94
	addq	$4, %rax
	cmpl	$5, %edi
	jne	.L89
	movl	$-1044, %eax
	movl	$-1044, %edx
	movl	$-1044, %ecx
	movl	$-1044, %esi
	movw	%ax, gam(%rip)
	movl	$-1044, %eax
	movl	$-1044, %edi
	movl	$-1044, %r8d
	movw	%ax, 52+gam(%rip)
	movl	$-1044, %eax
	movl	$-1044, %r9d
	movl	$-1044, %r10d
	movw	%ax, 56+gam(%rip)
	movl	$-1044, %eax
	movl	$-1044, %r11d
	movl	$-1044, %ebx
	movw	%ax, 60+gam(%rip)
	movl	$-1044, %eax
	movl	$-1044, %r13d
	movl	$-1044, %r14d
	movw	%ax, 128+gam(%rip)
	movl	$-1044, %eax
	movl	$-1044, %r15d
	movw	%ax, 132+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 184+gam(%rip)
	movl	$-1044, %eax
	movw	%dx, 4+gam(%rip)
	movl	$-1044, %edx
	movw	%cx, 8+gam(%rip)
	movl	$-1044, %ecx
	movw	%si, 12+gam(%rip)
	movl	$-1044, %esi
	movw	%di, 16+gam(%rip)
	movl	$-1044, %edi
	movw	%r8w, 20+gam(%rip)
	movl	$-1044, %r8d
	movw	%r9w, 24+gam(%rip)
	movl	$-1044, %r9d
	movw	%r10w, 28+gam(%rip)
	movl	$-1044, %r10d
	movw	%r11w, 32+gam(%rip)
	movl	$-1044, %r11d
	movw	%bx, 36+gam(%rip)
	movl	$-1044, %ebx
	movw	%r13w, 40+gam(%rip)
	movl	$-1044, %r13d
	movw	%r14w, 44+gam(%rip)
	movl	$-1044, %r14d
	movw	%r15w, 48+gam(%rip)
	movl	$-1044, %r15d
	movw	%ax, 188+gam(%rip)
	movl	$-1044, %eax
	movw	%dx, 136+gam(%rip)
	movl	$-1044, %edx
	movw	%cx, 140+gam(%rip)
	movl	$-1044, %ecx
	movw	%si, 144+gam(%rip)
	movl	$-1044, %esi
	movw	%di, 148+gam(%rip)
	movl	$-1044, %edi
	movw	%r8w, 152+gam(%rip)
	movl	$-1044, %r8d
	movw	%r9w, 156+gam(%rip)
	movl	$-1044, %r9d
	movw	%r10w, 160+gam(%rip)
	movl	$-1044, %r10d
	movw	%r11w, 164+gam(%rip)
	movl	$-1044, %r11d
	movw	%bx, 168+gam(%rip)
	movl	$-1044, %ebx
	movw	%r13w, 172+gam(%rip)
	movl	$-1044, %r13d
	movw	%r14w, 176+gam(%rip)
	movl	$-1044, %r14d
	movw	%r15w, 180+gam(%rip)
	movl	$-1044, %r15d
	movw	%ax, 256+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 260+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 264+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 316+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 384+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 388+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 392+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 396+gam(%rip)
	movl	$-1044, %eax
	movw	%dx, 268+gam(%rip)
	movl	$-1044, %edx
	movw	%cx, 272+gam(%rip)
	movl	$-1044, %ecx
	movw	%si, 276+gam(%rip)
	movl	$-1044, %esi
	movw	%di, 280+gam(%rip)
	movl	$-1044, %edi
	movw	%r8w, 284+gam(%rip)
	movl	$-1044, %r8d
	movw	%r9w, 288+gam(%rip)
	movl	$-1044, %r9d
	movw	%r10w, 292+gam(%rip)
	movl	$-1044, %r10d
	movw	%r11w, 296+gam(%rip)
	movl	$-1044, %r11d
	movw	%bx, 300+gam(%rip)
	movl	$-1044, %ebx
	movw	%r13w, 304+gam(%rip)
	movl	$-1044, %r13d
	movw	%r14w, 308+gam(%rip)
	movl	$-1044, %r14d
	movw	%r15w, 312+gam(%rip)
	movl	$-1044, %r15d
	movw	%ax, 512+gam(%rip)
	movl	$-1044, %eax
	movw	%dx, 400+gam(%rip)
	movl	$-1044, %edx
	movw	%cx, 404+gam(%rip)
	movl	$-1044, %ecx
	movw	%si, 408+gam(%rip)
	movl	$-1044, %esi
	movw	%di, 412+gam(%rip)
	movl	$-1044, %edi
	movw	%r8w, 416+gam(%rip)
	movl	$-1044, %r8d
	movw	%r9w, 420+gam(%rip)
	movl	$-1044, %r9d
	movw	%r10w, 424+gam(%rip)
	movl	$-1044, %r10d
	movw	%r11w, 428+gam(%rip)
	movl	$-1044, %r11d
	movw	%bx, 432+gam(%rip)
	movl	$-1044, %ebx
	movw	%r13w, 436+gam(%rip)
	movl	$-1044, %r13d
	movw	%r14w, 440+gam(%rip)
	movl	$-1044, %r14d
	movw	%r15w, 444+gam(%rip)
	movl	$-1044, %r15d
	movw	%ax, 516+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 520+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 524+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 528+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 644+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 648+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 652+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 656+gam(%rip)
	movl	$-1044, %eax
	movw	%dx, 532+gam(%rip)
	movl	$-1044, %edx
	movw	%cx, 536+gam(%rip)
	movl	$-1044, %ecx
	movw	%si, 540+gam(%rip)
	movl	$-1044, %esi
	movw	%di, 544+gam(%rip)
	movl	$-1044, %edi
	movw	%r8w, 548+gam(%rip)
	movl	$-1044, %r8d
	movw	%r9w, 552+gam(%rip)
	movl	$-1044, %r9d
	movw	%r10w, 556+gam(%rip)
	movl	$-1044, %r10d
	movw	%r11w, 560+gam(%rip)
	movl	$-1044, %r11d
	movw	%bx, 564+gam(%rip)
	movl	$-1044, %ebx
	movw	%r13w, 568+gam(%rip)
	movl	$-1044, %r13d
	movw	%r14w, 572+gam(%rip)
	movl	$-1044, %r14d
	movw	%r15w, 640+gam(%rip)
	movl	$-1044, %r15d
	movw	%ax, 660+gam(%rip)
	movl	$-1044, %eax
	movw	%dx, 664+gam(%rip)
	movl	$-1044, %edx
	movw	%cx, 668+gam(%rip)
	movl	$-1044, %ecx
	movw	%si, 672+gam(%rip)
	movl	$-1044, %esi
	movw	%di, 676+gam(%rip)
	movl	$-1044, %edi
	movw	%r8w, 680+gam(%rip)
	movl	$-1044, %r8d
	movw	%r9w, 684+gam(%rip)
	movl	$-1044, %r9d
	movw	%r10w, 688+gam(%rip)
	movl	$-1044, %r10d
	movw	%r11w, 692+gam(%rip)
	movl	$-1044, %r11d
	movw	%bx, 696+gam(%rip)
	movl	$-1044, %ebx
	movw	%r13w, 700+gam(%rip)
	movl	$-1044, %r13d
	movw	%r14w, 768+gam(%rip)
	movl	$-1044, %r14d
	movw	%r15w, 772+gam(%rip)
	movl	$-1044, %r15d
	movw	%ax, 776+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 780+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 784+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 788+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 792+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 908+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 912+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 916+gam(%rip)
	movl	$-1044, %eax
	movw	%ax, 920+gam(%rip)
	movl	$-1044, %eax
	movw	%dx, 796+gam(%rip)
	movl	$-1044, %edx
	movw	%cx, 800+gam(%rip)
	movl	$-1044, %ecx
	movw	%si, 804+gam(%rip)
	movl	$-1044, %esi
	movw	%di, 808+gam(%rip)
	movl	$-1044, %edi
	movw	%r8w, 812+gam(%rip)
	movl	$-1044, %r8d
	movw	%r9w, 816+gam(%rip)
	movl	$-1044, %r9d
	movw	%r10w, 820+gam(%rip)
	movl	$-1044, %r10d
	movw	%r11w, 824+gam(%rip)
	movl	$-1044, %r11d
	movw	%bx, 828+gam(%rip)
	movl	$-20, %ebx
	movw	%r13w, 896+gam(%rip)
	movl	$-20, %r13d
	movw	%r14w, 900+gam(%rip)
	movl	$-20, %r14d
	movw	%r15w, 904+gam(%rip)
	movl	$-20, %r15d
	movw	%ax, 924+gam(%rip)
	movl	$-20, %eax
	movw	%dx, 928+gam(%rip)
	movl	$-20, %edx
	movw	%cx, 932+gam(%rip)
	movl	$-20, %ecx
	movw	%si, 936+gam(%rip)
	movl	$-20, %esi
	movw	%di, 940+gam(%rip)
	movl	$-20, %edi
	movw	%r8w, 944+gam(%rip)
	movl	$-20, %r8d
	movw	%r9w, 948+gam(%rip)
	movl	$-20, %r9d
	movw	%r10w, 952+gam(%rip)
	movl	$-20, %r10d
	movw	%r11w, 956+gam(%rip)
	movl	$-20, %r11d
	movw	%bx, 64+gam(%rip)
	movl	$-20, %ebx
	movw	%r13w, 68+gam(%rip)
	movl	$-20, %r13d
	movw	%r14w, 72+gam(%rip)
	movl	$-20, %r14d
	movw	%r15w, 76+gam(%rip)
	movl	$-20, %r15d
	movw	%ax, 80+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 84+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 88+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 92+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 96+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 212+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 216+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 220+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 224+gam(%rip)
	movl	$-20, %eax
	movw	%dx, 100+gam(%rip)
	movl	$-20, %edx
	movw	%cx, 104+gam(%rip)
	movl	$-20, %ecx
	movw	%si, 108+gam(%rip)
	movl	$-20, %esi
	movw	%di, 112+gam(%rip)
	movl	$-20, %edi
	movw	%r8w, 116+gam(%rip)
	movl	$-20, %r8d
	movw	%r9w, 120+gam(%rip)
	movl	$-20, %r9d
	movw	%r10w, 124+gam(%rip)
	movl	$-20, %r10d
	movw	%r11w, 192+gam(%rip)
	movl	$-20, %r11d
	movw	%bx, 196+gam(%rip)
	movl	$-20, %ebx
	movw	%r13w, 200+gam(%rip)
	movl	$-20, %r13d
	movw	%r14w, 204+gam(%rip)
	movl	$-20, %r14d
	movw	%ax, 228+gam(%rip)
	movl	$-20, %eax
	movw	%r15w, 208+gam(%rip)
	movl	$-20, %r15d
	movw	%dx, 232+gam(%rip)
	movl	$-20, %edx
	movw	%cx, 236+gam(%rip)
	movl	$-20, %ecx
	movw	%si, 240+gam(%rip)
	movl	$-20, %esi
	movw	%di, 244+gam(%rip)
	movl	$-20, %edi
	movw	%r8w, 248+gam(%rip)
	movl	$-20, %r8d
	movw	%r9w, 252+gam(%rip)
	movl	$-20, %r9d
	movw	%r10w, 320+gam(%rip)
	movl	$-20, %r10d
	movw	%r11w, 324+gam(%rip)
	movl	$-20, %r11d
	movw	%bx, 328+gam(%rip)
	movl	$-20, %ebx
	movw	%r13w, 332+gam(%rip)
	movl	$-20, %r13d
	movw	%r14w, 336+gam(%rip)
	movl	$-20, %r14d
	movw	%ax, 344+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 348+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 352+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 356+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 360+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 476+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 480+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 484+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 488+gam(%rip)
	movl	$-20, %eax
	movw	%r15w, 340+gam(%rip)
	movl	$-20, %r15d
	movw	%dx, 364+gam(%rip)
	movl	$-20, %edx
	movw	%cx, 368+gam(%rip)
	movl	$-20, %ecx
	movw	%si, 372+gam(%rip)
	movl	$-20, %esi
	movw	%di, 376+gam(%rip)
	movl	$-20, %edi
	movw	%r8w, 380+gam(%rip)
	movl	$-20, %r8d
	movw	%r9w, 448+gam(%rip)
	movl	$-20, %r9d
	movw	%r10w, 452+gam(%rip)
	movl	$-20, %r10d
	movw	%r11w, 456+gam(%rip)
	movl	$-20, %r11d
	movw	%bx, 460+gam(%rip)
	movl	$-20, %ebx
	movw	%r13w, 464+gam(%rip)
	movl	$-20, %r13d
	movw	%ax, 492+gam(%rip)
	movl	$-20, %eax
	movw	%r14w, 468+gam(%rip)
	movl	$-20, %r14d
	movw	%r15w, 472+gam(%rip)
	movl	$-20, %r15d
	movw	%dx, 496+gam(%rip)
	movl	$-20, %edx
	movw	%cx, 500+gam(%rip)
	movl	$-20, %ecx
	movw	%si, 504+gam(%rip)
	movl	$-20, %esi
	movw	%di, 508+gam(%rip)
	movl	$-20, %edi
	movw	%r8w, 576+gam(%rip)
	movl	$-20, %r8d
	movw	%r9w, 580+gam(%rip)
	movl	$-20, %r9d
	movw	%r10w, 584+gam(%rip)
	movl	$-20, %r10d
	movw	%r11w, 588+gam(%rip)
	movl	$-20, %r11d
	movw	%bx, 592+gam(%rip)
	movl	$-20, %ebx
	movw	%r13w, 596+gam(%rip)
	movl	$-20, %r13d
	movw	%ax, 608+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 612+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 616+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 620+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 624+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 740+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 744+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 748+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 752+gam(%rip)
	movl	$-20, %eax
	movw	%r14w, 600+gam(%rip)
	movl	$-20, %r14d
	movw	%r15w, 604+gam(%rip)
	movl	$-20, %r15d
	movw	%dx, 628+gam(%rip)
	movl	$-20, %edx
	movw	%cx, 632+gam(%rip)
	movl	$-20, %ecx
	movw	%si, 636+gam(%rip)
	movl	$-20, %esi
	movw	%di, 704+gam(%rip)
	movl	$-20, %edi
	movw	%r8w, 708+gam(%rip)
	movl	$-20, %r8d
	movw	%r9w, 712+gam(%rip)
	movl	$-20, %r9d
	movw	%r10w, 716+gam(%rip)
	movl	$-20, %r10d
	movw	%r11w, 720+gam(%rip)
	movl	$-20, %r11d
	movw	%bx, 724+gam(%rip)
	movl	$-20, %ebx
	movw	%ax, 756+gam(%rip)
	movl	$-20, %eax
	movw	%r13w, 728+gam(%rip)
	movl	$-20, %r13d
	movw	%r14w, 732+gam(%rip)
	movl	$-20, %r14d
	movw	%r15w, 736+gam(%rip)
	movl	$-20, %r15d
	movw	%dx, 760+gam(%rip)
	movl	$-20, %edx
	movw	%cx, 764+gam(%rip)
	movl	$-20, %ecx
	movw	%si, 832+gam(%rip)
	movl	$-20, %esi
	movw	%di, 836+gam(%rip)
	movl	$-20, %edi
	movw	%r8w, 840+gam(%rip)
	movl	$-20, %r8d
	movw	%r9w, 844+gam(%rip)
	movl	$-20, %r9d
	movw	%r10w, 848+gam(%rip)
	movl	$-20, %r10d
	movw	%r11w, 852+gam(%rip)
	movl	$-20, %r11d
	movw	%bx, 856+gam(%rip)
	movl	$-20, %ebx
	movw	%ax, 872+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 876+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 880+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 884+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 888+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 1004+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 1008+gam(%rip)
	movl	$-20, %eax
	movw	%ax, 1012+gam(%rip)
	movl	$-20, %eax
	movw	%r14w, 864+gam(%rip)
	movl	$-20, %r14d
	movw	%r15w, 868+gam(%rip)
	movl	$-20, %r15d
	movw	%ax, 1016+gam(%rip)
	movl	$-20, %eax
	movw	%dx, 892+gam(%rip)
	movw	%cx, 960+gam(%rip)
	movw	%si, 964+gam(%rip)
	movw	%di, 968+gam(%rip)
	movw	%r8w, 972+gam(%rip)
	movw	%r14w, 996+gam(%rip)
	movw	%r15w, 1000+gam(%rip)
	movw	%ax, 1020+gam(%rip)
	movw	%r13w, 860+gam(%rip)
	movl	$-20, %r13d
	movw	%r9w, 976+gam(%rip)
	leaq	66+gam(%rip), %r9
	movw	%r10w, 980+gam(%rip)
	movabsq	$-7098311552544889041, %r10
	movw	%r11w, 984+gam(%rip)
	movl	$3329, %r11d
	movw	%bx, 988+gam(%rip)
	xorl	%ebx, %ebx
	movw	%r13w, 992+gam(%rip)
	leaq	1024(%r9), %r13
.L93:
	leaq	-64(%r9), %rcx
	movl	%ebx, %esi
	.p2align 4,,10
	.p2align 3
.L98:
	movl	%esi, %eax
	sarl	%eax
	addl	$64, %eax
	cltq
	movslq	(%r12,%rax,4), %rdi
	testb	$1, %sil
	je	.L95
	movq	%r11, %rax
	subq	%rdi, %rax
	movslq	%eax, %rdi
.L95:
	salq	$16, %rdi
	movq	%rdi, %rax
	imulq	%r10
	leaq	(%rdx,%rdi), %rax
	movq	%rdi, %rdx
	sarq	$63, %rdx
	sarq	$11, %rax
	subq	%rdx, %rax
	imulq	$3329, %rax, %rdx
	movq	%rdi, %rax
	subq	%rdx, %rax
	leaq	3329(%rax), %rdx
	cmovs	%rdx, %rax
	cmpq	$1664, %rax
	leaq	-3329(%rax), %rdx
	cmovg	%rdx, %rax
	addq	$4, %rcx
	incl	%esi
	movw	%ax, -4(%rcx)
	imulw	$-3327, %ax, %ax
	movw	%ax, 60(%rcx)
	cmpq	%rcx, %r9
	jne	.L98
	subq	$-128, %r9
	addl	$16, %ebx
	cmpq	%r13, %r9
	jne	.L93
	movq	-4272(%rbp), %rdi
	movabsq	$-7098311552544889041, %rsi
	movl	$-660535903, fin(%rip)
	salq	$9, %rdi
	movq	%rdi, %rax
	imulq	%rsi
	leaq	(%rdx,%rdi), %rax
	movq	%rdi, %rdx
	sarq	$63, %rdx
	sarq	$11, %rax
	subq	%rdx, %rax
	imulq	$3329, %rax, %rax
	subq	%rax, %rdi
	salq	$16, %rdi
	movq	%rdi, %rax
	imulq	%rsi
	leaq	(%rdx,%rdi), %rax
	movq	%rdi, %rdx
	sarq	$63, %rdx
	sarq	$11, %rax
	subq	%rdx, %rax
	imulq	$3329, %rax, %rdx
	movq	%rdi, %rax
	subq	%rdx, %rax
	leaq	3329(%rax), %rdx
	cmovs	%rdx, %rax
	cmpq	$1664, %rax
	leaq	-3329(%rax), %rdx
	cmovg	%rdx, %rax
	xorl	%r13d, %r13d
	imulw	$-3327, %ax, %dx
	movzwl	%ax, %eax
	sall	$16, %edx
	orl	%edx, %eax
	movl	%eax, finz(%rip)
	leaq	MT(%rip), %rax
	movq	%rax, -4288(%rbp)
	leaq	512(%rax), %rbx
	vzeroupper
.L101:
	leaq	1536(%rbx), %r14
.L105:
	leaq	-512(%rbx), %r15
	.p2align 4,,10
	.p2align 3
.L102:
	call	rand@PLT
	addq	$2, %r15
	movslq	%eax, %rdx
	movl	%eax, %ecx
	imulq	$-1652704447, %rdx, %rdx
	sarl	$31, %ecx
	shrq	$32, %rdx
	addl	%eax, %edx
	sarl	$11, %edx
	subl	%ecx, %edx
	imull	$3329, %edx, %edx
	subl	%edx, %eax
	movw	%ax, -2(%r15)
	cmpq	%rbx, %r15
	jne	.L102
	leaq	512(%r15), %rbx
	cmpq	%rbx, %r14
	jne	.L105
	incq	%r13
	cmpq	$4, %r13
	je	.L210
	movq	%r14, %rbx
	jmp	.L101
.L209:
	xorl	%esi, %esi
	jmp	.L92
.L210:
	leaq	y(%rip), %r13
	leaq	512(%r13), %rbx
	leaq	1536(%rbx), %r15
.L104:
	leaq	-512(%rbx), %r14
	.p2align 4,,10
	.p2align 3
.L106:
	call	rand@PLT
	addq	$2, %r14
	movslq	%eax, %rdx
	movl	%eax, %ecx
	imulq	$-1652704447, %rdx, %rdx
	sarl	$31, %ecx
	shrq	$32, %rdx
	addl	%eax, %edx
	sarl	$11, %edx
	subl	%ecx, %edx
	imull	$3329, %edx, %edx
	subl	%edx, %eax
	movw	%ax, -2(%r14)
	cmpq	%rbx, %r14
	jne	.L106
	leaq	512(%r14), %rbx
	cmpq	%rbx, %r15
	jne	.L104
	xorl	%eax, %eax
	movabsq	$-7098311552544889041, %r14
	call	enc
	movl	$20159, %eax
	movq	-4248(%rbp), %r11
	vmovdqa	.LC18(%rip), %ymm8
	vpbroadcastw	%eax, %ymm7
	movl	$3329, %eax
	leaq	yh(%rip), %rsi
	xorl	%edi, %edi
	vpbroadcastw	%eax, %ymm5
	movl	$-1652704447, %eax
	vpcmpeqd	%ymm6, %ymm6, %ymm6
	movq	%r11, %r15
	vpbroadcastd	%eax, %ymm3
	movl	$3329, %eax
	vpbroadcastd	%eax, %ymm4
.L108:
	vmovdqa	0(%r13), %ymm0
	movl	$7, %eax
	movl	$128, %ecx
	movl	$1, %edx
	vpmovsxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpmovsxwd	%xmm0, %ymm0
	vmovdqa	%ymm1, (%r15)
	vmovdqa	%ymm0, 32(%r15)
	vmovdqa	32(%r13), %ymm0
	vpmovsxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpmovsxwd	%xmm0, %ymm0
	vmovdqa	%ymm1, 64(%r15)
	vmovdqa	%ymm0, 96(%r15)
	vmovdqa	64(%r13), %ymm0
	vpmovsxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpmovsxwd	%xmm0, %ymm0
	vmovdqa	%ymm1, 128(%r15)
	vmovdqa	%ymm0, 160(%r15)
	vmovdqa	96(%r13), %ymm0
	vpmovsxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpmovsxwd	%xmm0, %ymm0
	vmovdqa	%ymm1, 192(%r15)
	vmovdqa	%ymm0, 224(%r15)
	vmovdqa	128(%r13), %ymm0
	vpmovsxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpmovsxwd	%xmm0, %ymm0
	vmovdqa	%ymm1, 256(%r15)
	vmovdqa	%ymm0, 288(%r15)
	vmovdqa	160(%r13), %ymm0
	vpmovsxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpmovsxwd	%xmm0, %ymm0
	vmovdqa	%ymm1, 320(%r15)
	vmovdqa	%ymm0, 352(%r15)
	vmovdqa	192(%r13), %ymm0
	vpmovsxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpmovsxwd	%xmm0, %ymm0
	vmovdqa	%ymm1, 384(%r15)
	vmovdqa	%ymm0, 416(%r15)
	vmovdqa	224(%r13), %ymm0
	vpmovsxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpmovsxwd	%xmm0, %ymm0
	vmovdqa	%ymm1, 448(%r15)
	vmovdqa	%ymm0, 480(%r15)
	vmovdqa	256(%r13), %ymm0
	vpmovsxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpmovsxwd	%xmm0, %ymm0
	vmovdqa	%ymm1, 512(%r15)
	vmovdqa	%ymm0, 544(%r15)
	vmovdqa	288(%r13), %ymm0
	vpmovsxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpmovsxwd	%xmm0, %ymm0
	vmovdqa	%ymm1, 576(%r15)
	vmovdqa	%ymm0, 608(%r15)
	vmovdqa	320(%r13), %ymm0
	vpmovsxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpmovsxwd	%xmm0, %ymm0
	vmovdqa	%ymm1, 640(%r15)
	vmovdqa	%ymm0, 672(%r15)
	vmovdqa	352(%r13), %ymm0
	movl	-4300(%rbp), %r9d
	movl	%edi, -4312(%rbp)
	vpmovsxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	movq	%r13, -4320(%rbp)
	movl	%r9d, %ebx
	vpmovsxwd	%xmm0, %ymm0
	vmovdqa	%ymm1, 704(%r15)
	movl	%ecx, %r9d
	movl	%eax, %ecx
	vmovdqa	%ymm0, 736(%r15)
	vmovdqa	384(%r13), %ymm0
	movl	%ebx, %eax
	movq	%rsi, -4328(%rbp)
	vpmovsxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpmovsxwd	%xmm0, %ymm0
	vmovdqa	%ymm1, 768(%r15)
	vmovdqa	%ymm0, 800(%r15)
	vmovdqa	416(%r13), %ymm0
	vpmovsxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpmovsxwd	%xmm0, %ymm0
	vmovdqa	%ymm1, 832(%r15)
	vmovdqa	%ymm0, 864(%r15)
	vmovdqa	448(%r13), %ymm0
	vpmovsxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpmovsxwd	%xmm0, %ymm0
	vmovdqa	%ymm1, 896(%r15)
	vmovdqa	%ymm0, 928(%r15)
	vmovdqa	480(%r13), %ymm0
	vpmovsxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpmovsxwd	%xmm0, %ymm0
	vmovdqa	%ymm1, 960(%r15)
	vmovdqa	%ymm0, 992(%r15)
.L115:
	leal	(%r9,%r9), %r13d
	incl	%edx
	movl	%ecx, -4280(%rbp)
	movl	%r9d, %r10d
	movslq	%r13d, %rsi
	movl	%r13d, -4272(%rbp)
	movslq	%edx, %rbx
	movslq	%r9d, %rdx
	movq	%rsi, -4264(%rbp)
	leaq	(%r15,%rdx,4), %rdi
	xorl	%r11d, %r11d
	xorl	%r8d, %r8d
	movl	%r9d, %ecx
	.p2align 4,,10
	.p2align 3
.L112:
	movl	%r8d, -4256(%rbp)
	movslq	%eax, %r13
	movq	%r11, %rsi
	.p2align 4,,10
	.p2align 3
.L109:
	movslq	(%rdi,%rsi,4), %rax
	imulq	%r13, %rax
	movq	%rax, %r8
	imulq	%r14
	movq	%r8, %rax
	sarq	$63, %rax
	addq	%r8, %rdx
	sarq	$11, %rdx
	subq	%rax, %rdx
	movq	%r8, %rax
	movl	(%r15,%rsi,4), %r8d
	imulq	$3329, %rdx, %rdx
	subq	%rdx, %rax
	subl	%eax, %r8d
	addl	$3329, %r8d
	movslq	%r8d, %rdx
	movl	%r8d, %r9d
	imulq	$-1652704447, %rdx, %rdx
	sarl	$31, %r9d
	shrq	$32, %rdx
	addl	%r8d, %edx
	sarl	$11, %edx
	subl	%r9d, %edx
	imull	$3329, %edx, %edx
	subl	%edx, %r8d
	movl	%r8d, (%rdi,%rsi,4)
	addl	(%r15,%rsi,4), %eax
	movslq	%eax, %rdx
	movl	%eax, %r8d
	imulq	$-1652704447, %rdx, %rdx
	sarl	$31, %r8d
	shrq	$32, %rdx
	addl	%eax, %edx
	sarl	$11, %edx
	subl	%r8d, %edx
	imull	$3329, %edx, %edx
	subl	%edx, %eax
	movl	%eax, (%r15,%rsi,4)
	incq	%rsi
	cmpl	%esi, %r10d
	jg	.L109
	movl	-4272(%rbp), %eax
	movl	-4256(%rbp), %r8d
	movq	-4264(%rbp), %rsi
	addl	%eax, %r8d
	addl	%eax, %r10d
	addq	%rsi, %r11
	cmpl	$255, %r8d
	jg	.L211
	movl	(%r12,%rbx,4), %eax
	incq	%rbx
	jmp	.L112
.L211:
	movl	%ecx, %r9d
	movl	-4280(%rbp), %ecx
	sarl	%r9d
	decl	%ecx
	je	.L111
	movl	%ebx, %edx
	movslq	%ebx, %rbx
	movl	(%r12,%rbx,4), %eax
	jmp	.L115
.L111:
	movl	-4312(%rbp), %edi
	movq	-4320(%rbp), %r13
	xorl	%eax, %eax
	vpxor	%xmm2, %xmm2, %xmm2
	movq	-4328(%rbp), %rsi
.L113:
	vmovdqa	(%rsi,%rax), %ymm0
	vpmulhw	%ymm7, %ymm0, %ymm1
	vpsraw	$15, %ymm0, %ymm9
	vpsraw	$10, %ymm1, %ymm1
	vpsubw	%ymm9, %ymm1, %ymm1
	vpmullw	%ymm5, %ymm1, %ymm1
	vpsubw	%ymm1, %ymm0, %ymm0
	vpaddw	%ymm5, %ymm0, %ymm0
	vpmovsxwd	%xmm0, %ymm1
	vextracti128	$0x1, %ymm0, %xmm0
	vpmovsxwd	%xmm0, %ymm0
	vpsrlq	$32, %ymm0, %ymm10
	vpmuldq	%ymm3, %ymm0, %ymm9
	vpmuldq	%ymm3, %ymm10, %ymm10
	vpermt2d	%ymm10, %ymm8, %ymm9
	vpsrlq	$32, %ymm1, %ymm10
	vpaddd	%ymm0, %ymm9, %ymm9
	vpmuldq	%ymm3, %ymm10, %ymm10
	vpsrad	$11, %ymm9, %ymm9
	vpmulld	%ymm4, %ymm9, %ymm9
	vpsubd	%ymm9, %ymm0, %ymm0
	vpmuldq	%ymm3, %ymm1, %ymm9
	vpcmpeqd	32(%r15,%rax,2), %ymm0, %ymm0
	vpandn	%ymm6, %ymm0, %ymm0
	vpermt2d	%ymm10, %ymm8, %ymm9
	vpaddd	%ymm1, %ymm9, %ymm9
	vpsrad	$11, %ymm9, %ymm9
	vpmulld	%ymm4, %ymm9, %ymm9
	vpsubd	%ymm9, %ymm1, %ymm1
	vpcmpeqd	(%r15,%rax,2), %ymm1, %ymm1
	addq	$32, %rax
	vpandn	%ymm6, %ymm1, %ymm1
	vpsubd	%ymm1, %ymm2, %ymm2
	vpsubd	%ymm0, %ymm2, %ymm2
	cmpq	$512, %rax
	jne	.L113
	vmovdqa	%xmm2, %xmm0
	vextracti128	$0x1, %ymm2, %xmm2
	addq	$512, %r13
	addq	$1024, %r15
	vpaddd	%xmm2, %xmm0, %xmm0
	addq	$512, %rsi
	vpsrldq	$8, %xmm0, %xmm1
	vpaddd	%xmm1, %xmm0, %xmm0
	vpsrldq	$4, %xmm0, %xmm1
	vpaddd	%xmm1, %xmm0, %xmm0
	vmovd	%xmm0, %eax
	addl	%eax, %edi
	leaq	1536+y(%rip), %rax
	cmpq	%r13, %rax
	jne	.L108
	movl	%edi, %edx
	leaq	.LC20(%rip), %rsi
	xorl	%eax, %eax
	movl	$2, %edi
	vzeroupper
	call	__printf_chk@PLT
	movq	-4296(%rbp), %rax
	xorl	%ecx, %ecx
	leaq	o(%rip), %r9
	movl	%ecx, -4300(%rbp)
	movq	-4288(%rbp), %r14
	vpxor	%xmm2, %xmm2, %xmm2
	movabsq	$-7098311552544889041, %rsi
	leaq	1024(%rax), %r13
	movl	$1, %eax
	vpcmpeqd	%ymm1, %ymm1, %ymm1
	movq	%r9, %r11
	movq	%r13, -4312(%rbp)
	vpbroadcastd	%eax, %ymm3
.L128:
	movq	-4296(%rbp), %r9
	movq	%r11, -4328(%rbp)
	xorl	%eax, %eax
	movq	%r14, %r13
	movq	-4248(%rbp), %rbx
	movq	%r14, -4336(%rbp)
	movl	%eax, %r14d
	movq	%r9, -4320(%rbp)
	vmovdqu8	%zmm2, -4176(%rbp)
	vmovdqu8	%zmm2, -4112(%rbp)
	vmovdqu8	%zmm2, -4048(%rbp)
	vmovdqu8	%zmm2, -3984(%rbp)
	vmovdqu8	%zmm2, -3920(%rbp)
	vmovdqu8	%zmm2, -3856(%rbp)
	vmovdqu8	%zmm2, -3792(%rbp)
	vmovdqu8	%zmm2, -3728(%rbp)
	vmovdqu8	%zmm2, -3664(%rbp)
	vmovdqu8	%zmm2, -3600(%rbp)
	vmovdqu8	%zmm2, -3536(%rbp)
	vmovdqu8	%zmm2, -3472(%rbp)
	vmovdqu8	%zmm2, -3408(%rbp)
	vmovdqu8	%zmm2, -3344(%rbp)
	vmovdqu8	%zmm2, -3280(%rbp)
	vmovdqu8	%zmm2, -3216(%rbp)
	.p2align 4,,10
	.p2align 3
.L117:
	movl	%r14d, %eax
	movslq	1024(%rbx), %rdi
	movswq	2(%r13), %rdx
	sarl	%eax
	movslq	4(%rbx), %r15
	movswq	514(%r13), %rcx
	addl	$64, %eax
	movslq	(%rbx), %r10
	movswq	0(%r13), %r11
	movq	%rdi, -4264(%rbp)
	cltq
	movslq	1028(%rbx), %rdi
	movq	%rdx, -4288(%rbp)
	movslq	(%r12,%rax,4), %r8
	movl	$3329, %eax
	movq	%rcx, -4272(%rbp)
	movq	%rdi, -4256(%rbp)
	movq	%rdx, %rdi
	subq	%r8, %rax
	testb	$1, %r14b
	cmovne	%rax, %r8
	imulq	%r15, %rdi
	movswq	512(%r13), %rax
	movq	%rax, -4280(%rbp)
	movq	%rdi, %rax
	movq	%rdi, %rcx
	imulq	%rsi
	leaq	(%rdx,%rdi), %rax
	movq	%rdi, %rdx
	movslq	(%r9), %rdi
	sarq	$63, %rdx
	sarq	$11, %rax
	subq	%rdx, %rax
	imulq	$3329, %rax, %rax
	subq	%rax, %rcx
	movq	%r10, %rax
	imulq	%r11, %rax
	imulq	%r8, %rcx
	addq	%rax, %rdi
	addq	%rcx, %rdi
	movq	%rdi, %rax
	movq	%rdi, %rcx
	imulq	%rsi
	sarq	$63, %rcx
	leaq	(%rdx,%rdi), %rax
	sarq	$11, %rax
	subq	%rcx, %rax
	movq	-4264(%rbp), %rcx
	imulq	$3329, %rax, %rax
	subq	%rax, %rdi
	movq	-4280(%rbp), %rax
	imulq	%rcx, %rax
	movq	-4272(%rbp), %rcx
	addq	%rax, %rdi
	movq	-4256(%rbp), %rax
	imulq	%rax, %rcx
	movq	%rcx, %rax
	imulq	%rsi
	leaq	(%rdx,%rcx), %rax
	movq	%rcx, %rdx
	sarq	$63, %rdx
	sarq	$11, %rax
	subq	%rdx, %rax
	imulq	$3329, %rax, %rax
	subq	%rax, %rcx
	imulq	%r8, %rcx
	addq	%rdi, %rcx
	movq	%rcx, %rax
	movq	%rcx, %r8
	imulq	%rsi
	sarq	$63, %r8
	leaq	(%rdx,%rcx), %rax
	movq	-4288(%rbp), %rdx
	sarq	$11, %rax
	subq	%r8, %rax
	imulq	$3329, %rax, %rax
	incl	%r14d
	addq	$4, %r13
	addq	$8, %rbx
	imulq	%r15, %r11
	movq	-4256(%rbp), %r15
	addq	$8, %r9
	imulq	%rdx, %r10
	subq	%rax, %rcx
	movslq	-4(%r9), %rax
	vmovq	%rcx, %xmm6
	addq	%rax, %r11
	addq	%r11, %r10
	movq	%r10, %rax
	movq	%r10, %rdi
	imulq	%rsi
	sarq	$63, %rdi
	leaq	(%rdx,%r10), %rax
	movq	-4264(%rbp), %rdx
	sarq	$11, %rax
	subq	%rdi, %rax
	movq	-4280(%rbp), %rdi
	imulq	$3329, %rax, %rax
	imulq	%r15, %rdi
	subq	%rax, %r10
	movq	-4272(%rbp), %rax
	addq	%r10, %rdi
	imulq	%rdx, %rax
	addq	%rax, %rdi
	movq	%rdi, %rax
	movq	%rdi, %r8
	imulq	%rsi
	sarq	$63, %r8
	leaq	(%rdx,%rdi), %rax
	sarq	$11, %rax
	subq	%r8, %rax
	imulq	$3329, %rax, %rax
	subq	%rax, %rdi
	vpinsrq	$1, %rdi, %xmm6, %xmm0
	vpmovqd	%xmm0, %xmm0
	vmovq	%xmm0, -8(%r9)
	cmpl	$128, %r14d
	jne	.L117
	movq	-4328(%rbp), %r11
	movq	-4336(%rbp), %r14
	xorl	%r8d, %r8d
	movq	-4296(%rbp), %r9
	movq	%r11, -4256(%rbp)
	.p2align 4,,10
	.p2align 3
.L119:
	movl	%r8d, %eax
	movswq	1024(%r14,%r8,4), %rdi
	movswq	1026(%r14,%r8,4), %r10
	sarl	%eax
	movslq	(%r9), %rbx
	addl	$64, %eax
	cltq
	movslq	(%r12,%rax,4), %r11
	movl	$3329, %eax
	subq	%r11, %rax
	testb	$1, %r8b
	cmovne	%rax, %r11
	movq	-4248(%rbp), %rax
	addq	$8, %r9
	movslq	2052(%rax,%r8,8), %r15
	movslq	2048(%rax,%r8,8), %r13
	movq	%rdi, %rax
	incq	%r8
	movq	%r15, %rcx
	imulq	%r13, %rax
	imulq	%r10, %rcx
	imulq	%r15, %rdi
	addq	%rax, %rbx
	imulq	%r13, %r10
	movq	%rcx, %rax
	imulq	%rsi
	leaq	(%rdx,%rcx), %rax
	movq	%rcx, %rdx
	sarq	$63, %rdx
	sarq	$11, %rax
	subq	%rdx, %rax
	imulq	$3329, %rax, %rax
	subq	%rax, %rcx
	imulq	%r11, %rcx
	addq	%rbx, %rcx
	movq	%rcx, %rax
	movq	%rcx, %r11
	imulq	%rsi
	sarq	$63, %r11
	leaq	(%rdx,%rcx), %rax
	sarq	$11, %rax
	subq	%r11, %rax
	imulq	$3329, %rax, %rax
	subq	%rax, %rcx
	movslq	-4(%r9), %rax
	vmovq	%rcx, %xmm7
	addq	%rax, %rdi
	addq	%rdi, %r10
	movq	%r10, %rax
	imulq	%rsi
	leaq	(%rdx,%r10), %rax
	movq	%r10, %rdx
	sarq	$11, %rax
	sarq	$63, %rdx
	subq	%rdx, %rax
	imulq	$3329, %rax, %rax
	subq	%rax, %r10
	vpinsrq	$1, %r10, %xmm7, %xmm0
	vpmovqd	%xmm0, %xmm0
	vmovq	%xmm0, -8(%r9)
	cmpq	$128, %r8
	jne	.L119
	movq	-4256(%rbp), %r11
	movq	%r14, -4288(%rbp)
	movl	$7, %ecx
	movl	$127, %eax
	movl	$2, %edx
	movq	%r11, -4280(%rbp)
	movl	%ecx, %r11d
.L120:
	leal	(%rdx,%rdx), %r14d
	leal	-1(%rax), %r13d
	movslq	%edx, %r9
	movl	%edx, %ebx
	movslq	%r14d, %rax
	movq	-4296(%rbp), %rdi
	movl	%r14d, -4256(%rbp)
	movslq	%r13d, %r13
	leaq	0(,%rax,4), %r15
	movl	%edx, %eax
	movl	%r11d, -4272(%rbp)
	xorl	%r8d, %r8d
	leaq	(%r9,%rax), %rdx
	negq	%rax
	negq	%r9
	movq	%r15, %r11
	salq	$2, %rax
	leaq	(%rdi,%rdx,4), %r10
	salq	$2, %r9
	movq	%rax, -4264(%rbp)
	.p2align 4,,10
	.p2align 3
.L122:
	leaq	4+Z(%rip), %rax
	movslq	(%rax,%r13,4), %r15
	movq	-4264(%rbp), %rax
	leaq	(%r10,%rax), %rdi
	cmpl	%ebx, %r8d
	jge	.L125
	.p2align 4,,10
	.p2align 3
.L124:
	movl	(%rdi,%r9), %ecx
	movl	(%rdi), %edx
	addq	$4, %rdi
	addl	%ecx, %edx
	movslq	%edx, %rax
	movl	%edx, %r14d
	imulq	$-1652704447, %rax, %rax
	sarl	$31, %r14d
	shrq	$32, %rax
	addl	%edx, %eax
	sarl	$11, %eax
	subl	%r14d, %eax
	imull	$3329, %eax, %eax
	subl	%eax, %edx
	movl	%edx, -4(%rdi,%r9)
	movl	-4(%rdi), %eax
	subl	%ecx, %eax
	leal	3329(%rax), %ecx
	movslq	%ecx, %rcx
	imulq	%r15, %rcx
	movq	%rcx, %rax
	movq	%rcx, %r14
	imulq	%rsi
	sarq	$63, %r14
	leaq	(%rdx,%rcx), %rax
	sarq	$11, %rax
	subq	%r14, %rax
	imulq	$3329, %rax, %rax
	subq	%rax, %rcx
	movl	%ecx, -4(%rdi)
	cmpq	%r10, %rdi
	jne	.L124
.L125:
	movl	-4256(%rbp), %edi
	leaq	-1(%r13), %rax
	addq	%r11, %r10
	addl	%edi, %r8d
	addl	%edi, %ebx
	cmpl	$255, %r8d
	jg	.L212
	movq	%rax, %r13
	jmp	.L122
.L212:
	movl	-4272(%rbp), %r11d
	decl	%r11d
	je	.L206
	movl	%r13d, %eax
	movl	%edi, %edx
	jmp	.L120
.L206:
	movq	-4280(%rbp), %r11
	movq	-4288(%rbp), %r14
	movq	-4320(%rbp), %r8
	movq	-4312(%rbp), %r10
	.p2align 4,,10
	.p2align 3
.L127:
	movslq	(%r8), %rcx
	addq	$4, %r8
	imulq	$3303, %rcx, %rcx
	movq	%rcx, %rax
	imulq	%rsi
	movq	%rcx, %rax
	sarq	$63, %rax
	addq	%rcx, %rdx
	sarq	$11, %rdx
	subq	%rax, %rdx
	imulq	$3329, %rdx, %rdx
	subq	%rdx, %rcx
	movl	%ecx, -4(%r8)
	cmpq	%r10, %r8
	jne	.L127
	vmovdqa	(%r11), %ymm4
	movq	%r10, -4312(%rbp)
	addq	$1536, %r14
	addq	$512, %r11
	vpmovsxwd	%xmm4, %ymm0
	vextracti128	$0x1, %ymm4, %xmm4
	vpmovsxwd	%xmm4, %ymm4
	vpcmpeqd	-4176(%rbp), %ymm0, %ymm0
	vpcmpeqd	-4144(%rbp), %ymm4, %ymm4
	vpandn	%ymm3, %ymm0, %ymm0
	vpandn	%ymm1, %ymm4, %ymm4
	vpsubd	%ymm4, %ymm0, %ymm0
	vmovdqa	-480(%r11), %ymm4
	vpmovsxwd	%xmm4, %ymm5
	vextracti128	$0x1, %ymm4, %xmm4
	vpcmpeqd	-4112(%rbp), %ymm5, %ymm5
	vpmovsxwd	%xmm4, %ymm4
	vpcmpeqd	-4080(%rbp), %ymm4, %ymm4
	vpandn	%ymm1, %ymm5, %ymm5
	vpsubd	%ymm5, %ymm0, %ymm0
	vpandn	%ymm1, %ymm4, %ymm4
	vpsubd	%ymm4, %ymm0, %ymm0
	vmovdqa	-448(%r11), %ymm4
	vpmovsxwd	%xmm4, %ymm5
	vextracti128	$0x1, %ymm4, %xmm4
	vpcmpeqd	-4048(%rbp), %ymm5, %ymm5
	vpmovsxwd	%xmm4, %ymm4
	vpcmpeqd	-4016(%rbp), %ymm4, %ymm4
	vpandn	%ymm1, %ymm5, %ymm5
	vpsubd	%ymm5, %ymm0, %ymm0
	vpandn	%ymm1, %ymm4, %ymm4
	vpsubd	%ymm4, %ymm0, %ymm0
	vmovdqa	-416(%r11), %ymm4
	vpmovsxwd	%xmm4, %ymm5
	vextracti128	$0x1, %ymm4, %xmm4
	vpcmpeqd	-3984(%rbp), %ymm5, %ymm5
	vpmovsxwd	%xmm4, %ymm4
	vpcmpeqd	-3952(%rbp), %ymm4, %ymm4
	vpandn	%ymm1, %ymm5, %ymm5
	vpsubd	%ymm5, %ymm0, %ymm0
	vpandn	%ymm1, %ymm4, %ymm4
	vpsubd	%ymm4, %ymm0, %ymm0
	vmovdqa	-384(%r11), %ymm4
	vpmovsxwd	%xmm4, %ymm5
	vextracti128	$0x1, %ymm4, %xmm4
	vpcmpeqd	-3920(%rbp), %ymm5, %ymm5
	vpmovsxwd	%xmm4, %ymm4
	vpcmpeqd	-3888(%rbp), %ymm4, %ymm4
	vpandn	%ymm1, %ymm5, %ymm5
	vpsubd	%ymm5, %ymm0, %ymm0
	vpandn	%ymm1, %ymm4, %ymm4
	vpsubd	%ymm4, %ymm0, %ymm0
	vmovdqa	-352(%r11), %ymm4
	vpmovsxwd	%xmm4, %ymm5
	vextracti128	$0x1, %ymm4, %xmm4
	vpcmpeqd	-3856(%rbp), %ymm5, %ymm5
	vpmovsxwd	%xmm4, %ymm4
	vpcmpeqd	-3824(%rbp), %ymm4, %ymm4
	vpandn	%ymm1, %ymm5, %ymm5
	vpsubd	%ymm5, %ymm0, %ymm0
	vpandn	%ymm1, %ymm4, %ymm4
	vpsubd	%ymm4, %ymm0, %ymm0
	vmovdqa	-320(%r11), %ymm4
	vpmovsxwd	%xmm4, %ymm5
	vextracti128	$0x1, %ymm4, %xmm4
	vpcmpeqd	-3792(%rbp), %ymm5, %ymm5
	vpmovsxwd	%xmm4, %ymm4
	vpcmpeqd	-3760(%rbp), %ymm4, %ymm4
	vpandn	%ymm1, %ymm5, %ymm5
	vpsubd	%ymm5, %ymm0, %ymm0
	vpandn	%ymm1, %ymm4, %ymm4
	vpsubd	%ymm4, %ymm0, %ymm0
	vmovdqa	-288(%r11), %ymm4
	vpmovsxwd	%xmm4, %ymm5
	vextracti128	$0x1, %ymm4, %xmm4
	vpcmpeqd	-3728(%rbp), %ymm5, %ymm5
	vpmovsxwd	%xmm4, %ymm4
	vpcmpeqd	-3696(%rbp), %ymm4, %ymm4
	vpandn	%ymm1, %ymm5, %ymm5
	vpsubd	%ymm5, %ymm0, %ymm0
	vpandn	%ymm1, %ymm4, %ymm4
	vpsubd	%ymm4, %ymm0, %ymm0
	vmovdqa	-256(%r11), %ymm4
	vpmovsxwd	%xmm4, %ymm5
	vextracti128	$0x1, %ymm4, %xmm4
	vpcmpeqd	-3664(%rbp), %ymm5, %ymm5
	vpmovsxwd	%xmm4, %ymm4
	vpcmpeqd	-3632(%rbp), %ymm4, %ymm4
	vpandn	%ymm1, %ymm5, %ymm5
	vpsubd	%ymm5, %ymm0, %ymm0
	vpandn	%ymm1, %ymm4, %ymm4
	vpsubd	%ymm4, %ymm0, %ymm0
	vmovdqa	-224(%r11), %ymm4
	vpmovsxwd	%xmm4, %ymm5
	vextracti128	$0x1, %ymm4, %xmm4
	vpcmpeqd	-3600(%rbp), %ymm5, %ymm5
	vpmovsxwd	%xmm4, %ymm4
	vpcmpeqd	-3568(%rbp), %ymm4, %ymm4
	vpandn	%ymm1, %ymm5, %ymm5
	vpsubd	%ymm5, %ymm0, %ymm0
	vpandn	%ymm1, %ymm4, %ymm4
	vpsubd	%ymm4, %ymm0, %ymm0
	vmovdqa	-192(%r11), %ymm4
	vpmovsxwd	%xmm4, %ymm5
	vextracti128	$0x1, %ymm4, %xmm4
	vpcmpeqd	-3536(%rbp), %ymm5, %ymm5
	vpmovsxwd	%xmm4, %ymm4
	vpcmpeqd	-3504(%rbp), %ymm4, %ymm4
	vpandn	%ymm1, %ymm5, %ymm5
	vpsubd	%ymm5, %ymm0, %ymm0
	vpandn	%ymm1, %ymm4, %ymm4
	vpsubd	%ymm4, %ymm0, %ymm0
	vmovdqa	-160(%r11), %ymm4
	vpmovsxwd	%xmm4, %ymm5
	vextracti128	$0x1, %ymm4, %xmm4
	vpcmpeqd	-3472(%rbp), %ymm5, %ymm5
	vpmovsxwd	%xmm4, %ymm4
	vpcmpeqd	-3440(%rbp), %ymm4, %ymm4
	vpandn	%ymm1, %ymm5, %ymm5
	vpsubd	%ymm5, %ymm0, %ymm0
	vpandn	%ymm1, %ymm4, %ymm4
	vpsubd	%ymm4, %ymm0, %ymm0
	vmovdqa	-128(%r11), %ymm4
	vpmovsxwd	%xmm4, %ymm5
	vextracti128	$0x1, %ymm4, %xmm4
	vpcmpeqd	-3408(%rbp), %ymm5, %ymm5
	vpmovsxwd	%xmm4, %ymm4
	vpcmpeqd	-3376(%rbp), %ymm4, %ymm4
	vpandn	%ymm1, %ymm5, %ymm5
	vpsubd	%ymm5, %ymm0, %ymm0
	vpandn	%ymm1, %ymm4, %ymm4
	vpsubd	%ymm4, %ymm0, %ymm0
	vmovdqa	-96(%r11), %ymm4
	vpmovsxwd	%xmm4, %ymm5
	vextracti128	$0x1, %ymm4, %xmm4
	vpcmpeqd	-3344(%rbp), %ymm5, %ymm5
	vpmovsxwd	%xmm4, %ymm4
	vpcmpeqd	-3312(%rbp), %ymm4, %ymm4
	vpandn	%ymm1, %ymm5, %ymm5
	vpsubd	%ymm5, %ymm0, %ymm0
	vpandn	%ymm1, %ymm4, %ymm4
	vpsubd	%ymm4, %ymm0, %ymm0
	vmovdqa	-64(%r11), %ymm4
	vpmovsxwd	%xmm4, %ymm5
	vextracti128	$0x1, %ymm4, %xmm4
	vpcmpeqd	-3280(%rbp), %ymm5, %ymm5
	vpmovsxwd	%xmm4, %ymm4
	vpcmpeqd	-3248(%rbp), %ymm4, %ymm4
	vpandn	%ymm1, %ymm5, %ymm5
	vpsubd	%ymm5, %ymm0, %ymm0
	vpandn	%ymm1, %ymm4, %ymm4
	vpsubd	%ymm4, %ymm0, %ymm0
	vmovdqa	-32(%r11), %ymm4
	vpmovsxwd	%xmm4, %ymm5
	vextracti128	$0x1, %ymm4, %xmm4
	vpcmpeqd	-3216(%rbp), %ymm5, %ymm5
	vpmovsxwd	%xmm4, %ymm4
	vpcmpeqd	-3184(%rbp), %ymm4, %ymm4
	vpandn	%ymm1, %ymm5, %ymm5
	vpandn	%ymm1, %ymm4, %ymm4
	vpsubd	%ymm5, %ymm0, %ymm0
	vpsubd	%ymm4, %ymm0, %ymm0
	vmovdqa	%xmm0, %xmm4
	vextracti128	$0x1, %ymm0, %xmm0
	vpaddd	%xmm0, %xmm4, %xmm0
	vpsrldq	$8, %xmm0, %xmm4
	vpaddd	%xmm4, %xmm0, %xmm0
	vpsrldq	$4, %xmm0, %xmm4
	vpaddd	%xmm4, %xmm0, %xmm0
	vmovd	%xmm0, %eax
	addl	%eax, -4300(%rbp)
	leaq	6144+MT(%rip), %rax
	cmpq	%rax, %r14
	jne	.L128
	movl	-4300(%rbp), %edx
	xorl	%eax, %eax
	leaq	.LC22(%rip), %rsi
	movl	$2, %edi
	vzeroupper
	movl	$2000, %r13d
	movabsq	$0x43abc16d674ec800, %r14
	leaq	-4240(%rbp), %r12
	call	__printf_chk@PLT
	.p2align 4,,10
	.p2align 3
.L131:
	movq	%r12, %rsi
	movl	$1, %edi
	movl	$100, %ebx
	call	clock_gettime@PLT
	vxorpd	%xmm3, %xmm3, %xmm3
	vcvtsi2sdq	-4240(%rbp), %xmm3, %xmm0
	vmovsd	%xmm0, %xmm0, %xmm1
	vcvtsi2sdq	-4232(%rbp), %xmm3, %xmm0
	vfmadd132sd	.LC23(%rip), %xmm0, %xmm1
	vmovq	%xmm1, %r15
	.p2align 4,,10
	.p2align 3
.L129:
	call	ntt.constprop.0
	decl	%ebx
	jne	.L129
	movq	%r12, %rsi
	movl	$1, %edi
	call	clock_gettime@PLT
	vxorpd	%xmm2, %xmm2, %xmm2
	vmovq	%r15, %xmm5
	vmovq	%r14, %xmm3
	vcvtsi2sdq	-4240(%rbp), %xmm2, %xmm0
	vcvtsi2sdq	-4232(%rbp), %xmm2, %xmm1
	vfmadd132sd	.LC23(%rip), %xmm1, %xmm0
	vsubsd	%xmm5, %xmm0, %xmm0
	vminsd	%xmm3, %xmm0, %xmm5
	vmovq	%xmm5, %r14
	decl	%r13d
	jne	.L131
	leaq	.LC26(%rip), %r15
	leaq	.LC25(%rip), %rdx
	movl	$2, %edi
	movl	$1, %eax
	vdivsd	.LC24(%rip), %xmm5, %xmm0
	movq	%r15, %rsi
	movl	$2000, %r13d
	movabsq	$0x43abc16d674ec800, %r14
	call	__printf_chk@PLT
	.p2align 4,,10
	.p2align 3
.L134:
	movq	%r12, %rsi
	movl	$1, %edi
	call	clock_gettime@PLT
	vxorpd	%xmm3, %xmm3, %xmm3
	movl	$100, %edx
	vcvtsi2sdq	-4240(%rbp), %xmm3, %xmm0
	vmovsd	%xmm0, %xmm0, %xmm1
	vcvtsi2sdq	-4232(%rbp), %xmm3, %xmm0
	vfmadd132sd	.LC23(%rip), %xmm0, %xmm1
	vmovq	%xmm1, %rbx
	.p2align 4,,10
	.p2align 3
.L132:
	call	prep.constprop.0
	decl	%edx
	jne	.L132
	movq	%r12, %rsi
	movl	$1, %edi
	call	clock_gettime@PLT
	vxorpd	%xmm6, %xmm6, %xmm6
	vmovq	%r14, %xmm2
	vcvtsi2sdq	-4240(%rbp), %xmm6, %xmm0
	vcvtsi2sdq	-4232(%rbp), %xmm6, %xmm1
	vmovq	%rbx, %xmm6
	vfmadd132sd	.LC23(%rip), %xmm1, %xmm0
	vsubsd	%xmm6, %xmm0, %xmm0
	vminsd	%xmm2, %xmm0, %xmm5
	vmovq	%xmm5, %r14
	decl	%r13d
	jne	.L134
	leaq	.LC27(%rip), %rdx
	movq	%r15, %rsi
	movl	$2, %edi
	movl	$1, %eax
	vdivsd	.LC24(%rip), %xmm5, %xmm0
	call	__printf_chk@PLT
	movl	$2000, %r13d
	movabsq	$0x43abc16d674ec800, %r14
	.p2align 4,,10
	.p2align 3
.L137:
	movq	%r12, %rsi
	movl	$1, %edi
	call	clock_gettime@PLT
	vxorpd	%xmm2, %xmm2, %xmm2
	movl	$100, %r9d
	vcvtsi2sdq	-4240(%rbp), %xmm2, %xmm0
	vmovsd	%xmm0, %xmm0, %xmm1
	vcvtsi2sdq	-4232(%rbp), %xmm2, %xmm0
	vfmadd132sd	.LC23(%rip), %xmm0, %xmm1
	vmovq	%xmm1, %rbx
	.p2align 4,,10
	.p2align 3
.L135:
	call	row.constprop.0
	decl	%r9d
	jne	.L135
	movq	%r12, %rsi
	movl	$1, %edi
	call	clock_gettime@PLT
	vxorpd	%xmm5, %xmm5, %xmm5
	vmovq	%rbx, %xmm7
	vmovq	%r14, %xmm6
	vcvtsi2sdq	-4240(%rbp), %xmm5, %xmm0
	vcvtsi2sdq	-4232(%rbp), %xmm5, %xmm1
	vfmadd132sd	.LC23(%rip), %xmm1, %xmm0
	vsubsd	%xmm7, %xmm0, %xmm0
	vminsd	%xmm6, %xmm0, %xmm3
	vmovq	%xmm3, %r14
	decl	%r13d
	jne	.L137
	leaq	.LC28(%rip), %rdx
	movq	%r15, %rsi
	movl	$2, %edi
	movl	$1, %eax
	vdivsd	.LC24(%rip), %xmm3, %xmm0
	call	__printf_chk@PLT
	movl	$2000, %r13d
	movabsq	$0x43abc16d674ec800, %r14
	.p2align 4,,10
	.p2align 3
.L140:
	movq	%r12, %rsi
	movl	$1, %edi
	call	clock_gettime@PLT
	vxorpd	%xmm3, %xmm3, %xmm3
	movl	$100, %edx
	vcvtsi2sdq	-4240(%rbp), %xmm3, %xmm0
	vmovsd	%xmm0, %xmm0, %xmm1
	vcvtsi2sdq	-4232(%rbp), %xmm3, %xmm0
	vfmadd132sd	.LC23(%rip), %xmm0, %xmm1
	vmovq	%xmm1, %rbx
	.p2align 4,,10
	.p2align 3
.L138:
	call	intt.constprop.0
	decl	%edx
	jne	.L138
	movq	%r12, %rsi
	movl	$1, %edi
	call	clock_gettime@PLT
	vxorpd	%xmm6, %xmm6, %xmm6
	vmovq	%rbx, %xmm5
	vmovq	%r14, %xmm2
	vcvtsi2sdq	-4240(%rbp), %xmm6, %xmm0
	vcvtsi2sdq	-4232(%rbp), %xmm6, %xmm1
	vfmadd132sd	.LC23(%rip), %xmm1, %xmm0
	vsubsd	%xmm5, %xmm0, %xmm0
	vminsd	%xmm2, %xmm0, %xmm4
	vmovq	%xmm4, %r14
	decl	%r13d
	jne	.L140
	leaq	.LC29(%rip), %rdx
	movq	%r15, %rsi
	movl	$2, %edi
	movl	$1, %eax
	vdivsd	.LC24(%rip), %xmm4, %xmm0
	call	__printf_chk@PLT
	movl	$2000, %r13d
	movabsq	$0x43abc16d674ec800, %r14
	.p2align 4,,10
	.p2align 3
.L143:
	movq	%r12, %rsi
	movl	$1, %edi
	movl	$100, %ebx
	call	clock_gettime@PLT
	vxorpd	%xmm2, %xmm2, %xmm2
	vcvtsi2sdq	-4240(%rbp), %xmm2, %xmm0
	vmovsd	%xmm0, %xmm0, %xmm1
	vcvtsi2sdq	-4232(%rbp), %xmm2, %xmm0
	vfmadd132sd	.LC23(%rip), %xmm0, %xmm1
	vmovsd	%xmm1, -4248(%rbp)
	.p2align 4,,10
	.p2align 3
.L141:
	xorl	%eax, %eax
	call	enc
	decl	%ebx
	jne	.L141
	movq	%r12, %rsi
	movl	$1, %edi
	call	clock_gettime@PLT
	vxorpd	%xmm4, %xmm4, %xmm4
	vmovq	%r14, %xmm6
	vcvtsi2sdq	-4240(%rbp), %xmm4, %xmm0
	vcvtsi2sdq	-4232(%rbp), %xmm4, %xmm1
	vfmadd132sd	.LC23(%rip), %xmm1, %xmm0
	vsubsd	-4248(%rbp), %xmm0, %xmm0
	vminsd	%xmm6, %xmm0, %xmm3
	vmovq	%xmm3, %r14
	decl	%r13d
	jne	.L143
	leaq	.LC30(%rip), %rdx
	movq	%r15, %rsi
	movl	$2, %edi
	movl	$1, %eax
	vdivsd	.LC24(%rip), %xmm3, %xmm0
	call	__printf_chk@PLT
	movq	-56(%rbp), %rax
	subq	%fs:40, %rax
	jne	.L213
	addq	$4320, %rsp
	xorl	%eax, %eax
	popq	%rbx
	popq	%r10
	.cfi_remember_state
	.cfi_def_cfa 10, 0
	popq	%r12
	popq	%r13
	popq	%r14
	popq	%r15
	popq	%rbp
	leaq	-8(%r10), %rsp
	.cfi_def_cfa 7, 8
	ret
.L213:
	.cfi_restore_state
	call	__stack_chk_fail@PLT
	.cfi_endproc
.LFE6484:
	.size	main, .-main
	.local	MT
	.comm	MT,6144,32
	.local	o
	.comm	o,2048,32
	.local	Bb
	.comm	Bb,1536,64
	.local	A
	.comm	A,1536,64
	.local	yh
	.comm	yh,1536,64
	.local	y
	.comm	y,1536,32
	.local	finz
	.comm	finz,4,4
	.local	fin
	.comm	fin,4,4
	.local	biz
	.comm	biz,32,32
	.local	bz
	.comm	bz,32,32
	.local	ixI
	.comm	ixI,640,64
	.local	ixA
	.comm	ixA,640,64
	.local	R1
	.comm	R1,128,64
	.local	liz
	.comm	liz,2048,64
	.local	lz
	.comm	lz,2048,64
	.local	gam
	.comm	gam,1024,64
	.local	Z
	.comm	Z,512,32
	.section	.rodata
	.align 64
.LC2:
	.value	3329
	.value	0
	.value	3329
	.value	0
	.value	3329
	.value	0
	.value	3329
	.value	0
	.value	3329
	.value	0
	.value	3329
	.value	0
	.value	3329
	.value	0
	.value	3329
	.value	0
	.value	3329
	.value	0
	.value	3329
	.value	0
	.value	3329
	.value	0
	.value	3329
	.value	0
	.value	3329
	.value	0
	.value	3329
	.value	0
	.value	3329
	.value	0
	.value	3329
	.value	0
	.section	.rodata.cst32,"aM",@progbits,32
	.align 32
.LC7:
	.long	0
	.long	1
	.long	2
	.long	3
	.long	4
	.long	5
	.long	6
	.long	7
	.align 32
.LC8:
	.long	8
	.long	9
	.long	10
	.long	11
	.long	12
	.long	13
	.long	14
	.long	15
	.align 32
.LC9:
	.long	16
	.long	17
	.long	18
	.long	19
	.long	20
	.long	21
	.long	22
	.long	23
	.align 32
.LC10:
	.long	24
	.long	25
	.long	26
	.long	27
	.long	28
	.long	29
	.long	30
	.long	31
	.section	.rodata.cst16,"aM",@progbits,16
	.align 16
.LC11:
	.long	16
	.long	8
	.long	4
	.long	2
	.align 16
.LC12:
	.long	4
	.long	3
	.long	2
	.long	1
	.section	.rodata.cst8,"aM",@progbits,8
	.align 8
.LC13:
	.long	0
	.long	4
	.section	.rodata.cst32
	.align 32
.LC18:
	.long	1
	.long	9
	.long	3
	.long	11
	.long	5
	.long	13
	.long	7
	.long	15
	.section	.rodata.cst8
	.align 8
.LC23:
	.long	0
	.long	1104006501
	.align 8
.LC24:
	.long	0
	.long	1079574528
	.ident	"GCC: (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0"
	.section	.note.GNU-stack,"",@progbits
	.section	.note.gnu.property,"a"
	.align 8
	.long	1f - 0f
	.long	4f - 1f
	.long	5
0:
	.string	"GNU"
1:
	.align 8
	.long	0xc0000002
	.long	3f - 2f
2:
	.long	0x3
3:
	.align 8
4:
