	.text
	.p2align 4
	.type	vg_proto_inv28, @function
vg_proto_inv28:
	pushl	%ebp
	movl	%esp, %ebp
	pushl	%edi
	xorl	%edi, %edi
	pushl	%esi
	pushl	%ebx
	movl	%edx, %ebx
	andl	$-16, %esp
	subl	$352, %esp
	movl	%eax, 8(%esp)
	leal	184(%esp), %eax
	movl	%ecx, 52(%esp)
	movl	%eax, 64(%esp)
	movl	%eax, 112(%esp)
	.p2align 4,,10
	.p2align 3
.L5:
	movl	%edi, %eax
	movl	%edi, %edx
	movl	%edi, %ecx
	sarl	$5, %eax
	andl	$31, %edx
	leal	0(,%eax,4), %esi
	movl	%esi, 104(%esp)
	movl	(%ebx,%eax,4), %esi
	shrl	%cl, %esi
	cmpl	$10, %eax
	jg	.L18
	cmpl	$4, %edx
	jle	.L18
	movl	104(%esp), %eax
	movl	$32, %ecx
	addl	$28, %edi
	subl	%edx, %ecx
	movl	112(%esp), %edx
	movl	4(%ebx,%eax), %eax
	sall	%cl, %eax
	orl	%esi, %eax
	andl	$268435455, %eax
	movl	%eax, (%edx)
	movl	%edx, %eax
	addl	$4, %eax
	movl	%eax, 112(%esp)
	jmp	.L5
	.p2align 4,,10
	.p2align 3
.L18:
	movl	112(%esp), %edx
	movl	%esi, %eax
	addl	$28, %edi
	andl	$268435455, %eax
	movl	%eax, (%edx)
	movl	%edx, %eax
	addl	$4, %eax
	movl	%eax, 112(%esp)
	cmpl	$392, %edi
	jne	.L5
	movl	52(%esp), %edi
	pxor	%xmm0, %xmm0
	movups	%xmm0, 272(%esp)
	movups	%xmm0, 240(%esp)
	movl	48(%edi), %eax
	movl	52(%edi), %edx
	movups	%xmm0, 256(%esp)
	movdqa	(%edi), %xmm1
	movdqa	16(%edi), %xmm3
	movups	%xmm0, 280(%esp)
	movdqu	56(%edi), %xmm7
	movdqa	32(%edi), %xmm5
	movl	%eax, 176(%esp)
	movups	%xmm7, 296(%esp)
	movdqu	72(%edi), %xmm2
	movl	%edx, 180(%esp)
	movups	%xmm2, 312(%esp)
	movdqu	88(%edi), %xmm4
	movups	%xmm1, 128(%esp)
	movups	%xmm4, 328(%esp)
	movl	104(%edi), %eax
	movl	108(%edi), %edx
	movaps	%xmm4, 112(%esp)
	movl	%eax, 344(%esp)
	movl	%eax, 112(%esp)
	movl	112(%edi), %eax
	movl	%edx, 116(%esp)
	movl	%eax, 20(%esp)
	movl	(%edi), %eax
	movl	%edx, 348(%esp)
	movl	%eax, 16(%esp)
	movups	%xmm3, 144(%esp)
	movups	%xmm5, 160(%esp)
	movl	348(%esp), %eax
	movl	$32, 40(%esp)
	movl	%eax, 72(%esp)
	leal	240(%esp), %eax
	movl	%eax, 24(%esp)
	leal	296(%esp), %eax
	movl	%eax, 68(%esp)
	leal	128(%esp), %eax
	movl	$0, 60(%esp)
	movl	$0, 36(%esp)
	movl	%eax, 12(%esp)
	.p2align 4,,10
	.p2align 3
.L9:
	movl	128(%esp), %edi
	movl	184(%esp), %ecx
	movl	%edi, %edx
	movl	%ecx, %eax
	movl	%edi, 44(%esp)
	movl	36(%esp), %edi
	andl	$16383, %edx
	andl	$16383, %eax
	movl	%ecx, 48(%esp)
	movl	%edx, 96(%esp)
	movl	%edx, %esi
	movl	%eax, 92(%esp)
	leal	1073741824(%eax,%eax), %eax
#APP
# 33 "proto-x86/vg_proto_inv28.c" 1
	movl %esi, %ecx
	movl %edi, %ebx
	sarl $31, %ebx
	xorl %ebx, %ecx
	leal 1(%edi), %edx
	negl %edi
	testl $2, %eax
	cmovzl %ebx, %ecx
	sarl $1, %eax
	cmpl %ecx, %ebx
	cmovcl %eax, %esi
	cmovncl %edx, %edi
	subl %ecx, %eax
	movl %esi, %ecx
	movl %edi, %ebx
	sarl $31, %ebx
	xorl %ebx, %ecx
	leal 1(%edi), %edx
	negl %edi
	testl $2, %eax
	cmovzl %ebx, %ecx
	sarl $1, %eax
	cmpl %ecx, %ebx
	cmovcl %eax, %esi
	cmovncl %edx, %edi
	subl %ecx, %eax
	movl %esi, %ecx
	movl %edi, %ebx
	sarl $31, %ebx
	xorl %ebx, %ecx
	leal 1(%edi), %edx
	negl %edi
	testl $2, %eax
	cmovzl %ebx, %ecx
	sarl $1, %eax
	cmpl %ecx, %ebx
	cmovcl %eax, %esi
	cmovncl %edx, %edi
	subl %ecx, %eax
	movl %esi, %ecx
	movl %edi, %ebx
	sarl $31, %ebx
	xorl %ebx, %ecx
	leal 1(%edi), %edx
	negl %edi
	testl $2, %eax
	cmovzl %ebx, %ecx
	sarl $1, %eax
	cmpl %ecx, %ebx
	cmovcl %eax, %esi
	cmovncl %edx, %edi
	subl %ecx, %eax
	movl %esi, %ecx
	movl %edi, %ebx
	sarl $31, %ebx
	xorl %ebx, %ecx
	leal 1(%edi), %edx
	negl %edi
	testl $2, %eax
	cmovzl %ebx, %ecx
	sarl $1, %eax
	cmpl %ecx, %ebx
	cmovcl %eax, %esi
	cmovncl %edx, %edi
	subl %ecx, %eax
	movl %esi, %ecx
	movl %edi, %ebx
	sarl $31, %ebx
	xorl %ebx, %ecx
	leal 1(%edi), %edx
	negl %edi
	testl $2, %eax
	cmovzl %ebx, %ecx
	sarl $1, %eax
	cmpl %ecx, %ebx
	cmovcl %eax, %esi
	cmovncl %edx, %edi
	subl %ecx, %eax
	movl %esi, %ecx
	movl %edi, %ebx
	sarl $31, %ebx
	xorl %ebx, %ecx
	leal 1(%edi), %edx
	negl %edi
	testl $2, %eax
	cmovzl %ebx, %ecx
	sarl $1, %eax
	cmpl %ecx, %ebx
	cmovcl %eax, %esi
	cmovncl %edx, %edi
	subl %ecx, %eax
	movl %esi, %ecx
	movl %edi, %ebx
	sarl $31, %ebx
	xorl %ebx, %ecx
	leal 1(%edi), %edx
	negl %edi
	testl $2, %eax
	cmovzl %ebx, %ecx
	sarl $1, %eax
	cmpl %ecx, %ebx
	cmovcl %eax, %esi
	cmovncl %edx, %edi
	subl %ecx, %eax
	movl %esi, %ecx
	movl %edi, %ebx
	sarl $31, %ebx
	xorl %ebx, %ecx
	leal 1(%edi), %edx
	negl %edi
	testl $2, %eax
	cmovzl %ebx, %ecx
	sarl $1, %eax
	cmpl %ecx, %ebx
	cmovcl %eax, %esi
	cmovncl %edx, %edi
	subl %ecx, %eax
	movl %esi, %ecx
	movl %edi, %ebx
	sarl $31, %ebx
	xorl %ebx, %ecx
	leal 1(%edi), %edx
	negl %edi
	testl $2, %eax
	cmovzl %ebx, %ecx
	sarl $1, %eax
	cmpl %ecx, %ebx
	cmovcl %eax, %esi
	cmovncl %edx, %edi
	subl %ecx, %eax
	movl %esi, %ecx
	movl %edi, %ebx
	sarl $31, %ebx
	xorl %ebx, %ecx
	leal 1(%edi), %edx
	negl %edi
	testl $2, %eax
	cmovzl %ebx, %ecx
	sarl $1, %eax
	cmpl %ecx, %ebx
	cmovcl %eax, %esi
	cmovncl %edx, %edi
	subl %ecx, %eax
	movl %esi, %ecx
	movl %edi, %ebx
	sarl $31, %ebx
	xorl %ebx, %ecx
	leal 1(%edi), %edx
	negl %edi
	testl $2, %eax
	cmovzl %ebx, %ecx
	sarl $1, %eax
	cmpl %ecx, %ebx
	cmovcl %eax, %esi
	cmovncl %edx, %edi
	subl %ecx, %eax
	movl %esi, %ecx
	movl %edi, %ebx
	sarl $31, %ebx
	xorl %ebx, %ecx
	leal 1(%edi), %edx
	negl %edi
	testl $2, %eax
	cmovzl %ebx, %ecx
	sarl $1, %eax
	cmpl %ecx, %ebx
	cmovcl %eax, %esi
	cmovncl %edx, %edi
	subl %ecx, %eax
	movl %esi, %ecx
	movl %edi, %ebx
	sarl $31, %ebx
	xorl %ebx, %ecx
	leal 1(%edi), %edx
	negl %edi
	testl $2, %eax
	cmovzl %ebx, %ecx
	sarl $1, %eax
	cmpl %ecx, %ebx
	cmovcl %eax, %esi
	cmovncl %edx, %edi
	subl %ecx, %eax
	
# 0 "" 2
#NO_APP
	movl	96(%esp), %edx
	leal	16384(%esi), %ebx
	sarl	%eax
	movl	%edi, 56(%esp)
	movl	%ebx, 88(%esp)
	sarl	$15, %ebx
	movl	%eax, 84(%esp)
	movl	%edx, %edi
	movl	%ebx, 112(%esp)
	leal	16384(%eax), %ebx
	leal	(%edx,%edx,2), %eax
	xorl	$2, %eax
	movl	%ebx, 80(%esp)
	movl	%ebx, %ecx
	imull	%eax, %edi
	sarl	$15, %ecx
	movl	%ecx, 104(%esp)
	movl	%edi, %ebx
	movl	$2, %edi
	subl	%ebx, %edi
	movl	%edi, %ecx
	movl	%edx, %edi
	imull	%eax, %ecx
	imull	%ecx, %edi
	movl	%edi, %ebx
	movl	$2, %edi
	subl	%ebx, %edi
	movl	112(%esp), %ebx
	movl	%edi, %eax
	movl	$2, %edi
	imull	%ecx, %eax
	imull	%eax, %edx
	subl	%edx, %edi
	movl	88(%esp), %edx
	imull	%edi, %eax
	movl	92(%esp), %edi
	andl	$-32768, %edx
	movl	%edx, %ecx
	movl	%esi, %edx
	movl	%ebx, %esi
	imull	%edi, %esi
	subl	%ecx, %edx
	movl	80(%esp), %ecx
	sall	$14, %edx
	andl	$-32768, %ecx
	subl	%esi, %edx
	movl	84(%esp), %esi
	imull	%eax, %edx
	subl	%ecx, %esi
	movl	%edx, 96(%esp)
	movl	%esi, %edx
	movl	104(%esp), %esi
	sall	$14, %edx
	movl	%esi, %ecx
	imull	%edi, %ecx
	movl	44(%esp), %edi
	subl	%ecx, %edx
	movl	48(%esp), %ecx
	imull	%eax, %edx
	movl	96(%esp), %eax
	movl	%edx, 84(%esp)
	movl	%edi, %edx
	imull	%eax, %edx
	movl	%ecx, %eax
	imull	%ebx, %eax
	addl	%eax, %edx
	movl	84(%esp), %eax
	shrl	$14, %edx
	movl	%edx, %ebx
	andl	$16383, %ebx
	imull	%eax, %edi
	imull	%esi, %ecx
	movl	%ebx, 88(%esp)
	movl	%edi, %eax
	movl	%ebx, %edi
	addl	%ecx, %eax
	shrl	$14, %eax
	movl	%eax, %ecx
	movl	56(%esp), %eax
	andl	$16383, %ecx
	movl	%ecx, 92(%esp)
	leal	1073741824(%ecx,%ecx), %ecx
#APP
# 33 "proto-x86/vg_proto_inv28.c" 1
	movl %edi, %ebx
	movl %eax, %esi
	sarl $31, %esi
	xorl %esi, %ebx
	leal 1(%eax), %edx
	negl %eax
	testl $2, %ecx
	cmovzl %esi, %ebx
	sarl $1, %ecx
	cmpl %ebx, %esi
	cmovcl %ecx, %edi
	cmovncl %edx, %eax
	subl %ebx, %ecx
	movl %edi, %ebx
	movl %eax, %esi
	sarl $31, %esi
	xorl %esi, %ebx
	leal 1(%eax), %edx
	negl %eax
	testl $2, %ecx
	cmovzl %esi, %ebx
	sarl $1, %ecx
	cmpl %ebx, %esi
	cmovcl %ecx, %edi
	cmovncl %edx, %eax
	subl %ebx, %ecx
	movl %edi, %ebx
	movl %eax, %esi
	sarl $31, %esi
	xorl %esi, %ebx
	leal 1(%eax), %edx
	negl %eax
	testl $2, %ecx
	cmovzl %esi, %ebx
	sarl $1, %ecx
	cmpl %ebx, %esi
	cmovcl %ecx, %edi
	cmovncl %edx, %eax
	subl %ebx, %ecx
	movl %edi, %ebx
	movl %eax, %esi
	sarl $31, %esi
	xorl %esi, %ebx
	leal 1(%eax), %edx
	negl %eax
	testl $2, %ecx
	cmovzl %esi, %ebx
	sarl $1, %ecx
	cmpl %ebx, %esi
	cmovcl %ecx, %edi
	cmovncl %edx, %eax
	subl %ebx, %ecx
	movl %edi, %ebx
	movl %eax, %esi
	sarl $31, %esi
	xorl %esi, %ebx
	leal 1(%eax), %edx
	negl %eax
	testl $2, %ecx
	cmovzl %esi, %ebx
	sarl $1, %ecx
	cmpl %ebx, %esi
	cmovcl %ecx, %edi
	cmovncl %edx, %eax
	subl %ebx, %ecx
	movl %edi, %ebx
	movl %eax, %esi
	sarl $31, %esi
	xorl %esi, %ebx
	leal 1(%eax), %edx
	negl %eax
	testl $2, %ecx
	cmovzl %esi, %ebx
	sarl $1, %ecx
	cmpl %ebx, %esi
	cmovcl %ecx, %edi
	cmovncl %edx, %eax
	subl %ebx, %ecx
	movl %edi, %ebx
	movl %eax, %esi
	sarl $31, %esi
	xorl %esi, %ebx
	leal 1(%eax), %edx
	negl %eax
	testl $2, %ecx
	cmovzl %esi, %ebx
	sarl $1, %ecx
	cmpl %ebx, %esi
	cmovcl %ecx, %edi
	cmovncl %edx, %eax
	subl %ebx, %ecx
	movl %edi, %ebx
	movl %eax, %esi
	sarl $31, %esi
	xorl %esi, %ebx
	leal 1(%eax), %edx
	negl %eax
	testl $2, %ecx
	cmovzl %esi, %ebx
	sarl $1, %ecx
	cmpl %ebx, %esi
	cmovcl %ecx, %edi
	cmovncl %edx, %eax
	subl %ebx, %ecx
	movl %edi, %ebx
	movl %eax, %esi
	sarl $31, %esi
	xorl %esi, %ebx
	leal 1(%eax), %edx
	negl %eax
	testl $2, %ecx
	cmovzl %esi, %ebx
	sarl $1, %ecx
	cmpl %ebx, %esi
	cmovcl %ecx, %edi
	cmovncl %edx, %eax
	subl %ebx, %ecx
	movl %edi, %ebx
	movl %eax, %esi
	sarl $31, %esi
	xorl %esi, %ebx
	leal 1(%eax), %edx
	negl %eax
	testl $2, %ecx
	cmovzl %esi, %ebx
	sarl $1, %ecx
	cmpl %ebx, %esi
	cmovcl %ecx, %edi
	cmovncl %edx, %eax
	subl %ebx, %ecx
	movl %edi, %ebx
	movl %eax, %esi
	sarl $31, %esi
	xorl %esi, %ebx
	leal 1(%eax), %edx
	negl %eax
	testl $2, %ecx
	cmovzl %esi, %ebx
	sarl $1, %ecx
	cmpl %ebx, %esi
	cmovcl %ecx, %edi
	cmovncl %edx, %eax
	subl %ebx, %ecx
	movl %edi, %ebx
	movl %eax, %esi
	sarl $31, %esi
	xorl %esi, %ebx
	leal 1(%eax), %edx
	negl %eax
	testl $2, %ecx
	cmovzl %esi, %ebx
	sarl $1, %ecx
	cmpl %ebx, %esi
	cmovcl %ecx, %edi
	cmovncl %edx, %eax
	subl %ebx, %ecx
	movl %edi, %ebx
	movl %eax, %esi
	sarl $31, %esi
	xorl %esi, %ebx
	leal 1(%eax), %edx
	negl %eax
	testl $2, %ecx
	cmovzl %esi, %ebx
	sarl $1, %ecx
	cmpl %ebx, %esi
	cmovcl %ecx, %edi
	cmovncl %edx, %eax
	subl %ebx, %ecx
	movl %edi, %ebx
	movl %eax, %esi
	sarl $31, %esi
	xorl %esi, %ebx
	leal 1(%eax), %edx
	negl %eax
	testl $2, %ecx
	cmovzl %esi, %ebx
	sarl $1, %ecx
	cmpl %ebx, %esi
	cmovcl %ecx, %edi
	cmovncl %edx, %eax
	subl %ebx, %ecx
	
# 0 "" 2
#NO_APP
	movl	%eax, 36(%esp)
	movl	%ecx, %esi
	leal	16384(%edi), %eax
	sarl	%esi
	movl	%eax, 80(%esp)
	sarl	$15, %eax
	movl	%eax, 56(%esp)
	leal	16384(%esi), %ecx
	movl	$2, %eax
	movl	%esi, 32(%esp)
	movl	88(%esp), %edx
	movl	%ecx, %esi
	movl	%ecx, 28(%esp)
	sarl	$15, %esi
	leal	(%edx,%edx,2), %ecx
	movl	%edx, %ebx
	xorl	$2, %ecx
	imull	%ecx, %ebx
	subl	%ebx, %eax
	movl	%edx, %ebx
	imull	%ecx, %eax
	movl	$2, %ecx
	imull	%eax, %ebx
	subl	%ebx, %ecx
	movl	$2, %ebx
	imull	%eax, %ecx
	movl	80(%esp), %eax
	andl	$-32768, %eax
	imull	%ecx, %edx
	subl	%edx, %ebx
	movl	%edi, %edx
	movl	56(%esp), %edi
	imull	%ebx, %ecx
	movl	92(%esp), %ebx
	subl	%eax, %edx
	movl	28(%esp), %eax
	sall	$14, %edx
	imull	%edi, %ebx
	andl	$-32768, %eax
	subl	%ebx, %edx
	movl	%eax, %ebx
	movl	32(%esp), %eax
	imull	%ecx, %edx
	subl	%ebx, %eax
	movl	92(%esp), %ebx
	sall	$14, %eax
	imull	%esi, %ebx
	subl	%ebx, %eax
	imull	%ecx, %eax
	movl	96(%esp), %ecx
	imull	%edx, %ecx
	movl	%ecx, %ebx
	movl	84(%esp), %ecx
	imull	%edi, %ecx
	addl	%ecx, %ebx
	movl	%edi, %ecx
	movl	104(%esp), %edi
	movl	%ebx, 92(%esp)
	movl	112(%esp), %ebx
	imull	%edi, %ecx
	imull	%ebx, %edx
	imull	%esi, %edi
	addl	%ecx, %edx
	movl	96(%esp), %ecx
	movl	%edx, 88(%esp)
	movl	84(%esp), %edx
	imull	%eax, %ecx
	imull	%esi, %edx
	movl	60(%esp), %esi
	imull	%ebx, %eax
	movl	92(%esp), %ebx
	sarl	$31, %esi
	addl	%edx, %ecx
	movl	%esi, %edx
	andl	%esi, %ebx
	movl	%ecx, 84(%esp)
	addl	%edi, %eax
	movl	84(%esp), %edi
	movl	%eax, 80(%esp)
	movl	72(%esp), %eax
	andl	%edi, %edx
	movl	88(%esp), %ecx
	movl	80(%esp), %edi
	sarl	$31, %eax
	andl	%eax, %ecx
	andl	%edi, %eax
	leal	(%edx,%eax), %edi
	movl	92(%esp), %eax
	leal	(%ebx,%ecx), %esi
	imull	240(%esp)
	movl	%eax, %ecx
	movl	%edx, %ebx
	movl	88(%esp), %eax
	imull	296(%esp)
	addl	%eax, %ecx
	movl	84(%esp), %eax
	adcl	%edx, %ebx
	imull	240(%esp)
	movl	%ecx, 112(%esp)
	movl	%ebx, 116(%esp)
	movl	%eax, %ecx
	movl	%edx, %ebx
	movl	80(%esp), %eax
	imull	296(%esp)
	addl	%eax, %ecx
	adcl	%edx, %ebx
	movl	20(%esp), %edx
	movl	%ecx, 104(%esp)
	movl	%ebx, 108(%esp)
	movl	112(%esp), %ebx
	movl	%edx, %eax
	imull	%ebx, %eax
	movl	104(%esp), %ebx
	addl	%esi, %eax
	andl	$268435455, %eax
	subl	%eax, %esi
	movl	%edx, %eax
	imull	%ebx, %eax
	movl	16(%esp), %ebx
	movl	%esi, 60(%esp)
	addl	%edi, %eax
	andl	$268435455, %eax
	subl	%eax, %edi
	movl	%ebx, %eax
	imull	%esi
	movl	112(%esp), %esi
	movl	%edi, %ecx
	movl	%edi, 56(%esp)
	movl	116(%esp), %edi
	addl	%eax, %esi
	movl	%ebx, %eax
	adcl	%edx, %edi
	imull	%ecx
	addl	104(%esp), %eax
	adcl	108(%esp), %edx
	shrdl	$28, %edx, %eax
	sarl	$28, %edx
	shrdl	$28, %edi, %esi
	movl	%eax, 72(%esp)
	sarl	$28, %edi
	movl	%edx, 76(%esp)
	movl	%edi, 100(%esp)
	movl	24(%esp), %edi
	movl	%esi, 96(%esp)
	movl	$1, %esi
	.p2align 4,,10
	.p2align 3
.L7:
	movl	68(%esp), %eax
	movl	52(%esp), %ecx
	movl	(%eax,%esi,4), %ebx
	movl	92(%esp), %eax
	imull	(%edi,%esi,4)
	movl	(%ecx,%esi,4), %ecx
	movl	%ebx, 112(%esp)
	movl	%ecx, 104(%esp)
	movl	%edx, %ebx
	movl	%eax, %ecx
	movl	88(%esp), %eax
	imull	112(%esp)
	addl	%eax, %ecx
	movl	60(%esp), %eax
	adcl	%edx, %ebx
	imull	104(%esp)
	addl	%eax, %ecx
	movl	84(%esp), %eax
	adcl	%edx, %ebx
	addl	96(%esp), %ecx
	adcl	100(%esp), %ebx
	imull	(%edi,%esi,4)
	movl	%ecx, 96(%esp)
	movl	%ebx, 100(%esp)
	movl	%eax, %ecx
	movl	%edx, %ebx
	movl	112(%esp), %eax
	imull	80(%esp)
	addl	%eax, %ecx
	movl	104(%esp), %eax
	adcl	%edx, %ebx
	imull	56(%esp)
	addl	%eax, %ecx
	movl	96(%esp), %eax
	adcl	%edx, %ebx
	addl	72(%esp), %ecx
	adcl	76(%esp), %ebx
	andl	$268435455, %eax
	movl	100(%esp), %edx
	movl	%eax, -4(%edi,%esi,4)
	movl	96(%esp), %eax
	shrdl	$28, %edx, %eax
	sarl	$28, %edx
	movl	%eax, 96(%esp)
	movl	%ecx, %eax
	shrdl	$28, %ebx, %ecx
	movl	%edx, 100(%esp)
	movl	68(%esp), %edx
	andl	$268435455, %eax
	sarl	$28, %ebx
	movl	%ecx, 72(%esp)
	movl	%eax, -4(%edx,%esi,4)
	addl	$1, %esi
	movl	%ebx, 76(%esp)
	cmpl	$14, %esi
	jne	.L7
	movl	96(%esp), %eax
	movl	44(%esp), %ebx
	movl	%ecx, 72(%esp)
	movl	%ecx, 348(%esp)
	movl	%eax, 60(%esp)
	movl	%eax, 292(%esp)
	movl	%ebx, %eax
	imull	92(%esp)
	movl	%eax, %esi
	movl	%edx, %edi
	movl	48(%esp), %eax
	imull	88(%esp)
	addl	%eax, %esi
	movl	%ebx, %eax
	adcl	%edx, %edi
	imull	84(%esp)
	movl	%eax, %ecx
	movl	%edx, %ebx
	movl	48(%esp), %eax
	imull	80(%esp)
	addl	%eax, %ecx
	adcl	%edx, %ebx
	shrdl	$28, %edi, %esi
	shrdl	$28, %ebx, %ecx
	sarl	$28, %ebx
	movl	%esi, 104(%esp)
	movl	$1, %esi
	sarl	$28, %edi
	movl	%ecx, 96(%esp)
	movl	%ebx, 100(%esp)
	movl	%edi, 108(%esp)
	movl	12(%esp), %edi
	.p2align 4,,10
	.p2align 3
.L8:
	movl	64(%esp), %eax
	movl	(%eax,%esi,4), %ebx
	movl	92(%esp), %eax
	imull	(%edi,%esi,4)
	movl	%ebx, 112(%esp)
	movl	%eax, %ecx
	movl	%edx, %ebx
	movl	112(%esp), %eax
	imull	88(%esp)
	addl	%eax, %ecx
	movl	84(%esp), %eax
	adcl	%edx, %ebx
	addl	104(%esp), %ecx
	adcl	108(%esp), %ebx
	imull	(%edi,%esi,4)
	movl	%ecx, 104(%esp)
	movl	%ebx, 108(%esp)
	movl	%eax, %ecx
	movl	%edx, %ebx
	movl	112(%esp), %eax
	imull	80(%esp)
	addl	%eax, %ecx
	movl	104(%esp), %eax
	adcl	%edx, %ebx
	addl	96(%esp), %ecx
	adcl	100(%esp), %ebx
	andl	$268435455, %eax
	movl	108(%esp), %edx
	movl	%eax, -4(%edi,%esi,4)
	movl	104(%esp), %eax
	shrdl	$28, %edx, %eax
	sarl	$28, %edx
	movl	%eax, 104(%esp)
	movl	%ecx, %eax
	shrdl	$28, %ebx, %ecx
	movl	%edx, 108(%esp)
	movl	64(%esp), %edx
	andl	$268435455, %eax
	sarl	$28, %ebx
	movl	%ecx, 96(%esp)
	movl	%eax, -4(%edx,%esi,4)
	addl	$1, %esi
	movl	%ebx, 100(%esp)
	cmpl	$14, %esi
	jne	.L8
	subl	$1, 40(%esp)
	movl	104(%esp), %ebx
	movl	96(%esp), %edi
	movl	%ebx, 180(%esp)
	movl	%ebx, %eax
	movl	%edi, 236(%esp)
	jne	.L9
	movl	60(%esp), %edi
	movl	24(%esp), %ecx
	sarl	$31, %eax
	movl	%eax, %esi
	sarl	$31, %edi
	movl	%ecx, 96(%esp)
	movl	%ecx, %edx
	movl	%edi, 112(%esp)
	movl	52(%esp), %edi
	movl	112(%esp), %ecx
	movl	%edi, 104(%esp)
	movl	%edi, %ebx
	movl	68(%esp), %edi
	.p2align 4,,10
	.p2align 3
.L10:
	movl	(%ebx), %eax
	addl	$4, %edx
	addl	$4, %ebx
	andl	%ecx, %eax
	addl	-4(%edx), %eax
	xorl	%esi, %eax
	subl	%esi, %eax
	movl	%eax, -4(%edx)
	cmpl	%edx, %edi
	jne	.L10
	movl	104(%esp), %edi
	leal	244(%esp), %eax
	movl	96(%esp), %ecx
	movl	240(%esp), %ebx
	movl	%eax, %edx
	movl	%edi, 112(%esp)
	movl	68(%esp), %edi
	.p2align 4,,10
	.p2align 3
.L11:
	movl	%ebx, %esi
	sarl	$28, %ebx
	addl	(%edx), %ebx
	addl	$4, %edx
	andl	$268435455, %esi
	movl	%ebx, -4(%edx)
	movl	%esi, -8(%edx)
	cmpl	%edx, %edi
	jne	.L11
	movl	292(%esp), %ebx
	movl	112(%esp), %edi
	movl	68(%esp), %esi
	sarl	$31, %ebx
	.p2align 4,,10
	.p2align 3
.L12:
	movl	(%edi), %edx
	addl	$4, %edi
	andl	%ebx, %edx
	addl	%edx, (%ecx)
	addl	$4, %ecx
	cmpl	%esi, %ecx
	jne	.L12
	movl	240(%esp), %edx
	movl	68(%esp), %ebx
	.p2align 4,,10
	.p2align 3
.L13:
	movl	%edx, %ecx
	sarl	$28, %edx
	addl	(%eax), %edx
	addl	$4, %eax
	andl	$268435455, %ecx
	movl	%edx, -4(%eax)
	movl	%ecx, -8(%eax)
	cmpl	%ebx, %eax
	jne	.L13
	movl	8(%esp), %ebx
	.p2align 4,,10
	.p2align 3
.L17:
	movl	40(%esp), %edi
	movl	%edi, %edx
	shrl	$2, %edx
	movl	%edx, %eax
	movl	$613566757, %edx
	mull	%edx
	imull	$28, %edx, %eax
	movl	244(%esp,%edx,4), %esi
	subl	%eax, %edi
	movl	240(%esp,%edx,4), %eax
	movl	%edi, %ecx
	shrl	%cl, %eax
	movl	$28, %ecx
	subl	%edi, %ecx
	sall	%cl, %esi
	orl	%esi, %eax
	cmpl	$24, %edi
	jle	.L14
	movl	40(%esp), %esi
	cmpl	$335, %esi
	jg	.L14
	movl	248(%esp,%edx,4), %edx
	movl	$56, %ecx
	addl	$4, %ebx
	subl	%edi, %ecx
	movl	%esi, %edi
	sall	%cl, %edx
	addl	$32, %edi
	orl	%eax, %edx
	movl	%edi, 40(%esp)
	movl	%edx, -4(%ebx)
	jmp	.L17
	.p2align 4,,10
	.p2align 3
.L14:
	movl	%eax, (%ebx)
	addl	$4, %ebx
	addl	$32, 40(%esp)
	movl	40(%esp), %eax
	cmpl	$384, %eax
	jne	.L17
	leal	-12(%ebp), %esp
	popl	%ebx
	popl	%esi
	popl	%edi
	popl	%ebp
	ret
	.size	vg_proto_inv28, .-vg_proto_inv28
	.p2align 4
	.globl	vg_proto_inv_p384_p
	.type	vg_proto_inv_p384_p, @function
vg_proto_inv_p384_p:
	call	__x86.get_pc_thunk.cx
	addl	$_GLOBAL_OFFSET_TABLE_, %ecx
	pushl	%ebp
	movl	%esp, %ebp
	andl	$-16, %esp
	movl	8(%ebp), %eax
	leal	vg_proto_MI_p@GOTOFF(%ecx), %ecx
	leal	832(%eax), %edx
	addl	$1456, %eax
	call	vg_proto_inv28
	leave
	ret
	.size	vg_proto_inv_p384_p, .-vg_proto_inv_p384_p
	.p2align 4
	.globl	vg_proto_inv_p384_n
	.type	vg_proto_inv_p384_n, @function
vg_proto_inv_p384_n:
	call	__x86.get_pc_thunk.cx
	addl	$_GLOBAL_OFFSET_TABLE_, %ecx
	pushl	%ebp
	movl	%esp, %ebp
	andl	$-16, %esp
	movl	8(%ebp), %eax
	leal	vg_proto_MI_n@GOTOFF(%ecx), %ecx
	leal	1840(%eax), %edx
	addl	$1456, %eax
	call	vg_proto_inv28
	leave
	ret
	.size	vg_proto_inv_p384_n, .-vg_proto_inv_p384_n
	.p2align 4
	.globl	vg_proto_inv
	.type	vg_proto_inv, @function
vg_proto_inv:
	call	__x86.get_pc_thunk.ax
	addl	$_GLOBAL_OFFSET_TABLE_, %eax
	pushl	%ebp
	movl	%esp, %ebp
	andl	$-16, %esp
	leal	vg_proto_MI_n@GOTOFF(%eax), %edx
	leal	vg_proto_MI_p@GOTOFF(%eax), %ecx
	movl	16(%ebp), %eax
	testl	%eax, %eax
	movl	8(%ebp), %eax
	cmovne	%edx, %ecx
	movl	12(%ebp), %edx
	call	vg_proto_inv28
	leave
	ret
	.size	vg_proto_inv, .-vg_proto_inv
	.section	.rodata
	.align 32
	.type	vg_proto_MI_n, @object
	.size	vg_proto_MI_n, 116
vg_proto_MI_n:
	.long	214247795
	.long	247568044
	.long	10975980
	.long	14361739
	.long	232740890
	.long	136266610
	.long	264725325
	.long	268435455
	.long	268435455
	.long	268435455
	.long	268435455
	.long	268435455
	.long	268435455
	.long	1048575
	.long	162793897
	.long	52015681
	.long	178526509
	.long	136207857
	.long	155713341
	.long	61852546
	.long	96222792
	.long	78295500
	.long	67979543
	.long	40274269
	.long	5995048
	.long	200414203
	.long	234957625
	.long	51278
	.long	124789691
	.align 32
	.type	vg_proto_MI_p, @object
	.size	vg_proto_MI_p, 116
vg_proto_MI_p:
	.long	268435455
	.long	15
	.long	0
	.long	268431360
	.long	268369919
	.long	268435455
	.long	268435455
	.long	268435455
	.long	268435455
	.long	268435455
	.long	268435455
	.long	268435455
	.long	268435455
	.long	1048575
	.long	1
	.long	268435424
	.long	255
	.long	8192
	.long	0
	.long	266338304
	.long	16777215
	.long	0
	.long	2
	.long	16
	.long	0
	.long	0
	.long	0
	.long	0
	.long	268435455
	.section	.text.__x86.get_pc_thunk.ax,"axG",@progbits,__x86.get_pc_thunk.ax,comdat
	.globl	__x86.get_pc_thunk.ax
	.hidden	__x86.get_pc_thunk.ax
	.type	__x86.get_pc_thunk.ax, @function
__x86.get_pc_thunk.ax:
	movl	(%esp), %eax
	ret
	.section	.text.__x86.get_pc_thunk.cx,"axG",@progbits,__x86.get_pc_thunk.cx,comdat
	.globl	__x86.get_pc_thunk.cx
	.hidden	__x86.get_pc_thunk.cx
	.type	__x86.get_pc_thunk.cx, @function
__x86.get_pc_thunk.cx:
	movl	(%esp), %ecx
	ret
