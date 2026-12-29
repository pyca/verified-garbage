// The functions of `src/ec_p224.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_p224_public_key:
	push rbp
	mov rbp, rsp
	push rbx
	mov r8, rdx
	mov rcx, rsi
	mov rdx, rsi
	call {vg_p224_setup}
	call {vg_p224_mul_base}
	mov r14d, 608
	mov r15d, 64
	call {vg_p224_copy}
	mov r14d, 640
	mov r15d, 576
	call {vg_p224_copy}
	mov rax, -1
	mov QWORD PTR [rdi+128], rax
	mov eax, 1
	mov QWORD PTR [rdi+1024], rax
	movabs rax, 1125895611613184
	mov QWORD PTR [rdi+1032], rax
	movabs rax, 1125899906842624
	mov QWORD PTR [rdi+1040], rax
	mov eax, -524288
	mov QWORD PTR [rdi+1048], rax
	call {vg_inv4}
	call {vg_p224_affine_x}
	mov r14d, 544
	movabs r15, 1407374883554272
	call {vg_p224_mul_at}
	mov r14d, 1280
	movabs r15, -6916121652757528384
	call {vg_p224_mul_at}
	mov rdx, QWORD PTR [rdi+1088]
	sub rdx, QWORD PTR [rdi+96]
	mov rdx, QWORD PTR [rdi+1096]
	sbb rdx, QWORD PTR [rdi+104]
	mov rdx, QWORD PTR [rdi+1104]
	sbb rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1112]
	sbb rdx, QWORD PTR [rdi+120]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+1088]
	or rdx, QWORD PTR [rdi+1096]
	or rdx, QWORD PTR [rdi+1104]
	or rdx, QWORD PTR [rdi+1112]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rax
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov rdx, QWORD PTR [rdi+576]
	or rdx, QWORD PTR [rdi+584]
	or rdx, QWORD PTR [rdi+592]
	or rdx, QWORD PTR [rdi+600]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1472]
	and rax, rdx
	mov QWORD PTR [rdi+1472], rax
	movq rsi, xmm10
	mov rcx, QWORD PTR [rdi+1472]
	mov eax, 4
	and rax, rcx
	mov BYTE PTR [rsi], al
	mov rax, QWORD PTR [rdi+1184]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+21], rax
	mov rax, QWORD PTR [rdi+1192]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+13], rax
	mov rax, QWORD PTR [rdi+1200]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+5], rax
	mov rax, QWORD PTR [rdi+1208]
	and rax, rcx
	mov rdx, rax
	shr rdx, 24
	mov BYTE PTR [rsi+1], dl
	mov rdx, rax
	shr rdx, 16
	mov BYTE PTR [rsi+2], dl
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsi+3], dl
	mov rdx, rax
	mov BYTE PTR [rsi+4], dl
	mov rax, QWORD PTR [rdi+1440]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+49], rax
	mov rax, QWORD PTR [rdi+1448]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+41], rax
	mov rax, QWORD PTR [rdi+1456]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+33], rax
	mov rax, QWORD PTR [rdi+1464]
	and rax, rcx
	mov rdx, rax
	shr rdx, 24
	mov BYTE PTR [rsi+29], dl
	mov rdx, rax
	shr rdx, 16
	mov BYTE PTR [rsi+30], dl
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsi+31], dl
	mov rdx, rax
	mov BYTE PTR [rsi+32], dl
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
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
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 16
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 16
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbx
	pop rbp
	ret
	.p2align 6
