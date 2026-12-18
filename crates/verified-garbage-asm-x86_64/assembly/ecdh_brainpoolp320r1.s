// The functions of `src/ecdh_brainpoolp320r1.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdh_brainpoolp320r1:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	mov r8, rcx
	mov r9, rdx
	mov rcx, rsi
	add rdx, 1
	call {vg_brainpoolp320r1_setup}
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+1304]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1864], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1865], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1866], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1867], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1868], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1869], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1870], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1871], dl
	add rbx, 1
	cmp rbx, 40
	jne 20b
	call {vg_brainpoolp320r1_peer}
	call {vg_brainpoolp320r1_check_point}
	movabs rax, -8608480567731124088
	mov QWORD PTR [rdi+2904], rax
	mov QWORD PTR [rdi+2912], rax
	mov QWORD PTR [rdi+2920], rax
	mov QWORD PTR [rdi+2928], rax
	mov QWORD PTR [rdi+2936], rax
	mov eax, 8
	mov QWORD PTR [rdi+2944], rax
	mov r8, QWORD PTR [rdi+2904]
	add r8, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+2904], r8
	mov r8, QWORD PTR [rdi+2912]
	adc r8, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+2912], r8
	mov r8, QWORD PTR [rdi+2920]
	adc r8, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+2920], r8
	mov r8, QWORD PTR [rdi+2928]
	adc r8, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+2928], r8
	mov r8, QWORD PTR [rdi+2936]
	adc r8, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+2936], r8
	mov r8, QWORD PTR [rdi+2944]
	adc r8, 0
	mov QWORD PTR [rdi+2944], r8
	xor ebx, ebx
21:
	movzx eax, BYTE PTR [rdi+rbx*1+2904]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2984], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2985], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2986], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2987], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2988], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2989], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2990], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2991], dl
	add rbx, 1
	cmp rbx, 48
	jne 21b
	call {vg_brainpoolp320r1_window}
	call {vg_brainpoolp320r1_inv_mod_p}
	call {vg_brainpoolp320r1_affine_x}
	mov rdx, QWORD PTR [rdi+1344]
	sub rdx, QWORD PTR [rdi+104]
	mov rdx, QWORD PTR [rdi+1352]
	sbb rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1360]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1368]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1376]
	sbb rdx, QWORD PTR [rdi+136]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1344]
	or rdx, QWORD PTR [rdi+1352]
	or rdx, QWORD PTR [rdi+1360]
	or rdx, QWORD PTR [rdi+1368]
	or rdx, QWORD PTR [rdi+1376]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+1824]
	and rax, rdx
	mov QWORD PTR [rdi+1824], rax
	mov rdx, QWORD PTR [rdi+704]
	or rdx, QWORD PTR [rdi+712]
	or rdx, QWORD PTR [rdi+720]
	or rdx, QWORD PTR [rdi+728]
	or rdx, QWORD PTR [rdi+736]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1824]
	and rax, rdx
	mov QWORD PTR [rdi+1824], rax
	mov rcx, QWORD PTR [rdi+1824]
	mov rax, QWORD PTR [rdi+1464]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rdi+1472]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rdi+1480]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+1488]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+1496]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi], rax
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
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
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	mov QWORD PTR [rsp], r11
	sub rsp, 16
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 16
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6
