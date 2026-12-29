// The functions of `src/ec_brainpoolp512r1_compressed.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp512r1_compress_public_key:
	push rbp
	mov rbp, rsp
	push rbx
	mov r8, rdx
	mov r9, rsi
	mov rcx, rsi
	add rcx, 1
	mov rsi, rcx
	mov rdx, rcx
	call {vg_brainpoolp512r1_setup}
	call {vg_brainpoolp512r1_peer}
	call {vg_brainpoolp512r1_check_point}
	movq rsi, xmm10
	mov rcx, QWORD PTR [rdi+2880]
	mov rdx, QWORD PTR [rdi+2368]
	and rdx, 1
	add rdx, 2
	and rdx, rcx
	mov BYTE PTR [rsi], dl
	mov rax, QWORD PTR [rdi+2176]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+57], rax
	mov rax, QWORD PTR [rdi+2184]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+49], rax
	mov rax, QWORD PTR [rdi+2192]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+41], rax
	mov rax, QWORD PTR [rdi+2200]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+33], rax
	mov rax, QWORD PTR [rdi+2208]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+25], rax
	mov rax, QWORD PTR [rdi+2216]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+17], rax
	mov rax, QWORD PTR [rdi+2224]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+9], rax
	mov rax, QWORD PTR [rdi+2232]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+1], rax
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
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	add rsp, 8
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

vg_ec_brainpoolp512r1_decompress_public_key:
	push rbp
	mov rbp, rsp
	push rbx
	mov r8, rdx
	mov r9, rsi
	mov rcx, rsi
	add rcx, 1
	mov rsi, rcx
	mov rdx, rcx
	call {vg_brainpoolp512r1_setup}
	movabs rax, 5308921845433037317
	mov QWORD PTR [rdi+2560], rax
	movabs rax, 8736896622494316805
	mov QWORD PTR [rdi+2568], rax
	movabs rax, 6032564814157119443
	mov QWORD PTR [rdi+2576], rax
	movabs rax, -2251348500613608923
	mov QWORD PTR [rdi+2584], rax
	movabs rax, 1821829026357542999
	mov QWORD PTR [rdi+2592], rax
	movabs rax, -6814603332583424125
	mov QWORD PTR [rdi+2600], rax
	movabs rax, 2318818621353553612
	mov QWORD PTR [rdi+2608], rax
	movabs rax, 4345020388158170192
	mov QWORD PTR [rdi+2616], rax
	movabs rax, 5800218050920262196
	mov QWORD PTR [rdi+2624], rax
	movabs rax, 43738331591105076
	mov QWORD PTR [rdi+2632], rax
	movabs rax, -2203486902629751638
	mov QWORD PTR [rdi+2640], rax
	movabs rax, -4089777636057301502
	mov QWORD PTR [rdi+2648], rax
	movabs rax, -7502983355594300365
	mov QWORD PTR [rdi+2656], rax
	movabs rax, -3757594541010986979
	mov QWORD PTR [rdi+2664], rax
	movabs rax, 7215631528053025442
	mov QWORD PTR [rdi+2672], rax
	movabs rax, 7659122907072597671
	mov QWORD PTR [rdi+2680], rax
	movzx edx, BYTE PTR [r9]
	mov QWORD PTR [rdi+2112], rdx
	and rdx, -2
	xor rdx, 2
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	mov rdx, QWORD PTR [rdi+2176]
	sub rdx, QWORD PTR [rdi+64]
	mov rdx, QWORD PTR [rdi+2184]
	sbb rdx, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+2192]
	sbb rdx, QWORD PTR [rdi+80]
	mov rdx, QWORD PTR [rdi+2200]
	sbb rdx, QWORD PTR [rdi+88]
	mov rdx, QWORD PTR [rdi+2208]
	sbb rdx, QWORD PTR [rdi+96]
	mov rdx, QWORD PTR [rdi+2216]
	sbb rdx, QWORD PTR [rdi+104]
	mov rdx, QWORD PTR [rdi+2224]
	sbb rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+2232]
	sbb rdx, QWORD PTR [rdi+120]
	sbb rax, rax
	mov rdx, rax
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	mov r12, 2176
	mov r13, 2560
	mov r14, 2240
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 2240
	mov r13, 2240
	mov r14, 2688
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 2688
	mov r13, 2240
	mov r14, 2752
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 448
	mov r13, 2240
	mov r14, 2688
	call {vg_brainpoolp512r1_mul_p}
	mov edx, 2688
	movabs rsi, -4609152743636989248
	call {vg_brainpoolp512r1_add_at}
	mov edx, 2624
	movabs rsi, -4608871268660278848
	call {vg_brainpoolp512r1_add_at}
	movabs rax, 5344251126307787325
	mov QWORD PTR [rdi+832], rax
	movabs rax, -8493648383953555039
	mov QWORD PTR [rdi+840], rax
	movabs rax, -6074396802240946119
	mov QWORD PTR [rdi+848], rax
	movabs rax, 6868946832143260176
	mov QWORD PTR [rdi+856], rax
	movabs rax, -5361281151832112612
	mov QWORD PTR [rdi+864], rax
	movabs rax, -951346470543264637
	mov QWORD PTR [rdi+872], rax
	movabs rax, -3461797329597464831
	mov QWORD PTR [rdi+880], rax
	movabs rax, 3078042593397469474
	mov QWORD PTR [rdi+888], rax
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+832]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3984], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3985], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3986], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3987], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3988], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3989], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3990], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+3991], dl
	add rbx, 1
	cmp rbx, 64
	jne 20b
	mov esi, 1920
	mov edx, 384
	call {vg_brainpoolp512r1_copy}
	mov ebx, 512
21:
	sub rbx, 1
	mov r12, 1920
	mov r13, 1920
	mov r14, 1920
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+r13*1]
	mov rax, QWORD PTR [rdi+r12*1]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	movabs rcx, -8963515518224306235
	imul rcx, r11
	mov QWORD PTR [rdi+192], rcx
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1+8]
	mov rax, QWORD PTR [rdi+r12*1]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1]
	mov rax, QWORD PTR [rdi+r12*1+8]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+72]
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	movabs rcx, -8963515518224306235
	imul rcx, r9
	mov QWORD PTR [rdi+200], rcx
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1+16]
	mov rax, QWORD PTR [rdi+r12*1]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1+8]
	mov rax, QWORD PTR [rdi+r12*1+8]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1]
	mov rax, QWORD PTR [rdi+r12*1+16]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+80]
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+72]
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	movabs rcx, -8963515518224306235
	imul rcx, r10
	mov QWORD PTR [rdi+208], rcx
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1+24]
	mov rax, QWORD PTR [rdi+r12*1]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1+16]
	mov rax, QWORD PTR [rdi+r12*1+8]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1+8]
	mov rax, QWORD PTR [rdi+r12*1+16]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1]
	mov rax, QWORD PTR [rdi+r12*1+24]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+88]
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+80]
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+72]
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	movabs rcx, -8963515518224306235
	imul rcx, r11
	mov QWORD PTR [rdi+216], rcx
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1+32]
	mov rax, QWORD PTR [rdi+r12*1]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1+24]
	mov rax, QWORD PTR [rdi+r12*1+8]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1+16]
	mov rax, QWORD PTR [rdi+r12*1+16]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1+8]
	mov rax, QWORD PTR [rdi+r12*1+24]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1]
	mov rax, QWORD PTR [rdi+r12*1+32]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+96]
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+88]
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+80]
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+72]
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	movabs rcx, -8963515518224306235
	imul rcx, r9
	mov QWORD PTR [rdi+224], rcx
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1+40]
	mov rax, QWORD PTR [rdi+r12*1]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1+32]
	mov rax, QWORD PTR [rdi+r12*1+8]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1+24]
	mov rax, QWORD PTR [rdi+r12*1+16]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1+16]
	mov rax, QWORD PTR [rdi+r12*1+24]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1+8]
	mov rax, QWORD PTR [rdi+r12*1+32]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1]
	mov rax, QWORD PTR [rdi+r12*1+40]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+104]
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+96]
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+88]
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+80]
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+72]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	movabs rcx, -8963515518224306235
	imul rcx, r10
	mov QWORD PTR [rdi+232], rcx
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1+48]
	mov rax, QWORD PTR [rdi+r12*1]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1+40]
	mov rax, QWORD PTR [rdi+r12*1+8]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1+32]
	mov rax, QWORD PTR [rdi+r12*1+16]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1+24]
	mov rax, QWORD PTR [rdi+r12*1+24]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1+16]
	mov rax, QWORD PTR [rdi+r12*1+32]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1+8]
	mov rax, QWORD PTR [rdi+r12*1+40]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1]
	mov rax, QWORD PTR [rdi+r12*1+48]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+104]
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+96]
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+88]
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+80]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+72]
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	movabs rcx, -8963515518224306235
	imul rcx, r11
	mov QWORD PTR [rdi+240], rcx
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1+56]
	mov rax, QWORD PTR [rdi+r12*1]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1+48]
	mov rax, QWORD PTR [rdi+r12*1+8]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1+40]
	mov rax, QWORD PTR [rdi+r12*1+16]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1+32]
	mov rax, QWORD PTR [rdi+r12*1+24]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1+24]
	mov rax, QWORD PTR [rdi+r12*1+32]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1+16]
	mov rax, QWORD PTR [rdi+r12*1+40]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1+8]
	mov rax, QWORD PTR [rdi+r12*1+48]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1]
	mov rax, QWORD PTR [rdi+r12*1+56]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+120]
	mov rax, QWORD PTR [rdi+192]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+104]
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+96]
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+88]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+80]
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+72]
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	movabs rcx, -8963515518224306235
	imul rcx, r9
	mov QWORD PTR [rdi+248], rcx
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1+56]
	mov rax, QWORD PTR [rdi+r12*1+8]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1+48]
	mov rax, QWORD PTR [rdi+r12*1+16]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1+40]
	mov rax, QWORD PTR [rdi+r12*1+24]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1+32]
	mov rax, QWORD PTR [rdi+r12*1+32]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1+24]
	mov rax, QWORD PTR [rdi+r12*1+40]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1+16]
	mov rax, QWORD PTR [rdi+r12*1+48]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1+8]
	mov rax, QWORD PTR [rdi+r12*1+56]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+120]
	mov rax, QWORD PTR [rdi+200]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+104]
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+96]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+88]
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+80]
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+72]
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov QWORD PTR [rdi+192], r10
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+r13*1+56]
	mov rax, QWORD PTR [rdi+r12*1+16]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1+48]
	mov rax, QWORD PTR [rdi+r12*1+24]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1+40]
	mov rax, QWORD PTR [rdi+r12*1+32]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1+32]
	mov rax, QWORD PTR [rdi+r12*1+40]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1+24]
	mov rax, QWORD PTR [rdi+r12*1+48]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1+16]
	mov rax, QWORD PTR [rdi+r12*1+56]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+120]
	mov rax, QWORD PTR [rdi+208]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+104]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+96]
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+88]
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+80]
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov QWORD PTR [rdi+200], r11
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+r13*1+56]
	mov rax, QWORD PTR [rdi+r12*1+24]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1+48]
	mov rax, QWORD PTR [rdi+r12*1+32]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1+40]
	mov rax, QWORD PTR [rdi+r12*1+40]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1+32]
	mov rax, QWORD PTR [rdi+r12*1+48]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1+24]
	mov rax, QWORD PTR [rdi+r12*1+56]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+120]
	mov rax, QWORD PTR [rdi+216]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+104]
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+96]
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+88]
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov QWORD PTR [rdi+208], r9
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+r13*1+56]
	mov rax, QWORD PTR [rdi+r12*1+32]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1+48]
	mov rax, QWORD PTR [rdi+r12*1+40]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1+40]
	mov rax, QWORD PTR [rdi+r12*1+48]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r13*1+32]
	mov rax, QWORD PTR [rdi+r12*1+56]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+120]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+104]
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+96]
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov QWORD PTR [rdi+216], r10
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+r13*1+56]
	mov rax, QWORD PTR [rdi+r12*1+40]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1+48]
	mov rax, QWORD PTR [rdi+r12*1+48]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+r13*1+40]
	mov rax, QWORD PTR [rdi+r12*1+56]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+120]
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov rcx, QWORD PTR [rdi+104]
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r11, rax
	adc r9, rdx
	adc r10, 0
	mov QWORD PTR [rdi+224], r11
	xor r11d, r11d
	mov rcx, QWORD PTR [rdi+r13*1+56]
	mov rax, QWORD PTR [rdi+r12*1+48]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+r13*1+48]
	mov rax, QWORD PTR [rdi+r12*1+56]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+120]
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov rcx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r9, rax
	adc r10, rdx
	adc r11, 0
	mov QWORD PTR [rdi+232], r9
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+r13*1+56]
	mov rax, QWORD PTR [rdi+r12*1+56]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov rcx, QWORD PTR [rdi+120]
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r9, 0
	mov QWORD PTR [rdi+240], r10
	xor r10d, r10d
	mov QWORD PTR [rdi+248], r11
	xor r11d, r11d
	mov r8, QWORD PTR [rdi+192]
	sub r8, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+r14*1], r8
	mov r8, QWORD PTR [rdi+200]
	sbb r8, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+r14*1+8], r8
	mov r8, QWORD PTR [rdi+208]
	sbb r8, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+r14*1+16], r8
	mov r8, QWORD PTR [rdi+216]
	sbb r8, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+r14*1+24], r8
	mov r8, QWORD PTR [rdi+224]
	sbb r8, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+r14*1+32], r8
	mov r8, QWORD PTR [rdi+232]
	sbb r8, QWORD PTR [rdi+104]
	mov QWORD PTR [rdi+r14*1+40], r8
	mov r8, QWORD PTR [rdi+240]
	sbb r8, QWORD PTR [rdi+112]
	mov QWORD PTR [rdi+r14*1+48], r8
	mov r8, QWORD PTR [rdi+248]
	sbb r8, QWORD PTR [rdi+120]
	mov QWORD PTR [rdi+r14*1+56], r8
	mov rax, r9
	sbb rax, 0
	sbb rax, rax
	xor rax, -1
	mov rdx, QWORD PTR [rdi+r14*1]
	mov r8, QWORD PTR [rdi+192]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+r14*1], rdx
	mov rdx, QWORD PTR [rdi+r14*1+8]
	mov r8, QWORD PTR [rdi+200]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+r14*1+8], rdx
	mov rdx, QWORD PTR [rdi+r14*1+16]
	mov r8, QWORD PTR [rdi+208]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+r14*1+16], rdx
	mov rdx, QWORD PTR [rdi+r14*1+24]
	mov r8, QWORD PTR [rdi+216]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+r14*1+24], rdx
	mov rdx, QWORD PTR [rdi+r14*1+32]
	mov r8, QWORD PTR [rdi+224]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+r14*1+32], rdx
	mov rdx, QWORD PTR [rdi+r14*1+40]
	mov r8, QWORD PTR [rdi+232]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+r14*1+40], rdx
	mov rdx, QWORD PTR [rdi+r14*1+48]
	mov r8, QWORD PTR [rdi+240]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+r14*1+48], rdx
	mov rdx, QWORD PTR [rdi+r14*1+56]
	mov r8, QWORD PTR [rdi+248]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+r14*1+56], rdx
	mov r12, 1920
	mov r13, 2752
	mov r14, 1984
	call {vg_brainpoolp512r1_mul_p}
	movzx eax, BYTE PTR [rdi+rbx*1+3984]
	xor ecx, ecx
	sub rcx, rax
	mov r8d, 1920
	mov r9d, 1920
	mov esi, 1984
	call {vg_brainpoolp512r1_select}
	test rbx, rbx
	jne 21b
	mov r12, 1920
	mov r13, 320
	mov r14, 2368
	call {vg_brainpoolp512r1_mul_p}
	mov edx, 2368
	movabs rsi, -9220838762064379648
	call {vg_brainpoolp512r1_sub_at}
	mov rdx, QWORD PTR [rdi+2368]
	xor rdx, QWORD PTR [rdi+2112]
	and rdx, 1
	xor ecx, ecx
	sub rcx, rdx
	mov r8d, 2368
	mov r9d, 2368
	mov esi, 2432
	call {vg_brainpoolp512r1_select}
	mov r12, 2368
	mov r13, 2560
	mov r14, 2304
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 2304
	mov r13, 2304
	mov r14, 2688
	call {vg_brainpoolp512r1_mul_p}
	mov edx, 2752
	movabs rsi, -4609152743636989312
	call {vg_brainpoolp512r1_sub_at}
	mov rdx, QWORD PTR [rdi+2496]
	or rdx, QWORD PTR [rdi+2504]
	or rdx, QWORD PTR [rdi+2512]
	or rdx, QWORD PTR [rdi+2520]
	or rdx, QWORD PTR [rdi+2528]
	or rdx, QWORD PTR [rdi+2536]
	or rdx, QWORD PTR [rdi+2544]
	or rdx, QWORD PTR [rdi+2552]
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	mov rdx, QWORD PTR [rdi+2368]
	xor rdx, QWORD PTR [rdi+2112]
	and rdx, 1
	xor ecx, ecx
	sub rcx, rdx
	mov rdx, rcx
	xor rdx, -1
	mov rax, QWORD PTR [rdi+2880]
	and rax, rdx
	mov QWORD PTR [rdi+2880], rax
	movq rsi, xmm10
	mov rcx, QWORD PTR [rdi+2880]
	mov eax, 4
	and rax, rcx
	mov BYTE PTR [rsi], al
	mov rax, QWORD PTR [rdi+2176]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+57], rax
	mov rax, QWORD PTR [rdi+2184]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+49], rax
	mov rax, QWORD PTR [rdi+2192]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+41], rax
	mov rax, QWORD PTR [rdi+2200]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+33], rax
	mov rax, QWORD PTR [rdi+2208]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+25], rax
	mov rax, QWORD PTR [rdi+2216]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+17], rax
	mov rax, QWORD PTR [rdi+2224]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+9], rax
	mov rax, QWORD PTR [rdi+2232]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+1], rax
	mov rax, QWORD PTR [rdi+2368]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+121], rax
	mov rax, QWORD PTR [rdi+2376]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+113], rax
	mov rax, QWORD PTR [rdi+2384]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+105], rax
	mov rax, QWORD PTR [rdi+2392]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+97], rax
	mov rax, QWORD PTR [rdi+2400]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+89], rax
	mov rax, QWORD PTR [rdi+2408]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+81], rax
	mov rax, QWORD PTR [rdi+2416]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+73], rax
	mov rax, QWORD PTR [rdi+2424]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+65], rax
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
