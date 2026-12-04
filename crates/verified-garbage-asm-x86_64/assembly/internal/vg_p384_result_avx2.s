// The functions of `src/internal/vg_p384_result_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_result_avx2:
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm9, YMMWORD PTR [rdi+2496]
	vpermq ymm9, ymm9, 170
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+2752]
	vpermq ymm12, ymm11, 255
	vpermq ymm13, ymm11, 85
	vpsubq ymm0, ymm12, ymm13
	vpaddq ymm13, ymm13, ymm13
	vpblendd ymm0, ymm0, ymm10, 3
	vpblendd ymm0, ymm0, ymm13, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+2528]
	vpermq ymm9, ymm9, 170
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+2784]
	vpermq ymm12, ymm11, 255
	vpermq ymm13, ymm11, 85
	vpsubq ymm1, ymm12, ymm13
	vpaddq ymm13, ymm13, ymm13
	vpblendd ymm1, ymm1, ymm10, 3
	vpblendd ymm1, ymm1, ymm13, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+2560]
	vpermq ymm9, ymm9, 170
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+2816]
	vpermq ymm12, ymm11, 255
	vpermq ymm13, ymm11, 85
	vpsubq ymm2, ymm12, ymm13
	vpaddq ymm13, ymm13, ymm13
	vpblendd ymm2, ymm2, ymm10, 3
	vpblendd ymm2, ymm2, ymm13, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+2592]
	vpermq ymm9, ymm9, 170
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+2848]
	vpermq ymm12, ymm11, 255
	vpermq ymm13, ymm11, 85
	vpsubq ymm3, ymm12, ymm13
	vpaddq ymm13, ymm13, ymm13
	vpblendd ymm3, ymm3, ymm10, 3
	vpblendd ymm3, ymm3, ymm13, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+2624]
	vpermq ymm9, ymm9, 170
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+2880]
	vpermq ymm12, ymm11, 255
	vpermq ymm13, ymm11, 85
	vpsubq ymm4, ymm12, ymm13
	vpaddq ymm13, ymm13, ymm13
	vpblendd ymm4, ymm4, ymm10, 3
	vpblendd ymm4, ymm4, ymm13, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+2656]
	vpermq ymm9, ymm9, 170
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+2912]
	vpermq ymm12, ymm11, 255
	vpermq ymm13, ymm11, 85
	vpsubq ymm5, ymm12, ymm13
	vpaddq ymm13, ymm13, ymm13
	vpblendd ymm5, ymm5, ymm10, 3
	vpblendd ymm5, ymm5, ymm13, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+2688]
	vpermq ymm9, ymm9, 170
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+2944]
	vpermq ymm12, ymm11, 255
	vpermq ymm13, ymm11, 85
	vpsubq ymm6, ymm12, ymm13
	vpaddq ymm13, ymm13, ymm13
	vpblendd ymm6, ymm6, ymm10, 3
	vpblendd ymm6, ymm6, ymm13, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+2720]
	vpermq ymm9, ymm9, 170
	vpxor ymm10, ymm10, ymm10
	vpsubq ymm10, ymm10, ymm9
	vpaddq ymm10, ymm10, ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+2976]
	vpermq ymm12, ymm11, 255
	vpermq ymm13, ymm11, 85
	vpsubq ymm7, ymm12, ymm13
	vpaddq ymm13, ymm13, ymm13
	vpblendd ymm7, ymm7, ymm10, 3
	vpblendd ymm7, ymm7, ymm13, 12
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+96]
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+128]
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+96]
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+96]
	vpaddq ymm5, ymm5, YMMWORD PTR [r10+96]
	vpaddq ymm6, ymm6, YMMWORD PTR [r10+96]
	vpaddq ymm7, ymm7, YMMWORD PTR [r10+96]
	vpsrlq ymm8, ymm7, 48
	vpsllq ymm9, ymm8, 32
	vpaddq ymm0, ymm0, ymm8
	vpsubq ymm0, ymm0, ymm9
	vpaddq ymm2, ymm2, ymm8
	vpaddq ymm2, ymm2, ymm9
	vmovdqu ymm15, YMMWORD PTR [r10]
	vpand ymm7, ymm7, ymm15
	vpsrlq ymm10, ymm6, 48
	vpaddq ymm7, ymm7, ymm10
	vpand ymm6, ymm6, ymm15
	vpsrlq ymm10, ymm5, 48
	vpaddq ymm6, ymm6, ymm10
	vpand ymm5, ymm5, ymm15
	vpsrlq ymm10, ymm4, 48
	vpaddq ymm5, ymm5, ymm10
	vpand ymm4, ymm4, ymm15
	vpsrlq ymm10, ymm3, 48
	vpaddq ymm4, ymm4, ymm10
	vpand ymm3, ymm3, ymm15
	vpsrlq ymm10, ymm2, 48
	vpaddq ymm3, ymm3, ymm10
	vpand ymm2, ymm2, ymm15
	vpsrlq ymm10, ymm1, 48
	vpaddq ymm2, ymm2, ymm10
	vpand ymm1, ymm1, ymm15
	vpsrlq ymm10, ymm0, 48
	vpaddq ymm1, ymm1, ymm10
	vpand ymm0, ymm0, ymm15
	vmovdqu YMMWORD PTR [rdi+3008], ymm0
	vmovdqu YMMWORD PTR [rdi+3040], ymm1
	vmovdqu YMMWORD PTR [rdi+3072], ymm2
	vmovdqu YMMWORD PTR [rdi+3104], ymm3
	vmovdqu YMMWORD PTR [rdi+3136], ymm4
	vmovdqu YMMWORD PTR [rdi+3168], ymm5
	vmovdqu YMMWORD PTR [rdi+3200], ymm6
	vmovdqu YMMWORD PTR [rdi+3232], ymm7
	vzeroupper
	mov rax, QWORD PTR [rdi+3040]
	mov rcx, QWORD PTR [rdi+3104]
	mov rdx, QWORD PTR [rdi+3168]
	mov r14, QWORD PTR [rdi+3232]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], rax
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], rdx
	mov QWORD PTR [rdi+776], r11
	mov r8, QWORD PTR [rdi+3008]
	mov r9, QWORD PTR [rdi+3072]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3136]
	mov r12, QWORD PTR [rdi+3200]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+736]
	adc r9, QWORD PTR [rdi+744]
	adc r10, QWORD PTR [rdi+752]
	adc r11, QWORD PTR [rdi+760]
	adc r12, QWORD PTR [rdi+768]
	adc r13, QWORD PTR [rdi+776]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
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
	mov rax, QWORD PTR [rdi+3048]
	mov rcx, QWORD PTR [rdi+3112]
	mov rdx, QWORD PTR [rdi+3176]
	mov r14, QWORD PTR [rdi+3240]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], rax
	mov QWORD PTR [rdi+800], r9
	mov QWORD PTR [rdi+808], r10
	mov QWORD PTR [rdi+816], rdx
	mov QWORD PTR [rdi+824], r11
	mov r8, QWORD PTR [rdi+3016]
	mov r9, QWORD PTR [rdi+3080]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3144]
	mov r12, QWORD PTR [rdi+3208]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+784]
	adc r9, QWORD PTR [rdi+792]
	adc r10, QWORD PTR [rdi+800]
	adc r11, QWORD PTR [rdi+808]
	adc r12, QWORD PTR [rdi+816]
	adc r13, QWORD PTR [rdi+824]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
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
	mov rax, QWORD PTR [rdi+3056]
	mov rcx, QWORD PTR [rdi+3120]
	mov rdx, QWORD PTR [rdi+3184]
	mov r14, QWORD PTR [rdi+3248]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], rax
	mov QWORD PTR [rdi+848], r9
	mov QWORD PTR [rdi+856], r10
	mov QWORD PTR [rdi+864], rdx
	mov QWORD PTR [rdi+872], r11
	mov r8, QWORD PTR [rdi+3024]
	mov r9, QWORD PTR [rdi+3088]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3152]
	mov r12, QWORD PTR [rdi+3216]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+832]
	adc r9, QWORD PTR [rdi+840]
	adc r10, QWORD PTR [rdi+848]
	adc r11, QWORD PTR [rdi+856]
	adc r12, QWORD PTR [rdi+864]
	adc r13, QWORD PTR [rdi+872]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	movabs rax, -17179869182
	mov QWORD PTR [rdi+928], rax
	movabs rax, 17179869185
	mov QWORD PTR [rdi+936], rax
	movabs rax, -17179869184
	mov QWORD PTR [rdi+944], rax
	movabs rax, 17179869185
	mov QWORD PTR [rdi+952], rax
	mov eax, 2
	mov QWORD PTR [rdi+960], rax
	xor eax, eax
	mov QWORD PTR [rdi+968], rax
	ret
	.p2align 6
