// The functions of `src/internal/vg_p384_table_entry_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_table_entry_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rbx, 1
	mov r10, rdi
	add r10, 3296
	mov rdx, rbx
	shl rdx, 8
	add rdx, rdi
	add rdx, 4096
	vmovdqu64 ymm22, YMMWORD PTR [rdx]
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+32]
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+64]
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+96]
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+128]
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+160]
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+192]
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+224]
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm22
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2240]
	vpermq ymm0, ymm0, 0
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3008]
	vpternlogq ymm8, ymm0, ymm29, 216
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2272]
	vpermq ymm1, ymm1, 0
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3040]
	vpternlogq ymm9, ymm1, ymm29, 216
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2304]
	vpermq ymm2, ymm2, 0
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3072]
	vpternlogq ymm10, ymm2, ymm29, 216
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2336]
	vpermq ymm3, ymm3, 0
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3104]
	vpternlogq ymm11, ymm3, ymm29, 216
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2368]
	vpermq ymm4, ymm4, 0
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3136]
	vpternlogq ymm12, ymm4, ymm29, 216
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2400]
	vpermq ymm5, ymm5, 0
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3168]
	vpternlogq ymm13, ymm5, ymm29, 216
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2432]
	vpermq ymm6, ymm6, 0
	vmovdqu64 ymm14, YMMWORD PTR [rdi+3200]
	vpternlogq ymm14, ymm6, ymm29, 216
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2464]
	vpermq ymm7, ymm7, 0
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3232]
	vpternlogq ymm15, ymm7, ymm29, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vpermq ymm16, ymm0, 170
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm16
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3008]
	vpermq ymm8, ymm0, 0
	vpternlogq ymm0, ymm17, ymm29, 216
	vpermq ymm16, ymm1, 170
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm16
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3040]
	vpermq ymm9, ymm1, 0
	vpternlogq ymm1, ymm17, ymm29, 216
	vpermq ymm16, ymm2, 170
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm16
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3072]
	vpermq ymm10, ymm2, 0
	vpternlogq ymm2, ymm17, ymm29, 216
	vpermq ymm16, ymm3, 170
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm16
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3104]
	vpermq ymm11, ymm3, 0
	vpternlogq ymm3, ymm17, ymm29, 216
	vpermq ymm16, ymm4, 170
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm16
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3136]
	vpermq ymm12, ymm4, 0
	vpternlogq ymm4, ymm17, ymm29, 216
	vpermq ymm16, ymm5, 170
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm16
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3168]
	vpermq ymm13, ymm5, 0
	vpternlogq ymm5, ymm17, ymm29, 216
	vpermq ymm16, ymm6, 170
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm16
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3200]
	vpermq ymm14, ymm6, 0
	vpternlogq ymm6, ymm17, ymm29, 216
	vpermq ymm16, ymm7, 170
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm16
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3232]
	vpermq ymm15, ymm7, 0
	vpternlogq ymm7, ymm17, ymm29, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpaddq ymm31, ymm0, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpaddq ymm30, ymm1, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10+64]
	vpaddq ymm29, ymm2, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [r10+32]
	vpaddq ymm28, ymm3, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [r10+32]
	vpaddq ymm27, ymm4, ymm27
	vmovdqu64 ymm26, YMMWORD PTR [r10+32]
	vpaddq ymm26, ymm5, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+32]
	vpaddq ymm25, ymm6, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10+32]
	vpaddq ymm24, ymm7, ymm24
	vpsrlq ymm23, ymm24, 48
	vpsllq ymm22, ymm23, 32
	vmovdqu64 ymm21, YMMWORD PTR [r10+96]
	vpandq ymm21, ymm24, ymm21
	vpsubq ymm31, ymm31, ymm22
	vpaddq ymm31, ymm31, ymm23
	vpaddq ymm29, ymm29, ymm22
	vpaddq ymm29, ymm29, ymm23
	vmovdqu64 ymm0, YMMWORD PTR [r10+96]
	vpandq ymm0, ymm31, ymm0
	vmovdqu64 ymm24, YMMWORD PTR [r10+96]
	vpandq ymm24, ymm30, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10+96]
	vpandq ymm23, ymm29, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10+96]
	vpandq ymm22, ymm28, ymm22
	vmovdqu64 ymm20, YMMWORD PTR [r10+96]
	vpandq ymm20, ymm27, ymm20
	vmovdqu64 ymm19, YMMWORD PTR [r10+96]
	vpandq ymm19, ymm26, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [r10+96]
	vpandq ymm18, ymm25, ymm18
	vpsrlq ymm31, ymm31, 48
	vpsrlq ymm30, ymm30, 48
	vpsrlq ymm29, ymm29, 48
	vpsrlq ymm28, ymm28, 48
	vpsrlq ymm27, ymm27, 48
	vpsrlq ymm26, ymm26, 48
	vpsrlq ymm25, ymm25, 48
	vpaddq ymm1, ymm24, ymm31
	vpaddq ymm2, ymm23, ymm30
	vpaddq ymm3, ymm22, ymm29
	vpaddq ymm4, ymm20, ymm28
	vpaddq ymm5, ymm19, ymm27
	vpaddq ymm6, ymm18, ymm26
	vpaddq ymm7, ymm21, ymm25
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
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
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], rax
	mov QWORD PTR [rdi+896], r9
	mov QWORD PTR [rdi+904], r10
	mov QWORD PTR [rdi+912], rdx
	mov QWORD PTR [rdi+920], r11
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
	add r8, QWORD PTR [rdi+880]
	adc r9, QWORD PTR [rdi+888]
	adc r10, QWORD PTR [rdi+896]
	adc r11, QWORD PTR [rdi+904]
	adc r12, QWORD PTR [rdi+912]
	adc r13, QWORD PTR [rdi+920]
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
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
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
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], rax
	mov QWORD PTR [rdi+944], r9
	mov QWORD PTR [rdi+952], r10
	mov QWORD PTR [rdi+960], rdx
	mov QWORD PTR [rdi+968], r11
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
	add r8, QWORD PTR [rdi+928]
	adc r9, QWORD PTR [rdi+936]
	adc r10, QWORD PTR [rdi+944]
	adc r11, QWORD PTR [rdi+952]
	adc r12, QWORD PTR [rdi+960]
	adc r13, QWORD PTR [rdi+968]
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
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], r9
	mov QWORD PTR [rdi+944], r10
	mov QWORD PTR [rdi+952], r11
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov rdx, rbx
	shl rdx, 8
	mov rax, rbx
	shl rax, 4
	sub rdx, rax
	add rdx, rdi
	add rdx, 4336
	mov rax, QWORD PTR [rdi+880]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rdi+888]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rdi+896]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [rdi+904]
	mov QWORD PTR [rdx+24], rax
	mov rax, QWORD PTR [rdi+912]
	mov QWORD PTR [rdx+32], rax
	mov rax, QWORD PTR [rdi+920]
	mov QWORD PTR [rdx+40], rax
	mov rax, QWORD PTR [rdi+928]
	mov QWORD PTR [rdx+48], rax
	mov rax, QWORD PTR [rdi+936]
	mov QWORD PTR [rdx+56], rax
	mov rax, QWORD PTR [rdi+944]
	mov QWORD PTR [rdx+64], rax
	mov rax, QWORD PTR [rdi+952]
	mov QWORD PTR [rdx+72], rax
	mov rax, QWORD PTR [rdi+960]
	mov QWORD PTR [rdx+80], rax
	mov rax, QWORD PTR [rdi+968]
	mov QWORD PTR [rdx+88], rax
	test rbx, rbx
	ret
	.cfi_endproc
	.p2align 6
