// The functions of `src/internal/vg_p384_table_z_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_table_z_avx2:
	vmovdqu ymm0, YMMWORD PTR [rdi+2496]
	vpermq ymm0, ymm0, 255
	vmovdqu ymm1, YMMWORD PTR [rdi+2528]
	vpermq ymm1, ymm1, 255
	vmovdqu ymm2, YMMWORD PTR [rdi+2560]
	vpermq ymm2, ymm2, 255
	vmovdqu ymm3, YMMWORD PTR [rdi+2592]
	vpermq ymm3, ymm3, 255
	vmovdqu ymm4, YMMWORD PTR [rdi+2624]
	vpermq ymm4, ymm4, 255
	vmovdqu ymm5, YMMWORD PTR [rdi+2656]
	vpermq ymm5, ymm5, 255
	vmovdqu ymm6, YMMWORD PTR [rdi+2688]
	vpermq ymm6, ymm6, 255
	vmovdqu ymm7, YMMWORD PTR [rdi+2720]
	vpermq ymm7, ymm7, 255
	call {vg_p384_carry_save_avx2}
	vzeroupper
	movq xmm10, rsi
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
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], rax
	mov QWORD PTR [rdi+848], r9
	mov QWORD PTR [rdi+856], r10
	mov QWORD PTR [rdi+864], rdx
	mov QWORD PTR [rdi+872], r11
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
	add r8, QWORD PTR [rdi+832]
	adc r9, QWORD PTR [rdi+840]
	adc r10, QWORD PTR [rdi+848]
	adc r11, QWORD PTR [rdi+856]
	adc r12, QWORD PTR [rdi+864]
	adc r13, QWORD PTR [rdi+872]
	adc r14, 0
	call {vg_p384_reduce_p}
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	ret
	.p2align 6
