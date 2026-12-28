// The functions of `src/internal/vg_p384_table_entry_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_table_entry_avx2:
	sub rbx, 1
	mov r10, rdi
	add r10, 3296
	mov rdx, rbx
	shl rdx, 8
	add rdx, rdi
	add rdx, 4096
	vmovdqu ymm15, YMMWORD PTR [rdx]
	vmovdqu YMMWORD PTR [rdi+3008], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+32]
	vmovdqu YMMWORD PTR [rdi+3040], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+64]
	vmovdqu YMMWORD PTR [rdi+3072], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+96]
	vmovdqu YMMWORD PTR [rdi+3104], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+128]
	vmovdqu YMMWORD PTR [rdi+3136], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+160]
	vmovdqu YMMWORD PTR [rdi+3168], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+192]
	vmovdqu YMMWORD PTR [rdi+3200], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+224]
	vmovdqu YMMWORD PTR [rdi+3232], ymm15
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+2240]
	vpermq ymm0, ymm0, 0
	vmovdqu ymm8, YMMWORD PTR [rdi+3008]
	vpblendd ymm8, ymm8, ymm0, 3
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vmovdqu ymm1, YMMWORD PTR [rdi+2272]
	vpermq ymm1, ymm1, 0
	vmovdqu ymm8, YMMWORD PTR [rdi+3040]
	vpblendd ymm8, ymm8, ymm1, 3
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vmovdqu ymm2, YMMWORD PTR [rdi+2304]
	vpermq ymm2, ymm2, 0
	vmovdqu ymm8, YMMWORD PTR [rdi+3072]
	vpblendd ymm8, ymm8, ymm2, 3
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vmovdqu ymm3, YMMWORD PTR [rdi+2336]
	vpermq ymm3, ymm3, 0
	vmovdqu ymm8, YMMWORD PTR [rdi+3104]
	vpblendd ymm8, ymm8, ymm3, 3
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vmovdqu ymm4, YMMWORD PTR [rdi+2368]
	vpermq ymm4, ymm4, 0
	vmovdqu ymm8, YMMWORD PTR [rdi+3136]
	vpblendd ymm8, ymm8, ymm4, 3
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vmovdqu ymm5, YMMWORD PTR [rdi+2400]
	vpermq ymm5, ymm5, 0
	vmovdqu ymm8, YMMWORD PTR [rdi+3168]
	vpblendd ymm8, ymm8, ymm5, 3
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vmovdqu ymm6, YMMWORD PTR [rdi+2432]
	vpermq ymm6, ymm6, 0
	vmovdqu ymm8, YMMWORD PTR [rdi+3200]
	vpblendd ymm8, ymm8, ymm6, 3
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vmovdqu ymm7, YMMWORD PTR [rdi+2464]
	vpermq ymm7, ymm7, 0
	vmovdqu ymm8, YMMWORD PTR [rdi+3232]
	vpblendd ymm8, ymm8, ymm7, 3
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm9, ymm0, 170
	vmovdqu YMMWORD PTR [rdi+2240], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3008]
	vpermq ymm8, ymm0, 0
	vpblendd ymm0, ymm0, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+992], ymm8
	vpermq ymm9, ymm1, 170
	vmovdqu YMMWORD PTR [rdi+2272], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3040]
	vpermq ymm8, ymm1, 0
	vpblendd ymm1, ymm1, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+1024], ymm8
	vpermq ymm9, ymm2, 170
	vmovdqu YMMWORD PTR [rdi+2304], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3072]
	vpermq ymm8, ymm2, 0
	vpblendd ymm2, ymm2, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+1056], ymm8
	vpermq ymm9, ymm3, 170
	vmovdqu YMMWORD PTR [rdi+2336], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3104]
	vpermq ymm8, ymm3, 0
	vpblendd ymm3, ymm3, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+1088], ymm8
	vpermq ymm9, ymm4, 170
	vmovdqu YMMWORD PTR [rdi+2368], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3136]
	vpermq ymm8, ymm4, 0
	vpblendd ymm4, ymm4, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+1120], ymm8
	vpermq ymm9, ymm5, 170
	vmovdqu YMMWORD PTR [rdi+2400], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3168]
	vpermq ymm8, ymm5, 0
	vpblendd ymm5, ymm5, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+1152], ymm8
	vpermq ymm9, ymm6, 170
	vmovdqu YMMWORD PTR [rdi+2432], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3200]
	vpermq ymm8, ymm6, 0
	vpblendd ymm6, ymm6, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+1184], ymm8
	vpermq ymm9, ymm7, 170
	vmovdqu YMMWORD PTR [rdi+2464], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3232]
	vpermq ymm8, ymm7, 0
	vpblendd ymm7, ymm7, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+1216], ymm8
	call {vg_p384_mul4_avx2}
	call {vg_p384_carry_save_avx2}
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
	call {vg_p384_reduce_p}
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
	call {vg_p384_reduce_p}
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
	.p2align 6
