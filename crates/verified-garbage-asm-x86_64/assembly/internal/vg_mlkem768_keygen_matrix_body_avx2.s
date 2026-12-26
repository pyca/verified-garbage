// The functions of `src/internal/vg_mlkem768_keygen_matrix_body_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem768_keygen_matrix_body_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [rcx+840], rbx
	mov QWORD PTR [rcx+848], rbp
	mov QWORD PTR [rcx+856], r12
	mov QWORD PTR [rcx+864], r13
	mov QWORD PTR [rcx+872], r14
	mov QWORD PTR [rcx+880], r15
	mov rbx, rcx
	mov r14, rdi
	mov r12, rsi
	mov r13, rdx
	mov r15d, 1
	mov eax, 3
	mov BYTE PTR [rbx+896], al
	xor eax, eax
	mov QWORD PTR [rbx], rax
	mov QWORD PTR [rbx+8], rax
	mov QWORD PTR [rbx+16], rax
	mov QWORD PTR [rbx+24], rax
	mov QWORD PTR [rbx+32], rax
	mov QWORD PTR [rbx+40], rax
	mov QWORD PTR [rbx+48], rax
	mov QWORD PTR [rbx+56], rax
	mov QWORD PTR [rbx+64], rax
	mov QWORD PTR [rbx+72], rax
	mov QWORD PTR [rbx+80], rax
	mov QWORD PTR [rbx+88], rax
	mov QWORD PTR [rbx+96], rax
	mov QWORD PTR [rbx+104], rax
	mov QWORD PTR [rbx+112], rax
	mov QWORD PTR [rbx+120], rax
	mov QWORD PTR [rbx+128], rax
	mov QWORD PTR [rbx+136], rax
	mov QWORD PTR [rbx+144], rax
	mov QWORD PTR [rbx+152], rax
	mov QWORD PTR [rbx+160], rax
	mov QWORD PTR [rbx+168], rax
	mov QWORD PTR [rbx+176], rax
	mov QWORD PTR [rbx+184], rax
	mov QWORD PTR [rbx+192], rax
	mov rdi, rbx
	add rdi, 0
	mov esi, 72
	xor edx, edx
	mov rcx, r14
	add rcx, 0
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_bmi2}
	mov rdi, rbx
	add rdi, 0
	mov esi, 72
	mov edx, 32
	mov rcx, rbx
	add rcx, 896
	mov r8d, 1
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_bmi2}
	mov rdi, rbx
	add rdi, 0
	mov esi, 72
	mov edx, 33
	mov ecx, 6
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch_bmi2}
	mov rdi, rbx
	add rdi, 0
	mov esi, 72
	xor edx, edx
	mov rcx, rbx
	add rcx, 1024
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch_bmi2}
	mov rdi, rbx
	add rdi, 904
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
20:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 20b
	call {vg_mlkem16_prf4_2_4_15616_224_avx2}
	mov rdi, rbx
	add rdi, 15616
	mov rsi, rbx
	add rsi, 5120
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 15744
	mov rsi, rbx
	add rsi, 5632
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 15872
	mov rsi, rbx
	add rsi, 6144
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 16000
	mov rsi, rbx
	add rsi, 6656
	call {vg_mlkem16_cbd2_avx2}
	vmovdqu ymm0, YMMWORD PTR [rbx+1056]
	vmovdqu YMMWORD PTR [rbx+14088], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx], ymm0
	xor eax, eax
	mov BYTE PTR [rbx+32], al
	xor eax, eax
	mov BYTE PTR [rbx+33], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+34], ymm0
	mov eax, 1
	mov BYTE PTR [rbx+66], al
	xor eax, eax
	mov BYTE PTR [rbx+67], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+68], ymm0
	mov eax, 2
	mov BYTE PTR [rbx+100], al
	xor eax, eax
	mov BYTE PTR [rbx+101], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+102], ymm0
	xor eax, eax
	mov BYTE PTR [rbx+134], al
	mov eax, 1
	mov BYTE PTR [rbx+135], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, r13
	add rsi, 2400
	mov rdx, rbx
	add rdx, 7168
	mov r9d, 7936
	call {vg_mlkem16_sample_prf_avx2}
	and r15d, eax
	xor eax, eax
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rbx+13888], ymm0
	vmovdqu YMMWORD PTR [rbx+13920], ymm0
	vmovdqu YMMWORD PTR [rbx+13952], ymm0
	vmovdqu YMMWORD PTR [rbx+13984], ymm0
	vmovdqu YMMWORD PTR [rbx+14016], ymm0
	vmovdqu YMMWORD PTR [rbx+14048], ymm0
	mov QWORD PTR [rbx+14080], rax
	mov rdi, rbx
	add rdi, 14592
	mov rsi, rbx
	add rsi, 4096
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 14720
	mov rsi, rbx
	add rsi, 4608
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, r13
	add rdi, 0
	mov rsi, rbx
	add rsi, 15360
	mov rdx, rbx
	add rdx, 18432
	mov rcx, rbx
	add rcx, 4096
	mov r8, rbx
	add r8, 7168
	call {vg_mlkem768_kpke_keygen_ntt}
	test r15d, r15d
	jne 21f
	jmp 22f
21:
	mov rdi, r12
	add rdi, 0
	mov rsi, r13
	add rsi, 2400
	mov rdx, rbx
	add rdx, 15360
	mov rcx, rbx
	add rcx, 18432
	mov r8, rbx
	add r8, 7168
	call {vg_mlkem768_kpke_keygen_row}
22:
	mov rdi, rbx
	add rdi, 14088
	mov rsi, r12
	add rsi, 0
	mov ecx, 8
23:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 23b
	mov rax, QWORD PTR [r12+256]
	mov QWORD PTR [rbx+14344], rax
	mov rax, QWORD PTR [r12+264]
	mov QWORD PTR [rbx+14352], rax
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx], ymm0
	xor eax, eax
	mov BYTE PTR [rbx+32], al
	mov eax, 1
	mov BYTE PTR [rbx+33], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+34], ymm0
	mov eax, 1
	mov BYTE PTR [rbx+66], al
	mov eax, 1
	mov BYTE PTR [rbx+67], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+68], ymm0
	mov eax, 2
	mov BYTE PTR [rbx+100], al
	mov eax, 1
	mov BYTE PTR [rbx+101], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+102], ymm0
	xor eax, eax
	mov BYTE PTR [rbx+134], al
	mov eax, 2
	mov BYTE PTR [rbx+135], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, r13
	add rsi, 3936
	mov rdx, rbx
	add rdx, 7168
	call {vg_mlkem16_sample_hash2_avx2}
	and r15d, eax
	test r15d, r15d
	jne 24f
	jmp 25f
24:
	mov rdi, r12
	add rdi, 384
	mov rsi, r13
	add rsi, 3936
	mov rdx, rbx
	add rdx, 15360
	mov rcx, rbx
	add rcx, 19456
	mov r8, rbx
	add r8, 7168
	call {vg_mlkem768_kpke_keygen_row}
25:
	mov rdi, rbx
	add rdi, 14088
	mov rsi, r12
	add rsi, 272
	mov ecx, 12
26:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 26b
	mov rax, QWORD PTR [r12+656]
	mov QWORD PTR [rbx+14472], rax
	mov rax, QWORD PTR [r12+664]
	mov QWORD PTR [rbx+14480], rax
	mov rax, QWORD PTR [r12+672]
	mov QWORD PTR [rbx+14488], rax
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx], ymm0
	xor eax, eax
	mov BYTE PTR [rbx+32], al
	mov eax, 2
	mov BYTE PTR [rbx+33], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+34], ymm0
	mov eax, 1
	mov BYTE PTR [rbx+66], al
	mov eax, 2
	mov BYTE PTR [rbx+67], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+68], ymm0
	mov eax, 2
	mov BYTE PTR [rbx+100], al
	mov eax, 2
	mov BYTE PTR [rbx+101], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+102], ymm0
	xor eax, eax
	mov BYTE PTR [rbx+134], al
	mov eax, 3
	mov BYTE PTR [rbx+135], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 2048
	mov rdx, rbx
	add rdx, 7168
	call {vg_mlkem16_sample_hash_avx2}
	and r15d, eax
	mov rdi, r13
	add rdi, 5472
	mov rsi, rbx
	add rsi, 2048
	mov ecx, 48
27:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 27b
	test r15d, r15d
	jne 28f
	mov rdi, r13
	add rdi, 2400
	mov ecx, 144
	vpxor ymm0, ymm0, ymm0
210:
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	sub rcx, 1
	jne 210b
	xor eax, eax
	mov QWORD PTR [r13+7008], rax
	jmp 29f
28:
	mov rdi, r12
	add rdi, 768
	mov rsi, r13
	add rsi, 5472
	mov rdx, rbx
	add rdx, 15360
	mov rcx, rbx
	add rcx, 20480
	mov r8, rbx
	add r8, 7168
	call {vg_mlkem768_kpke_keygen_row}
	vmovdqu ymm0, YMMWORD PTR [rbx+1024]
	vmovdqu YMMWORD PTR [r12+1152], ymm0
	mov rdi, r13
	add rdi, 1152
	mov rsi, r12
	add rsi, 0
	mov ecx, 37
211:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 211b
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 13888
	mov ecx, 6
212:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 212b
	mov rax, QWORD PTR [rbx+14080]
	mov QWORD PTR [rbx+192], rax
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r12
	add rcx, 680
	mov r8d, 504
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_bmi2}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 96
	mov ecx, 6
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch_bmi2}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r13
	add rcx, 2336
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch_bmi2}
	vmovdqu ymm0, YMMWORD PTR [r14+32]
	vmovdqu YMMWORD PTR [r13+2368], ymm0
	mov eax, 1
	mov QWORD PTR [r13+7008], rax
29:
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.cfi_endproc
	.p2align 6
