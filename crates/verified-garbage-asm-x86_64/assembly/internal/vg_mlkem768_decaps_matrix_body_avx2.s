// The functions of `src/internal/vg_mlkem768_decaps_matrix_body_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem768_decaps_matrix_body_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rax, QWORD PTR [rdi+7008]
	cmp rax, 1
	jae 20f
	mov QWORD PTR [rcx+840], rbx
	mov QWORD PTR [rcx+848], rbp
	mov QWORD PTR [rcx+856], r12
	mov QWORD PTR [rcx+864], r13
	mov QWORD PTR [rcx+872], r14
	mov QWORD PTR [rcx+880], r15
	mov rbx, rcx
	mov r13, rdi
	mov r14, rsi
	mov r12, rdx
	mov r15d, 1
	mov rdi, rbx
	add rdi, 1248
	mov rsi, r13
	add rsi, 0
	mov rdx, r14
	add rdx, 0
	mov rcx, rbx
	add rcx, 10240
	call {vg_mlkem768_kpke_decrypt}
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
	mov rcx, rbx
	add rcx, 1248
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 72
	mov edx, 32
	mov rcx, r13
	add rcx, 2336
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 72
	mov edx, 64
	mov ecx, 6
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 72
	xor edx, edx
	mov rcx, rbx
	add rcx, 1024
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
	vmovdqu ymm0, YMMWORD PTR [r13+2304]
	vmovdqu YMMWORD PTR [rbx+904], ymm0
	xor eax, eax
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rbx+16960], ymm0
	vmovdqu YMMWORD PTR [rbx+16992], ymm0
	vmovdqu YMMWORD PTR [rbx+17024], ymm0
	vmovdqu YMMWORD PTR [rbx+17056], ymm0
	vmovdqu YMMWORD PTR [rbx+17088], ymm0
	vmovdqu YMMWORD PTR [rbx+17120], ymm0
	mov QWORD PTR [rbx+17152], rax
	vmovdqu ymm0, YMMWORD PTR [r13+2368]
	vmovdqu YMMWORD PTR [rbx+17160], ymm0
	mov rdi, rbx
	add rdi, 17192
	mov rsi, r14
	add rsi, 0
	mov ecx, 11
22:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 22b
	mov rax, QWORD PTR [r14+352]
	mov QWORD PTR [rbx+17544], rax
	mov rax, QWORD PTR [r14+360]
	mov QWORD PTR [rbx+17552], rax
	mov rax, QWORD PTR [r14+368]
	mov QWORD PTR [rbx+17560], rax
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
	mov rsi, rbx
	add rsi, 2048
	mov rdx, rbx
	add rdx, 10240
	call {vg_mlkem16_sample_hash_avx2}
	and r15d, eax
	mov rdi, rbx
	add rdi, 17160
	mov rsi, r14
	add rsi, 376
	mov ecx, 12
23:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 23b
	mov rax, QWORD PTR [r14+760]
	mov QWORD PTR [rbx+17544], rax
	mov rax, QWORD PTR [r14+768]
	mov QWORD PTR [rbx+17552], rax
	mov rax, QWORD PTR [r14+776]
	mov QWORD PTR [rbx+17560], rax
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
	mov rsi, rbx
	add rsi, 3584
	mov rdx, rbx
	add rdx, 10240
	call {vg_mlkem16_sample_hash_avx2}
	and r15d, eax
	mov rdi, rbx
	add rdi, 17160
	mov rsi, r14
	add rsi, 784
	mov ecx, 9
24:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 24b
	mov rax, QWORD PTR [r14+1072]
	mov QWORD PTR [rbx+17448], rax
	mov rax, QWORD PTR [r14+1080]
	mov QWORD PTR [rbx+17456], rax
	xor eax, eax
	mov QWORD PTR [rbx+17464], rax
	mov QWORD PTR [rbx+17472], rax
	mov QWORD PTR [rbx+17480], rax
	mov QWORD PTR [rbx+17488], rax
	mov QWORD PTR [rbx+17496], rax
	mov QWORD PTR [rbx+17504], rax
	mov QWORD PTR [rbx+17512], rax
	mov QWORD PTR [rbx+17520], rax
	mov QWORD PTR [rbx+17528], rax
	mov QWORD PTR [rbx+17536], rax
	mov QWORD PTR [rbx+17544], rax
	mov QWORD PTR [rbx+17552], rax
	mov QWORD PTR [rbx+17560], rax
	mov eax, 31
	mov BYTE PTR [rbx+17464], al
	mov eax, 128
	mov BYTE PTR [rbx+17567], al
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
	add rsi, 5120
	mov rdx, rbx
	add rdx, 10240
	call {vg_mlkem16_sample_hash_avx2}
	and r15d, eax
	vmovdqu ymm0, YMMWORD PTR [rbx+16960]
	vmovdqu YMMWORD PTR [rbx+1280], ymm0
	test r15d, r15d
	jne 25f
	jmp 26f
25:
	call {vg_mlkem16_prf4_0_7_18432_320_avx2}
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 6656
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 18560
	mov rsi, rbx
	add rsi, 7168
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 18688
	mov rsi, rbx
	add rsi, 7680
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 18816
	mov rsi, rbx
	add rsi, 8192
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 18944
	mov rsi, rbx
	add rsi, 8704
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 19072
	mov rsi, rbx
	add rsi, 9216
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 19200
	mov rsi, rbx
	add rsi, 9728
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 2048
	mov rdx, r13
	add rdx, 1152
	mov rcx, rbx
	add rcx, 6656
	mov r8, rbx
	add r8, 1248
	mov r9, rbx
	add r9, 10240
	call {vg_mlkem768_kpke_encrypt}
26:
	mov rsi, r14
	mov rdi, rbx
	add rdi, 19456
	mov ecx, 136
	mov edx, 0
27:
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rdi]
	xor rax, r8
	or rdx, rax
	add rsi, 8
	add rdi, 8
	sub rcx, 1
	jne 27b
	sub rdx, 1
	sbb rax, rax
	mov rsi, rbx
	add rsi, 1024
	mov rdi, rbx
	add rdi, 1280
	mov r8, r12
	mov ecx, 32
28:
	movzx r9d, BYTE PTR [rsi]
	movzx r10d, BYTE PTR [rdi]
	xor r9, r10
	and r9, rax
	xor r9, r10
	mov BYTE PTR [r8], r9b
	add rsi, 1
	add rdi, 1
	add r8, 1
	sub rcx, 1
	jne 28b
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbx, QWORD PTR [rbx+840]
21:
	ret
20:
	mov QWORD PTR [rcx+840], rbx
	mov QWORD PTR [rcx+848], rbp
	mov QWORD PTR [rcx+856], r12
	mov QWORD PTR [rcx+864], r13
	mov QWORD PTR [rcx+872], r14
	mov QWORD PTR [rcx+880], r15
	mov rbx, rcx
	mov r13, rdi
	mov r14, rsi
	mov r12, rdx
	mov r15d, 1
	mov rdi, rbx
	add rdi, 1248
	mov rsi, r13
	add rsi, 0
	mov rdx, r14
	add rdx, 0
	mov rcx, rbx
	add rcx, 10240
	call {vg_mlkem768_kpke_decrypt}
	mov rdi, rbx
	add rdi, 10240
	mov rsi, rbx
	add rsi, 1248
	mov rdx, r13
	add rdx, 2336
	mov rcx, r14
	add rcx, 0
	mov r8, rbx
	add r8, 1024
	mov r9, rbx
	add r9, 0
	call {vg_mlkem_jg_avx2}
	mov rdi, rbx
	add rdi, 10240
	mov rsi, rbx
	add rsi, 1056
	mov r8, rbx
	add r8, 18432
	mov rcx, r14
	add rcx, 104
	mov rax, rbx
	add rax, 0
	mov edx, 3
	mov r9d, 7936
	call {vg_mlkem_prf3j_avx2}
	mov rdi, rbx
	add rdi, 10240
	mov rsi, rbx
	add rsi, 1056
	mov r8, rbx
	add r8, 18816
	mov rcx, r14
	add rcx, 240
	mov rax, rbx
	add rax, 0
	mov edx, 3
	mov r9d, 7939
	call {vg_mlkem_prf3j_avx2}
	mov rdi, rbx
	add rdi, 10240
	mov rsi, rbx
	add rsi, 1056
	mov r8, rbx
	add r8, 19200
	mov rcx, r14
	add rcx, 376
	mov rax, rbx
	add rax, 0
	mov edx, 1
	mov r9d, 7942
	call {vg_mlkem_prf3j_avx2}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r14
	add rcx, 512
	mov r8d, 576
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_bmi2}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 32
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch_bmi2}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 1280
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch_bmi2}
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 6656
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 18560
	mov rsi, rbx
	add rsi, 7168
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 18688
	mov rsi, rbx
	add rsi, 7680
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 18816
	mov rsi, rbx
	add rsi, 8192
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 18944
	mov rsi, rbx
	add rsi, 8704
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 19072
	mov rsi, rbx
	add rsi, 9216
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 19200
	mov rsi, rbx
	add rsi, 9728
	call {vg_mlkem16_cbd2_avx2}
	mov rdi, rbx
	add rdi, 19456
	mov rsi, r13
	add rsi, 2400
	mov rdx, r13
	add rdx, 1152
	mov rcx, rbx
	add rcx, 6656
	mov r8, rbx
	add r8, 1248
	mov r9, rbx
	add r9, 10240
	call {vg_mlkem768_kpke_encrypt}
	mov rsi, r14
	mov rdi, rbx
	add rdi, 19456
	mov ecx, 136
	mov edx, 0
29:
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rdi]
	xor rax, r8
	or rdx, rax
	add rsi, 8
	add rdi, 8
	sub rcx, 1
	jne 29b
	sub rdx, 1
	sbb rax, rax
	mov rsi, rbx
	add rsi, 1024
	mov rdi, rbx
	add rdi, 1280
	mov r8, r12
	mov ecx, 32
210:
	movzx r9d, BYTE PTR [rsi]
	movzx r10d, BYTE PTR [rdi]
	xor r9, r10
	and r9, rax
	xor r9, r10
	mov BYTE PTR [r8], r9b
	add rsi, 1
	add rdi, 1
	add r8, 1
	sub rcx, 1
	jne 210b
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbx, QWORD PTR [rbx+840]
	jmp 21b
	.cfi_endproc
	.p2align 6
