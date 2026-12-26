// The functions of `src/internal/vg_mlkem1024_decaps_matrix_body_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_decaps_matrix_body_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rax, QWORD PTR [rdi+11360]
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
	add rcx, 14848
	call {vg_mlkem1024_kpke_decrypt_avx512}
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
	add rcx, 3104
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
	vmovdqu ymm0, YMMWORD PTR [r13+3072]
	vmovdqu YMMWORD PTR [rbx+904], ymm0
	xor eax, eax
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rbx+21568], ymm0
	vmovdqu YMMWORD PTR [rbx+21600], ymm0
	vmovdqu YMMWORD PTR [rbx+21632], ymm0
	vmovdqu YMMWORD PTR [rbx+21664], ymm0
	vmovdqu YMMWORD PTR [rbx+21696], ymm0
	vmovdqu YMMWORD PTR [rbx+21728], ymm0
	mov QWORD PTR [rbx+21760], rax
	vmovdqu ymm0, YMMWORD PTR [r13+3136]
	vmovdqu YMMWORD PTR [rbx+21768], ymm0
	mov rdi, rbx
	add rdi, 21800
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
	mov QWORD PTR [rbx+22152], rax
	mov rax, QWORD PTR [r14+360]
	mov QWORD PTR [rbx+22160], rax
	mov rax, QWORD PTR [r14+368]
	mov QWORD PTR [rbx+22168], rax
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
	mov eax, 3
	mov BYTE PTR [rbx+134], al
	xor eax, eax
	mov BYTE PTR [rbx+135], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 2048
	mov rdx, rbx
	add rdx, 14848
	call {vg_mlkem16_sample_hash_avx512}
	and r15d, eax
	mov rdi, rbx
	add rdi, 21768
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
	mov QWORD PTR [rbx+22152], rax
	mov rax, QWORD PTR [r14+768]
	mov QWORD PTR [rbx+22160], rax
	mov rax, QWORD PTR [r14+776]
	mov QWORD PTR [rbx+22168], rax
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx], ymm0
	mov eax, 3
	mov BYTE PTR [rbx+32], al
	xor eax, eax
	mov BYTE PTR [rbx+33], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+34], ymm0
	xor eax, eax
	mov BYTE PTR [rbx+66], al
	mov eax, 1
	mov BYTE PTR [rbx+67], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+68], ymm0
	mov eax, 1
	mov BYTE PTR [rbx+100], al
	mov eax, 1
	mov BYTE PTR [rbx+101], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+102], ymm0
	mov eax, 2
	mov BYTE PTR [rbx+134], al
	mov eax, 1
	mov BYTE PTR [rbx+135], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 3584
	mov rdx, rbx
	add rdx, 14848
	call {vg_mlkem16_sample_hash_avx512}
	and r15d, eax
	mov rdi, rbx
	add rdi, 21768
	mov rsi, r14
	add rsi, 784
	mov ecx, 12
24:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 24b
	mov rax, QWORD PTR [r14+1168]
	mov QWORD PTR [rbx+22152], rax
	mov rax, QWORD PTR [r14+1176]
	mov QWORD PTR [rbx+22160], rax
	mov rax, QWORD PTR [r14+1184]
	mov QWORD PTR [rbx+22168], rax
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx], ymm0
	mov eax, 2
	mov BYTE PTR [rbx+32], al
	mov eax, 1
	mov BYTE PTR [rbx+33], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+34], ymm0
	mov eax, 3
	mov BYTE PTR [rbx+66], al
	mov eax, 1
	mov BYTE PTR [rbx+67], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+68], ymm0
	xor eax, eax
	mov BYTE PTR [rbx+100], al
	mov eax, 2
	mov BYTE PTR [rbx+101], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+102], ymm0
	mov eax, 1
	mov BYTE PTR [rbx+134], al
	mov eax, 2
	mov BYTE PTR [rbx+135], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 14848
	call {vg_mlkem16_sample_hash_avx512}
	and r15d, eax
	mov rdi, rbx
	add rdi, 21768
	mov rsi, r14
	add rsi, 1192
	mov ecx, 11
25:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 25b
	mov rax, QWORD PTR [r14+1544]
	mov QWORD PTR [rbx+22120], rax
	mov rax, QWORD PTR [r14+1552]
	mov QWORD PTR [rbx+22128], rax
	mov rax, QWORD PTR [r14+1560]
	mov QWORD PTR [rbx+22136], rax
	xor eax, eax
	mov QWORD PTR [rbx+22144], rax
	mov QWORD PTR [rbx+22152], rax
	mov QWORD PTR [rbx+22160], rax
	mov QWORD PTR [rbx+22168], rax
	mov eax, 31
	mov BYTE PTR [rbx+22144], al
	mov eax, 128
	mov BYTE PTR [rbx+22175], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx], ymm0
	mov eax, 1
	mov BYTE PTR [rbx+32], al
	mov eax, 2
	mov BYTE PTR [rbx+33], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+34], ymm0
	mov eax, 2
	mov BYTE PTR [rbx+66], al
	mov eax, 2
	mov BYTE PTR [rbx+67], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+68], ymm0
	mov eax, 3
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
	add rsi, 6656
	mov rdx, rbx
	add rdx, 14848
	call {vg_mlkem16_sample_hash_avx512}
	and r15d, eax
	vmovdqu ymm0, YMMWORD PTR [rbx+21568]
	vmovdqu YMMWORD PTR [rbx+1280], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx], ymm0
	xor eax, eax
	mov BYTE PTR [rbx+32], al
	mov eax, 3
	mov BYTE PTR [rbx+33], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+34], ymm0
	mov eax, 1
	mov BYTE PTR [rbx+66], al
	mov eax, 3
	mov BYTE PTR [rbx+67], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+68], ymm0
	mov eax, 2
	mov BYTE PTR [rbx+100], al
	mov eax, 3
	mov BYTE PTR [rbx+101], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+102], ymm0
	mov eax, 3
	mov BYTE PTR [rbx+134], al
	mov eax, 3
	mov BYTE PTR [rbx+135], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 8192
	mov rdx, rbx
	add rdx, 14848
	call {vg_mlkem16_sample_ntt4_avx512}
	and r15d, eax
	test r15d, r15d
	jne 26f
	jmp 27f
26:
	xor eax, eax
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
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 1056
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 32
	mov rcx, rbx
	add rcx, 896
	mov r8d, 1
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 33
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 23040
	mov r8d, 128
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch_avx512}
	mov rdi, rbx
	add rdi, 14848
	mov rsi, rbx
	add rsi, 1056
	mov r8, rbx
	add r8, 23168
	mov edx, 8
	mov r9d, 7937
	call {vg_mlkem_prf8_avx512}
	mov rdi, rbx
	add rdi, 23040
	mov rsi, rbx
	add rsi, 10240
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 23168
	mov rsi, rbx
	add rsi, 10752
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 23296
	mov rsi, rbx
	add rsi, 11264
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 23424
	mov rsi, rbx
	add rsi, 11776
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 12288
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 23680
	mov rsi, rbx
	add rsi, 12800
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 23808
	mov rsi, rbx
	add rsi, 13312
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 23936
	mov rsi, rbx
	add rsi, 13824
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 24064
	mov rsi, rbx
	add rsi, 14336
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 24064
	mov rsi, rbx
	add rsi, 2048
	mov rdx, r13
	add rdx, 1536
	mov rcx, rbx
	add rcx, 10240
	mov r8, rbx
	add r8, 1248
	mov r9, rbx
	add r9, 14848
	call {vg_mlkem1024_kpke_encrypt_avx512}
27:
	mov rsi, r14
	mov rdi, rbx
	add rdi, 24064
	mov ecx, 196
	mov edx, 0
28:
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rdi]
	xor rax, r8
	or rdx, rax
	add rsi, 8
	add rdi, 8
	sub rcx, 1
	jne 28b
	sub rdx, 1
	sbb rax, rax
	mov rsi, rbx
	add rsi, 1024
	mov rdi, rbx
	add rdi, 1280
	mov r8, r12
	mov ecx, 32
29:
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
	jne 29b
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
	add rcx, 14848
	call {vg_mlkem1024_kpke_decrypt_avx512}
	mov rdi, rbx
	add rdi, 14848
	mov rsi, rbx
	add rsi, 1248
	mov rdx, r13
	add rdx, 3104
	mov rcx, r14
	add rcx, 0
	mov r8, rbx
	add r8, 1024
	mov r9, rbx
	add r9, 0
	call {vg_mlkem_jg_avx512}
	mov rdi, rbx
	add rdi, 14848
	mov rsi, rbx
	add rsi, 1056
	mov r8, rbx
	add r8, 23040
	mov rcx, r14
	add rcx, 104
	mov rax, rbx
	add rax, 0
	mov edx, 7
	mov r9d, 7936
	call {vg_mlkem_prf7j_avx512}
	mov rdi, rbx
	add rdi, 14848
	mov rsi, rbx
	add rsi, 1056
	mov r8, rbx
	add r8, 23936
	mov rcx, r14
	add rcx, 240
	mov rax, rbx
	add rax, 0
	mov edx, 2
	mov r9d, 7943
	call {vg_mlkem_prf7j_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r14
	add rcx, 376
	mov r8d, 1192
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 104
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 1280
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch_avx512}
	mov rdi, rbx
	add rdi, 23040
	mov rsi, rbx
	add rsi, 10240
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 23168
	mov rsi, rbx
	add rsi, 10752
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 23296
	mov rsi, rbx
	add rsi, 11264
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 23424
	mov rsi, rbx
	add rsi, 11776
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 12288
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 23680
	mov rsi, rbx
	add rsi, 12800
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 23808
	mov rsi, rbx
	add rsi, 13312
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 23936
	mov rsi, rbx
	add rsi, 13824
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 24064
	mov rsi, rbx
	add rsi, 14336
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 24064
	mov rsi, r13
	add rsi, 3168
	mov rdx, r13
	add rdx, 1536
	mov rcx, rbx
	add rcx, 10240
	mov r8, rbx
	add r8, 1248
	mov r9, rbx
	add r9, 14848
	call {vg_mlkem1024_kpke_encrypt_avx512}
	mov rsi, r14
	mov rdi, rbx
	add rdi, 24064
	mov ecx, 196
	mov edx, 0
210:
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rdi]
	xor rax, r8
	or rdx, rax
	add rsi, 8
	add rdi, 8
	sub rcx, 1
	jne 210b
	sub rdx, 1
	sbb rax, rax
	mov rsi, rbx
	add rsi, 1024
	mov rdi, rbx
	add rdi, 1280
	mov r8, r12
	mov ecx, 32
211:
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
	jne 211b
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbx, QWORD PTR [rbx+840]
	jmp 21b
	.cfi_endproc
	.p2align 6
