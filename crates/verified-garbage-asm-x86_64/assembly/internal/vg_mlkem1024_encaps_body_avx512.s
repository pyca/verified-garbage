// The functions of `src/internal/vg_mlkem1024_encaps_body_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_encaps_body_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [r8+840], rbx
	mov QWORD PTR [r8+848], rbp
	mov QWORD PTR [r8+856], r12
	mov QWORD PTR [r8+864], r13
	mov QWORD PTR [r8+872], r14
	mov QWORD PTR [r8+880], r15
	mov rbx, r8
	mov r12, rdx
	mov r13, rcx
	mov r14, rdi
	mov r15d, 1
	mov rdi, rbx
	add rdi, 1248
	mov rsi, rsi
	add rsi, 0
	mov ecx, 4
20:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 20b
	vmovdqu ymm0, YMMWORD PTR [r14+1536]
	vmovdqu YMMWORD PTR [rbx+904], ymm0
	xor eax, eax
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rbx+31232], ymm0
	vmovdqu YMMWORD PTR [rbx+31264], ymm0
	vmovdqu YMMWORD PTR [rbx+31296], ymm0
	vmovdqu YMMWORD PTR [rbx+31328], ymm0
	vmovdqu YMMWORD PTR [rbx+31360], ymm0
	vmovdqu YMMWORD PTR [rbx+31392], ymm0
	mov QWORD PTR [rbx+31424], rax
	mov rdi, rbx
	add rdi, 31432
	mov rsi, r14
	add rsi, 0
	mov ecx, 12
21:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 21b
	mov rax, QWORD PTR [r14+384]
	mov QWORD PTR [rbx+31816], rax
	mov rax, QWORD PTR [r14+392]
	mov QWORD PTR [rbx+31824], rax
	mov rax, QWORD PTR [r14+400]
	mov QWORD PTR [rbx+31832], rax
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
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+136], ymm0
	xor eax, eax
	mov BYTE PTR [rbx+168], al
	mov eax, 1
	mov BYTE PTR [rbx+169], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+170], ymm0
	mov eax, 1
	mov BYTE PTR [rbx+202], al
	mov eax, 1
	mov BYTE PTR [rbx+203], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+204], ymm0
	mov eax, 2
	mov BYTE PTR [rbx+236], al
	mov eax, 1
	mov BYTE PTR [rbx+237], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+238], ymm0
	mov eax, 3
	mov BYTE PTR [rbx+270], al
	mov eax, 1
	mov BYTE PTR [rbx+271], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 2048
	mov rdx, rbx
	add rdx, 14848
	call {vg_mlkem16_sample8_start_avx512}
	mov rdi, rbx
	add rdi, 136
	mov rsi, rbx
	add rsi, 4096
	mov rdx, rbx
	add rdx, 23040
	call {vg_mlkem16_sample8_start_avx512}
	mov rdi, rbx
	add rdi, 14848
	mov rsi, rbx
	add rsi, 23040
	mov rdx, rbx
	add rdx, 31232
	call {vg_mlkem16_sample8_squeeze_j_avx512}
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 2048
	mov rdx, rbx
	add rdx, 14848
	call {vg_mlkem16_sample8_fin_avx512}
	and r15d, eax
	mov rdi, rbx
	add rdi, 136
	mov rsi, rbx
	add rsi, 4096
	mov rdx, rbx
	add rdx, 23040
	call {vg_mlkem16_sample8_fin3_avx512}
	and r15d, eax
	mov rdi, rbx
	add rdi, 31432
	mov rsi, r14
	add rsi, 408
	mov ecx, 12
22:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 22b
	mov rax, QWORD PTR [r14+792]
	mov QWORD PTR [rbx+31816], rax
	mov rax, QWORD PTR [r14+800]
	mov QWORD PTR [rbx+31824], rax
	mov rax, QWORD PTR [r14+808]
	mov QWORD PTR [rbx+31832], rax
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx], ymm0
	mov eax, 3
	mov BYTE PTR [rbx+32], al
	mov eax, 1
	mov BYTE PTR [rbx+33], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+34], ymm0
	xor eax, eax
	mov BYTE PTR [rbx+66], al
	mov eax, 2
	mov BYTE PTR [rbx+67], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+68], ymm0
	mov eax, 1
	mov BYTE PTR [rbx+100], al
	mov eax, 2
	mov BYTE PTR [rbx+101], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 5632
	mov rdx, rbx
	add rdx, 24512
	call {vg_mlkem16_sample_hash_avx512}
	and r15d, eax
	mov rdi, rbx
	add rdi, 31432
	mov rsi, r14
	add rsi, 816
	mov ecx, 12
23:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 23b
	mov rax, QWORD PTR [r14+1200]
	mov QWORD PTR [rbx+31816], rax
	mov rax, QWORD PTR [r14+1208]
	mov QWORD PTR [rbx+31824], rax
	mov rax, QWORD PTR [r14+1216]
	mov QWORD PTR [rbx+31832], rax
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx], ymm0
	mov eax, 2
	mov BYTE PTR [rbx+32], al
	mov eax, 2
	mov BYTE PTR [rbx+33], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+34], ymm0
	mov eax, 3
	mov BYTE PTR [rbx+66], al
	mov eax, 2
	mov BYTE PTR [rbx+67], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+68], ymm0
	xor eax, eax
	mov BYTE PTR [rbx+100], al
	mov eax, 3
	mov BYTE PTR [rbx+101], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 7168
	mov rdx, rbx
	add rdx, 24512
	call {vg_mlkem16_sample_hash_avx512}
	and r15d, eax
	mov rdi, rbx
	add rdi, 31432
	mov rsi, r14
	add rsi, 1224
	mov ecx, 10
24:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 24b
	mov rax, QWORD PTR [r14+1544]
	mov QWORD PTR [rbx+31752], rax
	mov rax, QWORD PTR [r14+1552]
	mov QWORD PTR [rbx+31760], rax
	mov rax, QWORD PTR [r14+1560]
	mov QWORD PTR [rbx+31768], rax
	xor eax, eax
	mov QWORD PTR [rbx+31776], rax
	mov QWORD PTR [rbx+31784], rax
	mov QWORD PTR [rbx+31792], rax
	mov QWORD PTR [rbx+31800], rax
	mov QWORD PTR [rbx+31808], rax
	mov QWORD PTR [rbx+31816], rax
	mov QWORD PTR [rbx+31824], rax
	mov QWORD PTR [rbx+31832], rax
	mov eax, 6
	mov BYTE PTR [rbx+31776], al
	mov eax, 128
	mov BYTE PTR [rbx+31839], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx], ymm0
	mov eax, 1
	mov BYTE PTR [rbx+32], al
	mov eax, 3
	mov BYTE PTR [rbx+33], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+34], ymm0
	mov eax, 2
	mov BYTE PTR [rbx+66], al
	mov eax, 3
	mov BYTE PTR [rbx+67], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+68], ymm0
	mov eax, 3
	mov BYTE PTR [rbx+100], al
	mov eax, 3
	mov BYTE PTR [rbx+101], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 8704
	mov rdx, rbx
	add rdx, 24512
	call {vg_mlkem16_sample_hash_avx512}
	and r15d, eax
	vmovdqu ymm0, YMMWORD PTR [rbx+31232]
	vmovdqu YMMWORD PTR [rbx+1088], ymm0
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
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 72
	mov edx, 32
	mov rcx, rbx
	add rcx, 1088
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 72
	mov edx, 64
	mov ecx, 6
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 72
	xor edx, edx
	mov rcx, rbx
	add rcx, 1024
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch_avx512}
	test r15d, r15d
	jne 25f
	jmp 26f
25:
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
	mov rdi, r13
	add rdi, 0
	mov rsi, rbx
	add rsi, 2048
	mov rdx, r14
	add rdx, 0
	mov rcx, rbx
	add rcx, 10240
	mov r8, rbx
	add r8, 1248
	mov r9, rbx
	add r9, 14848
	call {vg_mlkem1024_kpke_encrypt_avx512}
26:
	vmovdqu ymm0, YMMWORD PTR [rbx+1024]
	vmovdqu YMMWORD PTR [r12], ymm0
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.cfi_endproc
	.p2align 6
