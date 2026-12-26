// The functions of `src/internal/vg_mlkem768_encaps_h_body_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem768_encaps_h_body_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [r9+840], rbx
	mov QWORD PTR [r9+848], rbp
	mov QWORD PTR [r9+856], r12
	mov QWORD PTR [r9+864], r13
	mov QWORD PTR [r9+872], r14
	mov QWORD PTR [r9+880], r15
	mov rbx, r9
	mov r12, rcx
	mov r13, r8
	mov r14, rdi
	mov r15d, 1
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rbx+1056], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu YMMWORD PTR [rbx+1248], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+1248]
	vmovdqu YMMWORD PTR [rbx+1024], ymm0
	vmovdqu ymm0, YMMWORD PTR [r14+1152]
	vmovdqu YMMWORD PTR [rbx+904], ymm0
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
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+136], ymm0
	mov eax, 1
	mov BYTE PTR [rbx+168], al
	mov eax, 1
	mov BYTE PTR [rbx+169], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+170], ymm0
	mov eax, 2
	mov BYTE PTR [rbx+202], al
	mov eax, 1
	mov BYTE PTR [rbx+203], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+204], ymm0
	xor eax, eax
	mov BYTE PTR [rbx+236], al
	mov eax, 2
	mov BYTE PTR [rbx+237], al
	vmovdqu ymm0, YMMWORD PTR [rbx+904]
	vmovdqu YMMWORD PTR [rbx+238], ymm0
	mov eax, 1
	mov BYTE PTR [rbx+270], al
	mov eax, 2
	mov BYTE PTR [rbx+271], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 2048
	mov rdx, rbx
	add rdx, 10240
	call {vg_mlkem16_sample8_start_avx512}
	mov rdi, rbx
	add rdi, 102
	mov rsi, rbx
	add rsi, 3584
	mov rdx, rbx
	add rdx, 18432
	call {vg_mlkem16_sample8_start_avx512}
	mov rdi, rbx
	add rdi, 10240
	mov rsi, rbx
	add rsi, 18432
	mov rdx, rbx
	add rdx, 1024
	call {vg_mlkem16_sample8_squeeze_g_avx512}
	vmovdqu ymm0, YMMWORD PTR [rbx+14120]
	vmovdqu YMMWORD PTR [rbx+1024], ymm0
	vmovdqu ymm0, YMMWORD PTR [rbx+14152]
	vmovdqu YMMWORD PTR [rbx+1056], ymm0
	mov rdi, rbx
	add rdi, 14288
	mov rsi, rbx
	add rsi, 8192
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 14456
	mov rsi, rbx
	add rsi, 8704
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 22480
	mov rsi, rbx
	add rsi, 9216
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 22648
	mov rsi, rbx
	add rsi, 9728
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 2048
	mov rdx, rbx
	add rdx, 10240
	call {vg_mlkem16_sample8_fin3_avx512}
	and r15d, eax
	mov rdi, rbx
	add rdi, 102
	mov rsi, rbx
	add rsi, 3584
	mov rdx, rbx
	add rdx, 18432
	call {vg_mlkem16_sample8_fin3_avx512}
	and r15d, eax
	vmovdqu ymm0, YMMWORD PTR [rbx+1056]
	vmovdqu YMMWORD PTR [rbx+17160], ymm0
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
	mov r9d, 7936
	call {vg_mlkem16_sample_prf_avx512}
	and r15d, eax
	mov rdi, rbx
	add rdi, 17664
	mov rsi, rbx
	add rsi, 6656
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 17792
	mov rsi, rbx
	add rsi, 7168
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 17920
	mov rsi, rbx
	add rsi, 7680
	call {vg_mlkem16_cbd2_avx512}
	test r15d, r15d
	jne 20f
	jmp 21f
20:
	mov rdi, r13
	add rdi, 0
	mov rsi, rbx
	add rsi, 2048
	mov rdx, r14
	add rdx, 0
	mov rcx, rbx
	add rcx, 6656
	mov r8, rbx
	add r8, 1248
	mov r9, rbx
	add r9, 10240
	call {vg_mlkem768_kpke_encrypt_avx512}
21:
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
