// The functions of `src/internal/vg_mlkem1024_encaps_h_body_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_encaps_h_body_avx512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov QWORD PTR [r9+840], rbx
	mov QWORD PTR [r9+848], rbp
	mov QWORD PTR [r9+856], r12
	mov QWORD PTR [r9+864], r13
	mov QWORD PTR [r9+872], r14
	mov QWORD PTR [r9+880], r15
	mov rbx, r9
	mov rbp, rdx
	mov r12, rcx
	mov r13, r8
	mov r14, rdi
	mov r15d, 1
	mov rdi, rbx
	add rdi, 1088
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
	mov rdi, rbx
	add rdi, 1248
	mov rsi, rbp
	add rsi, 0
	mov ecx, 4
21:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 21b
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
	mov rdi, rbx
	add rdi, 904
	mov rsi, r14
	add rsi, 1536
	mov ecx, 4
22:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 22b
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
23:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 23b
	xor eax, eax
	mov BYTE PTR [rbx+32], al
	xor eax, eax
	mov BYTE PTR [rbx+33], al
	mov rdi, rbx
	add rdi, 34
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
24:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 24b
	mov eax, 1
	mov BYTE PTR [rbx+66], al
	xor eax, eax
	mov BYTE PTR [rbx+67], al
	mov rdi, rbx
	add rdi, 68
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
25:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 25b
	mov eax, 2
	mov BYTE PTR [rbx+100], al
	xor eax, eax
	mov BYTE PTR [rbx+101], al
	mov rdi, rbx
	add rdi, 102
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
26:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 26b
	mov eax, 3
	mov BYTE PTR [rbx+134], al
	xor eax, eax
	mov BYTE PTR [rbx+135], al
	mov rdi, rbx
	add rdi, 136
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
27:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 27b
	xor eax, eax
	mov BYTE PTR [rbx+168], al
	mov eax, 1
	mov BYTE PTR [rbx+169], al
	mov rdi, rbx
	add rdi, 170
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
28:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 28b
	mov eax, 1
	mov BYTE PTR [rbx+202], al
	mov eax, 1
	mov BYTE PTR [rbx+203], al
	mov rdi, rbx
	add rdi, 204
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
29:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 29b
	mov eax, 2
	mov BYTE PTR [rbx+236], al
	mov eax, 1
	mov BYTE PTR [rbx+237], al
	mov rdi, rbx
	add rdi, 238
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
210:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 210b
	mov eax, 3
	mov BYTE PTR [rbx+270], al
	mov eax, 1
	mov BYTE PTR [rbx+271], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 4096
	mov rdx, rbx
	add rdx, 16896
	call {vg_mlkem16_sample8_start_avx512}
	mov rdi, rbx
	add rdi, 136
	mov rsi, rbx
	add rsi, 6144
	mov rdx, rbx
	add rdx, 25088
	call {vg_mlkem16_sample8_start_avx512}
	mov rdi, rbx
	add rdi, 16896
	mov rsi, rbx
	add rsi, 25088
	call {vg_mlkem16_sample8_squeeze_avx512}
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 4096
	mov rdx, rbx
	add rdx, 16896
	call {vg_mlkem16_sample8_fin_avx512}
	and r15d, eax
	mov rdi, rbx
	add rdi, 136
	mov rsi, rbx
	add rsi, 6144
	mov rdx, rbx
	add rdx, 25088
	call {vg_mlkem16_sample8_fin_avx512}
	and r15d, eax
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
211:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 211b
	xor eax, eax
	mov BYTE PTR [rbx+32], al
	mov eax, 2
	mov BYTE PTR [rbx+33], al
	mov rdi, rbx
	add rdi, 34
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
212:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 212b
	mov eax, 1
	mov BYTE PTR [rbx+66], al
	mov eax, 2
	mov BYTE PTR [rbx+67], al
	mov rdi, rbx
	add rdi, 68
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
213:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 213b
	mov eax, 2
	mov BYTE PTR [rbx+100], al
	mov eax, 2
	mov BYTE PTR [rbx+101], al
	mov rdi, rbx
	add rdi, 102
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
214:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 214b
	mov eax, 3
	mov BYTE PTR [rbx+134], al
	mov eax, 2
	mov BYTE PTR [rbx+135], al
	mov rdi, rbx
	add rdi, 136
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
215:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 215b
	xor eax, eax
	mov BYTE PTR [rbx+168], al
	mov eax, 3
	mov BYTE PTR [rbx+169], al
	mov rdi, rbx
	add rdi, 170
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
216:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 216b
	mov eax, 1
	mov BYTE PTR [rbx+202], al
	mov eax, 3
	mov BYTE PTR [rbx+203], al
	mov rdi, rbx
	add rdi, 204
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
217:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 217b
	mov eax, 2
	mov BYTE PTR [rbx+236], al
	mov eax, 3
	mov BYTE PTR [rbx+237], al
	mov rdi, rbx
	add rdi, 238
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
218:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 218b
	mov eax, 3
	mov BYTE PTR [rbx+270], al
	mov eax, 3
	mov BYTE PTR [rbx+271], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 8192
	mov rdx, rbx
	add rdx, 16896
	call {vg_mlkem16_sample8_start_avx512}
	mov rdi, rbx
	add rdi, 136
	mov rsi, rbx
	add rsi, 10240
	mov rdx, rbx
	add rdx, 25088
	call {vg_mlkem16_sample8_start_avx512}
	mov rdi, rbx
	add rdi, 16896
	mov rsi, rbx
	add rsi, 25088
	call {vg_mlkem16_sample8_squeeze_avx512}
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 8192
	mov rdx, rbx
	add rdx, 16896
	call {vg_mlkem16_sample8_fin_avx512}
	and r15d, eax
	mov rdi, rbx
	add rdi, 136
	mov rsi, rbx
	add rsi, 10240
	mov rdx, rbx
	add rdx, 25088
	call {vg_mlkem16_sample8_fin_avx512}
	and r15d, eax
	test r15d, r15d
	jne 219f
	jmp 220f
219:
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
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 32
	mov rcx, rbx
	add rcx, 896
	mov r8d, 1
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 33
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 25088
	mov r8d, 128
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
	mov rdi, rbx
	add rdi, 16896
	mov rsi, rbx
	add rsi, 1056
	mov r8, rbx
	add r8, 25216
	mov edx, 8
	mov r9d, 7937
	call {vg_mlkem_prf8_avx512}
	mov rdi, rbx
	add rdi, 25088
	mov rsi, rbx
	add rsi, 12288
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 25216
	mov rsi, rbx
	add rsi, 12800
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 25344
	mov rsi, rbx
	add rsi, 13312
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 25472
	mov rsi, rbx
	add rsi, 13824
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 14336
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 25728
	mov rsi, rbx
	add rsi, 14848
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 25856
	mov rsi, rbx
	add rsi, 15360
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 25984
	mov rsi, rbx
	add rsi, 15872
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 26112
	mov rsi, rbx
	add rsi, 16384
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, r13
	add rdi, 0
	mov rsi, rbx
	add rsi, 4096
	mov rdx, r14
	add rdx, 0
	mov rcx, rbx
	add rcx, 12288
	mov r8, rbx
	add r8, 1248
	mov r9, rbx
	add r9, 16896
	call {vg_mlkem1024_kpke_encrypt_avx512}
220:
	mov rdi, r12
	add rdi, 0
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
221:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 221b
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbp, QWORD PTR [rbx+848]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.cfi_endproc
	.p2align 6
