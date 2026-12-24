// The functions of `src/internal/vg_mlkem768_keygen_matrix_body_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem768_keygen_matrix_body_avx512:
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
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 72
	mov edx, 32
	mov rcx, rbx
	add rcx, 896
	mov r8d, 1
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 72
	mov edx, 33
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
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
21:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 21b
	xor eax, eax
	mov BYTE PTR [rbx+32], al
	xor eax, eax
	mov BYTE PTR [rbx+33], al
	mov rdi, rbx
	add rdi, 34
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
22:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 22b
	mov eax, 1
	mov BYTE PTR [rbx+66], al
	xor eax, eax
	mov BYTE PTR [rbx+67], al
	mov rdi, rbx
	add rdi, 68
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
	mov eax, 2
	mov BYTE PTR [rbx+100], al
	xor eax, eax
	mov BYTE PTR [rbx+101], al
	mov rdi, rbx
	add rdi, 102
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
	xor eax, eax
	mov BYTE PTR [rbx+134], al
	mov eax, 1
	mov BYTE PTR [rbx+135], al
	mov rdi, rbx
	add rdi, 136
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
	mov eax, 1
	mov BYTE PTR [rbx+168], al
	mov eax, 1
	mov BYTE PTR [rbx+169], al
	mov rdi, rbx
	add rdi, 170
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
	mov eax, 2
	mov BYTE PTR [rbx+202], al
	mov eax, 1
	mov BYTE PTR [rbx+203], al
	mov rdi, rbx
	add rdi, 204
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
	mov BYTE PTR [rbx+236], al
	mov eax, 2
	mov BYTE PTR [rbx+237], al
	mov rdi, rbx
	add rdi, 238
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
	mov BYTE PTR [rbx+270], al
	mov eax, 2
	mov BYTE PTR [rbx+271], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, r13
	add rsi, 2400
	mov rdx, rbx
	add rdx, 5120
	call {vg_mlkem16_sample8_start_avx512}
	mov rdi, rbx
	add rdi, 102
	mov rsi, r13
	add rsi, 3936
	mov rdx, rbx
	add rdx, 13312
	call {vg_mlkem16_sample8_start_avx512}
	mov rdi, rbx
	add rdi, 5120
	mov rsi, rbx
	add rsi, 13312
	mov rdx, rbx
	add rdx, 1056
	call {vg_mlkem16_sample8_squeeze_p_avx512}
	mov rdi, rbx
	add rdi, 9000
	mov rsi, rbx
	add rsi, 2048
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 9168
	mov rsi, rbx
	add rsi, 2560
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 9336
	mov rsi, rbx
	add rsi, 3072
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 17192
	mov rsi, rbx
	add rsi, 3584
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 17360
	mov rsi, rbx
	add rsi, 4096
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 17528
	mov rsi, rbx
	add rsi, 4608
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 0
	mov rsi, r13
	add rsi, 2400
	mov rdx, rbx
	add rdx, 5120
	call {vg_mlkem16_sample8_fin3_avx512}
	and r15d, eax
	mov rdi, rbx
	add rdi, 102
	mov rsi, r13
	add rsi, 3936
	mov rdx, rbx
	add rdx, 13312
	call {vg_mlkem16_sample8_fin3_avx512}
	and r15d, eax
	xor eax, eax
	mov QWORD PTR [rbx+11840], rax
	mov QWORD PTR [rbx+11848], rax
	mov QWORD PTR [rbx+11856], rax
	mov QWORD PTR [rbx+11864], rax
	mov QWORD PTR [rbx+11872], rax
	mov QWORD PTR [rbx+11880], rax
	mov QWORD PTR [rbx+11888], rax
	mov QWORD PTR [rbx+11896], rax
	mov QWORD PTR [rbx+11904], rax
	mov QWORD PTR [rbx+11912], rax
	mov QWORD PTR [rbx+11920], rax
	mov QWORD PTR [rbx+11928], rax
	mov QWORD PTR [rbx+11936], rax
	mov QWORD PTR [rbx+11944], rax
	mov QWORD PTR [rbx+11952], rax
	mov QWORD PTR [rbx+11960], rax
	mov QWORD PTR [rbx+11968], rax
	mov QWORD PTR [rbx+11976], rax
	mov QWORD PTR [rbx+11984], rax
	mov QWORD PTR [rbx+11992], rax
	mov QWORD PTR [rbx+12000], rax
	mov QWORD PTR [rbx+12008], rax
	mov QWORD PTR [rbx+12016], rax
	mov QWORD PTR [rbx+12024], rax
	mov QWORD PTR [rbx+12032], rax
	mov rdi, r13
	add rdi, 0
	mov rsi, rbx
	add rsi, 15360
	mov rdx, rbx
	add rdx, 18432
	mov rcx, rbx
	add rcx, 2048
	mov r8, rbx
	add r8, 5120
	call {vg_mlkem768_kpke_keygen_ntt_avx512}
	test r15d, r15d
	jne 29f
	jmp 210f
29:
	mov rdi, r12
	add rdi, 0
	mov rsi, r13
	add rsi, 2400
	mov rdx, rbx
	add rdx, 15360
	mov rcx, rbx
	add rcx, 18432
	mov r8, rbx
	add r8, 5120
	call {vg_mlkem768_kpke_keygen_row_avx512}
210:
	test r15d, r15d
	jne 211f
	jmp 212f
211:
	mov rdi, r12
	add rdi, 384
	mov rsi, r13
	add rsi, 3936
	mov rdx, rbx
	add rdx, 15360
	mov rcx, rbx
	add rcx, 19456
	mov r8, rbx
	add r8, 5120
	call {vg_mlkem768_kpke_keygen_row_avx512}
212:
	mov rdi, rbx
	add rdi, 12040
	mov rsi, r12
	add rsi, 0
	mov ecx, 51
213:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 213b
	mov rdi, rbx
	add rdi, 0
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
	xor eax, eax
	mov BYTE PTR [rbx+32], al
	mov eax, 2
	mov BYTE PTR [rbx+33], al
	mov rdi, rbx
	add rdi, 34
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
	mov eax, 1
	mov BYTE PTR [rbx+66], al
	mov eax, 2
	mov BYTE PTR [rbx+67], al
	mov rdi, rbx
	add rdi, 68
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
	mov eax, 2
	mov BYTE PTR [rbx+100], al
	mov eax, 2
	mov BYTE PTR [rbx+101], al
	mov rdi, rbx
	add rdi, 102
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
	xor eax, eax
	mov BYTE PTR [rbx+134], al
	mov eax, 3
	mov BYTE PTR [rbx+135], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 2048
	mov rdx, rbx
	add rdx, 5120
	call {vg_mlkem16_sample_hash_avx512}
	and r15d, eax
	mov rdi, r13
	add rdi, 5472
	mov rsi, rbx
	add rsi, 2048
	mov ecx, 48
218:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 218b
	test r15d, r15d
	jne 219f
	mov rdi, r13
	add rdi, 2400
	mov ecx, 144
	vpxor ymm0, ymm0, ymm0
221:
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	sub rcx, 1
	jne 221b
	xor eax, eax
	mov QWORD PTR [r13+7008], rax
	jmp 220f
219:
	mov rdi, r12
	add rdi, 768
	mov rsi, r13
	add rsi, 5472
	mov rdx, rbx
	add rdx, 15360
	mov rcx, rbx
	add rcx, 20480
	mov r8, rbx
	add r8, 5120
	call {vg_mlkem768_kpke_keygen_row_avx512}
	mov rdi, r12
	add rdi, 1152
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
222:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 222b
	mov rdi, r13
	add rdi, 1152
	mov rsi, r12
	add rsi, 0
	mov ecx, 37
223:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+8], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+16], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+24], rax
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 223b
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 11840
	mov ecx, 25
224:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 224b
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r12
	add rcx, 408
	mov r8d, 776
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 96
	mov ecx, 6
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r13
	add rcx, 2336
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch_avx512}
	mov rdi, r13
	add rdi, 2368
	mov rsi, r14
	add rsi, 32
	mov ecx, 4
225:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 225b
	mov eax, 1
	mov QWORD PTR [r13+7008], rax
220:
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
