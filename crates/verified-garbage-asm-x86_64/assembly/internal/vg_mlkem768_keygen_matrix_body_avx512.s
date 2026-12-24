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
	call {vg_mlkem16_prf4_2_4_18688_320_avx512}
	mov rdi, rbx
	add rdi, 18688
	mov rsi, rbx
	add rsi, 7680
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 18816
	mov rsi, rbx
	add rsi, 8192
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 18944
	mov rsi, rbx
	add rsi, 8704
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 19072
	mov rsi, rbx
	add rsi, 9216
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 17160
	mov rsi, rbx
	add rsi, 1056
	mov ecx, 4
21:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 21b
	mov rdi, rbx
	add rdi, 0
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
	xor eax, eax
	mov BYTE PTR [rbx+32], al
	xor eax, eax
	mov BYTE PTR [rbx+33], al
	mov rdi, rbx
	add rdi, 34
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
	mov eax, 1
	mov BYTE PTR [rbx+66], al
	xor eax, eax
	mov BYTE PTR [rbx+67], al
	mov rdi, rbx
	add rdi, 68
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
	mov eax, 2
	mov BYTE PTR [rbx+100], al
	xor eax, eax
	mov BYTE PTR [rbx+101], al
	mov rdi, rbx
	add rdi, 102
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
	mov r9d, 7936
	call {vg_mlkem16_sample_prf_avx512}
	and r15d, eax
	xor eax, eax
	mov QWORD PTR [rbx+16960], rax
	mov QWORD PTR [rbx+16968], rax
	mov QWORD PTR [rbx+16976], rax
	mov QWORD PTR [rbx+16984], rax
	mov QWORD PTR [rbx+16992], rax
	mov QWORD PTR [rbx+17000], rax
	mov QWORD PTR [rbx+17008], rax
	mov QWORD PTR [rbx+17016], rax
	mov QWORD PTR [rbx+17024], rax
	mov QWORD PTR [rbx+17032], rax
	mov QWORD PTR [rbx+17040], rax
	mov QWORD PTR [rbx+17048], rax
	mov QWORD PTR [rbx+17056], rax
	mov QWORD PTR [rbx+17064], rax
	mov QWORD PTR [rbx+17072], rax
	mov QWORD PTR [rbx+17080], rax
	mov QWORD PTR [rbx+17088], rax
	mov QWORD PTR [rbx+17096], rax
	mov QWORD PTR [rbx+17104], rax
	mov QWORD PTR [rbx+17112], rax
	mov QWORD PTR [rbx+17120], rax
	mov QWORD PTR [rbx+17128], rax
	mov QWORD PTR [rbx+17136], rax
	mov QWORD PTR [rbx+17144], rax
	mov QWORD PTR [rbx+17152], rax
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
	mov rdi, r13
	add rdi, 0
	mov rsi, rbx
	add rsi, 18432
	mov rdx, rbx
	add rdx, 21504
	mov rcx, rbx
	add rcx, 6656
	mov r8, rbx
	add r8, 10240
	call {vg_mlkem768_kpke_keygen_ntt_avx512}
	test r15d, r15d
	jne 26f
	jmp 27f
26:
	mov rdi, r12
	add rdi, 0
	mov rsi, rbx
	add rsi, 2048
	mov rdx, rbx
	add rdx, 18432
	mov rcx, rbx
	add rcx, 21504
	mov r8, rbx
	add r8, 10240
	call {vg_mlkem768_kpke_keygen_row_avx512}
27:
	mov rdi, rbx
	add rdi, 17160
	mov rsi, r12
	add rsi, 0
	mov ecx, 34
28:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 28b
	mov rdi, rbx
	add rdi, 0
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
	xor eax, eax
	mov BYTE PTR [rbx+32], al
	mov eax, 1
	mov BYTE PTR [rbx+33], al
	mov rdi, rbx
	add rdi, 34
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
	mov eax, 1
	mov BYTE PTR [rbx+66], al
	mov eax, 1
	mov BYTE PTR [rbx+67], al
	mov rdi, rbx
	add rdi, 68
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
	mov eax, 2
	mov BYTE PTR [rbx+100], al
	mov eax, 1
	mov BYTE PTR [rbx+101], al
	mov rdi, rbx
	add rdi, 102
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
	call {vg_mlkem16_sample_hash2_avx512}
	and r15d, eax
	test r15d, r15d
	jne 213f
	jmp 214f
213:
	mov rdi, r12
	add rdi, 384
	mov rsi, rbx
	add rsi, 3584
	mov rdx, rbx
	add rdx, 18432
	mov rcx, rbx
	add rcx, 22528
	mov r8, rbx
	add r8, 10240
	call {vg_mlkem768_kpke_keygen_row_avx512}
214:
	mov rdi, rbx
	add rdi, 17160
	mov rsi, r12
	add rsi, 272
	mov ecx, 51
215:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 215b
	mov rdi, rbx
	add rdi, 0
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
	xor eax, eax
	mov BYTE PTR [rbx+32], al
	mov eax, 2
	mov BYTE PTR [rbx+33], al
	mov rdi, rbx
	add rdi, 34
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
	mov eax, 1
	mov BYTE PTR [rbx+66], al
	mov eax, 2
	mov BYTE PTR [rbx+67], al
	mov rdi, rbx
	add rdi, 68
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
	mov eax, 2
	mov BYTE PTR [rbx+100], al
	mov eax, 2
	mov BYTE PTR [rbx+101], al
	mov rdi, rbx
	add rdi, 102
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
219:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 219b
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
	call {vg_mlkem16_sample_hash_avx512}
	and r15d, eax
	test r15d, r15d
	jne 220f
	jmp 221f
220:
	mov rdi, r12
	add rdi, 768
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 18432
	mov rcx, rbx
	add rcx, 23552
	mov r8, rbx
	add r8, 10240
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
	add rsi, 16960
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
	add rcx, 680
	mov r8d, 504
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
	mov rdi, r13
	add rdi, 2400
	mov rsi, rbx
	add rsi, 2048
	mov ecx, 144
226:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 226b
	mov eax, 1
	mov QWORD PTR [r13+7008], rax
221:
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbp, QWORD PTR [rbx+848]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
