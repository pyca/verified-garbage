// The functions of `src/internal/vg_mlkem768_decaps_body_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem768_decaps_body_avx512:
	mov QWORD PTR [rcx+840], rbx
	mov QWORD PTR [rcx+848], rbp
	mov QWORD PTR [rcx+856], r12
	mov QWORD PTR [rcx+864], r13
	mov QWORD PTR [rcx+872], r14
	mov QWORD PTR [rcx+880], r15
	mov rbx, rcx
	mov rbp, rdi
	mov r14, rsi
	mov r12, rdx
	mov r15d, 1
	mov rdi, rbx
	add rdi, 1248
	mov rsi, rbp
	add rsi, 0
	mov rdx, r14
	add rdx, 0
	mov rcx, rbx
	add rcx, 12288
	call {vg_mlkem768_kpke_decrypt_avx512}
	mov rdi, rbx
	add rdi, 904
	mov rsi, rbp
	add rsi, 2304
	mov ecx, 4
20:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 20b
	xor eax, eax
	mov QWORD PTR [rbx+28672], rax
	mov QWORD PTR [rbx+28680], rax
	mov QWORD PTR [rbx+28688], rax
	mov QWORD PTR [rbx+28696], rax
	mov QWORD PTR [rbx+28704], rax
	mov QWORD PTR [rbx+28712], rax
	mov QWORD PTR [rbx+28720], rax
	mov QWORD PTR [rbx+28728], rax
	mov QWORD PTR [rbx+28736], rax
	mov QWORD PTR [rbx+28744], rax
	mov QWORD PTR [rbx+28752], rax
	mov QWORD PTR [rbx+28760], rax
	mov QWORD PTR [rbx+28768], rax
	mov QWORD PTR [rbx+28776], rax
	mov QWORD PTR [rbx+28784], rax
	mov QWORD PTR [rbx+28792], rax
	mov QWORD PTR [rbx+28800], rax
	mov QWORD PTR [rbx+28808], rax
	mov QWORD PTR [rbx+28816], rax
	mov QWORD PTR [rbx+28824], rax
	mov QWORD PTR [rbx+28832], rax
	mov QWORD PTR [rbx+28840], rax
	mov QWORD PTR [rbx+28848], rax
	mov QWORD PTR [rbx+28856], rax
	mov QWORD PTR [rbx+28864], rax
	mov rdi, rbx
	add rdi, 28872
	mov rsi, rbp
	add rsi, 2368
	mov ecx, 4
21:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 21b
	mov rdi, rbx
	add rdi, 28904
	mov rsi, r14
	add rsi, 0
	mov ecx, 47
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
	xor eax, eax
	mov BYTE PTR [rbx+134], al
	mov eax, 1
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
	mov eax, 1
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
	mov eax, 2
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
	xor eax, eax
	mov BYTE PTR [rbx+236], al
	mov eax, 2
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
	mov eax, 1
	mov BYTE PTR [rbx+270], al
	mov eax, 2
	mov BYTE PTR [rbx+271], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 4096
	mov rdx, rbx
	add rdx, 12288
	call {vg_mlkem16_sample8_start_avx512}
	mov rdi, rbx
	add rdi, 102
	mov rsi, rbx
	add rsi, 5632
	mov rdx, rbx
	add rdx, 20480
	call {vg_mlkem16_sample8_start_avx512}
	mov rdi, rbx
	add rdi, 1024
	mov rsi, rbx
	add rsi, 1248
	mov ecx, 4
211:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 211b
	mov rdi, rbx
	add rdi, 1056
	mov rsi, rbp
	add rsi, 2336
	mov ecx, 4
212:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 212b
	mov rdi, rbx
	add rdi, 12288
	mov r11, rbx
	add r11, 1024
	mov rax, QWORD PTR [r11]
	mov QWORD PTR [rdi+24], rax
	mov rax, QWORD PTR [r11+8]
	mov QWORD PTR [rdi+56], rax
	mov rax, QWORD PTR [r11+16]
	mov QWORD PTR [rdi+88], rax
	mov rax, QWORD PTR [r11+24]
	mov QWORD PTR [rdi+120], rax
	mov rax, QWORD PTR [r11+32]
	mov QWORD PTR [rdi+152], rax
	mov rax, QWORD PTR [r11+40]
	mov QWORD PTR [rdi+184], rax
	mov rax, QWORD PTR [r11+48]
	mov QWORD PTR [rdi+216], rax
	mov rax, QWORD PTR [r11+56]
	mov QWORD PTR [rdi+248], rax
	movabs rax, -9223372036854775802
	mov QWORD PTR [rdi+280], rax
	xor eax, eax
	mov QWORD PTR [rdi+312], rax
	xor eax, eax
	mov QWORD PTR [rdi+344], rax
	xor eax, eax
	mov QWORD PTR [rdi+376], rax
	xor eax, eax
	mov QWORD PTR [rdi+408], rax
	xor eax, eax
	mov QWORD PTR [rdi+440], rax
	xor eax, eax
	mov QWORD PTR [rdi+472], rax
	xor eax, eax
	mov QWORD PTR [rdi+504], rax
	xor eax, eax
	mov QWORD PTR [rdi+536], rax
	xor eax, eax
	mov QWORD PTR [rdi+568], rax
	xor eax, eax
	mov QWORD PTR [rdi+600], rax
	xor eax, eax
	mov QWORD PTR [rdi+632], rax
	xor eax, eax
	mov QWORD PTR [rdi+664], rax
	xor eax, eax
	mov QWORD PTR [rdi+696], rax
	xor eax, eax
	mov QWORD PTR [rdi+728], rax
	xor eax, eax
	mov QWORD PTR [rdi+760], rax
	xor eax, eax
	mov QWORD PTR [rdi+792], rax
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 20480
	mov rdx, rbx
	add rdx, 28672
	call {vg_mlkem16_sample8_squeeze_j_avx512}
	mov rdi, rbx
	add rdi, 1024
	mov rsi, rbx
	add rsi, 16168
	mov ecx, 8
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
	add rsi, 4096
	mov rdx, rbx
	add rdx, 12288
	call {vg_mlkem16_sample8_fin3_avx512}
	and r15d, eax
	mov rdi, rbx
	add rdi, 102
	mov rsi, rbx
	add rsi, 5632
	mov rdx, rbx
	add rdx, 20480
	call {vg_mlkem16_sample8_fin3_avx512}
	and r15d, eax
	mov rdi, rbx
	add rdi, 28872
	mov rsi, r14
	add rsi, 376
	mov ecx, 51
214:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 214b
	mov rdi, rbx
	add rdi, 0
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
	mov BYTE PTR [rbx+32], al
	mov eax, 2
	mov BYTE PTR [rbx+33], al
	mov rdi, rbx
	add rdi, 34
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
	mov BYTE PTR [rbx+66], al
	mov eax, 2
	mov BYTE PTR [rbx+67], al
	mov rdi, rbx
	add rdi, 68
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
	mov BYTE PTR [rbx+100], al
	mov eax, 2
	mov BYTE PTR [rbx+101], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 7168
	mov rdx, rbx
	add rdx, 21952
	call {vg_mlkem16_sample_hash_avx512}
	and r15d, eax
	mov rdi, rbx
	add rdi, 28872
	mov rsi, r14
	add rsi, 784
	mov ecx, 38
218:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 218b
	xor eax, eax
	mov QWORD PTR [rbx+29176], rax
	mov QWORD PTR [rbx+29184], rax
	mov QWORD PTR [rbx+29192], rax
	mov QWORD PTR [rbx+29200], rax
	mov QWORD PTR [rbx+29208], rax
	mov QWORD PTR [rbx+29216], rax
	mov QWORD PTR [rbx+29224], rax
	mov QWORD PTR [rbx+29232], rax
	mov QWORD PTR [rbx+29240], rax
	mov QWORD PTR [rbx+29248], rax
	mov QWORD PTR [rbx+29256], rax
	mov QWORD PTR [rbx+29264], rax
	mov QWORD PTR [rbx+29272], rax
	mov eax, 31
	mov BYTE PTR [rbx+29176], al
	mov eax, 128
	mov BYTE PTR [rbx+29279], al
	mov rdi, rbx
	add rdi, 29280
	mov rsi, rbx
	add rsi, 1056
	mov ecx, 4
219:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 219b
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 8704
	mov rdx, rbx
	add rdx, 21952
	call {vg_mlkem16_prf_j_avx512}
	mov rdi, rbx
	add rdi, 1280
	mov rsi, rbx
	add rsi, 28672
	mov ecx, 4
220:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 220b
	mov rdi, rbx
	add rdi, 24320
	mov rsi, rbx
	add rsi, 8704
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 24824
	mov rsi, rbx
	add rsi, 9216
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 25328
	mov rsi, rbx
	add rsi, 9728
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 24488
	mov rsi, rbx
	add rsi, 10240
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 24992
	mov rsi, rbx
	add rsi, 10752
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 25496
	mov rsi, rbx
	add rsi, 11264
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 24656
	mov rsi, rbx
	add rsi, 11776
	call {vg_mlkem16_cbd2_avx512}
	test r15d, r15d
	jne 221f
	jmp 222f
221:
	mov rdi, rbx
	add rdi, 2048
	mov rsi, rbx
	add rsi, 4096
	mov rdx, rbp
	add rdx, 1152
	mov rcx, rbx
	add rcx, 8704
	mov r8, rbx
	add r8, 1248
	mov r9, rbx
	add r9, 12288
	call {vg_mlkem768_kpke_encrypt_avx512}
222:
	mov rsi, r14
	mov rdi, rbx
	add rdi, 2048
	mov ecx, 136
	mov edx, 0
223:
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rdi]
	xor rax, r8
	or rdx, rax
	add rsi, 8
	add rdi, 8
	sub rcx, 1
	jne 223b
	sub rdx, 1
	sbb rax, rax
	mov rsi, rbx
	add rsi, 1024
	mov rdi, rbx
	add rdi, 1280
	mov r8, r12
	mov ecx, 32
224:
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
	jne 224b
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbp, QWORD PTR [rbx+848]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
