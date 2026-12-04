// The functions of `src/internal/vg_mldsa44_verify_with_cache_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa44_verify_with_cache_shared:
	mov QWORD PTR [rcx+840], rbx
	mov QWORD PTR [rcx+848], rbp
	mov QWORD PTR [rcx+856], r12
	mov QWORD PTR [rcx+864], r13
	mov QWORD PTR [rcx+872], r14
	mov QWORD PTR [rcx+880], r15
	mov rbx, rcx
	mov rbp, rdi
	mov r12, rsi
	mov r13, rdx
	mov r15d, 1
	mov QWORD PTR [rcx+888], r8
	mov rdi, r13
	add rdi, 2336
	mov esi, 84
	mov edx, 80
	mov rcx, rbx
	add rcx, 8192
	mov r8d, 1024
	call {vg_mldsa_hint_bit_unpack}
	mov r15d, eax
	test r15d, r15d
	jne 20f
	jmp 21f
20:
	mov rdi, r13
	add rdi, 32
	mov esi, 576
	mov edx, 131071
	mov ecx, 131072
	mov r8, rbx
	add r8, 16384
	call QWORD PTR [rsp+168]
	mov rdi, rbx
	add rdi, 16384
	mov esi, 130994
	call QWORD PTR [rsp+152]
	and r15d, eax
	mov rdi, r13
	add rdi, 608
	mov esi, 576
	mov edx, 131071
	mov ecx, 131072
	mov r8, rbx
	add r8, 17408
	call QWORD PTR [rsp+168]
	mov rdi, rbx
	add rdi, 17408
	mov esi, 130994
	call QWORD PTR [rsp+152]
	and r15d, eax
	mov rdi, r13
	add rdi, 1184
	mov esi, 576
	mov edx, 131071
	mov ecx, 131072
	mov r8, rbx
	add r8, 18432
	call QWORD PTR [rsp+168]
	mov rdi, rbx
	add rdi, 18432
	mov esi, 130994
	call QWORD PTR [rsp+152]
	and r15d, eax
	mov rdi, r13
	add rdi, 1760
	mov esi, 576
	mov edx, 131071
	mov ecx, 131072
	mov r8, rbx
	add r8, 19456
	call QWORD PTR [rsp+168]
	mov rdi, rbx
	add rdi, 19456
	mov esi, 130994
	call QWORD PTR [rsp+152]
	and r15d, eax
	test r15d, r15d
	jne 22f
	jmp 23f
22:
	mov rdi, rbx
	add rdi, 2560
	mov rsi, rbp
	add rsi, 0
	mov ecx, 2
24:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 24b
	mov rdi, rbx
	add rdi, 2594
	mov rsi, rbp
	add rsi, 0
	mov ecx, 2
25:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 25b
	mov rdi, rbx
	add rdi, 2628
	mov rsi, rbp
	add rsi, 0
	mov ecx, 2
26:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 26b
	mov rdi, rbx
	add rdi, 2662
	mov rsi, rbp
	add rsi, 0
	mov ecx, 2
27:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 27b
	mov rdi, rbx
	add rdi, 2696
	mov rsi, rbp
	add rsi, 0
	mov ecx, 2
28:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 28b
	mov rdi, rbx
	add rdi, 2730
	mov rsi, rbp
	add rsi, 0
	mov ecx, 2
29:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 29b
	mov rdi, rbx
	add rdi, 2764
	mov rsi, rbp
	add rsi, 0
	mov ecx, 2
210:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 210b
	mov rdi, rbx
	add rdi, 2798
	mov rsi, rbp
	add rsi, 0
	mov ecx, 2
211:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 211b
	xor eax, eax
	mov BYTE PTR [rbx+2592], al
	xor eax, eax
	mov BYTE PTR [rbx+2593], al
	mov eax, 1
	mov BYTE PTR [rbx+2626], al
	xor eax, eax
	mov BYTE PTR [rbx+2627], al
	mov eax, 2
	mov BYTE PTR [rbx+2660], al
	xor eax, eax
	mov BYTE PTR [rbx+2661], al
	mov eax, 3
	mov BYTE PTR [rbx+2694], al
	xor eax, eax
	mov BYTE PTR [rbx+2695], al
	xor eax, eax
	mov BYTE PTR [rbx+2728], al
	mov eax, 1
	mov BYTE PTR [rbx+2729], al
	mov eax, 1
	mov BYTE PTR [rbx+2762], al
	mov eax, 1
	mov BYTE PTR [rbx+2763], al
	mov eax, 2
	mov BYTE PTR [rbx+2796], al
	mov eax, 1
	mov BYTE PTR [rbx+2797], al
	mov eax, 3
	mov BYTE PTR [rbx+2830], al
	mov eax, 1
	mov BYTE PTR [rbx+2831], al
	mov rdi, rbx
	add rdi, 2560
	mov rsi, rbx
	add rsi, 28672
	mov rdx, rbx
	add rdx, 61440
	call QWORD PTR [rsp+160]
	and r15d, eax
	test eax, eax
	je 212f
	jmp 213f
212:
	mov rdi, rbx
	add rdi, 28672
	mov ecx, 512
	call {vg_mldsa_mask}
213:
	xor eax, eax
	mov BYTE PTR [rbx+2592], al
	mov eax, 2
	mov BYTE PTR [rbx+2593], al
	mov eax, 1
	mov BYTE PTR [rbx+2626], al
	mov eax, 2
	mov BYTE PTR [rbx+2627], al
	mov eax, 2
	mov BYTE PTR [rbx+2660], al
	mov eax, 2
	mov BYTE PTR [rbx+2661], al
	mov eax, 3
	mov BYTE PTR [rbx+2694], al
	mov eax, 2
	mov BYTE PTR [rbx+2695], al
	xor eax, eax
	mov BYTE PTR [rbx+2728], al
	mov eax, 3
	mov BYTE PTR [rbx+2729], al
	mov eax, 1
	mov BYTE PTR [rbx+2762], al
	mov eax, 3
	mov BYTE PTR [rbx+2763], al
	mov eax, 2
	mov BYTE PTR [rbx+2796], al
	mov eax, 3
	mov BYTE PTR [rbx+2797], al
	mov eax, 3
	mov BYTE PTR [rbx+2830], al
	mov eax, 3
	mov BYTE PTR [rbx+2831], al
	mov rdi, rbx
	add rdi, 2560
	mov rsi, rbx
	add rsi, 36864
	mov rdx, rbx
	add rdx, 61440
	call QWORD PTR [rsp+160]
	and r15d, eax
	test eax, eax
	je 214f
	jmp 215f
214:
	mov rdi, rbx
	add rdi, 36864
	mov ecx, 512
	call {vg_mldsa_mask}
215:
	mov rdi, r13
	add rdi, 0
	mov esi, 32
	mov edx, 39
	mov rcx, rbx
	add rcx, 23552
	mov r8, rbx
	add r8, 4096
	call {vg_mldsa_sample_in_ball}
	and r15d, eax
	mov rdi, rbx
	add rdi, 23552
	mov ecx, 64
	call {vg_mldsa_mask}
	mov rdi, rbx
	add rdi, 16384
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+104]
	mov rdi, rbx
	add rdi, 17408
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+104]
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+104]
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+104]
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+104]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 28672
	mov rdx, rbx
	add rdx, 16384
	call QWORD PTR [rsp+128]
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 216f
	mov rdi, rbp
	add rdi, 32
	mov rsi, rbx
	add rsi, 24576
	call QWORD PTR [rsp+176]
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+104]
	jmp 217f
216:
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbp
	add rsi, 1312
	mov ecx, 64
218:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 218b
217:
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 23552
	mov rdx, rbx
	add rdx, 24576
	call QWORD PTR [rsp+120]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 25600
	call QWORD PTR [rsp+136]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+112]
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 26624
	mov edx, 95232
	mov rcx, rbx
	add rcx, 27648
	call QWORD PTR [rsp+144]
	mov rdi, rbx
	add rdi, 27648
	mov esi, 43
	mov rdx, rbx
	add rdx, 1024
	mov ecx, 192
	call QWORD PTR [rsp+184]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 32768
	mov rdx, rbx
	add rdx, 16384
	call QWORD PTR [rsp+128]
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 219f
	mov rdi, rbp
	add rdi, 352
	mov rsi, rbx
	add rsi, 24576
	call QWORD PTR [rsp+176]
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+104]
	jmp 220f
219:
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbp
	add rsi, 2336
	mov ecx, 64
221:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 221b
220:
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 23552
	mov rdx, rbx
	add rdx, 24576
	call QWORD PTR [rsp+120]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 25600
	call QWORD PTR [rsp+136]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+112]
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 26624
	mov edx, 95232
	mov rcx, rbx
	add rcx, 27648
	call QWORD PTR [rsp+144]
	mov rdi, rbx
	add rdi, 27648
	mov esi, 43
	mov rdx, rbx
	add rdx, 1216
	mov ecx, 192
	call QWORD PTR [rsp+184]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 36864
	mov rdx, rbx
	add rdx, 16384
	call QWORD PTR [rsp+128]
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 222f
	mov rdi, rbp
	add rdi, 672
	mov rsi, rbx
	add rsi, 24576
	call QWORD PTR [rsp+176]
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+104]
	jmp 223f
222:
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbp
	add rsi, 3360
	mov ecx, 64
224:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 224b
223:
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 23552
	mov rdx, rbx
	add rdx, 24576
	call QWORD PTR [rsp+120]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 25600
	call QWORD PTR [rsp+136]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+112]
	mov rdi, rbx
	add rdi, 10240
	mov rsi, rbx
	add rsi, 26624
	mov edx, 95232
	mov rcx, rbx
	add rcx, 27648
	call QWORD PTR [rsp+144]
	mov rdi, rbx
	add rdi, 27648
	mov esi, 43
	mov rdx, rbx
	add rdx, 1408
	mov ecx, 192
	call QWORD PTR [rsp+184]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 40960
	mov rdx, rbx
	add rdx, 16384
	call QWORD PTR [rsp+128]
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 225f
	mov rdi, rbp
	add rdi, 992
	mov rsi, rbx
	add rsi, 24576
	call QWORD PTR [rsp+176]
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+104]
	jmp 226f
225:
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbp
	add rsi, 4384
	mov ecx, 64
227:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 227b
226:
	mov rdi, rbx
	add rdi, 25600
	mov rsi, rbx
	add rsi, 23552
	mov rdx, rbx
	add rdx, 24576
	call QWORD PTR [rsp+120]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 25600
	call QWORD PTR [rsp+136]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+112]
	mov rdi, rbx
	add rdi, 11264
	mov rsi, rbx
	add rsi, 26624
	mov edx, 95232
	mov rcx, rbx
	add rcx, 27648
	call QWORD PTR [rsp+144]
	mov rdi, rbx
	add rdi, 27648
	mov esi, 43
	mov rdx, rbx
	add rdx, 1600
	mov ecx, 192
	call QWORD PTR [rsp+184]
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
	mov rcx, r12
	add rcx, 0
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 64
	mov rcx, rbx
	add rcx, 1024
	mov r8d, 768
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 16
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 2048
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
	mov rsi, rbx
	add rsi, 2048
	mov rdi, r13
	add rdi, 0
	mov ecx, 32
	mov edx, 0
228:
	movzx eax, BYTE PTR [rsi]
	movzx r8d, BYTE PTR [rdi]
	xor rax, r8
	or rdx, rax
	add rsi, 1
	add rdi, 1
	sub rcx, 1
	jne 228b
	sub rdx, 1
	sbb rax, rax
	and r15d, eax
23:
21:
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbp, QWORD PTR [rbx+848]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
