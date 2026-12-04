// The functions of `src/internal/vg_mldsa87_verify_with_cache_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_verify_with_cache_shared:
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
	add rdi, 4544
	mov esi, 83
	mov edx, 75
	mov rcx, rbx
	add rcx, 8192
	mov r8d, 2048
	call {vg_mldsa_hint_bit_unpack}
	mov r15d, eax
	test r15d, r15d
	jne 20f
	jmp 21f
20:
	mov rdi, r13
	add rdi, 64
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 16384
	call QWORD PTR [rsp+168]
	mov rdi, rbx
	add rdi, 16384
	mov esi, 524168
	call QWORD PTR [rsp+152]
	and r15d, eax
	mov rdi, r13
	add rdi, 704
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 17408
	call QWORD PTR [rsp+168]
	mov rdi, rbx
	add rdi, 17408
	mov esi, 524168
	call QWORD PTR [rsp+152]
	and r15d, eax
	mov rdi, r13
	add rdi, 1344
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 18432
	call QWORD PTR [rsp+168]
	mov rdi, rbx
	add rdi, 18432
	mov esi, 524168
	call QWORD PTR [rsp+152]
	and r15d, eax
	mov rdi, r13
	add rdi, 1984
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 19456
	call QWORD PTR [rsp+168]
	mov rdi, rbx
	add rdi, 19456
	mov esi, 524168
	call QWORD PTR [rsp+152]
	and r15d, eax
	mov rdi, r13
	add rdi, 2624
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 20480
	call QWORD PTR [rsp+168]
	mov rdi, rbx
	add rdi, 20480
	mov esi, 524168
	call QWORD PTR [rsp+152]
	and r15d, eax
	mov rdi, r13
	add rdi, 3264
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 21504
	call QWORD PTR [rsp+168]
	mov rdi, rbx
	add rdi, 21504
	mov esi, 524168
	call QWORD PTR [rsp+152]
	and r15d, eax
	mov rdi, r13
	add rdi, 3904
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 22528
	call QWORD PTR [rsp+168]
	mov rdi, rbx
	add rdi, 22528
	mov esi, 524168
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
	mov eax, 4
	mov BYTE PTR [rbx+2728], al
	xor eax, eax
	mov BYTE PTR [rbx+2729], al
	mov eax, 5
	mov BYTE PTR [rbx+2762], al
	xor eax, eax
	mov BYTE PTR [rbx+2763], al
	mov eax, 6
	mov BYTE PTR [rbx+2796], al
	xor eax, eax
	mov BYTE PTR [rbx+2797], al
	xor eax, eax
	mov BYTE PTR [rbx+2830], al
	mov eax, 1
	mov BYTE PTR [rbx+2831], al
	mov rdi, rbx
	add rdi, 2560
	mov rsi, rbx
	add rsi, 28672
	mov rdx, rbx
	add rdx, 94208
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
	mov eax, 1
	mov BYTE PTR [rbx+2592], al
	mov eax, 1
	mov BYTE PTR [rbx+2593], al
	mov eax, 2
	mov BYTE PTR [rbx+2626], al
	mov eax, 1
	mov BYTE PTR [rbx+2627], al
	mov eax, 3
	mov BYTE PTR [rbx+2660], al
	mov eax, 1
	mov BYTE PTR [rbx+2661], al
	mov eax, 4
	mov BYTE PTR [rbx+2694], al
	mov eax, 1
	mov BYTE PTR [rbx+2695], al
	mov eax, 5
	mov BYTE PTR [rbx+2728], al
	mov eax, 1
	mov BYTE PTR [rbx+2729], al
	mov eax, 6
	mov BYTE PTR [rbx+2762], al
	mov eax, 1
	mov BYTE PTR [rbx+2763], al
	xor eax, eax
	mov BYTE PTR [rbx+2796], al
	mov eax, 2
	mov BYTE PTR [rbx+2797], al
	mov eax, 1
	mov BYTE PTR [rbx+2830], al
	mov eax, 2
	mov BYTE PTR [rbx+2831], al
	mov rdi, rbx
	add rdi, 2560
	mov rsi, rbx
	add rsi, 36864
	mov rdx, rbx
	add rdx, 94208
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
	mov eax, 2
	mov BYTE PTR [rbx+2592], al
	mov eax, 2
	mov BYTE PTR [rbx+2593], al
	mov eax, 3
	mov BYTE PTR [rbx+2626], al
	mov eax, 2
	mov BYTE PTR [rbx+2627], al
	mov eax, 4
	mov BYTE PTR [rbx+2660], al
	mov eax, 2
	mov BYTE PTR [rbx+2661], al
	mov eax, 5
	mov BYTE PTR [rbx+2694], al
	mov eax, 2
	mov BYTE PTR [rbx+2695], al
	mov eax, 6
	mov BYTE PTR [rbx+2728], al
	mov eax, 2
	mov BYTE PTR [rbx+2729], al
	xor eax, eax
	mov BYTE PTR [rbx+2762], al
	mov eax, 3
	mov BYTE PTR [rbx+2763], al
	mov eax, 1
	mov BYTE PTR [rbx+2796], al
	mov eax, 3
	mov BYTE PTR [rbx+2797], al
	mov eax, 2
	mov BYTE PTR [rbx+2830], al
	mov eax, 3
	mov BYTE PTR [rbx+2831], al
	mov rdi, rbx
	add rdi, 2560
	mov rsi, rbx
	add rsi, 45056
	mov rdx, rbx
	add rdx, 94208
	call QWORD PTR [rsp+160]
	and r15d, eax
	test eax, eax
	je 216f
	jmp 217f
216:
	mov rdi, rbx
	add rdi, 45056
	mov ecx, 512
	call {vg_mldsa_mask}
217:
	mov eax, 3
	mov BYTE PTR [rbx+2592], al
	mov eax, 3
	mov BYTE PTR [rbx+2593], al
	mov eax, 4
	mov BYTE PTR [rbx+2626], al
	mov eax, 3
	mov BYTE PTR [rbx+2627], al
	mov eax, 5
	mov BYTE PTR [rbx+2660], al
	mov eax, 3
	mov BYTE PTR [rbx+2661], al
	mov eax, 6
	mov BYTE PTR [rbx+2694], al
	mov eax, 3
	mov BYTE PTR [rbx+2695], al
	xor eax, eax
	mov BYTE PTR [rbx+2728], al
	mov eax, 4
	mov BYTE PTR [rbx+2729], al
	mov eax, 1
	mov BYTE PTR [rbx+2762], al
	mov eax, 4
	mov BYTE PTR [rbx+2763], al
	mov eax, 2
	mov BYTE PTR [rbx+2796], al
	mov eax, 4
	mov BYTE PTR [rbx+2797], al
	mov eax, 3
	mov BYTE PTR [rbx+2830], al
	mov eax, 4
	mov BYTE PTR [rbx+2831], al
	mov rdi, rbx
	add rdi, 2560
	mov rsi, rbx
	add rsi, 53248
	mov rdx, rbx
	add rdx, 94208
	call QWORD PTR [rsp+160]
	and r15d, eax
	test eax, eax
	je 218f
	jmp 219f
218:
	mov rdi, rbx
	add rdi, 53248
	mov ecx, 512
	call {vg_mldsa_mask}
219:
	mov eax, 4
	mov BYTE PTR [rbx+2592], al
	mov eax, 4
	mov BYTE PTR [rbx+2593], al
	mov eax, 5
	mov BYTE PTR [rbx+2626], al
	mov eax, 4
	mov BYTE PTR [rbx+2627], al
	mov eax, 6
	mov BYTE PTR [rbx+2660], al
	mov eax, 4
	mov BYTE PTR [rbx+2661], al
	xor eax, eax
	mov BYTE PTR [rbx+2694], al
	mov eax, 5
	mov BYTE PTR [rbx+2695], al
	mov eax, 1
	mov BYTE PTR [rbx+2728], al
	mov eax, 5
	mov BYTE PTR [rbx+2729], al
	mov eax, 2
	mov BYTE PTR [rbx+2762], al
	mov eax, 5
	mov BYTE PTR [rbx+2763], al
	mov eax, 3
	mov BYTE PTR [rbx+2796], al
	mov eax, 5
	mov BYTE PTR [rbx+2797], al
	mov eax, 4
	mov BYTE PTR [rbx+2830], al
	mov eax, 5
	mov BYTE PTR [rbx+2831], al
	mov rdi, rbx
	add rdi, 2560
	mov rsi, rbx
	add rsi, 61440
	mov rdx, rbx
	add rdx, 94208
	call QWORD PTR [rsp+160]
	and r15d, eax
	test eax, eax
	je 220f
	jmp 221f
220:
	mov rdi, rbx
	add rdi, 61440
	mov ecx, 512
	call {vg_mldsa_mask}
221:
	mov eax, 5
	mov BYTE PTR [rbx+2592], al
	mov eax, 5
	mov BYTE PTR [rbx+2593], al
	mov eax, 6
	mov BYTE PTR [rbx+2626], al
	mov eax, 5
	mov BYTE PTR [rbx+2627], al
	xor eax, eax
	mov BYTE PTR [rbx+2660], al
	mov eax, 6
	mov BYTE PTR [rbx+2661], al
	mov eax, 1
	mov BYTE PTR [rbx+2694], al
	mov eax, 6
	mov BYTE PTR [rbx+2695], al
	mov eax, 2
	mov BYTE PTR [rbx+2728], al
	mov eax, 6
	mov BYTE PTR [rbx+2729], al
	mov eax, 3
	mov BYTE PTR [rbx+2762], al
	mov eax, 6
	mov BYTE PTR [rbx+2763], al
	mov eax, 4
	mov BYTE PTR [rbx+2796], al
	mov eax, 6
	mov BYTE PTR [rbx+2797], al
	mov eax, 5
	mov BYTE PTR [rbx+2830], al
	mov eax, 6
	mov BYTE PTR [rbx+2831], al
	mov rdi, rbx
	add rdi, 2560
	mov rsi, rbx
	add rsi, 69632
	mov rdx, rbx
	add rdx, 94208
	call QWORD PTR [rsp+160]
	and r15d, eax
	test eax, eax
	je 222f
	jmp 223f
222:
	mov rdi, rbx
	add rdi, 69632
	mov ecx, 512
	call {vg_mldsa_mask}
223:
	mov eax, 6
	mov BYTE PTR [rbx+2592], al
	mov eax, 6
	mov BYTE PTR [rbx+2593], al
	xor eax, eax
	mov BYTE PTR [rbx+2626], al
	mov eax, 7
	mov BYTE PTR [rbx+2627], al
	mov eax, 1
	mov BYTE PTR [rbx+2660], al
	mov eax, 7
	mov BYTE PTR [rbx+2661], al
	mov eax, 2
	mov BYTE PTR [rbx+2694], al
	mov eax, 7
	mov BYTE PTR [rbx+2695], al
	mov eax, 3
	mov BYTE PTR [rbx+2728], al
	mov eax, 7
	mov BYTE PTR [rbx+2729], al
	mov eax, 4
	mov BYTE PTR [rbx+2762], al
	mov eax, 7
	mov BYTE PTR [rbx+2763], al
	mov eax, 5
	mov BYTE PTR [rbx+2796], al
	mov eax, 7
	mov BYTE PTR [rbx+2797], al
	mov eax, 6
	mov BYTE PTR [rbx+2830], al
	mov eax, 7
	mov BYTE PTR [rbx+2831], al
	mov rdi, rbx
	add rdi, 2560
	mov rsi, rbx
	add rsi, 77824
	mov rdx, rbx
	add rdx, 94208
	call QWORD PTR [rsp+160]
	and r15d, eax
	test eax, eax
	je 224f
	jmp 225f
224:
	mov rdi, rbx
	add rdi, 77824
	mov ecx, 512
	call {vg_mldsa_mask}
225:
	mov rdi, r13
	add rdi, 0
	mov esi, 64
	mov edx, 60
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
	add rdi, 20480
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+104]
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+104]
	mov rdi, rbx
	add rdi, 22528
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
	jne 226f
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
	jmp 227f
226:
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbp
	add rsi, 2592
	mov ecx, 64
228:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 228b
227:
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
	mov edx, 261888
	mov rcx, rbx
	add rcx, 27648
	call QWORD PTR [rsp+144]
	mov rdi, rbx
	add rdi, 27648
	mov esi, 15
	mov rdx, rbx
	add rdx, 1024
	mov ecx, 128
	call QWORD PTR [rsp+184]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 35840
	mov rdx, rbx
	add rdx, 16384
	call QWORD PTR [rsp+128]
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 229f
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
	jmp 230f
229:
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbp
	add rsi, 3616
	mov ecx, 64
231:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 231b
230:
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
	mov edx, 261888
	mov rcx, rbx
	add rcx, 27648
	call QWORD PTR [rsp+144]
	mov rdi, rbx
	add rdi, 27648
	mov esi, 15
	mov rdx, rbx
	add rdx, 1152
	mov ecx, 128
	call QWORD PTR [rsp+184]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 43008
	mov rdx, rbx
	add rdx, 16384
	call QWORD PTR [rsp+128]
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 232f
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
	jmp 233f
232:
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbp
	add rsi, 4640
	mov ecx, 64
234:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 234b
233:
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
	mov edx, 261888
	mov rcx, rbx
	add rcx, 27648
	call QWORD PTR [rsp+144]
	mov rdi, rbx
	add rdi, 27648
	mov esi, 15
	mov rdx, rbx
	add rdx, 1280
	mov ecx, 128
	call QWORD PTR [rsp+184]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 50176
	mov rdx, rbx
	add rdx, 16384
	call QWORD PTR [rsp+128]
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 235f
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
	jmp 236f
235:
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbp
	add rsi, 5664
	mov ecx, 64
237:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 237b
236:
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
	mov edx, 261888
	mov rcx, rbx
	add rcx, 27648
	call QWORD PTR [rsp+144]
	mov rdi, rbx
	add rdi, 27648
	mov esi, 15
	mov rdx, rbx
	add rdx, 1408
	mov ecx, 128
	call QWORD PTR [rsp+184]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 57344
	mov rdx, rbx
	add rdx, 16384
	call QWORD PTR [rsp+128]
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 238f
	mov rdi, rbp
	add rdi, 1312
	mov rsi, rbx
	add rsi, 24576
	call QWORD PTR [rsp+176]
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+104]
	jmp 239f
238:
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbp
	add rsi, 6688
	mov ecx, 64
240:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 240b
239:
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
	add rdi, 12288
	mov rsi, rbx
	add rsi, 26624
	mov edx, 261888
	mov rcx, rbx
	add rcx, 27648
	call QWORD PTR [rsp+144]
	mov rdi, rbx
	add rdi, 27648
	mov esi, 15
	mov rdx, rbx
	add rdx, 1536
	mov ecx, 128
	call QWORD PTR [rsp+184]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 64512
	mov rdx, rbx
	add rdx, 16384
	call QWORD PTR [rsp+128]
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 241f
	mov rdi, rbp
	add rdi, 1632
	mov rsi, rbx
	add rsi, 24576
	call QWORD PTR [rsp+176]
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+104]
	jmp 242f
241:
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbp
	add rsi, 7712
	mov ecx, 64
243:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 243b
242:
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
	add rdi, 13312
	mov rsi, rbx
	add rsi, 26624
	mov edx, 261888
	mov rcx, rbx
	add rcx, 27648
	call QWORD PTR [rsp+144]
	mov rdi, rbx
	add rdi, 27648
	mov esi, 15
	mov rdx, rbx
	add rdx, 1664
	mov ecx, 128
	call QWORD PTR [rsp+184]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 71680
	mov rdx, rbx
	add rdx, 16384
	call QWORD PTR [rsp+128]
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 244f
	mov rdi, rbp
	add rdi, 1952
	mov rsi, rbx
	add rsi, 24576
	call QWORD PTR [rsp+176]
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+104]
	jmp 245f
244:
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbp
	add rsi, 8736
	mov ecx, 64
246:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 246b
245:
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
	add rdi, 14336
	mov rsi, rbx
	add rsi, 26624
	mov edx, 261888
	mov rcx, rbx
	add rcx, 27648
	call QWORD PTR [rsp+144]
	mov rdi, rbx
	add rdi, 27648
	mov esi, 15
	mov rdx, rbx
	add rdx, 1792
	mov ecx, 128
	call QWORD PTR [rsp+184]
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 78848
	mov rdx, rbx
	add rdx, 16384
	call QWORD PTR [rsp+128]
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 247f
	mov rdi, rbp
	add rdi, 2272
	mov rsi, rbx
	add rsi, 24576
	call QWORD PTR [rsp+176]
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbx
	add rsi, 4096
	call QWORD PTR [rsp+104]
	jmp 248f
247:
	mov rdi, rbx
	add rdi, 24576
	mov rsi, rbp
	add rsi, 9760
	mov ecx, 64
249:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 249b
248:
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
	add rdi, 15360
	mov rsi, rbx
	add rsi, 26624
	mov edx, 261888
	mov rcx, rbx
	add rcx, 27648
	call QWORD PTR [rsp+144]
	mov rdi, rbx
	add rdi, 27648
	mov esi, 15
	mov rdx, rbx
	add rdx, 1920
	mov ecx, 128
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
	mov r8d, 1024
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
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
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
	mov rsi, rbx
	add rsi, 2048
	mov rdi, r13
	add rdi, 0
	mov ecx, 64
	mov edx, 0
250:
	movzx eax, BYTE PTR [rsi]
	movzx r8d, BYTE PTR [rdi]
	xor rax, r8
	or rdx, rax
	add rsi, 1
	add rdi, 1
	sub rcx, 1
	jne 250b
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
