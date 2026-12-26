// The functions of `src/internal/vg_mldsa87_verify_with_cache_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_verify_with_cache_shared:
	mov QWORD PTR [rcx+840], rbx
	mov QWORD PTR [rcx+848], r14
	mov QWORD PTR [rcx+856], r12
	mov QWORD PTR [rcx+864], r13
	mov QWORD PTR [rcx+872], rbp
	mov QWORD PTR [rcx+880], r15
	mov rbx, rcx
	mov r14, rdi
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
	add r8, 17408
	mov r11, QWORD PTR [rsp+160]
	call r11
	mov rdi, rbx
	add rdi, 17408
	mov esi, 524168
	mov r11, QWORD PTR [rsp+144]
	call r11
	and r15d, eax
	mov rdi, r13
	add rdi, 704
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 18432
	mov r11, QWORD PTR [rsp+160]
	call r11
	mov rdi, rbx
	add rdi, 18432
	mov esi, 524168
	mov r11, QWORD PTR [rsp+144]
	call r11
	and r15d, eax
	mov rdi, r13
	add rdi, 1344
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 19456
	mov r11, QWORD PTR [rsp+160]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov esi, 524168
	mov r11, QWORD PTR [rsp+144]
	call r11
	and r15d, eax
	mov rdi, r13
	add rdi, 1984
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 20480
	mov r11, QWORD PTR [rsp+160]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov esi, 524168
	mov r11, QWORD PTR [rsp+144]
	call r11
	and r15d, eax
	mov rdi, r13
	add rdi, 2624
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 21504
	mov r11, QWORD PTR [rsp+160]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov esi, 524168
	mov r11, QWORD PTR [rsp+144]
	call r11
	and r15d, eax
	mov rdi, r13
	add rdi, 3264
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 22528
	mov r11, QWORD PTR [rsp+160]
	call r11
	mov rdi, rbx
	add rdi, 22528
	mov esi, 524168
	mov r11, QWORD PTR [rsp+144]
	call r11
	and r15d, eax
	mov rdi, r13
	add rdi, 3904
	mov esi, 640
	mov edx, 524287
	mov ecx, 524288
	mov r8, rbx
	add r8, 23552
	mov r11, QWORD PTR [rsp+160]
	call r11
	mov rdi, rbx
	add rdi, 23552
	mov esi, 524168
	mov r11, QWORD PTR [rsp+144]
	call r11
	and r15d, eax
	test r15d, r15d
	jne 22f
	jmp 23f
22:
	mov rdi, rbx
	add rdi, 2560
	mov rsi, r14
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
	mov rsi, r14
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
	mov rsi, r14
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
	mov rsi, r14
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
	mov rsi, r14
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
	mov rsi, r14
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
	mov rsi, r14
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
	mov rsi, r14
	add rsi, 0
	mov ecx, 2
211:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 211b
	mov rdi, r13
	add rdi, 0
	mov esi, 64
	mov edx, 60
	mov rcx, rbx
	add rcx, 24576
	mov r8, rbx
	add r8, 4096
	mov r11, QWORD PTR [rsp+200]
	call r11
	and r15d, eax
	mov rdi, rbx
	add rdi, 24576
	mov ecx, 64
	call {vg_mldsa_mask}
	mov rdi, rbx
	add rdi, 17408
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 18432
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 19456
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 20480
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 21504
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 22528
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 23552
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov eax, 0
	mov rdi, rbx
	add rdi, 16384
	mov ecx, 64
	call {vg_mldsa_mask}
	mov rdi, rbx
	add rdi, 16384
	mov rsi, rbx
	add rsi, 24576
	mov r11, QWORD PTR [rsp+128]
	call r11
	mov rdi, rbx
	add rdi, 16384
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+104]
	call r11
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
	add rdi, 960
	mov rsi, r12
	add rsi, 0
	mov ecx, 4
212:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 212b
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 213f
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
	add rdx, 44032
	mov r11, QWORD PTR [rsp+152]
	call r11
	and r15d, eax
	test eax, eax
	je 214f
	jmp 215f
214:
	mov rdi, rbx
	add rdi, 28672
	mov ecx, 512
	call {vg_mldsa_mask}
215:
213:
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 216f
	mov rdi, r14
	add rdi, 32
	mov rsi, rbx
	add rsi, 27648
	mov r11, QWORD PTR [rsp+168]
	call r11
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 27648
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+120]
	call r11
	jmp 217f
216:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, r14
	add rsi, 2624
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+120]
	call r11
217:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 8192
	mov rsi, rbx
	add rsi, 26624
	mov edx, 261888
	mov rcx, rbx
	add rcx, 1024
	mov r8d, 128
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 218f
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 35840
	mov ecx, 16
219:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+16]
	movdqu XMMWORD PTR [rdi+16], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+32]
	movdqu XMMWORD PTR [rdi+32], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+48]
	movdqu XMMWORD PTR [rdi+48], xmm0
	add rdi, 64
	add rsi, 64
	sub rcx, 1
	jne 219b
218:
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 220f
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
	add rsi, 29696
	mov rdx, rbx
	add rdx, 44032
	mov r11, QWORD PTR [rsp+152]
	call r11
	and r15d, eax
	test eax, eax
	je 221f
	jmp 222f
221:
	mov rdi, rbx
	add rdi, 29696
	mov ecx, 512
	call {vg_mldsa_mask}
222:
220:
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 223f
	mov rdi, r14
	add rdi, 352
	mov rsi, rbx
	add rsi, 27648
	mov r11, QWORD PTR [rsp+168]
	call r11
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 27648
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+120]
	call r11
	jmp 224f
223:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, r14
	add rsi, 10816
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+120]
	call r11
224:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 9216
	mov rsi, rbx
	add rsi, 26624
	mov edx, 261888
	mov rcx, rbx
	add rcx, 1152
	mov r8d, 128
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 225f
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 35840
	mov ecx, 32
226:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+16]
	movdqu XMMWORD PTR [rdi+16], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+32]
	movdqu XMMWORD PTR [rdi+32], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+48]
	movdqu XMMWORD PTR [rdi+48], xmm0
	add rdi, 64
	add rsi, 64
	sub rcx, 1
	jne 226b
225:
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 227f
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
	add rsi, 30720
	mov rdx, rbx
	add rdx, 44032
	mov r11, QWORD PTR [rsp+152]
	call r11
	and r15d, eax
	test eax, eax
	je 228f
	jmp 229f
228:
	mov rdi, rbx
	add rdi, 30720
	mov ecx, 512
	call {vg_mldsa_mask}
229:
227:
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 230f
	mov rdi, r14
	add rdi, 672
	mov rsi, rbx
	add rsi, 27648
	mov r11, QWORD PTR [rsp+168]
	call r11
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 27648
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+120]
	call r11
	jmp 231f
230:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, r14
	add rsi, 19008
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+120]
	call r11
231:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 10240
	mov rsi, rbx
	add rsi, 26624
	mov edx, 261888
	mov rcx, rbx
	add rcx, 1280
	mov r8d, 128
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 232f
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 35840
	mov ecx, 48
233:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+16]
	movdqu XMMWORD PTR [rdi+16], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+32]
	movdqu XMMWORD PTR [rdi+32], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+48]
	movdqu XMMWORD PTR [rdi+48], xmm0
	add rdi, 64
	add rsi, 64
	sub rcx, 1
	jne 233b
232:
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 234f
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
	add rsi, 31744
	mov rdx, rbx
	add rdx, 44032
	mov r11, QWORD PTR [rsp+152]
	call r11
	and r15d, eax
	test eax, eax
	je 235f
	jmp 236f
235:
	mov rdi, rbx
	add rdi, 31744
	mov ecx, 512
	call {vg_mldsa_mask}
236:
234:
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 237f
	mov rdi, r14
	add rdi, 992
	mov rsi, rbx
	add rsi, 27648
	mov r11, QWORD PTR [rsp+168]
	call r11
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 27648
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+120]
	call r11
	jmp 238f
237:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, r14
	add rsi, 27200
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+120]
	call r11
238:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 11264
	mov rsi, rbx
	add rsi, 26624
	mov edx, 261888
	mov rcx, rbx
	add rcx, 1408
	mov r8d, 128
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 239f
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 35840
	mov ecx, 64
240:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+16]
	movdqu XMMWORD PTR [rdi+16], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+32]
	movdqu XMMWORD PTR [rdi+32], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+48]
	movdqu XMMWORD PTR [rdi+48], xmm0
	add rdi, 64
	add rsi, 64
	sub rcx, 1
	jne 240b
239:
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 241f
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
	add rsi, 32768
	mov rdx, rbx
	add rdx, 44032
	mov r11, QWORD PTR [rsp+152]
	call r11
	and r15d, eax
	test eax, eax
	je 242f
	jmp 243f
242:
	mov rdi, rbx
	add rdi, 32768
	mov ecx, 512
	call {vg_mldsa_mask}
243:
241:
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 244f
	mov rdi, r14
	add rdi, 1312
	mov rsi, rbx
	add rsi, 27648
	mov r11, QWORD PTR [rsp+168]
	call r11
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 27648
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+120]
	call r11
	jmp 245f
244:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, r14
	add rsi, 35392
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+120]
	call r11
245:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbx
	add rsi, 26624
	mov edx, 261888
	mov rcx, rbx
	add rcx, 1536
	mov r8d, 128
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 246f
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 35840
	mov ecx, 80
247:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+16]
	movdqu XMMWORD PTR [rdi+16], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+32]
	movdqu XMMWORD PTR [rdi+32], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+48]
	movdqu XMMWORD PTR [rdi+48], xmm0
	add rdi, 64
	add rsi, 64
	sub rcx, 1
	jne 247b
246:
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 248f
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
	add rsi, 33792
	mov rdx, rbx
	add rdx, 44032
	mov r11, QWORD PTR [rsp+152]
	call r11
	and r15d, eax
	test eax, eax
	je 249f
	jmp 250f
249:
	mov rdi, rbx
	add rdi, 33792
	mov ecx, 512
	call {vg_mldsa_mask}
250:
248:
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 251f
	mov rdi, r14
	add rdi, 1632
	mov rsi, rbx
	add rsi, 27648
	mov r11, QWORD PTR [rsp+168]
	call r11
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 27648
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+120]
	call r11
	jmp 252f
251:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, r14
	add rsi, 43584
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+120]
	call r11
252:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 13312
	mov rsi, rbx
	add rsi, 26624
	mov edx, 261888
	mov rcx, rbx
	add rcx, 1664
	mov r8d, 128
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 253f
	mov rdi, rbx
	add rdi, 28672
	mov rsi, rbx
	add rsi, 35840
	mov ecx, 96
254:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+16]
	movdqu XMMWORD PTR [rdi+16], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+32]
	movdqu XMMWORD PTR [rdi+32], xmm0
	movdqu xmm0, XMMWORD PTR [rsi+48]
	movdqu XMMWORD PTR [rdi+48], xmm0
	add rdi, 64
	add rsi, 64
	sub rcx, 1
	jne 254b
253:
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 255f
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
	add rsi, 34816
	mov rdx, rbx
	add rdx, 44032
	mov r11, QWORD PTR [rsp+152]
	call r11
	and r15d, eax
	test eax, eax
	je 256f
	jmp 257f
256:
	mov rdi, rbx
	add rdi, 34816
	mov ecx, 512
	call {vg_mldsa_mask}
257:
255:
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 258f
	mov rdi, r14
	add rdi, 1952
	mov rsi, rbx
	add rsi, 27648
	mov r11, QWORD PTR [rsp+168]
	call r11
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 27648
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+120]
	call r11
	jmp 259f
258:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, r14
	add rsi, 51776
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+120]
	call r11
259:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 14336
	mov rsi, rbx
	add rsi, 26624
	mov edx, 261888
	mov rcx, rbx
	add rcx, 1792
	mov r8d, 128
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rax, QWORD PTR [rbx+888]
	test rax, rax
	jne 260f
	mov rdi, r14
	add rdi, 2272
	mov rsi, rbx
	add rsi, 34816
	mov r11, QWORD PTR [rsp+168]
	call r11
	mov rdi, rbx
	add rdi, 34816
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 34816
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+120]
	call r11
	jmp 261f
260:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, r14
	add rsi, 59968
	mov rdx, rbx
	add rdx, 16384
	mov r11, QWORD PTR [rsp+120]
	call r11
261:
	mov rdi, rbx
	add rdi, 26624
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+112]
	call r11
	mov rdi, rbx
	add rdi, 15360
	mov rsi, rbx
	add rsi, 26624
	mov edx, 261888
	mov rcx, rbx
	add rcx, 1920
	mov r8d, 128
	mov r11, QWORD PTR [rsp+136]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 960
	mov r8d, 1088
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+176]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	mov r11, QWORD PTR [rsp+184]
	call r11
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 2048
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	mov r11, QWORD PTR [rsp+192]
	call r11
	mov rsi, rbx
	add rsi, 2048
	mov rdi, r13
	add rdi, 0
	mov ecx, 64
	mov edx, 0
262:
	movzx eax, BYTE PTR [rsi]
	movzx r8d, BYTE PTR [rdi]
	xor rax, r8
	or rdx, rax
	add rsi, 1
	add rdi, 1
	sub rcx, 1
	jne 262b
	sub rdx, 1
	sbb rax, rax
	and r15d, eax
23:
21:
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov r14, QWORD PTR [rbx+848]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
