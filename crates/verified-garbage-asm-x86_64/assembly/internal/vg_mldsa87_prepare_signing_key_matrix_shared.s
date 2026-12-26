// The functions of `src/internal/vg_mldsa87_prepare_signing_key_matrix_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_prepare_signing_key_matrix_shared:
	mov rcx, rdx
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
	mov rdi, r12
	add rdi, 0
	mov rsi, r14
	add rsi, 0
	mov ecx, 306
20:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 20b
	mov rdi, rbx
	add rdi, 2560
	mov rsi, r12
	add rsi, 0
	mov ecx, 2
21:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 21b
	mov rdi, rbx
	add rdi, 2594
	mov rsi, r12
	add rsi, 0
	mov ecx, 2
22:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 22b
	mov rdi, rbx
	add rdi, 2628
	mov rsi, r12
	add rsi, 0
	mov ecx, 2
23:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 23b
	mov rdi, rbx
	add rdi, 2662
	mov rsi, r12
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
	add rdi, 2696
	mov rsi, r12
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
	add rdi, 2730
	mov rsi, r12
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
	add rdi, 2764
	mov rsi, r12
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
	add rdi, 2798
	mov rsi, r12
	add rsi, 0
	mov ecx, 2
28:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 28b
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
	mov rsi, r12
	add rsi, 5952
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	and r15d, eax
	test eax, eax
	je 29f
	jmp 210f
29:
	mov rdi, r12
	add rdi, 5952
	mov ecx, 512
	call {vg_mldsa_mask}
210:
	mov rdi, r12
	add rdi, 14144
	mov ecx, 16
211:
	sub rdi, 64
	movdqu xmm0, XMMWORD PTR [rdi]
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+16]
	movdqu XMMWORD PTR [rdi+1040], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+32]
	movdqu XMMWORD PTR [rdi+1056], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+48]
	movdqu XMMWORD PTR [rdi+1072], xmm0
	sub rcx, 1
	jne 211b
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
	mov rsi, r12
	add rsi, 15168
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	and r15d, eax
	test eax, eax
	je 212f
	jmp 213f
212:
	mov rdi, r12
	add rdi, 15168
	mov ecx, 512
	call {vg_mldsa_mask}
213:
	mov rdi, r12
	add rdi, 23360
	mov ecx, 32
214:
	sub rdi, 64
	movdqu xmm0, XMMWORD PTR [rdi]
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+16]
	movdqu XMMWORD PTR [rdi+1040], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+32]
	movdqu XMMWORD PTR [rdi+1056], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+48]
	movdqu XMMWORD PTR [rdi+1072], xmm0
	sub rcx, 1
	jne 214b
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
	mov rsi, r12
	add rsi, 24384
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	and r15d, eax
	test eax, eax
	je 215f
	jmp 216f
215:
	mov rdi, r12
	add rdi, 24384
	mov ecx, 512
	call {vg_mldsa_mask}
216:
	mov rdi, r12
	add rdi, 32576
	mov ecx, 48
217:
	sub rdi, 64
	movdqu xmm0, XMMWORD PTR [rdi]
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+16]
	movdqu XMMWORD PTR [rdi+1040], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+32]
	movdqu XMMWORD PTR [rdi+1056], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+48]
	movdqu XMMWORD PTR [rdi+1072], xmm0
	sub rcx, 1
	jne 217b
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
	mov rsi, r12
	add rsi, 33600
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	and r15d, eax
	test eax, eax
	je 218f
	jmp 219f
218:
	mov rdi, r12
	add rdi, 33600
	mov ecx, 512
	call {vg_mldsa_mask}
219:
	mov rdi, r12
	add rdi, 41792
	mov ecx, 64
220:
	sub rdi, 64
	movdqu xmm0, XMMWORD PTR [rdi]
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+16]
	movdqu XMMWORD PTR [rdi+1040], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+32]
	movdqu XMMWORD PTR [rdi+1056], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+48]
	movdqu XMMWORD PTR [rdi+1072], xmm0
	sub rcx, 1
	jne 220b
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
	mov rsi, r12
	add rsi, 42816
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	and r15d, eax
	test eax, eax
	je 221f
	jmp 222f
221:
	mov rdi, r12
	add rdi, 42816
	mov ecx, 512
	call {vg_mldsa_mask}
222:
	mov rdi, r12
	add rdi, 51008
	mov ecx, 80
223:
	sub rdi, 64
	movdqu xmm0, XMMWORD PTR [rdi]
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+16]
	movdqu XMMWORD PTR [rdi+1040], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+32]
	movdqu XMMWORD PTR [rdi+1056], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+48]
	movdqu XMMWORD PTR [rdi+1072], xmm0
	sub rcx, 1
	jne 223b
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
	mov rsi, r12
	add rsi, 52032
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	and r15d, eax
	test eax, eax
	je 224f
	jmp 225f
224:
	mov rdi, r12
	add rdi, 52032
	mov ecx, 512
	call {vg_mldsa_mask}
225:
	mov rdi, r12
	add rdi, 60224
	mov ecx, 96
226:
	sub rdi, 64
	movdqu xmm0, XMMWORD PTR [rdi]
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+16]
	movdqu XMMWORD PTR [rdi+1040], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+32]
	movdqu XMMWORD PTR [rdi+1056], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+48]
	movdqu XMMWORD PTR [rdi+1072], xmm0
	sub rcx, 1
	jne 226b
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
	mov rsi, r12
	add rsi, 61248
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	and r15d, eax
	test eax, eax
	je 227f
	jmp 228f
227:
	mov rdi, r12
	add rdi, 61248
	mov ecx, 512
	call {vg_mldsa_mask}
228:
	mov rdi, r12
	add rdi, 69440
	mov ecx, 112
229:
	sub rdi, 64
	movdqu xmm0, XMMWORD PTR [rdi]
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+16]
	movdqu XMMWORD PTR [rdi+1040], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+32]
	movdqu XMMWORD PTR [rdi+1056], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+48]
	movdqu XMMWORD PTR [rdi+1072], xmm0
	sub rcx, 1
	jne 229b
	mov rdi, r12
	add rdi, 1568
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, r12
	add r8, 4928
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, r12
	add rdi, 4928
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, r12
	add rdi, 4928
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 1984
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, r12
	add r8, 13120
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, r12
	add rdi, 13120
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, r12
	add rdi, 13120
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 2400
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, r12
	add r8, 21312
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, r12
	add rdi, 21312
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, r12
	add rdi, 21312
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 2816
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, r12
	add r8, 29504
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, r12
	add rdi, 29504
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, r12
	add rdi, 29504
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 3232
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, r12
	add r8, 37696
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, r12
	add rdi, 37696
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, r12
	add rdi, 37696
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 3648
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, r12
	add r8, 45888
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, r12
	add rdi, 45888
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, r12
	add rdi, 45888
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 4064
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, r12
	add r8, 54080
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, r12
	add rdi, 54080
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, r12
	add rdi, 54080
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 4480
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, r12
	add r8, 62272
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, r12
	add rdi, 62272
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, r12
	add rdi, 62272
	call {vg_mldsa_canonical}
	mov QWORD PTR [r12+4896], r15
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov r14, QWORD PTR [rbx+848]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
