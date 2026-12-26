// The functions of `src/internal/vg_mldsa65_prepare_verifying_key_matrix_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_prepare_verifying_key_matrix_shared:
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
	mov ecx, 122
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
	xor eax, eax
	mov BYTE PTR [rbx+2762], al
	mov eax, 1
	mov BYTE PTR [rbx+2763], al
	mov eax, 1
	mov BYTE PTR [rbx+2796], al
	mov eax, 1
	mov BYTE PTR [rbx+2797], al
	mov eax, 2
	mov BYTE PTR [rbx+2830], al
	mov eax, 1
	mov BYTE PTR [rbx+2831], al
	mov rdi, rbx
	add rdi, 2560
	mov rsi, r12
	add rsi, 3008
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
	add rdi, 3008
	mov ecx, 512
	call {vg_mldsa_mask}
210:
	mov rdi, r12
	add rdi, 11200
	mov ecx, 48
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
	mov eax, 3
	mov BYTE PTR [rbx+2592], al
	mov eax, 1
	mov BYTE PTR [rbx+2593], al
	mov eax, 4
	mov BYTE PTR [rbx+2626], al
	mov eax, 1
	mov BYTE PTR [rbx+2627], al
	xor eax, eax
	mov BYTE PTR [rbx+2660], al
	mov eax, 2
	mov BYTE PTR [rbx+2661], al
	mov eax, 1
	mov BYTE PTR [rbx+2694], al
	mov eax, 2
	mov BYTE PTR [rbx+2695], al
	mov eax, 2
	mov BYTE PTR [rbx+2728], al
	mov eax, 2
	mov BYTE PTR [rbx+2729], al
	mov eax, 3
	mov BYTE PTR [rbx+2762], al
	mov eax, 2
	mov BYTE PTR [rbx+2763], al
	mov eax, 4
	mov BYTE PTR [rbx+2796], al
	mov eax, 2
	mov BYTE PTR [rbx+2797], al
	xor eax, eax
	mov BYTE PTR [rbx+2830], al
	mov eax, 3
	mov BYTE PTR [rbx+2831], al
	mov rdi, rbx
	add rdi, 2560
	mov rsi, r12
	add rsi, 12224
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
	add rdi, 12224
	mov ecx, 512
	call {vg_mldsa_mask}
213:
	mov rdi, r12
	add rdi, 20416
	mov ecx, 16
214:
	sub rdi, 64
	movdqu xmm0, XMMWORD PTR [rdi]
	movdqu XMMWORD PTR [rdi+2048], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+16]
	movdqu XMMWORD PTR [rdi+2064], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+32]
	movdqu XMMWORD PTR [rdi+2080], xmm0
	movdqu xmm0, XMMWORD PTR [rdi+48]
	movdqu XMMWORD PTR [rdi+2096], xmm0
	sub rcx, 1
	jne 214b
	mov rdi, r12
	add rdi, 19392
	mov ecx, 80
215:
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
	jne 215b
	mov eax, 1
	mov BYTE PTR [rbx+2592], al
	mov eax, 3
	mov BYTE PTR [rbx+2593], al
	mov eax, 2
	mov BYTE PTR [rbx+2626], al
	mov eax, 3
	mov BYTE PTR [rbx+2627], al
	mov eax, 3
	mov BYTE PTR [rbx+2660], al
	mov eax, 3
	mov BYTE PTR [rbx+2661], al
	mov eax, 4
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
	add rsi, 22464
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	and r15d, eax
	test eax, eax
	je 216f
	jmp 217f
216:
	mov rdi, r12
	add rdi, 22464
	mov ecx, 512
	call {vg_mldsa_mask}
217:
	mov rdi, r12
	add rdi, 30656
	mov ecx, 64
218:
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
	jne 218b
	mov eax, 2
	mov BYTE PTR [rbx+2592], al
	mov eax, 4
	mov BYTE PTR [rbx+2593], al
	mov eax, 3
	mov BYTE PTR [rbx+2626], al
	mov eax, 4
	mov BYTE PTR [rbx+2627], al
	mov eax, 4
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
	add rsi, 29632
	mov rdx, rbx
	add rdx, 4096
	mov r11, QWORD PTR [rsp+16]
	call r11
	and r15d, eax
	test eax, eax
	je 219f
	jmp 220f
219:
	mov rdi, r12
	add rdi, 29632
	mov ecx, 512
	call {vg_mldsa_mask}
220:
	mov rdi, r12
	add rdi, 37824
	mov ecx, 80
221:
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
	jne 221b
	mov rdi, r12
	add rdi, 32
	mov rsi, r12
	add rsi, 1984
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, r12
	add rdi, 1984
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, r12
	add rdi, 1984
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 352
	mov rsi, r12
	add rsi, 8128
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, r12
	add rdi, 8128
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, r12
	add rdi, 8128
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 672
	mov rsi, r12
	add rsi, 14272
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, r12
	add rdi, 14272
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, r12
	add rdi, 14272
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 992
	mov rsi, r12
	add rsi, 20416
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, r12
	add rdi, 20416
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, r12
	add rdi, 20416
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 1312
	mov rsi, r12
	add rsi, 26560
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, r12
	add rdi, 26560
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, r12
	add rdi, 26560
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 1632
	mov rsi, r12
	add rsi, 32704
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, r12
	add rdi, 32704
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, r12
	add rdi, 32704
	call {vg_mldsa_canonical}
	mov QWORD PTR [r12+1952], r15
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov r14, QWORD PTR [rbx+848]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
