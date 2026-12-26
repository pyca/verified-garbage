// The functions of `src/internal/vg_mldsa87_prepare_signing_key_matrix_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_prepare_signing_key_matrix_shared:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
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
	mov rdi, rbx
	add rdi, 2560
	mov rsi, r14
	add rsi, 0
	mov ecx, 2
20:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 20b
	mov rdi, rbx
	add rdi, 2594
	mov rsi, r14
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
	add rdi, 2628
	mov rsi, r14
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
	add rdi, 2662
	mov rsi, r14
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
	add rdi, 2696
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
	add rdi, 2730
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
	add rdi, 2764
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
	add rdi, 2798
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
	mov r11, QWORD PTR [rsp+16]
	call r11
	and r15d, eax
	test eax, eax
	je 28f
	jmp 29f
28:
	mov rdi, rbx
	add rdi, 28672
	mov ecx, 512
	call {vg_mldsa_mask}
29:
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
	mov r11, QWORD PTR [rsp+16]
	call r11
	and r15d, eax
	test eax, eax
	je 210f
	jmp 211f
210:
	mov rdi, rbx
	add rdi, 36864
	mov ecx, 512
	call {vg_mldsa_mask}
211:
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
	mov r11, QWORD PTR [rsp+16]
	call r11
	and r15d, eax
	test eax, eax
	je 212f
	jmp 213f
212:
	mov rdi, rbx
	add rdi, 45056
	mov ecx, 512
	call {vg_mldsa_mask}
213:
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
	mov r11, QWORD PTR [rsp+16]
	call r11
	and r15d, eax
	test eax, eax
	je 214f
	jmp 215f
214:
	mov rdi, rbx
	add rdi, 53248
	mov ecx, 512
	call {vg_mldsa_mask}
215:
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
	mov r11, QWORD PTR [rsp+16]
	call r11
	and r15d, eax
	test eax, eax
	je 216f
	jmp 217f
216:
	mov rdi, rbx
	add rdi, 61440
	mov ecx, 512
	call {vg_mldsa_mask}
217:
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
	mov r11, QWORD PTR [rsp+16]
	call r11
	and r15d, eax
	test eax, eax
	je 218f
	jmp 219f
218:
	mov rdi, rbx
	add rdi, 69632
	mov ecx, 512
	call {vg_mldsa_mask}
219:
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
	mov r11, QWORD PTR [rsp+16]
	call r11
	and r15d, eax
	test eax, eax
	je 220f
	jmp 221f
220:
	mov rdi, rbx
	add rdi, 77824
	mov ecx, 512
	call {vg_mldsa_mask}
221:
	mov rdi, r14
	add rdi, 1568
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 27648
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 27648
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 27648
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 4928
	mov rsi, rbx
	add rsi, 27648
	mov ecx, 128
222:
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
	jne 222b
	mov rdi, r14
	add rdi, 1984
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 34816
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 34816
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 34816
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 13120
	mov rsi, rbx
	add rsi, 34816
	mov ecx, 128
223:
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
	jne 223b
	mov rdi, r14
	add rdi, 2400
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 41984
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 41984
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 41984
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 21312
	mov rsi, rbx
	add rsi, 41984
	mov ecx, 128
224:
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
	jne 224b
	mov rdi, r14
	add rdi, 2816
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 49152
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 49152
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 49152
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 29504
	mov rsi, rbx
	add rsi, 49152
	mov ecx, 128
225:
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
	jne 225b
	mov rdi, r14
	add rdi, 3232
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 56320
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 56320
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 56320
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 37696
	mov rsi, rbx
	add rsi, 56320
	mov ecx, 128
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
	mov rdi, r14
	add rdi, 3648
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 63488
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 63488
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 63488
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 45888
	mov rsi, rbx
	add rsi, 63488
	mov ecx, 128
227:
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
	jne 227b
	mov rdi, r14
	add rdi, 4064
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 70656
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 70656
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 70656
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 54080
	mov rsi, rbx
	add rsi, 70656
	mov ecx, 128
228:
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
	jne 228b
	mov rdi, r14
	add rdi, 4480
	mov esi, 416
	mov edx, 4095
	mov ecx, 4096
	mov r8, rbx
	add r8, 77824
	mov r11, QWORD PTR [rsp+24]
	call r11
	mov rdi, rbx
	add rdi, 77824
	mov rsi, rbx
	add rsi, 4096
	mov r11, QWORD PTR [rsp+8]
	call r11
	mov rdi, rbx
	add rdi, 77824
	call {vg_mldsa_canonical}
	mov rdi, r12
	add rdi, 62272
	mov rsi, rbx
	add rsi, 77824
	mov ecx, 128
229:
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
	jne 229b
	mov rdi, r12
	add rdi, 0
	mov rsi, r14
	add rsi, 0
	mov ecx, 306
230:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rsi, 16
	sub rcx, 1
	jne 230b
	mov QWORD PTR [r12+4896], r15
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov r14, QWORD PTR [rbx+848]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.cfi_endproc
	.p2align 6
