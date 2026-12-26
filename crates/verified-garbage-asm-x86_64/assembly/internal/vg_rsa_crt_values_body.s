// The functions of `src/internal/vg_rsa_crt_values_body.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_crt_values_body:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov r11, QWORD PTR [rsp+72]
	mov QWORD PTR [r11], rbx
	mov QWORD PTR [r11+8], rbp
	mov QWORD PTR [r11+16], r12
	mov QWORD PTR [r11+24], r13
	mov QWORD PTR [r11+32], r14
	mov QWORD PTR [r11+40], r15
	mov QWORD PTR [r11+128], rdi
	mov QWORD PTR [r11+168], rsi
	mov QWORD PTR [r11+152], rdx
	mov QWORD PTR [r11+184], rcx
	mov QWORD PTR [r11+160], r8
	mov rax, QWORD PTR [rsp+8]
	mov QWORD PTR [r11+136], rax
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [r11+144], rax
	mov rax, QWORD PTR [rsp+24]
	mov QWORD PTR [r11+192], rax
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [r11+200], rax
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [r11+208], rax
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [r11+216], rax
	mov rdi, r11
	mov rdx, QWORD PTR [rdi+136]
	mov rcx, QWORD PTR [rdi+144]
	movzx eax, BYTE PTR [rdx]
	cmp rax, 1
	sbb r8, r8
	movzx eax, BYTE PTR [rdx+rcx*1-1]
	and rax, 1
	cmp rax, 1
	sbb rsi, rsi
	or r8, rsi
	mov rsi, rcx
	sub rsi, 64
	ror rsi, 56
	movzx eax, BYTE PTR [rdx]
	add rsi, rax
	cmp rsi, 128
	sbb rsi, rsi
	or r8, rsi
	test r8, r8
	jne 20f
	mov rcx, QWORD PTR [rdi+144]
	mov r12, rcx
	add r12, 7
	shr r12, 3
	mov QWORD PTR [rdi+48], r12
	mov rax, r12
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov rdx, rdi
	add rdx, 256
	mov QWORD PTR [rdi+64], rdx
	add rdx, rax
	mov QWORD PTR [rdi+72], rdx
	add rdx, rax
	mov QWORD PTR [rdi+80], rdx
	add rdx, rax
	mov QWORD PTR [rdi+88], rdx
	add rdx, rax
	mov QWORD PTR [rdi+96], rdx
	add rdx, rax
	mov QWORD PTR [rdi+104], rdx
	add rdx, rax
	mov QWORD PTR [rdi+112], rdx
	add rdx, rax
	mov QWORD PTR [rdi+120], rdx
	add rdx, rax
	mov rax, r12
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov QWORD PTR [rdi+224], rax
	mov rax, -1
	mov QWORD PTR [rdi+176], rax
	call {vg_rsa_zero_0}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+136]
	mov rcx, QWORD PTR [rdi+144]
	call {vg_rsa_load_be}
	call {vg_rsa_zero_1}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+192]
	mov rcx, QWORD PTR [rdi+168]
	call {vg_rsa_load_be}
	call {vg_rsa_zero_4}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+200]
	mov rcx, QWORD PTR [rdi+184]
	call {vg_rsa_load_be}
	call {vg_rsa_zero_5}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+208]
	mov rcx, QWORD PTR [rdi+216]
	call {vg_rsa_load_be}
	mov r8, QWORD PTR [rdi+80]
	mov rbx, QWORD PTR [rdi+48]
	xor eax, eax
	mov rcx, rbx
	add rcx, rcx
	add rcx, 2
	xor r14d, r14d
22:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, rcx
	jne 22b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r11, r9
	add r11, rdi
	add r11, 256
	mov rax, r9
	add rax, rax
	add rax, rax
	add rax, rdi
	add rax, 256
	mov r8, r9
	add r8, r8
	add r8, rdi
	add r8, 256
	mov r9, rax
	mov r10, QWORD PTR [rdi+168]
	add r10, 7
	shr r10, 3
	mov r12, QWORD PTR [rdi+184]
	add r12, 7
	shr r12, 3
	xor r13d, r13d
23:
	mov rcx, QWORD PTR [r11+r13*8]
	xor r15d, r15d
	xor r14d, r14d
24:
	mov rax, QWORD PTR [r9+r14*8]
	mul rcx
	add rax, QWORD PTR [r8+r14*8]
	adc rdx, 0
	add rax, r15
	adc rdx, 0
	mov QWORD PTR [r8+r14*8], rax
	mov r15, rdx
	add r14, 1
	cmp r14, r12
	jne 24b
	mov rax, QWORD PTR [r8+r12*8]
	add rax, r15
	mov QWORD PTR [r8+r12*8], rax
	mov rax, QWORD PTR [r8+r12*8+8]
	adc rax, 0
	mov QWORD PTR [r8+r12*8+8], rax
	add r8, 8
	add r13, 1
	cmp r13, r10
	jne 23b
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+80]
	mov r10, QWORD PTR [rdi+64]
	xor r15d, r15d
	xor r14d, r14d
25:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or r15, rax
	add r14, 1
	cmp r14, r12
	jne 25b
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	add rbx, rax
	add r12, 2
	xor r14d, r14d
26:
	mov rax, QWORD PTR [rbx+r14*8]
	or r15, rax
	add r14, 1
	cmp r14, r12
	jne 26b
	cmp r15, 1
	sbb r15, r15
	and r15, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+176], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rdx, QWORD PTR [rdi+136]
	call {vg_rsa_word_guard}
	je 27f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r13, QWORD PTR [rdi+168]
	mov rax, QWORD PTR [rdi+184]
	cmp r13, rax
	cmovb r13, rax
	add r13, 7
	shr r13, 3
	call {vg_rsa_crt_inverse_load}
	call {vg_rsa_inverse}
	jmp 28f
27:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r13, QWORD PTR [rdi+168]
	mov rax, QWORD PTR [rdi+184]
	cmp r13, rax
	cmovb r13, rax
	add r13, 7
	shr r13, 3
	call {vg_rsa_crt_inverse_load}
	call {vg_rsa_inverse_start}
29:
	call {vg_rsa_divsteps}
	call {vg_rsa_inverse_fg_row}
	mov r8, rdi
	add r8, r9
	add r8, r9
	add r8, r9
	add r8, r9
	add r8, r9
	add r15, 1
	shl r15, 3
	add r15, r8
	mov rcx, QWORD PTR [rdi+32]
	mov r10, QWORD PTR [rdi+32]
	and r10, QWORD PTR [rdi+64]
	mov rax, QWORD PTR [rdi+40]
	and rax, QWORD PTR [rdi+72]
	add r10, rax
	xor r11d, r11d
	xor r12d, r12d
	mov rax, QWORD PTR [r8]
	xor rax, QWORD PTR [rdi+64]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, QWORD PTR [r8+r9*1]
	xor rax, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+40]
	mul rdx
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, r10
	mov rdx, QWORD PTR [rdi+80]
	mul rdx
	mov QWORD PTR [rdi+16], rax
	mov rax, QWORD PTR [r8+r9*4]
	mov rdx, QWORD PTR [rdi+16]
	mul rdx
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov r10, r11
	mov r11, r12
	xor r12d, r12d
	mov r13, QWORD PTR [rdi+48]
	and r13, QWORD PTR [rdi]
	mov rax, QWORD PTR [rdi+56]
	and rax, QWORD PTR [rdi+8]
	add r13, rax
	xor r14d, r14d
	xor ebx, ebx
	mov rax, QWORD PTR [r8]
	xor rax, QWORD PTR [rdi]
	mov rdx, QWORD PTR [rdi+48]
	mul rdx
	add r13, rax
	adc r14, rdx
	adc rbx, 0
	mov rax, QWORD PTR [r8+r9*1]
	xor rax, QWORD PTR [rdi+8]
	mov rdx, QWORD PTR [rdi+56]
	mul rdx
	add r13, rax
	adc r14, rdx
	adc rbx, 0
	mov rax, r13
	mov rdx, QWORD PTR [rdi+80]
	mul rdx
	mov QWORD PTR [rdi+88], rax
	mov rax, QWORD PTR [r8+r9*4]
	mov rdx, QWORD PTR [rdi+88]
	mul rdx
	add r13, rax
	adc r14, rdx
	adc rbx, 0
	mov r13, r14
	mov r14, rbx
	xor ebx, ebx
	add r8, 8
210:
	mov rax, QWORD PTR [r8]
	xor rax, QWORD PTR [rdi+64]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, QWORD PTR [r8+r9*1]
	xor rax, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+40]
	mul rdx
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, QWORD PTR [r8+r9*4]
	mov rdx, QWORD PTR [rdi+16]
	mul rdx
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, QWORD PTR [r8]
	xor rax, QWORD PTR [rdi]
	mov rdx, QWORD PTR [rdi+48]
	mul rdx
	add r13, rax
	adc r14, rdx
	adc rbx, 0
	mov rax, QWORD PTR [r8+r9*1]
	xor rax, QWORD PTR [rdi+8]
	mov rdx, QWORD PTR [rdi+56]
	mul rdx
	add r13, rax
	adc r14, rdx
	adc rbx, 0
	mov rax, QWORD PTR [r8+r9*4]
	mov rdx, QWORD PTR [rdi+88]
	mul rdx
	add r13, rax
	adc r14, rdx
	adc rbx, 0
	mov QWORD PTR [r8-8], r10
	mov QWORD PTR [r8+r9*1-8], r13
	mov r10, r11
	mov r11, r12
	xor r12d, r12d
	mov r13, r14
	mov r14, rbx
	xor ebx, ebx
	add r8, 8
	cmp r8, r15
	jne 210b
	mov rax, QWORD PTR [r8-8]
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov rax, rdx
	xor rax, QWORD PTR [rdi+64]
	mov rcx, QWORD PTR [rdi+32]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, QWORD PTR [r8-8]
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov rax, rdx
	xor rax, QWORD PTR [rdi]
	mov rcx, QWORD PTR [rdi+48]
	mul rcx
	add r13, rax
	adc r14, rdx
	adc rbx, 0
	mov rax, QWORD PTR [r8+r9*1-8]
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov rax, rdx
	xor rax, QWORD PTR [rdi+72]
	mov rcx, QWORD PTR [rdi+40]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, QWORD PTR [r8+r9*1-8]
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov rax, rdx
	xor rax, QWORD PTR [rdi+8]
	mov rcx, QWORD PTR [rdi+56]
	mul rcx
	add r13, rax
	adc r14, rdx
	adc rbx, 0
	mov QWORD PTR [r8-8], r10
	mov QWORD PTR [r8+r9*1-8], r13
	mov rax, rdi
	add rax, r9
	add rax, r9
	add rax, r9
	add rax, r9
	add rax, r9
	sub r15, rax
	shr r15, 3
	sub r15, 1
	sub rsi, 1
	jne 29b
	sub rdi, 256
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	mov r13, r15
	call {vg_rsa_clear_23}
	mov r12, r13
	add r12, 1
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov rax, QWORD PTR [r8+r13*8]
	shr rax, 63
	xor r15d, r15d
	sub r15, rax
	xor ecx, ecx
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov r10, r9
	add r10, r10
	add r10, r9
	add r10, r10
	add r10, r10
	add r10, r10
	add r10, r9
	add r10, rdi
	add r10, 256
	call {vg_rsa_addm_words}
	call {vg_rsa_inverse_csub}
	xor r15d, r15d
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov r10, r9
	add r10, r10
	add r10, r10
	add r10, r9
	add r10, r10
	add r10, r9
	add r10, r10
	add r10, r9
	add r10, rdi
	add r10, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	call {vg_rsa_sub_words}
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rax, QWORD PTR [rbx+r13*8]
	shr rax, 63
	sub rax, 1
	mov r15, rax
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	call {vg_rsa_select_words}
	call {vg_rsa_inverse_csub}
	call {vg_rsa_inverse_abs}
	mov r12, r9
	shr r12, 3
	sub r12, 2
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	mov r12, r9
	shr r12, 3
	sub r12, 2
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
28:
	call {vg_rsa_zero_9}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov eax, 1
	mov QWORD PTR [rbx], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov r10, r9
	add r10, r10
	add r10, r10
	add r10, r10
	add r10, r9
	add r10, rdi
	add r10, 256
	xor r15d, r15d
	call {vg_rsa_xor_words}
	cmp r15, 1
	sbb r15, r15
	and r15, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+176], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rdx, QWORD PTR [rdi+136]
	call {vg_rsa_word_guard}
	je 211f
	jmp 212f
211:
	call {vg_rsa_zero_10}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_zero_5}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	shr r12, 1
	mov rax, r12
	shl rax, 4
	sub rax, r12
	add rax, 10
	mov rcx, rax
	and rcx, 63
	shr rax, 6
	shl rax, 3
	add r12, 1
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	add rsi, rax
	mov rax, QWORD PTR [r8]
	shl rax, cl
	mov QWORD PTR [rsi], rax
	mov r14d, 1
213:
	mov rax, QWORD PTR [r8+r14*8]
	shl rax, cl
	mov rdx, QWORD PTR [r8+r14*8-8]
	shr rdx, 1
	xor rcx, 63
	shr rdx, cl
	xor rcx, 63
	add rax, rdx
	mov QWORD PTR [rsi+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 213b
	call {vg_rsa_zero_9}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_normalize}
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	shr r12, 1
	mov rax, r12
	shl rax, 4
	sub rax, r12
	add rax, 10
	shr rax, 6
	add rax, 2
	shl rax, 3
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	add rsi, rax
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	sub r12, 1
	call {vg_rsa_copy_words}
	call {vg_rsa_recip_setup}
	call {vg_rsa_recip}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r11, r9
	add r11, r11
	add r11, r11
	add r11, r11
	add r11, r11
	add r11, rdi
	add r11, 256
	shr r12, 1
	mov rax, r12
	shl rax, 4
	sub rax, r12
	add rax, 10
	shr rax, 6
	add rax, 2
	mov QWORD PTR [r11+16], rax
	call {vg_rsa_divide_words}
	call {vg_rsa_zero_7}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
212:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rdx, QWORD PTR [rdi+136]
	call {vg_rsa_word_guard}
	je 214f
	call {vg_rsa_zero_9}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_crt_divisor}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov r11, r12
	add r11, r11
	add r11, r11
	add r11, r11
	add r11, r11
	add r11, r11
	add r11, r11
	xor r13d, r13d
	call {vg_rsa_zero_words}
	call {vg_rsa_divide_2_3_9_8}
	jmp 215f
214:
	call {vg_rsa_zero_9}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_crt_divisor}
	call {vg_rsa_word_divide}
215:
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rdx, QWORD PTR [rdi+136]
	call {vg_rsa_word_guard}
	je 216f
	call {vg_rsa_zero_9}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_crt_divisor}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov r11, r12
	add r11, r11
	add r11, r11
	add r11, r11
	add r11, r11
	add r11, r11
	add r11, r11
	xor r13d, r13d
	call {vg_rsa_zero_words}
	call {vg_rsa_divide_2_3_9_8}
	jmp 217f
216:
	call {vg_rsa_zero_9}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_crt_divisor}
	call {vg_rsa_word_divide}
217:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+160]
	mov rcx, QWORD PTR [rdi+168]
	mov r15, QWORD PTR [rdi+176]
	call {vg_rsa_store_be}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+168]
	mov r15, QWORD PTR [rdi+176]
	call {vg_rsa_store_be}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+152]
	mov rcx, QWORD PTR [rdi+184]
	mov r15, QWORD PTR [rdi+176]
	call {vg_rsa_store_be}
	mov rax, QWORD PTR [rdi+176]
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	jmp 21f
20:
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+168]
	xor eax, eax
218:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 218b
	mov rsi, QWORD PTR [rdi+152]
	mov rcx, QWORD PTR [rdi+184]
	xor eax, eax
219:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 219b
	mov rsi, QWORD PTR [rdi+160]
	mov rcx, QWORD PTR [rdi+168]
	xor eax, eax
220:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 220b
	xor eax, eax
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
21:
	ret
	.cfi_endproc
	.p2align 6
