// The functions of `src/internal/vg_rsa_check_key_body.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_check_key_body:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov r11, QWORD PTR [rsp+88]
	mov QWORD PTR [r11], rbx
	mov QWORD PTR [r11+8], rbp
	mov QWORD PTR [r11+16], r12
	mov QWORD PTR [r11+24], r13
	mov QWORD PTR [r11+32], r14
	mov QWORD PTR [r11+40], r15
	mov QWORD PTR [r11+136], rdi
	mov QWORD PTR [r11+144], rsi
	mov QWORD PTR [r11+152], rdx
	mov QWORD PTR [r11+160], rcx
	mov QWORD PTR [r11+128], r8
	mov QWORD PTR [r11+168], r9
	mov rax, QWORD PTR [rsp+8]
	mov QWORD PTR [r11+184], rax
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [r11+192], rax
	mov rax, QWORD PTR [rsp+24]
	mov QWORD PTR [r11+200], rax
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [r11+208], rax
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [r11+216], rax
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [r11+248], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [r11+232], rax
	mov rdi, r11
	mov r8, rdx
	mov r9, rcx
	xor r11d, r11d
	xor r10d, r10d
20:
	ror r11, 56
	movzx eax, BYTE PTR [r8+r10*1]
	add r11, rax
	mov rax, r11
	shr rax, 33
	cmp rax, 1
	sbb rax, rax
	and r11, rax
	xor rax, -1
	shr rax, 30
	or r11, rax
	add r10, 1
	cmp r10, r9
	jne 20b
	mov rax, r11
	shr rax, 33
	mov r10, r11
	and r10, 1
	xor r10, 1
	or rax, r10
	cmp r11, 3
	sbb r10, r10
	or rax, r10
	test rax, rax
	jne 21f
	mov QWORD PTR [rdi+240], r11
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
	jne 23f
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
	mov rsi, QWORD PTR [rdi+136]
	mov rbx, QWORD PTR [rdi+64]
	call {vg_rsa_load_be}
	mov edx, 1
	xor ecx, ecx
	mov r8, QWORD PTR [rdi+120]
	xor eax, eax
	xor r14d, r14d
25:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 25b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov QWORD PTR [rdi+224], rax
	xor eax, eax
	sub rax, 1
	mov QWORD PTR [rdi+176], rax
	call {vg_rsa_zero_arr_1}
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+168]
	mov rbx, QWORD PTR [rdi+72]
	call {vg_rsa_load_be}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+64]
	xor r15d, r15d
	call {vg_rsa_lt_words}
	and r15, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+176], r15
	call {vg_rsa_zero_arr_1}
	mov rsi, QWORD PTR [rdi+184]
	mov rcx, QWORD PTR [rdi+192]
	mov rbx, QWORD PTR [rdi+72]
	call {vg_rsa_load_be}
	call {vg_rsa_check_pq}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+80]
	mov r10, QWORD PTR [rdi+64]
	xor r15d, r15d
	xor r14d, r14d
26:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or r15, rax
	add r14, 1
	cmp r14, r12
	jne 26b
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	add rbx, rax
	add r12, 2
	xor r14d, r14d
27:
	mov rax, QWORD PTR [rbx+r14*8]
	or r15, rax
	add r14, 1
	cmp r14, r12
	jne 27b
	cmp r15, 1
	sbb r15, r15
	and r15, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+176], r15
	mov r12, QWORD PTR [rdi+48]
	mov rdx, QWORD PTR [rdi+136]
	mov rax, r12
	and rax, 1
	mov rcx, r12
	shl rcx, 3
	xor rcx, QWORD PTR [rdi+144]
	or rax, rcx
	mov rcx, QWORD PTR [rdi+192]
	shl rcx, 1
	xor rcx, QWORD PTR [rdi+144]
	or rax, rcx
	mov rcx, QWORD PTR [rdi+192]
	xor rcx, QWORD PTR [rdi+208]
	or rax, rcx
	movzx ecx, BYTE PTR [rdx]
	shr rcx, 7
	xor rcx, 1
	or rax, rcx
	je 28f
	call {vg_rsa_zero_arr_4}
	mov rsi, QWORD PTR [rdi+184]
	mov rcx, QWORD PTR [rdi+192]
	mov rbx, QWORD PTR [rdi+96]
	call {vg_rsa_load_be}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+96]
	xor r15d, r15d
	sub r15, 1
	call {vg_rsa_dec_words}
	call {vg_rsa_zero_arr_1}
	mov rsi, QWORD PTR [rdi+216]
	mov rcx, QWORD PTR [rdi+192]
	mov rbx, QWORD PTR [rdi+72]
	call {vg_rsa_load_be}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+96]
	xor r15d, r15d
	call {vg_rsa_lt_words}
	and r15, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+176], r15
	call {vg_rsa_zero_arr_1}
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+168]
	mov rbx, QWORD PTR [rdi+72]
	call {vg_rsa_load_be}
	call {vg_rsa_zero_arr_3}
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	call {vg_rsa_zero_words}
	mov rcx, QWORD PTR [rdi+240]
	mov r9, QWORD PTR [rdi+72]
	mov r8, QWORD PTR [rdi+80]
	call {vg_rsa_mul_add_row}
	call {vg_rsa_zero_arr_6}
	mov r12, QWORD PTR [rdi+192]
	add r12, 7
	shr r12, 3
	mov r13, QWORD PTR [rdi+208]
	add r13, 7
	shr r13, 3
	add r13, 1
	mov rax, r13
	add rax, rax
	add rax, rax
	add rax, rax
	mov rsi, QWORD PTR [rdi+80]
	add rsi, rax
	mov rbx, QWORD PTR [rdi+112]
	call {vg_rsa_check_reduce_one}
	call {vg_rsa_zero_arr_1}
	mov rsi, QWORD PTR [rdi+216]
	mov rcx, QWORD PTR [rdi+192]
	mov rbx, QWORD PTR [rdi+72]
	call {vg_rsa_load_be}
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	call {vg_rsa_zero_words}
	mov rcx, QWORD PTR [rdi+240]
	mov r9, QWORD PTR [rdi+72]
	mov r8, QWORD PTR [rdi+80]
	call {vg_rsa_mul_add_row}
	call {vg_rsa_zero_arr_6}
	mov r12, QWORD PTR [rdi+192]
	add r12, 7
	shr r12, 3
	mov r13d, 1
	mov rax, r13
	add rax, rax
	add rax, rax
	add rax, rax
	mov rsi, QWORD PTR [rdi+80]
	add rsi, rax
	mov rbx, QWORD PTR [rdi+112]
	call {vg_rsa_check_reduce_one}
	call {vg_rsa_zero_arr_4}
	mov rsi, QWORD PTR [rdi+200]
	mov rcx, QWORD PTR [rdi+208]
	mov rbx, QWORD PTR [rdi+96]
	call {vg_rsa_load_be}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+96]
	xor r15d, r15d
	sub r15, 1
	call {vg_rsa_dec_words}
	call {vg_rsa_zero_arr_1}
	mov rsi, QWORD PTR [rdi+248]
	mov rcx, QWORD PTR [rdi+208]
	mov rbx, QWORD PTR [rdi+72]
	call {vg_rsa_load_be}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+96]
	xor r15d, r15d
	call {vg_rsa_lt_words}
	and r15, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+176], r15
	call {vg_rsa_zero_arr_1}
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+168]
	mov rbx, QWORD PTR [rdi+72]
	call {vg_rsa_load_be}
	call {vg_rsa_zero_arr_3}
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	call {vg_rsa_zero_words}
	mov rcx, QWORD PTR [rdi+240]
	mov r9, QWORD PTR [rdi+72]
	mov r8, QWORD PTR [rdi+80]
	call {vg_rsa_mul_add_row}
	call {vg_rsa_zero_arr_6}
	mov r12, QWORD PTR [rdi+208]
	add r12, 7
	shr r12, 3
	mov r13, QWORD PTR [rdi+192]
	add r13, 7
	shr r13, 3
	add r13, 1
	mov rax, r13
	add rax, rax
	add rax, rax
	add rax, rax
	mov rsi, QWORD PTR [rdi+80]
	add rsi, rax
	mov rbx, QWORD PTR [rdi+112]
	call {vg_rsa_check_reduce_one}
	call {vg_rsa_zero_arr_1}
	mov rsi, QWORD PTR [rdi+248]
	mov rcx, QWORD PTR [rdi+208]
	mov rbx, QWORD PTR [rdi+72]
	call {vg_rsa_load_be}
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	call {vg_rsa_zero_words}
	mov rcx, QWORD PTR [rdi+240]
	mov r9, QWORD PTR [rdi+72]
	mov r8, QWORD PTR [rdi+80]
	call {vg_rsa_mul_add_row}
	call {vg_rsa_zero_arr_6}
	mov r12, QWORD PTR [rdi+208]
	add r12, 7
	shr r12, 3
	mov r13d, 1
	mov rax, r13
	add rax, rax
	add rax, rax
	add rax, rax
	mov rsi, QWORD PTR [rdi+80]
	add rsi, rax
	mov rbx, QWORD PTR [rdi+112]
	call {vg_rsa_check_reduce_one}
	call {vg_rsa_zero_arr_4}
	mov rsi, QWORD PTR [rdi+184]
	mov rcx, QWORD PTR [rdi+192]
	mov rbx, QWORD PTR [rdi+96]
	call {vg_rsa_load_be}
	call {vg_rsa_zero_arr_1}
	mov rsi, QWORD PTR [rdi+232]
	mov rcx, QWORD PTR [rdi+192]
	mov rbx, QWORD PTR [rdi+72]
	call {vg_rsa_load_be}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+96]
	xor r15d, r15d
	call {vg_rsa_lt_words}
	and r15, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+176], r15
	call {vg_rsa_check_pq}
	call {vg_rsa_zero_arr_6}
	mov r12, QWORD PTR [rdi+192]
	add r12, 7
	shr r12, 3
	mov r13, QWORD PTR [rdi+208]
	add r13, 7
	shr r13, 3
	mov rax, r13
	add rax, rax
	add rax, rax
	add rax, rax
	mov rsi, QWORD PTR [rdi+80]
	add rsi, rax
	mov rbx, QWORD PTR [rdi+112]
	call {vg_rsa_check_reduce_one}
	jmp 29f
28:
	call {vg_rsa_zero_arr_4}
	mov rsi, QWORD PTR [rdi+184]
	mov rcx, QWORD PTR [rdi+192]
	mov rbx, QWORD PTR [rdi+96]
	call {vg_rsa_load_be}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+96]
	xor r15d, r15d
	sub r15, 1
	call {vg_rsa_dec_words}
	call {vg_rsa_zero_arr_1}
	mov rsi, QWORD PTR [rdi+216]
	mov rcx, QWORD PTR [rdi+192]
	mov rbx, QWORD PTR [rdi+72]
	call {vg_rsa_load_be}
	call {vg_rsa_check_word_mod}
	call {vg_rsa_zero_arr_4}
	mov rsi, QWORD PTR [rdi+200]
	mov rcx, QWORD PTR [rdi+208]
	mov rbx, QWORD PTR [rdi+96]
	call {vg_rsa_load_be}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+96]
	xor r15d, r15d
	sub r15, 1
	call {vg_rsa_dec_words}
	call {vg_rsa_zero_arr_1}
	mov rsi, QWORD PTR [rdi+248]
	mov rcx, QWORD PTR [rdi+208]
	mov rbx, QWORD PTR [rdi+72]
	call {vg_rsa_load_be}
	call {vg_rsa_check_word_mod}
	call {vg_rsa_zero_arr_4}
	mov rsi, QWORD PTR [rdi+184]
	mov rcx, QWORD PTR [rdi+192]
	mov rbx, QWORD PTR [rdi+96]
	call {vg_rsa_load_be}
	call {vg_rsa_zero_arr_1}
	mov rsi, QWORD PTR [rdi+232]
	mov rcx, QWORD PTR [rdi+192]
	mov rbx, QWORD PTR [rdi+72]
	call {vg_rsa_load_be}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+96]
	xor r15d, r15d
	call {vg_rsa_lt_words}
	and r15, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+176], r15
	call {vg_rsa_check_pq}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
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
	call {vg_rsa_word_divide}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov r10, r9
	add r10, r10
	add r10, r9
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
29:
	mov rax, QWORD PTR [rdi+176]
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	jmp 24f
23:
	xor eax, eax
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
24:
	jmp 22f
21:
	xor eax, eax
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
22:
	ret
	.cfi_endproc
	.p2align 6
