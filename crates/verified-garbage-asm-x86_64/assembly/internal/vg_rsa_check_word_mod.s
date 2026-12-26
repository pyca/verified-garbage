// The functions of `src/internal/vg_rsa_check_word_mod.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_check_word_mod:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+96]
	xor r15d, r15d
	call {vg_rsa_lt_words}
	and r15, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+176], r15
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
	call {vg_rsa_zero_arr_5}
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+168]
	mov rbx, QWORD PTR [rdi+104]
	call {vg_rsa_load_be}
	call {vg_rsa_normalize}
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rax, r12
	shr r12, 1
	sub rax, r12
	add rax, 1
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
	mov rax, r12
	shr r12, 1
	sub rax, r12
	add rax, 1
	mov QWORD PTR [r11+16], rax
	call {vg_rsa_divide_words}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov r10, r9
	add r10, rdi
	add r10, 256
	xor r15d, r15d
	call {vg_rsa_xor_words}
	cmp r15, 1
	sbb r15, r15
	and r15, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+176], r15
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	call {vg_rsa_zero_words}
	mov rcx, QWORD PTR [rdi+240]
	mov r9, QWORD PTR [rdi+72]
	mov r8, QWORD PTR [rdi+80]
	call {vg_rsa_mul_add_row}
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
	call {vg_rsa_normalize}
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov eax, 2
	shr r12, 1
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
	mov eax, 2
	shr r12, 1
	mov QWORD PTR [r11+16], rax
	call {vg_rsa_divide_words}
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
	ret
	.cfi_endproc
	.p2align 6
