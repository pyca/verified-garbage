// The functions of `src/internal/vg_rsa_recover_primes_det_body.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_recover_primes_det_body:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov r11, QWORD PTR [rsp+40]
	mov QWORD PTR [r11], rbx
	mov QWORD PTR [r11+8], rbp
	mov QWORD PTR [r11+16], r12
	mov QWORD PTR [r11+24], r13
	mov QWORD PTR [r11+32], r14
	mov QWORD PTR [r11+40], r15
	mov QWORD PTR [r11+128], rdi
	mov QWORD PTR [r11+168], rdx
	mov QWORD PTR [r11+136], r8
	mov QWORD PTR [r11+144], r9
	mov rax, QWORD PTR [rsp+8]
	mov QWORD PTR [r11+152], rax
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [r11+160], rax
	mov rax, QWORD PTR [rsp+24]
	mov QWORD PTR [r11+184], rax
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [r11+192], rax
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
	mov r12, QWORD PTR [rdi+144]
	add r12, 7
	shr r12, 3
	add r12, 1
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
	call {vg_rsa_zero_8}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+152]
	mov rcx, QWORD PTR [rdi+160]
	call {vg_rsa_load_be}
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
	mov rsi, QWORD PTR [rdi+184]
	mov rcx, QWORD PTR [rdi+192]
	call {vg_rsa_load_be}
	call {vg_rsa_recover_prod}
	call {vg_rsa_recover_wide}
	call {vg_rsa_zero_1}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rdi
	add rbx, 256
	mov eax, 1
	mov QWORD PTR [rbx], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	xor r15d, r15d
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov r10, r9
	add r10, rdi
	add r10, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	call {vg_rsa_sub_words}
	cmp r15, 1
	sbb r15, r15
	and r15, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+176], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	xor r15d, r15d
	mov r8, r9
	add r8, r8
	add r8, rdi
	add r8, 256
	mov r10, r9
	add r10, rdi
	add r10, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	call {vg_rsa_sub_words}
	cmp r15, 1
	sbb r15, r15
	and r15, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+176], r15
	call {vg_rsa_recover_narrow}
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_zero_7}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	xor r15d, r15d
	mov r8, rdi
	add r8, 256
	mov r10, r9
	add r10, r10
	add r10, rdi
	add r10, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	call {vg_rsa_sub_words}
	call {vg_rsa_zero_12}
	call {vg_rsa_zero_13}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 66
	jb 22f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	xor r15d, r15d
	mov r12d, 64
	call {vg_rsa_or2_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 64
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	add rsi, 512
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_14}
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 64
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	add rsi, 512
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_6_14}
	call {vg_rsa_zero_14}
	call {vg_rsa_zero_15}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	add r12, r12
	add r12, 2
	sub r12, 64
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	add rbx, 512
	call {vg_rsa_copy_words}
	call {vg_rsa_select_wide_4_14}
22:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 34
	jb 23f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	xor r15d, r15d
	mov r12d, 32
	call {vg_rsa_or2_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 32
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_14}
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 32
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_6_14}
	call {vg_rsa_zero_14}
	call {vg_rsa_zero_15}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	add r12, r12
	add r12, 2
	sub r12, 32
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_wide_4_14}
23:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 18
	jb 24f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	xor r15d, r15d
	mov r12d, 16
	call {vg_rsa_or2_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 16
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	add rsi, 128
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_14}
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 16
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	add rsi, 128
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_6_14}
	call {vg_rsa_zero_14}
	call {vg_rsa_zero_15}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	add r12, r12
	add r12, 2
	sub r12, 16
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	add rbx, 128
	call {vg_rsa_copy_words}
	call {vg_rsa_select_wide_4_14}
24:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 10
	jb 25f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	xor r15d, r15d
	mov r12d, 8
	call {vg_rsa_or2_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 8
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	add rsi, 64
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_14}
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 8
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	add rsi, 64
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_6_14}
	call {vg_rsa_zero_14}
	call {vg_rsa_zero_15}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	add r12, r12
	add r12, 2
	sub r12, 8
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	add rbx, 64
	call {vg_rsa_copy_words}
	call {vg_rsa_select_wide_4_14}
25:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 6
	jb 26f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	xor r15d, r15d
	mov r12d, 4
	call {vg_rsa_or2_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 4
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	add rsi, 32
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_14}
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 4
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	add rsi, 32
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_6_14}
	call {vg_rsa_zero_14}
	call {vg_rsa_zero_15}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	add r12, r12
	add r12, 2
	sub r12, 4
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	add rbx, 32
	call {vg_rsa_copy_words}
	call {vg_rsa_select_wide_4_14}
26:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 4
	jb 27f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	xor r15d, r15d
	mov r12d, 2
	call {vg_rsa_or2_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 2
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	add rsi, 16
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_14}
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 2
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	add rsi, 16
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_6_14}
	call {vg_rsa_zero_14}
	call {vg_rsa_zero_15}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	add r12, r12
	add r12, 2
	sub r12, 2
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	add rbx, 16
	call {vg_rsa_copy_words}
	call {vg_rsa_select_wide_4_14}
27:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 3
	jb 28f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	xor r15d, r15d
	mov r12d, 1
	call {vg_rsa_or2_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 1
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	add rsi, 8
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_14}
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 1
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	add rsi, 8
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_6_14}
	call {vg_rsa_zero_14}
	call {vg_rsa_zero_15}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	add r12, r12
	add r12, 2
	sub r12, 1
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	add rbx, 8
	call {vg_rsa_copy_words}
	call {vg_rsa_select_wide_4_14}
28:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	mov rax, QWORD PTR [rbx]
	or rax, QWORD PTR [r10]
	shl rax, 32
	mov r15, rax
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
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
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 32
	call {vg_rsa_shr_words}
	call {vg_rsa_select_7_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 32
	call {vg_rsa_shr_words}
	call {vg_rsa_select_6_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	add r12, r12
	add r12, 2
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 32
	mov rax, QWORD PTR [r8]
	shl rax, cl
	mov QWORD PTR [rsi], rax
	call {vg_rsa_shl_words}
	call {vg_rsa_select_wide_4_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	mov rax, QWORD PTR [rbx]
	or rax, QWORD PTR [r10]
	shl rax, 48
	mov r15, rax
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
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
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 16
	call {vg_rsa_shr_words}
	call {vg_rsa_select_7_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 16
	call {vg_rsa_shr_words}
	call {vg_rsa_select_6_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	add r12, r12
	add r12, 2
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 16
	mov rax, QWORD PTR [r8]
	shl rax, cl
	mov QWORD PTR [rsi], rax
	call {vg_rsa_shl_words}
	call {vg_rsa_select_wide_4_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	mov rax, QWORD PTR [rbx]
	or rax, QWORD PTR [r10]
	shl rax, 56
	mov r15, rax
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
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
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 8
	call {vg_rsa_shr_words}
	call {vg_rsa_select_7_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 8
	call {vg_rsa_shr_words}
	call {vg_rsa_select_6_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	add r12, r12
	add r12, 2
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 8
	mov rax, QWORD PTR [r8]
	shl rax, cl
	mov QWORD PTR [rsi], rax
	call {vg_rsa_shl_words}
	call {vg_rsa_select_wide_4_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	mov rax, QWORD PTR [rbx]
	or rax, QWORD PTR [r10]
	shl rax, 60
	mov r15, rax
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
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
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 4
	call {vg_rsa_shr_words}
	call {vg_rsa_select_7_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 4
	call {vg_rsa_shr_words}
	call {vg_rsa_select_6_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	add r12, r12
	add r12, 2
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 4
	mov rax, QWORD PTR [r8]
	shl rax, cl
	mov QWORD PTR [rsi], rax
	call {vg_rsa_shl_words}
	call {vg_rsa_select_wide_4_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	mov rax, QWORD PTR [rbx]
	or rax, QWORD PTR [r10]
	shl rax, 62
	mov r15, rax
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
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
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 2
	call {vg_rsa_shr_words}
	call {vg_rsa_select_7_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 2
	call {vg_rsa_shr_words}
	call {vg_rsa_select_6_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	add r12, r12
	add r12, 2
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 2
	mov rax, QWORD PTR [r8]
	shl rax, cl
	mov QWORD PTR [rsi], rax
	call {vg_rsa_shl_words}
	call {vg_rsa_select_wide_4_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	mov rax, QWORD PTR [rbx]
	or rax, QWORD PTR [r10]
	shl rax, 63
	mov r15, rax
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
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
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 1
	call {vg_rsa_shr_words}
	call {vg_rsa_select_7_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 1
	call {vg_rsa_shr_words}
	call {vg_rsa_select_6_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	add r12, r12
	add r12, 2
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 1
	mov rax, QWORD PTR [r8]
	shl rax, cl
	mov QWORD PTR [rsi], rax
	call {vg_rsa_shl_words}
	call {vg_rsa_select_wide_4_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 66
	jb 29f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	xor r15d, r15d
	mov r12d, 64
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 64
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	add rsi, 512
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_14}
29:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 34
	jb 210f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	xor r15d, r15d
	mov r12d, 32
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 32
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_14}
210:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 18
	jb 211f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	xor r15d, r15d
	mov r12d, 16
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 16
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	add rsi, 128
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_14}
211:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 10
	jb 212f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	xor r15d, r15d
	mov r12d, 8
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 8
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	add rsi, 64
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_14}
212:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 6
	jb 213f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	xor r15d, r15d
	mov r12d, 4
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 4
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	add rsi, 32
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_14}
213:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 4
	jb 214f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	xor r15d, r15d
	mov r12d, 2
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 2
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	add rsi, 16
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_14}
214:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 3
	jb 215f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	xor r15d, r15d
	mov r12d, 1
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 1
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	add rsi, 8
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_14}
215:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	mov rax, QWORD PTR [rbx]
	shl rax, 32
	mov r15, rax
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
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
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 32
	call {vg_rsa_shr_words}
	call {vg_rsa_select_7_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	mov rax, QWORD PTR [rbx]
	shl rax, 48
	mov r15, rax
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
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
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 16
	call {vg_rsa_shr_words}
	call {vg_rsa_select_7_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	mov rax, QWORD PTR [rbx]
	shl rax, 56
	mov r15, rax
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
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
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 8
	call {vg_rsa_shr_words}
	call {vg_rsa_select_7_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	mov rax, QWORD PTR [rbx]
	shl rax, 60
	mov r15, rax
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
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
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 4
	call {vg_rsa_shr_words}
	call {vg_rsa_select_7_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	mov rax, QWORD PTR [rbx]
	shl rax, 62
	mov r15, rax
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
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
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 2
	call {vg_rsa_shr_words}
	call {vg_rsa_select_7_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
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
	add r10, rdi
	add r10, 256
	mov rax, QWORD PTR [rbx]
	shl rax, 63
	mov r15, rax
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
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
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov ecx, 1
	call {vg_rsa_shr_words}
	call {vg_rsa_select_7_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r13, r12
	call {vg_rsa_clear_19}
	call {vg_rsa_clear_20}
	call {vg_rsa_clear_21}
	call {vg_rsa_clear_22}
	call {vg_rsa_clear_23}
	call {vg_rsa_clear_24}
	call {vg_rsa_clear_25}
	mov r12, r13
	mov rsi, r9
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
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_set_odd}
	mov r12, r9
	shr r12, 3
	sub r12, 2
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	mov r12, r13
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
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
	call {vg_rsa_copy_words}
	call {vg_rsa_inverse_start}
216:
	call {vg_rsa_divsteps}
	call {vg_rsa_inverse_fg_row}
	sub rsi, 1
	jne 216b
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
	add rbx, rbx
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_recover_wide}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rax, r12
	add rax, rax
	add rax, rax
	sub rax, 8
	mov QWORD PTR [rdi+160], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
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
	call {vg_rsa_recover_prod}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, rdi
	add rbx, 256
	shr r12, 1
	sub r12, 2
	mov rdx, QWORD PTR [rbx+r12*8-8]
	xor r11d, r11d
	mov rcx, rdx
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 32
	add r11, r9
	mov rcx, rdx
	shr rcx, 48
	mov r8, rdx
	shl r8, 16
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 16
	add r11, r9
	mov rcx, rdx
	shr rcx, 56
	mov r8, rdx
	shl r8, 8
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 8
	add r11, r9
	mov rcx, rdx
	shr rcx, 60
	mov r8, rdx
	shl r8, 4
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 4
	add r11, r9
	mov rcx, rdx
	shr rcx, 62
	mov r8, rdx
	shl r8, 2
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 2
	add r11, r9
	mov rcx, rdx
	shr rcx, 63
	mov r8, rdx
	shl r8, 1
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 1
	add r11, r9
	mov QWORD PTR [rdi+240], r11
	call {vg_rsa_zero_8}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rcx, QWORD PTR [rdi+240]
	mov rax, QWORD PTR [r8]
	shl rax, cl
	mov QWORD PTR [rsi], rax
	call {vg_rsa_shl_words}
	call {vg_rsa_zero_9}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	mov rcx, QWORD PTR [rdi+240]
	mov rax, QWORD PTR [r8]
	shl rax, cl
	mov QWORD PTR [rsi], rax
	call {vg_rsa_shl_words}
	call {vg_rsa_zero_11}
	call {vg_rsa_zero_12}
	call {vg_rsa_zero_13}
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	shr r12, 1
	sub r12, 2
	mov rax, r12
	add rax, 3
	shl rax, 3
	add rsi, rax
	sub r12, 1
	xor r14d, r14d
217:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 217b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r10, r9
	add r10, r10
	add r10, r10
	add r10, r10
	add r10, rdi
	add r10, 256
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, rdi
	add r8, 256
	shr r12, 1
	sub r12, 2
	call {vg_rsa_recip}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	shr r12, 1
	sub r12, 2
	mov rax, r12
	add rax, 3
	mov QWORD PTR [rdi+200], rax
	call {vg_rsa_recover_divide}
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rcx, QWORD PTR [rdi+240]
	call {vg_rsa_shr_words}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	xor r15d, r15d
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov r10, rdi
	add r10, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	call {vg_rsa_sub_words}
	and r15, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+176], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rsi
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
	call {vg_rsa_zero_5}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	xor r15d, r15d
	mov r8, rdi
	add r8, 256
	mov r10, r9
	add r10, r10
	add r10, r9
	add r10, r10
	add r10, rdi
	add r10, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	call {vg_rsa_sub_words}
	call {vg_rsa_zero_2}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r15, -1
	xor ecx, ecx
	mov r10, r9
	add r10, rdi
	add r10, 256
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_addm_words}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	shr r12, 1
	sub r12, 2
	cmp r12, 65
	jb 218f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	shr r12, 1
	sub r12, 2
	sub r12, 64
	shl r12, 3
	add rbx, r12
	xor r15d, r15d
	mov r12d, 64
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 64
	mov rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	add rbx, 512
	call {vg_rsa_copy_words}
	call {vg_rsa_select_2_3}
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 64
	mov rsi, r9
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
	add rbx, 512
	call {vg_rsa_copy_words}
	call {vg_rsa_select_5_3}
218:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	shr r12, 1
	sub r12, 2
	cmp r12, 33
	jb 219f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	shr r12, 1
	sub r12, 2
	sub r12, 32
	shl r12, 3
	add rbx, r12
	xor r15d, r15d
	mov r12d, 32
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 32
	mov rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_2_3}
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 32
	mov rsi, r9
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
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_5_3}
219:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	shr r12, 1
	sub r12, 2
	cmp r12, 17
	jb 220f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	shr r12, 1
	sub r12, 2
	sub r12, 16
	shl r12, 3
	add rbx, r12
	xor r15d, r15d
	mov r12d, 16
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 16
	mov rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	add rbx, 128
	call {vg_rsa_copy_words}
	call {vg_rsa_select_2_3}
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 16
	mov rsi, r9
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
	add rbx, 128
	call {vg_rsa_copy_words}
	call {vg_rsa_select_5_3}
220:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	shr r12, 1
	sub r12, 2
	cmp r12, 9
	jb 221f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	shr r12, 1
	sub r12, 2
	sub r12, 8
	shl r12, 3
	add rbx, r12
	xor r15d, r15d
	mov r12d, 8
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 8
	mov rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	add rbx, 64
	call {vg_rsa_copy_words}
	call {vg_rsa_select_2_3}
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 8
	mov rsi, r9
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
	add rbx, 64
	call {vg_rsa_copy_words}
	call {vg_rsa_select_5_3}
221:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	shr r12, 1
	sub r12, 2
	cmp r12, 5
	jb 222f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	shr r12, 1
	sub r12, 2
	sub r12, 4
	shl r12, 3
	add rbx, r12
	xor r15d, r15d
	mov r12d, 4
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 4
	mov rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	add rbx, 32
	call {vg_rsa_copy_words}
	call {vg_rsa_select_2_3}
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 4
	mov rsi, r9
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
	add rbx, 32
	call {vg_rsa_copy_words}
	call {vg_rsa_select_5_3}
222:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	shr r12, 1
	sub r12, 2
	cmp r12, 3
	jb 223f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	shr r12, 1
	sub r12, 2
	sub r12, 2
	shl r12, 3
	add rbx, r12
	xor r15d, r15d
	mov r12d, 2
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 2
	mov rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	add rbx, 16
	call {vg_rsa_copy_words}
	call {vg_rsa_select_2_3}
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 2
	mov rsi, r9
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
	add rbx, 16
	call {vg_rsa_copy_words}
	call {vg_rsa_select_5_3}
223:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	shr r12, 1
	sub r12, 2
	cmp r12, 2
	jb 224f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	shr r12, 1
	sub r12, 2
	sub r12, 1
	shl r12, 3
	add rbx, r12
	xor r15d, r15d
	mov r12d, 1
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 1
	mov rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	add rbx, 8
	call {vg_rsa_copy_words}
	call {vg_rsa_select_2_3}
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 1
	mov rsi, r9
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
	add rbx, 8
	call {vg_rsa_copy_words}
	call {vg_rsa_select_5_3}
224:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	shr r12, 1
	sub r12, 2
	mov rdx, QWORD PTR [rbx+r12*8-8]
	xor r11d, r11d
	mov rcx, rdx
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 32
	add r11, r9
	mov rcx, rdx
	shr rcx, 48
	mov r8, rdx
	shl r8, 16
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 16
	add r11, r9
	mov rcx, rdx
	shr rcx, 56
	mov r8, rdx
	shl r8, 8
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 8
	add r11, r9
	mov rcx, rdx
	shr rcx, 60
	mov r8, rdx
	shl r8, 4
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 4
	add r11, r9
	mov rcx, rdx
	shr rcx, 62
	mov r8, rdx
	shl r8, 2
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 2
	add r11, r9
	mov rcx, rdx
	shr rcx, 63
	mov r8, rdx
	shl r8, 1
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 1
	add r11, r9
	mov QWORD PTR [rdi+240], r11
	call {vg_rsa_zero_8}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rcx, QWORD PTR [rdi+240]
	mov rax, QWORD PTR [r8]
	shl rax, cl
	mov QWORD PTR [rsi], rax
	call {vg_rsa_shl_words}
	call {vg_rsa_zero_9}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	mov rcx, QWORD PTR [rdi+240]
	mov rax, QWORD PTR [r8]
	shl rax, cl
	mov QWORD PTR [rsi], rax
	call {vg_rsa_shl_words}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r10, r9
	add r10, r10
	add r10, r10
	add r10, r10
	add r10, rdi
	add r10, 256
	shr r12, 1
	sub r12, 2
	mov rax, QWORD PTR [r10+r12*8-8]
	movabs rdx, -9223372036854775808
	or rax, rdx
	mov QWORD PTR [r10+r12*8-8], rax
	call {vg_rsa_zero_11}
	call {vg_rsa_zero_12}
	call {vg_rsa_zero_13}
	call {vg_rsa_zero_14}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	shr r12, 1
	sub r12, 2
	mov rax, r12
	add rax, 1
	shl rax, 3
	add rsi, rax
	sub r12, 1
	xor r14d, r14d
225:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 225b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r10, r9
	add r10, r10
	add r10, r10
	add r10, r10
	add r10, rdi
	add r10, 256
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, rdi
	add r8, 256
	shr r12, 1
	sub r12, 2
	call {vg_rsa_recip}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	shr r12, 1
	sub r12, 2
	mov rax, r12
	add rax, 1
	mov QWORD PTR [rdi+200], rax
	call {vg_rsa_recover_divide}
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	mov r10, r9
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
	call {vg_rsa_zero_4}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r15, -1
	xor ecx, ecx
	mov r10, r9
	add r10, rdi
	add r10, 256
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_addm_words}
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
	call {vg_rsa_zero_10}
	call {vg_rsa_zero_11}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	mov r10, r9
	add r10, r10
	add r10, r10
	add r10, r9
	add r10, r10
	add r10, rdi
	add r10, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	mov r11, QWORD PTR [rdi+160]
	add r11, 7
	shr r11, 3
	xor r13d, r13d
	shr r12, 1
	sub r12, 1
226:
	mov rcx, QWORD PTR [rbx+r13*8]
	mov r8, r13
	add r8, r8
	add r8, r8
	add r8, r8
	add r8, r10
	mov r9, rsi
	xor r15d, r15d
	xor r14d, r14d
227:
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
	jne 227b
	mov rax, QWORD PTR [r8+r12*8]
	add rax, r15
	mov QWORD PTR [r8+r12*8], rax
	mov rax, QWORD PTR [r8+r12*8+8]
	adc rax, 0
	mov QWORD PTR [r8+r12*8+8], rax
	add r13, 1
	cmp r13, r11
	jne 226b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, rdi
	add rbx, 256
	xor r15d, r15d
	xor r14d, r14d
228:
	add r15, r15
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [rbx+r14*8], rax
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 228b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, rdi
	add rbx, 256
	xor r15d, r15d
	xor r14d, r14d
229:
	add r15, r15
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [rbx+r14*8], rax
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 229b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	xor r15d, r15d
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, rdi
	add r8, 256
	mov r10, rdi
	add r10, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	call {vg_rsa_sub_words}
	cmp r15, 1
	sbb r15, r15
	and r15, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+176], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	xor r15d, r15d
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r8
	add r8, rdi
	add r8, 256
	mov r10, r9
	add r10, rdi
	add r10, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	call {vg_rsa_sub_words}
	cmp r15, 1
	sbb r15, r15
	and r15, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+176], r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rsi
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
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	xor eax, eax
	mov QWORD PTR [rbx+r12*8-32], rax
	mov QWORD PTR [rbx+r12*8-24], rax
	mov QWORD PTR [rbx+r12*8-16], rax
	mov QWORD PTR [rbx+r12*8-8], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	xor r15d, r15d
	xor r14d, r14d
230:
	mov rax, QWORD PTR [rbx+r14*8]
	or r15, rax
	add r14, 1
	cmp r14, r12
	jne 230b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	cmp r15, 1
	sbb r15, r15
	mov QWORD PTR [rdi+232], r15
	mov rax, r15
	and rax, 1
	or rax, QWORD PTR [rbx]
	mov QWORD PTR [rbx], rax
	xor eax, eax
	mov QWORD PTR [rdi+248], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 133
	jb 231f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rax, r12
	sub rax, 132
	shl rax, 3
	add rbx, rax
	xor r15d, r15d
	mov r12d, 128
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 128
	mov rsi, r9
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
	add rbx, rdi
	add rbx, 256
	add rbx, 1024
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_6}
	mov rax, QWORD PTR [rdi+216]
	xor rax, -1
	and rax, 128
	add rax, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+248], rax
231:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 69
	jb 232f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rax, r12
	sub rax, 68
	shl rax, 3
	add rbx, rax
	xor r15d, r15d
	mov r12d, 64
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 64
	mov rsi, r9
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
	add rbx, rdi
	add rbx, 256
	add rbx, 512
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_6}
	mov rax, QWORD PTR [rdi+216]
	xor rax, -1
	and rax, 64
	add rax, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+248], rax
232:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 37
	jb 233f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rax, r12
	sub rax, 36
	shl rax, 3
	add rbx, rax
	xor r15d, r15d
	mov r12d, 32
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 32
	mov rsi, r9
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
	add rbx, rdi
	add rbx, 256
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_6}
	mov rax, QWORD PTR [rdi+216]
	xor rax, -1
	and rax, 32
	add rax, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+248], rax
233:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 21
	jb 234f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rax, r12
	sub rax, 20
	shl rax, 3
	add rbx, rax
	xor r15d, r15d
	mov r12d, 16
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 16
	mov rsi, r9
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
	add rbx, rdi
	add rbx, 256
	add rbx, 128
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_6}
	mov rax, QWORD PTR [rdi+216]
	xor rax, -1
	and rax, 16
	add rax, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+248], rax
234:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 13
	jb 235f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rax, r12
	sub rax, 12
	shl rax, 3
	add rbx, rax
	xor r15d, r15d
	mov r12d, 8
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 8
	mov rsi, r9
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
	add rbx, rdi
	add rbx, 256
	add rbx, 64
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_6}
	mov rax, QWORD PTR [rdi+216]
	xor rax, -1
	and rax, 8
	add rax, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+248], rax
235:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 9
	jb 236f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rax, r12
	sub rax, 8
	shl rax, 3
	add rbx, rax
	xor r15d, r15d
	mov r12d, 4
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 4
	mov rsi, r9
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
	add rbx, rdi
	add rbx, 256
	add rbx, 32
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_6}
	mov rax, QWORD PTR [rdi+216]
	xor rax, -1
	and rax, 4
	add rax, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+248], rax
236:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 7
	jb 237f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rax, r12
	sub rax, 6
	shl rax, 3
	add rbx, rax
	xor r15d, r15d
	mov r12d, 2
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 2
	mov rsi, r9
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
	add rbx, rdi
	add rbx, 256
	add rbx, 16
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_6}
	mov rax, QWORD PTR [rdi+216]
	xor rax, -1
	and rax, 2
	add rax, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+248], rax
237:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 6
	jb 238f
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rax, r12
	sub rax, 5
	shl rax, 3
	add rbx, rax
	xor r15d, r15d
	mov r12d, 1
	call {vg_rsa_or_words}
	cmp r15, 1
	sbb r15, r15
	xor r15, -1
	mov QWORD PTR [rdi+216], r15
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 1
	mov rsi, r9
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
	add rbx, rdi
	add rbx, 256
	add rbx, 8
	call {vg_rsa_copy_words}
	call {vg_rsa_select_7_6}
	mov rax, QWORD PTR [rdi+216]
	xor rax, -1
	and rax, 1
	add rax, QWORD PTR [rdi+248]
	mov QWORD PTR [rdi+248], rax
238:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rdx, QWORD PTR [rbx+r12*8-40]
	xor r11d, r11d
	mov rcx, rdx
	shr rcx, 32
	mov r8, rdx
	shl r8, 32
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 32
	add r11, r9
	mov rcx, rdx
	shr rcx, 48
	mov r8, rdx
	shl r8, 16
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 16
	add r11, r9
	mov rcx, rdx
	shr rcx, 56
	mov r8, rdx
	shl r8, 8
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 8
	add r11, r9
	mov rcx, rdx
	shr rcx, 60
	mov r8, rdx
	shl r8, 4
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 4
	add r11, r9
	mov rcx, rdx
	shr rcx, 62
	mov r8, rdx
	shl r8, 2
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 2
	add r11, r9
	mov rcx, rdx
	shr rcx, 63
	mov r8, rdx
	shl r8, 1
	cmp rcx, 1
	cmovb rdx, r8
	sbb r9, r9
	and r9, 1
	add r11, r9
	and r11, -2
	mov QWORD PTR [rdi+240], r11
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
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
	add rsi, rdi
	add rsi, 256
	mov rcx, QWORD PTR [rdi+240]
	mov rax, QWORD PTR [r8]
	shl rax, cl
	mov QWORD PTR [rsi], rax
	call {vg_rsa_shl_words}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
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
	call {vg_rsa_zero_3}
	call {vg_rsa_zero_1}
	call {vg_rsa_zero_5}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov r8, QWORD PTR [rbx+r12*8-40]
	mov r9, QWORD PTR [rbx+r12*8-48]
	xor r10d, r10d
	xor r11d, r11d
	xor r13d, r13d
	mov ecx, 64
239:
	shld r11, r13, 2
	shld r13, r8, 2
	shld r8, r9, 2
	shl r9, 2
	mov r14, r10
	shr r14, 62
	mov r15, r10
	shl r15, 2
	or r15, 1
	mov rax, r13
	sub rax, r15
	mov rdx, r11
	sbb rdx, r14
	cmovae r13, rax
	cmovae r11, rdx
	sbb rbx, rbx
	add r10, r10
	add r10, 1
	add r10, rbx
	sub rcx, 1
	jne 239b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov QWORD PTR [rbx+r12*8-40], r11
	mov QWORD PTR [rbx+r12*8-48], r13
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	shr r12, 1
	sub r12, 2
	mov rax, r10
	add rax, rax
	mov QWORD PTR [rsi+r12*8-8], rax
	mov rax, r10
	shr rax, 63
	mov QWORD PTR [rsi+r12*8], rax
	mov rsi, r9
	add rsi, rdi
	add rsi, 256
	mov QWORD PTR [rsi+16], r10
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r10, r9
	add r10, rdi
	add r10, 256
	mov r8, r9
	add r8, rdi
	add r8, 256
	mov r12d, 3
	call {vg_rsa_recip}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	shr r12, 1
	sub r12, 2
	sub r12, 1
	mov QWORD PTR [rdi+200], r12
240:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	mov r11, r9
	add r11, rdi
	add r11, 256
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov r10, r9
	add r10, r10
	add r10, r9
	add r10, rdi
	add r10, 256
	shr r12, 1
	sub r12, 2
	mov rcx, QWORD PTR [rdi+200]
	sub rcx, 1
	sub r12, rcx
	add r12, 2
	shl rcx, 3
	add r10, rcx
	add rbx, rcx
	add rbx, rcx
	mov r8, rbx
	mov rax, QWORD PTR [rbx+r12*8-24]
	mov rdx, QWORD PTR [rbx+r12*8-32]
	shld rax, rdx, 63
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rbx+r12*8-16]
	mov rdx, QWORD PTR [rbx+r12*8-24]
	shld rax, rdx, 63
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rbx+r12*8-8]
	mov rdx, QWORD PTR [rbx+r12*8-16]
	shld rax, rdx, 63
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [r10+r12*8-24]
	mov rdx, QWORD PTR [r10+r12*8-32]
	shld rax, rdx, 63
	mov QWORD PTR [r11+8], rax
	mov rax, QWORD PTR [r10+r12*8-16]
	mov rdx, QWORD PTR [r10+r12*8-24]
	shld rax, rdx, 63
	mov QWORD PTR [r11+16], rax
	mov rbx, rsi
	mov r10, r11
	mov r12d, 3
	mov rsi, QWORD PTR [r10+r12*8-8]
	mov rdx, QWORD PTR [rbx+r12*8-8]
	mov rax, QWORD PTR [rbx+r12*8-16]
	mov r9, rsi
	sub r9, rdx
	cmp r9, 1
	sbb r9, r9
	mov r13, r9
	xor r13, -1
	and rdx, r13
	mov r14, rax
	mov r13, rdx
	mov rax, QWORD PTR [r11]
	mul r13
	add rax, r14
	adc rdx, r13
	mov rcx, rdx
	add rcx, 1
	mov r13, rax
	mov rax, rcx
	mul rsi
	sub r14, rax
	cmp r13, r14
	sbb r15, r15
	add rcx, r15
	and r15, rsi
	add r14, r15
	mov r15, rsi
	sub r15, 1
	cmp r15, r14
	adc rcx, 0
	or rcx, r9
	mov rax, QWORD PTR [r10+r12*8-16]
	mul rcx
	mov r9, rax
	mov rsi, rdx
	mov rax, QWORD PTR [r10+r12*8-8]
	mul rcx
	add rax, rsi
	adc rdx, 0
	mov r13, QWORD PTR [rbx+r12*8-24]
	sub r13, r9
	mov r14, QWORD PTR [rbx+r12*8-16]
	sbb r14, rax
	mov r15, QWORD PTR [rbx+r12*8-8]
	sbb r15, rdx
	mov rsi, r15
	add rsi, rsi
	sbb rsi, rsi
	add rcx, rsi
	mov rax, QWORD PTR [r10+r12*8-16]
	and rax, rsi
	mov rdx, QWORD PTR [r10+r12*8-8]
	and rdx, rsi
	add r13, rax
	adc r14, rdx
	adc r15, 0
	mov rsi, r15
	add rsi, rsi
	sbb rsi, rsi
	add rcx, rsi
	mov rax, QWORD PTR [r10+r12*8-16]
	and rax, rsi
	mov rdx, QWORD PTR [r10+r12*8-8]
	and rdx, rsi
	add r13, rax
	adc r14, rdx
	adc r15, 0
	mov QWORD PTR [rdi+208], rcx
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov r10, r9
	add r10, r10
	add r10, r9
	add r10, rdi
	add r10, 256
	shr r12, 1
	sub r12, 2
	mov rcx, QWORD PTR [rdi+200]
	sub rcx, 1
	sub r12, rcx
	add r12, 2
	shl rcx, 3
	add r10, rcx
	add rbx, rcx
	add rbx, rcx
	mov r8, rbx
	mov rcx, QWORD PTR [rdi+208]
	mov QWORD PTR [r10], rcx
	xor r9d, r9d
	xor r15d, r15d
	xor r14d, r14d
241:
	mov rax, QWORD PTR [r10+r14*8]
	mul rcx
	add rax, r9
	adc rdx, 0
	mov r9, rdx
	mov rdx, QWORD PTR [rbx+r14*8]
	add r15, r15
	sbb rdx, rax
	sbb r15, r15
	mov QWORD PTR [rbx+r14*8], rdx
	add r14, 1
	cmp r14, r12
	jne 241b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov r10, r9
	add r10, r10
	add r10, r9
	add r10, rdi
	add r10, 256
	shr r12, 1
	sub r12, 2
	mov rcx, QWORD PTR [rdi+200]
	sub rcx, 1
	sub r12, rcx
	add r12, 2
	shl rcx, 3
	add r10, rcx
	add rbx, rcx
	add rbx, rcx
	mov r8, rbx
	mov rax, QWORD PTR [r10]
	add rax, rax
	mov rdx, QWORD PTR [r10+8]
	adc rdx, 0
	sub rax, 1
	sbb rdx, 0
	mov QWORD PTR [r10], rax
	mov QWORD PTR [r10+8], rdx
	call {vg_rsa_recover_fix}
	call {vg_rsa_recover_fix}
	call {vg_rsa_recover_fix}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov r10, r9
	add r10, r10
	add r10, r9
	add r10, rdi
	add r10, 256
	shr r12, 1
	sub r12, 2
	mov rcx, QWORD PTR [rdi+200]
	sub rcx, 1
	sub r12, rcx
	add r12, 2
	shl rcx, 3
	add r10, rcx
	add rbx, rcx
	add rbx, rcx
	mov r8, rbx
	mov rax, QWORD PTR [r10]
	mov rdx, QWORD PTR [r10+8]
	add rax, 1
	adc rdx, 0
	mov QWORD PTR [r10], rax
	mov QWORD PTR [r10+8], rdx
	mov rax, QWORD PTR [rdi+200]
	sub rax, 1
	mov QWORD PTR [rdi+200], rax
	jne 240b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	xor r15d, r15d
	xor r14d, r14d
242:
	mov rax, QWORD PTR [rbx+r14*8]
	or r15, rax
	add r14, 1
	cmp r14, r12
	jne 242b
	cmp r15, 1
	sbb r15, r15
	and r15, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+176], r15
	call {vg_rsa_zero_2}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	xor r14d, r14d
243:
	mov rax, QWORD PTR [r8+r14*8]
	shr rax, 1
	mov rdx, QWORD PTR [r8+r14*8+8]
	and rdx, 1
	ror rdx, 1
	add rax, rdx
	mov QWORD PTR [rsi+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 243b
	mov rax, QWORD PTR [rdi+248]
	mov rdx, rax
	shr rax, 1
	mov QWORD PTR [rdi+248], rax
	and rdx, 1
	shl rdx, 5
	mov rax, QWORD PTR [rdi+240]
	shr rax, 1
	add rax, rdx
	mov QWORD PTR [rdi+240], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 68
	jb 244f
	mov rax, QWORD PTR [rdi+248]
	and rax, 64
	cmp rax, 1
	sbb rax, rax
	mov QWORD PTR [rdi+216], rax
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 64
	mov rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	add rsi, 512
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_2_6}
244:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 36
	jb 245f
	mov rax, QWORD PTR [rdi+248]
	and rax, 32
	cmp rax, 1
	sbb rax, rax
	mov QWORD PTR [rdi+216], rax
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 32
	mov rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_2_6}
245:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 20
	jb 246f
	mov rax, QWORD PTR [rdi+248]
	and rax, 16
	cmp rax, 1
	sbb rax, rax
	mov QWORD PTR [rdi+216], rax
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 16
	mov rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	add rsi, 128
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_2_6}
246:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 12
	jb 247f
	mov rax, QWORD PTR [rdi+248]
	and rax, 8
	cmp rax, 1
	sbb rax, rax
	mov QWORD PTR [rdi+216], rax
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 8
	mov rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	add rsi, 64
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_2_6}
247:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 8
	jb 248f
	mov rax, QWORD PTR [rdi+248]
	and rax, 4
	cmp rax, 1
	sbb rax, rax
	mov QWORD PTR [rdi+216], rax
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 4
	mov rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	add rsi, 32
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_2_6}
248:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 6
	jb 249f
	mov rax, QWORD PTR [rdi+248]
	and rax, 2
	cmp rax, 1
	sbb rax, rax
	mov QWORD PTR [rdi+216], rax
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 2
	mov rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	add rsi, 16
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_2_6}
249:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	cmp r12, 5
	jb 250f
	mov rax, QWORD PTR [rdi+248]
	and rax, 1
	cmp rax, 1
	sbb rax, rax
	mov QWORD PTR [rdi+216], rax
	call {vg_rsa_zero_6}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	sub r12, 1
	mov rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	add rsi, 8
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	call {vg_rsa_select_2_6}
250:
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rcx, QWORD PTR [rdi+240]
	call {vg_rsa_shr_words}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_copy_words}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	mov rax, QWORD PTR [rdi+232]
	and rax, 1
	mov rdx, QWORD PTR [rbx]
	sub rdx, rax
	mov QWORD PTR [rbx], rdx
	call {vg_rsa_recover_narrow}
	call {vg_rsa_zero_10}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r15, -1
	xor ecx, ecx
	mov r10, r9
	add r10, r10
	add r10, r10
	add r10, rdi
	add r10, 256
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	call {vg_rsa_addm_words}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	xor r14d, r14d
251:
	mov rax, QWORD PTR [r8+r14*8]
	shr rax, 1
	mov rdx, QWORD PTR [r8+r14*8+8]
	and rdx, 1
	ror rdx, 1
	add rax, rdx
	mov QWORD PTR [rsi+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 251b
	call {vg_rsa_zero_11}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	xor r15d, r15d
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r8
	add r8, rdi
	add r8, 256
	mov r10, r9
	add r10, r10
	add r10, r10
	add r10, rdi
	add r10, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	call {vg_rsa_sub_words}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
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
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	xor r14d, r14d
252:
	mov rax, QWORD PTR [r8+r14*8]
	shr rax, 1
	mov rdx, QWORD PTR [r8+r14*8+8]
	and rdx, 1
	ror rdx, 1
	add rax, rdx
	mov QWORD PTR [rsi+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 252b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+144]
	mov r15, QWORD PTR [rdi+176]
	call {vg_rsa_store_be}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+168]
	mov rcx, QWORD PTR [rdi+144]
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
	mov rcx, QWORD PTR [rdi+144]
	xor eax, eax
253:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 253b
	mov rsi, QWORD PTR [rdi+168]
	mov rcx, QWORD PTR [rdi+144]
	xor eax, eax
254:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 254b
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
