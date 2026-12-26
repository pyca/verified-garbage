// The functions of `src/internal/vg_mldsa87_sign_message_prepared_matrix_core_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_sign_message_prepared_matrix_core_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	cmp r8, 256
	jb 20f
	mov eax, 2
	jmp 21f
20:
	mov r10, QWORD PTR [rsp+8]
	mov r11, QWORD PTR [rsp+16]
	mov eax, 0
	push rdi
	.cfi_def_cfa_offset 16
	push rsi
	.cfi_def_cfa_offset 24
	push rdx
	.cfi_def_cfa_offset 32
	push rcx
	.cfi_def_cfa_offset 40
	push r8
	.cfi_def_cfa_offset 48
	push r10
	.cfi_def_cfa_offset 56
	push r9
	.cfi_def_cfa_offset 64
	push r11
	.cfi_def_cfa_offset 72
	push rax
	.cfi_def_cfa_offset 80
	mov BYTE PTR [rsp+1], r8b
	mov rdi, QWORD PTR [rsp+8]
	add rdi, 144384
	mov eax, 0
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], rax
	mov QWORD PTR [rdi+16], rax
	mov QWORD PTR [rdi+24], rax
	mov QWORD PTR [rdi+32], rax
	mov QWORD PTR [rdi+40], rax
	mov QWORD PTR [rdi+48], rax
	mov QWORD PTR [rdi+56], rax
	mov QWORD PTR [rdi+64], rax
	mov QWORD PTR [rdi+72], rax
	mov QWORD PTR [rdi+80], rax
	mov QWORD PTR [rdi+88], rax
	mov QWORD PTR [rdi+96], rax
	mov QWORD PTR [rdi+104], rax
	mov QWORD PTR [rdi+112], rax
	mov QWORD PTR [rdi+120], rax
	mov QWORD PTR [rdi+128], rax
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+184], rax
	mov QWORD PTR [rdi+192], rax
	mov rdi, QWORD PTR [rsp+8]
	add rdi, 144384
	mov esi, 136
	mov edx, 0
	mov rcx, QWORD PTR [rsp+64]
	add rcx, 64
	mov r8d, 64
	mov r9, QWORD PTR [rsp+8]
	add r9, 144584
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, QWORD PTR [rsp+8]
	add rdi, 144384
	mov esi, 136
	mov edx, 64
	mov rcx, rsp
	mov r8d, 2
	mov r9, QWORD PTR [rsp+8]
	add r9, 144584
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, QWORD PTR [rsp+8]
	add rdi, 144384
	mov esi, 136
	mov edx, 66
	mov rcx, QWORD PTR [rsp+40]
	mov r8, QWORD PTR [rsp+32]
	mov r9, QWORD PTR [rsp+8]
	add r9, 144584
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, QWORD PTR [rsp+8]
	add rdi, 144384
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+56]
	mov r8, QWORD PTR [rsp+48]
	mov r9, QWORD PTR [rsp+8]
	add r9, 144584
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, QWORD PTR [rsp+8]
	add rdi, 144384
	mov esi, 136
	mov rdx, rax
	mov ecx, 31
	mov r8, QWORD PTR [rsp+8]
	add r8, 144584
	call {vg_keccak_pad_scratch_avx512}
	mov rdi, QWORD PTR [rsp+8]
	add rdi, 144384
	mov esi, 136
	mov edx, 0
	mov rcx, QWORD PTR [rsp+8]
	add rcx, 145224
	mov r8d, 64
	mov r9, QWORD PTR [rsp+8]
	add r9, 144584
	call {vg_keccak_squeeze_scratch_avx512}
	mov rdi, QWORD PTR [rsp+64]
	mov rsi, QWORD PTR [rsp+8]
	add rsi, 145224
	mov rdx, QWORD PTR [rsp+16]
	mov rcx, QWORD PTR [rsp+24]
	mov r8, QWORD PTR [rsp+8]
	mov r9, QWORD PTR [rdi+4896]
	call {vg_mldsa87_sign_with_cache_avx512}
	pop r11
	.cfi_def_cfa_offset 72
	pop r11
	.cfi_def_cfa_offset 64
	pop r11
	.cfi_def_cfa_offset 56
	pop r11
	.cfi_def_cfa_offset 48
	pop r11
	.cfi_def_cfa_offset 40
	pop r11
	.cfi_def_cfa_offset 32
	pop r11
	.cfi_def_cfa_offset 24
	pop r11
	.cfi_def_cfa_offset 16
	pop r11
	.cfi_def_cfa_offset 8
21:
	ret
	.cfi_endproc
	.p2align 6
