// The functions of `src/internal/vg_scrypt_romix_sse2_pbkdf2_hmac_sha256_scratch_shani_body.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_scrypt_romix_sse2_pbkdf2_hmac_sha256_scratch_shani_body:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	push r9
	.cfi_def_cfa_offset 16
	push r8
	.cfi_def_cfa_offset 24
	push rsi
	.cfi_def_cfa_offset 32
	push rdi
	.cfi_def_cfa_offset 40
	push rax
	.cfi_def_cfa_offset 48
	push rax
	.cfi_def_cfa_offset 56
	push rax
	.cfi_def_cfa_offset 64
	mov rax, QWORD PTR [rsp+64]
	ror rax, 57
	mov r8, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	mov QWORD PTR [rsp+8], r8
	mov r8d, 1
	call {vg_pbkdf2_hmac_sha256_scratch_shani}
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp+16], rax
20:
	mov rdi, QWORD PTR [rsp+16]
	mov rsi, QWORD PTR [rsp+40]
	mov rdx, QWORD PTR [rsp+72]
	mov rcx, QWORD PTR [rsp+80]
	mov r8, QWORD PTR [rsp+88]
	mov r9, rsi
	add r9, 2
	call {vg_scrypt_romix_sse2}
	mov rcx, QWORD PTR [rsp+40]
	ror rcx, 57
	mov rax, QWORD PTR [rsp+16]
	add rax, rcx
	mov rdx, QWORD PTR [rsp+64]
	ror rdx, 57
	add rdx, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp+16], rax
	cmp rax, rdx
	jne 20b
	mov rdi, QWORD PTR [rsp+24]
	mov rsi, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+48]
	mov rcx, QWORD PTR [rsp+64]
	ror rcx, 57
	mov r9, QWORD PTR [rsp+104]
	mov rax, QWORD PTR [rsp+112]
	mov r8, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp], rax
	mov QWORD PTR [rsp+8], r8
	mov r8d, 1
	call {vg_pbkdf2_hmac_sha256_scratch_shani}
	pop rax
	.cfi_def_cfa_offset 56
	pop rax
	.cfi_def_cfa_offset 48
	pop rax
	.cfi_def_cfa_offset 40
	pop rax
	.cfi_def_cfa_offset 32
	pop rax
	.cfi_def_cfa_offset 24
	pop rax
	.cfi_def_cfa_offset 16
	pop rax
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
