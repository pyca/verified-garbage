// The functions of `src/internal/vg_dsa_parameter_search_1024.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_parameter_search_1024:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	sub rsp, 48
	.cfi_def_cfa_offset 56
	mov QWORD PTR [rsp], rbx
	mov QWORD PTR [rsp+8], rbp
	mov QWORD PTR [rsp+16], r12
	mov QWORD PTR [rsp+24], r13
	mov QWORD PTR [rsp+32], r14
	mov QWORD PTR [rsp+40], r15
	sub rsp, 32
	.cfi_def_cfa_offset 88
	sub rsp, 296
	.cfi_def_cfa_offset 384
	mov QWORD PTR [rsp+232], rax
	mov QWORD PTR [rsp+240], r10
	mov QWORD PTR [rsp+248], r11
	mov QWORD PTR [rsp+48], rdi
	mov QWORD PTR [rsp+56], rsi
	mov QWORD PTR [rsp+296], rdx
	mov QWORD PTR [rsp+64], rcx
	mov QWORD PTR [rsp+72], r8
	mov QWORD PTR [rsp+104], rcx
	mov QWORD PTR [rsp+120], r8
	mov QWORD PTR [rsp+88], rcx
	xor eax, eax
	mov QWORD PTR [rsp+96], rax
	mov QWORD PTR [rsp+80], rax
	mov QWORD PTR [rsp+40], r9
	mov eax, 128
	mov QWORD PTR [rsp+136], rax
	mov eax, 20
	mov QWORD PTR [rsp+144], rax
	mov QWORD PTR [rsp+224], rax
	mov rax, QWORD PTR [rsp+392]
	mov QWORD PTR [rsp+304], rax
	mov rax, QWORD PTR [rax]
	mov QWORD PTR [rsp+312], rax
	mov rax, QWORD PTR [rsp+40]
	add rax, 24576
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+40]
	add rax, 24640
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+40]
	add rax, 16384
	mov QWORD PTR [rsp+112], rax
	xor eax, eax
	mov QWORD PTR [rsp+128], rax
20:
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+320], rax
	mov rcx, QWORD PTR [rsp+312]
	test rcx, rcx
	je 21f
	mov rcx, QWORD PTR [rsp+120]
	sub rcx, rax
	cmp rcx, 20
	jb 23f
	mov rcx, QWORD PTR [rsp+104]
	add rcx, rax
	mov QWORD PTR [rsp+8], rcx
	add rax, 20
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+40]
	add rax, 25408
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+8]
	mov QWORD PTR [rsp+216], rax
	mov eax, 20
	mov QWORD PTR [rsp+224], rax
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha1_init_core}
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+216]
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov rax, QWORD PTR [rsp+232]
	call rax
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov rax, QWORD PTR [rsp+240]
	call rax
	mov rdi, QWORD PTR [rsp]
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 3328
	mov rcx, QWORD PTR [rsp+224]
	mov rdx, rcx
	shl rdx, 3
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
25:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 25b
	movzx eax, BYTE PTR [r11-1]
	or rax, 1
	mov BYTE PTR [r11-1], al
	mov rdi, QWORD PTR [rsp+40]
	mov esi, 5120
	mov rdx, QWORD PTR [rsp+104]
	add rdx, QWORD PTR [rsp+128]
	mov rcx, QWORD PTR [rsp+120]
	sub rcx, QWORD PTR [rsp+128]
	mov r8, rsp
	add r8, 152
	mov r9d, 160
	mov rax, QWORD PTR [rsp+248]
	call rax
	mov eax, eax
	test rax, rax
	je 26f
	mov rcx, QWORD PTR [rsp+152]
	add rcx, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+128], rcx
26:
	mov rcx, rax
	shr rcx, 1
	add rax, rcx
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 1
	je 27f
	jmp 28f
27:
	mov rdi, QWORD PTR [rsp+40]
	add rdi, 27840
	xor eax, eax
	mov QWORD PTR [rdi], rax
	mov eax, 1
	mov QWORD PTR [rdi+8], rax
29:
	mov rcx, QWORD PTR [rdi+8]
	mov rax, QWORD PTR [rsp+40]
	mov rdx, QWORD PTR [rsp+24]
	add rax, 25024
	mov QWORD PTR [rsp], rax
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+216], rdx
	mov rsi, QWORD PTR [rsp+8]
	mov rdi, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsp+16]
	add rax, 0
	movzx ecx, BYTE PTR [rsi+19]
	add rax, rcx
	mov BYTE PTR [rdi+19], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+18]
	add rax, rcx
	mov BYTE PTR [rdi+18], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+17]
	add rax, rcx
	mov BYTE PTR [rdi+17], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+16]
	add rax, rcx
	mov BYTE PTR [rdi+16], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+15]
	add rax, rcx
	mov BYTE PTR [rdi+15], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+14]
	add rax, rcx
	mov BYTE PTR [rdi+14], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+13]
	add rax, rcx
	mov BYTE PTR [rdi+13], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+12]
	add rax, rcx
	mov BYTE PTR [rdi+12], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+11]
	add rax, rcx
	mov BYTE PTR [rdi+11], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+10]
	add rax, rcx
	mov BYTE PTR [rdi+10], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+9]
	add rax, rcx
	mov BYTE PTR [rdi+9], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+8]
	add rax, rcx
	mov BYTE PTR [rdi+8], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+7]
	add rax, rcx
	mov BYTE PTR [rdi+7], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+6]
	add rax, rcx
	mov BYTE PTR [rdi+6], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+5]
	add rax, rcx
	mov BYTE PTR [rdi+5], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+4]
	add rax, rcx
	mov BYTE PTR [rdi+4], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+3]
	add rax, rcx
	mov BYTE PTR [rdi+3], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+2]
	add rax, rcx
	mov BYTE PTR [rdi+2], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+1]
	add rax, rcx
	mov BYTE PTR [rdi+1], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi]
	add rax, rcx
	mov BYTE PTR [rdi], al
	shr rax, 8
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha1_init_core}
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+216]
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov rax, QWORD PTR [rsp+232]
	call rax
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov rax, QWORD PTR [rsp+240]
	call rax
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 3328
	mov rdi, QWORD PTR [rsp+32]
	add rdi, 120
	mov ecx, 20
	mov edx, 160
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	or r8, r9
	xor r9d, r9d
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
210:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 210b
	mov rsi, QWORD PTR [rsp+8]
	mov rdi, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsp+16]
	add rax, 1
	movzx ecx, BYTE PTR [rsi+19]
	add rax, rcx
	mov BYTE PTR [rdi+19], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+18]
	add rax, rcx
	mov BYTE PTR [rdi+18], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+17]
	add rax, rcx
	mov BYTE PTR [rdi+17], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+16]
	add rax, rcx
	mov BYTE PTR [rdi+16], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+15]
	add rax, rcx
	mov BYTE PTR [rdi+15], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+14]
	add rax, rcx
	mov BYTE PTR [rdi+14], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+13]
	add rax, rcx
	mov BYTE PTR [rdi+13], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+12]
	add rax, rcx
	mov BYTE PTR [rdi+12], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+11]
	add rax, rcx
	mov BYTE PTR [rdi+11], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+10]
	add rax, rcx
	mov BYTE PTR [rdi+10], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+9]
	add rax, rcx
	mov BYTE PTR [rdi+9], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+8]
	add rax, rcx
	mov BYTE PTR [rdi+8], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+7]
	add rax, rcx
	mov BYTE PTR [rdi+7], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+6]
	add rax, rcx
	mov BYTE PTR [rdi+6], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+5]
	add rax, rcx
	mov BYTE PTR [rdi+5], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+4]
	add rax, rcx
	mov BYTE PTR [rdi+4], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+3]
	add rax, rcx
	mov BYTE PTR [rdi+3], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+2]
	add rax, rcx
	mov BYTE PTR [rdi+2], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+1]
	add rax, rcx
	mov BYTE PTR [rdi+1], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi]
	add rax, rcx
	mov BYTE PTR [rdi], al
	shr rax, 8
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha1_init_core}
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+216]
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov rax, QWORD PTR [rsp+232]
	call rax
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov rax, QWORD PTR [rsp+240]
	call rax
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 3328
	mov rdi, QWORD PTR [rsp+32]
	add rdi, 100
	mov ecx, 20
	mov edx, 160
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	or r8, r9
	xor r9d, r9d
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
211:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 211b
	mov rsi, QWORD PTR [rsp+8]
	mov rdi, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsp+16]
	add rax, 2
	movzx ecx, BYTE PTR [rsi+19]
	add rax, rcx
	mov BYTE PTR [rdi+19], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+18]
	add rax, rcx
	mov BYTE PTR [rdi+18], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+17]
	add rax, rcx
	mov BYTE PTR [rdi+17], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+16]
	add rax, rcx
	mov BYTE PTR [rdi+16], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+15]
	add rax, rcx
	mov BYTE PTR [rdi+15], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+14]
	add rax, rcx
	mov BYTE PTR [rdi+14], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+13]
	add rax, rcx
	mov BYTE PTR [rdi+13], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+12]
	add rax, rcx
	mov BYTE PTR [rdi+12], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+11]
	add rax, rcx
	mov BYTE PTR [rdi+11], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+10]
	add rax, rcx
	mov BYTE PTR [rdi+10], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+9]
	add rax, rcx
	mov BYTE PTR [rdi+9], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+8]
	add rax, rcx
	mov BYTE PTR [rdi+8], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+7]
	add rax, rcx
	mov BYTE PTR [rdi+7], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+6]
	add rax, rcx
	mov BYTE PTR [rdi+6], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+5]
	add rax, rcx
	mov BYTE PTR [rdi+5], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+4]
	add rax, rcx
	mov BYTE PTR [rdi+4], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+3]
	add rax, rcx
	mov BYTE PTR [rdi+3], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+2]
	add rax, rcx
	mov BYTE PTR [rdi+2], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+1]
	add rax, rcx
	mov BYTE PTR [rdi+1], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi]
	add rax, rcx
	mov BYTE PTR [rdi], al
	shr rax, 8
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha1_init_core}
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+216]
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov rax, QWORD PTR [rsp+232]
	call rax
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov rax, QWORD PTR [rsp+240]
	call rax
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 3328
	mov rdi, QWORD PTR [rsp+32]
	add rdi, 80
	mov ecx, 20
	mov edx, 160
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	or r8, r9
	xor r9d, r9d
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
212:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 212b
	mov rsi, QWORD PTR [rsp+8]
	mov rdi, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsp+16]
	add rax, 3
	movzx ecx, BYTE PTR [rsi+19]
	add rax, rcx
	mov BYTE PTR [rdi+19], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+18]
	add rax, rcx
	mov BYTE PTR [rdi+18], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+17]
	add rax, rcx
	mov BYTE PTR [rdi+17], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+16]
	add rax, rcx
	mov BYTE PTR [rdi+16], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+15]
	add rax, rcx
	mov BYTE PTR [rdi+15], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+14]
	add rax, rcx
	mov BYTE PTR [rdi+14], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+13]
	add rax, rcx
	mov BYTE PTR [rdi+13], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+12]
	add rax, rcx
	mov BYTE PTR [rdi+12], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+11]
	add rax, rcx
	mov BYTE PTR [rdi+11], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+10]
	add rax, rcx
	mov BYTE PTR [rdi+10], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+9]
	add rax, rcx
	mov BYTE PTR [rdi+9], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+8]
	add rax, rcx
	mov BYTE PTR [rdi+8], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+7]
	add rax, rcx
	mov BYTE PTR [rdi+7], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+6]
	add rax, rcx
	mov BYTE PTR [rdi+6], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+5]
	add rax, rcx
	mov BYTE PTR [rdi+5], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+4]
	add rax, rcx
	mov BYTE PTR [rdi+4], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+3]
	add rax, rcx
	mov BYTE PTR [rdi+3], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+2]
	add rax, rcx
	mov BYTE PTR [rdi+2], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+1]
	add rax, rcx
	mov BYTE PTR [rdi+1], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi]
	add rax, rcx
	mov BYTE PTR [rdi], al
	shr rax, 8
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha1_init_core}
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+216]
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov rax, QWORD PTR [rsp+232]
	call rax
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov rax, QWORD PTR [rsp+240]
	call rax
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 3328
	mov rdi, QWORD PTR [rsp+32]
	add rdi, 60
	mov ecx, 20
	mov edx, 160
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	or r8, r9
	xor r9d, r9d
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
213:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 213b
	mov rsi, QWORD PTR [rsp+8]
	mov rdi, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsp+16]
	add rax, 4
	movzx ecx, BYTE PTR [rsi+19]
	add rax, rcx
	mov BYTE PTR [rdi+19], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+18]
	add rax, rcx
	mov BYTE PTR [rdi+18], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+17]
	add rax, rcx
	mov BYTE PTR [rdi+17], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+16]
	add rax, rcx
	mov BYTE PTR [rdi+16], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+15]
	add rax, rcx
	mov BYTE PTR [rdi+15], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+14]
	add rax, rcx
	mov BYTE PTR [rdi+14], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+13]
	add rax, rcx
	mov BYTE PTR [rdi+13], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+12]
	add rax, rcx
	mov BYTE PTR [rdi+12], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+11]
	add rax, rcx
	mov BYTE PTR [rdi+11], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+10]
	add rax, rcx
	mov BYTE PTR [rdi+10], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+9]
	add rax, rcx
	mov BYTE PTR [rdi+9], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+8]
	add rax, rcx
	mov BYTE PTR [rdi+8], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+7]
	add rax, rcx
	mov BYTE PTR [rdi+7], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+6]
	add rax, rcx
	mov BYTE PTR [rdi+6], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+5]
	add rax, rcx
	mov BYTE PTR [rdi+5], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+4]
	add rax, rcx
	mov BYTE PTR [rdi+4], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+3]
	add rax, rcx
	mov BYTE PTR [rdi+3], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+2]
	add rax, rcx
	mov BYTE PTR [rdi+2], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+1]
	add rax, rcx
	mov BYTE PTR [rdi+1], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi]
	add rax, rcx
	mov BYTE PTR [rdi], al
	shr rax, 8
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha1_init_core}
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+216]
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov rax, QWORD PTR [rsp+232]
	call rax
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov rax, QWORD PTR [rsp+240]
	call rax
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 3328
	mov rdi, QWORD PTR [rsp+32]
	add rdi, 40
	mov ecx, 20
	mov edx, 160
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	or r8, r9
	xor r9d, r9d
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
214:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 214b
	mov rsi, QWORD PTR [rsp+8]
	mov rdi, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsp+16]
	add rax, 5
	movzx ecx, BYTE PTR [rsi+19]
	add rax, rcx
	mov BYTE PTR [rdi+19], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+18]
	add rax, rcx
	mov BYTE PTR [rdi+18], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+17]
	add rax, rcx
	mov BYTE PTR [rdi+17], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+16]
	add rax, rcx
	mov BYTE PTR [rdi+16], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+15]
	add rax, rcx
	mov BYTE PTR [rdi+15], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+14]
	add rax, rcx
	mov BYTE PTR [rdi+14], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+13]
	add rax, rcx
	mov BYTE PTR [rdi+13], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+12]
	add rax, rcx
	mov BYTE PTR [rdi+12], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+11]
	add rax, rcx
	mov BYTE PTR [rdi+11], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+10]
	add rax, rcx
	mov BYTE PTR [rdi+10], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+9]
	add rax, rcx
	mov BYTE PTR [rdi+9], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+8]
	add rax, rcx
	mov BYTE PTR [rdi+8], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+7]
	add rax, rcx
	mov BYTE PTR [rdi+7], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+6]
	add rax, rcx
	mov BYTE PTR [rdi+6], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+5]
	add rax, rcx
	mov BYTE PTR [rdi+5], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+4]
	add rax, rcx
	mov BYTE PTR [rdi+4], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+3]
	add rax, rcx
	mov BYTE PTR [rdi+3], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+2]
	add rax, rcx
	mov BYTE PTR [rdi+2], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+1]
	add rax, rcx
	mov BYTE PTR [rdi+1], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi]
	add rax, rcx
	mov BYTE PTR [rdi], al
	shr rax, 8
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha1_init_core}
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+216]
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov rax, QWORD PTR [rsp+232]
	call rax
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov rax, QWORD PTR [rsp+240]
	call rax
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 3328
	mov rdi, QWORD PTR [rsp+32]
	add rdi, 20
	mov ecx, 20
	mov edx, 160
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	or r8, r9
	xor r9d, r9d
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
215:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 215b
	mov rsi, QWORD PTR [rsp+8]
	mov rdi, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsp+16]
	add rax, 6
	movzx ecx, BYTE PTR [rsi+19]
	add rax, rcx
	mov BYTE PTR [rdi+19], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+18]
	add rax, rcx
	mov BYTE PTR [rdi+18], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+17]
	add rax, rcx
	mov BYTE PTR [rdi+17], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+16]
	add rax, rcx
	mov BYTE PTR [rdi+16], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+15]
	add rax, rcx
	mov BYTE PTR [rdi+15], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+14]
	add rax, rcx
	mov BYTE PTR [rdi+14], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+13]
	add rax, rcx
	mov BYTE PTR [rdi+13], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+12]
	add rax, rcx
	mov BYTE PTR [rdi+12], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+11]
	add rax, rcx
	mov BYTE PTR [rdi+11], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+10]
	add rax, rcx
	mov BYTE PTR [rdi+10], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+9]
	add rax, rcx
	mov BYTE PTR [rdi+9], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+8]
	add rax, rcx
	mov BYTE PTR [rdi+8], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+7]
	add rax, rcx
	mov BYTE PTR [rdi+7], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+6]
	add rax, rcx
	mov BYTE PTR [rdi+6], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+5]
	add rax, rcx
	mov BYTE PTR [rdi+5], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+4]
	add rax, rcx
	mov BYTE PTR [rdi+4], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+3]
	add rax, rcx
	mov BYTE PTR [rdi+3], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+2]
	add rax, rcx
	mov BYTE PTR [rdi+2], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi+1]
	add rax, rcx
	mov BYTE PTR [rdi+1], al
	shr rax, 8
	movzx ecx, BYTE PTR [rsi]
	add rax, rcx
	mov BYTE PTR [rdi], al
	shr rax, 8
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha1_init_core}
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+216]
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov rax, QWORD PTR [rsp+232]
	call rax
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov rax, QWORD PTR [rsp+240]
	call rax
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 3328
	mov rdi, QWORD PTR [rsp+32]
	add rdi, 0
	mov ecx, 20
	mov edx, 160
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	or r8, r9
	xor r9d, r9d
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
216:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 216b
	mov rsi, QWORD PTR [rsp+32]
	add rsi, 12
	mov rdi, QWORD PTR [rsp]
	mov ecx, 128
	mov edx, 1024
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
217:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 217b
	movzx eax, BYTE PTR [r11-1]
	or rax, 1
	mov BYTE PTR [r11-1], al
	mov rdi, QWORD PTR [rsp+40]
	add rdi, 28672
	mov r12d, 16
	mov QWORD PTR [rdi+48], r12
	xor eax, eax
	mov QWORD PTR [rdi+56], rax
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
	mov eax, 144
	mov QWORD PTR [rdi+224], rax
	mov rax, QWORD PTR [rsp+40]
	add rax, 25024
	mov QWORD PTR [rdi+128], rax
	mov rax, 128
	mov QWORD PTR [rdi+136], rax
	mov rax, QWORD PTR [rsp+40]
	add rax, 25408
	mov QWORD PTR [rdi+144], rax
	mov rax, 20
	mov QWORD PTR [rdi+152], rax
	mov rax, QWORD PTR [rsp+40]
	add rax, 25472
	mov QWORD PTR [rdi+160], rax
	mov rax, QWORD PTR [rsp+40]
	add rax, 25856
	mov QWORD PTR [rdi+168], rax
	mov rax, -1
	mov QWORD PTR [rdi+176], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, rdi
	add r8, 256
	xor eax, eax
	xor r14d, r14d
218:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 218b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+136]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
219:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 220f
	jmp 221f
220:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
221:
	test rdx, rdx
	jne 219b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
	add r8, rdi
	add r8, 256
	xor eax, eax
	xor r14d, r14d
222:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 222b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+144]
	mov rcx, QWORD PTR [rdi+152]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
223:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 224f
	jmp 225f
224:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
225:
	test rdx, rdx
	jne 223b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	xor ebp, ebp
	mov rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	xor r14d, r14d
226:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [rbx+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 226b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	xor r14d, r14d
227:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 227b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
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
	xor eax, eax
	xor r14d, r14d
228:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 228b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
229:
	xor ebp, ebp
	mov rbx, rdi
	add rbx, 256
	xor r14d, r14d
230:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [rbx+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 230b
	mov rbx, r9
	add rbx, rdi
	add rbx, 256
	add r12, 1
	xor r14d, r14d
231:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [rbx+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 231b
	sub r12, 1
	xor ebp, ebp
	mov r8, r9
	add r8, rdi
	add r8, 256
	mov r10, r9
	add r10, r10
	add r10, rdi
	add r10, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	xor r14d, r14d
232:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 232b
	mov rax, QWORD PTR [r8+r12*8]
	add rbp, rbp
	sbb rax, 0
	mov QWORD PTR [rsi+r12*8], rax
	sbb rbp, rbp
	add r12, 1
	xor r14d, r14d
233:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 233b
	sub r12, 1
	mov rax, rbp
	add rax, 1
	mov rbx, rdi
	add rbx, 256
	mov rdx, QWORD PTR [rbx]
	add rdx, rax
	mov QWORD PTR [rbx], rdx
	add r13, 1
	cmp r13, r11
	jne 229b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	xor ebp, ebp
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, rdi
	add r8, 256
	mov r10, r9
	add r10, rdi
	add r10, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	xor r14d, r14d
234:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 234b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rax, QWORD PTR [rbx]
	add rax, 1
	mov QWORD PTR [rbx], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	xor ebp, ebp
	mov rbx, rdi
	add rbx, 256
	xor r14d, r14d
235:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [rbx+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 235b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+160]
	mov rcx, QWORD PTR [rdi+136]
	mov r15, QWORD PTR [rdi+176]
	xor edx, edx
	mov r14, rsi
	add r14, rcx
236:
	mov rbp, rdx
	and rbp, 7
	je 237f
	jmp 238f
237:
	mov rbp, rdx
	shr rbp, 3
	mov rax, QWORD PTR [rbx+rbp*8]
	and rax, r15
238:
	sub r14, 1
	mov BYTE PTR [r14], al
	shr rax, 8
	add rdx, 1
	cmp rdx, rcx
	jne 236b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+168]
	mov rcx, QWORD PTR [rdi+136]
	mov r15, QWORD PTR [rdi+176]
	xor edx, edx
	mov r14, rsi
	add r14, rcx
239:
	mov rbp, rdx
	and rbp, 7
	je 240f
	jmp 241f
240:
	mov rbp, rdx
	shr rbp, 3
	mov rax, QWORD PTR [rbx+rbp*8]
	and rax, r15
241:
	sub r14, 1
	mov BYTE PTR [r14], al
	shr rax, 8
	add rdx, 1
	cmp rdx, rcx
	jne 239b
	mov rsi, QWORD PTR [rdi+160]
	movzx eax, BYTE PTR [rsi]
	cmp rax, 128
	jb 242f
	mov rdi, QWORD PTR [rsp+40]
	mov esi, 5120
	mov rdx, QWORD PTR [rsp+104]
	add rdx, QWORD PTR [rsp+128]
	mov rcx, QWORD PTR [rsp+120]
	sub rcx, QWORD PTR [rsp+128]
	mov r8, rsp
	add r8, 152
	mov r9d, 1024
	mov rax, QWORD PTR [rsp+248]
	call rax
	mov eax, eax
	test rax, rax
	je 244f
	mov rcx, QWORD PTR [rsp+152]
	add rcx, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+128], rcx
244:
	mov rcx, rax
	shr rcx, 1
	add rax, rcx
	mov QWORD PTR [rsp+152], rax
	jmp 243f
242:
	mov eax, 3
	mov QWORD PTR [rsp+152], rax
243:
	mov rdi, QWORD PTR [rsp+40]
	add rdi, 27840
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rdi+16], rax
	mov rax, QWORD PTR [rdi+16]
	cmp rax, 3
	je 245f
	jmp 246f
245:
	mov rax, QWORD PTR [rdi]
	add rax, 1
	mov QWORD PTR [rdi], rax
	mov rcx, QWORD PTR [rdi+8]
	add rcx, 7
	mov QWORD PTR [rdi+8], rcx
	cmp rax, 4096
	jb 247f
	mov eax, 2
	mov QWORD PTR [rdi+16], rax
	jmp 248f
247:
	mov eax, 3
	mov QWORD PTR [rdi+16], rax
248:
246:
	mov rax, QWORD PTR [rdi+16]
	cmp rax, 3
	je 29b
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 1
	je 249f
	jmp 250f
249:
	mov rax, QWORD PTR [rsp+104]
	add rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+88], rax
	mov rcx, QWORD PTR [rsp+120]
	sub rcx, QWORD PTR [rsp+128]
	cmp rcx, 16384
	jb 251f
	mov eax, 16384
	mov QWORD PTR [rsp+96], rax
	jmp 252f
251:
	mov QWORD PTR [rsp+96], rcx
252:
	xor eax, eax
	mov QWORD PTR [rsp+160], rax
253:
	mov rcx, QWORD PTR [rsp+96]
	mov rax, QWORD PTR [rsp+160]
	sub rcx, rax
	cmp rcx, 128
	jb 254f
	mov rax, QWORD PTR [rsp+88]
	mov rcx, QWORD PTR [rsp+160]
	add rax, rcx
	add rcx, 128
	mov QWORD PTR [rsp+168], rax
	mov QWORD PTR [rsp+160], rcx
	mov rdi, QWORD PTR [rsp+40]
	add rdi, 28672
	mov r12d, 16
	mov QWORD PTR [rdi+48], r12
	xor eax, eax
	mov QWORD PTR [rdi+56], rax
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
	mov eax, 144
	mov QWORD PTR [rdi+224], rax
	mov rax, QWORD PTR [rsp+40]
	add rax, 25472
	mov QWORD PTR [rdi+128], rax
	mov rax, 128
	mov QWORD PTR [rdi+136], rax
	mov rax, QWORD PTR [rsp+168]
	add rax, 0
	mov QWORD PTR [rdi+144], rax
	mov rax, 128
	mov QWORD PTR [rdi+152], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, rdi
	add r8, 256
	xor eax, eax
	xor r14d, r14d
256:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 256b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+136]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
257:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 258f
	jmp 259f
258:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
259:
	test rdx, rdx
	jne 257b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, rdi
	add r8, 256
	xor eax, eax
	xor r14d, r14d
260:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 260b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+144]
	mov rcx, QWORD PTR [rdi+152]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
261:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 262f
	jmp 263f
262:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
263:
	test rdx, rdx
	jne 261b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, rdi
	add rbx, 256
	mov rax, QWORD PTR [rbx]
	sub rax, 1
	mov QWORD PTR [rbx], rax
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+64]
	xor ebp, ebp
	xor r14d, r14d
264:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 264b
	mov r15, QWORD PTR [rbx]
	shr r15, 1
	mov r14d, 1
265:
	mov rax, QWORD PTR [rbx+r14*8]
	or r15, rax
	add r14, 1
	cmp r14, r12
	jne 265b
	cmp r15, 1
	sbb rax, rax
	xor rax, -1
	and rax, rbp
	test rax, rax
	je 266f
	mov rdi, QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rdi+272], rax
	mov r12d, 48
	mov QWORD PTR [rdi+48], r12
	xor eax, eax
	mov QWORD PTR [rdi+56], rax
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
	mov rax, rdi
	add rax, 25472
	mov QWORD PTR [rdi+256], rax
	mov rax, rdi
	add rax, 25856
	mov QWORD PTR [rdi+288], rax
	mov eax, 128
	mov QWORD PTR [rdi+328], rax
	mov rax, QWORD PTR [rdi+256]
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+136], rax
	mov rsi, rdi
	mov r12, QWORD PTR [rdi+136]
	add r12, 7
	shr r12, 3
	add rdi, 3456
	mov QWORD PTR [rdi+48], r12
	mov QWORD PTR [rdi+128], rsi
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
	mov r8, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
268:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 268b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+128]
	mov rcx, QWORD PTR [rax+136]
	mov rbx, QWORD PTR [rdi+64]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
269:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 270f
	jmp 271f
270:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
271:
	test rdx, rdx
	jne 269b
	mov rbx, QWORD PTR [rdi+64]
	mov rbx, QWORD PTR [rbx]
	mov rcx, rbx
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	xor r15d, r15d
	sub r15, rcx
	mov QWORD PTR [rdi+56], r15
	mov rdi, QWORD PTR [rdi+128]
	call {vg_dsa_generator_power}
	mov rdi, QWORD PTR [rsp+40]
	add rdi, 28672
	mov r12d, 16
	mov QWORD PTR [rdi+48], r12
	xor eax, eax
	mov QWORD PTR [rdi+56], rax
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
	mov eax, 144
	mov QWORD PTR [rdi+224], rax
	mov rax, QWORD PTR [rsp+40]
	add rax, 25472
	mov QWORD PTR [rdi+128], rax
	mov rax, 128
	mov QWORD PTR [rdi+136], rax
	mov rax, QWORD PTR [rsp+40]
	add rax, 26240
	mov QWORD PTR [rdi+144], rax
	mov rax, 128
	mov QWORD PTR [rdi+152], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, rdi
	add r8, 256
	xor eax, eax
	xor r14d, r14d
272:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 272b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+136]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
273:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 274f
	jmp 275f
274:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
275:
	test rdx, rdx
	jne 273b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, rdi
	add r8, 256
	xor eax, eax
	xor r14d, r14d
276:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 276b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rsi, QWORD PTR [rdi+144]
	mov rcx, QWORD PTR [rdi+152]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
277:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 278f
	jmp 279f
278:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
279:
	test rdx, rdx
	jne 277b
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+64]
	xor ebp, ebp
	xor r14d, r14d
280:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 280b
	mov r15, QWORD PTR [rbx]
	shr r15, 1
	mov r14d, 1
281:
	mov rax, QWORD PTR [rbx+r14*8]
	or r15, rax
	add r14, 1
	cmp r14, r12
	jne 281b
	cmp r15, 1
	sbb rax, rax
	xor rax, -1
	and rax, rbp
	test rax, rax
	je 282f
	mov eax, 1
	mov QWORD PTR [rsp+152], rax
	jmp 283f
282:
	mov eax, 3
	mov QWORD PTR [rsp+152], rax
283:
	jmp 267f
266:
	mov eax, 3
	mov QWORD PTR [rsp+152], rax
267:
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 3
	jmp 255f
254:
	mov eax, 3
	mov QWORD PTR [rsp+152], rax
	mov eax, 1
	test rax, rax
255:
	je 253b
	mov rax, QWORD PTR [rsp+128]
	add rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 1
	je 284f
	mov rax, QWORD PTR [rsp+96]
	cmp rax, 16384
	jb 285f
	jmp 286f
285:
	mov eax, 0
	mov QWORD PTR [rsp+152], rax
286:
284:
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 1
	je 287f
	jmp 288f
287:
	mov rsi, QWORD PTR [rsp+40]
	mov rdi, rsi
	add rsi, 25472
	add rdi, 27008
	mov ecx, 128
	mov edx, 1024
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	or r8, r9
	xor r9d, r9d
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
289:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 289b
	mov rsi, QWORD PTR [rsp+40]
	mov rdi, rsi
	add rsi, 25408
	add rdi, 27136
	mov ecx, 20
	mov edx, 160
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	or r8, r9
	xor r9d, r9d
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
290:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 290b
	mov rsi, QWORD PTR [rsp+40]
	mov rdi, rsi
	add rsi, 26240
	add rdi, 27156
	mov ecx, 128
	mov edx, 1024
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	or r8, r9
	xor r9d, r9d
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
291:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 291b
	mov rdi, QWORD PTR [rsp+40]
	mov r8, rdi
	add rdi, 27008
	add r8, 40960
	mov edx, 128
	mov ecx, 20
	mov esi, 276
	mov r9d, 2048
	call {vg_dsa_generation_check_parameters}
	test rax, rax
	je 292f
	mov eax, 1
	mov QWORD PTR [rsp+152], rax
	jmp 293f
292:
	mov eax, 3
	mov QWORD PTR [rsp+152], rax
293:
288:
250:
28:
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 3
	je 294f
	jmp 295f
294:
	mov rax, QWORD PTR [rsp+312]
	sub rax, 1
	mov QWORD PTR [rsp+312], rax
295:
	jmp 24f
23:
	mov eax, 0
	mov QWORD PTR [rsp+152], rax
24:
	jmp 22f
21:
	mov eax, 2
	mov QWORD PTR [rsp+152], rax
22:
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 3
	je 20b
	mov rax, QWORD PTR [rsp+152]
	test rax, rax
	je 296f
	mov rcx, QWORD PTR [rsp+304]
	xor eax, eax
	mov QWORD PTR [rcx], rax
	mov QWORD PTR [rcx+24], rax
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 1
	je 298f
	mov rax, QWORD PTR [rsp+320]
	mov rcx, QWORD PTR [rsp+296]
	mov QWORD PTR [rcx], rax
	jmp 299f
298:
	mov rax, QWORD PTR [rsp+128]
	mov rcx, QWORD PTR [rsp+296]
	mov QWORD PTR [rcx], rax
299:
	jmp 297f
296:
	mov rcx, QWORD PTR [rsp+120]
	sub rcx, QWORD PTR [rsp+320]
	mov edx, 4194432
	cmp rcx, rdx
	jb 2100f
	mov eax, 2
	mov QWORD PTR [rsp+152], rax
	jmp 2101f
2100:
	mov eax, 32768
	cmp rcx, rax
	jb 2102f
	mov rax, rcx
2102:
	add rax, rax
	cmp rax, rdx
	jb 2103f
	jmp 2104f
2103:
	mov rdx, rax
2104:
2101:
	mov rax, QWORD PTR [rsp+152]
	test rax, rax
	je 2105f
	mov rcx, QWORD PTR [rsp+304]
	xor eax, eax
	mov QWORD PTR [rcx], rax
	mov QWORD PTR [rcx+24], rax
	mov rax, QWORD PTR [rsp+320]
	mov rcx, QWORD PTR [rsp+296]
	mov QWORD PTR [rcx], rax
	jmp 2106f
2105:
	mov rcx, QWORD PTR [rsp+304]
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rcx], rax
	mov QWORD PTR [rcx+24], rdx
	mov rax, QWORD PTR [rsp+320]
	mov rcx, QWORD PTR [rsp+296]
	mov QWORD PTR [rcx], rax
2106:
297:
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 1
	je 2107f
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp+168], rax
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+184], rax
	mov rdi, QWORD PTR [rsp+168]
	mov r10, QWORD PTR [rsp+184]
	xor eax, eax
	xor r8d, r8d
2109:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 2109b
	jmp 2108f
2107:
	mov rsi, QWORD PTR [rsp+40]
	add rsi, 27008
	mov rdi, QWORD PTR [rsp+48]
	mov rcx, QWORD PTR [rsp+56]
	mov rdx, rcx
	shl rdx, 3
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	or r8, r9
	xor r9d, r9d
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
2110:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 2110b
	mov eax, 1
2108:
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 2
	je 2111f
	jmp 2112f
2111:
	mov eax, 3
2112:
	add rsp, 296
	.cfi_def_cfa_offset 88
	add rsp, 32
	.cfi_def_cfa_offset 56
	mov rbx, QWORD PTR [rsp]
	mov rbp, QWORD PTR [rsp+8]
	mov r12, QWORD PTR [rsp+16]
	mov r13, QWORD PTR [rsp+24]
	mov r14, QWORD PTR [rsp+32]
	mov r15, QWORD PTR [rsp+40]
	add rsp, 48
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
