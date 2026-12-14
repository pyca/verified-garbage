// The functions of `src/internal/vg_dsa_parameter_search_3072.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_parameter_search_3072:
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
	mov eax, 384
	mov QWORD PTR [rsp+136], rax
	mov eax, 32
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
	cmp rcx, 32
	jb 23f
	mov rcx, QWORD PTR [rsp+104]
	add rcx, rax
	mov QWORD PTR [rsp+8], rcx
	add rax, 32
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+40]
	add rax, 25408
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+8]
	mov QWORD PTR [rsp+216], rax
	mov eax, 32
	mov QWORD PTR [rsp+224], rax
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha256_init_core}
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
	mov r9d, 256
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
	mov edx, 32
210:
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	add rax, rcx
	mov BYTE PTR [rdi+rdx*1-1], al
	shr rax, 8
	sub rdx, 1
	jne 210b
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha256_init_core}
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
	add rdi, 352
	mov ecx, 32
	mov edx, 256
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
	add rax, 1
	mov edx, 32
212:
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	add rax, rcx
	mov BYTE PTR [rdi+rdx*1-1], al
	shr rax, 8
	sub rdx, 1
	jne 212b
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha256_init_core}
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
	add rdi, 320
	mov ecx, 32
	mov edx, 256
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
	add rax, 2
	mov edx, 32
214:
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	add rax, rcx
	mov BYTE PTR [rdi+rdx*1-1], al
	shr rax, 8
	sub rdx, 1
	jne 214b
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha256_init_core}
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
	add rdi, 288
	mov ecx, 32
	mov edx, 256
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
	add rax, 3
	mov edx, 32
216:
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	add rax, rcx
	mov BYTE PTR [rdi+rdx*1-1], al
	shr rax, 8
	sub rdx, 1
	jne 216b
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha256_init_core}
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
	add rdi, 256
	mov ecx, 32
	mov edx, 256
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
217:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 217b
	mov rsi, QWORD PTR [rsp+8]
	mov rdi, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsp+16]
	add rax, 4
	mov edx, 32
218:
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	add rax, rcx
	mov BYTE PTR [rdi+rdx*1-1], al
	shr rax, 8
	sub rdx, 1
	jne 218b
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha256_init_core}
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
	add rdi, 224
	mov ecx, 32
	mov edx, 256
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
219:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 219b
	mov rsi, QWORD PTR [rsp+8]
	mov rdi, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsp+16]
	add rax, 5
	mov edx, 32
220:
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	add rax, rcx
	mov BYTE PTR [rdi+rdx*1-1], al
	shr rax, 8
	sub rdx, 1
	jne 220b
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha256_init_core}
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
	add rdi, 192
	mov ecx, 32
	mov edx, 256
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
221:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 221b
	mov rsi, QWORD PTR [rsp+8]
	mov rdi, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsp+16]
	add rax, 6
	mov edx, 32
222:
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	add rax, rcx
	mov BYTE PTR [rdi+rdx*1-1], al
	shr rax, 8
	sub rdx, 1
	jne 222b
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha256_init_core}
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
	add rdi, 160
	mov ecx, 32
	mov edx, 256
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
223:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 223b
	mov rsi, QWORD PTR [rsp+8]
	mov rdi, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsp+16]
	add rax, 7
	mov edx, 32
224:
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	add rax, rcx
	mov BYTE PTR [rdi+rdx*1-1], al
	shr rax, 8
	sub rdx, 1
	jne 224b
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha256_init_core}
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
	add rdi, 128
	mov ecx, 32
	mov edx, 256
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
225:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 225b
	mov rsi, QWORD PTR [rsp+8]
	mov rdi, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsp+16]
	add rax, 8
	mov edx, 32
226:
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	add rax, rcx
	mov BYTE PTR [rdi+rdx*1-1], al
	shr rax, 8
	sub rdx, 1
	jne 226b
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha256_init_core}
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
	add rdi, 96
	mov ecx, 32
	mov edx, 256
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
227:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 227b
	mov rsi, QWORD PTR [rsp+8]
	mov rdi, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsp+16]
	add rax, 9
	mov edx, 32
228:
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	add rax, rcx
	mov BYTE PTR [rdi+rdx*1-1], al
	shr rax, 8
	sub rdx, 1
	jne 228b
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha256_init_core}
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
	add rdi, 64
	mov ecx, 32
	mov edx, 256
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
229:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 229b
	mov rsi, QWORD PTR [rsp+8]
	mov rdi, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsp+16]
	add rax, 10
	mov edx, 32
230:
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	add rax, rcx
	mov BYTE PTR [rdi+rdx*1-1], al
	shr rax, 8
	sub rdx, 1
	jne 230b
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha256_init_core}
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
	add rdi, 32
	mov ecx, 32
	mov edx, 256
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
231:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 231b
	mov rsi, QWORD PTR [rsp+8]
	mov rdi, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsp+16]
	add rax, 11
	mov edx, 32
232:
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	add rax, rcx
	mov BYTE PTR [rdi+rdx*1-1], al
	shr rax, 8
	sub rdx, 1
	jne 232b
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	call {vg_sha256_init_core}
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
	mov ecx, 32
	mov edx, 256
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
233:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 233b
	mov rsi, QWORD PTR [rsp+32]
	add rsi, 0
	mov rdi, QWORD PTR [rsp]
	mov ecx, 384
	mov edx, 3072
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
234:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 234b
	movzx eax, BYTE PTR [r11-1]
	or rax, 1
	mov BYTE PTR [r11-1], al
	mov rdi, QWORD PTR [rsp+40]
	add rdi, 28672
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
	mov eax, 400
	mov QWORD PTR [rdi+224], rax
	mov rax, QWORD PTR [rsp+40]
	add rax, 25024
	mov QWORD PTR [rdi+128], rax
	mov rax, 384
	mov QWORD PTR [rdi+136], rax
	mov rax, QWORD PTR [rsp+40]
	add rax, 25408
	mov QWORD PTR [rdi+144], rax
	mov rax, 32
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
235:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 235b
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
236:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 237f
	jmp 238f
237:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
238:
	test rdx, rdx
	jne 236b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, r8
	add r8, rdi
	add r8, 256
	xor eax, eax
	xor r14d, r14d
239:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 239b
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
240:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 241f
	jmp 242f
241:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
242:
	test rdx, rdx
	jne 240b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	xor ebp, ebp
	mov rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	xor r14d, r14d
243:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [rbx+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 243b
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
244:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 244b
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
245:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 245b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
246:
	xor ebp, ebp
	mov rbx, rdi
	add rbx, 256
	xor r14d, r14d
247:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [rbx+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 247b
	mov rbx, r9
	add rbx, rdi
	add rbx, 256
	add r12, 1
	xor r14d, r14d
248:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [rbx+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 248b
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
249:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 249b
	mov rax, QWORD PTR [r8+r12*8]
	add rbp, rbp
	sbb rax, 0
	mov QWORD PTR [rsi+r12*8], rax
	sbb rbp, rbp
	add r12, 1
	xor r14d, r14d
250:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 250b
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
	jne 246b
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
251:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 251b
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
252:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [rbx+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 252b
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
253:
	mov rbp, rdx
	and rbp, 7
	je 254f
	jmp 255f
254:
	mov rbp, rdx
	shr rbp, 3
	mov rax, QWORD PTR [rbx+rbp*8]
	and rax, r15
255:
	sub r14, 1
	mov BYTE PTR [r14], al
	shr rax, 8
	add rdx, 1
	cmp rdx, rcx
	jne 253b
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
256:
	mov rbp, rdx
	and rbp, 7
	je 257f
	jmp 258f
257:
	mov rbp, rdx
	shr rbp, 3
	mov rax, QWORD PTR [rbx+rbp*8]
	and rax, r15
258:
	sub r14, 1
	mov BYTE PTR [r14], al
	shr rax, 8
	add rdx, 1
	cmp rdx, rcx
	jne 256b
	mov rsi, QWORD PTR [rdi+160]
	movzx eax, BYTE PTR [rsi]
	cmp rax, 128
	jb 259f
	mov rdi, QWORD PTR [rsp+40]
	mov esi, 5120
	mov rdx, QWORD PTR [rsp+104]
	add rdx, QWORD PTR [rsp+128]
	mov rcx, QWORD PTR [rsp+120]
	sub rcx, QWORD PTR [rsp+128]
	mov r8, rsp
	add r8, 152
	mov r9d, 3072
	mov rax, QWORD PTR [rsp+248]
	call rax
	mov eax, eax
	test rax, rax
	je 261f
	mov rcx, QWORD PTR [rsp+152]
	add rcx, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+128], rcx
261:
	mov rcx, rax
	shr rcx, 1
	add rax, rcx
	mov QWORD PTR [rsp+152], rax
	jmp 260f
259:
	mov eax, 3
	mov QWORD PTR [rsp+152], rax
260:
	mov rdi, QWORD PTR [rsp+40]
	add rdi, 27840
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rdi+16], rax
	mov rax, QWORD PTR [rdi+16]
	cmp rax, 3
	je 262f
	jmp 263f
262:
	mov rax, QWORD PTR [rdi]
	add rax, 1
	mov QWORD PTR [rdi], rax
	mov rcx, QWORD PTR [rdi+8]
	add rcx, 12
	mov QWORD PTR [rdi+8], rcx
	cmp rax, 12288
	jb 264f
	mov eax, 2
	mov QWORD PTR [rdi+16], rax
	jmp 265f
264:
	mov eax, 3
	mov QWORD PTR [rdi+16], rax
265:
263:
	mov rax, QWORD PTR [rdi+16]
	cmp rax, 3
	je 29b
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 1
	je 266f
	jmp 267f
266:
	mov rax, QWORD PTR [rsp+104]
	add rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+88], rax
	mov rcx, QWORD PTR [rsp+120]
	sub rcx, QWORD PTR [rsp+128]
	cmp rcx, 49152
	jb 268f
	mov eax, 49152
	mov QWORD PTR [rsp+96], rax
	jmp 269f
268:
	mov QWORD PTR [rsp+96], rcx
269:
	xor eax, eax
	mov QWORD PTR [rsp+160], rax
270:
	mov rcx, QWORD PTR [rsp+96]
	mov rax, QWORD PTR [rsp+160]
	sub rcx, rax
	cmp rcx, 384
	jb 271f
	mov rax, QWORD PTR [rsp+88]
	mov rcx, QWORD PTR [rsp+160]
	add rax, rcx
	add rcx, 384
	mov QWORD PTR [rsp+168], rax
	mov QWORD PTR [rsp+160], rcx
	mov rdi, QWORD PTR [rsp+40]
	add rdi, 28672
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
	mov eax, 400
	mov QWORD PTR [rdi+224], rax
	mov rax, QWORD PTR [rsp+40]
	add rax, 25472
	mov QWORD PTR [rdi+128], rax
	mov rax, 384
	mov QWORD PTR [rdi+136], rax
	mov rax, QWORD PTR [rsp+168]
	add rax, 0
	mov QWORD PTR [rdi+144], rax
	mov rax, 384
	mov QWORD PTR [rdi+152], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, rdi
	add r8, 256
	xor eax, eax
	xor r14d, r14d
273:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 273b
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
274:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 275f
	jmp 276f
275:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
276:
	test rdx, rdx
	jne 274b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, rdi
	add r8, 256
	xor eax, eax
	xor r14d, r14d
277:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 277b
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
278:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 279f
	jmp 280f
279:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
280:
	test rdx, rdx
	jne 278b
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
281:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 281b
	mov r15, QWORD PTR [rbx]
	shr r15, 1
	mov r14d, 1
282:
	mov rax, QWORD PTR [rbx+r14*8]
	or r15, rax
	add r14, 1
	cmp r14, r12
	jne 282b
	cmp r15, 1
	sbb rax, rax
	xor rax, -1
	and rax, rbp
	test rax, rax
	je 283f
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
	mov eax, 384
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
285:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 285b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+128]
	mov rcx, QWORD PTR [rax+136]
	mov rbx, QWORD PTR [rdi+64]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
286:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 287f
	jmp 288f
287:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
288:
	test rdx, rdx
	jne 286b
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
	mov eax, 400
	mov QWORD PTR [rdi+224], rax
	mov rax, QWORD PTR [rsp+40]
	add rax, 25472
	mov QWORD PTR [rdi+128], rax
	mov rax, 384
	mov QWORD PTR [rdi+136], rax
	mov rax, QWORD PTR [rsp+40]
	add rax, 26240
	mov QWORD PTR [rdi+144], rax
	mov rax, 384
	mov QWORD PTR [rdi+152], rax
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, rdi
	add r8, 256
	xor eax, eax
	xor r14d, r14d
289:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 289b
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
290:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 291f
	jmp 292f
291:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
292:
	test rdx, rdx
	jne 290b
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov r8, r9
	add r8, rdi
	add r8, 256
	xor eax, eax
	xor r14d, r14d
293:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 293b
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
294:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 295f
	jmp 296f
295:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
296:
	test rdx, rdx
	jne 294b
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+64]
	xor ebp, ebp
	xor r14d, r14d
297:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 297b
	mov r15, QWORD PTR [rbx]
	shr r15, 1
	mov r14d, 1
298:
	mov rax, QWORD PTR [rbx+r14*8]
	or r15, rax
	add r14, 1
	cmp r14, r12
	jne 298b
	cmp r15, 1
	sbb rax, rax
	xor rax, -1
	and rax, rbp
	test rax, rax
	je 299f
	mov eax, 1
	mov QWORD PTR [rsp+152], rax
	jmp 2100f
299:
	mov eax, 3
	mov QWORD PTR [rsp+152], rax
2100:
	jmp 284f
283:
	mov eax, 3
	mov QWORD PTR [rsp+152], rax
284:
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 3
	jmp 272f
271:
	mov eax, 3
	mov QWORD PTR [rsp+152], rax
	mov eax, 1
	test rax, rax
272:
	je 270b
	mov rax, QWORD PTR [rsp+128]
	add rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 1
	je 2101f
	mov rax, QWORD PTR [rsp+96]
	cmp rax, 49152
	jb 2102f
	jmp 2103f
2102:
	mov eax, 0
	mov QWORD PTR [rsp+152], rax
2103:
2101:
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 1
	je 2104f
	jmp 2105f
2104:
	mov rsi, QWORD PTR [rsp+40]
	mov rdi, rsi
	add rsi, 25472
	add rdi, 27008
	mov ecx, 384
	mov edx, 3072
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
2106:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 2106b
	mov rsi, QWORD PTR [rsp+40]
	mov rdi, rsi
	add rsi, 25408
	add rdi, 27392
	mov ecx, 32
	mov edx, 256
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
2107:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 2107b
	mov rsi, QWORD PTR [rsp+40]
	mov rdi, rsi
	add rsi, 26240
	add rdi, 27424
	mov ecx, 384
	mov edx, 3072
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
2108:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 2108b
	mov rdi, QWORD PTR [rsp+40]
	mov r8, rdi
	add rdi, 27008
	add r8, 40960
	mov edx, 384
	mov ecx, 32
	mov esi, 800
	mov r9d, 6144
	call {vg_dsa_generation_check_parameters}
	test rax, rax
	je 2109f
	mov eax, 1
	mov QWORD PTR [rsp+152], rax
	jmp 2110f
2109:
	mov eax, 3
	mov QWORD PTR [rsp+152], rax
2110:
2105:
267:
28:
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 3
	je 2111f
	jmp 2112f
2111:
	mov rax, QWORD PTR [rsp+312]
	sub rax, 1
	mov QWORD PTR [rsp+312], rax
2112:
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
	je 2113f
	mov rcx, QWORD PTR [rsp+304]
	xor eax, eax
	mov QWORD PTR [rcx], rax
	mov QWORD PTR [rcx+24], rax
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 1
	je 2115f
	mov rax, QWORD PTR [rsp+320]
	mov rcx, QWORD PTR [rsp+296]
	mov QWORD PTR [rcx], rax
	jmp 2116f
2115:
	mov rax, QWORD PTR [rsp+128]
	mov rcx, QWORD PTR [rsp+296]
	mov QWORD PTR [rcx], rax
2116:
	jmp 2114f
2113:
	mov rcx, QWORD PTR [rsp+120]
	sub rcx, QWORD PTR [rsp+320]
	mov edx, 12583296
	cmp rcx, rdx
	jb 2117f
	mov eax, 2
	mov QWORD PTR [rsp+152], rax
	jmp 2118f
2117:
	mov eax, 98304
	cmp rcx, rax
	jb 2119f
	mov rax, rcx
2119:
	add rax, rax
	cmp rax, rdx
	jb 2120f
	jmp 2121f
2120:
	mov rdx, rax
2121:
2118:
	mov rax, QWORD PTR [rsp+152]
	test rax, rax
	je 2122f
	mov rcx, QWORD PTR [rsp+304]
	xor eax, eax
	mov QWORD PTR [rcx], rax
	mov QWORD PTR [rcx+24], rax
	mov rax, QWORD PTR [rsp+320]
	mov rcx, QWORD PTR [rsp+296]
	mov QWORD PTR [rcx], rax
	jmp 2123f
2122:
	mov rcx, QWORD PTR [rsp+304]
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rcx], rax
	mov QWORD PTR [rcx+24], rdx
	mov rax, QWORD PTR [rsp+320]
	mov rcx, QWORD PTR [rsp+296]
	mov QWORD PTR [rcx], rax
2123:
2114:
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 1
	je 2124f
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp+168], rax
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+184], rax
	mov rdi, QWORD PTR [rsp+168]
	mov r10, QWORD PTR [rsp+184]
	xor eax, eax
	xor r8d, r8d
2126:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 2126b
	jmp 2125f
2124:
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
2127:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 2127b
	mov eax, 1
2125:
	mov rax, QWORD PTR [rsp+152]
	cmp rax, 2
	je 2128f
	jmp 2129f
2128:
	mov eax, 3
2129:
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
