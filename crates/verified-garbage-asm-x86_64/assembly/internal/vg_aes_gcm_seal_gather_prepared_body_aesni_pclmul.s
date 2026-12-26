// The functions of `src/internal/vg_aes_gcm_seal_gather_prepared_body_aesni_pclmul.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_seal_gather_prepared_body_aesni_pclmul:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 2616
	.cfi_def_cfa_offset 2624
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+2624]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+2632]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+2640]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+2648]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+2656]
	mov QWORD PTR [rsp+40], rax
	mov rax, rsp
	add rax, 56
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rax+128], rbx
	mov QWORD PTR [rax+144], r12
	mov QWORD PTR [rax+152], r13
	mov QWORD PTR [rax+160], r14
	mov QWORD PTR [rax+168], r15
	mov r15, rax
	mov r14, r15
	add r14, 16
	mov r13, rdi
	mov QWORD PTR [r15+176], rsi
	mov QWORD PTR [r15+232], r8
	mov QWORD PTR [r15+184], r9
	mov rax, QWORD PTR [rsp+24]
	mov QWORD PTR [r15+200], rax
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [r15+208], rax
	mov r12, rdx
	mov rbx, rcx
	cmp rbx, 12
	je 20f
	xor eax, eax
	mov QWORD PTR [r14], rax
	mov QWORD PTR [r14+8], rax
	mov QWORD PTR [r15+216], rbx
	xor r8d, r8d
	mov rdx, r12
	mov rcx, rbx
	shr rcx, 4
	mov rax, rbx
	and rbx, 15
	sub rax, rbx
	add r12, rax
	test rcx, rcx
	je 22f
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 0
	mov r8, r15
	add r8, 512
	call {vg_ghash_pclmul}
22:
	mov rcx, rbx
	test rcx, rcx
	je 23f
	xor eax, eax
	mov QWORD PTR [r15+96], rax
	mov QWORD PTR [r15+104], rax
	mov rdi, r15
	add rdi, 96
	mov rsi, r12
	xor r10d, r10d
24:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 24b
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 0
	mov rdx, r15
	add rdx, 96
	mov ecx, 1
	mov r8, r15
	add r8, 512
	call {vg_ghash_pclmul}
23:
	xor r8d, r8d
	mov rbx, QWORD PTR [r15+216]
	mov rax, r8
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [r15+96], rax
	mov rax, rbx
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [r15+104], rax
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 0
	mov rdx, r15
	add rdx, 96
	mov ecx, 1
	mov r8, r15
	add r8, 512
	call {vg_ghash_pclmul}
	jmp 21f
20:
	mov eax, DWORD PTR [r12]
	mov ecx, DWORD PTR [r12+4]
	mov edx, DWORD PTR [r12+8]
	mov esi, 16777216
	mov DWORD PTR [r14], eax
	mov DWORD PTR [r14+4], ecx
	mov DWORD PTR [r14+8], edx
	mov DWORD PTR [r14+12], esi
21:
	mov eax, DWORD PTR [r14]
	mov ecx, DWORD PTR [r14+4]
	mov edx, DWORD PTR [r14+8]
	mov esi, DWORD PTR [r14+12]
	bswap esi
	add esi, 1
	bswap esi
	mov DWORD PTR [r14+48], eax
	mov DWORD PTR [r14+52], ecx
	mov DWORD PTR [r14+56], edx
	mov DWORD PTR [r14+60], esi
	xor eax, eax
	mov QWORD PTR [r14+16], rax
	mov QWORD PTR [r14+24], rax
	mov r12, QWORD PTR [r15+232]
	mov rbx, QWORD PTR [r15+184]
	xor r8d, r8d
	mov rdx, r12
	mov rcx, rbx
	shr rcx, 4
	mov rax, rbx
	and rbx, 15
	sub rax, rbx
	add r12, rax
	test rcx, rcx
	je 25f
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov r8, r15
	add r8, 512
	call {vg_ghash_pclmul}
25:
	mov rcx, rbx
	test rcx, rcx
	je 26f
	xor eax, eax
	mov QWORD PTR [r15+96], rax
	mov QWORD PTR [r15+104], rax
	mov rdi, r15
	add rdi, 96
	mov rsi, r12
	xor r10d, r10d
27:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 27b
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov rdx, r15
	add rdx, 96
	mov ecx, 1
	mov r8, r15
	add r8, 512
	call {vg_ghash_pclmul}
26:
	mov rax, QWORD PTR [rsp+8]
	mov QWORD PTR [r15+256], rax
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [r15+224], rax
	mov rax, QWORD PTR [rsp+24]
	mov QWORD PTR [r15+200], rax
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [r15+192], rax
	mov QWORD PTR [r15+208], rax
	xor eax, eax
	mov QWORD PTR [r15+240], rax
	mov QWORD PTR [r15+264], rax
	mov rax, QWORD PTR [r15+224]
	test rax, rax
	je 28f
29:
	mov r10, QWORD PTR [r15+256]
	mov r8, QWORD PTR [r10]
	mov rbx, QWORD PTR [r10+8]
	add r10, 16
	mov QWORD PTR [r15+256], r10
	mov rax, QWORD PTR [r15+264]
	add r8, rax
	sub rbx, rax
	xor eax, eax
	mov QWORD PTR [r15+264], rax
	mov rax, QWORD PTR [r15+240]
	mov r12, QWORD PTR [r15+200]
	add r12, rax
	mov rsi, rax
	and rsi, 15
	add rax, rbx
	mov QWORD PTR [r15+240], rax
	test rbx, rbx
	je 210f
	test rsi, rsi
	je 211f
	mov ecx, 16
	sub rcx, rsi
	cmp rbx, rcx
	cmovb rcx, rbx
	add rsi, r14
	add rsi, 64
	mov rdi, r12
	xor r10d, r10d
212:
	movzx eax, BYTE PTR [r8+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 212b
	add r8, rcx
	add r12, rcx
	sub rbx, rcx
211:
	mov rax, rbx
	shr rax, 4
	test rax, rax
	je 213f
	mov rdi, r13
	mov rsi, QWORD PTR [r15+176]
	mov rdx, r14
	add rdx, 48
	mov r9, r15
	add r9, 512
	mov rcx, r8
	mov r11, r12
	mov rax, rbx
	and rbx, 15
	sub rax, rbx
	add r8, rax
	mov QWORD PTR [r15+232], r8
	add r12, rax
	mov r8, rax
	shr r8, 4
	call {vg_aes_ctr32_to_aesni}
	jmp 214f
213:
	mov QWORD PTR [r15+232], r8
214:
	test rbx, rbx
	je 215f
	xor eax, eax
	mov QWORD PTR [r14+64], rax
	mov QWORD PTR [r14+72], rax
	mov rdi, r13
	mov rsi, QWORD PTR [r15+176]
	mov rdx, r14
	add rdx, 48
	mov rcx, r14
	add rcx, 64
	mov r8d, 1
	mov r9, r15
	add r9, 512
	call {vg_aes_ctr32_aesni}
	mov r8, QWORD PTR [r15+232]
	mov rdi, r12
	mov rsi, r14
	add rsi, 64
	mov rcx, rbx
	xor r10d, r10d
216:
	movzx eax, BYTE PTR [r8+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 216b
215:
210:
	mov r10, QWORD PTR [r15+224]
	sub r10, 1
	mov QWORD PTR [r15+224], r10
	jne 29b
28:
	mov r12, QWORD PTR [r15+200]
	mov rbx, QWORD PTR [r15+208]
	xor r8d, r8d
	mov rdx, r12
	mov rcx, rbx
	shr rcx, 4
	mov rax, rbx
	and rbx, 15
	sub rax, rbx
	add r12, rax
	test rcx, rcx
	je 217f
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov r8, r15
	add r8, 512
	call {vg_ghash_pclmul}
217:
	mov rcx, rbx
	test rcx, rcx
	je 218f
	xor eax, eax
	mov QWORD PTR [r15+96], rax
	mov QWORD PTR [r15+104], rax
	mov rdi, r15
	add rdi, 96
	mov rsi, r12
	xor r10d, r10d
219:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 219b
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov rdx, r15
	add rdx, 96
	mov ecx, 1
	mov r8, r15
	add r8, 512
	call {vg_ghash_pclmul}
218:
	mov r8, QWORD PTR [r15+184]
	mov rbx, QWORD PTR [r15+192]
	mov rax, r8
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [r15+96], rax
	mov rax, rbx
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [r15+104], rax
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov rdx, r15
	add rdx, 96
	mov ecx, 1
	mov r8, r15
	add r8, 512
	call {vg_ghash_pclmul}
	mov rax, QWORD PTR [r14+16]
	mov QWORD PTR [r15], rax
	mov rax, QWORD PTR [r14+24]
	mov QWORD PTR [r15+8], rax
	mov rdi, r13
	mov rsi, QWORD PTR [r15+176]
	mov rdx, r14
	mov rcx, r15
	add rcx, 0
	mov r8d, 1
	mov r9, r15
	add r9, 512
	call {vg_aes_ctr32_aesni}
	mov rdi, QWORD PTR [rsp+40]
	mov rax, QWORD PTR [r15]
	mov rdx, QWORD PTR [r15+8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], rdx
	mov rbx, QWORD PTR [r15+128]
	mov r12, QWORD PTR [r15+144]
	mov r13, QWORD PTR [r15+152]
	mov r14, QWORD PTR [r15+160]
	mov r15, QWORD PTR [r15+168]
	add rsp, 2616
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
