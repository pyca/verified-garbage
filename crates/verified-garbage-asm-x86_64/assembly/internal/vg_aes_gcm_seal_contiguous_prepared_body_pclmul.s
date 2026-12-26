// The functions of `src/internal/vg_aes_gcm_seal_contiguous_prepared_body_pclmul.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_seal_contiguous_prepared_body_pclmul:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 2608
	.cfi_def_cfa_offset 2616
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+2616]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+2624]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+2632]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+2640]
	mov QWORD PTR [rsp+32], rax
	mov rax, rsp
	add rax, 48
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+40]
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
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [r15+200], rax
	mov rax, QWORD PTR [rsp+24]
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
	mov rax, QWORD PTR [r15+208]
	sub rax, 16
	ror rax, 4
	cmp rax, 7
	jb 28f
	mov rax, QWORD PTR [r15+208]
	mov QWORD PTR [r15+192], rax
	shr rax, 4
	test rax, rax
	je 210f
	mov rdi, r13
	mov rsi, QWORD PTR [r15+176]
	mov rdx, r14
	add rdx, 48
	mov rcx, QWORD PTR [rsp+8]
	mov r8, rax
	mov r11, QWORD PTR [r15+200]
	mov r9, r15
	add r9, 448
	call {vg_aes_ctr32_to}
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov rdx, QWORD PTR [r15+200]
	mov rcx, QWORD PTR [r15+208]
	shr rcx, 4
	mov r8, r15
	add r8, 448
	call {vg_ghash_pclmul}
	mov rax, QWORD PTR [r15+208]
	mov rcx, rax
	and rcx, 15
	mov QWORD PTR [r15+208], rcx
	sub rax, rcx
	add rax, QWORD PTR [r15+200]
	mov QWORD PTR [r15+200], rax
210:
	mov rax, QWORD PTR [r15+208]
	test rax, rax
	je 211f
	mov r12, QWORD PTR [r15+200]
	mov rbx, QWORD PTR [r15+208]
	mov r8, QWORD PTR [rsp+8]
	add r8, QWORD PTR [r15+192]
	sub r8, QWORD PTR [r15+208]
	mov QWORD PTR [r15+216], r8
	movdqu xmm0, XMMWORD PTR [r14]
	movdqu XMMWORD PTR [r15+256], xmm0
	movdqu xmm0, XMMWORD PTR [r14+48]
	movdqu XMMWORD PTR [r15+272], xmm0
	mov rdi, r13
	mov rsi, QWORD PTR [r15+176]
	mov rdx, r15
	add rdx, 256
	mov ecx, 2
	mov r8, r15
	add r8, 512
	call {vg_aes_encrypt_blocks}
	mov r8, QWORD PTR [r15+216]
	test rbx, rbx
	je 213f
	mov rdi, r12
	mov rcx, rbx
	mov rsi, r15
	add rsi, 272
	xor r10d, r10d
214:
	movzx eax, BYTE PTR [r8+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 214b
213:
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
	je 215f
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov r8, r15
	add r8, 512
	call {vg_ghash_pclmul}
215:
	mov rcx, rbx
	test rcx, rcx
	je 216f
	xor eax, eax
	mov QWORD PTR [r15+96], rax
	mov QWORD PTR [r15+104], rax
	mov rdi, r15
	add rdi, 96
	mov rsi, r12
	xor r10d, r10d
217:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 217b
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
216:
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
	movdqu xmm0, XMMWORD PTR [r15+256]
	movdqu xmm1, XMMWORD PTR [r14+16]
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [r15], xmm0
	jmp 212f
211:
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
	movdqu xmm0, XMMWORD PTR [r14]
	movdqu XMMWORD PTR [r15+256], xmm0
	mov rdi, r13
	mov rsi, QWORD PTR [r15+176]
	mov rdx, r15
	add rdx, 256
	mov ecx, 1
	mov r8, r15
	add r8, 512
	call {vg_aes_encrypt_blocks}
	movdqu xmm0, XMMWORD PTR [r15+256]
	movdqu xmm1, XMMWORD PTR [r14+16]
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [r15], xmm0
212:
	jmp 29f
28:
	movdqu xmm0, XMMWORD PTR [r14]
	movdqu XMMWORD PTR [r15+256], xmm0
	mov r11d, DWORD PTR [r14+12]
	bswap r11d
	xor r10d, r10d
	mov rbx, QWORD PTR [r15+208]
	mov QWORD PTR [r15+192], rbx
218:
	movdqu XMMWORD PTR [r15+r10*1+272], xmm0
	add r11d, 1
	mov eax, r11d
	bswap eax
	mov DWORD PTR [r15+r10*1+284], eax
	add r10, 16
	cmp r10, rbx
	jne 218b
	mov rdi, r13
	mov rsi, QWORD PTR [r15+176]
	mov rdx, r15
	add rdx, 256
	mov rcx, rbx
	shr rcx, 4
	add rcx, 1
	mov r8, r15
	add r8, 512
	call {vg_aes_encrypt_blocks}
	mov rdi, QWORD PTR [rsp+8]
	mov rsi, QWORD PTR [r15+200]
	xor r10d, r10d
219:
	movdqu xmm0, XMMWORD PTR [rdi+r10*1]
	movdqu xmm1, XMMWORD PTR [r15+r10*1+272]
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [rsi+r10*1], xmm0
	add r10, 16
	cmp r10, rbx
	jne 219b
	mov rdi, r13
	add rdi, 240
	mov rsi, r14
	add rsi, 16
	mov rdx, QWORD PTR [r15+200]
	mov rcx, QWORD PTR [r15+208]
	shr rcx, 4
	mov r8, r15
	add r8, 448
	call {vg_ghash_pclmul}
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
	movdqu xmm0, XMMWORD PTR [r15+256]
	movdqu xmm1, XMMWORD PTR [r14+16]
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [r15], xmm0
29:
	mov rdi, QWORD PTR [rsp+32]
	mov rax, QWORD PTR [r15]
	mov rdx, QWORD PTR [r15+8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], rdx
	mov rbx, QWORD PTR [r15+128]
	mov r12, QWORD PTR [r15+144]
	mov r13, QWORD PTR [r15+152]
	mov r14, QWORD PTR [r15+160]
	mov r15, QWORD PTR [r15+168]
	add rsp, 2608
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
