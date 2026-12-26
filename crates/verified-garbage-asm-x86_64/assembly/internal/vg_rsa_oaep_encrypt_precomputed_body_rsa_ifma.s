// The functions of `src/internal/vg_rsa_oaep_encrypt_precomputed_body_rsa_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_oaep_encrypt_precomputed_body_rsa_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 296
	.cfi_def_cfa_offset 304
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp+168], rdi
	mov QWORD PTR [rsp+176], rdx
	mov QWORD PTR [rsp+184], rcx
	mov QWORD PTR [rsp+192], r8
	mov QWORD PTR [rsp+200], r9
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+216], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+224], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+232], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+240], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+248], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+208], rax
	mov r11, QWORD PTR [rsp+384]
	mov QWORD PTR [rsp+280], r11
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+48]
	mov QWORD PTR [rsp+104], r11
	mov rcx, QWORD PTR [rsp+104]
	add rcx, rcx
	add rcx, 2
	mov rax, QWORD PTR [rsp+184]
	cmp rax, rcx
	jb 20f
	mov rcx, QWORD PTR [rsp+104]
	add rcx, rcx
	add rcx, 2
	sub rax, rcx
	cmp rax, QWORD PTR [rsp+240]
	jb 22f
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 0
	xor eax, eax
	xor r8d, r8d
24:
	mov QWORD PTR [rcx+r8*1], rax
	add r8, 8
	cmp r8, 1024
	jne 24b
	mov rsi, QWORD PTR [rsp+248]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 0
	mov r10, QWORD PTR [rsp+104]
	xor r8d, r8d
25:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rcx+r8*1+1], al
	add r8, 1
	cmp r8, r10
	jne 25b
	mov r11, QWORD PTR [rsp+384]
	mov QWORD PTR [rsp+280], r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+216]
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rsi, QWORD PTR [rsp+112]
	add rsi, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	mov r10, QWORD PTR [rsp+104]
	add rcx, r10
	xor r8d, r8d
26:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rcx+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 26b
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 0
	mov rax, QWORD PTR [rsp+184]
	add rdi, rax
	mov rax, QWORD PTR [rsp+240]
	sub rdi, rax
	sub rdi, 1
	mov eax, 1
	mov BYTE PTR [rdi], al
	mov rsi, QWORD PTR [rsp+232]
	mov r10, QWORD PTR [rsp+240]
	xor r8d, r8d
	test r10, r10
	je 27f
28:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1+1], al
	add r8, 1
	cmp r8, r10
	jne 28b
27:
	mov rax, QWORD PTR [rsp+112]
	add rax, 1
	mov r9, QWORD PTR [rsp+104]
	add rax, r9
	mov rdx, QWORD PTR [rsp+184]
	sub rdx, r9
	sub rdx, 1
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	mov QWORD PTR [rsp+136], rax
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+128], r9
	mov rax, QWORD PTR [rsp+392]
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+280]
	mov rax, QWORD PTR [rax+48]
	mov QWORD PTR [rsp+288], rax
	xor eax, eax
	mov QWORD PTR [rsp+152], rax
	mov QWORD PTR [rsp+160], rax
29:
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+128]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3456
	mov rax, QWORD PTR [rsp+152]
	mov BYTE PTR [rdx+3], al
	shr rax, 8
	mov BYTE PTR [rdx+2], al
	shr rax, 8
	mov BYTE PTR [rdx+1], al
	shr rax, 8
	mov BYTE PTR [rdx], al
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	mov ecx, 4
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	add rsi, 4
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3328
	mov rdx, QWORD PTR [rsp+160]
	mov rdi, QWORD PTR [rsp+136]
	add rdi, rdx
	mov rax, QWORD PTR [rsp+144]
	sub rax, rdx
	mov r10, QWORD PTR [rsp+288]
	cmp rax, r10
	jb 210f
	jmp 211f
210:
	mov r10, rax
211:
	xor r8d, r8d
212:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edx, BYTE PTR [rdi+r8*1]
	xor rdx, rax
	mov BYTE PTR [rdi+r8*1], dl
	add r8, 1
	cmp r8, r10
	jne 212b
	mov rax, QWORD PTR [rsp+152]
	add rax, 1
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+160]
	add rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+160], rax
	cmp rax, QWORD PTR [rsp+144]
	jb 29b
	mov rax, QWORD PTR [rsp+112]
	add rax, 1
	mov rdx, QWORD PTR [rsp+104]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1
	add rcx, rdx
	mov r9, QWORD PTR [rsp+184]
	sub r9, rdx
	sub r9, 1
	mov QWORD PTR [rsp+136], rax
	mov QWORD PTR [rsp+144], rdx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+128], r9
	mov rax, QWORD PTR [rsp+392]
	mov QWORD PTR [rsp+280], rax
	mov rax, QWORD PTR [rsp+280]
	mov rax, QWORD PTR [rax+48]
	mov QWORD PTR [rsp+288], rax
	xor eax, eax
	mov QWORD PTR [rsp+152], rax
	mov QWORD PTR [rsp+160], rax
213:
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	xor esi, esi
	mov rdx, QWORD PTR [rsp+120]
	mov rcx, QWORD PTR [rsp+128]
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3456
	mov rax, QWORD PTR [rsp+152]
	mov BYTE PTR [rdx+3], al
	shr rax, 8
	mov BYTE PTR [rdx+2], al
	shr rax, 8
	mov BYTE PTR [rdx+1], al
	shr rax, 8
	mov BYTE PTR [rdx], al
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	mov ecx, 4
	mov r8, QWORD PTR [rsp+112]
	add r8, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+112]
	add rdi, 3072
	mov rsi, QWORD PTR [rsp+128]
	add rsi, 4
	mov rdx, QWORD PTR [rsp+112]
	add rdx, 3328
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 4096
	mov r11, QWORD PTR [rsp+280]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 3328
	mov rdx, QWORD PTR [rsp+160]
	mov rdi, QWORD PTR [rsp+136]
	add rdi, rdx
	mov rax, QWORD PTR [rsp+144]
	sub rax, rdx
	mov r10, QWORD PTR [rsp+288]
	cmp rax, r10
	jb 214f
	jmp 215f
214:
	mov r10, rax
215:
	xor r8d, r8d
216:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edx, BYTE PTR [rdi+r8*1]
	xor rdx, rax
	mov BYTE PTR [rdi+r8*1], dl
	add r8, 1
	cmp r8, r10
	jne 216b
	mov rax, QWORD PTR [rsp+152]
	add rax, 1
	mov QWORD PTR [rsp+152], rax
	mov rax, QWORD PTR [rsp+160]
	add rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+160], rax
	cmp rax, QWORD PTR [rsp+144]
	jb 213b
	mov rax, QWORD PTR [rsp+112]
	add rax, 0
	mov rdx, QWORD PTR [rsp+184]
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 8192
	mov r9, QWORD PTR [rsp+208]
	sub r9, 1024
	mov QWORD PTR [rsp], rax
	mov QWORD PTR [rsp+8], rdx
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+24], r9
	mov rdi, QWORD PTR [rsp+168]
	mov rsi, QWORD PTR [rsp+184]
	mov rdx, QWORD PTR [rsp+176]
	mov rcx, QWORD PTR [rsp+184]
	mov r8, QWORD PTR [rsp+192]
	mov r9, QWORD PTR [rsp+200]
	mov rdx, QWORD PTR [rsp+368]
	mov rcx, QWORD PTR [rsp+376]
	call {vg_rsa_public_precomputed_checked_ifma}
	jmp 23f
22:
	mov rdi, QWORD PTR [rsp+168]
	mov r10, QWORD PTR [rsp+184]
	xor eax, eax
	xor r8d, r8d
217:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 217b
23:
	jmp 21f
20:
	mov rdi, QWORD PTR [rsp+168]
	mov r10, QWORD PTR [rsp+184]
	xor eax, eax
	xor r8d, r8d
218:
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 218b
21:
	add rsp, 296
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
