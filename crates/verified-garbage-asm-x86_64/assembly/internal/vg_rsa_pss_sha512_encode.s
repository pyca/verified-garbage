// The functions of `src/internal/vg_rsa_pss_sha512_encode.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pss_sha512_encode:
	sub rsp, 392
	mov QWORD PTR [rsp+328], rbx
	mov QWORD PTR [rsp+336], rbp
	mov QWORD PTR [rsp+344], r12
	mov QWORD PTR [rsp+128], rdi
	mov QWORD PTR [rsp+136], rsi
	mov QWORD PTR [rsp+296], rdx
	mov QWORD PTR [rsp+312], rcx
	mov QWORD PTR [rsp+320], r8
	mov rax, QWORD PTR [rsp+400]
	mov QWORD PTR [rsp+168], rax
	mov rax, QWORD PTR [rsp+136]
	shl rax, 3
	sub rax, r9
	mov rcx, rax
	mov eax, 255
	shr rax, cl
	mov QWORD PTR [rsp+200], rax
	xor eax, eax
	mov QWORD PTR [rsp+208], rax
	mov r11, QWORD PTR [rsp+424]
	mov rax, QWORD PTR [r11]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [r11+8]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [r11+16]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [r11+48]
	mov QWORD PTR [rsp+112], rax
	mov r11, QWORD PTR [rsp+416]
	mov rax, QWORD PTR [r11]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [r11+24]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [r11+32]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [r11+48]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+136]
	mov rcx, QWORD PTR [rsp+120]
	add rcx, 2
	cmp rax, rcx
	jb 20f
	mov rdx, QWORD PTR [rsp+320]
	mov r10, QWORD PTR [rsp+120]
	sub rax, r10
	sub rax, 2
	cmp rax, rdx
	jb 22f
	add rax, 1
	mov QWORD PTR [rsp+192], rax
	mov rax, QWORD PTR [rsp+168]
	add rax, 2560
	mov rdx, QWORD PTR [rsp+208]
	add rax, rdx
	mov QWORD PTR [rsp+184], rax
	mov rcx, QWORD PTR [rsp+168]
	add rcx, 3584
	xor eax, eax
	xor r8d, r8d
24:
	mov QWORD PTR [rcx+r8*1], rax
	add r8, 8
	cmp r8, 2048
	jne 24b
	mov rsi, QWORD PTR [rsp+296]
	mov r10, QWORD PTR [rsp+120]
	xor r8d, r8d
25:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rcx+r8*1+8], al
	add r8, 1
	cmp r8, r10
	jne 25b
	mov rdi, QWORD PTR [rsp+120]
	add rdi, rcx
	mov rsi, QWORD PTR [rsp+312]
	mov r10, QWORD PTR [rsp+320]
	xor r8d, r8d
	test r10, r10
	je 26f
27:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1+8], al
	add r8, 1
	cmp r8, r10
	jne 27b
26:
	mov rax, QWORD PTR [rsp+320]
	mov r10, QWORD PTR [rsp+120]
	add rax, r10
	add rax, 8
	mov QWORD PTR [rsp+216], rax
	add rax, 16
	shr rax, 7
	add rax, 1
	mov QWORD PTR [rsp+224], rax
	mov rdi, QWORD PTR [rsp+168]
	add rdi, 2048
	mov r11, QWORD PTR [rsp+64]
	call r11
	mov rcx, QWORD PTR [rsp+168]
	add rcx, 3584
	mov rdx, QWORD PTR [rsp+216]
	mov r10, QWORD PTR [rsp+224]
	ror r10, 57
	xor r8d, r8d
28:
	mov rax, r8
	xor rax, rdx
	cmp rax, 1
	sbb rax, rax
	and rax, 128
	movzx r9d, BYTE PTR [rcx+r8*1]
	or r9, rax
	mov BYTE PTR [rcx+r8*1], r9b
	add r8, 1
	cmp r8, r10
	jne 28b
	mov rbx, QWORD PTR [rsp+168]
	add rbx, 2192
	mov r12, QWORD PTR [rsp+216]
	mov rax, r12
	shr rax, 61
	bswap rax
	mov QWORD PTR [rbx+176], rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+184], rax
	mov rax, QWORD PTR [rsp+216]
	add rax, 16
	shr rax, 7
	mov QWORD PTR [rsp+240], rax
	mov rcx, QWORD PTR [rsp+168]
	add rcx, 3696
	mov rsi, QWORD PTR [rsp+168]
	add rsi, 2368
	mov rdx, QWORD PTR [rsp+240]
	mov r10, QWORD PTR [rsp+224]
	xor r8d, r8d
29:
	mov r11, r8
	xor r11, rdx
	cmp r11, 1
	sbb r11, r11
	xor r9d, r9d
210:
	movzx eax, BYTE PTR [rsi+r9*1]
	and rax, r11
	movzx edi, BYTE PTR [rcx+r9*1]
	or rdi, rax
	mov BYTE PTR [rcx+r9*1], dil
	add r9, 1
	cmp r9, 16
	jne 210b
	add rcx, 128
	add r8, 1
	cmp r8, r10
	jne 29b
	xor eax, eax
	mov QWORD PTR [rsp+232], rax
211:
	mov rdi, QWORD PTR [rsp+168]
	add rdi, 2048
	mov rcx, QWORD PTR [rsp+168]
	mov rsi, QWORD PTR [rsp+232]
	ror rsi, 57
	add rsi, rcx
	add rsi, 3584
	mov edx, 1
	mov r11, QWORD PTR [rsp+72]
	call r11
	mov rcx, QWORD PTR [rsp+168]
	mov rax, QWORD PTR [rsp+232]
	xor rax, QWORD PTR [rsp+240]
	cmp rax, 1
	sbb r11, r11
	xor r8d, r8d
212:
	movzx eax, BYTE PTR [rcx+r8*1+2048]
	movzx edx, BYTE PTR [rcx+r8*1+2240]
	xor rax, rdx
	and rax, r11
	xor rdx, rax
	mov BYTE PTR [rcx+r8*1+2240], dl
	add r8, 1
	cmp r8, 64
	jne 212b
	mov rax, QWORD PTR [rsp+232]
	add rax, 1
	mov QWORD PTR [rsp+232], rax
	mov rdx, QWORD PTR [rsp+224]
	cmp rax, rdx
	jne 211b
	mov rdi, QWORD PTR [rsp+168]
	add rdi, 2240
	mov rsi, QWORD PTR [rsp+168]
	add rsi, 2304
	mov r11, QWORD PTR [rsp+80]
	call r11
	mov rcx, QWORD PTR [rsp+168]
	add rcx, 2560
	mov r10, QWORD PTR [rsp+136]
	xor eax, eax
	xor r8d, r8d
213:
	mov BYTE PTR [rcx+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 213b
	mov rdi, QWORD PTR [rsp+184]
	mov rax, QWORD PTR [rsp+192]
	add rdi, rax
	mov rax, QWORD PTR [rsp+320]
	sub rdi, rax
	sub rdi, 1
	mov eax, 1
	mov BYTE PTR [rdi], al
	mov rsi, QWORD PTR [rsp+312]
	mov r10, QWORD PTR [rsp+320]
	xor r8d, r8d
	test r10, r10
	je 214f
215:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1+1], al
	add r8, 1
	cmp r8, r10
	jne 215b
214:
	mov rdi, QWORD PTR [rsp+184]
	mov rax, QWORD PTR [rsp+192]
	add rdi, rax
	mov rsi, QWORD PTR [rsp+168]
	add rsi, 2304
	mov r10, QWORD PTR [rsp+120]
	xor r8d, r8d
216:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 216b
	mov rdi, QWORD PTR [rsp+168]
	add rdi, 2560
	mov rax, QWORD PTR [rsp+136]
	add rdi, rax
	sub rdi, 1
	mov eax, 188
	mov BYTE PTR [rdi], al
	mov rax, QWORD PTR [rsp+184]
	add rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+232], rax
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+240], rax
	xor eax, eax
	mov QWORD PTR [rsp+248], rax
	mov QWORD PTR [rsp+256], rax
217:
	mov rdi, QWORD PTR [rsp+168]
	add rdi, 2048
	mov r11, QWORD PTR [rsp+88]
	call r11
	mov rdi, QWORD PTR [rsp+168]
	add rdi, 2048
	xor esi, esi
	mov rdx, QWORD PTR [rsp+232]
	mov rcx, QWORD PTR [rsp+240]
	mov r8, QWORD PTR [rsp+168]
	add r8, 0
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdx, QWORD PTR [rsp+168]
	add rdx, 2368
	mov rax, QWORD PTR [rsp+248]
	mov BYTE PTR [rdx+3], al
	shr rax, 8
	mov BYTE PTR [rdx+2], al
	shr rax, 8
	mov BYTE PTR [rdx+1], al
	shr rax, 8
	mov BYTE PTR [rdx], al
	mov rdi, QWORD PTR [rsp+168]
	add rdi, 2048
	mov rsi, QWORD PTR [rsp+240]
	mov ecx, 4
	mov r8, QWORD PTR [rsp+168]
	add r8, 0
	mov r11, QWORD PTR [rsp+96]
	call r11
	mov rdi, QWORD PTR [rsp+168]
	add rdi, 2048
	mov rsi, QWORD PTR [rsp+240]
	add rsi, 4
	mov rdx, QWORD PTR [rsp+168]
	add rdx, 2304
	mov rcx, QWORD PTR [rsp+168]
	add rcx, 0
	mov r11, QWORD PTR [rsp+104]
	call r11
	mov rcx, QWORD PTR [rsp+168]
	add rcx, 2304
	mov rdx, QWORD PTR [rsp+256]
	mov rdi, QWORD PTR [rsp+184]
	add rdi, rdx
	mov rax, QWORD PTR [rsp+192]
	sub rax, rdx
	mov r10, QWORD PTR [rsp+112]
	cmp rax, r10
	jb 218f
	jmp 219f
218:
	mov r10, rax
219:
	xor r8d, r8d
220:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edx, BYTE PTR [rdi+r8*1]
	xor rdx, rax
	mov BYTE PTR [rdi+r8*1], dl
	add r8, 1
	cmp r8, r10
	jne 220b
	mov rax, QWORD PTR [rsp+248]
	add rax, 1
	mov QWORD PTR [rsp+248], rax
	mov rax, QWORD PTR [rsp+256]
	add rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp+256], rax
	cmp rax, QWORD PTR [rsp+192]
	jb 217b
	mov rdi, QWORD PTR [rsp+184]
	movzx eax, BYTE PTR [rdi]
	and rax, QWORD PTR [rsp+200]
	mov BYTE PTR [rdi], al
	mov rsi, QWORD PTR [rsp+168]
	add rsi, 2560
	mov rdi, QWORD PTR [rsp+128]
	mov r10, QWORD PTR [rsp+136]
	xor r8d, r8d
221:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 221b
	mov eax, 1
	jmp 23f
22:
	xor eax, eax
23:
	jmp 21f
20:
	xor eax, eax
21:
	mov rbx, QWORD PTR [rsp+328]
	mov rbp, QWORD PTR [rsp+336]
	mov r12, QWORD PTR [rsp+344]
	add rsp, 392
	ret
	.p2align 6
