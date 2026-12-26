// The functions of `src/internal/vg_aes_gcm_siv_open_body_pclmul_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_siv_open_body_pclmul_avx2:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rax, QWORD PTR [rsp+8]
	or rax, r8
	cmp rax, 128
	jae 20f
	sub rsp, 3848
	.cfi_def_cfa_offset 3856
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+3856]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+3864]
	mov QWORD PTR [rsp+16], rax
	mov rax, rsp
	add rax, 32
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+24]
	mov r10, QWORD PTR [rsp+8]
	mov QWORD PTR [rax+144], rbx
	mov QWORD PTR [rax+160], r12
	mov QWORD PTR [rax+168], r13
	mov QWORD PTR [rax+176], r14
	mov QWORD PTR [rax+184], r15
	mov r15, rax
	mov r13, rdi
	mov QWORD PTR [r15+200], rsi
	mov QWORD PTR [r15+208], rdx
	mov QWORD PTR [r15+216], rcx
	mov QWORD PTR [r15+224], r8
	mov QWORD PTR [r15+232], r9
	mov QWORD PTR [r15+240], r10
	mov rcx, QWORD PTR [rsp+16]
	mov rax, QWORD PTR [rcx]
	mov QWORD PTR [r15], rax
	mov rax, QWORD PTR [rcx+8]
	mov QWORD PTR [r15+8], rax
	xor ebx, ebx
	mov rdi, r15
	add rdi, 488
	mov r14, QWORD PTR [r15+200]
	shr r14, 1
	sub r14, 1
22:
	mov rax, QWORD PTR [r15+208]
	mov ecx, DWORD PTR [rax]
	shl rcx, 32
	or rcx, rbx
	mov rdx, QWORD PTR [rax+4]
	movq xmm0, rcx
	movq xmm1, rdx
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rbx, 1
	cmp rbx, r14
	jne 22b
	mov rdi, r13
	mov rsi, QWORD PTR [r15+200]
	mov rdx, r15
	add rdx, 488
	mov rcx, r14
	mov r8, r15
	add r8, 1768
	call {vg_aes_encrypt_blocks}
	mov rsi, r15
	add rsi, 488
	mov rdi, r15
	add rdi, 16
	mov rcx, r14
23:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu xmm1, XMMWORD PTR [rsi+16]
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	add rsi, 32
	add rdi, 16
	sub rcx, 2
	jne 23b
	mov rdi, r15
	add rdi, 32
	mov rsi, QWORD PTR [r15+200]
	sub rsi, 6
	add rsi, rsi
	add rsi, rsi
	mov rdx, r15
	add rdx, 248
	mov rcx, r15
	add rcx, 1768
	call {vg_aes_expand_key_scratch}
	mov rax, QWORD PTR [r15+16]
	mov rdx, QWORD PTR [r15+24]
	mov rcx, rax
	and rcx, 1
	xor r8d, r8d
	sub r8, rcx
	shr rax, 1
	mov rcx, rdx
	and rcx, 1
	ror rcx, 1
	or rax, rcx
	shr rdx, 1
	movabs rcx, -2233785415175766016
	and rcx, r8
	xor rdx, rcx
	bswap rdx
	bswap rax
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [r15+64], xmm0
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [r15+80], xmm0
	mov rax, QWORD PTR [r15]
	mov rdx, QWORD PTR [r15+8]
	movabs rcx, -9223372036854775808
	or rdx, rcx
	movq xmm0, rax
	movq xmm1, rdx
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [r15+96], xmm0
	mov r12, QWORD PTR [r15+232]
	mov r13, QWORD PTR [r15+240]
	mov rbx, r13
	shr rbx, 4
	and r13, 15
	test rbx, rbx
	je 24f
25:
	mov r14d, 64
	cmp rbx, r14
	jb 26f
	jmp 27f
26:
	mov r14, rbx
27:
	movdqu xmm0, XMMWORD PTR [r15+96]
	mov r8d, 1
	movq xmm1, r8
	mov rcx, r14
	mov rdi, r15
	add rdi, 488
28:
	movdqu XMMWORD PTR [rdi], xmm0
	paddd xmm0, xmm1
	add rdi, 16
	sub rcx, 1
	jne 28b
	movdqu XMMWORD PTR [r15+96], xmm0
	mov rdi, r15
	add rdi, 248
	mov rsi, QWORD PTR [r15+200]
	mov rdx, r15
	add rdx, 488
	mov rcx, r14
	mov r8, r15
	add r8, 1768
	call {vg_aes_encrypt_blocks}
	mov rcx, r14
	mov rsi, r15
	add rsi, 488
29:
	movdqu xmm0, XMMWORD PTR [r12]
	movdqu xmm1, XMMWORD PTR [rsi]
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [r12], xmm0
	add r12, 16
	add rsi, 16
	sub rcx, 1
	jne 29b
	sub rbx, r14
	jne 25b
24:
	test r13, r13
	je 210f
	movdqu xmm0, XMMWORD PTR [r15+96]
	movdqu XMMWORD PTR [r15+112], xmm0
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [r15+128], xmm0
	mov rdi, r15
	add rdi, 248
	mov rsi, QWORD PTR [r15+200]
	mov rdx, r15
	add rdx, 112
	mov r8d, 1
	mov r9, r15
	add r9, 1768
	mov rcx, r15
	add rcx, 128
	call {vg_aes_ctr32}
	mov rdi, r12
	mov rsi, r15
	add rsi, 128
	mov rcx, r13
	xor r10d, r10d
211:
	movzx eax, BYTE PTR [rdi+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 211b
210:
	mov rax, QWORD PTR [r15+224]
	shr rax, 4
	mov rdx, QWORD PTR [r15+240]
	shr rdx, 4
	add rax, rdx
	cmp rax, 62
	jae 212f
	mov rdi, r15
	add rdi, 488
	mov r12, QWORD PTR [r15+216]
	mov r13, QWORD PTR [r15+224]
	mov rbx, r13
	shr rbx, 4
	and r13, 15
	mov rsi, r12
	test rbx, rbx
	je 214f
	mov r14, rbx
	mov rcx, r14
215:
	mov rax, QWORD PTR [rsi]
	mov rdx, QWORD PTR [rsi+8]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	add rsi, 16
	add rdi, 16
	sub rcx, 1
	jne 215b
214:
	test r13, r13
	je 216f
	mov rbx, rdi
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [r15+128], xmm0
	mov rdi, r15
	add rdi, 128
	mov rcx, r13
	xor r10d, r10d
217:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 217b
	mov rax, QWORD PTR [r15+128]
	mov rdx, QWORD PTR [r15+136]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rbx], xmm0
	mov rdi, rbx
	add rdi, 16
216:
	mov r12, QWORD PTR [r15+232]
	mov r13, QWORD PTR [r15+240]
	mov rbx, r13
	shr rbx, 4
	and r13, 15
	mov rsi, r12
	test rbx, rbx
	je 218f
	mov r14, rbx
	mov rcx, r14
219:
	mov rax, QWORD PTR [rsi]
	mov rdx, QWORD PTR [rsi+8]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	add rsi, 16
	add rdi, 16
	sub rcx, 1
	jne 219b
218:
	test r13, r13
	je 220f
	mov rbx, rdi
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [r15+128], xmm0
	mov rdi, r15
	add rdi, 128
	mov rcx, r13
	xor r10d, r10d
221:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 221b
	mov rax, QWORD PTR [r15+128]
	mov rdx, QWORD PTR [r15+136]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rbx], xmm0
	mov rdi, rbx
	add rdi, 16
220:
	mov rax, QWORD PTR [r15+240]
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov rdx, QWORD PTR [r15+224]
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	bswap rdx
	movq xmm0, rax
	movq xmm1, rdx
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	mov rcx, rdi
	sub rcx, r15
	shr rcx, 4
	sub rcx, 29
	mov rdi, r15
	add rdi, 64
	mov rsi, r15
	add rsi, 80
	mov r8, r15
	add r8, 1512
	mov rdx, r15
	add rdx, 488
	call {vg_ghash_pclmul}
	mov rax, QWORD PTR [r15+88]
	bswap rax
	mov rdx, QWORD PTR [r15+80]
	bswap rdx
	mov rcx, QWORD PTR [r15+208]
	xor rax, QWORD PTR [rcx]
	mov r8d, DWORD PTR [rcx+8]
	xor rdx, r8
	movabs r8, 9223372036854775807
	and rdx, r8
	movq xmm0, rax
	movq xmm1, rdx
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [r15+96], xmm0
	jmp 213f
212:
	mov r12, QWORD PTR [r15+216]
	mov r13, QWORD PTR [r15+224]
	mov rbx, r13
	shr rbx, 4
	and r13, 15
	test rbx, rbx
	je 222f
223:
	mov r14d, 64
	cmp rbx, r14
	jb 224f
	jmp 225f
224:
	mov r14, rbx
225:
	mov rsi, r12
	mov rdi, r15
	add rdi, 488
	mov rcx, r14
226:
	mov rax, QWORD PTR [rsi]
	mov rdx, QWORD PTR [rsi+8]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	add rsi, 16
	add rdi, 16
	sub rcx, 1
	jne 226b
	mov rdi, r15
	add rdi, 64
	mov rsi, r15
	add rsi, 80
	mov r8, r15
	add r8, 1512
	mov rdx, r15
	add rdx, 488
	mov rcx, r14
	call {vg_ghash_pclmul}
	mov rax, r14
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add r12, rax
	sub rbx, r14
	jne 223b
222:
	test r13, r13
	je 227f
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [r15+128], xmm0
	mov rdi, r15
	add rdi, 128
	mov rsi, r12
	mov rcx, r13
	xor r10d, r10d
228:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 228b
	mov rax, QWORD PTR [r15+128]
	mov rdx, QWORD PTR [r15+136]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [r15+488], xmm0
	mov rdi, r15
	add rdi, 64
	mov rsi, r15
	add rsi, 80
	mov r8, r15
	add r8, 1512
	mov rdx, r15
	add rdx, 488
	mov ecx, 1
	call {vg_ghash_pclmul}
227:
	mov r12, QWORD PTR [r15+232]
	mov r13, QWORD PTR [r15+240]
	mov rbx, r13
	shr rbx, 4
	and r13, 15
	test rbx, rbx
	je 229f
230:
	mov r14d, 64
	cmp rbx, r14
	jb 231f
	jmp 232f
231:
	mov r14, rbx
232:
	mov rsi, r12
	mov rdi, r15
	add rdi, 488
	mov rcx, r14
233:
	mov rax, QWORD PTR [rsi]
	mov rdx, QWORD PTR [rsi+8]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	add rsi, 16
	add rdi, 16
	sub rcx, 1
	jne 233b
	mov rdi, r15
	add rdi, 64
	mov rsi, r15
	add rsi, 80
	mov r8, r15
	add r8, 1512
	mov rdx, r15
	add rdx, 488
	mov rcx, r14
	call {vg_ghash_pclmul}
	mov rax, r14
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add r12, rax
	sub rbx, r14
	jne 230b
229:
	test r13, r13
	je 234f
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [r15+128], xmm0
	mov rdi, r15
	add rdi, 128
	mov rsi, r12
	mov rcx, r13
	xor r10d, r10d
235:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 235b
	mov rax, QWORD PTR [r15+128]
	mov rdx, QWORD PTR [r15+136]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [r15+488], xmm0
	mov rdi, r15
	add rdi, 64
	mov rsi, r15
	add rsi, 80
	mov r8, r15
	add r8, 1512
	mov rdx, r15
	add rdx, 488
	mov ecx, 1
	call {vg_ghash_pclmul}
234:
	mov rax, QWORD PTR [r15+240]
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov rdx, QWORD PTR [r15+224]
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	bswap rdx
	movq xmm0, rax
	movq xmm1, rdx
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [r15+128], xmm0
	mov rdi, r15
	add rdi, 64
	mov rsi, r15
	add rsi, 80
	mov r8, r15
	add r8, 1512
	mov rdx, r15
	add rdx, 128
	mov ecx, 1
	call {vg_ghash_pclmul}
	mov rax, QWORD PTR [r15+88]
	bswap rax
	mov rdx, QWORD PTR [r15+80]
	bswap rdx
	mov rcx, QWORD PTR [r15+208]
	xor rax, QWORD PTR [rcx]
	mov r8d, DWORD PTR [rcx+8]
	xor rdx, r8
	movabs r8, 9223372036854775807
	and rdx, r8
	movq xmm0, rax
	movq xmm1, rdx
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [r15+96], xmm0
213:
	movdqu xmm0, XMMWORD PTR [r15+96]
	movdqu XMMWORD PTR [r15+112], xmm0
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [r15+128], xmm0
	mov rdi, r15
	add rdi, 248
	mov rsi, QWORD PTR [r15+200]
	mov rdx, r15
	add rdx, 112
	mov r8d, 1
	mov r9, r15
	add r9, 1768
	mov rcx, r15
	add rcx, 128
	call {vg_aes_ctr32}
	mov rax, QWORD PTR [r15]
	xor rax, QWORD PTR [r15+128]
	mov rdx, QWORD PTR [r15+8]
	xor rdx, QWORD PTR [r15+136]
	or rax, rdx
	cmp rax, 1
	mov eax, 0
	adc eax, 0
	mov QWORD PTR [r15+192], rax
	mov r12, QWORD PTR [r15+232]
	mov r13, QWORD PTR [r15+240]
	xor r11d, r11d
	sub r11, QWORD PTR [r15+192]
	xor r10d, r10d
	mov rcx, r13
	shr rcx, 4
	test rcx, rcx
	je 236f
	movq xmm0, r11
	punpcklqdq xmm0, xmm0
237:
	movdqu xmm1, XMMWORD PTR [r12+r10*1]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [r12+r10*1], xmm1
	add r10, 16
	sub rcx, 1
	jne 237b
236:
	cmp r10, r13
	je 238f
239:
	movzx eax, BYTE PTR [r12+r10*1]
	and rax, r11
	mov BYTE PTR [r12+r10*1], al
	add r10, 1
	cmp r10, r13
	jne 239b
238:
	mov rax, QWORD PTR [r15+192]
	mov rbx, QWORD PTR [r15+144]
	mov r12, QWORD PTR [r15+160]
	mov r13, QWORD PTR [r15+168]
	mov r14, QWORD PTR [r15+176]
	mov r15, QWORD PTR [r15+184]
	add rsp, 3848
	.cfi_def_cfa_offset 8
21:
	ret
20:
	sub rsp, 3848
	.cfi_def_cfa_offset 3856
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+3856]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+3864]
	mov QWORD PTR [rsp+16], rax
	mov rax, rsp
	add rax, 32
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+24]
	mov r10, QWORD PTR [rsp+8]
	mov QWORD PTR [rax+144], rbx
	mov QWORD PTR [rax+160], r12
	mov QWORD PTR [rax+168], r13
	mov QWORD PTR [rax+176], r14
	mov QWORD PTR [rax+184], r15
	mov r15, rax
	mov r13, rdi
	mov QWORD PTR [r15+200], rsi
	mov QWORD PTR [r15+208], rdx
	mov QWORD PTR [r15+216], rcx
	mov QWORD PTR [r15+224], r8
	mov QWORD PTR [r15+232], r9
	mov QWORD PTR [r15+240], r10
	mov rcx, QWORD PTR [rsp+16]
	mov rax, QWORD PTR [rcx]
	mov QWORD PTR [r15], rax
	mov rax, QWORD PTR [rcx+8]
	mov QWORD PTR [r15+8], rax
	xor ebx, ebx
	mov rdi, r15
	add rdi, 488
	mov r14, QWORD PTR [r15+200]
	shr r14, 1
	sub r14, 1
240:
	mov rax, QWORD PTR [r15+208]
	mov ecx, DWORD PTR [rax]
	shl rcx, 32
	or rcx, rbx
	mov rdx, QWORD PTR [rax+4]
	movq xmm0, rcx
	movq xmm1, rdx
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	add rbx, 1
	cmp rbx, r14
	jne 240b
	mov rdi, r13
	mov rsi, QWORD PTR [r15+200]
	mov rdx, r15
	add rdx, 488
	mov rcx, r14
	mov r8, r15
	add r8, 1768
	call {vg_aes_encrypt_blocks}
	mov rsi, r15
	add rsi, 488
	mov rdi, r15
	add rdi, 16
	mov rcx, r14
241:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu xmm1, XMMWORD PTR [rsi+16]
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	add rsi, 32
	add rdi, 16
	sub rcx, 2
	jne 241b
	mov rdi, r15
	add rdi, 32
	mov rsi, QWORD PTR [r15+200]
	sub rsi, 6
	add rsi, rsi
	add rsi, rsi
	mov rdx, r15
	add rdx, 248
	mov rcx, r15
	add rcx, 1768
	call {vg_aes_expand_key_scratch}
	mov rax, QWORD PTR [r15+16]
	mov rdx, QWORD PTR [r15+24]
	mov rcx, rax
	and rcx, 1
	xor r8d, r8d
	sub r8, rcx
	shr rax, 1
	mov rcx, rdx
	and rcx, 1
	ror rcx, 1
	or rax, rcx
	shr rdx, 1
	movabs rcx, -2233785415175766016
	and rcx, r8
	xor rdx, rcx
	bswap rdx
	bswap rax
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [r15+64], xmm0
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [r15+80], xmm0
	mov rax, QWORD PTR [r15]
	mov rdx, QWORD PTR [r15+8]
	movabs rcx, -9223372036854775808
	or rdx, rcx
	movq xmm0, rax
	movq xmm1, rdx
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [r15+96], xmm0
	mov r12, QWORD PTR [r15+232]
	mov r13, QWORD PTR [r15+240]
	mov rbx, r13
	shr rbx, 4
	and r13, 15
	test rbx, rbx
	je 242f
243:
	mov r14d, 64
	cmp rbx, r14
	jb 244f
	jmp 245f
244:
	mov r14, rbx
245:
	movdqu xmm0, XMMWORD PTR [r15+96]
	mov r8d, 1
	movq xmm1, r8
	mov rcx, r14
	mov rdi, r15
	add rdi, 488
246:
	movdqu XMMWORD PTR [rdi], xmm0
	paddd xmm0, xmm1
	add rdi, 16
	sub rcx, 1
	jne 246b
	movdqu XMMWORD PTR [r15+96], xmm0
	mov rdi, r15
	add rdi, 248
	mov rsi, QWORD PTR [r15+200]
	mov rdx, r15
	add rdx, 488
	mov rcx, r14
	mov r8, r15
	add r8, 1768
	call {vg_aes_encrypt_blocks}
	mov rcx, r14
	mov rsi, r15
	add rsi, 488
	cmp rcx, 8
	jb 247f
249:
	vmovdqu ymm1, YMMWORD PTR [rsi]
	vmovdqu ymm0, YMMWORD PTR [r12]
	vpxor ymm1, ymm1, ymm0
	vmovdqu YMMWORD PTR [r12], ymm1
	vmovdqu ymm1, YMMWORD PTR [rsi+32]
	vmovdqu ymm0, YMMWORD PTR [r12+32]
	vpxor ymm1, ymm1, ymm0
	vmovdqu YMMWORD PTR [r12+32], ymm1
	add r12, 64
	add rsi, 64
	sub rcx, 4
	cmp rcx, 4
	jae 249b
	vzeroupper
	test rcx, rcx
	je 250f
251:
	movdqu xmm0, XMMWORD PTR [r12]
	movdqu xmm1, XMMWORD PTR [rsi]
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [r12], xmm0
	add r12, 16
	add rsi, 16
	sub rcx, 1
	jne 251b
250:
	jmp 248f
247:
252:
	movdqu xmm0, XMMWORD PTR [r12]
	movdqu xmm1, XMMWORD PTR [rsi]
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [r12], xmm0
	add r12, 16
	add rsi, 16
	sub rcx, 1
	jne 252b
248:
	sub rbx, r14
	jne 243b
242:
	test r13, r13
	je 253f
	movdqu xmm0, XMMWORD PTR [r15+96]
	movdqu XMMWORD PTR [r15+112], xmm0
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [r15+128], xmm0
	mov rdi, r15
	add rdi, 248
	mov rsi, QWORD PTR [r15+200]
	mov rdx, r15
	add rdx, 112
	mov r8d, 1
	mov r9, r15
	add r9, 1768
	mov rcx, r15
	add rcx, 128
	call {vg_aes_ctr32}
	mov rdi, r12
	mov rsi, r15
	add rsi, 128
	mov rcx, r13
	xor r10d, r10d
254:
	movzx eax, BYTE PTR [rdi+r10*1]
	movzx r11d, BYTE PTR [rsi+r10*1]
	xor rax, r11
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 254b
253:
	mov rax, QWORD PTR [r15+224]
	shr rax, 4
	mov rdx, QWORD PTR [r15+240]
	shr rdx, 4
	add rax, rdx
	cmp rax, 62
	jae 255f
	mov rdi, r15
	add rdi, 488
	mov r12, QWORD PTR [r15+216]
	mov r13, QWORD PTR [r15+224]
	mov rbx, r13
	shr rbx, 4
	and r13, 15
	mov rsi, r12
	test rbx, rbx
	je 257f
	mov r14, rbx
	mov rcx, r14
	cmp rcx, 8
	jb 258f
	lea rax, {VG_GCM_CONSTS}
	movdqu xmm1, XMMWORD PTR [rax]
	vinserti128 ymm1, ymm1, xmm1, 1
260:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpshufb ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu ymm0, YMMWORD PTR [rsi+32]
	vpshufb ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	add rsi, 64
	add rdi, 64
	sub rcx, 4
	cmp rcx, 4
	jae 260b
	vzeroupper
	test rcx, rcx
	je 261f
262:
	mov rax, QWORD PTR [rsi]
	mov rdx, QWORD PTR [rsi+8]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	add rsi, 16
	add rdi, 16
	sub rcx, 1
	jne 262b
261:
	jmp 259f
258:
263:
	mov rax, QWORD PTR [rsi]
	mov rdx, QWORD PTR [rsi+8]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	add rsi, 16
	add rdi, 16
	sub rcx, 1
	jne 263b
259:
257:
	test r13, r13
	je 264f
	mov rbx, rdi
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [r15+128], xmm0
	mov rdi, r15
	add rdi, 128
	mov rcx, r13
	xor r10d, r10d
265:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 265b
	mov rax, QWORD PTR [r15+128]
	mov rdx, QWORD PTR [r15+136]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rbx], xmm0
	mov rdi, rbx
	add rdi, 16
264:
	mov r12, QWORD PTR [r15+232]
	mov r13, QWORD PTR [r15+240]
	mov rbx, r13
	shr rbx, 4
	and r13, 15
	mov rsi, r12
	test rbx, rbx
	je 266f
	mov r14, rbx
	mov rcx, r14
	cmp rcx, 8
	jb 267f
	lea rax, {VG_GCM_CONSTS}
	movdqu xmm1, XMMWORD PTR [rax]
	vinserti128 ymm1, ymm1, xmm1, 1
269:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpshufb ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu ymm0, YMMWORD PTR [rsi+32]
	vpshufb ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	add rsi, 64
	add rdi, 64
	sub rcx, 4
	cmp rcx, 4
	jae 269b
	vzeroupper
	test rcx, rcx
	je 270f
271:
	mov rax, QWORD PTR [rsi]
	mov rdx, QWORD PTR [rsi+8]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	add rsi, 16
	add rdi, 16
	sub rcx, 1
	jne 271b
270:
	jmp 268f
267:
272:
	mov rax, QWORD PTR [rsi]
	mov rdx, QWORD PTR [rsi+8]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	add rsi, 16
	add rdi, 16
	sub rcx, 1
	jne 272b
268:
266:
	test r13, r13
	je 273f
	mov rbx, rdi
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [r15+128], xmm0
	mov rdi, r15
	add rdi, 128
	mov rcx, r13
	xor r10d, r10d
274:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 274b
	mov rax, QWORD PTR [r15+128]
	mov rdx, QWORD PTR [r15+136]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rbx], xmm0
	mov rdi, rbx
	add rdi, 16
273:
	mov rax, QWORD PTR [r15+240]
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov rdx, QWORD PTR [r15+224]
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	bswap rdx
	movq xmm0, rax
	movq xmm1, rdx
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	mov rcx, rdi
	sub rcx, r15
	shr rcx, 4
	sub rcx, 29
	mov rdi, r15
	add rdi, 64
	mov rsi, r15
	add rsi, 80
	mov r8, r15
	add r8, 1512
	mov rdx, r15
	add rdx, 488
	call {vg_ghash_pclmul}
	mov rax, QWORD PTR [r15+88]
	bswap rax
	mov rdx, QWORD PTR [r15+80]
	bswap rdx
	mov rcx, QWORD PTR [r15+208]
	xor rax, QWORD PTR [rcx]
	mov r8d, DWORD PTR [rcx+8]
	xor rdx, r8
	movabs r8, 9223372036854775807
	and rdx, r8
	movq xmm0, rax
	movq xmm1, rdx
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [r15+96], xmm0
	jmp 256f
255:
	mov r12, QWORD PTR [r15+216]
	mov r13, QWORD PTR [r15+224]
	mov rbx, r13
	shr rbx, 4
	and r13, 15
	test rbx, rbx
	je 275f
276:
	mov r14d, 64
	cmp rbx, r14
	jb 277f
	jmp 278f
277:
	mov r14, rbx
278:
	mov rsi, r12
	mov rdi, r15
	add rdi, 488
	mov rcx, r14
	cmp rcx, 8
	jb 279f
	lea rax, {VG_GCM_CONSTS}
	movdqu xmm1, XMMWORD PTR [rax]
	vinserti128 ymm1, ymm1, xmm1, 1
281:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpshufb ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu ymm0, YMMWORD PTR [rsi+32]
	vpshufb ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	add rsi, 64
	add rdi, 64
	sub rcx, 4
	cmp rcx, 4
	jae 281b
	vzeroupper
	test rcx, rcx
	je 282f
283:
	mov rax, QWORD PTR [rsi]
	mov rdx, QWORD PTR [rsi+8]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	add rsi, 16
	add rdi, 16
	sub rcx, 1
	jne 283b
282:
	jmp 280f
279:
284:
	mov rax, QWORD PTR [rsi]
	mov rdx, QWORD PTR [rsi+8]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	add rsi, 16
	add rdi, 16
	sub rcx, 1
	jne 284b
280:
	mov rdi, r15
	add rdi, 64
	mov rsi, r15
	add rsi, 80
	mov r8, r15
	add r8, 1512
	mov rdx, r15
	add rdx, 488
	mov rcx, r14
	call {vg_ghash_pclmul}
	mov rax, r14
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add r12, rax
	sub rbx, r14
	jne 276b
275:
	test r13, r13
	je 285f
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [r15+128], xmm0
	mov rdi, r15
	add rdi, 128
	mov rsi, r12
	mov rcx, r13
	xor r10d, r10d
286:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 286b
	mov rax, QWORD PTR [r15+128]
	mov rdx, QWORD PTR [r15+136]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [r15+488], xmm0
	mov rdi, r15
	add rdi, 64
	mov rsi, r15
	add rsi, 80
	mov r8, r15
	add r8, 1512
	mov rdx, r15
	add rdx, 488
	mov ecx, 1
	call {vg_ghash_pclmul}
285:
	mov r12, QWORD PTR [r15+232]
	mov r13, QWORD PTR [r15+240]
	mov rbx, r13
	shr rbx, 4
	and r13, 15
	test rbx, rbx
	je 287f
288:
	mov r14d, 64
	cmp rbx, r14
	jb 289f
	jmp 290f
289:
	mov r14, rbx
290:
	mov rsi, r12
	mov rdi, r15
	add rdi, 488
	mov rcx, r14
	cmp rcx, 8
	jb 291f
	lea rax, {VG_GCM_CONSTS}
	movdqu xmm1, XMMWORD PTR [rax]
	vinserti128 ymm1, ymm1, xmm1, 1
293:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpshufb ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu ymm0, YMMWORD PTR [rsi+32]
	vpshufb ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	add rsi, 64
	add rdi, 64
	sub rcx, 4
	cmp rcx, 4
	jae 293b
	vzeroupper
	test rcx, rcx
	je 294f
295:
	mov rax, QWORD PTR [rsi]
	mov rdx, QWORD PTR [rsi+8]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	add rsi, 16
	add rdi, 16
	sub rcx, 1
	jne 295b
294:
	jmp 292f
291:
296:
	mov rax, QWORD PTR [rsi]
	mov rdx, QWORD PTR [rsi+8]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	add rsi, 16
	add rdi, 16
	sub rcx, 1
	jne 296b
292:
	mov rdi, r15
	add rdi, 64
	mov rsi, r15
	add rsi, 80
	mov r8, r15
	add r8, 1512
	mov rdx, r15
	add rdx, 488
	mov rcx, r14
	call {vg_ghash_pclmul}
	mov rax, r14
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add r12, rax
	sub rbx, r14
	jne 288b
287:
	test r13, r13
	je 297f
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [r15+128], xmm0
	mov rdi, r15
	add rdi, 128
	mov rsi, r12
	mov rcx, r13
	xor r10d, r10d
298:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 298b
	mov rax, QWORD PTR [r15+128]
	mov rdx, QWORD PTR [r15+136]
	bswap rax
	bswap rdx
	movq xmm0, rdx
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [r15+488], xmm0
	mov rdi, r15
	add rdi, 64
	mov rsi, r15
	add rsi, 80
	mov r8, r15
	add r8, 1512
	mov rdx, r15
	add rdx, 488
	mov ecx, 1
	call {vg_ghash_pclmul}
297:
	mov rax, QWORD PTR [r15+240]
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov rdx, QWORD PTR [r15+224]
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	bswap rdx
	movq xmm0, rax
	movq xmm1, rdx
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [r15+128], xmm0
	mov rdi, r15
	add rdi, 64
	mov rsi, r15
	add rsi, 80
	mov r8, r15
	add r8, 1512
	mov rdx, r15
	add rdx, 128
	mov ecx, 1
	call {vg_ghash_pclmul}
	mov rax, QWORD PTR [r15+88]
	bswap rax
	mov rdx, QWORD PTR [r15+80]
	bswap rdx
	mov rcx, QWORD PTR [r15+208]
	xor rax, QWORD PTR [rcx]
	mov r8d, DWORD PTR [rcx+8]
	xor rdx, r8
	movabs r8, 9223372036854775807
	and rdx, r8
	movq xmm0, rax
	movq xmm1, rdx
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [r15+96], xmm0
256:
	movdqu xmm0, XMMWORD PTR [r15+96]
	movdqu XMMWORD PTR [r15+112], xmm0
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [r15+128], xmm0
	mov rdi, r15
	add rdi, 248
	mov rsi, QWORD PTR [r15+200]
	mov rdx, r15
	add rdx, 112
	mov r8d, 1
	mov r9, r15
	add r9, 1768
	mov rcx, r15
	add rcx, 128
	call {vg_aes_ctr32}
	mov rax, QWORD PTR [r15]
	xor rax, QWORD PTR [r15+128]
	mov rdx, QWORD PTR [r15+8]
	xor rdx, QWORD PTR [r15+136]
	or rax, rdx
	cmp rax, 1
	mov eax, 0
	adc eax, 0
	mov QWORD PTR [r15+192], rax
	mov r12, QWORD PTR [r15+232]
	mov r13, QWORD PTR [r15+240]
	xor r11d, r11d
	sub r11, QWORD PTR [r15+192]
	xor r10d, r10d
	mov rcx, r13
	shr rcx, 4
	test rcx, rcx
	je 299f
	movq xmm0, r11
	punpcklqdq xmm0, xmm0
2100:
	movdqu xmm1, XMMWORD PTR [r12+r10*1]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [r12+r10*1], xmm1
	add r10, 16
	sub rcx, 1
	jne 2100b
299:
	cmp r10, r13
	je 2101f
2102:
	movzx eax, BYTE PTR [r12+r10*1]
	and rax, r11
	mov BYTE PTR [r12+r10*1], al
	add r10, 1
	cmp r10, r13
	jne 2102b
2101:
	mov rax, QWORD PTR [r15+192]
	mov rbx, QWORD PTR [r15+144]
	mov r12, QWORD PTR [r15+160]
	mov r13, QWORD PTR [r15+168]
	mov r14, QWORD PTR [r15+176]
	mov r15, QWORD PTR [r15+184]
	add rsp, 3848
	.cfi_def_cfa_offset 8
	jmp 21b
	.cfi_endproc
	.p2align 6
