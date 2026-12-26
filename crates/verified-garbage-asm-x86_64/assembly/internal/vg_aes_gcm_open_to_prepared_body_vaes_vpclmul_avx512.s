// The functions of `src/internal/vg_aes_gcm_open_to_prepared_body_vaes_vpclmul_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_open_to_prepared_body_vaes_vpclmul_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rax, QWORD PTR [rdi+1024]
	cmp rax, 48
	jae 20f
	sub rsp, 2624
	.cfi_def_cfa_offset 2632
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+2632]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+2640]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+2648]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+2656]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+2664]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+2672]
	mov QWORD PTR [rsp+48], rax
	mov rax, rsp
	add rax, 64
	mov QWORD PTR [rsp+56], rax
	push rdi
	.cfi_def_cfa_offset 2640
	push rsi
	.cfi_def_cfa_offset 2648
	push rdx
	.cfi_def_cfa_offset 2656
	push rcx
	.cfi_def_cfa_offset 2664
	push r8
	.cfi_def_cfa_offset 2672
	push r9
	.cfi_def_cfa_offset 2680
	push rax
	.cfi_def_cfa_offset 2688
	push rax
	.cfi_def_cfa_offset 2696
	push rax
	.cfi_def_cfa_offset 2704
	push rax
	.cfi_def_cfa_offset 2712
	push rax
	.cfi_def_cfa_offset 2720
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+48], rax
	call {vg_aes_gcm_open_split_vaes_vpclmul_avx512}
	test eax, eax
	je 22f
	jmp 23f
22:
	mov rdi, QWORD PTR [rsp+112]
	mov rcx, QWORD PTR [rsp+104]
	xor eax, eax
	xor r10d, r10d
	cmp r10, rcx
	je 24f
25:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 25b
24:
23:
	pop r11
	.cfi_def_cfa_offset 2712
	pop r11
	.cfi_def_cfa_offset 2704
	pop r11
	.cfi_def_cfa_offset 2696
	pop r11
	.cfi_def_cfa_offset 2688
	pop r11
	.cfi_def_cfa_offset 2680
	pop r11
	.cfi_def_cfa_offset 2672
	pop r11
	.cfi_def_cfa_offset 2664
	pop r11
	.cfi_def_cfa_offset 2656
	pop r11
	.cfi_def_cfa_offset 2648
	pop r11
	.cfi_def_cfa_offset 2640
	pop r11
	.cfi_def_cfa_offset 2632
	add rsp, 2624
	.cfi_def_cfa_offset 8
21:
	ret
20:
	mov rax, QWORD PTR [rsp+16]
	cmp rax, 1024
	jae 26f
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
	push r9
	.cfi_def_cfa_offset 56
	push rax
	.cfi_def_cfa_offset 64
	push rax
	.cfi_def_cfa_offset 72
	push rax
	.cfi_def_cfa_offset 80
	push rax
	.cfi_def_cfa_offset 88
	push rax
	.cfi_def_cfa_offset 96
	mov rsi, QWORD PTR [rsp+96]
	mov rdi, QWORD PTR [rsp+112]
	mov rcx, QWORD PTR [rsp+104]
	cmp rcx, 64
	jb 28f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	mov r10d, 0
	sub r10, rdi
	and r10, 31
	mov r8, rcx
	sub r8, 64
	cmp r8, r10
	jb 210f
211:
	vmovdqu ymm0, YMMWORD PTR [rsi+r10*1]
	vmovdqu ymm1, YMMWORD PTR [rsi+r10*1+32]
	vmovdqu YMMWORD PTR [rdi+r10*1], ymm0
	vmovdqu YMMWORD PTR [rdi+r10*1+32], ymm1
	add r10, 64
	cmp r8, r10
	jae 211b
210:
	vmovdqu ymm0, YMMWORD PTR [rsi+rcx*1-64]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 29f
28:
	cmp rcx, 32
	jb 212f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 213f
212:
	cmp rcx, 16
	jb 214f
	vmovdqu xmm0, XMMWORD PTR [rsi]
	vmovdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	vmovdqu XMMWORD PTR [rdi], xmm0
	vmovdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 215f
214:
	cmp rcx, 8
	jb 216f
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rsi+rcx*1-8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+rcx*1-8], r8
	jmp 217f
216:
	cmp rcx, 4
	jb 218f
	mov eax, DWORD PTR [rsi]
	mov r8d, DWORD PTR [rsi+rcx*1-4]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+rcx*1-4], r8d
	jmp 219f
218:
	mov r10d, 0
	cmp r10, rcx
	je 220f
221:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 221b
220:
219:
217:
215:
213:
29:
	vzeroupper
	mov rdi, QWORD PTR [rsp+80]
	mov rsi, QWORD PTR [rsp+72]
	mov rdx, QWORD PTR [rsp+64]
	mov rcx, QWORD PTR [rsp+56]
	mov r8, QWORD PTR [rsp+48]
	mov r9, QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+24], rax
	call {vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_core}
	test eax, eax
	je 222f
	jmp 223f
222:
	mov rdi, QWORD PTR [rsp+112]
	mov rcx, QWORD PTR [rsp+104]
	xor eax, eax
	xor r10d, r10d
	cmp r10, rcx
	je 224f
225:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 225b
224:
223:
	pop r11
	.cfi_def_cfa_offset 88
	pop r11
	.cfi_def_cfa_offset 80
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
27:
	jmp 21b
26:
	sub rsp, 2624
	.cfi_def_cfa_offset 2632
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+2632]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+2640]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+2648]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+2656]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+2664]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+2672]
	mov QWORD PTR [rsp+48], rax
	mov rax, rsp
	add rax, 64
	mov QWORD PTR [rsp+56], rax
	push rdi
	.cfi_def_cfa_offset 2640
	push rsi
	.cfi_def_cfa_offset 2648
	push rdx
	.cfi_def_cfa_offset 2656
	push rcx
	.cfi_def_cfa_offset 2664
	push r8
	.cfi_def_cfa_offset 2672
	push r9
	.cfi_def_cfa_offset 2680
	push rax
	.cfi_def_cfa_offset 2688
	push rax
	.cfi_def_cfa_offset 2696
	push rax
	.cfi_def_cfa_offset 2704
	push rax
	.cfi_def_cfa_offset 2712
	push rax
	.cfi_def_cfa_offset 2720
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+48], rax
	call {vg_aes_gcm_open_split_prepared_vaes_vpclmul_avx512}
	test eax, eax
	je 226f
	jmp 227f
226:
	mov rdi, QWORD PTR [rsp+112]
	mov rcx, QWORD PTR [rsp+104]
	xor eax, eax
	xor r10d, r10d
	cmp r10, rcx
	je 228f
229:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 229b
228:
227:
	pop r11
	.cfi_def_cfa_offset 2712
	pop r11
	.cfi_def_cfa_offset 2704
	pop r11
	.cfi_def_cfa_offset 2696
	pop r11
	.cfi_def_cfa_offset 2688
	pop r11
	.cfi_def_cfa_offset 2680
	pop r11
	.cfi_def_cfa_offset 2672
	pop r11
	.cfi_def_cfa_offset 2664
	pop r11
	.cfi_def_cfa_offset 2656
	pop r11
	.cfi_def_cfa_offset 2648
	pop r11
	.cfi_def_cfa_offset 2640
	pop r11
	.cfi_def_cfa_offset 2632
	add rsp, 2624
	.cfi_def_cfa_offset 8
	jmp 27b
	.cfi_endproc
	.p2align 6
