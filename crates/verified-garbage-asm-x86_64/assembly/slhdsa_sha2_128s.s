// The functions of `src/slhdsa_sha2_128s.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_128s_keygen_shani:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	mov QWORD PTR [rcx+34080], rbx
	mov QWORD PTR [rcx+34088], rbp
	mov QWORD PTR [rcx+34096], r12
	mov QWORD PTR [rcx+34104], r13
	mov QWORD PTR [rcx+34112], r14
	mov QWORD PTR [rcx+34120], r15
	mov rbx, rcx
	mov r12, rsi
	mov r13, rdx
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rbx+3168], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [rbx+3176], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rbx+3200], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [rbx+3208], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [rbx+3232], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [rbx+3240], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3296], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3304], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3808], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3816], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3424], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3432], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+6016], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+6024], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3552], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3560], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+8224], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+8232], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3680], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3688], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+10432], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+10440], rax
	movabs rax, -4942790177982912921
	mov QWORD PTR [rbx+1600], rax
	movabs rax, -6534734903820487822
	mov QWORD PTR [rbx+1608], rax
	movabs rax, -7276294671082564993
	mov QWORD PTR [rbx+1616], rax
	movabs rax, 6620516960021240235
	mov QWORD PTR [rbx+1624], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+30560], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+30568], rax
	mov eax, 0
	mov QWORD PTR [rbx+30576], rax
	mov QWORD PTR [rbx+30584], rax
	mov QWORD PTR [rbx+30592], rax
	mov QWORD PTR [rbx+30600], rax
	mov QWORD PTR [rbx+30608], rax
	mov QWORD PTR [rbx+30616], rax
	mov rdi, rbx
	add rdi, 1600
	mov rsi, rbx
	add rsi, 30560
	mov edx, 1
	mov rcx, rbx
	add rcx, 30624
	call {vg_sha256_compress_shani}
	mov r10d, 6
	mov r9d, 0
	mov rax, r9
	bswap rax
	mov r11, rax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3312], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3316], eax
	mov QWORD PTR [rbx+3320], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3824], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3828], eax
	mov QWORD PTR [rbx+3832], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3440], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3444], eax
	mov QWORD PTR [rbx+3448], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6032], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+6036], eax
	mov QWORD PTR [rbx+6040], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3568], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3572], eax
	mov QWORD PTR [rbx+3576], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8240], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+8244], eax
	mov QWORD PTR [rbx+8248], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3696], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3700], eax
	mov QWORD PTR [rbx+3704], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10448], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+10452], eax
	mov QWORD PTR [rbx+10456], r11
	mov rdi, rbx
	mov esi, -1
	mov rdx, rbx
	add rdx, 31648
	call {vg_slhdsa_sha2_xmss_128s_shani}
	mov rax, QWORD PTR [rbx+30496]
	mov QWORD PTR [rbx+3264], rax
	mov rax, QWORD PTR [rbx+30504]
	mov QWORD PTR [rbx+3272], rax
	mov rax, QWORD PTR [rbx+3168]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [rbx+3176]
	mov QWORD PTR [r12+8], rax
	mov rax, QWORD PTR [rbx+3200]
	mov QWORD PTR [r12+16], rax
	mov rax, QWORD PTR [rbx+3208]
	mov QWORD PTR [r12+24], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [r12+32], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [r12+40], rax
	mov rax, QWORD PTR [rbx+3264]
	mov QWORD PTR [r12+48], rax
	mov rax, QWORD PTR [rbx+3272]
	mov QWORD PTR [r12+56], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [r13], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [r13+8], rax
	mov rax, QWORD PTR [rbx+3264]
	mov QWORD PTR [r13+16], rax
	mov rax, QWORD PTR [rbx+3272]
	mov QWORD PTR [r13+24], rax
	mov r15, QWORD PTR [rbx+34120]
	mov r14, QWORD PTR [rbx+34112]
	mov r13, QWORD PTR [rbx+34104]
	mov r12, QWORD PTR [rbx+34096]
	mov rbp, QWORD PTR [rbx+34088]
	mov rbx, QWORD PTR [rbx+34080]
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	mov QWORD PTR [rsp], r11
	sub rsp, 40
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 40
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_slhdsa_sha2_128s_sign_shani:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp+16], rax
	xor eax, eax
	cmp r8, 256
	jb 20f
	mov eax, 2
	jmp 21f
20:
	mov r10, QWORD PTR [rsp+8]
	mov r11, QWORD PTR [rsp+16]
	mov eax, 0
	push rdi
	.cfi_def_cfa_offset 48
	push rsi
	.cfi_def_cfa_offset 56
	push rdx
	.cfi_def_cfa_offset 64
	push rcx
	.cfi_def_cfa_offset 72
	push r8
	.cfi_def_cfa_offset 80
	push r10
	.cfi_def_cfa_offset 88
	push r9
	.cfi_def_cfa_offset 96
	push r11
	.cfi_def_cfa_offset 104
	push rax
	.cfi_def_cfa_offset 112
	mov BYTE PTR [rsp+1], r8b
	mov rdi, QWORD PTR [rsp+8]
	mov QWORD PTR [rdi+34080], rbx
	mov QWORD PTR [rdi+34088], rbp
	mov QWORD PTR [rdi+34096], r12
	mov QWORD PTR [rdi+34104], r13
	mov QWORD PTR [rdi+34112], r14
	mov QWORD PTR [rdi+34120], r15
	mov rbx, rdi
	mov rsi, QWORD PTR [rsp+64]
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3168], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3176], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rbx+3200], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rbx+3208], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rbx+3232], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rbx+3240], rax
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [rbx+3264], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rbx+3272], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3296], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3304], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3808], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3816], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3424], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3432], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+6016], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+6024], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3552], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3560], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+8224], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+8232], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3680], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3688], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+10432], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+10440], rax
	movabs rax, -4942790177982912921
	mov QWORD PTR [rbx+1600], rax
	movabs rax, -6534734903820487822
	mov QWORD PTR [rbx+1608], rax
	movabs rax, -7276294671082564993
	mov QWORD PTR [rbx+1616], rax
	movabs rax, 6620516960021240235
	mov QWORD PTR [rbx+1624], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+30560], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+30568], rax
	mov eax, 0
	mov QWORD PTR [rbx+30576], rax
	mov QWORD PTR [rbx+30584], rax
	mov QWORD PTR [rbx+30592], rax
	mov QWORD PTR [rbx+30600], rax
	mov QWORD PTR [rbx+30608], rax
	mov QWORD PTR [rbx+30616], rax
	mov rdi, rbx
	add rdi, 1600
	mov rsi, rbx
	add rsi, 30560
	mov edx, 1
	mov rcx, rbx
	add rcx, 30624
	call {vg_sha256_compress_shani}
	movabs rcx, 3906369333256140342
	mov rax, QWORD PTR [rbx+3200]
	xor rax, rcx
	mov QWORD PTR [rbx+38016], rax
	mov rax, QWORD PTR [rbx+3208]
	xor rax, rcx
	mov QWORD PTR [rbx+38024], rax
	mov QWORD PTR [rbx+38032], rcx
	mov QWORD PTR [rbx+38040], rcx
	mov QWORD PTR [rbx+38048], rcx
	mov QWORD PTR [rbx+38056], rcx
	mov QWORD PTR [rbx+38064], rcx
	mov QWORD PTR [rbx+38072], rcx
	mov rdi, rbx
	add rdi, 36864
	call {vg_sha256_init_core}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 0
	mov rdx, rbx
	add rdx, 38016
	mov ecx, 64
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 64
	mov rdx, QWORD PTR [rsp+16]
	mov ecx, 16
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 80
	mov rdx, rsp
	mov ecx, 2
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 82
	mov rdx, QWORD PTR [rsp+40]
	mov rcx, QWORD PTR [rsp+32]
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov rsi, QWORD PTR [rsp+32]
	add rsi, 82
	mov rdx, QWORD PTR [rsp+56]
	mov rcx, QWORD PTR [rsp+48]
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov rsi, QWORD PTR [rsp+32]
	add rsi, QWORD PTR [rsp+48]
	add rsi, 82
	mov rdx, rbx
	add rdx, 38080
	mov rcx, rbx
	add rcx, 36992
	call {vg_sha256_finalize_scratch_shani}
	movabs rcx, 6655295901103053916
	mov rax, QWORD PTR [rbx+3200]
	xor rax, rcx
	mov QWORD PTR [rbx+38016], rax
	mov rax, QWORD PTR [rbx+3208]
	xor rax, rcx
	mov QWORD PTR [rbx+38024], rax
	mov QWORD PTR [rbx+38032], rcx
	mov QWORD PTR [rbx+38040], rcx
	mov QWORD PTR [rbx+38048], rcx
	mov QWORD PTR [rbx+38056], rcx
	mov QWORD PTR [rbx+38064], rcx
	mov QWORD PTR [rbx+38072], rcx
	mov rdi, rbx
	add rdi, 36864
	call {vg_sha256_init_core}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 0
	mov rdx, rbx
	add rdx, 38016
	mov ecx, 64
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 64
	mov rdx, rbx
	add rdx, 38080
	mov ecx, 32
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 96
	mov rdx, QWORD PTR [rsp+24]
	mov rcx, rbx
	add rcx, 36992
	call {vg_sha256_finalize_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	call {vg_sha256_init_core}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 0
	mov rdx, QWORD PTR [rsp+24]
	mov ecx, 16
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 16
	mov rdx, rbx
	add rdx, 3232
	mov ecx, 16
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 32
	mov rdx, rbx
	add rdx, 3264
	mov ecx, 16
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 48
	mov rdx, rsp
	mov ecx, 2
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 50
	mov rdx, QWORD PTR [rsp+40]
	mov rcx, QWORD PTR [rsp+32]
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov rsi, QWORD PTR [rsp+32]
	add rsi, 50
	mov rdx, QWORD PTR [rsp+56]
	mov rcx, QWORD PTR [rsp+48]
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov rsi, QWORD PTR [rsp+32]
	add rsi, QWORD PTR [rsp+48]
	add rsi, 50
	mov rdx, rbx
	add rdx, 38144
	mov rcx, rbx
	add rcx, 36992
	call {vg_sha256_finalize_scratch_shani}
	mov rsi, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+38112], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+38120], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+38128], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+38136], rax
	mov eax, 0
	mov DWORD PTR [rbx+38176], eax
	mov rdi, rbx
	add rdi, 36864
	call {vg_sha256_init_core}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 0
	mov rdx, rbx
	add rdx, 38112
	mov ecx, 68
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 68
	mov rdx, rbx
	add rdx, 30304
	mov rcx, rbx
	add rcx, 36992
	call {vg_sha256_finalize_scratch_shani}
	mov rax, QWORD PTR [rbx+30325]
	bswap rax
	shr rax, 8
	shl rax, 10
	shr rax, 10
	mov QWORD PTR [rbx+34128], rax
	mov rax, QWORD PTR [rbx+30332]
	bswap rax
	shr rax, 48
	and rax, 511
	mov QWORD PTR [rbx+34136], rax
	mov r10d, 0
	mov r9, QWORD PTR [rbx+34128]
	mov rax, r9
	bswap rax
	mov r11, rax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3312], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3316], eax
	mov QWORD PTR [rbx+3320], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3824], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3828], eax
	mov QWORD PTR [rbx+3832], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3440], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3444], eax
	mov QWORD PTR [rbx+3448], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6032], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+6036], eax
	mov QWORD PTR [rbx+6040], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3568], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3572], eax
	mov QWORD PTR [rbx+3576], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8240], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+8244], eax
	mov QWORD PTR [rbx+8248], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3696], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3700], eax
	mov QWORD PTR [rbx+3704], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10448], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+10452], eax
	mov QWORD PTR [rbx+10456], r11
	mov rdi, rbx
	mov rsi, QWORD PTR [rsp+24]
	add rsi, 16
	mov rdx, QWORD PTR [rbx+34136]
	call {vg_slhdsa_sha2_fors_128s_shani}
	mov eax, 0
	mov QWORD PTR [rbx+34144], rax
	mov rax, QWORD PTR [rsp+24]
	add rax, 2928
	mov QWORD PTR [rbx+34152], rax
22:
	mov r10, QWORD PTR [rbx+34144]
	mov r9, QWORD PTR [rbx+34128]
	mov rax, r9
	bswap rax
	mov r11, rax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3312], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3316], eax
	mov QWORD PTR [rbx+3320], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3824], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3828], eax
	mov QWORD PTR [rbx+3832], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3440], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3444], eax
	mov QWORD PTR [rbx+3448], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6032], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+6036], eax
	mov QWORD PTR [rbx+6040], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3568], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3572], eax
	mov QWORD PTR [rbx+3576], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8240], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+8244], eax
	mov QWORD PTR [rbx+8248], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3696], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3700], eax
	mov QWORD PTR [rbx+3704], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10448], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+10452], eax
	mov QWORD PTR [rbx+10456], r11
	mov rdi, rbx
	mov rsi, QWORD PTR [rbx+34136]
	mov rdx, QWORD PTR [rbx+34152]
	call {vg_slhdsa_sha2_xmss_128s_shani}
	mov rax, QWORD PTR [rbx+34152]
	add rax, 704
	mov QWORD PTR [rbx+34152], rax
	mov rax, QWORD PTR [rbx+34128]
	mov rcx, rax
	and rcx, 511
	mov QWORD PTR [rbx+34136], rcx
	shr rax, 9
	mov QWORD PTR [rbx+34128], rax
	mov rax, QWORD PTR [rbx+34144]
	add rax, 1
	mov QWORD PTR [rbx+34144], rax
	cmp rax, 7
	jne 22b
	mov r15, QWORD PTR [rbx+34120]
	mov r14, QWORD PTR [rbx+34112]
	mov r13, QWORD PTR [rbx+34104]
	mov r12, QWORD PTR [rbx+34096]
	mov rbp, QWORD PTR [rbx+34088]
	mov rbx, QWORD PTR [rbx+34080]
	mov eax, 1
	pop r11
	.cfi_def_cfa_offset 104
	pop r11
	.cfi_def_cfa_offset 96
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
21:
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 112
	.cfi_def_cfa_offset 160
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 160
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 112
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_slhdsa_sha2_128s_sign_deterministic_shani:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	sub rsp, 16
	.cfi_def_cfa_offset 56
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 56
	mov rax, QWORD PTR [rsp+24]
	mov QWORD PTR [rsp+8], rax
	mov QWORD PTR [rsp], r9
	mov r9, rdi
	add r9, 32
	call {vg_slhdsa_sha2_128s_sign_shani}
	add rsp, 16
	.cfi_def_cfa_offset 40
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 168
	.cfi_def_cfa_offset 216
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 216
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 168
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_slhdsa_sha2_128s_verify_shani:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp+16], rax
	xor eax, eax
	mov r10, QWORD PTR [rsp+8]
	mov r11, QWORD PTR [rsp+16]
	mov eax, 0
	cmp r8, 256
	jb 20f
	jmp 21f
20:
	cmp r10, 7856
	je 22f
	jmp 23f
22:
	push rdi
	.cfi_def_cfa_offset 48
	push rsi
	.cfi_def_cfa_offset 56
	push rdx
	.cfi_def_cfa_offset 64
	push rcx
	.cfi_def_cfa_offset 72
	push r8
	.cfi_def_cfa_offset 80
	push r10
	.cfi_def_cfa_offset 88
	push r9
	.cfi_def_cfa_offset 96
	push r11
	.cfi_def_cfa_offset 104
	push rax
	.cfi_def_cfa_offset 112
	mov BYTE PTR [rsp+1], r8b
	mov rdi, QWORD PTR [rsp+8]
	mov rsi, QWORD PTR [rsp+64]
	mov QWORD PTR [rdi+34080], rbx
	mov QWORD PTR [rdi+34088], rbp
	mov QWORD PTR [rdi+34096], r12
	mov QWORD PTR [rdi+34104], r13
	mov QWORD PTR [rdi+34112], r14
	mov QWORD PTR [rdi+34120], r15
	mov rbx, rdi
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3232], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3240], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rbx+3264], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rbx+3272], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3296], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3304], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3808], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3816], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3424], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3432], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+6016], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+6024], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3552], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3560], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+8224], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+8232], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3680], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3688], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+10432], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+10440], rax
	movabs rax, -4942790177982912921
	mov QWORD PTR [rbx+1600], rax
	movabs rax, -6534734903820487822
	mov QWORD PTR [rbx+1608], rax
	movabs rax, -7276294671082564993
	mov QWORD PTR [rbx+1616], rax
	movabs rax, 6620516960021240235
	mov QWORD PTR [rbx+1624], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+30560], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+30568], rax
	mov eax, 0
	mov QWORD PTR [rbx+30576], rax
	mov QWORD PTR [rbx+30584], rax
	mov QWORD PTR [rbx+30592], rax
	mov QWORD PTR [rbx+30600], rax
	mov QWORD PTR [rbx+30608], rax
	mov QWORD PTR [rbx+30616], rax
	mov rdi, rbx
	add rdi, 1600
	mov rsi, rbx
	add rsi, 30560
	mov edx, 1
	mov rcx, rbx
	add rcx, 30624
	call {vg_sha256_compress_shani}
	mov rdi, rbx
	add rdi, 36864
	call {vg_sha256_init_core}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 0
	mov rdx, QWORD PTR [rsp+16]
	mov ecx, 16
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 16
	mov rdx, rbx
	add rdx, 3232
	mov ecx, 16
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 32
	mov rdx, rbx
	add rdx, 3264
	mov ecx, 16
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 48
	mov rdx, rsp
	mov ecx, 2
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 50
	mov rdx, QWORD PTR [rsp+40]
	mov rcx, QWORD PTR [rsp+32]
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov rsi, QWORD PTR [rsp+32]
	add rsi, 50
	mov rdx, QWORD PTR [rsp+56]
	mov rcx, QWORD PTR [rsp+48]
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov rsi, QWORD PTR [rsp+32]
	add rsi, QWORD PTR [rsp+48]
	add rsi, 50
	mov rdx, rbx
	add rdx, 38144
	mov rcx, rbx
	add rcx, 36992
	call {vg_sha256_finalize_scratch_shani}
	mov rsi, QWORD PTR [rsp+16]
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+38112], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+38120], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+38128], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+38136], rax
	mov eax, 0
	mov DWORD PTR [rbx+38176], eax
	mov rdi, rbx
	add rdi, 36864
	call {vg_sha256_init_core}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 0
	mov rdx, rbx
	add rdx, 38112
	mov ecx, 68
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch_shani}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 68
	mov rdx, rbx
	add rdx, 30304
	mov rcx, rbx
	add rcx, 36992
	call {vg_sha256_finalize_scratch_shani}
	mov rax, QWORD PTR [rbx+30325]
	bswap rax
	shr rax, 8
	shl rax, 10
	shr rax, 10
	mov QWORD PTR [rbx+34128], rax
	mov rax, QWORD PTR [rbx+30332]
	bswap rax
	shr rax, 48
	and rax, 511
	mov QWORD PTR [rbx+34136], rax
	mov r10d, 0
	mov r9, QWORD PTR [rbx+34128]
	mov rax, r9
	bswap rax
	mov r11, rax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3312], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3316], eax
	mov QWORD PTR [rbx+3320], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3824], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3828], eax
	mov QWORD PTR [rbx+3832], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3440], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3444], eax
	mov QWORD PTR [rbx+3448], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6032], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+6036], eax
	mov QWORD PTR [rbx+6040], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3568], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3572], eax
	mov QWORD PTR [rbx+3576], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8240], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+8244], eax
	mov QWORD PTR [rbx+8248], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3696], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3700], eax
	mov QWORD PTR [rbx+3704], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10448], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+10452], eax
	mov QWORD PTR [rbx+10456], r11
	mov rdi, rbx
	mov rsi, QWORD PTR [rsp+16]
	add rsi, 16
	mov rdx, QWORD PTR [rbx+34136]
	call {vg_slhdsa_sha2_forspk_128s_shani}
	mov eax, 0
	mov QWORD PTR [rbx+34144], rax
	mov rax, QWORD PTR [rsp+16]
	add rax, 2928
	mov QWORD PTR [rbx+34152], rax
24:
	mov r10, QWORD PTR [rbx+34144]
	mov r9, QWORD PTR [rbx+34128]
	mov rax, r9
	bswap rax
	mov r11, rax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3312], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3316], eax
	mov QWORD PTR [rbx+3320], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3824], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3828], eax
	mov QWORD PTR [rbx+3832], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3440], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3444], eax
	mov QWORD PTR [rbx+3448], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6032], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+6036], eax
	mov QWORD PTR [rbx+6040], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3568], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3572], eax
	mov QWORD PTR [rbx+3576], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8240], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+8244], eax
	mov QWORD PTR [rbx+8248], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3696], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3700], eax
	mov QWORD PTR [rbx+3704], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10448], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+10452], eax
	mov QWORD PTR [rbx+10456], r11
	mov rdi, rbx
	mov rsi, QWORD PTR [rbx+34136]
	mov rdx, QWORD PTR [rbx+34152]
	call {vg_slhdsa_sha2_xmsspk_128s_shani}
	mov rax, QWORD PTR [rbx+34152]
	add rax, 704
	mov QWORD PTR [rbx+34152], rax
	mov rax, QWORD PTR [rbx+34128]
	mov rcx, rax
	and rcx, 511
	mov QWORD PTR [rbx+34136], rcx
	shr rax, 9
	mov QWORD PTR [rbx+34128], rax
	mov rax, QWORD PTR [rbx+34144]
	add rax, 1
	mov QWORD PTR [rbx+34144], rax
	cmp rax, 7
	jne 24b
	mov eax, 0
	mov rcx, QWORD PTR [rbx+30496]
	xor rcx, QWORD PTR [rbx+3264]
	or rax, rcx
	mov rcx, QWORD PTR [rbx+30504]
	xor rcx, QWORD PTR [rbx+3272]
	or rax, rcx
	test rax, rax
	je 25f
	mov eax, 0
	jmp 26f
25:
	mov eax, 1
26:
	mov r10, rax
	mov r15, QWORD PTR [rbx+34120]
	mov r14, QWORD PTR [rbx+34112]
	mov r13, QWORD PTR [rbx+34104]
	mov r12, QWORD PTR [rbx+34096]
	mov rbp, QWORD PTR [rbx+34088]
	mov rbx, QWORD PTR [rbx+34080]
	mov rax, r10
	pop r11
	.cfi_def_cfa_offset 104
	pop r11
	.cfi_def_cfa_offset 96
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
23:
21:
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 104
	.cfi_def_cfa_offset 152
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 152
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 104
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_slhdsa_sha2_128s_keygen:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	mov QWORD PTR [rcx+34080], rbx
	mov QWORD PTR [rcx+34088], rbp
	mov QWORD PTR [rcx+34096], r12
	mov QWORD PTR [rcx+34104], r13
	mov QWORD PTR [rcx+34112], r14
	mov QWORD PTR [rcx+34120], r15
	mov rbx, rcx
	mov r12, rsi
	mov r13, rdx
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rbx+3168], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [rbx+3176], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rbx+3200], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [rbx+3208], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [rbx+3232], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [rbx+3240], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3296], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3304], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3808], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3816], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3424], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3432], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+6016], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+6024], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3552], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3560], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+8224], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+8232], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3680], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3688], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+10432], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+10440], rax
	movabs rax, -4942790177982912921
	mov QWORD PTR [rbx+1600], rax
	movabs rax, -6534734903820487822
	mov QWORD PTR [rbx+1608], rax
	movabs rax, -7276294671082564993
	mov QWORD PTR [rbx+1616], rax
	movabs rax, 6620516960021240235
	mov QWORD PTR [rbx+1624], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+30560], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+30568], rax
	mov eax, 0
	mov QWORD PTR [rbx+30576], rax
	mov QWORD PTR [rbx+30584], rax
	mov QWORD PTR [rbx+30592], rax
	mov QWORD PTR [rbx+30600], rax
	mov QWORD PTR [rbx+30608], rax
	mov QWORD PTR [rbx+30616], rax
	mov rdi, rbx
	add rdi, 1600
	mov rsi, rbx
	add rsi, 30560
	mov edx, 1
	mov rcx, rbx
	add rcx, 30624
	call {vg_sha256_compress}
	mov r10d, 6
	mov r9d, 0
	mov rax, r9
	bswap rax
	mov r11, rax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3312], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3316], eax
	mov QWORD PTR [rbx+3320], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3824], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3828], eax
	mov QWORD PTR [rbx+3832], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3440], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3444], eax
	mov QWORD PTR [rbx+3448], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6032], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+6036], eax
	mov QWORD PTR [rbx+6040], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3568], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3572], eax
	mov QWORD PTR [rbx+3576], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8240], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+8244], eax
	mov QWORD PTR [rbx+8248], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3696], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3700], eax
	mov QWORD PTR [rbx+3704], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10448], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+10452], eax
	mov QWORD PTR [rbx+10456], r11
	mov rdi, rbx
	mov esi, -1
	mov rdx, rbx
	add rdx, 31648
	call {vg_slhdsa_sha2_xmss_128s}
	mov rax, QWORD PTR [rbx+30496]
	mov QWORD PTR [rbx+3264], rax
	mov rax, QWORD PTR [rbx+30504]
	mov QWORD PTR [rbx+3272], rax
	mov rax, QWORD PTR [rbx+3168]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [rbx+3176]
	mov QWORD PTR [r12+8], rax
	mov rax, QWORD PTR [rbx+3200]
	mov QWORD PTR [r12+16], rax
	mov rax, QWORD PTR [rbx+3208]
	mov QWORD PTR [r12+24], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [r12+32], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [r12+40], rax
	mov rax, QWORD PTR [rbx+3264]
	mov QWORD PTR [r12+48], rax
	mov rax, QWORD PTR [rbx+3272]
	mov QWORD PTR [r12+56], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [r13], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [r13+8], rax
	mov rax, QWORD PTR [rbx+3264]
	mov QWORD PTR [r13+16], rax
	mov rax, QWORD PTR [rbx+3272]
	mov QWORD PTR [r13+24], rax
	mov r15, QWORD PTR [rbx+34120]
	mov r14, QWORD PTR [rbx+34112]
	mov r13, QWORD PTR [rbx+34104]
	mov r12, QWORD PTR [rbx+34096]
	mov rbp, QWORD PTR [rbx+34088]
	mov rbx, QWORD PTR [rbx+34080]
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	mov QWORD PTR [rsp], r11
	sub rsp, 40
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 40
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_slhdsa_sha2_128s_sign:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp+16], rax
	xor eax, eax
	cmp r8, 256
	jb 20f
	mov eax, 2
	jmp 21f
20:
	mov r10, QWORD PTR [rsp+8]
	mov r11, QWORD PTR [rsp+16]
	mov eax, 0
	push rdi
	.cfi_def_cfa_offset 48
	push rsi
	.cfi_def_cfa_offset 56
	push rdx
	.cfi_def_cfa_offset 64
	push rcx
	.cfi_def_cfa_offset 72
	push r8
	.cfi_def_cfa_offset 80
	push r10
	.cfi_def_cfa_offset 88
	push r9
	.cfi_def_cfa_offset 96
	push r11
	.cfi_def_cfa_offset 104
	push rax
	.cfi_def_cfa_offset 112
	mov BYTE PTR [rsp+1], r8b
	mov rdi, QWORD PTR [rsp+8]
	mov QWORD PTR [rdi+34080], rbx
	mov QWORD PTR [rdi+34088], rbp
	mov QWORD PTR [rdi+34096], r12
	mov QWORD PTR [rdi+34104], r13
	mov QWORD PTR [rdi+34112], r14
	mov QWORD PTR [rdi+34120], r15
	mov rbx, rdi
	mov rsi, QWORD PTR [rsp+64]
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3168], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3176], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rbx+3200], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rbx+3208], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rbx+3232], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rbx+3240], rax
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [rbx+3264], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rbx+3272], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3296], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3304], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3808], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3816], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3424], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3432], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+6016], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+6024], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3552], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3560], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+8224], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+8232], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3680], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3688], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+10432], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+10440], rax
	movabs rax, -4942790177982912921
	mov QWORD PTR [rbx+1600], rax
	movabs rax, -6534734903820487822
	mov QWORD PTR [rbx+1608], rax
	movabs rax, -7276294671082564993
	mov QWORD PTR [rbx+1616], rax
	movabs rax, 6620516960021240235
	mov QWORD PTR [rbx+1624], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+30560], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+30568], rax
	mov eax, 0
	mov QWORD PTR [rbx+30576], rax
	mov QWORD PTR [rbx+30584], rax
	mov QWORD PTR [rbx+30592], rax
	mov QWORD PTR [rbx+30600], rax
	mov QWORD PTR [rbx+30608], rax
	mov QWORD PTR [rbx+30616], rax
	mov rdi, rbx
	add rdi, 1600
	mov rsi, rbx
	add rsi, 30560
	mov edx, 1
	mov rcx, rbx
	add rcx, 30624
	call {vg_sha256_compress}
	movabs rcx, 3906369333256140342
	mov rax, QWORD PTR [rbx+3200]
	xor rax, rcx
	mov QWORD PTR [rbx+38016], rax
	mov rax, QWORD PTR [rbx+3208]
	xor rax, rcx
	mov QWORD PTR [rbx+38024], rax
	mov QWORD PTR [rbx+38032], rcx
	mov QWORD PTR [rbx+38040], rcx
	mov QWORD PTR [rbx+38048], rcx
	mov QWORD PTR [rbx+38056], rcx
	mov QWORD PTR [rbx+38064], rcx
	mov QWORD PTR [rbx+38072], rcx
	mov rdi, rbx
	add rdi, 36864
	call {vg_sha256_init_core}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 0
	mov rdx, rbx
	add rdx, 38016
	mov ecx, 64
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 64
	mov rdx, QWORD PTR [rsp+16]
	mov ecx, 16
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 80
	mov rdx, rsp
	mov ecx, 2
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 82
	mov rdx, QWORD PTR [rsp+40]
	mov rcx, QWORD PTR [rsp+32]
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov rsi, QWORD PTR [rsp+32]
	add rsi, 82
	mov rdx, QWORD PTR [rsp+56]
	mov rcx, QWORD PTR [rsp+48]
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov rsi, QWORD PTR [rsp+32]
	add rsi, QWORD PTR [rsp+48]
	add rsi, 82
	mov rdx, rbx
	add rdx, 38080
	mov rcx, rbx
	add rcx, 36992
	call {vg_sha256_finalize_scratch}
	movabs rcx, 6655295901103053916
	mov rax, QWORD PTR [rbx+3200]
	xor rax, rcx
	mov QWORD PTR [rbx+38016], rax
	mov rax, QWORD PTR [rbx+3208]
	xor rax, rcx
	mov QWORD PTR [rbx+38024], rax
	mov QWORD PTR [rbx+38032], rcx
	mov QWORD PTR [rbx+38040], rcx
	mov QWORD PTR [rbx+38048], rcx
	mov QWORD PTR [rbx+38056], rcx
	mov QWORD PTR [rbx+38064], rcx
	mov QWORD PTR [rbx+38072], rcx
	mov rdi, rbx
	add rdi, 36864
	call {vg_sha256_init_core}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 0
	mov rdx, rbx
	add rdx, 38016
	mov ecx, 64
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 64
	mov rdx, rbx
	add rdx, 38080
	mov ecx, 32
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 96
	mov rdx, QWORD PTR [rsp+24]
	mov rcx, rbx
	add rcx, 36992
	call {vg_sha256_finalize_scratch}
	mov rdi, rbx
	add rdi, 36864
	call {vg_sha256_init_core}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 0
	mov rdx, QWORD PTR [rsp+24]
	mov ecx, 16
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 16
	mov rdx, rbx
	add rdx, 3232
	mov ecx, 16
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 32
	mov rdx, rbx
	add rdx, 3264
	mov ecx, 16
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 48
	mov rdx, rsp
	mov ecx, 2
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 50
	mov rdx, QWORD PTR [rsp+40]
	mov rcx, QWORD PTR [rsp+32]
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov rsi, QWORD PTR [rsp+32]
	add rsi, 50
	mov rdx, QWORD PTR [rsp+56]
	mov rcx, QWORD PTR [rsp+48]
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov rsi, QWORD PTR [rsp+32]
	add rsi, QWORD PTR [rsp+48]
	add rsi, 50
	mov rdx, rbx
	add rdx, 38144
	mov rcx, rbx
	add rcx, 36992
	call {vg_sha256_finalize_scratch}
	mov rsi, QWORD PTR [rsp+24]
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+38112], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+38120], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+38128], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+38136], rax
	mov eax, 0
	mov DWORD PTR [rbx+38176], eax
	mov rdi, rbx
	add rdi, 36864
	call {vg_sha256_init_core}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 0
	mov rdx, rbx
	add rdx, 38112
	mov ecx, 68
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 68
	mov rdx, rbx
	add rdx, 30304
	mov rcx, rbx
	add rcx, 36992
	call {vg_sha256_finalize_scratch}
	mov rax, QWORD PTR [rbx+30325]
	bswap rax
	shr rax, 8
	shl rax, 10
	shr rax, 10
	mov QWORD PTR [rbx+34128], rax
	mov rax, QWORD PTR [rbx+30332]
	bswap rax
	shr rax, 48
	and rax, 511
	mov QWORD PTR [rbx+34136], rax
	mov r10d, 0
	mov r9, QWORD PTR [rbx+34128]
	mov rax, r9
	bswap rax
	mov r11, rax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3312], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3316], eax
	mov QWORD PTR [rbx+3320], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3824], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3828], eax
	mov QWORD PTR [rbx+3832], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3440], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3444], eax
	mov QWORD PTR [rbx+3448], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6032], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+6036], eax
	mov QWORD PTR [rbx+6040], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3568], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3572], eax
	mov QWORD PTR [rbx+3576], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8240], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+8244], eax
	mov QWORD PTR [rbx+8248], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3696], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3700], eax
	mov QWORD PTR [rbx+3704], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10448], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+10452], eax
	mov QWORD PTR [rbx+10456], r11
	mov rdi, rbx
	mov rsi, QWORD PTR [rsp+24]
	add rsi, 16
	mov rdx, QWORD PTR [rbx+34136]
	call {vg_slhdsa_sha2_fors_128s}
	mov eax, 0
	mov QWORD PTR [rbx+34144], rax
	mov rax, QWORD PTR [rsp+24]
	add rax, 2928
	mov QWORD PTR [rbx+34152], rax
22:
	mov r10, QWORD PTR [rbx+34144]
	mov r9, QWORD PTR [rbx+34128]
	mov rax, r9
	bswap rax
	mov r11, rax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3312], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3316], eax
	mov QWORD PTR [rbx+3320], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3824], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3828], eax
	mov QWORD PTR [rbx+3832], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3440], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3444], eax
	mov QWORD PTR [rbx+3448], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6032], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+6036], eax
	mov QWORD PTR [rbx+6040], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3568], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3572], eax
	mov QWORD PTR [rbx+3576], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8240], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+8244], eax
	mov QWORD PTR [rbx+8248], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3696], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3700], eax
	mov QWORD PTR [rbx+3704], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10448], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+10452], eax
	mov QWORD PTR [rbx+10456], r11
	mov rdi, rbx
	mov rsi, QWORD PTR [rbx+34136]
	mov rdx, QWORD PTR [rbx+34152]
	call {vg_slhdsa_sha2_xmss_128s}
	mov rax, QWORD PTR [rbx+34152]
	add rax, 704
	mov QWORD PTR [rbx+34152], rax
	mov rax, QWORD PTR [rbx+34128]
	mov rcx, rax
	and rcx, 511
	mov QWORD PTR [rbx+34136], rcx
	shr rax, 9
	mov QWORD PTR [rbx+34128], rax
	mov rax, QWORD PTR [rbx+34144]
	add rax, 1
	mov QWORD PTR [rbx+34144], rax
	cmp rax, 7
	jne 22b
	mov r15, QWORD PTR [rbx+34120]
	mov r14, QWORD PTR [rbx+34112]
	mov r13, QWORD PTR [rbx+34104]
	mov r12, QWORD PTR [rbx+34096]
	mov rbp, QWORD PTR [rbx+34088]
	mov rbx, QWORD PTR [rbx+34080]
	mov eax, 1
	pop r11
	.cfi_def_cfa_offset 104
	pop r11
	.cfi_def_cfa_offset 96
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
21:
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 112
	.cfi_def_cfa_offset 160
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 160
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 112
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_slhdsa_sha2_128s_sign_deterministic:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	sub rsp, 16
	.cfi_def_cfa_offset 56
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 56
	mov rax, QWORD PTR [rsp+24]
	mov QWORD PTR [rsp+8], rax
	mov QWORD PTR [rsp], r9
	mov r9, rdi
	add r9, 32
	call {vg_slhdsa_sha2_128s_sign}
	add rsp, 16
	.cfi_def_cfa_offset 40
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 168
	.cfi_def_cfa_offset 216
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 216
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 168
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_slhdsa_sha2_128s_verify:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+48]
	mov QWORD PTR [rsp+16], rax
	xor eax, eax
	mov r10, QWORD PTR [rsp+8]
	mov r11, QWORD PTR [rsp+16]
	mov eax, 0
	cmp r8, 256
	jb 20f
	jmp 21f
20:
	cmp r10, 7856
	je 22f
	jmp 23f
22:
	push rdi
	.cfi_def_cfa_offset 48
	push rsi
	.cfi_def_cfa_offset 56
	push rdx
	.cfi_def_cfa_offset 64
	push rcx
	.cfi_def_cfa_offset 72
	push r8
	.cfi_def_cfa_offset 80
	push r10
	.cfi_def_cfa_offset 88
	push r9
	.cfi_def_cfa_offset 96
	push r11
	.cfi_def_cfa_offset 104
	push rax
	.cfi_def_cfa_offset 112
	mov BYTE PTR [rsp+1], r8b
	mov rdi, QWORD PTR [rsp+8]
	mov rsi, QWORD PTR [rsp+64]
	mov QWORD PTR [rdi+34080], rbx
	mov QWORD PTR [rdi+34088], rbp
	mov QWORD PTR [rdi+34096], r12
	mov QWORD PTR [rdi+34104], r13
	mov QWORD PTR [rdi+34112], r14
	mov QWORD PTR [rdi+34120], r15
	mov rbx, rdi
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3232], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3240], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rbx+3264], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rbx+3272], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3296], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3304], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3808], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3816], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3424], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3432], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+6016], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+6024], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3552], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3560], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+8224], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+8232], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+3680], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+3688], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+10432], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+10440], rax
	movabs rax, -4942790177982912921
	mov QWORD PTR [rbx+1600], rax
	movabs rax, -6534734903820487822
	mov QWORD PTR [rbx+1608], rax
	movabs rax, -7276294671082564993
	mov QWORD PTR [rbx+1616], rax
	movabs rax, 6620516960021240235
	mov QWORD PTR [rbx+1624], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+30560], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+30568], rax
	mov eax, 0
	mov QWORD PTR [rbx+30576], rax
	mov QWORD PTR [rbx+30584], rax
	mov QWORD PTR [rbx+30592], rax
	mov QWORD PTR [rbx+30600], rax
	mov QWORD PTR [rbx+30608], rax
	mov QWORD PTR [rbx+30616], rax
	mov rdi, rbx
	add rdi, 1600
	mov rsi, rbx
	add rsi, 30560
	mov edx, 1
	mov rcx, rbx
	add rcx, 30624
	call {vg_sha256_compress}
	mov rdi, rbx
	add rdi, 36864
	call {vg_sha256_init_core}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 0
	mov rdx, QWORD PTR [rsp+16]
	mov ecx, 16
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 16
	mov rdx, rbx
	add rdx, 3232
	mov ecx, 16
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 32
	mov rdx, rbx
	add rdx, 3264
	mov ecx, 16
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 48
	mov rdx, rsp
	mov ecx, 2
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 50
	mov rdx, QWORD PTR [rsp+40]
	mov rcx, QWORD PTR [rsp+32]
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov rsi, QWORD PTR [rsp+32]
	add rsi, 50
	mov rdx, QWORD PTR [rsp+56]
	mov rcx, QWORD PTR [rsp+48]
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov rsi, QWORD PTR [rsp+32]
	add rsi, QWORD PTR [rsp+48]
	add rsi, 50
	mov rdx, rbx
	add rdx, 38144
	mov rcx, rbx
	add rcx, 36992
	call {vg_sha256_finalize_scratch}
	mov rsi, QWORD PTR [rsp+16]
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+38112], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+38120], rax
	mov rax, QWORD PTR [rbx+3232]
	mov QWORD PTR [rbx+38128], rax
	mov rax, QWORD PTR [rbx+3240]
	mov QWORD PTR [rbx+38136], rax
	mov eax, 0
	mov DWORD PTR [rbx+38176], eax
	mov rdi, rbx
	add rdi, 36864
	call {vg_sha256_init_core}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 0
	mov rdx, rbx
	add rdx, 38112
	mov ecx, 68
	mov r8, rbx
	add r8, 36992
	call {vg_sha256_update_scratch}
	mov rdi, rbx
	add rdi, 36864
	mov esi, 68
	mov rdx, rbx
	add rdx, 30304
	mov rcx, rbx
	add rcx, 36992
	call {vg_sha256_finalize_scratch}
	mov rax, QWORD PTR [rbx+30325]
	bswap rax
	shr rax, 8
	shl rax, 10
	shr rax, 10
	mov QWORD PTR [rbx+34128], rax
	mov rax, QWORD PTR [rbx+30332]
	bswap rax
	shr rax, 48
	and rax, 511
	mov QWORD PTR [rbx+34136], rax
	mov r10d, 0
	mov r9, QWORD PTR [rbx+34128]
	mov rax, r9
	bswap rax
	mov r11, rax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3312], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3316], eax
	mov QWORD PTR [rbx+3320], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3824], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3828], eax
	mov QWORD PTR [rbx+3832], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3440], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3444], eax
	mov QWORD PTR [rbx+3448], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6032], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+6036], eax
	mov QWORD PTR [rbx+6040], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3568], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3572], eax
	mov QWORD PTR [rbx+3576], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8240], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+8244], eax
	mov QWORD PTR [rbx+8248], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3696], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3700], eax
	mov QWORD PTR [rbx+3704], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10448], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+10452], eax
	mov QWORD PTR [rbx+10456], r11
	mov rdi, rbx
	mov rsi, QWORD PTR [rsp+16]
	add rsi, 16
	mov rdx, QWORD PTR [rbx+34136]
	call {vg_slhdsa_sha2_forspk_128s}
	mov eax, 0
	mov QWORD PTR [rbx+34144], rax
	mov rax, QWORD PTR [rsp+16]
	add rax, 2928
	mov QWORD PTR [rbx+34152], rax
24:
	mov r10, QWORD PTR [rbx+34144]
	mov r9, QWORD PTR [rbx+34128]
	mov rax, r9
	bswap rax
	mov r11, rax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3312], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3316], eax
	mov QWORD PTR [rbx+3320], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3824], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3828], eax
	mov QWORD PTR [rbx+3832], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3440], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3444], eax
	mov QWORD PTR [rbx+3448], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6032], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+6036], eax
	mov QWORD PTR [rbx+6040], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3568], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3572], eax
	mov QWORD PTR [rbx+3576], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8240], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+8244], eax
	mov QWORD PTR [rbx+8248], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3696], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3700], eax
	mov QWORD PTR [rbx+3704], r11
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10448], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+10452], eax
	mov QWORD PTR [rbx+10456], r11
	mov rdi, rbx
	mov rsi, QWORD PTR [rbx+34136]
	mov rdx, QWORD PTR [rbx+34152]
	call {vg_slhdsa_sha2_xmsspk_128s}
	mov rax, QWORD PTR [rbx+34152]
	add rax, 704
	mov QWORD PTR [rbx+34152], rax
	mov rax, QWORD PTR [rbx+34128]
	mov rcx, rax
	and rcx, 511
	mov QWORD PTR [rbx+34136], rcx
	shr rax, 9
	mov QWORD PTR [rbx+34128], rax
	mov rax, QWORD PTR [rbx+34144]
	add rax, 1
	mov QWORD PTR [rbx+34144], rax
	cmp rax, 7
	jne 24b
	mov eax, 0
	mov rcx, QWORD PTR [rbx+30496]
	xor rcx, QWORD PTR [rbx+3264]
	or rax, rcx
	mov rcx, QWORD PTR [rbx+30504]
	xor rcx, QWORD PTR [rbx+3272]
	or rax, rcx
	test rax, rax
	je 25f
	mov eax, 0
	jmp 26f
25:
	mov eax, 1
26:
	mov r10, rax
	mov r15, QWORD PTR [rbx+34120]
	mov r14, QWORD PTR [rbx+34112]
	mov r13, QWORD PTR [rbx+34104]
	mov r12, QWORD PTR [rbx+34096]
	mov rbp, QWORD PTR [rbx+34088]
	mov rbx, QWORD PTR [rbx+34080]
	mov rax, r10
	pop r11
	.cfi_def_cfa_offset 104
	pop r11
	.cfi_def_cfa_offset 96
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
23:
21:
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 104
	.cfi_def_cfa_offset 152
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 152
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 104
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_slhdsa_sha2_128s_public_key:
	.cfi_startproc
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+48]
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+56]
	mov QWORD PTR [rsi+24], rax
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	ret
	.cfi_endproc
	.p2align 6
