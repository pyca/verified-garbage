// The functions of `src/ed448.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_public_key_adx:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	push rdi
	.cfi_def_cfa_offset 24
	push rsi
	.cfi_def_cfa_offset 32
	push rdx
	.cfi_def_cfa_offset 40
	push rax
	.cfi_def_cfa_offset 48
	push rax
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
	push rax
	.cfi_def_cfa_offset 104
	mov rdi, QWORD PTR [rsp+64]
	xor eax, eax
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], rax
	mov QWORD PTR [rdi+16], rax
	mov QWORD PTR [rdi+24], rax
	mov QWORD PTR [rdi+32], rax
	mov QWORD PTR [rdi+40], rax
	mov QWORD PTR [rdi+48], rax
	mov QWORD PTR [rdi+56], rax
	mov QWORD PTR [rdi+64], rax
	mov QWORD PTR [rdi+72], rax
	mov QWORD PTR [rdi+80], rax
	mov QWORD PTR [rdi+88], rax
	mov QWORD PTR [rdi+96], rax
	mov QWORD PTR [rdi+104], rax
	mov QWORD PTR [rdi+112], rax
	mov QWORD PTR [rdi+120], rax
	mov QWORD PTR [rdi+128], rax
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+184], rax
	mov QWORD PTR [rdi+192], rax
	mov rdi, QWORD PTR [rsp+64]
	mov esi, 136
	xor edx, edx
	mov rcx, QWORD PTR [rsp+72]
	mov r8d, 57
	mov r9, QWORD PTR [rsp+64]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+64]
	mov esi, 136
	mov edx, 57
	mov ecx, 31
	mov r8, QWORD PTR [rsp+64]
	add r8, 256
	call {vg_keccak_pad_scratch}
	mov rdi, QWORD PTR [rsp+64]
	mov esi, 136
	xor edx, edx
	mov rcx, QWORD PTR [rsp+64]
	add rcx, 1024
	mov r8d, 114
	mov r9, QWORD PTR [rsp+64]
	add r9, 256
	call {vg_keccak_squeeze_scratch}
	mov rdx, QWORD PTR [rsp+64]
	mov r8, QWORD PTR [rdx+1024]
	mov r9, QWORD PTR [rdx+1032]
	mov r10, QWORD PTR [rdx+1040]
	mov r11, QWORD PTR [rdx+1048]
	mov rax, QWORD PTR [rdx+1056]
	mov rcx, QWORD PTR [rdx+1064]
	mov rsi, QWORD PTR [rdx+1072]
	and r8, -4
	movabs rdi, -9223372036854775808
	or rsi, rdi
	xor edi, edi
	mov QWORD PTR [rsp], r8
	mov QWORD PTR [rsp+8], r9
	mov QWORD PTR [rsp+16], r10
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], rax
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+48], rsi
	mov QWORD PTR [rsp+56], rdi
	mov rdi, QWORD PTR [rsp+80]
	mov rsi, rsp
	mov rdx, QWORD PTR [rsp+64]
	call {vg_ed448_scalar_base_adx}
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor eax, eax
	xor ecx, ecx
	xor esi, esi
	xor edi, edi
	mov QWORD PTR [rsp], r8
	mov QWORD PTR [rsp+8], r9
	mov QWORD PTR [rsp+16], r10
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], rax
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+48], rsi
	mov QWORD PTR [rsp+56], rdi
	pop rax
	.cfi_def_cfa_offset 96
	pop rax
	.cfi_def_cfa_offset 88
	pop rax
	.cfi_def_cfa_offset 80
	pop rax
	.cfi_def_cfa_offset 72
	pop rax
	.cfi_def_cfa_offset 64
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
	sub rsp, 104
	.cfi_def_cfa_offset 128
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 128
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 104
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

vg_ed448_public_key:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	push rdi
	.cfi_def_cfa_offset 24
	push rsi
	.cfi_def_cfa_offset 32
	push rdx
	.cfi_def_cfa_offset 40
	push rax
	.cfi_def_cfa_offset 48
	push rax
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
	push rax
	.cfi_def_cfa_offset 104
	mov rdi, QWORD PTR [rsp+64]
	xor eax, eax
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], rax
	mov QWORD PTR [rdi+16], rax
	mov QWORD PTR [rdi+24], rax
	mov QWORD PTR [rdi+32], rax
	mov QWORD PTR [rdi+40], rax
	mov QWORD PTR [rdi+48], rax
	mov QWORD PTR [rdi+56], rax
	mov QWORD PTR [rdi+64], rax
	mov QWORD PTR [rdi+72], rax
	mov QWORD PTR [rdi+80], rax
	mov QWORD PTR [rdi+88], rax
	mov QWORD PTR [rdi+96], rax
	mov QWORD PTR [rdi+104], rax
	mov QWORD PTR [rdi+112], rax
	mov QWORD PTR [rdi+120], rax
	mov QWORD PTR [rdi+128], rax
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+184], rax
	mov QWORD PTR [rdi+192], rax
	mov rdi, QWORD PTR [rsp+64]
	mov esi, 136
	xor edx, edx
	mov rcx, QWORD PTR [rsp+72]
	mov r8d, 57
	mov r9, QWORD PTR [rsp+64]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+64]
	mov esi, 136
	mov edx, 57
	mov ecx, 31
	mov r8, QWORD PTR [rsp+64]
	add r8, 256
	call {vg_keccak_pad_scratch}
	mov rdi, QWORD PTR [rsp+64]
	mov esi, 136
	xor edx, edx
	mov rcx, QWORD PTR [rsp+64]
	add rcx, 1024
	mov r8d, 114
	mov r9, QWORD PTR [rsp+64]
	add r9, 256
	call {vg_keccak_squeeze_scratch}
	mov rdx, QWORD PTR [rsp+64]
	mov r8, QWORD PTR [rdx+1024]
	mov r9, QWORD PTR [rdx+1032]
	mov r10, QWORD PTR [rdx+1040]
	mov r11, QWORD PTR [rdx+1048]
	mov rax, QWORD PTR [rdx+1056]
	mov rcx, QWORD PTR [rdx+1064]
	mov rsi, QWORD PTR [rdx+1072]
	and r8, -4
	movabs rdi, -9223372036854775808
	or rsi, rdi
	xor edi, edi
	mov QWORD PTR [rsp], r8
	mov QWORD PTR [rsp+8], r9
	mov QWORD PTR [rsp+16], r10
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], rax
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+48], rsi
	mov QWORD PTR [rsp+56], rdi
	mov rdi, QWORD PTR [rsp+80]
	mov rsi, rsp
	mov rdx, QWORD PTR [rsp+64]
	call {vg_ed448_scalar_base}
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor eax, eax
	xor ecx, ecx
	xor esi, esi
	xor edi, edi
	mov QWORD PTR [rsp], r8
	mov QWORD PTR [rsp+8], r9
	mov QWORD PTR [rsp+16], r10
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], rax
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+48], rsi
	mov QWORD PTR [rsp+56], rdi
	pop rax
	.cfi_def_cfa_offset 96
	pop rax
	.cfi_def_cfa_offset 88
	pop rax
	.cfi_def_cfa_offset 80
	pop rax
	.cfi_def_cfa_offset 72
	pop rax
	.cfi_def_cfa_offset 64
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
	sub rsp, 104
	.cfi_def_cfa_offset 128
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 128
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 104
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

vg_ed448_sign_cached_adx:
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
	xor eax, eax
	push rax
	.cfi_def_cfa_offset 48
	push rax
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
	push rax
	.cfi_def_cfa_offset 104
	push rax
	.cfi_def_cfa_offset 112
	push rax
	.cfi_def_cfa_offset 120
	push rax
	.cfi_def_cfa_offset 128
	push rax
	.cfi_def_cfa_offset 136
	push rax
	.cfi_def_cfa_offset 144
	push rax
	.cfi_def_cfa_offset 152
	push rax
	.cfi_def_cfa_offset 160
	push rax
	.cfi_def_cfa_offset 168
	push rax
	.cfi_def_cfa_offset 176
	push rax
	.cfi_def_cfa_offset 184
	push rax
	.cfi_def_cfa_offset 192
	push rax
	.cfi_def_cfa_offset 200
	push rax
	.cfi_def_cfa_offset 208
	push rax
	.cfi_def_cfa_offset 216
	push rax
	.cfi_def_cfa_offset 224
	push rax
	.cfi_def_cfa_offset 232
	push r11
	.cfi_def_cfa_offset 240
	push rdi
	.cfi_def_cfa_offset 248
	push r10
	.cfi_def_cfa_offset 256
	push r9
	.cfi_def_cfa_offset 264
	push r8
	.cfi_def_cfa_offset 272
	push rcx
	.cfi_def_cfa_offset 280
	push rdx
	.cfi_def_cfa_offset 288
	push rax
	.cfi_def_cfa_offset 296
	push rax
	.cfi_def_cfa_offset 304
	push rax
	.cfi_def_cfa_offset 312
	push rax
	.cfi_def_cfa_offset 320
	push rax
	.cfi_def_cfa_offset 328
	push rax
	.cfi_def_cfa_offset 336
	push rax
	.cfi_def_cfa_offset 344
	push rsi
	.cfi_def_cfa_offset 352
	push rax
	.cfi_def_cfa_offset 360
	push rax
	.cfi_def_cfa_offset 368
	push rax
	.cfi_def_cfa_offset 376
	push rax
	.cfi_def_cfa_offset 384
	push rax
	.cfi_def_cfa_offset 392
	push rax
	.cfi_def_cfa_offset 400
	push rax
	.cfi_def_cfa_offset 408
	push rax
	.cfi_def_cfa_offset 416
	push rax
	.cfi_def_cfa_offset 424
	push rax
	.cfi_def_cfa_offset 432
	push rax
	.cfi_def_cfa_offset 440
	push rax
	.cfi_def_cfa_offset 448
	push rax
	.cfi_def_cfa_offset 456
	push rax
	.cfi_def_cfa_offset 464
	push rax
	.cfi_def_cfa_offset 472
	push rax
	.cfi_def_cfa_offset 480
	push rax
	.cfi_def_cfa_offset 488
	movabs rax, 4049919570178697555
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	mov QWORD PTR [rsp+8], rax
	mov rdi, QWORD PTR [rsp+248]
	xor eax, eax
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], rax
	mov QWORD PTR [rdi+16], rax
	mov QWORD PTR [rdi+24], rax
	mov QWORD PTR [rdi+32], rax
	mov QWORD PTR [rdi+40], rax
	mov QWORD PTR [rdi+48], rax
	mov QWORD PTR [rdi+56], rax
	mov QWORD PTR [rdi+64], rax
	mov QWORD PTR [rdi+72], rax
	mov QWORD PTR [rdi+80], rax
	mov QWORD PTR [rdi+88], rax
	mov QWORD PTR [rdi+96], rax
	mov QWORD PTR [rdi+104], rax
	mov QWORD PTR [rdi+112], rax
	mov QWORD PTR [rdi+120], rax
	mov QWORD PTR [rdi+128], rax
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+184], rax
	mov QWORD PTR [rdi+192], rax
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, QWORD PTR [rsp+136]
	mov r8d, 57
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 57
	mov ecx, 31
	mov r8, QWORD PTR [rsp+248]
	add r8, 256
	call {vg_keccak_pad_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, rsp
	add rcx, 16
	mov r8d, 114
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_squeeze_scratch}
	mov r8, QWORD PTR [rsp+16]
	mov r9, QWORD PTR [rsp+24]
	mov r10, QWORD PTR [rsp+32]
	mov r11, QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rsp+48]
	mov rcx, QWORD PTR [rsp+56]
	mov rsi, QWORD PTR [rsp+64]
	and r8, -4
	movabs rdi, -9223372036854775808
	or rsi, rdi
	xor edi, edi
	mov QWORD PTR [rsp+320], r8
	mov QWORD PTR [rsp+328], r9
	mov QWORD PTR [rsp+336], r10
	mov QWORD PTR [rsp+344], r11
	mov QWORD PTR [rsp+352], rax
	mov QWORD PTR [rsp+360], rcx
	mov QWORD PTR [rsp+368], rsi
	mov QWORD PTR [rsp+376], rdi
	mov rdi, QWORD PTR [rsp+248]
	xor eax, eax
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], rax
	mov QWORD PTR [rdi+16], rax
	mov QWORD PTR [rdi+24], rax
	mov QWORD PTR [rdi+32], rax
	mov QWORD PTR [rdi+40], rax
	mov QWORD PTR [rdi+48], rax
	mov QWORD PTR [rdi+56], rax
	mov QWORD PTR [rdi+64], rax
	mov QWORD PTR [rdi+72], rax
	mov QWORD PTR [rdi+80], rax
	mov QWORD PTR [rdi+88], rax
	mov QWORD PTR [rdi+96], rax
	mov QWORD PTR [rdi+104], rax
	mov QWORD PTR [rdi+112], rax
	mov QWORD PTR [rdi+120], rax
	mov QWORD PTR [rdi+128], rax
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+184], rax
	mov QWORD PTR [rdi+192], rax
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, rsp
	add rcx, 0
	mov r8d, 10
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+208]
	mov r8, QWORD PTR [rsp+216]
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, rsp
	add rcx, 73
	mov r8d, 57
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+232]
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov ecx, 31
	mov r8, QWORD PTR [rsp+248]
	add r8, 256
	call {vg_keccak_pad_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, rsp
	add rcx, 16
	mov r8d, 114
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_squeeze_scratch}
	mov rdi, rsp
	add rdi, 384
	mov rsi, rsp
	add rsi, 16
	mov rdx, QWORD PTR [rsp+248]
	call {vg_ed448_scalar_reduce}
	mov rdi, QWORD PTR [rsp+240]
	mov rsi, rsp
	add rsi, 384
	mov rdx, QWORD PTR [rsp+248]
	call {vg_ed448_scalar_base_adx}
	mov rdi, QWORD PTR [rsp+248]
	xor eax, eax
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], rax
	mov QWORD PTR [rdi+16], rax
	mov QWORD PTR [rdi+24], rax
	mov QWORD PTR [rdi+32], rax
	mov QWORD PTR [rdi+40], rax
	mov QWORD PTR [rdi+48], rax
	mov QWORD PTR [rdi+56], rax
	mov QWORD PTR [rdi+64], rax
	mov QWORD PTR [rdi+72], rax
	mov QWORD PTR [rdi+80], rax
	mov QWORD PTR [rdi+88], rax
	mov QWORD PTR [rdi+96], rax
	mov QWORD PTR [rdi+104], rax
	mov QWORD PTR [rdi+112], rax
	mov QWORD PTR [rdi+120], rax
	mov QWORD PTR [rdi+128], rax
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+184], rax
	mov QWORD PTR [rdi+192], rax
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, rsp
	add rcx, 0
	mov r8d, 10
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+208]
	mov r8, QWORD PTR [rsp+216]
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+240]
	mov r8d, 57
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+200]
	mov r8d, 57
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+232]
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov ecx, 31
	mov r8, QWORD PTR [rsp+248]
	add r8, 256
	call {vg_keccak_pad_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, rsp
	add rcx, 16
	mov r8d, 114
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_squeeze_scratch}
	mov rdi, rsp
	add rdi, 256
	mov rsi, rsp
	add rsi, 16
	mov rdx, QWORD PTR [rsp+248]
	call {vg_ed448_scalar_reduce}
	mov rdi, QWORD PTR [rsp+240]
	add rdi, 57
	mov rsi, rsp
	add rsi, 384
	mov rdx, rsp
	add rdx, 256
	mov rcx, rsp
	add rcx, 320
	mov r8, QWORD PTR [rsp+248]
	call {vg_ed448_scalar_mul_add}
	xor eax, eax
	mov QWORD PTR [rsp+320], rax
	mov QWORD PTR [rsp+328], rax
	mov QWORD PTR [rsp+336], rax
	mov QWORD PTR [rsp+344], rax
	mov QWORD PTR [rsp+352], rax
	mov QWORD PTR [rsp+360], rax
	mov QWORD PTR [rsp+368], rax
	mov QWORD PTR [rsp+376], rax
	mov QWORD PTR [rsp+384], rax
	mov QWORD PTR [rsp+392], rax
	mov QWORD PTR [rsp+400], rax
	mov QWORD PTR [rsp+408], rax
	mov QWORD PTR [rsp+416], rax
	mov QWORD PTR [rsp+424], rax
	mov QWORD PTR [rsp+432], rax
	mov QWORD PTR [rsp+440], rax
	pop r11
	.cfi_def_cfa_offset 480
	pop r11
	.cfi_def_cfa_offset 472
	pop r11
	.cfi_def_cfa_offset 464
	pop r11
	.cfi_def_cfa_offset 456
	pop r11
	.cfi_def_cfa_offset 448
	pop r11
	.cfi_def_cfa_offset 440
	pop r11
	.cfi_def_cfa_offset 432
	pop r11
	.cfi_def_cfa_offset 424
	pop r11
	.cfi_def_cfa_offset 416
	pop r11
	.cfi_def_cfa_offset 408
	pop r11
	.cfi_def_cfa_offset 400
	pop r11
	.cfi_def_cfa_offset 392
	pop r11
	.cfi_def_cfa_offset 384
	pop r11
	.cfi_def_cfa_offset 376
	pop r11
	.cfi_def_cfa_offset 368
	pop r11
	.cfi_def_cfa_offset 360
	pop r11
	.cfi_def_cfa_offset 352
	pop r11
	.cfi_def_cfa_offset 344
	pop r11
	.cfi_def_cfa_offset 336
	pop r11
	.cfi_def_cfa_offset 328
	pop r11
	.cfi_def_cfa_offset 320
	pop r11
	.cfi_def_cfa_offset 312
	pop r11
	.cfi_def_cfa_offset 304
	pop r11
	.cfi_def_cfa_offset 296
	pop r11
	.cfi_def_cfa_offset 288
	pop r11
	.cfi_def_cfa_offset 280
	pop r11
	.cfi_def_cfa_offset 272
	pop r11
	.cfi_def_cfa_offset 264
	pop r11
	.cfi_def_cfa_offset 256
	pop r11
	.cfi_def_cfa_offset 248
	pop r11
	.cfi_def_cfa_offset 240
	pop r11
	.cfi_def_cfa_offset 232
	pop r11
	.cfi_def_cfa_offset 224
	pop r11
	.cfi_def_cfa_offset 216
	pop r11
	.cfi_def_cfa_offset 208
	pop r11
	.cfi_def_cfa_offset 200
	pop r11
	.cfi_def_cfa_offset 192
	pop r11
	.cfi_def_cfa_offset 184
	pop r11
	.cfi_def_cfa_offset 176
	pop r11
	.cfi_def_cfa_offset 168
	pop r11
	.cfi_def_cfa_offset 160
	pop r11
	.cfi_def_cfa_offset 152
	pop r11
	.cfi_def_cfa_offset 144
	pop r11
	.cfi_def_cfa_offset 136
	pop r11
	.cfi_def_cfa_offset 128
	pop r11
	.cfi_def_cfa_offset 120
	pop r11
	.cfi_def_cfa_offset 112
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
	sub rsp, 464
	.cfi_def_cfa_offset 512
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 512
	movdqu XMMWORD PTR [rsp+448], xmm0
	movdqu XMMWORD PTR [rsp+432], xmm0
	movdqu XMMWORD PTR [rsp+416], xmm0
	movdqu XMMWORD PTR [rsp+400], xmm0
	movdqu XMMWORD PTR [rsp+384], xmm0
	movdqu XMMWORD PTR [rsp+368], xmm0
	movdqu XMMWORD PTR [rsp+352], xmm0
	movdqu XMMWORD PTR [rsp+336], xmm0
	movdqu XMMWORD PTR [rsp+320], xmm0
	movdqu XMMWORD PTR [rsp+304], xmm0
	movdqu XMMWORD PTR [rsp+288], xmm0
	movdqu XMMWORD PTR [rsp+272], xmm0
	movdqu XMMWORD PTR [rsp+256], xmm0
	movdqu XMMWORD PTR [rsp+240], xmm0
	movdqu XMMWORD PTR [rsp+224], xmm0
	movdqu XMMWORD PTR [rsp+208], xmm0
	movdqu XMMWORD PTR [rsp+192], xmm0
	movdqu XMMWORD PTR [rsp+176], xmm0
	movdqu XMMWORD PTR [rsp+160], xmm0
	movdqu XMMWORD PTR [rsp+144], xmm0
	movdqu XMMWORD PTR [rsp+128], xmm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 464
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	xor eax, eax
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

vg_ed448_sign_cached:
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
	xor eax, eax
	push rax
	.cfi_def_cfa_offset 48
	push rax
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
	push rax
	.cfi_def_cfa_offset 104
	push rax
	.cfi_def_cfa_offset 112
	push rax
	.cfi_def_cfa_offset 120
	push rax
	.cfi_def_cfa_offset 128
	push rax
	.cfi_def_cfa_offset 136
	push rax
	.cfi_def_cfa_offset 144
	push rax
	.cfi_def_cfa_offset 152
	push rax
	.cfi_def_cfa_offset 160
	push rax
	.cfi_def_cfa_offset 168
	push rax
	.cfi_def_cfa_offset 176
	push rax
	.cfi_def_cfa_offset 184
	push rax
	.cfi_def_cfa_offset 192
	push rax
	.cfi_def_cfa_offset 200
	push rax
	.cfi_def_cfa_offset 208
	push rax
	.cfi_def_cfa_offset 216
	push rax
	.cfi_def_cfa_offset 224
	push rax
	.cfi_def_cfa_offset 232
	push r11
	.cfi_def_cfa_offset 240
	push rdi
	.cfi_def_cfa_offset 248
	push r10
	.cfi_def_cfa_offset 256
	push r9
	.cfi_def_cfa_offset 264
	push r8
	.cfi_def_cfa_offset 272
	push rcx
	.cfi_def_cfa_offset 280
	push rdx
	.cfi_def_cfa_offset 288
	push rax
	.cfi_def_cfa_offset 296
	push rax
	.cfi_def_cfa_offset 304
	push rax
	.cfi_def_cfa_offset 312
	push rax
	.cfi_def_cfa_offset 320
	push rax
	.cfi_def_cfa_offset 328
	push rax
	.cfi_def_cfa_offset 336
	push rax
	.cfi_def_cfa_offset 344
	push rsi
	.cfi_def_cfa_offset 352
	push rax
	.cfi_def_cfa_offset 360
	push rax
	.cfi_def_cfa_offset 368
	push rax
	.cfi_def_cfa_offset 376
	push rax
	.cfi_def_cfa_offset 384
	push rax
	.cfi_def_cfa_offset 392
	push rax
	.cfi_def_cfa_offset 400
	push rax
	.cfi_def_cfa_offset 408
	push rax
	.cfi_def_cfa_offset 416
	push rax
	.cfi_def_cfa_offset 424
	push rax
	.cfi_def_cfa_offset 432
	push rax
	.cfi_def_cfa_offset 440
	push rax
	.cfi_def_cfa_offset 448
	push rax
	.cfi_def_cfa_offset 456
	push rax
	.cfi_def_cfa_offset 464
	push rax
	.cfi_def_cfa_offset 472
	push rax
	.cfi_def_cfa_offset 480
	push rax
	.cfi_def_cfa_offset 488
	movabs rax, 4049919570178697555
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	mov QWORD PTR [rsp+8], rax
	mov rdi, QWORD PTR [rsp+248]
	xor eax, eax
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], rax
	mov QWORD PTR [rdi+16], rax
	mov QWORD PTR [rdi+24], rax
	mov QWORD PTR [rdi+32], rax
	mov QWORD PTR [rdi+40], rax
	mov QWORD PTR [rdi+48], rax
	mov QWORD PTR [rdi+56], rax
	mov QWORD PTR [rdi+64], rax
	mov QWORD PTR [rdi+72], rax
	mov QWORD PTR [rdi+80], rax
	mov QWORD PTR [rdi+88], rax
	mov QWORD PTR [rdi+96], rax
	mov QWORD PTR [rdi+104], rax
	mov QWORD PTR [rdi+112], rax
	mov QWORD PTR [rdi+120], rax
	mov QWORD PTR [rdi+128], rax
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+184], rax
	mov QWORD PTR [rdi+192], rax
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, QWORD PTR [rsp+136]
	mov r8d, 57
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 57
	mov ecx, 31
	mov r8, QWORD PTR [rsp+248]
	add r8, 256
	call {vg_keccak_pad_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, rsp
	add rcx, 16
	mov r8d, 114
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_squeeze_scratch}
	mov r8, QWORD PTR [rsp+16]
	mov r9, QWORD PTR [rsp+24]
	mov r10, QWORD PTR [rsp+32]
	mov r11, QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rsp+48]
	mov rcx, QWORD PTR [rsp+56]
	mov rsi, QWORD PTR [rsp+64]
	and r8, -4
	movabs rdi, -9223372036854775808
	or rsi, rdi
	xor edi, edi
	mov QWORD PTR [rsp+320], r8
	mov QWORD PTR [rsp+328], r9
	mov QWORD PTR [rsp+336], r10
	mov QWORD PTR [rsp+344], r11
	mov QWORD PTR [rsp+352], rax
	mov QWORD PTR [rsp+360], rcx
	mov QWORD PTR [rsp+368], rsi
	mov QWORD PTR [rsp+376], rdi
	mov rdi, QWORD PTR [rsp+248]
	xor eax, eax
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], rax
	mov QWORD PTR [rdi+16], rax
	mov QWORD PTR [rdi+24], rax
	mov QWORD PTR [rdi+32], rax
	mov QWORD PTR [rdi+40], rax
	mov QWORD PTR [rdi+48], rax
	mov QWORD PTR [rdi+56], rax
	mov QWORD PTR [rdi+64], rax
	mov QWORD PTR [rdi+72], rax
	mov QWORD PTR [rdi+80], rax
	mov QWORD PTR [rdi+88], rax
	mov QWORD PTR [rdi+96], rax
	mov QWORD PTR [rdi+104], rax
	mov QWORD PTR [rdi+112], rax
	mov QWORD PTR [rdi+120], rax
	mov QWORD PTR [rdi+128], rax
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+184], rax
	mov QWORD PTR [rdi+192], rax
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, rsp
	add rcx, 0
	mov r8d, 10
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+208]
	mov r8, QWORD PTR [rsp+216]
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, rsp
	add rcx, 73
	mov r8d, 57
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+232]
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov ecx, 31
	mov r8, QWORD PTR [rsp+248]
	add r8, 256
	call {vg_keccak_pad_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, rsp
	add rcx, 16
	mov r8d, 114
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_squeeze_scratch}
	mov rdi, rsp
	add rdi, 384
	mov rsi, rsp
	add rsi, 16
	mov rdx, QWORD PTR [rsp+248]
	call {vg_ed448_scalar_reduce}
	mov rdi, QWORD PTR [rsp+240]
	mov rsi, rsp
	add rsi, 384
	mov rdx, QWORD PTR [rsp+248]
	call {vg_ed448_scalar_base}
	mov rdi, QWORD PTR [rsp+248]
	xor eax, eax
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], rax
	mov QWORD PTR [rdi+16], rax
	mov QWORD PTR [rdi+24], rax
	mov QWORD PTR [rdi+32], rax
	mov QWORD PTR [rdi+40], rax
	mov QWORD PTR [rdi+48], rax
	mov QWORD PTR [rdi+56], rax
	mov QWORD PTR [rdi+64], rax
	mov QWORD PTR [rdi+72], rax
	mov QWORD PTR [rdi+80], rax
	mov QWORD PTR [rdi+88], rax
	mov QWORD PTR [rdi+96], rax
	mov QWORD PTR [rdi+104], rax
	mov QWORD PTR [rdi+112], rax
	mov QWORD PTR [rdi+120], rax
	mov QWORD PTR [rdi+128], rax
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+184], rax
	mov QWORD PTR [rdi+192], rax
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, rsp
	add rcx, 0
	mov r8d, 10
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+208]
	mov r8, QWORD PTR [rsp+216]
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+240]
	mov r8d, 57
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+200]
	mov r8d, 57
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+232]
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov ecx, 31
	mov r8, QWORD PTR [rsp+248]
	add r8, 256
	call {vg_keccak_pad_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, rsp
	add rcx, 16
	mov r8d, 114
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_squeeze_scratch}
	mov rdi, rsp
	add rdi, 256
	mov rsi, rsp
	add rsi, 16
	mov rdx, QWORD PTR [rsp+248]
	call {vg_ed448_scalar_reduce}
	mov rdi, QWORD PTR [rsp+240]
	add rdi, 57
	mov rsi, rsp
	add rsi, 384
	mov rdx, rsp
	add rdx, 256
	mov rcx, rsp
	add rcx, 320
	mov r8, QWORD PTR [rsp+248]
	call {vg_ed448_scalar_mul_add}
	xor eax, eax
	mov QWORD PTR [rsp+320], rax
	mov QWORD PTR [rsp+328], rax
	mov QWORD PTR [rsp+336], rax
	mov QWORD PTR [rsp+344], rax
	mov QWORD PTR [rsp+352], rax
	mov QWORD PTR [rsp+360], rax
	mov QWORD PTR [rsp+368], rax
	mov QWORD PTR [rsp+376], rax
	mov QWORD PTR [rsp+384], rax
	mov QWORD PTR [rsp+392], rax
	mov QWORD PTR [rsp+400], rax
	mov QWORD PTR [rsp+408], rax
	mov QWORD PTR [rsp+416], rax
	mov QWORD PTR [rsp+424], rax
	mov QWORD PTR [rsp+432], rax
	mov QWORD PTR [rsp+440], rax
	pop r11
	.cfi_def_cfa_offset 480
	pop r11
	.cfi_def_cfa_offset 472
	pop r11
	.cfi_def_cfa_offset 464
	pop r11
	.cfi_def_cfa_offset 456
	pop r11
	.cfi_def_cfa_offset 448
	pop r11
	.cfi_def_cfa_offset 440
	pop r11
	.cfi_def_cfa_offset 432
	pop r11
	.cfi_def_cfa_offset 424
	pop r11
	.cfi_def_cfa_offset 416
	pop r11
	.cfi_def_cfa_offset 408
	pop r11
	.cfi_def_cfa_offset 400
	pop r11
	.cfi_def_cfa_offset 392
	pop r11
	.cfi_def_cfa_offset 384
	pop r11
	.cfi_def_cfa_offset 376
	pop r11
	.cfi_def_cfa_offset 368
	pop r11
	.cfi_def_cfa_offset 360
	pop r11
	.cfi_def_cfa_offset 352
	pop r11
	.cfi_def_cfa_offset 344
	pop r11
	.cfi_def_cfa_offset 336
	pop r11
	.cfi_def_cfa_offset 328
	pop r11
	.cfi_def_cfa_offset 320
	pop r11
	.cfi_def_cfa_offset 312
	pop r11
	.cfi_def_cfa_offset 304
	pop r11
	.cfi_def_cfa_offset 296
	pop r11
	.cfi_def_cfa_offset 288
	pop r11
	.cfi_def_cfa_offset 280
	pop r11
	.cfi_def_cfa_offset 272
	pop r11
	.cfi_def_cfa_offset 264
	pop r11
	.cfi_def_cfa_offset 256
	pop r11
	.cfi_def_cfa_offset 248
	pop r11
	.cfi_def_cfa_offset 240
	pop r11
	.cfi_def_cfa_offset 232
	pop r11
	.cfi_def_cfa_offset 224
	pop r11
	.cfi_def_cfa_offset 216
	pop r11
	.cfi_def_cfa_offset 208
	pop r11
	.cfi_def_cfa_offset 200
	pop r11
	.cfi_def_cfa_offset 192
	pop r11
	.cfi_def_cfa_offset 184
	pop r11
	.cfi_def_cfa_offset 176
	pop r11
	.cfi_def_cfa_offset 168
	pop r11
	.cfi_def_cfa_offset 160
	pop r11
	.cfi_def_cfa_offset 152
	pop r11
	.cfi_def_cfa_offset 144
	pop r11
	.cfi_def_cfa_offset 136
	pop r11
	.cfi_def_cfa_offset 128
	pop r11
	.cfi_def_cfa_offset 120
	pop r11
	.cfi_def_cfa_offset 112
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
	sub rsp, 464
	.cfi_def_cfa_offset 512
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 512
	movdqu XMMWORD PTR [rsp+448], xmm0
	movdqu XMMWORD PTR [rsp+432], xmm0
	movdqu XMMWORD PTR [rsp+416], xmm0
	movdqu XMMWORD PTR [rsp+400], xmm0
	movdqu XMMWORD PTR [rsp+384], xmm0
	movdqu XMMWORD PTR [rsp+368], xmm0
	movdqu XMMWORD PTR [rsp+352], xmm0
	movdqu XMMWORD PTR [rsp+336], xmm0
	movdqu XMMWORD PTR [rsp+320], xmm0
	movdqu XMMWORD PTR [rsp+304], xmm0
	movdqu XMMWORD PTR [rsp+288], xmm0
	movdqu XMMWORD PTR [rsp+272], xmm0
	movdqu XMMWORD PTR [rsp+256], xmm0
	movdqu XMMWORD PTR [rsp+240], xmm0
	movdqu XMMWORD PTR [rsp+224], xmm0
	movdqu XMMWORD PTR [rsp+208], xmm0
	movdqu XMMWORD PTR [rsp+192], xmm0
	movdqu XMMWORD PTR [rsp+176], xmm0
	movdqu XMMWORD PTR [rsp+160], xmm0
	movdqu XMMWORD PTR [rsp+144], xmm0
	movdqu XMMWORD PTR [rsp+128], xmm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 464
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	xor eax, eax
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

vg_ed448_verify_adx:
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
	cmp rdx, 256
	jb 20f
	xor eax, eax
	jmp 21f
20:
	mov r11, QWORD PTR [rsp+8]
	xor eax, eax
	push r11
	.cfi_def_cfa_offset 48
	push r9
	.cfi_def_cfa_offset 56
	push r8
	.cfi_def_cfa_offset 64
	push rcx
	.cfi_def_cfa_offset 72
	push rdx
	.cfi_def_cfa_offset 80
	push rsi
	.cfi_def_cfa_offset 88
	push rdi
	.cfi_def_cfa_offset 96
	push rax
	.cfi_def_cfa_offset 104
	push rax
	.cfi_def_cfa_offset 112
	push rax
	.cfi_def_cfa_offset 120
	push rax
	.cfi_def_cfa_offset 128
	push rax
	.cfi_def_cfa_offset 136
	push rax
	.cfi_def_cfa_offset 144
	push rax
	.cfi_def_cfa_offset 152
	push rax
	.cfi_def_cfa_offset 160
	push rax
	.cfi_def_cfa_offset 168
	push rax
	.cfi_def_cfa_offset 176
	push rax
	.cfi_def_cfa_offset 184
	push rax
	.cfi_def_cfa_offset 192
	push rax
	.cfi_def_cfa_offset 200
	push rax
	.cfi_def_cfa_offset 208
	push rax
	.cfi_def_cfa_offset 216
	push rax
	.cfi_def_cfa_offset 224
	push rax
	.cfi_def_cfa_offset 232
	push rax
	.cfi_def_cfa_offset 240
	push rax
	.cfi_def_cfa_offset 248
	push rax
	.cfi_def_cfa_offset 256
	push rax
	.cfi_def_cfa_offset 264
	push rax
	.cfi_def_cfa_offset 272
	push rax
	.cfi_def_cfa_offset 280
	push rax
	.cfi_def_cfa_offset 288
	push rax
	.cfi_def_cfa_offset 296
	movabs rax, 4049919570178697555
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	mov QWORD PTR [rsp+8], rax
	mov rdi, QWORD PTR [rsp+248]
	xor eax, eax
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], rax
	mov QWORD PTR [rdi+16], rax
	mov QWORD PTR [rdi+24], rax
	mov QWORD PTR [rdi+32], rax
	mov QWORD PTR [rdi+40], rax
	mov QWORD PTR [rdi+48], rax
	mov QWORD PTR [rdi+56], rax
	mov QWORD PTR [rdi+64], rax
	mov QWORD PTR [rdi+72], rax
	mov QWORD PTR [rdi+80], rax
	mov QWORD PTR [rdi+88], rax
	mov QWORD PTR [rdi+96], rax
	mov QWORD PTR [rdi+104], rax
	mov QWORD PTR [rdi+112], rax
	mov QWORD PTR [rdi+120], rax
	mov QWORD PTR [rdi+128], rax
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+184], rax
	mov QWORD PTR [rdi+192], rax
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, rsp
	add rcx, 0
	mov r8d, 10
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+208]
	mov r8, QWORD PTR [rsp+216]
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+240]
	mov r8d, 57
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+200]
	mov r8d, 57
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+232]
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov ecx, 31
	mov r8, QWORD PTR [rsp+248]
	add r8, 256
	call {vg_keccak_pad_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, rsp
	add rcx, 16
	mov r8d, 114
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_squeeze_scratch}
	mov rdi, rsp
	add rdi, 136
	mov rsi, rsp
	add rsi, 16
	mov rdx, QWORD PTR [rsp+248]
	call {vg_ed448_scalar_reduce}
	mov rdi, QWORD PTR [rsp+200]
	mov rsi, QWORD PTR [rsp+240]
	mov rdx, rsp
	add rdx, 136
	mov rcx, QWORD PTR [rsp+248]
	call {vg_ed448_verify_equation_adx}
	pop r11
	.cfi_def_cfa_offset 288
	pop r11
	.cfi_def_cfa_offset 280
	pop r11
	.cfi_def_cfa_offset 272
	pop r11
	.cfi_def_cfa_offset 264
	pop r11
	.cfi_def_cfa_offset 256
	pop r11
	.cfi_def_cfa_offset 248
	pop r11
	.cfi_def_cfa_offset 240
	pop r11
	.cfi_def_cfa_offset 232
	pop r11
	.cfi_def_cfa_offset 224
	pop r11
	.cfi_def_cfa_offset 216
	pop r11
	.cfi_def_cfa_offset 208
	pop r11
	.cfi_def_cfa_offset 200
	pop r11
	.cfi_def_cfa_offset 192
	pop r11
	.cfi_def_cfa_offset 184
	pop r11
	.cfi_def_cfa_offset 176
	pop r11
	.cfi_def_cfa_offset 168
	pop r11
	.cfi_def_cfa_offset 160
	pop r11
	.cfi_def_cfa_offset 152
	pop r11
	.cfi_def_cfa_offset 144
	pop r11
	.cfi_def_cfa_offset 136
	pop r11
	.cfi_def_cfa_offset 128
	pop r11
	.cfi_def_cfa_offset 120
	pop r11
	.cfi_def_cfa_offset 112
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
	sub rsp, 272
	.cfi_def_cfa_offset 320
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 320
	mov ecx, 256
22:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 22b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 272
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

vg_ed448_verify:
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
	cmp rdx, 256
	jb 20f
	xor eax, eax
	jmp 21f
20:
	mov r11, QWORD PTR [rsp+8]
	xor eax, eax
	push r11
	.cfi_def_cfa_offset 48
	push r9
	.cfi_def_cfa_offset 56
	push r8
	.cfi_def_cfa_offset 64
	push rcx
	.cfi_def_cfa_offset 72
	push rdx
	.cfi_def_cfa_offset 80
	push rsi
	.cfi_def_cfa_offset 88
	push rdi
	.cfi_def_cfa_offset 96
	push rax
	.cfi_def_cfa_offset 104
	push rax
	.cfi_def_cfa_offset 112
	push rax
	.cfi_def_cfa_offset 120
	push rax
	.cfi_def_cfa_offset 128
	push rax
	.cfi_def_cfa_offset 136
	push rax
	.cfi_def_cfa_offset 144
	push rax
	.cfi_def_cfa_offset 152
	push rax
	.cfi_def_cfa_offset 160
	push rax
	.cfi_def_cfa_offset 168
	push rax
	.cfi_def_cfa_offset 176
	push rax
	.cfi_def_cfa_offset 184
	push rax
	.cfi_def_cfa_offset 192
	push rax
	.cfi_def_cfa_offset 200
	push rax
	.cfi_def_cfa_offset 208
	push rax
	.cfi_def_cfa_offset 216
	push rax
	.cfi_def_cfa_offset 224
	push rax
	.cfi_def_cfa_offset 232
	push rax
	.cfi_def_cfa_offset 240
	push rax
	.cfi_def_cfa_offset 248
	push rax
	.cfi_def_cfa_offset 256
	push rax
	.cfi_def_cfa_offset 264
	push rax
	.cfi_def_cfa_offset 272
	push rax
	.cfi_def_cfa_offset 280
	push rax
	.cfi_def_cfa_offset 288
	push rax
	.cfi_def_cfa_offset 296
	movabs rax, 4049919570178697555
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	mov QWORD PTR [rsp+8], rax
	mov rdi, QWORD PTR [rsp+248]
	xor eax, eax
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], rax
	mov QWORD PTR [rdi+16], rax
	mov QWORD PTR [rdi+24], rax
	mov QWORD PTR [rdi+32], rax
	mov QWORD PTR [rdi+40], rax
	mov QWORD PTR [rdi+48], rax
	mov QWORD PTR [rdi+56], rax
	mov QWORD PTR [rdi+64], rax
	mov QWORD PTR [rdi+72], rax
	mov QWORD PTR [rdi+80], rax
	mov QWORD PTR [rdi+88], rax
	mov QWORD PTR [rdi+96], rax
	mov QWORD PTR [rdi+104], rax
	mov QWORD PTR [rdi+112], rax
	mov QWORD PTR [rdi+120], rax
	mov QWORD PTR [rdi+128], rax
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+160], rax
	mov QWORD PTR [rdi+168], rax
	mov QWORD PTR [rdi+176], rax
	mov QWORD PTR [rdi+184], rax
	mov QWORD PTR [rdi+192], rax
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, rsp
	add rcx, 0
	mov r8d, 10
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+208]
	mov r8, QWORD PTR [rsp+216]
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+240]
	mov r8d, 57
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+200]
	mov r8d, 57
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov rcx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+232]
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_absorb_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov rdx, rax
	mov ecx, 31
	mov r8, QWORD PTR [rsp+248]
	add r8, 256
	call {vg_keccak_pad_scratch}
	mov rdi, QWORD PTR [rsp+248]
	mov esi, 136
	mov edx, 0
	mov rcx, rsp
	add rcx, 16
	mov r8d, 114
	mov r9, QWORD PTR [rsp+248]
	add r9, 256
	call {vg_keccak_squeeze_scratch}
	mov rdi, rsp
	add rdi, 136
	mov rsi, rsp
	add rsi, 16
	mov rdx, QWORD PTR [rsp+248]
	call {vg_ed448_scalar_reduce}
	mov rdi, QWORD PTR [rsp+200]
	mov rsi, QWORD PTR [rsp+240]
	mov rdx, rsp
	add rdx, 136
	mov rcx, QWORD PTR [rsp+248]
	call {vg_ed448_verify_equation}
	pop r11
	.cfi_def_cfa_offset 288
	pop r11
	.cfi_def_cfa_offset 280
	pop r11
	.cfi_def_cfa_offset 272
	pop r11
	.cfi_def_cfa_offset 264
	pop r11
	.cfi_def_cfa_offset 256
	pop r11
	.cfi_def_cfa_offset 248
	pop r11
	.cfi_def_cfa_offset 240
	pop r11
	.cfi_def_cfa_offset 232
	pop r11
	.cfi_def_cfa_offset 224
	pop r11
	.cfi_def_cfa_offset 216
	pop r11
	.cfi_def_cfa_offset 208
	pop r11
	.cfi_def_cfa_offset 200
	pop r11
	.cfi_def_cfa_offset 192
	pop r11
	.cfi_def_cfa_offset 184
	pop r11
	.cfi_def_cfa_offset 176
	pop r11
	.cfi_def_cfa_offset 168
	pop r11
	.cfi_def_cfa_offset 160
	pop r11
	.cfi_def_cfa_offset 152
	pop r11
	.cfi_def_cfa_offset 144
	pop r11
	.cfi_def_cfa_offset 136
	pop r11
	.cfi_def_cfa_offset 128
	pop r11
	.cfi_def_cfa_offset 120
	pop r11
	.cfi_def_cfa_offset 112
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
	sub rsp, 272
	.cfi_def_cfa_offset 320
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 320
	mov ecx, 256
22:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 22b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 272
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
