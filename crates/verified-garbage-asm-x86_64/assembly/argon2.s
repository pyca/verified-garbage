// The functions of `src/argon2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_argon2_blake2b_avx512_g_avx512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 104
	.cfi_def_cfa_offset 120
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+96], rax
	xor eax, eax
	sub rsp, 136
	.cfi_def_cfa_offset 256
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_argon2_compress_avx512}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_argon2_hprime_avx512}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_blake2b_update_scratch_avx512}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_blake2b_finalize_scratch_avx512}
	mov QWORD PTR [rsp+120], rax
	call {vg_argon2_shared}
	add rsp, 136
	.cfi_def_cfa_offset 120
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 128
	mov QWORD PTR [rsp], r11
	sub rsp, 480
	.cfi_def_cfa_offset 608
	vmovdqu YMMWORD PTR [rsp+448], ymm0
	vmovdqu YMMWORD PTR [rsp+416], ymm0
	vmovdqu YMMWORD PTR [rsp+384], ymm0
	vmovdqu YMMWORD PTR [rsp+352], ymm0
	vmovdqu YMMWORD PTR [rsp+320], ymm0
	vmovdqu YMMWORD PTR [rsp+288], ymm0
	vmovdqu YMMWORD PTR [rsp+256], ymm0
	vmovdqu YMMWORD PTR [rsp+224], ymm0
	vmovdqu YMMWORD PTR [rsp+192], ymm0
	vmovdqu YMMWORD PTR [rsp+160], ymm0
	vmovdqu YMMWORD PTR [rsp+128], ymm0
	vmovdqu YMMWORD PTR [rsp+96], ymm0
	vmovdqu YMMWORD PTR [rsp+64], ymm0
	vmovdqu YMMWORD PTR [rsp+32], ymm0
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 480
	.cfi_def_cfa_offset 128
	add rsp, 8
	.cfi_def_cfa_offset 120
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
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	add rsp, 104
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_argon2_blake2b_avx2_g_avx512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 104
	.cfi_def_cfa_offset 120
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+96], rax
	xor eax, eax
	sub rsp, 136
	.cfi_def_cfa_offset 256
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_argon2_compress_avx512}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_argon2_hprime_avx2}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_blake2b_update_scratch_avx2}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_blake2b_finalize_scratch_avx2}
	mov QWORD PTR [rsp+120], rax
	call {vg_argon2_shared}
	add rsp, 136
	.cfi_def_cfa_offset 120
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 128
	mov QWORD PTR [rsp], r11
	sub rsp, 480
	.cfi_def_cfa_offset 608
	vmovdqu YMMWORD PTR [rsp+448], ymm0
	vmovdqu YMMWORD PTR [rsp+416], ymm0
	vmovdqu YMMWORD PTR [rsp+384], ymm0
	vmovdqu YMMWORD PTR [rsp+352], ymm0
	vmovdqu YMMWORD PTR [rsp+320], ymm0
	vmovdqu YMMWORD PTR [rsp+288], ymm0
	vmovdqu YMMWORD PTR [rsp+256], ymm0
	vmovdqu YMMWORD PTR [rsp+224], ymm0
	vmovdqu YMMWORD PTR [rsp+192], ymm0
	vmovdqu YMMWORD PTR [rsp+160], ymm0
	vmovdqu YMMWORD PTR [rsp+128], ymm0
	vmovdqu YMMWORD PTR [rsp+96], ymm0
	vmovdqu YMMWORD PTR [rsp+64], ymm0
	vmovdqu YMMWORD PTR [rsp+32], ymm0
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 480
	.cfi_def_cfa_offset 128
	add rsp, 8
	.cfi_def_cfa_offset 120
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
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	add rsp, 104
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_argon2_blake2b_avx2_g_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 104
	.cfi_def_cfa_offset 120
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+96], rax
	xor eax, eax
	sub rsp, 136
	.cfi_def_cfa_offset 256
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_argon2_compress_avx2}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_argon2_hprime_avx2}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_blake2b_update_scratch_avx2}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_blake2b_finalize_scratch_avx2}
	mov QWORD PTR [rsp+120], rax
	call {vg_argon2_shared}
	add rsp, 136
	.cfi_def_cfa_offset 120
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 128
	mov QWORD PTR [rsp], r11
	sub rsp, 480
	.cfi_def_cfa_offset 608
	vmovdqu YMMWORD PTR [rsp+448], ymm0
	vmovdqu YMMWORD PTR [rsp+416], ymm0
	vmovdqu YMMWORD PTR [rsp+384], ymm0
	vmovdqu YMMWORD PTR [rsp+352], ymm0
	vmovdqu YMMWORD PTR [rsp+320], ymm0
	vmovdqu YMMWORD PTR [rsp+288], ymm0
	vmovdqu YMMWORD PTR [rsp+256], ymm0
	vmovdqu YMMWORD PTR [rsp+224], ymm0
	vmovdqu YMMWORD PTR [rsp+192], ymm0
	vmovdqu YMMWORD PTR [rsp+160], ymm0
	vmovdqu YMMWORD PTR [rsp+128], ymm0
	vmovdqu YMMWORD PTR [rsp+96], ymm0
	vmovdqu YMMWORD PTR [rsp+64], ymm0
	vmovdqu YMMWORD PTR [rsp+32], ymm0
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 480
	.cfi_def_cfa_offset 128
	add rsp, 8
	.cfi_def_cfa_offset 120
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
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	add rsp, 104
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_argon2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 104
	.cfi_def_cfa_offset 120
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+96], rax
	xor eax, eax
	sub rsp, 136
	.cfi_def_cfa_offset 256
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+88], rax
	lea rax, {vg_argon2_compress}
	mov QWORD PTR [rsp+96], rax
	lea rax, {vg_argon2_hprime}
	mov QWORD PTR [rsp+104], rax
	lea rax, {vg_blake2b_update_scratch}
	mov QWORD PTR [rsp+112], rax
	lea rax, {vg_blake2b_finalize_scratch}
	mov QWORD PTR [rsp+120], rax
	call {vg_argon2_shared}
	add rsp, 136
	.cfi_def_cfa_offset 120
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
	.cfi_def_cfa_offset 128
	mov QWORD PTR [rsp], r11
	sub rsp, 480
	.cfi_def_cfa_offset 608
	movdqu XMMWORD PTR [rsp+464], xmm0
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
	add rsp, 480
	.cfi_def_cfa_offset 128
	add rsp, 8
	.cfi_def_cfa_offset 120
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
	mov QWORD PTR [rsp+24], r11
	mov QWORD PTR [rsp+32], r11
	mov QWORD PTR [rsp+40], r11
	mov QWORD PTR [rsp+48], r11
	mov QWORD PTR [rsp+56], r11
	mov QWORD PTR [rsp+64], r11
	mov QWORD PTR [rsp+72], r11
	mov QWORD PTR [rsp+80], r11
	mov QWORD PTR [rsp+88], r11
	mov QWORD PTR [rsp+96], r11
	add rsp, 104
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6
