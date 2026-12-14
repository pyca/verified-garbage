// The functions of `src/internal/vg_mlkem768_kpke_keygen_ntt.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem768_kpke_keygen_ntt:
	mov QWORD PTR [r8+3072], rbp
	mov QWORD PTR [r8+3080], r12
	mov QWORD PTR [r8+3088], r13
	mov QWORD PTR [r8+3096], r14
	mov QWORD PTR [r8+3104], r15
	mov QWORD PTR [r8+3112], rbx
	mov rbx, r8
	mov r13, rdi
	mov r12, rsi
	mov rbp, rdx
	mov r15, rcx
	mov rdx, r15
	add rdx, 0
	mov r9, r12
	add r9, 0
	pxor xmm4, xmm4
	mov ecx, 32
20:
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqa xmm1, xmm0
	punpcklwd xmm0, xmm4
	punpckhwd xmm1, xmm4
	movdqu XMMWORD PTR [r9], xmm0
	movdqu XMMWORD PTR [r9+16], xmm1
	add r9, 32
	add rdx, 16
	sub rcx, 1
	jne 20b
	mov rdx, r15
	add rdx, 512
	mov r9, r12
	add r9, 1024
	pxor xmm4, xmm4
	mov ecx, 32
21:
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqa xmm1, xmm0
	punpcklwd xmm0, xmm4
	punpckhwd xmm1, xmm4
	movdqu XMMWORD PTR [r9], xmm0
	movdqu XMMWORD PTR [r9+16], xmm1
	add r9, 32
	add rdx, 16
	sub rcx, 1
	jne 21b
	mov rdx, r15
	add rdx, 1024
	mov r9, r12
	add r9, 2048
	pxor xmm4, xmm4
	mov ecx, 32
22:
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqa xmm1, xmm0
	punpcklwd xmm0, xmm4
	punpckhwd xmm1, xmm4
	movdqu XMMWORD PTR [r9], xmm0
	movdqu XMMWORD PTR [r9+16], xmm1
	add r9, 32
	add rdx, 16
	sub rcx, 1
	jne 22b
	add r15, 1536
	mov r14d, 3
	call {vg_mlkem16_ntt_kg_avx2}
	sub r12, 3072
	mov rdi, r12
	add rdi, 0
	mov rsi, r13
	add rsi, 0
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+1248]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+1280]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm10, YMMWORD PTR [rax+1312]
	mov ecx, 8
23:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rdi+32]
	vpackssdw ymm0, ymm0, ymm1
	vpermq ymm0, ymm0, 216
	vpsrld ymm1, ymm0, 16
	vpslld ymm1, ymm1, 12
	vpslld ymm0, ymm0, 16
	vpsrld ymm0, ymm0, 16
	vpaddd ymm0, ymm0, ymm1
	vpshufb ymm0, ymm0, ymm8
	vmovdqu ymm2, YMMWORD PTR [rdi+64]
	vmovdqu ymm3, YMMWORD PTR [rdi+96]
	vpackssdw ymm2, ymm2, ymm3
	vpermq ymm2, ymm2, 216
	vpsrld ymm3, ymm2, 16
	vpslld ymm3, ymm3, 12
	vpslld ymm2, ymm2, 16
	vpsrld ymm2, ymm2, 16
	vpaddd ymm2, ymm2, ymm3
	vpshufb ymm2, ymm2, ymm8
	vpermd ymm0, ymm9, ymm0
	vpermd ymm2, ymm10, ymm2
	vpblendd ymm0, ymm0, ymm2, 192
	vmovdqu YMMWORD PTR [rsi], ymm0
	vmovdqu XMMWORD PTR [rsi+32], xmm2
	add rdi, 128
	add rsi, 48
	sub rcx, 1
	jne 23b
	vzeroupper
	mov rdi, r12
	add rdi, 1024
	mov rsi, r13
	add rsi, 384
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+1248]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+1280]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm10, YMMWORD PTR [rax+1312]
	mov ecx, 8
24:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rdi+32]
	vpackssdw ymm0, ymm0, ymm1
	vpermq ymm0, ymm0, 216
	vpsrld ymm1, ymm0, 16
	vpslld ymm1, ymm1, 12
	vpslld ymm0, ymm0, 16
	vpsrld ymm0, ymm0, 16
	vpaddd ymm0, ymm0, ymm1
	vpshufb ymm0, ymm0, ymm8
	vmovdqu ymm2, YMMWORD PTR [rdi+64]
	vmovdqu ymm3, YMMWORD PTR [rdi+96]
	vpackssdw ymm2, ymm2, ymm3
	vpermq ymm2, ymm2, 216
	vpsrld ymm3, ymm2, 16
	vpslld ymm3, ymm3, 12
	vpslld ymm2, ymm2, 16
	vpsrld ymm2, ymm2, 16
	vpaddd ymm2, ymm2, ymm3
	vpshufb ymm2, ymm2, ymm8
	vpermd ymm0, ymm9, ymm0
	vpermd ymm2, ymm10, ymm2
	vpblendd ymm0, ymm0, ymm2, 192
	vmovdqu YMMWORD PTR [rsi], ymm0
	vmovdqu XMMWORD PTR [rsi+32], xmm2
	add rdi, 128
	add rsi, 48
	sub rcx, 1
	jne 24b
	vzeroupper
	mov rdi, r12
	add rdi, 2048
	mov rsi, r13
	add rsi, 768
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+1248]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+1280]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm10, YMMWORD PTR [rax+1312]
	mov ecx, 8
25:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rdi+32]
	vpackssdw ymm0, ymm0, ymm1
	vpermq ymm0, ymm0, 216
	vpsrld ymm1, ymm0, 16
	vpslld ymm1, ymm1, 12
	vpslld ymm0, ymm0, 16
	vpsrld ymm0, ymm0, 16
	vpaddd ymm0, ymm0, ymm1
	vpshufb ymm0, ymm0, ymm8
	vmovdqu ymm2, YMMWORD PTR [rdi+64]
	vmovdqu ymm3, YMMWORD PTR [rdi+96]
	vpackssdw ymm2, ymm2, ymm3
	vpermq ymm2, ymm2, 216
	vpsrld ymm3, ymm2, 16
	vpslld ymm3, ymm3, 12
	vpslld ymm2, ymm2, 16
	vpsrld ymm2, ymm2, 16
	vpaddd ymm2, ymm2, ymm3
	vpshufb ymm2, ymm2, ymm8
	vpermd ymm0, ymm9, ymm0
	vpermd ymm2, ymm10, ymm2
	vpblendd ymm0, ymm0, ymm2, 192
	vmovdqu YMMWORD PTR [rsi], ymm0
	vmovdqu XMMWORD PTR [rsi+32], xmm2
	add rdi, 128
	add rsi, 48
	sub rcx, 1
	jne 25b
	vzeroupper
	mov rbp, QWORD PTR [rbx+3072]
	mov r12, QWORD PTR [rbx+3080]
	mov r13, QWORD PTR [rbx+3088]
	mov r14, QWORD PTR [rbx+3096]
	mov r15, QWORD PTR [rbx+3104]
	mov rbx, QWORD PTR [rbx+3112]
	ret
	.p2align 6
