// The functions of `src/internal/vg_mldsa_bounded_streams4_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_bounded_streams4_avx512:
	mov r10, rdx
	add r10, 8192
	mov r11, rdx
	mov rax, QWORD PTR [rdi]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10], ymm0
	mov rax, QWORD PTR [rdi+8]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+32], ymm0
	mov rax, QWORD PTR [rdi+16]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+64], ymm0
	mov rax, QWORD PTR [rdi+24]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+96], ymm0
	mov rax, QWORD PTR [rdi+32]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+128], ymm0
	mov rax, QWORD PTR [rdi+40]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+160], ymm0
	mov rax, QWORD PTR [rdi+48]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+192], ymm0
	mov rax, QWORD PTR [rdi+56]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+224], ymm0
	mov eax, esi
	add eax, 2031616
	mov QWORD PTR [r10+256], rax
	mov eax, esi
	add eax, 2031617
	mov QWORD PTR [r10+264], rax
	mov eax, esi
	add eax, 2031618
	mov QWORD PTR [r10+272], rax
	mov eax, esi
	add eax, 2031619
	mov QWORD PTR [r10+280], rax
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [r10+288], ymm0
	vmovdqu YMMWORD PTR [r10+320], ymm0
	vmovdqu YMMWORD PTR [r10+352], ymm0
	vmovdqu YMMWORD PTR [r10+384], ymm0
	vmovdqu YMMWORD PTR [r10+416], ymm0
	vmovdqu YMMWORD PTR [r10+448], ymm0
	vmovdqu YMMWORD PTR [r10+480], ymm0
	vmovdqu YMMWORD PTR [r10+544], ymm0
	vmovdqu YMMWORD PTR [r10+576], ymm0
	vmovdqu YMMWORD PTR [r10+608], ymm0
	vmovdqu YMMWORD PTR [r10+640], ymm0
	vmovdqu YMMWORD PTR [r10+672], ymm0
	vmovdqu YMMWORD PTR [r10+704], ymm0
	vmovdqu YMMWORD PTR [r10+736], ymm0
	vmovdqu YMMWORD PTR [r10+768], ymm0
	movabs rax, -9223372036854775808
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+512], ymm0
	mov r8, r11
	add r8, 840
	mov r9d, 2
20:
	mov rdi, r10
	mov rsi, r10
	add rsi, 800
	call {vg_keccak_f1600x4_avx512vl}
	mov rdi, r10
	mov rsi, r8
	mov ecx, 17
21:
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [rsi+2048], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rsi+4096], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [rsi+6144], rax
	add rdi, 32
	add rsi, 8
	sub rcx, 1
	jne 21b
	add r8, 136
	sub r9, 1
	jne 20b
	mov rdi, r10
	mov rsi, r11
	mov ecx, 25
22:
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [rsi+2048], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rsi+4096], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [rsi+6144], rax
	add rdi, 32
	add rsi, 8
	sub rcx, 1
	jne 22b
	vzeroupper
	mov eax, 1
	ret
	.p2align 6
