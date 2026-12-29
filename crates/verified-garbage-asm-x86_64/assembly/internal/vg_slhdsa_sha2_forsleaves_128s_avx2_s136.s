// The functions of `src/internal/vg_slhdsa_sha2_forsleaves_128s_avx2_s136.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_forsleaves_128s_avx2_s136:
	mov rdi, QWORD PTR [rbx+2712]
	mov r8, rbx
	add r8, 63
	and r8, -64
	mov rax, QWORD PTR [rbx+3320]
	bswap rax
	movzx ecx, BYTE PTR [rbx+3315]
	shl rcx, 24
	mov rdx, rax
	shr rdx, 40
	or rcx, rdx
	mov DWORD PTR [r8+736], ecx
	mov rdx, rax
	shr rdx, 8
	mov DWORD PTR [r8+740], edx
	shl rax, 24
	mov rdx, r12
	shr rdx, 16
	or rax, rdx
	or rax, 393216
	mov DWORD PTR [r8+744], eax
	mov rax, r13
	add rax, QWORD PTR [rbx+2736]
	mov DWORD PTR [r8+752], eax
	mov eax, 32768
	mov DWORD PTR [r8+756], eax
	mov eax, 816
	mov DWORD PTR [r8+760], eax
	mov eax, -1
	mov DWORD PTR [r8+764], eax
	mov eax, 0
	mov DWORD PTR [r8+748], eax
	mov rax, r12
	shl rax, 16
	mov DWORD PTR [r8+640], eax
	vpbroadcastd ymm8, DWORD PTR [r8+640]
	vmovdqu YMMWORD PTR [r8+640], ymm8
	vpxor ymm8, ymm8, ymm8
	vmovdqu YMMWORD PTR [r8+512], ymm8
	vmovdqu YMMWORD PTR [r8+544], ymm8
	vmovdqu YMMWORD PTR [r8+576], ymm8
	vmovdqu YMMWORD PTR [r8+608], ymm8
	mov r11, QWORD PTR [rbx+2736]
	add r11, QWORD PTR [rbx+2720]
	mov esi, 0
20:
	mov eax, DWORD PTR [rbx+3168]
	bswap eax
	mov DWORD PTR [r8], eax
	vpbroadcastd ymm8, DWORD PTR [r8]
	vmovdqu YMMWORD PTR [r8], ymm8
	mov eax, DWORD PTR [rbx+3172]
	bswap eax
	mov DWORD PTR [r8+32], eax
	vpbroadcastd ymm8, DWORD PTR [r8+32]
	vmovdqu YMMWORD PTR [r8+32], ymm8
	mov eax, DWORD PTR [rbx+3176]
	bswap eax
	mov DWORD PTR [r8+64], eax
	vpbroadcastd ymm8, DWORD PTR [r8+64]
	vmovdqu YMMWORD PTR [r8+64], ymm8
	mov eax, DWORD PTR [rbx+3180]
	bswap eax
	mov DWORD PTR [r8+96], eax
	vpbroadcastd ymm8, DWORD PTR [r8+96]
	vmovdqu YMMWORD PTR [r8+96], ymm8
	mov r10d, 0
21:
	mov DWORD PTR [r8+r10*4+672], r11d
	mov DWORD PTR [r8+r10*4+704], r11d
	add r11, 1
	add r10, 1
	cmp r10, 8
	jne 21b
	call {vg_slhdsa_sha2_hash_n16_avx2}
	vmovdqu ymm9, YMMWORD PTR [r8+704]
	vpbroadcastd ymm8, DWORD PTR [r8+752]
	vpxor ymm9, ymm9, ymm8
	vpbroadcastd ymm8, DWORD PTR [r8+764]
	vpaddd ymm9, ymm9, ymm8
	vpsrad ymm9, ymm9, 31
	vmovdqu ymm8, YMMWORD PTR [r8+512]
	vpxor ymm0, ymm0, ymm8
	vpand ymm0, ymm0, ymm9
	vpxor ymm8, ymm8, ymm0
	vmovdqu YMMWORD PTR [r8+512], ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+544]
	vpxor ymm1, ymm1, ymm8
	vpand ymm1, ymm1, ymm9
	vpxor ymm8, ymm8, ymm1
	vmovdqu YMMWORD PTR [r8+544], ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+576]
	vpxor ymm2, ymm2, ymm8
	vpand ymm2, ymm2, ymm9
	vpxor ymm8, ymm8, ymm2
	vmovdqu YMMWORD PTR [r8+576], ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+608]
	vpxor ymm3, ymm3, ymm8
	vpand ymm3, ymm3, ymm9
	vpxor ymm8, ymm8, ymm3
	vmovdqu YMMWORD PTR [r8+608], ymm8
	mov eax, DWORD PTR [r8+744]
	xor eax, 327680
	mov DWORD PTR [r8+744], eax
	call {vg_slhdsa_sha2_hash_n16_avx2}
	mov eax, DWORD PTR [r8+744]
	xor eax, 327680
	mov DWORD PTR [r8+744], eax
	mov r10d, 0
22:
	mov eax, DWORD PTR [r8+r10*4]
	bswap eax
	mov DWORD PTR [rbx+rsi*1+12640], eax
	mov eax, DWORD PTR [r8+r10*4+32]
	bswap eax
	mov DWORD PTR [rbx+rsi*1+12644], eax
	mov eax, DWORD PTR [r8+r10*4+64]
	bswap eax
	mov DWORD PTR [rbx+rsi*1+12648], eax
	mov eax, DWORD PTR [r8+r10*4+96]
	bswap eax
	mov DWORD PTR [rbx+rsi*1+12652], eax
	add rsi, 16
	add r10, 1
	cmp r10, 8
	jne 22b
	cmp rsi, 8192
	jne 20b
	mov r10d, 0
23:
	mov eax, DWORD PTR [r8+r10*4+512]
	bswap eax
	mov ecx, DWORD PTR [rdi]
	xor rax, rcx
	mov DWORD PTR [rdi], eax
	mov eax, DWORD PTR [r8+r10*4+544]
	bswap eax
	mov ecx, DWORD PTR [rdi+4]
	xor rax, rcx
	mov DWORD PTR [rdi+4], eax
	mov eax, DWORD PTR [r8+r10*4+576]
	bswap eax
	mov ecx, DWORD PTR [rdi+8]
	xor rax, rcx
	mov DWORD PTR [rdi+8], eax
	mov eax, DWORD PTR [r8+r10*4+608]
	bswap eax
	mov ecx, DWORD PTR [rdi+12]
	xor rax, rcx
	mov DWORD PTR [rdi+12], eax
	add r10, 1
	cmp r10, 8
	jne 23b
	vzeroupper
	ret
	.p2align 6
