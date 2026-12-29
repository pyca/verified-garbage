// The functions of `src/internal/vg_slhdsa_sha2_chains_n16_avx2_s112.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_chains_n16_avx2_s112:
	mov ecx, 0
	mov esi, 0
20:
	mov edx, 0
21:
	movzx eax, BYTE PTR [rbx+rdx*1+30368]
	xor rax, rcx
	sub rax, 1
	shr rax, 63
	mov BYTE PTR [rbx+rsi*1+3040], dl
	add rsi, rax
	add rdx, 1
	cmp rdx, 35
	jne 21b
	add rcx, 1
	cmp rcx, 16
	jne 20b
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
	mov DWORD PTR [r8+744], eax
	mov eax, 32768
	mov DWORD PTR [r8+756], eax
	mov eax, 816
	mov DWORD PTR [r8+760], eax
	mov r11d, 0
22:
	mov esi, 15
	mov r10d, 0
23:
	mov rax, r11
	add rax, r10
	mov ecx, 34
	cmp rax, rcx
	cmova rax, rcx
	movzx eax, BYTE PTR [rbx+rax*1+3040]
	movzx ecx, BYTE PTR [rbx+rax*1+30368]
	cmp rsi, rcx
	cmova rsi, rcx
	mov edx, 0
	sub rdx, rcx
	mov DWORD PTR [r8+r10*4+704], edx
	mov rcx, rax
	shl rcx, 16
	mov DWORD PTR [r8+r10*4+672], ecx
	mov rcx, r12
	shl rcx, 16
	mov DWORD PTR [r8+r10*4+640], ecx
	shl rax, 4
	add rax, r13
	mov ecx, DWORD PTR [rax]
	bswap ecx
	mov DWORD PTR [r8+r10*4], ecx
	mov DWORD PTR [r8+r10*4+512], ecx
	mov ecx, DWORD PTR [rax+4]
	bswap ecx
	mov DWORD PTR [r8+r10*4+32], ecx
	mov DWORD PTR [r8+r10*4+544], ecx
	mov ecx, DWORD PTR [rax+8]
	bswap ecx
	mov DWORD PTR [r8+r10*4+64], ecx
	mov DWORD PTR [r8+r10*4+576], ecx
	mov ecx, DWORD PTR [rax+12]
	bswap ecx
	mov DWORD PTR [r8+r10*4+96], ecx
	mov DWORD PTR [r8+r10*4+608], ecx
	add r10, 1
	cmp r10, 8
	jne 23b
	mov DWORD PTR [r8+752], esi
	mov rax, rsi
	shl rax, 16
	mov DWORD PTR [r8+748], eax
	cmp rsi, 15
	jb 24f
	jmp 25f
24:
26:
	call {vg_slhdsa_sha2_hash_n16_avx2}
	vmovdqu ymm9, YMMWORD PTR [r8+704]
	vpbroadcastd ymm8, DWORD PTR [r8+752]
	vpaddd ymm9, ymm9, ymm8
	vpsrad ymm9, ymm9, 31
	vmovdqu ymm8, YMMWORD PTR [r8+512]
	vpxor ymm8, ymm8, ymm0
	vpand ymm8, ymm8, ymm9
	vpxor ymm0, ymm0, ymm8
	vmovdqu YMMWORD PTR [r8], ymm0
	vmovdqu ymm8, YMMWORD PTR [r8+544]
	vpxor ymm8, ymm8, ymm1
	vpand ymm8, ymm8, ymm9
	vpxor ymm1, ymm1, ymm8
	vmovdqu YMMWORD PTR [r8+32], ymm1
	vmovdqu ymm8, YMMWORD PTR [r8+576]
	vpxor ymm8, ymm8, ymm2
	vpand ymm8, ymm8, ymm9
	vpxor ymm2, ymm2, ymm8
	vmovdqu YMMWORD PTR [r8+64], ymm2
	vmovdqu ymm8, YMMWORD PTR [r8+608]
	vpxor ymm8, ymm8, ymm3
	vpand ymm8, ymm8, ymm9
	vpxor ymm3, ymm3, ymm8
	vmovdqu YMMWORD PTR [r8+96], ymm3
	add rsi, 1
	mov DWORD PTR [r8+752], esi
	mov rax, rsi
	shl rax, 16
	mov DWORD PTR [r8+748], eax
	cmp rsi, 15
	jne 26b
25:
	mov r10d, 0
27:
	mov eax, DWORD PTR [r8+r10*4+672]
	shr rax, 12
	add rax, rbx
	mov ecx, DWORD PTR [r8+r10*4]
	bswap ecx
	mov DWORD PTR [rax+3856], ecx
	mov ecx, DWORD PTR [r8+r10*4+32]
	bswap ecx
	mov DWORD PTR [rax+3860], ecx
	mov ecx, DWORD PTR [r8+r10*4+64]
	bswap ecx
	mov DWORD PTR [rax+3864], ecx
	mov ecx, DWORD PTR [r8+r10*4+96]
	bswap ecx
	mov DWORD PTR [rax+3868], ecx
	add r10, 1
	cmp r10, 8
	jne 27b
	add r11, 8
	cmp r11, 35
	jb 22b
	vzeroupper
	ret
	.p2align 6
