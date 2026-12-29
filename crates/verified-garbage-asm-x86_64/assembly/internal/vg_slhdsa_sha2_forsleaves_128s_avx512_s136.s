// The functions of `src/internal/vg_slhdsa_sha2_forsleaves_128s_avx512_s136.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_forsleaves_128s_avx512_s136:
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
	mov DWORD PTR [r8+1472], ecx
	mov rdx, rax
	shr rdx, 8
	mov DWORD PTR [r8+1476], edx
	shl rax, 24
	mov rdx, r12
	shr rdx, 16
	or rax, rdx
	or rax, 393216
	mov DWORD PTR [r8+1480], eax
	mov rax, r13
	add rax, QWORD PTR [rbx+2736]
	mov DWORD PTR [r8+1488], eax
	mov eax, 32768
	mov DWORD PTR [r8+1492], eax
	mov eax, 816
	mov DWORD PTR [r8+1496], eax
	mov eax, -1
	mov DWORD PTR [r8+1500], eax
	mov eax, 0
	mov DWORD PTR [r8+1484], eax
	mov rax, r12
	shl rax, 16
	mov DWORD PTR [r8+1280], eax
	vpbroadcastd zmm8, DWORD PTR [r8+1280]
	vmovdqu32 ZMMWORD PTR [r8+1280], zmm8
	vpxord zmm8, zmm8, zmm8
	vmovdqu32 ZMMWORD PTR [r8+1024], zmm8
	vmovdqu32 ZMMWORD PTR [r8+1088], zmm8
	vmovdqu32 ZMMWORD PTR [r8+1152], zmm8
	vmovdqu32 ZMMWORD PTR [r8+1216], zmm8
	mov r11, QWORD PTR [rbx+2736]
	add r11, QWORD PTR [rbx+2720]
	mov esi, 0
20:
	mov eax, DWORD PTR [rbx+3168]
	bswap eax
	mov DWORD PTR [r8], eax
	vpbroadcastd zmm8, DWORD PTR [r8]
	vmovdqu32 ZMMWORD PTR [r8], zmm8
	mov eax, DWORD PTR [rbx+3172]
	bswap eax
	mov DWORD PTR [r8+64], eax
	vpbroadcastd zmm8, DWORD PTR [r8+64]
	vmovdqu32 ZMMWORD PTR [r8+64], zmm8
	mov eax, DWORD PTR [rbx+3176]
	bswap eax
	mov DWORD PTR [r8+128], eax
	vpbroadcastd zmm8, DWORD PTR [r8+128]
	vmovdqu32 ZMMWORD PTR [r8+128], zmm8
	mov eax, DWORD PTR [rbx+3180]
	bswap eax
	mov DWORD PTR [r8+192], eax
	vpbroadcastd zmm8, DWORD PTR [r8+192]
	vmovdqu32 ZMMWORD PTR [r8+192], zmm8
	mov r10d, 0
21:
	mov DWORD PTR [r8+r10*4+1344], r11d
	mov DWORD PTR [r8+r10*4+1408], r11d
	add r11, 1
	add r10, 1
	cmp r10, 16
	jne 21b
	call {vg_slhdsa_sha2_hash_n16_avx512}
	vmovdqu32 zmm9, ZMMWORD PTR [r8+1408]
	vpbroadcastd zmm8, DWORD PTR [r8+1488]
	vpxord zmm9, zmm9, zmm8
	vpbroadcastd zmm8, DWORD PTR [r8+1500]
	vpaddd zmm9, zmm9, zmm8
	vpsrad zmm9, zmm9, 31
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1024]
	vpxord zmm0, zmm0, zmm8
	vpandq zmm0, zmm0, zmm9
	vpxord zmm8, zmm8, zmm0
	vmovdqu32 ZMMWORD PTR [r8+1024], zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1088]
	vpxord zmm1, zmm1, zmm8
	vpandq zmm1, zmm1, zmm9
	vpxord zmm8, zmm8, zmm1
	vmovdqu32 ZMMWORD PTR [r8+1088], zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1152]
	vpxord zmm2, zmm2, zmm8
	vpandq zmm2, zmm2, zmm9
	vpxord zmm8, zmm8, zmm2
	vmovdqu32 ZMMWORD PTR [r8+1152], zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1216]
	vpxord zmm3, zmm3, zmm8
	vpandq zmm3, zmm3, zmm9
	vpxord zmm8, zmm8, zmm3
	vmovdqu32 ZMMWORD PTR [r8+1216], zmm8
	mov eax, DWORD PTR [r8+1480]
	xor eax, 327680
	mov DWORD PTR [r8+1480], eax
	call {vg_slhdsa_sha2_hash_n16_avx512}
	mov eax, DWORD PTR [r8+1480]
	xor eax, 327680
	mov DWORD PTR [r8+1480], eax
	mov r10d, 0
22:
	mov eax, DWORD PTR [r8+r10*4]
	bswap eax
	mov DWORD PTR [rbx+rsi*1+12640], eax
	mov eax, DWORD PTR [r8+r10*4+64]
	bswap eax
	mov DWORD PTR [rbx+rsi*1+12644], eax
	mov eax, DWORD PTR [r8+r10*4+128]
	bswap eax
	mov DWORD PTR [rbx+rsi*1+12648], eax
	mov eax, DWORD PTR [r8+r10*4+192]
	bswap eax
	mov DWORD PTR [rbx+rsi*1+12652], eax
	add rsi, 16
	add r10, 1
	cmp r10, 16
	jne 22b
	cmp rsi, 8192
	jne 20b
	mov r10d, 0
23:
	mov eax, DWORD PTR [r8+r10*4+1024]
	bswap eax
	mov ecx, DWORD PTR [rdi]
	xor rax, rcx
	mov DWORD PTR [rdi], eax
	mov eax, DWORD PTR [r8+r10*4+1088]
	bswap eax
	mov ecx, DWORD PTR [rdi+4]
	xor rax, rcx
	mov DWORD PTR [rdi+4], eax
	mov eax, DWORD PTR [r8+r10*4+1152]
	bswap eax
	mov ecx, DWORD PTR [rdi+8]
	xor rax, rcx
	mov DWORD PTR [rdi+8], eax
	mov eax, DWORD PTR [r8+r10*4+1216]
	bswap eax
	mov ecx, DWORD PTR [rdi+12]
	xor rax, rcx
	mov DWORD PTR [rdi+12], eax
	add r10, 1
	cmp r10, 16
	jne 23b
	vzeroupper
	ret
	.p2align 6
