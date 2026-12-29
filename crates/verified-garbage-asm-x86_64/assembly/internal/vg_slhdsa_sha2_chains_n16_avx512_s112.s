// The functions of `src/internal/vg_slhdsa_sha2_chains_n16_avx512_s112.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_chains_n16_avx512_s112:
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
	mov DWORD PTR [r8+1472], ecx
	mov rdx, rax
	shr rdx, 8
	mov DWORD PTR [r8+1476], edx
	shl rax, 24
	mov DWORD PTR [r8+1480], eax
	mov eax, 32768
	mov DWORD PTR [r8+1492], eax
	mov eax, 816
	mov DWORD PTR [r8+1496], eax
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
	mov DWORD PTR [r8+r10*4+1408], edx
	mov rcx, rax
	shl rcx, 16
	mov DWORD PTR [r8+r10*4+1344], ecx
	mov rcx, r12
	shl rcx, 16
	mov DWORD PTR [r8+r10*4+1280], ecx
	shl rax, 4
	add rax, r13
	mov ecx, DWORD PTR [rax]
	bswap ecx
	mov DWORD PTR [r8+r10*4], ecx
	mov DWORD PTR [r8+r10*4+1024], ecx
	mov ecx, DWORD PTR [rax+4]
	bswap ecx
	mov DWORD PTR [r8+r10*4+64], ecx
	mov DWORD PTR [r8+r10*4+1088], ecx
	mov ecx, DWORD PTR [rax+8]
	bswap ecx
	mov DWORD PTR [r8+r10*4+128], ecx
	mov DWORD PTR [r8+r10*4+1152], ecx
	mov ecx, DWORD PTR [rax+12]
	bswap ecx
	mov DWORD PTR [r8+r10*4+192], ecx
	mov DWORD PTR [r8+r10*4+1216], ecx
	add r10, 1
	cmp r10, 16
	jne 23b
	mov DWORD PTR [r8+1488], esi
	mov rax, rsi
	shl rax, 16
	mov DWORD PTR [r8+1484], eax
	cmp rsi, 15
	jb 24f
	jmp 25f
24:
26:
	call {vg_slhdsa_sha2_hash_n16_avx512}
	vmovdqu32 zmm9, ZMMWORD PTR [r8+1408]
	vpbroadcastd zmm8, DWORD PTR [r8+1488]
	vpaddd zmm9, zmm9, zmm8
	vpsrad zmm9, zmm9, 31
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1024]
	vpxord zmm8, zmm8, zmm0
	vpandq zmm8, zmm8, zmm9
	vpxord zmm0, zmm0, zmm8
	vmovdqu32 ZMMWORD PTR [r8], zmm0
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1088]
	vpxord zmm8, zmm8, zmm1
	vpandq zmm8, zmm8, zmm9
	vpxord zmm1, zmm1, zmm8
	vmovdqu32 ZMMWORD PTR [r8+64], zmm1
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1152]
	vpxord zmm8, zmm8, zmm2
	vpandq zmm8, zmm8, zmm9
	vpxord zmm2, zmm2, zmm8
	vmovdqu32 ZMMWORD PTR [r8+128], zmm2
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1216]
	vpxord zmm8, zmm8, zmm3
	vpandq zmm8, zmm8, zmm9
	vpxord zmm3, zmm3, zmm8
	vmovdqu32 ZMMWORD PTR [r8+192], zmm3
	add rsi, 1
	mov DWORD PTR [r8+1488], esi
	mov rax, rsi
	shl rax, 16
	mov DWORD PTR [r8+1484], eax
	cmp rsi, 15
	jne 26b
25:
	mov r10d, 0
27:
	mov eax, DWORD PTR [r8+r10*4+1344]
	shr rax, 12
	add rax, rbx
	mov ecx, DWORD PTR [r8+r10*4]
	bswap ecx
	mov DWORD PTR [rax+3856], ecx
	mov ecx, DWORD PTR [r8+r10*4+64]
	bswap ecx
	mov DWORD PTR [rax+3860], ecx
	mov ecx, DWORD PTR [r8+r10*4+128]
	bswap ecx
	mov DWORD PTR [rax+3864], ecx
	mov ecx, DWORD PTR [r8+r10*4+192]
	bswap ecx
	mov DWORD PTR [rax+3868], ecx
	add r10, 1
	cmp r10, 16
	jne 27b
	add r11, 16
	cmp r11, 35
	jb 22b
	vzeroupper
	ret
	.p2align 6
