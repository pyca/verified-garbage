// The functions of `src/internal/vg_slhdsa_sha2_wots4_chains_n16_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_wots4_chains_n16_avx512:
	mov QWORD PTR [rdi+2400], rbx
	mov QWORD PTR [rdi+2408], r12
	mov QWORD PTR [rdi+2416], r13
	mov QWORD PTR [rdi+2424], r14
	mov QWORD PTR [rdi+2432], r15
	mov rbx, rdi
	mov r12, rsi
	mov r15, rcx
	mov QWORD PTR [rbx+2448], rdx
	mov r10, r12
	add r10, 0
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3332], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3844], eax
	mov eax, 16777216
	mov DWORD PTR [rbx+3840], eax
	mov eax, 0
	mov DWORD PTR [rbx+3848], eax
	mov eax, 0
	mov DWORD PTR [rbx+3852], eax
	mov r10, r12
	add r10, 1
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3460], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+6052], eax
	mov eax, 16777216
	mov DWORD PTR [rbx+6048], eax
	mov eax, 0
	mov DWORD PTR [rbx+6056], eax
	mov eax, 0
	mov DWORD PTR [rbx+6060], eax
	mov r10, r12
	add r10, 2
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3588], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+8260], eax
	mov eax, 16777216
	mov DWORD PTR [rbx+8256], eax
	mov eax, 0
	mov DWORD PTR [rbx+8264], eax
	mov eax, 0
	mov DWORD PTR [rbx+8268], eax
	mov r10, r12
	add r10, 3
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3716], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+10468], eax
	mov eax, 16777216
	mov DWORD PTR [rbx+10464], eax
	mov eax, 0
	mov DWORD PTR [rbx+10472], eax
	mov eax, 0
	mov DWORD PTR [rbx+10476], eax
	mov r13d, 0
20:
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
	or rax, 327680
	mov DWORD PTR [r8+1480], eax
	mov r14d, 0
	mov DWORD PTR [r8+1484], r14d
	mov DWORD PTR [r8+1488], r14d
	mov eax, 32768
	mov DWORD PTR [r8+1492], eax
	mov eax, 816
	mov DWORD PTR [r8+1496], eax
	mov eax, -1
	mov DWORD PTR [r8+1500], eax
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
	mov rax, r10
	and rax, 3
	add rax, r12
	shl rax, 16
	mov DWORD PTR [r8+r10*4+1280], eax
	mov rax, r10
	shr rax, 2
	add rax, r13
	movzx ecx, BYTE PTR [rbx+rax*1+30368]
	mov DWORD PTR [r8+r10*4+1408], ecx
	shl rax, 16
	mov DWORD PTR [r8+r10*4+1344], eax
	add r10, 1
	cmp r10, 16
	jne 21b
22:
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
	and eax, -16777216
	mov DWORD PTR [r8+1480], eax
	mov rax, r14
	shl rax, 16
	mov DWORD PTR [r8+1484], eax
	add r14, 1
	mov DWORD PTR [r8+1488], r14d
	cmp r14, 16
	jne 22b
	mov r10, r13
	add r10, 4
	mov eax, 35
	cmp r10, rax
	cmova r10, rax
23:
	movzx r14d, BYTE PTR [rbx+r13*1+30368]
	mov eax, DWORD PTR [r8+1024]
	bswap eax
	mov DWORD PTR [rbx+3344], eax
	mov eax, DWORD PTR [r8+1088]
	bswap eax
	mov DWORD PTR [rbx+3348], eax
	mov eax, DWORD PTR [r8+1152]
	bswap eax
	mov DWORD PTR [rbx+3352], eax
	mov eax, DWORD PTR [r8+1216]
	bswap eax
	mov DWORD PTR [rbx+3356], eax
	mov eax, DWORD PTR [r8+1028]
	bswap eax
	mov DWORD PTR [rbx+3472], eax
	mov eax, DWORD PTR [r8+1092]
	bswap eax
	mov DWORD PTR [rbx+3476], eax
	mov eax, DWORD PTR [r8+1156]
	bswap eax
	mov DWORD PTR [rbx+3480], eax
	mov eax, DWORD PTR [r8+1220]
	bswap eax
	mov DWORD PTR [rbx+3484], eax
	mov eax, DWORD PTR [r8+1032]
	bswap eax
	mov DWORD PTR [rbx+3600], eax
	mov eax, DWORD PTR [r8+1096]
	bswap eax
	mov DWORD PTR [rbx+3604], eax
	mov eax, DWORD PTR [r8+1160]
	bswap eax
	mov DWORD PTR [rbx+3608], eax
	mov eax, DWORD PTR [r8+1224]
	bswap eax
	mov DWORD PTR [rbx+3612], eax
	mov eax, DWORD PTR [r8+1036]
	bswap eax
	mov DWORD PTR [rbx+3728], eax
	mov eax, DWORD PTR [r8+1100]
	bswap eax
	mov DWORD PTR [rbx+3732], eax
	mov eax, DWORD PTR [r8+1164]
	bswap eax
	mov DWORD PTR [rbx+3736], eax
	mov eax, DWORD PTR [r8+1228]
	bswap eax
	mov DWORD PTR [rbx+3740], eax
	movzx ecx, BYTE PTR [rbx+r13*1+30368]
	mov rdx, r14
	xor rdx, rcx
	mov rsi, r13
	shl rsi, 4
	add rsi, r15
	mov rax, r12
	add rax, 0
	xor rax, QWORD PTR [rbx+2448]
	or rax, rdx
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rsi]
	mov rcx, QWORD PTR [rbx+3344]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rsi+8]
	mov rcx, QWORD PTR [rbx+3352]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+8], rax
	mov rax, r12
	add rax, 1
	xor rax, QWORD PTR [rbx+2448]
	or rax, rdx
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rsi]
	mov rcx, QWORD PTR [rbx+3472]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rsi+8]
	mov rcx, QWORD PTR [rbx+3480]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+8], rax
	mov rax, r12
	add rax, 2
	xor rax, QWORD PTR [rbx+2448]
	or rax, rdx
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rsi]
	mov rcx, QWORD PTR [rbx+3600]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rsi+8]
	mov rcx, QWORD PTR [rbx+3608]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+8], rax
	mov rax, r12
	add rax, 3
	xor rax, QWORD PTR [rbx+2448]
	or rax, rdx
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rsi]
	mov rcx, QWORD PTR [rbx+3728]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rsi+8]
	mov rcx, QWORD PTR [rbx+3736]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+8], rax
	mov eax, DWORD PTR [r8]
	bswap eax
	mov DWORD PTR [rbx+3344], eax
	mov eax, DWORD PTR [r8+64]
	bswap eax
	mov DWORD PTR [rbx+3348], eax
	mov eax, DWORD PTR [r8+128]
	bswap eax
	mov DWORD PTR [rbx+3352], eax
	mov eax, DWORD PTR [r8+192]
	bswap eax
	mov DWORD PTR [rbx+3356], eax
	mov eax, DWORD PTR [r8+4]
	bswap eax
	mov DWORD PTR [rbx+3472], eax
	mov eax, DWORD PTR [r8+68]
	bswap eax
	mov DWORD PTR [rbx+3476], eax
	mov eax, DWORD PTR [r8+132]
	bswap eax
	mov DWORD PTR [rbx+3480], eax
	mov eax, DWORD PTR [r8+196]
	bswap eax
	mov DWORD PTR [rbx+3484], eax
	mov eax, DWORD PTR [r8+8]
	bswap eax
	mov DWORD PTR [rbx+3600], eax
	mov eax, DWORD PTR [r8+72]
	bswap eax
	mov DWORD PTR [rbx+3604], eax
	mov eax, DWORD PTR [r8+136]
	bswap eax
	mov DWORD PTR [rbx+3608], eax
	mov eax, DWORD PTR [r8+200]
	bswap eax
	mov DWORD PTR [rbx+3612], eax
	mov eax, DWORD PTR [r8+12]
	bswap eax
	mov DWORD PTR [rbx+3728], eax
	mov eax, DWORD PTR [r8+76]
	bswap eax
	mov DWORD PTR [rbx+3732], eax
	mov eax, DWORD PTR [r8+140]
	bswap eax
	mov DWORD PTR [rbx+3736], eax
	mov eax, DWORD PTR [r8+204]
	bswap eax
	mov DWORD PTR [rbx+3740], eax
	mov rdx, r13
	shl rdx, 4
	add rdx, rbx
	mov rax, QWORD PTR [rbx+3344]
	mov QWORD PTR [rdx+3856], rax
	mov rax, QWORD PTR [rbx+3352]
	mov QWORD PTR [rdx+3864], rax
	mov rax, QWORD PTR [rbx+3472]
	mov QWORD PTR [rdx+6064], rax
	mov rax, QWORD PTR [rbx+3480]
	mov QWORD PTR [rdx+6072], rax
	mov rax, QWORD PTR [rbx+3600]
	mov QWORD PTR [rdx+8272], rax
	mov rax, QWORD PTR [rbx+3608]
	mov QWORD PTR [rdx+8280], rax
	mov rax, QWORD PTR [rbx+3728]
	mov QWORD PTR [rdx+10480], rax
	mov rax, QWORD PTR [rbx+3736]
	mov QWORD PTR [rdx+10488], rax
	add r8, 16
	add r13, 1
	cmp r13, r10
	jne 23b
	vzeroupper
	cmp r13, 35
	jne 20b
	ret
	.p2align 6
