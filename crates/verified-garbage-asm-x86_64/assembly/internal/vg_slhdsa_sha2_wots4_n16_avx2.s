// The functions of `src/internal/vg_slhdsa_sha2_wots4_n16_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_wots4_n16_avx2:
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
	lea r9, {VG_SLHDSA_SHA256_K_AVX2}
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
	or rax, 327680
	mov DWORD PTR [r8+744], eax
	mov r14d, 0
	mov DWORD PTR [r8+748], r14d
	mov DWORD PTR [r8+752], r14d
	mov eax, 32768
	mov DWORD PTR [r8+756], eax
	mov eax, 816
	mov DWORD PTR [r8+760], eax
	mov eax, -1
	mov DWORD PTR [r8+764], eax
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
	mov rax, r12
	add rax, 0
	shl rax, 16
	mov DWORD PTR [r8+640], eax
	mov rax, r13
	add rax, 0
	shl rax, 16
	mov DWORD PTR [r8+672], eax
	movzx eax, BYTE PTR [rbx+r13*1+30368]
	mov DWORD PTR [r8+704], eax
	mov rax, r12
	add rax, 1
	shl rax, 16
	mov DWORD PTR [r8+644], eax
	mov rax, r13
	add rax, 0
	shl rax, 16
	mov DWORD PTR [r8+676], eax
	movzx eax, BYTE PTR [rbx+r13*1+30368]
	mov DWORD PTR [r8+708], eax
	mov rax, r12
	add rax, 2
	shl rax, 16
	mov DWORD PTR [r8+648], eax
	mov rax, r13
	add rax, 0
	shl rax, 16
	mov DWORD PTR [r8+680], eax
	movzx eax, BYTE PTR [rbx+r13*1+30368]
	mov DWORD PTR [r8+712], eax
	mov rax, r12
	add rax, 3
	shl rax, 16
	mov DWORD PTR [r8+652], eax
	mov rax, r13
	add rax, 0
	shl rax, 16
	mov DWORD PTR [r8+684], eax
	movzx eax, BYTE PTR [rbx+r13*1+30368]
	mov DWORD PTR [r8+716], eax
	mov rax, r12
	add rax, 0
	shl rax, 16
	mov DWORD PTR [r8+656], eax
	mov rax, r13
	add rax, 1
	shl rax, 16
	mov DWORD PTR [r8+688], eax
	movzx eax, BYTE PTR [rbx+r13*1+30369]
	mov DWORD PTR [r8+720], eax
	mov rax, r12
	add rax, 1
	shl rax, 16
	mov DWORD PTR [r8+660], eax
	mov rax, r13
	add rax, 1
	shl rax, 16
	mov DWORD PTR [r8+692], eax
	movzx eax, BYTE PTR [rbx+r13*1+30369]
	mov DWORD PTR [r8+724], eax
	mov rax, r12
	add rax, 2
	shl rax, 16
	mov DWORD PTR [r8+664], eax
	mov rax, r13
	add rax, 1
	shl rax, 16
	mov DWORD PTR [r8+696], eax
	movzx eax, BYTE PTR [rbx+r13*1+30369]
	mov DWORD PTR [r8+728], eax
	mov rax, r12
	add rax, 3
	shl rax, 16
	mov DWORD PTR [r8+668], eax
	mov rax, r13
	add rax, 1
	shl rax, 16
	mov DWORD PTR [r8+700], eax
	movzx eax, BYTE PTR [rbx+r13*1+30369]
	mov DWORD PTR [r8+732], eax
21:
	vmovdqu ymm0, YMMWORD PTR [r8]
	vmovdqu ymm1, YMMWORD PTR [r8+32]
	vmovdqu ymm2, YMMWORD PTR [r8+64]
	vmovdqu ymm3, YMMWORD PTR [r8+96]
	vpsrld ymm8, ymm0, 16
	vpbroadcastd ymm9, DWORD PTR [r8+748]
	vpor ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [r8+160], ymm8
	vpslld ymm8, ymm0, 16
	vpsrld ymm9, ymm1, 16
	vpor ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [r8+192], ymm8
	vpslld ymm8, ymm1, 16
	vpsrld ymm9, ymm2, 16
	vpor ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [r8+224], ymm8
	vpslld ymm8, ymm2, 16
	vpsrld ymm9, ymm3, 16
	vpor ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [r8+256], ymm8
	vpslld ymm8, ymm3, 16
	vpbroadcastd ymm9, DWORD PTR [r8+756]
	vpor ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [r8+288], ymm8
	vpbroadcastd ymm8, DWORD PTR [r8+736]
	vmovdqu YMMWORD PTR [r8], ymm8
	vpbroadcastd ymm8, DWORD PTR [r8+740]
	vmovdqu YMMWORD PTR [r8+32], ymm8
	vpbroadcastd ymm8, DWORD PTR [r8+744]
	vmovdqu YMMWORD PTR [r8+64], ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+640]
	vmovdqu YMMWORD PTR [r8+96], ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+672]
	vmovdqu YMMWORD PTR [r8+128], ymm8
	vpxor ymm8, ymm8, ymm8
	vmovdqu YMMWORD PTR [r8+320], ymm8
	vmovdqu YMMWORD PTR [r8+352], ymm8
	vmovdqu YMMWORD PTR [r8+384], ymm8
	vmovdqu YMMWORD PTR [r8+416], ymm8
	vmovdqu YMMWORD PTR [r8+448], ymm8
	vpbroadcastd ymm8, DWORD PTR [r8+760]
	vmovdqu YMMWORD PTR [r8+480], ymm8
	vpbroadcastd ymm0, DWORD PTR [rbx+1600]
	vpbroadcastd ymm1, DWORD PTR [rbx+1604]
	vpbroadcastd ymm2, DWORD PTR [rbx+1608]
	vpbroadcastd ymm3, DWORD PTR [rbx+1612]
	vpbroadcastd ymm4, DWORD PTR [rbx+1616]
	vpbroadcastd ymm5, DWORD PTR [rbx+1620]
	vpbroadcastd ymm6, DWORD PTR [rbx+1624]
	vpbroadcastd ymm7, DWORD PTR [rbx+1628]
	vmovdqu ymm9, YMMWORD PTR [r8]
	vpaddd ymm7, ymm7, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9]
	vpaddd ymm7, ymm7, ymm8
	vpsrld ymm10, ymm4, 6
	vpslld ymm11, ymm4, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm4, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm4, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm7, ymm7, ymm8
	vpxor ymm10, ymm5, ymm6
	vpand ymm10, ymm10, ymm4
	vpxor ymm8, ymm10, ymm6
	vpaddd ymm7, ymm7, ymm8
	vpaddd ymm3, ymm3, ymm7
	vpsrld ymm10, ymm0, 2
	vpslld ymm11, ymm0, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm0, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm0, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm7, ymm7, ymm8
	vpor ymm10, ymm0, ymm1
	vpand ymm10, ymm10, ymm2
	vpand ymm11, ymm0, ymm1
	vpor ymm8, ymm10, ymm11
	vpaddd ymm7, ymm7, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+32]
	vpaddd ymm6, ymm6, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+32]
	vpaddd ymm6, ymm6, ymm8
	vpsrld ymm10, ymm3, 6
	vpslld ymm11, ymm3, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm3, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm3, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm6, ymm6, ymm8
	vpxor ymm10, ymm4, ymm5
	vpand ymm10, ymm10, ymm3
	vpxor ymm8, ymm10, ymm5
	vpaddd ymm6, ymm6, ymm8
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm10, ymm7, 2
	vpslld ymm11, ymm7, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm7, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm7, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm6, ymm6, ymm8
	vpor ymm10, ymm7, ymm0
	vpand ymm10, ymm10, ymm1
	vpand ymm11, ymm7, ymm0
	vpor ymm8, ymm10, ymm11
	vpaddd ymm6, ymm6, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+64]
	vpaddd ymm5, ymm5, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+64]
	vpaddd ymm5, ymm5, ymm8
	vpsrld ymm10, ymm2, 6
	vpslld ymm11, ymm2, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm2, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm2, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm5, ymm5, ymm8
	vpxor ymm10, ymm3, ymm4
	vpand ymm10, ymm10, ymm2
	vpxor ymm8, ymm10, ymm4
	vpaddd ymm5, ymm5, ymm8
	vpaddd ymm1, ymm1, ymm5
	vpsrld ymm10, ymm6, 2
	vpslld ymm11, ymm6, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm6, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm6, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm5, ymm5, ymm8
	vpor ymm10, ymm6, ymm7
	vpand ymm10, ymm10, ymm0
	vpand ymm11, ymm6, ymm7
	vpor ymm8, ymm10, ymm11
	vpaddd ymm5, ymm5, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+96]
	vpaddd ymm4, ymm4, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+96]
	vpaddd ymm4, ymm4, ymm8
	vpsrld ymm10, ymm1, 6
	vpslld ymm11, ymm1, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm1, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm1, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm4, ymm4, ymm8
	vpxor ymm10, ymm2, ymm3
	vpand ymm10, ymm10, ymm1
	vpxor ymm8, ymm10, ymm3
	vpaddd ymm4, ymm4, ymm8
	vpaddd ymm0, ymm0, ymm4
	vpsrld ymm10, ymm5, 2
	vpslld ymm11, ymm5, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm5, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm5, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm4, ymm4, ymm8
	vpor ymm10, ymm5, ymm6
	vpand ymm10, ymm10, ymm7
	vpand ymm11, ymm5, ymm6
	vpor ymm8, ymm10, ymm11
	vpaddd ymm4, ymm4, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+128]
	vpaddd ymm3, ymm3, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+128]
	vpaddd ymm3, ymm3, ymm8
	vpsrld ymm10, ymm0, 6
	vpslld ymm11, ymm0, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm0, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm0, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm3, ymm3, ymm8
	vpxor ymm10, ymm1, ymm2
	vpand ymm10, ymm10, ymm0
	vpxor ymm8, ymm10, ymm2
	vpaddd ymm3, ymm3, ymm8
	vpaddd ymm7, ymm7, ymm3
	vpsrld ymm10, ymm4, 2
	vpslld ymm11, ymm4, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm4, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm4, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm3, ymm3, ymm8
	vpor ymm10, ymm4, ymm5
	vpand ymm10, ymm10, ymm6
	vpand ymm11, ymm4, ymm5
	vpor ymm8, ymm10, ymm11
	vpaddd ymm3, ymm3, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+160]
	vpaddd ymm2, ymm2, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+160]
	vpaddd ymm2, ymm2, ymm8
	vpsrld ymm10, ymm7, 6
	vpslld ymm11, ymm7, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm7, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm7, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm2, ymm2, ymm8
	vpxor ymm10, ymm0, ymm1
	vpand ymm10, ymm10, ymm7
	vpxor ymm8, ymm10, ymm1
	vpaddd ymm2, ymm2, ymm8
	vpaddd ymm6, ymm6, ymm2
	vpsrld ymm10, ymm3, 2
	vpslld ymm11, ymm3, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm3, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm3, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm2, ymm2, ymm8
	vpor ymm10, ymm3, ymm4
	vpand ymm10, ymm10, ymm5
	vpand ymm11, ymm3, ymm4
	vpor ymm8, ymm10, ymm11
	vpaddd ymm2, ymm2, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+192]
	vpaddd ymm1, ymm1, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+192]
	vpaddd ymm1, ymm1, ymm8
	vpsrld ymm10, ymm6, 6
	vpslld ymm11, ymm6, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm6, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm6, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm1, ymm1, ymm8
	vpxor ymm10, ymm7, ymm0
	vpand ymm10, ymm10, ymm6
	vpxor ymm8, ymm10, ymm0
	vpaddd ymm1, ymm1, ymm8
	vpaddd ymm5, ymm5, ymm1
	vpsrld ymm10, ymm2, 2
	vpslld ymm11, ymm2, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm2, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm2, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm1, ymm1, ymm8
	vpor ymm10, ymm2, ymm3
	vpand ymm10, ymm10, ymm4
	vpand ymm11, ymm2, ymm3
	vpor ymm8, ymm10, ymm11
	vpaddd ymm1, ymm1, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+224]
	vpaddd ymm0, ymm0, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+224]
	vpaddd ymm0, ymm0, ymm8
	vpsrld ymm10, ymm5, 6
	vpslld ymm11, ymm5, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm5, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm5, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm0, ymm0, ymm8
	vpxor ymm10, ymm6, ymm7
	vpand ymm10, ymm10, ymm5
	vpxor ymm8, ymm10, ymm7
	vpaddd ymm0, ymm0, ymm8
	vpaddd ymm4, ymm4, ymm0
	vpsrld ymm10, ymm1, 2
	vpslld ymm11, ymm1, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm1, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm1, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm0, ymm0, ymm8
	vpor ymm10, ymm1, ymm2
	vpand ymm10, ymm10, ymm3
	vpand ymm11, ymm1, ymm2
	vpor ymm8, ymm10, ymm11
	vpaddd ymm0, ymm0, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+256]
	vpaddd ymm7, ymm7, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+256]
	vpaddd ymm7, ymm7, ymm8
	vpsrld ymm10, ymm4, 6
	vpslld ymm11, ymm4, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm4, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm4, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm7, ymm7, ymm8
	vpxor ymm10, ymm5, ymm6
	vpand ymm10, ymm10, ymm4
	vpxor ymm8, ymm10, ymm6
	vpaddd ymm7, ymm7, ymm8
	vpaddd ymm3, ymm3, ymm7
	vpsrld ymm10, ymm0, 2
	vpslld ymm11, ymm0, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm0, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm0, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm7, ymm7, ymm8
	vpor ymm10, ymm0, ymm1
	vpand ymm10, ymm10, ymm2
	vpand ymm11, ymm0, ymm1
	vpor ymm8, ymm10, ymm11
	vpaddd ymm7, ymm7, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+288]
	vpaddd ymm6, ymm6, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+288]
	vpaddd ymm6, ymm6, ymm8
	vpsrld ymm10, ymm3, 6
	vpslld ymm11, ymm3, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm3, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm3, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm6, ymm6, ymm8
	vpxor ymm10, ymm4, ymm5
	vpand ymm10, ymm10, ymm3
	vpxor ymm8, ymm10, ymm5
	vpaddd ymm6, ymm6, ymm8
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm10, ymm7, 2
	vpslld ymm11, ymm7, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm7, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm7, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm6, ymm6, ymm8
	vpor ymm10, ymm7, ymm0
	vpand ymm10, ymm10, ymm1
	vpand ymm11, ymm7, ymm0
	vpor ymm8, ymm10, ymm11
	vpaddd ymm6, ymm6, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+320]
	vpaddd ymm5, ymm5, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+320]
	vpaddd ymm5, ymm5, ymm8
	vpsrld ymm10, ymm2, 6
	vpslld ymm11, ymm2, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm2, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm2, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm5, ymm5, ymm8
	vpxor ymm10, ymm3, ymm4
	vpand ymm10, ymm10, ymm2
	vpxor ymm8, ymm10, ymm4
	vpaddd ymm5, ymm5, ymm8
	vpaddd ymm1, ymm1, ymm5
	vpsrld ymm10, ymm6, 2
	vpslld ymm11, ymm6, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm6, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm6, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm5, ymm5, ymm8
	vpor ymm10, ymm6, ymm7
	vpand ymm10, ymm10, ymm0
	vpand ymm11, ymm6, ymm7
	vpor ymm8, ymm10, ymm11
	vpaddd ymm5, ymm5, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+352]
	vpaddd ymm4, ymm4, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+352]
	vpaddd ymm4, ymm4, ymm8
	vpsrld ymm10, ymm1, 6
	vpslld ymm11, ymm1, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm1, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm1, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm4, ymm4, ymm8
	vpxor ymm10, ymm2, ymm3
	vpand ymm10, ymm10, ymm1
	vpxor ymm8, ymm10, ymm3
	vpaddd ymm4, ymm4, ymm8
	vpaddd ymm0, ymm0, ymm4
	vpsrld ymm10, ymm5, 2
	vpslld ymm11, ymm5, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm5, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm5, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm4, ymm4, ymm8
	vpor ymm10, ymm5, ymm6
	vpand ymm10, ymm10, ymm7
	vpand ymm11, ymm5, ymm6
	vpor ymm8, ymm10, ymm11
	vpaddd ymm4, ymm4, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+384]
	vpaddd ymm3, ymm3, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+384]
	vpaddd ymm3, ymm3, ymm8
	vpsrld ymm10, ymm0, 6
	vpslld ymm11, ymm0, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm0, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm0, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm3, ymm3, ymm8
	vpxor ymm10, ymm1, ymm2
	vpand ymm10, ymm10, ymm0
	vpxor ymm8, ymm10, ymm2
	vpaddd ymm3, ymm3, ymm8
	vpaddd ymm7, ymm7, ymm3
	vpsrld ymm10, ymm4, 2
	vpslld ymm11, ymm4, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm4, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm4, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm3, ymm3, ymm8
	vpor ymm10, ymm4, ymm5
	vpand ymm10, ymm10, ymm6
	vpand ymm11, ymm4, ymm5
	vpor ymm8, ymm10, ymm11
	vpaddd ymm3, ymm3, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+416]
	vpaddd ymm2, ymm2, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+416]
	vpaddd ymm2, ymm2, ymm8
	vpsrld ymm10, ymm7, 6
	vpslld ymm11, ymm7, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm7, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm7, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm2, ymm2, ymm8
	vpxor ymm10, ymm0, ymm1
	vpand ymm10, ymm10, ymm7
	vpxor ymm8, ymm10, ymm1
	vpaddd ymm2, ymm2, ymm8
	vpaddd ymm6, ymm6, ymm2
	vpsrld ymm10, ymm3, 2
	vpslld ymm11, ymm3, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm3, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm3, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm2, ymm2, ymm8
	vpor ymm10, ymm3, ymm4
	vpand ymm10, ymm10, ymm5
	vpand ymm11, ymm3, ymm4
	vpor ymm8, ymm10, ymm11
	vpaddd ymm2, ymm2, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+448]
	vpaddd ymm1, ymm1, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+448]
	vpaddd ymm1, ymm1, ymm8
	vpsrld ymm10, ymm6, 6
	vpslld ymm11, ymm6, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm6, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm6, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm1, ymm1, ymm8
	vpxor ymm10, ymm7, ymm0
	vpand ymm10, ymm10, ymm6
	vpxor ymm8, ymm10, ymm0
	vpaddd ymm1, ymm1, ymm8
	vpaddd ymm5, ymm5, ymm1
	vpsrld ymm10, ymm2, 2
	vpslld ymm11, ymm2, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm2, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm2, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm1, ymm1, ymm8
	vpor ymm10, ymm2, ymm3
	vpand ymm10, ymm10, ymm4
	vpand ymm11, ymm2, ymm3
	vpor ymm8, ymm10, ymm11
	vpaddd ymm1, ymm1, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+480]
	vpaddd ymm0, ymm0, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+480]
	vpaddd ymm0, ymm0, ymm8
	vpsrld ymm10, ymm5, 6
	vpslld ymm11, ymm5, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm5, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm5, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm0, ymm0, ymm8
	vpxor ymm10, ymm6, ymm7
	vpand ymm10, ymm10, ymm5
	vpxor ymm8, ymm10, ymm7
	vpaddd ymm0, ymm0, ymm8
	vpaddd ymm4, ymm4, ymm0
	vpsrld ymm10, ymm1, 2
	vpslld ymm11, ymm1, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm1, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm1, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm0, ymm0, ymm8
	vpor ymm10, ymm1, ymm2
	vpand ymm10, ymm10, ymm3
	vpand ymm11, ymm1, ymm2
	vpor ymm8, ymm10, ymm11
	vpaddd ymm0, ymm0, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+448]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+288]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+32]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8], ymm9
	vpaddd ymm7, ymm7, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+512]
	vpaddd ymm7, ymm7, ymm8
	vpsrld ymm10, ymm4, 6
	vpslld ymm11, ymm4, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm4, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm4, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm7, ymm7, ymm8
	vpxor ymm10, ymm5, ymm6
	vpand ymm10, ymm10, ymm4
	vpxor ymm8, ymm10, ymm6
	vpaddd ymm7, ymm7, ymm8
	vpaddd ymm3, ymm3, ymm7
	vpsrld ymm10, ymm0, 2
	vpslld ymm11, ymm0, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm0, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm0, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm7, ymm7, ymm8
	vpor ymm10, ymm0, ymm1
	vpand ymm10, ymm10, ymm2
	vpand ymm11, ymm0, ymm1
	vpor ymm8, ymm10, ymm11
	vpaddd ymm7, ymm7, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+480]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+320]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+64]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+32]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+32], ymm9
	vpaddd ymm6, ymm6, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+544]
	vpaddd ymm6, ymm6, ymm8
	vpsrld ymm10, ymm3, 6
	vpslld ymm11, ymm3, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm3, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm3, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm6, ymm6, ymm8
	vpxor ymm10, ymm4, ymm5
	vpand ymm10, ymm10, ymm3
	vpxor ymm8, ymm10, ymm5
	vpaddd ymm6, ymm6, ymm8
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm10, ymm7, 2
	vpslld ymm11, ymm7, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm7, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm7, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm6, ymm6, ymm8
	vpor ymm10, ymm7, ymm0
	vpand ymm10, ymm10, ymm1
	vpand ymm11, ymm7, ymm0
	vpor ymm8, ymm10, ymm11
	vpaddd ymm6, ymm6, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+352]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+96]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+64]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+64], ymm9
	vpaddd ymm5, ymm5, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+576]
	vpaddd ymm5, ymm5, ymm8
	vpsrld ymm10, ymm2, 6
	vpslld ymm11, ymm2, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm2, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm2, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm5, ymm5, ymm8
	vpxor ymm10, ymm3, ymm4
	vpand ymm10, ymm10, ymm2
	vpxor ymm8, ymm10, ymm4
	vpaddd ymm5, ymm5, ymm8
	vpaddd ymm1, ymm1, ymm5
	vpsrld ymm10, ymm6, 2
	vpslld ymm11, ymm6, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm6, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm6, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm5, ymm5, ymm8
	vpor ymm10, ymm6, ymm7
	vpand ymm10, ymm10, ymm0
	vpand ymm11, ymm6, ymm7
	vpor ymm8, ymm10, ymm11
	vpaddd ymm5, ymm5, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+32]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+384]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+128]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+96]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+96], ymm9
	vpaddd ymm4, ymm4, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+608]
	vpaddd ymm4, ymm4, ymm8
	vpsrld ymm10, ymm1, 6
	vpslld ymm11, ymm1, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm1, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm1, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm4, ymm4, ymm8
	vpxor ymm10, ymm2, ymm3
	vpand ymm10, ymm10, ymm1
	vpxor ymm8, ymm10, ymm3
	vpaddd ymm4, ymm4, ymm8
	vpaddd ymm0, ymm0, ymm4
	vpsrld ymm10, ymm5, 2
	vpslld ymm11, ymm5, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm5, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm5, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm4, ymm4, ymm8
	vpor ymm10, ymm5, ymm6
	vpand ymm10, ymm10, ymm7
	vpand ymm11, ymm5, ymm6
	vpor ymm8, ymm10, ymm11
	vpaddd ymm4, ymm4, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+64]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+416]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+160]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+128]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+128], ymm9
	vpaddd ymm3, ymm3, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+640]
	vpaddd ymm3, ymm3, ymm8
	vpsrld ymm10, ymm0, 6
	vpslld ymm11, ymm0, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm0, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm0, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm3, ymm3, ymm8
	vpxor ymm10, ymm1, ymm2
	vpand ymm10, ymm10, ymm0
	vpxor ymm8, ymm10, ymm2
	vpaddd ymm3, ymm3, ymm8
	vpaddd ymm7, ymm7, ymm3
	vpsrld ymm10, ymm4, 2
	vpslld ymm11, ymm4, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm4, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm4, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm3, ymm3, ymm8
	vpor ymm10, ymm4, ymm5
	vpand ymm10, ymm10, ymm6
	vpand ymm11, ymm4, ymm5
	vpor ymm8, ymm10, ymm11
	vpaddd ymm3, ymm3, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+96]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+448]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+192]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+160]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+160], ymm9
	vpaddd ymm2, ymm2, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+672]
	vpaddd ymm2, ymm2, ymm8
	vpsrld ymm10, ymm7, 6
	vpslld ymm11, ymm7, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm7, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm7, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm2, ymm2, ymm8
	vpxor ymm10, ymm0, ymm1
	vpand ymm10, ymm10, ymm7
	vpxor ymm8, ymm10, ymm1
	vpaddd ymm2, ymm2, ymm8
	vpaddd ymm6, ymm6, ymm2
	vpsrld ymm10, ymm3, 2
	vpslld ymm11, ymm3, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm3, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm3, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm2, ymm2, ymm8
	vpor ymm10, ymm3, ymm4
	vpand ymm10, ymm10, ymm5
	vpand ymm11, ymm3, ymm4
	vpor ymm8, ymm10, ymm11
	vpaddd ymm2, ymm2, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+128]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+480]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+224]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+192]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+192], ymm9
	vpaddd ymm1, ymm1, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+704]
	vpaddd ymm1, ymm1, ymm8
	vpsrld ymm10, ymm6, 6
	vpslld ymm11, ymm6, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm6, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm6, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm1, ymm1, ymm8
	vpxor ymm10, ymm7, ymm0
	vpand ymm10, ymm10, ymm6
	vpxor ymm8, ymm10, ymm0
	vpaddd ymm1, ymm1, ymm8
	vpaddd ymm5, ymm5, ymm1
	vpsrld ymm10, ymm2, 2
	vpslld ymm11, ymm2, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm2, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm2, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm1, ymm1, ymm8
	vpor ymm10, ymm2, ymm3
	vpand ymm10, ymm10, ymm4
	vpand ymm11, ymm2, ymm3
	vpor ymm8, ymm10, ymm11
	vpaddd ymm1, ymm1, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+160]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+256]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+224]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+224], ymm9
	vpaddd ymm0, ymm0, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+736]
	vpaddd ymm0, ymm0, ymm8
	vpsrld ymm10, ymm5, 6
	vpslld ymm11, ymm5, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm5, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm5, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm0, ymm0, ymm8
	vpxor ymm10, ymm6, ymm7
	vpand ymm10, ymm10, ymm5
	vpxor ymm8, ymm10, ymm7
	vpaddd ymm0, ymm0, ymm8
	vpaddd ymm4, ymm4, ymm0
	vpsrld ymm10, ymm1, 2
	vpslld ymm11, ymm1, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm1, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm1, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm0, ymm0, ymm8
	vpor ymm10, ymm1, ymm2
	vpand ymm10, ymm10, ymm3
	vpand ymm11, ymm1, ymm2
	vpor ymm8, ymm10, ymm11
	vpaddd ymm0, ymm0, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+192]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+32]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+288]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+256]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+256], ymm9
	vpaddd ymm7, ymm7, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+768]
	vpaddd ymm7, ymm7, ymm8
	vpsrld ymm10, ymm4, 6
	vpslld ymm11, ymm4, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm4, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm4, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm7, ymm7, ymm8
	vpxor ymm10, ymm5, ymm6
	vpand ymm10, ymm10, ymm4
	vpxor ymm8, ymm10, ymm6
	vpaddd ymm7, ymm7, ymm8
	vpaddd ymm3, ymm3, ymm7
	vpsrld ymm10, ymm0, 2
	vpslld ymm11, ymm0, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm0, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm0, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm7, ymm7, ymm8
	vpor ymm10, ymm0, ymm1
	vpand ymm10, ymm10, ymm2
	vpand ymm11, ymm0, ymm1
	vpor ymm8, ymm10, ymm11
	vpaddd ymm7, ymm7, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+224]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+64]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+320]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+288]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+288], ymm9
	vpaddd ymm6, ymm6, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+800]
	vpaddd ymm6, ymm6, ymm8
	vpsrld ymm10, ymm3, 6
	vpslld ymm11, ymm3, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm3, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm3, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm6, ymm6, ymm8
	vpxor ymm10, ymm4, ymm5
	vpand ymm10, ymm10, ymm3
	vpxor ymm8, ymm10, ymm5
	vpaddd ymm6, ymm6, ymm8
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm10, ymm7, 2
	vpslld ymm11, ymm7, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm7, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm7, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm6, ymm6, ymm8
	vpor ymm10, ymm7, ymm0
	vpand ymm10, ymm10, ymm1
	vpand ymm11, ymm7, ymm0
	vpor ymm8, ymm10, ymm11
	vpaddd ymm6, ymm6, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+256]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+96]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+352]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+320]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+320], ymm9
	vpaddd ymm5, ymm5, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+832]
	vpaddd ymm5, ymm5, ymm8
	vpsrld ymm10, ymm2, 6
	vpslld ymm11, ymm2, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm2, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm2, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm5, ymm5, ymm8
	vpxor ymm10, ymm3, ymm4
	vpand ymm10, ymm10, ymm2
	vpxor ymm8, ymm10, ymm4
	vpaddd ymm5, ymm5, ymm8
	vpaddd ymm1, ymm1, ymm5
	vpsrld ymm10, ymm6, 2
	vpslld ymm11, ymm6, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm6, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm6, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm5, ymm5, ymm8
	vpor ymm10, ymm6, ymm7
	vpand ymm10, ymm10, ymm0
	vpand ymm11, ymm6, ymm7
	vpor ymm8, ymm10, ymm11
	vpaddd ymm5, ymm5, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+288]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+128]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+384]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+352]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+352], ymm9
	vpaddd ymm4, ymm4, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+864]
	vpaddd ymm4, ymm4, ymm8
	vpsrld ymm10, ymm1, 6
	vpslld ymm11, ymm1, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm1, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm1, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm4, ymm4, ymm8
	vpxor ymm10, ymm2, ymm3
	vpand ymm10, ymm10, ymm1
	vpxor ymm8, ymm10, ymm3
	vpaddd ymm4, ymm4, ymm8
	vpaddd ymm0, ymm0, ymm4
	vpsrld ymm10, ymm5, 2
	vpslld ymm11, ymm5, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm5, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm5, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm4, ymm4, ymm8
	vpor ymm10, ymm5, ymm6
	vpand ymm10, ymm10, ymm7
	vpand ymm11, ymm5, ymm6
	vpor ymm8, ymm10, ymm11
	vpaddd ymm4, ymm4, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+320]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+160]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+416]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+384]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+384], ymm9
	vpaddd ymm3, ymm3, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+896]
	vpaddd ymm3, ymm3, ymm8
	vpsrld ymm10, ymm0, 6
	vpslld ymm11, ymm0, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm0, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm0, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm3, ymm3, ymm8
	vpxor ymm10, ymm1, ymm2
	vpand ymm10, ymm10, ymm0
	vpxor ymm8, ymm10, ymm2
	vpaddd ymm3, ymm3, ymm8
	vpaddd ymm7, ymm7, ymm3
	vpsrld ymm10, ymm4, 2
	vpslld ymm11, ymm4, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm4, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm4, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm3, ymm3, ymm8
	vpor ymm10, ymm4, ymm5
	vpand ymm10, ymm10, ymm6
	vpand ymm11, ymm4, ymm5
	vpor ymm8, ymm10, ymm11
	vpaddd ymm3, ymm3, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+352]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+192]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+448]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+416]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+416], ymm9
	vpaddd ymm2, ymm2, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+928]
	vpaddd ymm2, ymm2, ymm8
	vpsrld ymm10, ymm7, 6
	vpslld ymm11, ymm7, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm7, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm7, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm2, ymm2, ymm8
	vpxor ymm10, ymm0, ymm1
	vpand ymm10, ymm10, ymm7
	vpxor ymm8, ymm10, ymm1
	vpaddd ymm2, ymm2, ymm8
	vpaddd ymm6, ymm6, ymm2
	vpsrld ymm10, ymm3, 2
	vpslld ymm11, ymm3, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm3, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm3, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm2, ymm2, ymm8
	vpor ymm10, ymm3, ymm4
	vpand ymm10, ymm10, ymm5
	vpand ymm11, ymm3, ymm4
	vpor ymm8, ymm10, ymm11
	vpaddd ymm2, ymm2, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+384]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+224]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+480]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+448]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+448], ymm9
	vpaddd ymm1, ymm1, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+960]
	vpaddd ymm1, ymm1, ymm8
	vpsrld ymm10, ymm6, 6
	vpslld ymm11, ymm6, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm6, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm6, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm1, ymm1, ymm8
	vpxor ymm10, ymm7, ymm0
	vpand ymm10, ymm10, ymm6
	vpxor ymm8, ymm10, ymm0
	vpaddd ymm1, ymm1, ymm8
	vpaddd ymm5, ymm5, ymm1
	vpsrld ymm10, ymm2, 2
	vpslld ymm11, ymm2, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm2, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm2, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm1, ymm1, ymm8
	vpor ymm10, ymm2, ymm3
	vpand ymm10, ymm10, ymm4
	vpand ymm11, ymm2, ymm3
	vpor ymm8, ymm10, ymm11
	vpaddd ymm1, ymm1, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+416]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+256]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+480]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+480], ymm9
	vpaddd ymm0, ymm0, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+992]
	vpaddd ymm0, ymm0, ymm8
	vpsrld ymm10, ymm5, 6
	vpslld ymm11, ymm5, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm5, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm5, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm0, ymm0, ymm8
	vpxor ymm10, ymm6, ymm7
	vpand ymm10, ymm10, ymm5
	vpxor ymm8, ymm10, ymm7
	vpaddd ymm0, ymm0, ymm8
	vpaddd ymm4, ymm4, ymm0
	vpsrld ymm10, ymm1, 2
	vpslld ymm11, ymm1, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm1, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm1, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm0, ymm0, ymm8
	vpor ymm10, ymm1, ymm2
	vpand ymm10, ymm10, ymm3
	vpand ymm11, ymm1, ymm2
	vpor ymm8, ymm10, ymm11
	vpaddd ymm0, ymm0, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+448]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+288]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+32]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8], ymm9
	vpaddd ymm7, ymm7, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1024]
	vpaddd ymm7, ymm7, ymm8
	vpsrld ymm10, ymm4, 6
	vpslld ymm11, ymm4, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm4, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm4, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm7, ymm7, ymm8
	vpxor ymm10, ymm5, ymm6
	vpand ymm10, ymm10, ymm4
	vpxor ymm8, ymm10, ymm6
	vpaddd ymm7, ymm7, ymm8
	vpaddd ymm3, ymm3, ymm7
	vpsrld ymm10, ymm0, 2
	vpslld ymm11, ymm0, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm0, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm0, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm7, ymm7, ymm8
	vpor ymm10, ymm0, ymm1
	vpand ymm10, ymm10, ymm2
	vpand ymm11, ymm0, ymm1
	vpor ymm8, ymm10, ymm11
	vpaddd ymm7, ymm7, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+480]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+320]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+64]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+32]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+32], ymm9
	vpaddd ymm6, ymm6, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1056]
	vpaddd ymm6, ymm6, ymm8
	vpsrld ymm10, ymm3, 6
	vpslld ymm11, ymm3, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm3, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm3, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm6, ymm6, ymm8
	vpxor ymm10, ymm4, ymm5
	vpand ymm10, ymm10, ymm3
	vpxor ymm8, ymm10, ymm5
	vpaddd ymm6, ymm6, ymm8
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm10, ymm7, 2
	vpslld ymm11, ymm7, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm7, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm7, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm6, ymm6, ymm8
	vpor ymm10, ymm7, ymm0
	vpand ymm10, ymm10, ymm1
	vpand ymm11, ymm7, ymm0
	vpor ymm8, ymm10, ymm11
	vpaddd ymm6, ymm6, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+352]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+96]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+64]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+64], ymm9
	vpaddd ymm5, ymm5, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1088]
	vpaddd ymm5, ymm5, ymm8
	vpsrld ymm10, ymm2, 6
	vpslld ymm11, ymm2, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm2, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm2, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm5, ymm5, ymm8
	vpxor ymm10, ymm3, ymm4
	vpand ymm10, ymm10, ymm2
	vpxor ymm8, ymm10, ymm4
	vpaddd ymm5, ymm5, ymm8
	vpaddd ymm1, ymm1, ymm5
	vpsrld ymm10, ymm6, 2
	vpslld ymm11, ymm6, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm6, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm6, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm5, ymm5, ymm8
	vpor ymm10, ymm6, ymm7
	vpand ymm10, ymm10, ymm0
	vpand ymm11, ymm6, ymm7
	vpor ymm8, ymm10, ymm11
	vpaddd ymm5, ymm5, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+32]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+384]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+128]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+96]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+96], ymm9
	vpaddd ymm4, ymm4, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1120]
	vpaddd ymm4, ymm4, ymm8
	vpsrld ymm10, ymm1, 6
	vpslld ymm11, ymm1, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm1, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm1, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm4, ymm4, ymm8
	vpxor ymm10, ymm2, ymm3
	vpand ymm10, ymm10, ymm1
	vpxor ymm8, ymm10, ymm3
	vpaddd ymm4, ymm4, ymm8
	vpaddd ymm0, ymm0, ymm4
	vpsrld ymm10, ymm5, 2
	vpslld ymm11, ymm5, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm5, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm5, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm4, ymm4, ymm8
	vpor ymm10, ymm5, ymm6
	vpand ymm10, ymm10, ymm7
	vpand ymm11, ymm5, ymm6
	vpor ymm8, ymm10, ymm11
	vpaddd ymm4, ymm4, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+64]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+416]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+160]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+128]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+128], ymm9
	vpaddd ymm3, ymm3, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1152]
	vpaddd ymm3, ymm3, ymm8
	vpsrld ymm10, ymm0, 6
	vpslld ymm11, ymm0, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm0, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm0, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm3, ymm3, ymm8
	vpxor ymm10, ymm1, ymm2
	vpand ymm10, ymm10, ymm0
	vpxor ymm8, ymm10, ymm2
	vpaddd ymm3, ymm3, ymm8
	vpaddd ymm7, ymm7, ymm3
	vpsrld ymm10, ymm4, 2
	vpslld ymm11, ymm4, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm4, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm4, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm3, ymm3, ymm8
	vpor ymm10, ymm4, ymm5
	vpand ymm10, ymm10, ymm6
	vpand ymm11, ymm4, ymm5
	vpor ymm8, ymm10, ymm11
	vpaddd ymm3, ymm3, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+96]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+448]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+192]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+160]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+160], ymm9
	vpaddd ymm2, ymm2, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1184]
	vpaddd ymm2, ymm2, ymm8
	vpsrld ymm10, ymm7, 6
	vpslld ymm11, ymm7, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm7, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm7, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm2, ymm2, ymm8
	vpxor ymm10, ymm0, ymm1
	vpand ymm10, ymm10, ymm7
	vpxor ymm8, ymm10, ymm1
	vpaddd ymm2, ymm2, ymm8
	vpaddd ymm6, ymm6, ymm2
	vpsrld ymm10, ymm3, 2
	vpslld ymm11, ymm3, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm3, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm3, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm2, ymm2, ymm8
	vpor ymm10, ymm3, ymm4
	vpand ymm10, ymm10, ymm5
	vpand ymm11, ymm3, ymm4
	vpor ymm8, ymm10, ymm11
	vpaddd ymm2, ymm2, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+128]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+480]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+224]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+192]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+192], ymm9
	vpaddd ymm1, ymm1, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1216]
	vpaddd ymm1, ymm1, ymm8
	vpsrld ymm10, ymm6, 6
	vpslld ymm11, ymm6, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm6, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm6, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm1, ymm1, ymm8
	vpxor ymm10, ymm7, ymm0
	vpand ymm10, ymm10, ymm6
	vpxor ymm8, ymm10, ymm0
	vpaddd ymm1, ymm1, ymm8
	vpaddd ymm5, ymm5, ymm1
	vpsrld ymm10, ymm2, 2
	vpslld ymm11, ymm2, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm2, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm2, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm1, ymm1, ymm8
	vpor ymm10, ymm2, ymm3
	vpand ymm10, ymm10, ymm4
	vpand ymm11, ymm2, ymm3
	vpor ymm8, ymm10, ymm11
	vpaddd ymm1, ymm1, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+160]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+256]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+224]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+224], ymm9
	vpaddd ymm0, ymm0, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1248]
	vpaddd ymm0, ymm0, ymm8
	vpsrld ymm10, ymm5, 6
	vpslld ymm11, ymm5, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm5, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm5, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm0, ymm0, ymm8
	vpxor ymm10, ymm6, ymm7
	vpand ymm10, ymm10, ymm5
	vpxor ymm8, ymm10, ymm7
	vpaddd ymm0, ymm0, ymm8
	vpaddd ymm4, ymm4, ymm0
	vpsrld ymm10, ymm1, 2
	vpslld ymm11, ymm1, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm1, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm1, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm0, ymm0, ymm8
	vpor ymm10, ymm1, ymm2
	vpand ymm10, ymm10, ymm3
	vpand ymm11, ymm1, ymm2
	vpor ymm8, ymm10, ymm11
	vpaddd ymm0, ymm0, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+192]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+32]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+288]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+256]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+256], ymm9
	vpaddd ymm7, ymm7, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1280]
	vpaddd ymm7, ymm7, ymm8
	vpsrld ymm10, ymm4, 6
	vpslld ymm11, ymm4, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm4, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm4, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm7, ymm7, ymm8
	vpxor ymm10, ymm5, ymm6
	vpand ymm10, ymm10, ymm4
	vpxor ymm8, ymm10, ymm6
	vpaddd ymm7, ymm7, ymm8
	vpaddd ymm3, ymm3, ymm7
	vpsrld ymm10, ymm0, 2
	vpslld ymm11, ymm0, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm0, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm0, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm7, ymm7, ymm8
	vpor ymm10, ymm0, ymm1
	vpand ymm10, ymm10, ymm2
	vpand ymm11, ymm0, ymm1
	vpor ymm8, ymm10, ymm11
	vpaddd ymm7, ymm7, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+224]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+64]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+320]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+288]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+288], ymm9
	vpaddd ymm6, ymm6, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1312]
	vpaddd ymm6, ymm6, ymm8
	vpsrld ymm10, ymm3, 6
	vpslld ymm11, ymm3, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm3, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm3, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm6, ymm6, ymm8
	vpxor ymm10, ymm4, ymm5
	vpand ymm10, ymm10, ymm3
	vpxor ymm8, ymm10, ymm5
	vpaddd ymm6, ymm6, ymm8
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm10, ymm7, 2
	vpslld ymm11, ymm7, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm7, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm7, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm6, ymm6, ymm8
	vpor ymm10, ymm7, ymm0
	vpand ymm10, ymm10, ymm1
	vpand ymm11, ymm7, ymm0
	vpor ymm8, ymm10, ymm11
	vpaddd ymm6, ymm6, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+256]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+96]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+352]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+320]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+320], ymm9
	vpaddd ymm5, ymm5, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1344]
	vpaddd ymm5, ymm5, ymm8
	vpsrld ymm10, ymm2, 6
	vpslld ymm11, ymm2, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm2, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm2, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm5, ymm5, ymm8
	vpxor ymm10, ymm3, ymm4
	vpand ymm10, ymm10, ymm2
	vpxor ymm8, ymm10, ymm4
	vpaddd ymm5, ymm5, ymm8
	vpaddd ymm1, ymm1, ymm5
	vpsrld ymm10, ymm6, 2
	vpslld ymm11, ymm6, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm6, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm6, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm5, ymm5, ymm8
	vpor ymm10, ymm6, ymm7
	vpand ymm10, ymm10, ymm0
	vpand ymm11, ymm6, ymm7
	vpor ymm8, ymm10, ymm11
	vpaddd ymm5, ymm5, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+288]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+128]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+384]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+352]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+352], ymm9
	vpaddd ymm4, ymm4, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1376]
	vpaddd ymm4, ymm4, ymm8
	vpsrld ymm10, ymm1, 6
	vpslld ymm11, ymm1, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm1, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm1, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm4, ymm4, ymm8
	vpxor ymm10, ymm2, ymm3
	vpand ymm10, ymm10, ymm1
	vpxor ymm8, ymm10, ymm3
	vpaddd ymm4, ymm4, ymm8
	vpaddd ymm0, ymm0, ymm4
	vpsrld ymm10, ymm5, 2
	vpslld ymm11, ymm5, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm5, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm5, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm4, ymm4, ymm8
	vpor ymm10, ymm5, ymm6
	vpand ymm10, ymm10, ymm7
	vpand ymm11, ymm5, ymm6
	vpor ymm8, ymm10, ymm11
	vpaddd ymm4, ymm4, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+320]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+160]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+416]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+384]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+384], ymm9
	vpaddd ymm3, ymm3, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1408]
	vpaddd ymm3, ymm3, ymm8
	vpsrld ymm10, ymm0, 6
	vpslld ymm11, ymm0, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm0, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm0, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm3, ymm3, ymm8
	vpxor ymm10, ymm1, ymm2
	vpand ymm10, ymm10, ymm0
	vpxor ymm8, ymm10, ymm2
	vpaddd ymm3, ymm3, ymm8
	vpaddd ymm7, ymm7, ymm3
	vpsrld ymm10, ymm4, 2
	vpslld ymm11, ymm4, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm4, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm4, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm3, ymm3, ymm8
	vpor ymm10, ymm4, ymm5
	vpand ymm10, ymm10, ymm6
	vpand ymm11, ymm4, ymm5
	vpor ymm8, ymm10, ymm11
	vpaddd ymm3, ymm3, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+352]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+192]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+448]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+416]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+416], ymm9
	vpaddd ymm2, ymm2, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1440]
	vpaddd ymm2, ymm2, ymm8
	vpsrld ymm10, ymm7, 6
	vpslld ymm11, ymm7, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm7, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm7, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm2, ymm2, ymm8
	vpxor ymm10, ymm0, ymm1
	vpand ymm10, ymm10, ymm7
	vpxor ymm8, ymm10, ymm1
	vpaddd ymm2, ymm2, ymm8
	vpaddd ymm6, ymm6, ymm2
	vpsrld ymm10, ymm3, 2
	vpslld ymm11, ymm3, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm3, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm3, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm2, ymm2, ymm8
	vpor ymm10, ymm3, ymm4
	vpand ymm10, ymm10, ymm5
	vpand ymm11, ymm3, ymm4
	vpor ymm8, ymm10, ymm11
	vpaddd ymm2, ymm2, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+384]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+224]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+480]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+448]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+448], ymm9
	vpaddd ymm1, ymm1, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1472]
	vpaddd ymm1, ymm1, ymm8
	vpsrld ymm10, ymm6, 6
	vpslld ymm11, ymm6, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm6, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm6, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm1, ymm1, ymm8
	vpxor ymm10, ymm7, ymm0
	vpand ymm10, ymm10, ymm6
	vpxor ymm8, ymm10, ymm0
	vpaddd ymm1, ymm1, ymm8
	vpaddd ymm5, ymm5, ymm1
	vpsrld ymm10, ymm2, 2
	vpslld ymm11, ymm2, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm2, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm2, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm1, ymm1, ymm8
	vpor ymm10, ymm2, ymm3
	vpand ymm10, ymm10, ymm4
	vpand ymm11, ymm2, ymm3
	vpor ymm8, ymm10, ymm11
	vpaddd ymm1, ymm1, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+416]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+256]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+480]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+480], ymm9
	vpaddd ymm0, ymm0, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1504]
	vpaddd ymm0, ymm0, ymm8
	vpsrld ymm10, ymm5, 6
	vpslld ymm11, ymm5, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm5, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm5, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm0, ymm0, ymm8
	vpxor ymm10, ymm6, ymm7
	vpand ymm10, ymm10, ymm5
	vpxor ymm8, ymm10, ymm7
	vpaddd ymm0, ymm0, ymm8
	vpaddd ymm4, ymm4, ymm0
	vpsrld ymm10, ymm1, 2
	vpslld ymm11, ymm1, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm1, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm1, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm0, ymm0, ymm8
	vpor ymm10, ymm1, ymm2
	vpand ymm10, ymm10, ymm3
	vpand ymm11, ymm1, ymm2
	vpor ymm8, ymm10, ymm11
	vpaddd ymm0, ymm0, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+448]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+288]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+32]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8], ymm9
	vpaddd ymm7, ymm7, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1536]
	vpaddd ymm7, ymm7, ymm8
	vpsrld ymm10, ymm4, 6
	vpslld ymm11, ymm4, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm4, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm4, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm7, ymm7, ymm8
	vpxor ymm10, ymm5, ymm6
	vpand ymm10, ymm10, ymm4
	vpxor ymm8, ymm10, ymm6
	vpaddd ymm7, ymm7, ymm8
	vpaddd ymm3, ymm3, ymm7
	vpsrld ymm10, ymm0, 2
	vpslld ymm11, ymm0, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm0, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm0, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm7, ymm7, ymm8
	vpor ymm10, ymm0, ymm1
	vpand ymm10, ymm10, ymm2
	vpand ymm11, ymm0, ymm1
	vpor ymm8, ymm10, ymm11
	vpaddd ymm7, ymm7, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+480]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+320]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+64]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+32]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+32], ymm9
	vpaddd ymm6, ymm6, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1568]
	vpaddd ymm6, ymm6, ymm8
	vpsrld ymm10, ymm3, 6
	vpslld ymm11, ymm3, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm3, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm3, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm6, ymm6, ymm8
	vpxor ymm10, ymm4, ymm5
	vpand ymm10, ymm10, ymm3
	vpxor ymm8, ymm10, ymm5
	vpaddd ymm6, ymm6, ymm8
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm10, ymm7, 2
	vpslld ymm11, ymm7, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm7, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm7, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm6, ymm6, ymm8
	vpor ymm10, ymm7, ymm0
	vpand ymm10, ymm10, ymm1
	vpand ymm11, ymm7, ymm0
	vpor ymm8, ymm10, ymm11
	vpaddd ymm6, ymm6, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+352]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+96]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+64]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+64], ymm9
	vpaddd ymm5, ymm5, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1600]
	vpaddd ymm5, ymm5, ymm8
	vpsrld ymm10, ymm2, 6
	vpslld ymm11, ymm2, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm2, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm2, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm5, ymm5, ymm8
	vpxor ymm10, ymm3, ymm4
	vpand ymm10, ymm10, ymm2
	vpxor ymm8, ymm10, ymm4
	vpaddd ymm5, ymm5, ymm8
	vpaddd ymm1, ymm1, ymm5
	vpsrld ymm10, ymm6, 2
	vpslld ymm11, ymm6, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm6, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm6, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm5, ymm5, ymm8
	vpor ymm10, ymm6, ymm7
	vpand ymm10, ymm10, ymm0
	vpand ymm11, ymm6, ymm7
	vpor ymm8, ymm10, ymm11
	vpaddd ymm5, ymm5, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+32]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+384]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+128]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+96]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+96], ymm9
	vpaddd ymm4, ymm4, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1632]
	vpaddd ymm4, ymm4, ymm8
	vpsrld ymm10, ymm1, 6
	vpslld ymm11, ymm1, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm1, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm1, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm4, ymm4, ymm8
	vpxor ymm10, ymm2, ymm3
	vpand ymm10, ymm10, ymm1
	vpxor ymm8, ymm10, ymm3
	vpaddd ymm4, ymm4, ymm8
	vpaddd ymm0, ymm0, ymm4
	vpsrld ymm10, ymm5, 2
	vpslld ymm11, ymm5, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm5, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm5, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm4, ymm4, ymm8
	vpor ymm10, ymm5, ymm6
	vpand ymm10, ymm10, ymm7
	vpand ymm11, ymm5, ymm6
	vpor ymm8, ymm10, ymm11
	vpaddd ymm4, ymm4, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+64]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+416]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+160]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+128]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+128], ymm9
	vpaddd ymm3, ymm3, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1664]
	vpaddd ymm3, ymm3, ymm8
	vpsrld ymm10, ymm0, 6
	vpslld ymm11, ymm0, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm0, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm0, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm3, ymm3, ymm8
	vpxor ymm10, ymm1, ymm2
	vpand ymm10, ymm10, ymm0
	vpxor ymm8, ymm10, ymm2
	vpaddd ymm3, ymm3, ymm8
	vpaddd ymm7, ymm7, ymm3
	vpsrld ymm10, ymm4, 2
	vpslld ymm11, ymm4, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm4, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm4, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm3, ymm3, ymm8
	vpor ymm10, ymm4, ymm5
	vpand ymm10, ymm10, ymm6
	vpand ymm11, ymm4, ymm5
	vpor ymm8, ymm10, ymm11
	vpaddd ymm3, ymm3, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+96]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+448]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+192]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+160]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+160], ymm9
	vpaddd ymm2, ymm2, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1696]
	vpaddd ymm2, ymm2, ymm8
	vpsrld ymm10, ymm7, 6
	vpslld ymm11, ymm7, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm7, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm7, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm2, ymm2, ymm8
	vpxor ymm10, ymm0, ymm1
	vpand ymm10, ymm10, ymm7
	vpxor ymm8, ymm10, ymm1
	vpaddd ymm2, ymm2, ymm8
	vpaddd ymm6, ymm6, ymm2
	vpsrld ymm10, ymm3, 2
	vpslld ymm11, ymm3, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm3, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm3, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm2, ymm2, ymm8
	vpor ymm10, ymm3, ymm4
	vpand ymm10, ymm10, ymm5
	vpand ymm11, ymm3, ymm4
	vpor ymm8, ymm10, ymm11
	vpaddd ymm2, ymm2, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+128]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+480]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+224]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+192]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+192], ymm9
	vpaddd ymm1, ymm1, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1728]
	vpaddd ymm1, ymm1, ymm8
	vpsrld ymm10, ymm6, 6
	vpslld ymm11, ymm6, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm6, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm6, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm1, ymm1, ymm8
	vpxor ymm10, ymm7, ymm0
	vpand ymm10, ymm10, ymm6
	vpxor ymm8, ymm10, ymm0
	vpaddd ymm1, ymm1, ymm8
	vpaddd ymm5, ymm5, ymm1
	vpsrld ymm10, ymm2, 2
	vpslld ymm11, ymm2, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm2, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm2, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm1, ymm1, ymm8
	vpor ymm10, ymm2, ymm3
	vpand ymm10, ymm10, ymm4
	vpand ymm11, ymm2, ymm3
	vpor ymm8, ymm10, ymm11
	vpaddd ymm1, ymm1, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+160]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+256]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+224]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+224], ymm9
	vpaddd ymm0, ymm0, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1760]
	vpaddd ymm0, ymm0, ymm8
	vpsrld ymm10, ymm5, 6
	vpslld ymm11, ymm5, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm5, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm5, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm0, ymm0, ymm8
	vpxor ymm10, ymm6, ymm7
	vpand ymm10, ymm10, ymm5
	vpxor ymm8, ymm10, ymm7
	vpaddd ymm0, ymm0, ymm8
	vpaddd ymm4, ymm4, ymm0
	vpsrld ymm10, ymm1, 2
	vpslld ymm11, ymm1, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm1, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm1, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm0, ymm0, ymm8
	vpor ymm10, ymm1, ymm2
	vpand ymm10, ymm10, ymm3
	vpand ymm11, ymm1, ymm2
	vpor ymm8, ymm10, ymm11
	vpaddd ymm0, ymm0, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+192]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+32]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+288]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+256]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+256], ymm9
	vpaddd ymm7, ymm7, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1792]
	vpaddd ymm7, ymm7, ymm8
	vpsrld ymm10, ymm4, 6
	vpslld ymm11, ymm4, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm4, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm4, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm7, ymm7, ymm8
	vpxor ymm10, ymm5, ymm6
	vpand ymm10, ymm10, ymm4
	vpxor ymm8, ymm10, ymm6
	vpaddd ymm7, ymm7, ymm8
	vpaddd ymm3, ymm3, ymm7
	vpsrld ymm10, ymm0, 2
	vpslld ymm11, ymm0, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm0, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm0, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm7, ymm7, ymm8
	vpor ymm10, ymm0, ymm1
	vpand ymm10, ymm10, ymm2
	vpand ymm11, ymm0, ymm1
	vpor ymm8, ymm10, ymm11
	vpaddd ymm7, ymm7, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+224]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+64]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+320]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+288]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+288], ymm9
	vpaddd ymm6, ymm6, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1824]
	vpaddd ymm6, ymm6, ymm8
	vpsrld ymm10, ymm3, 6
	vpslld ymm11, ymm3, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm3, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm3, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm6, ymm6, ymm8
	vpxor ymm10, ymm4, ymm5
	vpand ymm10, ymm10, ymm3
	vpxor ymm8, ymm10, ymm5
	vpaddd ymm6, ymm6, ymm8
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm10, ymm7, 2
	vpslld ymm11, ymm7, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm7, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm7, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm6, ymm6, ymm8
	vpor ymm10, ymm7, ymm0
	vpand ymm10, ymm10, ymm1
	vpand ymm11, ymm7, ymm0
	vpor ymm8, ymm10, ymm11
	vpaddd ymm6, ymm6, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+256]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+96]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+352]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+320]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+320], ymm9
	vpaddd ymm5, ymm5, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1856]
	vpaddd ymm5, ymm5, ymm8
	vpsrld ymm10, ymm2, 6
	vpslld ymm11, ymm2, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm2, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm2, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm5, ymm5, ymm8
	vpxor ymm10, ymm3, ymm4
	vpand ymm10, ymm10, ymm2
	vpxor ymm8, ymm10, ymm4
	vpaddd ymm5, ymm5, ymm8
	vpaddd ymm1, ymm1, ymm5
	vpsrld ymm10, ymm6, 2
	vpslld ymm11, ymm6, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm6, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm6, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm5, ymm5, ymm8
	vpor ymm10, ymm6, ymm7
	vpand ymm10, ymm10, ymm0
	vpand ymm11, ymm6, ymm7
	vpor ymm8, ymm10, ymm11
	vpaddd ymm5, ymm5, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+288]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+128]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+384]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+352]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+352], ymm9
	vpaddd ymm4, ymm4, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1888]
	vpaddd ymm4, ymm4, ymm8
	vpsrld ymm10, ymm1, 6
	vpslld ymm11, ymm1, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm1, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm1, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm4, ymm4, ymm8
	vpxor ymm10, ymm2, ymm3
	vpand ymm10, ymm10, ymm1
	vpxor ymm8, ymm10, ymm3
	vpaddd ymm4, ymm4, ymm8
	vpaddd ymm0, ymm0, ymm4
	vpsrld ymm10, ymm5, 2
	vpslld ymm11, ymm5, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm5, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm5, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm4, ymm4, ymm8
	vpor ymm10, ymm5, ymm6
	vpand ymm10, ymm10, ymm7
	vpand ymm11, ymm5, ymm6
	vpor ymm8, ymm10, ymm11
	vpaddd ymm4, ymm4, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+320]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+160]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+416]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+384]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+384], ymm9
	vpaddd ymm3, ymm3, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1920]
	vpaddd ymm3, ymm3, ymm8
	vpsrld ymm10, ymm0, 6
	vpslld ymm11, ymm0, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm0, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm0, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm0, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm3, ymm3, ymm8
	vpxor ymm10, ymm1, ymm2
	vpand ymm10, ymm10, ymm0
	vpxor ymm8, ymm10, ymm2
	vpaddd ymm3, ymm3, ymm8
	vpaddd ymm7, ymm7, ymm3
	vpsrld ymm10, ymm4, 2
	vpslld ymm11, ymm4, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm4, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm4, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm4, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm3, ymm3, ymm8
	vpor ymm10, ymm4, ymm5
	vpand ymm10, ymm10, ymm6
	vpand ymm11, ymm4, ymm5
	vpor ymm8, ymm10, ymm11
	vpaddd ymm3, ymm3, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+352]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+192]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+448]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+416]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+416], ymm9
	vpaddd ymm2, ymm2, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1952]
	vpaddd ymm2, ymm2, ymm8
	vpsrld ymm10, ymm7, 6
	vpslld ymm11, ymm7, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm7, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm7, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm7, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm2, ymm2, ymm8
	vpxor ymm10, ymm0, ymm1
	vpand ymm10, ymm10, ymm7
	vpxor ymm8, ymm10, ymm1
	vpaddd ymm2, ymm2, ymm8
	vpaddd ymm6, ymm6, ymm2
	vpsrld ymm10, ymm3, 2
	vpslld ymm11, ymm3, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm3, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm3, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm3, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm2, ymm2, ymm8
	vpor ymm10, ymm3, ymm4
	vpand ymm10, ymm10, ymm5
	vpand ymm11, ymm3, ymm4
	vpor ymm8, ymm10, ymm11
	vpaddd ymm2, ymm2, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+384]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+224]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+480]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+448]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+448], ymm9
	vpaddd ymm1, ymm1, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+1984]
	vpaddd ymm1, ymm1, ymm8
	vpsrld ymm10, ymm6, 6
	vpslld ymm11, ymm6, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm6, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm6, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm6, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm1, ymm1, ymm8
	vpxor ymm10, ymm7, ymm0
	vpand ymm10, ymm10, ymm6
	vpxor ymm8, ymm10, ymm0
	vpaddd ymm1, ymm1, ymm8
	vpaddd ymm5, ymm5, ymm1
	vpsrld ymm10, ymm2, 2
	vpslld ymm11, ymm2, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm2, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm2, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm2, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm1, ymm1, ymm8
	vpor ymm10, ymm2, ymm3
	vpand ymm10, ymm10, ymm4
	vpand ymm11, ymm2, ymm3
	vpor ymm8, ymm10, ymm11
	vpaddd ymm1, ymm1, ymm8
	vmovdqu ymm9, YMMWORD PTR [r8+416]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+256]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8]
	vpsrld ymm10, ymm8, 7
	vpslld ymm11, ymm8, 25
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm8, 18
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm8, 14
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm8, 3
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+480]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+480], ymm9
	vpaddd ymm0, ymm0, ymm9
	vmovdqu ymm8, YMMWORD PTR [r9+2016]
	vpaddd ymm0, ymm0, ymm8
	vpsrld ymm10, ymm5, 6
	vpslld ymm11, ymm5, 26
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm5, 11
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 21
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm5, 7
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm5, 25
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm0, ymm0, ymm8
	vpxor ymm10, ymm6, ymm7
	vpand ymm10, ymm10, ymm5
	vpxor ymm8, ymm10, ymm7
	vpaddd ymm0, ymm0, ymm8
	vpaddd ymm4, ymm4, ymm0
	vpsrld ymm10, ymm1, 2
	vpslld ymm11, ymm1, 30
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm1, 13
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm1, 10
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm8, ymm1, 22
	vpxor ymm8, ymm8, ymm10
	vpaddd ymm0, ymm0, ymm8
	vpor ymm10, ymm1, ymm2
	vpand ymm10, ymm10, ymm3
	vpand ymm11, ymm1, ymm2
	vpor ymm8, ymm10, ymm11
	vpaddd ymm0, ymm0, ymm8
	vpbroadcastd ymm8, DWORD PTR [rbx+1600]
	vpaddd ymm0, ymm0, ymm8
	vmovdqu YMMWORD PTR [r8], ymm0
	vpbroadcastd ymm8, DWORD PTR [rbx+1604]
	vpaddd ymm1, ymm1, ymm8
	vmovdqu YMMWORD PTR [r8+32], ymm1
	vpbroadcastd ymm8, DWORD PTR [rbx+1608]
	vpaddd ymm2, ymm2, ymm8
	vmovdqu YMMWORD PTR [r8+64], ymm2
	vpbroadcastd ymm8, DWORD PTR [rbx+1612]
	vpaddd ymm3, ymm3, ymm8
	vmovdqu YMMWORD PTR [r8+96], ymm3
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
	and eax, -16777216
	mov DWORD PTR [r8+744], eax
	mov rax, r14
	shl rax, 16
	mov DWORD PTR [r8+748], eax
	add r14, 1
	mov DWORD PTR [r8+752], r14d
	cmp r14, 16
	jne 21b
	mov r10, r13
	add r10, 2
	mov eax, 35
	cmp r10, rax
	cmova r10, rax
22:
	movzx r14d, BYTE PTR [rbx+r13*1+30368]
	mov eax, DWORD PTR [r8+512]
	bswap eax
	mov DWORD PTR [rbx+3344], eax
	mov eax, DWORD PTR [r8+544]
	bswap eax
	mov DWORD PTR [rbx+3348], eax
	mov eax, DWORD PTR [r8+576]
	bswap eax
	mov DWORD PTR [rbx+3352], eax
	mov eax, DWORD PTR [r8+608]
	bswap eax
	mov DWORD PTR [rbx+3356], eax
	mov eax, DWORD PTR [r8+516]
	bswap eax
	mov DWORD PTR [rbx+3472], eax
	mov eax, DWORD PTR [r8+548]
	bswap eax
	mov DWORD PTR [rbx+3476], eax
	mov eax, DWORD PTR [r8+580]
	bswap eax
	mov DWORD PTR [rbx+3480], eax
	mov eax, DWORD PTR [r8+612]
	bswap eax
	mov DWORD PTR [rbx+3484], eax
	mov eax, DWORD PTR [r8+520]
	bswap eax
	mov DWORD PTR [rbx+3600], eax
	mov eax, DWORD PTR [r8+552]
	bswap eax
	mov DWORD PTR [rbx+3604], eax
	mov eax, DWORD PTR [r8+584]
	bswap eax
	mov DWORD PTR [rbx+3608], eax
	mov eax, DWORD PTR [r8+616]
	bswap eax
	mov DWORD PTR [rbx+3612], eax
	mov eax, DWORD PTR [r8+524]
	bswap eax
	mov DWORD PTR [rbx+3728], eax
	mov eax, DWORD PTR [r8+556]
	bswap eax
	mov DWORD PTR [rbx+3732], eax
	mov eax, DWORD PTR [r8+588]
	bswap eax
	mov DWORD PTR [rbx+3736], eax
	mov eax, DWORD PTR [r8+620]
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
	mov eax, DWORD PTR [r8+32]
	bswap eax
	mov DWORD PTR [rbx+3348], eax
	mov eax, DWORD PTR [r8+64]
	bswap eax
	mov DWORD PTR [rbx+3352], eax
	mov eax, DWORD PTR [r8+96]
	bswap eax
	mov DWORD PTR [rbx+3356], eax
	mov eax, DWORD PTR [r8+4]
	bswap eax
	mov DWORD PTR [rbx+3472], eax
	mov eax, DWORD PTR [r8+36]
	bswap eax
	mov DWORD PTR [rbx+3476], eax
	mov eax, DWORD PTR [r8+68]
	bswap eax
	mov DWORD PTR [rbx+3480], eax
	mov eax, DWORD PTR [r8+100]
	bswap eax
	mov DWORD PTR [rbx+3484], eax
	mov eax, DWORD PTR [r8+8]
	bswap eax
	mov DWORD PTR [rbx+3600], eax
	mov eax, DWORD PTR [r8+40]
	bswap eax
	mov DWORD PTR [rbx+3604], eax
	mov eax, DWORD PTR [r8+72]
	bswap eax
	mov DWORD PTR [rbx+3608], eax
	mov eax, DWORD PTR [r8+104]
	bswap eax
	mov DWORD PTR [rbx+3612], eax
	mov eax, DWORD PTR [r8+12]
	bswap eax
	mov DWORD PTR [rbx+3728], eax
	mov eax, DWORD PTR [r8+44]
	bswap eax
	mov DWORD PTR [rbx+3732], eax
	mov eax, DWORD PTR [r8+76]
	bswap eax
	mov DWORD PTR [rbx+3736], eax
	mov eax, DWORD PTR [r8+108]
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
	jne 22b
	vzeroupper
	cmp r13, 35
	jne 20b
	mov rdi, rbx
	add rdi, 3808
	mov esi, 2208
	mov edx, 608
	mov rcx, rdi
	add rcx, 48
	mov r8, rbx
	call {vg_slhdsa_sha2_thash4_n16}
	mov rdx, r12
	shl rdx, 4
	add rdx, rbx
	add rdx, 12640
	mov rax, QWORD PTR [rbx+3856]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rbx+3864]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rbx+6064]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [rbx+6072]
	mov QWORD PTR [rdx+24], rax
	mov rax, QWORD PTR [rbx+8272]
	mov QWORD PTR [rdx+32], rax
	mov rax, QWORD PTR [rbx+8280]
	mov QWORD PTR [rdx+40], rax
	mov rax, QWORD PTR [rbx+10480]
	mov QWORD PTR [rdx+48], rax
	mov rax, QWORD PTR [rbx+10488]
	mov QWORD PTR [rdx+56], rax
	mov r15, QWORD PTR [rbx+2432]
	mov r14, QWORD PTR [rbx+2424]
	mov r13, QWORD PTR [rbx+2416]
	mov r12, QWORD PTR [rbx+2408]
	mov rbx, QWORD PTR [rbx+2400]
	ret
	.p2align 6
