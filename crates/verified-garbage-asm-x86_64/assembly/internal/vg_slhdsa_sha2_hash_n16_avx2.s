// The functions of `src/internal/vg_slhdsa_sha2_hash_n16_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_hash_n16_avx2:
	vmovdqu ymm0, YMMWORD PTR [r8]
	vmovdqu ymm1, YMMWORD PTR [r8+32]
	vmovdqu ymm2, YMMWORD PTR [r8+64]
	vmovdqu ymm3, YMMWORD PTR [r8+96]
	vpsrld ymm8, ymm0, 16
	vpbroadcastd ymm9, DWORD PTR [r8+748]
	vpor ymm8, ymm8, ymm9
	vmovdqu ymm9, YMMWORD PTR [r8+672]
	vpslld ymm9, ymm9, 16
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
	vpsrld ymm8, ymm8, 16
	vpslld ymm8, ymm8, 16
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
	lea r9, {VG_SHA256_SHANI_K}
	mov eax, 0
	mov ecx, 0
	mov edx, 256
20:
	vmovdqu ymm10, YMMWORD PTR [r9+rax*1]
	vmovdqu YMMWORD PTR [r8+768], ymm10
	vmovdqu ymm9, YMMWORD PTR [r8+rcx*1]
	vpaddd ymm7, ymm7, ymm9
	vpbroadcastd ymm8, DWORD PTR [r8+768]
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
	vmovdqu ymm9, YMMWORD PTR [r8+rcx*1+32]
	vpaddd ymm6, ymm6, ymm9
	vpbroadcastd ymm8, DWORD PTR [r8+772]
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
	vmovdqu ymm9, YMMWORD PTR [r8+rcx*1+64]
	vpaddd ymm5, ymm5, ymm9
	vpbroadcastd ymm8, DWORD PTR [r8+776]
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
	vmovdqu ymm9, YMMWORD PTR [r8+rcx*1+96]
	vpaddd ymm4, ymm4, ymm9
	vpbroadcastd ymm8, DWORD PTR [r8+780]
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
	vmovdqu ymm9, YMMWORD PTR [r8+rcx*1+128]
	vpaddd ymm3, ymm3, ymm9
	vpbroadcastd ymm8, DWORD PTR [r8+784]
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
	vmovdqu ymm9, YMMWORD PTR [r8+rcx*1+160]
	vpaddd ymm2, ymm2, ymm9
	vpbroadcastd ymm8, DWORD PTR [r8+788]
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
	vmovdqu ymm9, YMMWORD PTR [r8+rcx*1+192]
	vpaddd ymm1, ymm1, ymm9
	vpbroadcastd ymm8, DWORD PTR [r8+792]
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
	vmovdqu ymm9, YMMWORD PTR [r8+rcx*1+224]
	vpaddd ymm0, ymm0, ymm9
	vpbroadcastd ymm8, DWORD PTR [r8+796]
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
	cmp rax, 192
	jb 21f
	jmp 22f
21:
	vmovdqu ymm9, YMMWORD PTR [r8+rdx*1+192]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+rdx*1+32]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+rcx*1+32]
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
	vmovdqu ymm8, YMMWORD PTR [r8+rcx*1]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+rcx*1], ymm9
	vmovdqu ymm9, YMMWORD PTR [r8+rdx*1+224]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+rdx*1+64]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+rcx*1+64]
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
	vmovdqu ymm8, YMMWORD PTR [r8+rcx*1+32]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+rcx*1+32], ymm9
	vmovdqu ymm9, YMMWORD PTR [r8+rcx*1]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+rdx*1+96]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+rcx*1+96]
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
	vmovdqu ymm8, YMMWORD PTR [r8+rcx*1+64]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+rcx*1+64], ymm9
	vmovdqu ymm9, YMMWORD PTR [r8+rcx*1+32]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+rdx*1+128]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+rcx*1+128]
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
	vmovdqu ymm8, YMMWORD PTR [r8+rcx*1+96]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+rcx*1+96], ymm9
	vmovdqu ymm9, YMMWORD PTR [r8+rcx*1+64]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+rdx*1+160]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+rcx*1+160]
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
	vmovdqu ymm8, YMMWORD PTR [r8+rcx*1+128]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+rcx*1+128], ymm9
	vmovdqu ymm9, YMMWORD PTR [r8+rcx*1+96]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+rdx*1+192]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+rcx*1+192]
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
	vmovdqu ymm8, YMMWORD PTR [r8+rcx*1+160]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+rcx*1+160], ymm9
	vmovdqu ymm9, YMMWORD PTR [r8+rcx*1+128]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+rdx*1+224]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+rcx*1+224]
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
	vmovdqu ymm8, YMMWORD PTR [r8+rcx*1+192]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+rcx*1+192], ymm9
	vmovdqu ymm9, YMMWORD PTR [r8+rcx*1+160]
	vpsrld ymm10, ymm9, 17
	vpslld ymm11, ymm9, 15
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm11, ymm9, 19
	vpxor ymm10, ymm10, ymm11
	vpslld ymm11, ymm9, 13
	vpxor ymm10, ymm10, ymm11
	vpsrld ymm9, ymm9, 10
	vpxor ymm9, ymm9, ymm10
	vmovdqu ymm8, YMMWORD PTR [r8+rcx*1]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu ymm8, YMMWORD PTR [r8+rdx*1]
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
	vmovdqu ymm8, YMMWORD PTR [r8+rcx*1+224]
	vpaddd ymm9, ymm9, ymm8
	vmovdqu YMMWORD PTR [r8+rcx*1+224], ymm9
22:
	xor rcx, 256
	xor rdx, 256
	add rax, 32
	cmp rax, 256
	jne 20b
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
	ret
	.p2align 6
