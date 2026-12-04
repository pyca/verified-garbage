// The functions of `src/internal/vg_mlkem1024_kpke_encrypt_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_kpke_encrypt_avx512:
	mov QWORD PTR [r9+19456], rbx
	mov QWORD PTR [r9+19464], rbp
	mov QWORD PTR [r9+19472], r12
	mov QWORD PTR [r9+19480], r13
	mov QWORD PTR [r9+19488], r14
	mov QWORD PTR [r9+19496], r15
	mov rbx, r9
	mov r15, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov rdi, r12
	add rdi, 0
	mov rsi, rbx
	add rsi, 8192
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+1184]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+1216]
	movabs rax, 17179869184
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	mov eax, 4095
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 3329
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov ecx, 31
20:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm8
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpsubd ymm0, ymm0, ymm11
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm11
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	add rdi, 12
	add rsi, 32
	sub rcx, 1
	jne 20b
	sub rdi, 4
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm12
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpsubd ymm0, ymm0, ymm11
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm11
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	vzeroupper
	mov rdi, r12
	add rdi, 384
	mov rsi, rbx
	add rsi, 9216
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+1184]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+1216]
	movabs rax, 17179869184
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	mov eax, 4095
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 3329
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov ecx, 31
21:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm8
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpsubd ymm0, ymm0, ymm11
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm11
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	add rdi, 12
	add rsi, 32
	sub rcx, 1
	jne 21b
	sub rdi, 4
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm12
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpsubd ymm0, ymm0, ymm11
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm11
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	vzeroupper
	mov rdi, r12
	add rdi, 768
	mov rsi, rbx
	add rsi, 10240
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+1184]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+1216]
	movabs rax, 17179869184
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	mov eax, 4095
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 3329
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov ecx, 31
22:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm8
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpsubd ymm0, ymm0, ymm11
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm11
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	add rdi, 12
	add rsi, 32
	sub rcx, 1
	jne 22b
	sub rdi, 4
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm12
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpsubd ymm0, ymm0, ymm11
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm11
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	vzeroupper
	mov rdi, r12
	add rdi, 1152
	mov rsi, rbx
	add rsi, 11264
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+1184]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+1216]
	movabs rax, 17179869184
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	mov eax, 4095
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 3329
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov ecx, 31
23:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm8
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpsubd ymm0, ymm0, ymm11
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm11
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	add rdi, 12
	add rsi, 32
	sub rcx, 1
	jne 23b
	sub rdi, 4
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm12
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpsubd ymm0, ymm0, ymm11
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm11
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	vzeroupper
	mov rdi, rbx
	add rdi, 12288
	mov rsi, rbp
	add rsi, 0
	mov rdx, rbx
	add rdx, 8192
	mov rcx, r13
	add rcx, 0
	mov r8, rbx
	add r8, 0
	lea r9, {VG_MLKEM_ZETAS_AVX512}
	vmovdqu32 zmm15, ZMMWORD PTR [r9]
	mov r11, r8
	mov r10d, 4
24:
	vmovdqu32 zmm0, ZMMWORD PTR [rcx]
	vmovdqu32 zmm1, ZMMWORD PTR [rcx+64]
	vmovdqu32 zmm2, ZMMWORD PTR [rcx+128]
	vmovdqu32 zmm3, ZMMWORD PTR [rcx+192]
	vmovdqu32 zmm4, ZMMWORD PTR [rcx+256]
	vmovdqu32 zmm5, ZMMWORD PTR [rcx+320]
	vmovdqu32 zmm6, ZMMWORD PTR [rcx+384]
	vmovdqu32 zmm7, ZMMWORD PTR [rcx+448]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1088]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1152]
	vpmullw zmm8, zmm4, zmm12
	vpmulhw zmm4, zmm4, zmm11
	vpmulhw zmm8, zmm8, zmm15
	vpsubw zmm4, zmm4, zmm8
	vpsubw zmm8, zmm0, zmm4
	vpaddw zmm0, zmm0, zmm4
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vpsubw zmm4, zmm1, zmm5
	vpaddw zmm1, zmm1, zmm5
	vpmullw zmm5, zmm6, zmm12
	vpmulhw zmm6, zmm6, zmm11
	vpmulhw zmm5, zmm5, zmm15
	vpsubw zmm6, zmm6, zmm5
	vpsubw zmm5, zmm2, zmm6
	vpaddw zmm2, zmm2, zmm6
	vpmullw zmm6, zmm7, zmm12
	vpmulhw zmm7, zmm7, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm7, zmm7, zmm6
	vpsubw zmm6, zmm3, zmm7
	vpaddw zmm3, zmm3, zmm7
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1216]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1280]
	vpmullw zmm7, zmm2, zmm12
	vpmulhw zmm2, zmm2, zmm11
	vpmulhw zmm7, zmm7, zmm15
	vpsubw zmm2, zmm2, zmm7
	vpsubw zmm7, zmm0, zmm2
	vpaddw zmm0, zmm0, zmm2
	vpmullw zmm2, zmm3, zmm12
	vpmulhw zmm3, zmm3, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm3, zmm3, zmm2
	vpsubw zmm2, zmm1, zmm3
	vpaddw zmm1, zmm1, zmm3
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1344]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1408]
	vpmullw zmm3, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm3, zmm3, zmm15
	vpsubw zmm5, zmm5, zmm3
	vpsubw zmm3, zmm8, zmm5
	vpaddw zmm8, zmm8, zmm5
	vpmullw zmm5, zmm6, zmm12
	vpmulhw zmm6, zmm6, zmm11
	vpmulhw zmm5, zmm5, zmm15
	vpsubw zmm6, zmm6, zmm5
	vpsubw zmm5, zmm4, zmm6
	vpaddw zmm4, zmm4, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1472]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1536]
	vpmullw zmm6, zmm1, zmm12
	vpmulhw zmm1, zmm1, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm1, zmm1, zmm6
	vpsubw zmm6, zmm0, zmm1
	vpaddw zmm0, zmm0, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1600]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1664]
	vpmullw zmm1, zmm2, zmm12
	vpmulhw zmm2, zmm2, zmm11
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm2, zmm2, zmm1
	vpsubw zmm1, zmm7, zmm2
	vpaddw zmm7, zmm7, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1728]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1792]
	vpmullw zmm2, zmm4, zmm12
	vpmulhw zmm4, zmm4, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm4, zmm4, zmm2
	vpsubw zmm2, zmm8, zmm4
	vpaddw zmm8, zmm8, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1856]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1920]
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vpsubw zmm4, zmm3, zmm5
	vpaddw zmm3, zmm3, zmm5
	vmovdqu32 zmm13, ZMMWORD PTR [r9+64]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+128]
	vmovdqa64 zmm5, zmm0
	vpermt2d zmm5, zmm14, zmm6
	vpermt2d zmm0, zmm13, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1984]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2048]
	vpmullw zmm6, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm5, zmm5, zmm6
	vpsubw zmm6, zmm0, zmm5
	vpaddw zmm0, zmm0, zmm5
	vmovdqa64 zmm5, zmm7
	vpermt2d zmm5, zmm14, zmm1
	vpermt2d zmm7, zmm13, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2112]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2176]
	vpmullw zmm1, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm5, zmm5, zmm1
	vpsubw zmm1, zmm7, zmm5
	vpaddw zmm7, zmm7, zmm5
	vmovdqa64 zmm5, zmm8
	vpermt2d zmm5, zmm14, zmm2
	vpermt2d zmm8, zmm13, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2240]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2304]
	vpmullw zmm2, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm5, zmm5, zmm2
	vpsubw zmm2, zmm8, zmm5
	vpaddw zmm8, zmm8, zmm5
	vmovdqa64 zmm5, zmm3
	vpermt2d zmm5, zmm14, zmm4
	vpermt2d zmm3, zmm13, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2368]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2432]
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vpsubw zmm4, zmm3, zmm5
	vpaddw zmm3, zmm3, zmm5
	vmovdqa64 zmm5, zmm0
	vpermt2d zmm5, zmm14, zmm6
	vpermt2d zmm0, zmm13, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2496]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2560]
	vpmullw zmm6, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm5, zmm5, zmm6
	vpsubw zmm6, zmm0, zmm5
	vpaddw zmm0, zmm0, zmm5
	vmovdqa64 zmm5, zmm7
	vpermt2d zmm5, zmm14, zmm1
	vpermt2d zmm7, zmm13, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2624]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2688]
	vpmullw zmm1, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm5, zmm5, zmm1
	vpsubw zmm1, zmm7, zmm5
	vpaddw zmm7, zmm7, zmm5
	vmovdqa64 zmm5, zmm8
	vpermt2d zmm5, zmm14, zmm2
	vpermt2d zmm8, zmm13, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2752]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2816]
	vpmullw zmm2, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm5, zmm5, zmm2
	vpsubw zmm2, zmm8, zmm5
	vpaddw zmm8, zmm8, zmm5
	vmovdqa64 zmm5, zmm3
	vpermt2d zmm5, zmm14, zmm4
	vpermt2d zmm3, zmm13, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2880]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2944]
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vpsubw zmm4, zmm3, zmm5
	vpaddw zmm3, zmm3, zmm5
	vmovdqa64 zmm5, zmm0
	vpermt2d zmm5, zmm14, zmm6
	vpermt2d zmm0, zmm13, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3008]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3072]
	vpmullw zmm6, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm5, zmm5, zmm6
	vpsubw zmm6, zmm0, zmm5
	vpaddw zmm0, zmm0, zmm5
	vmovdqa64 zmm5, zmm7
	vpermt2d zmm5, zmm14, zmm1
	vpermt2d zmm7, zmm13, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3136]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3200]
	vpmullw zmm1, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm5, zmm5, zmm1
	vpsubw zmm1, zmm7, zmm5
	vpaddw zmm7, zmm7, zmm5
	vmovdqa64 zmm5, zmm8
	vpermt2d zmm5, zmm14, zmm2
	vpermt2d zmm8, zmm13, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3264]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3328]
	vpmullw zmm2, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm5, zmm5, zmm2
	vpsubw zmm2, zmm8, zmm5
	vpaddw zmm8, zmm8, zmm5
	vmovdqa64 zmm5, zmm3
	vpermt2d zmm5, zmm14, zmm4
	vpermt2d zmm3, zmm13, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3392]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3456]
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vpsubw zmm4, zmm3, zmm5
	vpaddw zmm3, zmm3, zmm5
	vmovdqa64 zmm5, zmm0
	vpermt2d zmm5, zmm14, zmm6
	vpermt2d zmm0, zmm13, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3520]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3584]
	vpmullw zmm6, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm5, zmm5, zmm6
	vpsubw zmm6, zmm0, zmm5
	vpaddw zmm0, zmm0, zmm5
	vmovdqa64 zmm5, zmm7
	vpermt2d zmm5, zmm14, zmm1
	vpermt2d zmm7, zmm13, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3648]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3712]
	vpmullw zmm1, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm5, zmm5, zmm1
	vpsubw zmm1, zmm7, zmm5
	vpaddw zmm7, zmm7, zmm5
	vmovdqa64 zmm5, zmm8
	vpermt2d zmm5, zmm14, zmm2
	vpermt2d zmm8, zmm13, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3776]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3840]
	vpmullw zmm2, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm5, zmm5, zmm2
	vpsubw zmm2, zmm8, zmm5
	vpaddw zmm8, zmm8, zmm5
	vmovdqa64 zmm5, zmm3
	vpermt2d zmm5, zmm14, zmm4
	vpermt2d zmm3, zmm13, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3904]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3968]
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vpsubw zmm4, zmm3, zmm5
	vpaddw zmm3, zmm3, zmm5
	vmovdqa64 zmm5, zmm0
	vpermt2d zmm5, zmm14, zmm6
	vpermt2d zmm0, zmm13, zmm6
	vmovdqa64 zmm6, zmm7
	vpermt2d zmm6, zmm14, zmm1
	vpermt2d zmm7, zmm13, zmm1
	vmovdqa64 zmm1, zmm8
	vpermt2d zmm1, zmm14, zmm2
	vpermt2d zmm8, zmm13, zmm2
	vmovdqa64 zmm2, zmm3
	vpermt2d zmm2, zmm14, zmm4
	vpermt2d zmm3, zmm13, zmm4
	vmovdqu32 zmm13, ZMMWORD PTR [r9+704]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+768]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+4032]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4096]
	vmovdqa64 zmm9, zmm0
	vpmullw zmm10, zmm9, zmm12
	vpmulhw zmm9, zmm9, zmm11
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm9, zmm9, zmm10
	vpmullw zmm10, zmm0, zmm14
	vpmulhw zmm0, zmm0, zmm13
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm0, zmm0, zmm10
	vprold zmm0, zmm0, 16
	vmovdqu32 ZMMWORD PTR [r11], zmm9
	vmovdqu32 ZMMWORD PTR [r11+512], zmm0
	vmovdqu32 zmm11, ZMMWORD PTR [r9+4160]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4224]
	vmovdqa64 zmm9, zmm5
	vpmullw zmm10, zmm9, zmm12
	vpmulhw zmm9, zmm9, zmm11
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm9, zmm9, zmm10
	vpmullw zmm10, zmm5, zmm14
	vpmulhw zmm5, zmm5, zmm13
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm5, zmm5, zmm10
	vprold zmm5, zmm5, 16
	vmovdqu32 ZMMWORD PTR [r11+64], zmm9
	vmovdqu32 ZMMWORD PTR [r11+576], zmm5
	vmovdqu32 zmm11, ZMMWORD PTR [r9+4288]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4352]
	vmovdqa64 zmm9, zmm7
	vpmullw zmm10, zmm9, zmm12
	vpmulhw zmm9, zmm9, zmm11
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm9, zmm9, zmm10
	vpmullw zmm10, zmm7, zmm14
	vpmulhw zmm7, zmm7, zmm13
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm7, zmm7, zmm10
	vprold zmm7, zmm7, 16
	vmovdqu32 ZMMWORD PTR [r11+128], zmm9
	vmovdqu32 ZMMWORD PTR [r11+640], zmm7
	vmovdqu32 zmm11, ZMMWORD PTR [r9+4416]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4480]
	vmovdqa64 zmm9, zmm6
	vpmullw zmm10, zmm9, zmm12
	vpmulhw zmm9, zmm9, zmm11
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm9, zmm9, zmm10
	vpmullw zmm10, zmm6, zmm14
	vpmulhw zmm6, zmm6, zmm13
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm6, zmm6, zmm10
	vprold zmm6, zmm6, 16
	vmovdqu32 ZMMWORD PTR [r11+192], zmm9
	vmovdqu32 ZMMWORD PTR [r11+704], zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+4544]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4608]
	vmovdqa64 zmm9, zmm8
	vpmullw zmm10, zmm9, zmm12
	vpmulhw zmm9, zmm9, zmm11
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm9, zmm9, zmm10
	vpmullw zmm10, zmm8, zmm14
	vpmulhw zmm8, zmm8, zmm13
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm8, zmm8, zmm10
	vprold zmm8, zmm8, 16
	vmovdqu32 ZMMWORD PTR [r11+256], zmm9
	vmovdqu32 ZMMWORD PTR [r11+768], zmm8
	vmovdqu32 zmm11, ZMMWORD PTR [r9+4672]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4736]
	vmovdqa64 zmm9, zmm1
	vpmullw zmm10, zmm9, zmm12
	vpmulhw zmm9, zmm9, zmm11
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm9, zmm9, zmm10
	vpmullw zmm10, zmm1, zmm14
	vpmulhw zmm1, zmm1, zmm13
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm1, zmm1, zmm10
	vprold zmm1, zmm1, 16
	vmovdqu32 ZMMWORD PTR [r11+320], zmm9
	vmovdqu32 ZMMWORD PTR [r11+832], zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+4800]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4864]
	vmovdqa64 zmm9, zmm3
	vpmullw zmm10, zmm9, zmm12
	vpmulhw zmm9, zmm9, zmm11
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm9, zmm9, zmm10
	vpmullw zmm10, zmm3, zmm14
	vpmulhw zmm3, zmm3, zmm13
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm3, zmm3, zmm10
	vprold zmm3, zmm3, 16
	vmovdqu32 ZMMWORD PTR [r11+384], zmm9
	vmovdqu32 ZMMWORD PTR [r11+896], zmm3
	vmovdqu32 zmm11, ZMMWORD PTR [r9+4928]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4992]
	vmovdqa64 zmm9, zmm2
	vpmullw zmm10, zmm9, zmm12
	vpmulhw zmm9, zmm9, zmm11
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm9, zmm9, zmm10
	vpmullw zmm10, zmm2, zmm14
	vpmulhw zmm2, zmm2, zmm13
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm2, zmm2, zmm10
	vprold zmm2, zmm2, 16
	vmovdqu32 ZMMWORD PTR [r11+448], zmm9
	vmovdqu32 ZMMWORD PTR [r11+960], zmm2
	add rcx, 512
	add r11, 1024
	sub r10, 1
	jne 24b
	vmovdqu32 zmm13, ZMMWORD PTR [r9+5312]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+5376]
	mov r10d, 4
25:
	mov eax, 0
	mov ecx, 8
26:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+rax*1]
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+512]
	vpmaddwd zmm3, zmm0, zmm1
	vpmaddwd zmm4, zmm0, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+rax*1+2048]
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1+1024]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+1536]
	vpmaddwd zmm1, zmm0, zmm1
	vpmaddwd zmm2, zmm0, zmm2
	vpaddd zmm3, zmm3, zmm1
	vpaddd zmm4, zmm4, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+rax*1+4096]
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1+2048]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+2560]
	vpmaddwd zmm1, zmm0, zmm1
	vpmaddwd zmm2, zmm0, zmm2
	vpaddd zmm3, zmm3, zmm1
	vpaddd zmm4, zmm4, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+rax*1+6144]
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1+3072]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+3584]
	vpmaddwd zmm1, zmm0, zmm1
	vpmaddwd zmm2, zmm0, zmm2
	vpaddd zmm3, zmm3, zmm1
	vpaddd zmm4, zmm4, zmm2
	vpmullw zmm1, zmm3, zmm13
	vpmullw zmm2, zmm4, zmm13
	vpmaddwd zmm1, zmm1, zmm14
	vpmaddwd zmm2, zmm2, zmm14
	vpsubd zmm3, zmm3, zmm1
	vpsubd zmm4, zmm4, zmm2
	vprold zmm3, zmm3, 16
	vporq zmm3, zmm3, zmm4
	vmovdqu32 ZMMWORD PTR [rdi+rax*1], zmm3
	add rax, 64
	sub rcx, 1
	jne 26b
	add rsi, 512
	add rdi, 1024
	sub r10, 1
	jne 25b
	vmovdqu32 zmm11, ZMMWORD PTR [r9+448]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+512]
	mov eax, 0
	mov ecx, 8
27:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+rax*1]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+rax*1+64]
	vmovdqa64 zmm1, zmm0
	vpermt2d zmm1, zmm12, zmm2
	vpermt2d zmm0, zmm11, zmm2
	vprold zmm1, zmm1, 16
	vporq zmm0, zmm0, zmm1
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+512]
	vpmaddwd zmm3, zmm0, zmm1
	vpmaddwd zmm4, zmm0, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+rax*1+1024]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+rax*1+1088]
	vmovdqa64 zmm1, zmm0
	vpermt2d zmm1, zmm12, zmm2
	vpermt2d zmm0, zmm11, zmm2
	vprold zmm1, zmm1, 16
	vporq zmm0, zmm0, zmm1
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1+1024]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+1536]
	vpmaddwd zmm1, zmm0, zmm1
	vpmaddwd zmm2, zmm0, zmm2
	vpaddd zmm3, zmm3, zmm1
	vpaddd zmm4, zmm4, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+rax*1+2048]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+rax*1+2112]
	vmovdqa64 zmm1, zmm0
	vpermt2d zmm1, zmm12, zmm2
	vpermt2d zmm0, zmm11, zmm2
	vprold zmm1, zmm1, 16
	vporq zmm0, zmm0, zmm1
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1+2048]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+2560]
	vpmaddwd zmm1, zmm0, zmm1
	vpmaddwd zmm2, zmm0, zmm2
	vpaddd zmm3, zmm3, zmm1
	vpaddd zmm4, zmm4, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+rax*1+3072]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+rax*1+3136]
	vmovdqa64 zmm1, zmm0
	vpermt2d zmm1, zmm12, zmm2
	vpermt2d zmm0, zmm11, zmm2
	vprold zmm1, zmm1, 16
	vporq zmm0, zmm0, zmm1
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1+3072]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+3584]
	vpmaddwd zmm1, zmm0, zmm1
	vpmaddwd zmm2, zmm0, zmm2
	vpaddd zmm3, zmm3, zmm1
	vpaddd zmm4, zmm4, zmm2
	vpmullw zmm1, zmm3, zmm13
	vpmullw zmm2, zmm4, zmm13
	vpmaddwd zmm1, zmm1, zmm14
	vpmaddwd zmm2, zmm2, zmm14
	vpsubd zmm3, zmm3, zmm1
	vpsubd zmm4, zmm4, zmm2
	vprold zmm3, zmm3, 16
	vporq zmm3, zmm3, zmm4
	vmovdqu32 ZMMWORD PTR [rdi+rax*1], zmm3
	add rdx, 64
	add rax, 64
	sub rcx, 1
	jne 27b
	sub rdi, 4096
	mov r10d, 5
28:
	vmovdqu32 zmm0, ZMMWORD PTR [rdi]
	vmovdqu32 zmm1, ZMMWORD PTR [rdi+64]
	vmovdqu32 zmm2, ZMMWORD PTR [rdi+128]
	vmovdqu32 zmm3, ZMMWORD PTR [rdi+192]
	vmovdqu32 zmm4, ZMMWORD PTR [rdi+256]
	vmovdqu32 zmm5, ZMMWORD PTR [rdi+320]
	vmovdqu32 zmm6, ZMMWORD PTR [rdi+384]
	vmovdqu32 zmm7, ZMMWORD PTR [rdi+448]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+192]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+256]
	vmovdqa64 zmm8, zmm0
	vpermt2d zmm8, zmm14, zmm1
	vpermt2d zmm0, zmm13, zmm1
	vpsubw zmm1, zmm0, zmm8
	vpaddw zmm8, zmm8, zmm0
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3904]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3968]
	vpmullw zmm0, zmm1, zmm12
	vpmulhw zmm1, zmm1, zmm11
	vpmulhw zmm0, zmm0, zmm15
	vpsubw zmm1, zmm1, zmm0
	vmovdqa64 zmm0, zmm2
	vpermt2d zmm0, zmm14, zmm3
	vpermt2d zmm2, zmm13, zmm3
	vpsubw zmm3, zmm2, zmm0
	vpaddw zmm0, zmm0, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3776]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3840]
	vpmullw zmm2, zmm3, zmm12
	vpmulhw zmm3, zmm3, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm3, zmm3, zmm2
	vmovdqa64 zmm2, zmm4
	vpermt2d zmm2, zmm14, zmm5
	vpermt2d zmm4, zmm13, zmm5
	vpsubw zmm5, zmm4, zmm2
	vpaddw zmm2, zmm2, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3648]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3712]
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vmovdqa64 zmm4, zmm6
	vpermt2d zmm4, zmm14, zmm7
	vpermt2d zmm6, zmm13, zmm7
	vpsubw zmm7, zmm6, zmm4
	vpaddw zmm4, zmm4, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3520]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3584]
	vpmullw zmm6, zmm7, zmm12
	vpmulhw zmm7, zmm7, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm7, zmm7, zmm6
	vmovdqu32 zmm13, ZMMWORD PTR [r9+448]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+512]
	vmovdqa64 zmm6, zmm1
	vpermt2d zmm6, zmm14, zmm8
	vpermt2d zmm1, zmm13, zmm8
	vpsubw zmm8, zmm1, zmm6
	vpaddw zmm6, zmm6, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3392]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3456]
	vpmullw zmm1, zmm8, zmm12
	vpmulhw zmm8, zmm8, zmm11
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm8, zmm8, zmm1
	vmovdqa64 zmm1, zmm3
	vpermt2d zmm1, zmm14, zmm0
	vpermt2d zmm3, zmm13, zmm0
	vpsubw zmm0, zmm3, zmm1
	vpaddw zmm1, zmm1, zmm3
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3264]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3328]
	vpmullw zmm3, zmm0, zmm12
	vpmulhw zmm0, zmm0, zmm11
	vpmulhw zmm3, zmm3, zmm15
	vpsubw zmm0, zmm0, zmm3
	vmovdqa64 zmm3, zmm5
	vpermt2d zmm3, zmm14, zmm2
	vpermt2d zmm5, zmm13, zmm2
	vpsubw zmm2, zmm5, zmm3
	vpaddw zmm3, zmm3, zmm5
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3136]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3200]
	vpmullw zmm5, zmm2, zmm12
	vpmulhw zmm2, zmm2, zmm11
	vpmulhw zmm5, zmm5, zmm15
	vpsubw zmm2, zmm2, zmm5
	vmovdqa64 zmm5, zmm7
	vpermt2d zmm5, zmm14, zmm4
	vpermt2d zmm7, zmm13, zmm4
	vpsubw zmm4, zmm7, zmm5
	vpaddw zmm5, zmm5, zmm7
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3008]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3072]
	vpmullw zmm7, zmm4, zmm12
	vpmulhw zmm4, zmm4, zmm11
	vpmulhw zmm7, zmm7, zmm15
	vpsubw zmm4, zmm4, zmm7
	vmovdqa64 zmm7, zmm8
	vpermt2d zmm7, zmm14, zmm6
	vpermt2d zmm8, zmm13, zmm6
	vpsubw zmm6, zmm8, zmm7
	vpaddw zmm7, zmm7, zmm8
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2880]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2944]
	vpmullw zmm8, zmm6, zmm12
	vpmulhw zmm6, zmm6, zmm11
	vpmulhw zmm8, zmm8, zmm15
	vpsubw zmm6, zmm6, zmm8
	vmovdqu32 zmm11, ZMMWORD PTR [r9+576]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+640]
	vpmullw zmm8, zmm7, zmm12
	vpmulhw zmm7, zmm7, zmm11
	vpmulhw zmm8, zmm8, zmm15
	vpsubw zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm0
	vpermt2d zmm8, zmm14, zmm1
	vpermt2d zmm0, zmm13, zmm1
	vpsubw zmm1, zmm0, zmm8
	vpaddw zmm8, zmm8, zmm0
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2752]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2816]
	vpmullw zmm0, zmm1, zmm12
	vpmulhw zmm1, zmm1, zmm11
	vpmulhw zmm0, zmm0, zmm15
	vpsubw zmm1, zmm1, zmm0
	vmovdqu32 zmm11, ZMMWORD PTR [r9+576]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+640]
	vpmullw zmm0, zmm8, zmm12
	vpmulhw zmm8, zmm8, zmm11
	vpmulhw zmm0, zmm0, zmm15
	vpsubw zmm8, zmm8, zmm0
	vmovdqa64 zmm0, zmm2
	vpermt2d zmm0, zmm14, zmm3
	vpermt2d zmm2, zmm13, zmm3
	vpsubw zmm3, zmm2, zmm0
	vpaddw zmm0, zmm0, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2624]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2688]
	vpmullw zmm2, zmm3, zmm12
	vpmulhw zmm3, zmm3, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm3, zmm3, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r9+576]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+640]
	vpmullw zmm2, zmm0, zmm12
	vpmulhw zmm0, zmm0, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm0, zmm0, zmm2
	vmovdqa64 zmm2, zmm4
	vpermt2d zmm2, zmm14, zmm5
	vpermt2d zmm4, zmm13, zmm5
	vpsubw zmm5, zmm4, zmm2
	vpaddw zmm2, zmm2, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2496]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2560]
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+576]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+640]
	vpmullw zmm4, zmm2, zmm12
	vpmulhw zmm2, zmm2, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm2, zmm2, zmm4
	vmovdqa64 zmm4, zmm6
	vpermt2d zmm4, zmm14, zmm7
	vpermt2d zmm6, zmm13, zmm7
	vpsubw zmm7, zmm6, zmm4
	vpaddw zmm4, zmm4, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2368]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2432]
	vpmullw zmm6, zmm7, zmm12
	vpmulhw zmm7, zmm7, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm7, zmm7, zmm6
	vmovdqa64 zmm6, zmm1
	vpermt2d zmm6, zmm14, zmm8
	vpermt2d zmm1, zmm13, zmm8
	vpsubw zmm8, zmm1, zmm6
	vpaddw zmm6, zmm6, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2240]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2304]
	vpmullw zmm1, zmm8, zmm12
	vpmulhw zmm8, zmm8, zmm11
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm8, zmm8, zmm1
	vmovdqa64 zmm1, zmm3
	vpermt2d zmm1, zmm14, zmm0
	vpermt2d zmm3, zmm13, zmm0
	vpsubw zmm0, zmm3, zmm1
	vpaddw zmm1, zmm1, zmm3
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2112]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2176]
	vpmullw zmm3, zmm0, zmm12
	vpmulhw zmm0, zmm0, zmm11
	vpmulhw zmm3, zmm3, zmm15
	vpsubw zmm0, zmm0, zmm3
	vmovdqa64 zmm3, zmm5
	vpermt2d zmm3, zmm14, zmm2
	vpermt2d zmm5, zmm13, zmm2
	vpsubw zmm2, zmm5, zmm3
	vpaddw zmm3, zmm3, zmm5
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1984]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2048]
	vpmullw zmm5, zmm2, zmm12
	vpmulhw zmm2, zmm2, zmm11
	vpmulhw zmm5, zmm5, zmm15
	vpsubw zmm2, zmm2, zmm5
	vmovdqu32 zmm13, ZMMWORD PTR [r9+320]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+384]
	vmovdqa64 zmm5, zmm7
	vpermt2d zmm5, zmm14, zmm4
	vpermt2d zmm7, zmm13, zmm4
	vmovdqa64 zmm4, zmm8
	vpermt2d zmm4, zmm14, zmm6
	vpermt2d zmm8, zmm13, zmm6
	vmovdqa64 zmm6, zmm0
	vpermt2d zmm6, zmm14, zmm1
	vpermt2d zmm0, zmm13, zmm1
	vmovdqa64 zmm1, zmm2
	vpermt2d zmm1, zmm14, zmm3
	vpermt2d zmm2, zmm13, zmm3
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1856]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1920]
	vpsubw zmm3, zmm5, zmm7
	vpaddw zmm7, zmm7, zmm5
	vpmullw zmm5, zmm3, zmm12
	vpmulhw zmm3, zmm3, zmm11
	vpmulhw zmm5, zmm5, zmm15
	vpsubw zmm3, zmm3, zmm5
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1728]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1792]
	vpsubw zmm5, zmm4, zmm8
	vpaddw zmm8, zmm8, zmm4
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1600]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1664]
	vpsubw zmm4, zmm6, zmm0
	vpaddw zmm0, zmm0, zmm6
	vpmullw zmm6, zmm4, zmm12
	vpmulhw zmm4, zmm4, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm4, zmm4, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1472]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1536]
	vpsubw zmm6, zmm1, zmm2
	vpaddw zmm2, zmm2, zmm1
	vpmullw zmm1, zmm6, zmm12
	vpmulhw zmm6, zmm6, zmm11
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm6, zmm6, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1344]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1408]
	vpsubw zmm1, zmm8, zmm7
	vpaddw zmm7, zmm7, zmm8
	vpmullw zmm8, zmm1, zmm12
	vpmulhw zmm1, zmm1, zmm11
	vpmulhw zmm8, zmm8, zmm15
	vpsubw zmm1, zmm1, zmm8
	vpsubw zmm8, zmm5, zmm3
	vpaddw zmm3, zmm3, zmm5
	vpmullw zmm5, zmm8, zmm12
	vpmulhw zmm8, zmm8, zmm11
	vpmulhw zmm5, zmm5, zmm15
	vpsubw zmm8, zmm8, zmm5
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1216]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1280]
	vpsubw zmm5, zmm2, zmm0
	vpaddw zmm0, zmm0, zmm2
	vpmullw zmm2, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm5, zmm5, zmm2
	vpsubw zmm2, zmm6, zmm4
	vpaddw zmm4, zmm4, zmm6
	vpmullw zmm6, zmm2, zmm12
	vpmulhw zmm2, zmm2, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm2, zmm2, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+576]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+640]
	vpmullw zmm6, zmm7, zmm12
	vpmulhw zmm7, zmm7, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm7, zmm7, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+832]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+896]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+960]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+1024]
	vpsubw zmm6, zmm0, zmm7
	vpaddw zmm7, zmm7, zmm0
	vpmullw zmm0, zmm7, zmm12
	vpmulhw zmm7, zmm7, zmm11
	vpmulhw zmm0, zmm0, zmm15
	vpsubw zmm7, zmm7, zmm0
	vpmullw zmm0, zmm6, zmm14
	vpmulhw zmm6, zmm6, zmm13
	vpmulhw zmm0, zmm0, zmm15
	vpsubw zmm6, zmm6, zmm0
	vpsubw zmm0, zmm4, zmm3
	vpaddw zmm3, zmm3, zmm4
	vpmullw zmm4, zmm3, zmm12
	vpmulhw zmm3, zmm3, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm3, zmm3, zmm4
	vpmullw zmm4, zmm0, zmm14
	vpmulhw zmm0, zmm0, zmm13
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm0, zmm0, zmm4
	vpsubw zmm4, zmm5, zmm1
	vpaddw zmm1, zmm1, zmm5
	vpmullw zmm5, zmm1, zmm12
	vpmulhw zmm1, zmm1, zmm11
	vpmulhw zmm5, zmm5, zmm15
	vpsubw zmm1, zmm1, zmm5
	vpmullw zmm5, zmm4, zmm14
	vpmulhw zmm4, zmm4, zmm13
	vpmulhw zmm5, zmm5, zmm15
	vpsubw zmm4, zmm4, zmm5
	vpsubw zmm5, zmm2, zmm8
	vpaddw zmm8, zmm8, zmm2
	vpmullw zmm2, zmm8, zmm12
	vpmulhw zmm8, zmm8, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm8, zmm8, zmm2
	vpmullw zmm2, zmm5, zmm14
	vpmulhw zmm5, zmm5, zmm13
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm5, zmm5, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r9+5056]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+5120]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+5184]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+5248]
	vpmulhw zmm2, zmm7, zmm14
	vpandq zmm2, zmm2, zmm15
	vpaddw zmm7, zmm7, zmm2
	vpermw zmm2, zmm11, zmm7
	vpermw zmm7, zmm12, zmm7
	vpandq zmm2, zmm2, zmm13
	vpandq zmm7, zmm7, zmm13
	vmovdqu32 ZMMWORD PTR [rdi], zmm2
	vmovdqu32 ZMMWORD PTR [rdi+64], zmm7
	vpmulhw zmm2, zmm3, zmm14
	vpandq zmm2, zmm2, zmm15
	vpaddw zmm3, zmm3, zmm2
	vpermw zmm2, zmm11, zmm3
	vpermw zmm3, zmm12, zmm3
	vpandq zmm2, zmm2, zmm13
	vpandq zmm3, zmm3, zmm13
	vmovdqu32 ZMMWORD PTR [rdi+128], zmm2
	vmovdqu32 ZMMWORD PTR [rdi+192], zmm3
	vpmulhw zmm2, zmm1, zmm14
	vpandq zmm2, zmm2, zmm15
	vpaddw zmm1, zmm1, zmm2
	vpermw zmm2, zmm11, zmm1
	vpermw zmm1, zmm12, zmm1
	vpandq zmm2, zmm2, zmm13
	vpandq zmm1, zmm1, zmm13
	vmovdqu32 ZMMWORD PTR [rdi+256], zmm2
	vmovdqu32 ZMMWORD PTR [rdi+320], zmm1
	vpmulhw zmm2, zmm8, zmm14
	vpandq zmm2, zmm2, zmm15
	vpaddw zmm8, zmm8, zmm2
	vpermw zmm2, zmm11, zmm8
	vpermw zmm8, zmm12, zmm8
	vpandq zmm2, zmm2, zmm13
	vpandq zmm8, zmm8, zmm13
	vmovdqu32 ZMMWORD PTR [rdi+384], zmm2
	vmovdqu32 ZMMWORD PTR [rdi+448], zmm8
	vpmulhw zmm2, zmm6, zmm14
	vpandq zmm2, zmm2, zmm15
	vpaddw zmm6, zmm6, zmm2
	vpermw zmm2, zmm11, zmm6
	vpermw zmm6, zmm12, zmm6
	vpandq zmm2, zmm2, zmm13
	vpandq zmm6, zmm6, zmm13
	vmovdqu32 ZMMWORD PTR [rdi+512], zmm2
	vmovdqu32 ZMMWORD PTR [rdi+576], zmm6
	vpmulhw zmm2, zmm0, zmm14
	vpandq zmm2, zmm2, zmm15
	vpaddw zmm0, zmm0, zmm2
	vpermw zmm2, zmm11, zmm0
	vpermw zmm0, zmm12, zmm0
	vpandq zmm2, zmm2, zmm13
	vpandq zmm0, zmm0, zmm13
	vmovdqu32 ZMMWORD PTR [rdi+640], zmm2
	vmovdqu32 ZMMWORD PTR [rdi+704], zmm0
	vpmulhw zmm2, zmm4, zmm14
	vpandq zmm2, zmm2, zmm15
	vpaddw zmm4, zmm4, zmm2
	vpermw zmm2, zmm11, zmm4
	vpermw zmm4, zmm12, zmm4
	vpandq zmm2, zmm2, zmm13
	vpandq zmm4, zmm4, zmm13
	vmovdqu32 ZMMWORD PTR [rdi+768], zmm2
	vmovdqu32 ZMMWORD PTR [rdi+832], zmm4
	vpmulhw zmm2, zmm5, zmm14
	vpandq zmm2, zmm2, zmm15
	vpaddw zmm5, zmm5, zmm2
	vpermw zmm2, zmm11, zmm5
	vpermw zmm5, zmm12, zmm5
	vpandq zmm2, zmm2, zmm13
	vpandq zmm5, zmm5, zmm13
	vmovdqu32 ZMMWORD PTR [rdi+896], zmm2
	vmovdqu32 ZMMWORD PTR [rdi+960], zmm5
	add rdi, 1024
	sub r10, 1
	jne 28b
	vzeroupper
	mov rdi, rbx
	add rdi, 12288
	mov rsi, r13
	add rsi, 2048
	mov eax, 3329
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	vpxor ymm14, ymm14, ymm14
	mov ecx, 16
29:
	vmovdqu ymm2, YMMWORD PTR [rsi]
	vpermq ymm2, ymm2, 216
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpunpcklwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpunpckhwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	add rdi, 64
	add rsi, 32
	sub rcx, 1
	jne 29b
	vzeroupper
	mov rdi, rbx
	add rdi, 12288
	mov esi, 11
	mov rdx, r15
	add rdx, 0
	mov ecx, 352
	mov r8, rdx
	mov eax, 1979217400
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	mov eax, 2359332
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	mov eax, 1321160383
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 536879104
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov eax, 134154239
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	mov eax, 134217729
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm14, YMMWORD PTR [rax+1440]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm7, YMMWORD PTR [rax+1472]
	mov ecx, 16
210:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rdi+32]
	vpackssdw ymm0, ymm0, ymm1
	vpermq ymm0, ymm0, 216
	vpmullw ymm1, ymm0, ymm8
	vpaddw ymm2, ymm0, ymm9
	vpsllw ymm0, ymm0, 3
	vpmulhw ymm0, ymm0, ymm10
	vpsubw ymm3, ymm1, ymm2
	vpandn ymm1, ymm1, ymm3
	vpsrlw ymm1, ymm1, 15
	vpsubw ymm0, ymm0, ymm1
	vpmulhrsw ymm0, ymm0, ymm11
	vpand ymm0, ymm0, ymm12
	vpmaddwd ymm0, ymm0, ymm13
	vpsllvd ymm0, ymm0, ymm14
	vpsrldq ymm1, ymm0, 8
	vpsrlvq ymm0, ymm0, ymm7
	vpsllq ymm1, ymm1, 34
	vpaddq ymm0, ymm0, ymm1
	vextracti128 xmm1, ymm0, 1
	vpslldq xmm2, xmm1, 11
	vpor xmm0, xmm0, xmm2
	vmovdqu XMMWORD PTR [r8], xmm0
	vpsrldq xmm1, xmm1, 5
	movq rax, xmm1
	mov DWORD PTR [r8+16], eax
	shr rax, 32
	mov WORD PTR [r8+20], ax
	add rdi, 64
	add r8, 22
	sub rcx, 1
	jne 210b
	vzeroupper
	mov rdi, rbx
	add rdi, 13312
	mov rsi, r13
	add rsi, 2560
	mov eax, 3329
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	vpxor ymm14, ymm14, ymm14
	mov ecx, 16
211:
	vmovdqu ymm2, YMMWORD PTR [rsi]
	vpermq ymm2, ymm2, 216
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpunpcklwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpunpckhwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	add rdi, 64
	add rsi, 32
	sub rcx, 1
	jne 211b
	vzeroupper
	mov rdi, rbx
	add rdi, 13312
	mov esi, 11
	mov rdx, r15
	add rdx, 352
	mov ecx, 352
	mov r8, rdx
	mov eax, 1979217400
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	mov eax, 2359332
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	mov eax, 1321160383
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 536879104
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov eax, 134154239
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	mov eax, 134217729
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm14, YMMWORD PTR [rax+1440]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm7, YMMWORD PTR [rax+1472]
	mov ecx, 16
212:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rdi+32]
	vpackssdw ymm0, ymm0, ymm1
	vpermq ymm0, ymm0, 216
	vpmullw ymm1, ymm0, ymm8
	vpaddw ymm2, ymm0, ymm9
	vpsllw ymm0, ymm0, 3
	vpmulhw ymm0, ymm0, ymm10
	vpsubw ymm3, ymm1, ymm2
	vpandn ymm1, ymm1, ymm3
	vpsrlw ymm1, ymm1, 15
	vpsubw ymm0, ymm0, ymm1
	vpmulhrsw ymm0, ymm0, ymm11
	vpand ymm0, ymm0, ymm12
	vpmaddwd ymm0, ymm0, ymm13
	vpsllvd ymm0, ymm0, ymm14
	vpsrldq ymm1, ymm0, 8
	vpsrlvq ymm0, ymm0, ymm7
	vpsllq ymm1, ymm1, 34
	vpaddq ymm0, ymm0, ymm1
	vextracti128 xmm1, ymm0, 1
	vpslldq xmm2, xmm1, 11
	vpor xmm0, xmm0, xmm2
	vmovdqu XMMWORD PTR [r8], xmm0
	vpsrldq xmm1, xmm1, 5
	movq rax, xmm1
	mov DWORD PTR [r8+16], eax
	shr rax, 32
	mov WORD PTR [r8+20], ax
	add rdi, 64
	add r8, 22
	sub rcx, 1
	jne 212b
	vzeroupper
	mov rdi, rbx
	add rdi, 14336
	mov rsi, r13
	add rsi, 3072
	mov eax, 3329
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	vpxor ymm14, ymm14, ymm14
	mov ecx, 16
213:
	vmovdqu ymm2, YMMWORD PTR [rsi]
	vpermq ymm2, ymm2, 216
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpunpcklwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpunpckhwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	add rdi, 64
	add rsi, 32
	sub rcx, 1
	jne 213b
	vzeroupper
	mov rdi, rbx
	add rdi, 14336
	mov esi, 11
	mov rdx, r15
	add rdx, 704
	mov ecx, 352
	mov r8, rdx
	mov eax, 1979217400
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	mov eax, 2359332
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	mov eax, 1321160383
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 536879104
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov eax, 134154239
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	mov eax, 134217729
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm14, YMMWORD PTR [rax+1440]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm7, YMMWORD PTR [rax+1472]
	mov ecx, 16
214:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rdi+32]
	vpackssdw ymm0, ymm0, ymm1
	vpermq ymm0, ymm0, 216
	vpmullw ymm1, ymm0, ymm8
	vpaddw ymm2, ymm0, ymm9
	vpsllw ymm0, ymm0, 3
	vpmulhw ymm0, ymm0, ymm10
	vpsubw ymm3, ymm1, ymm2
	vpandn ymm1, ymm1, ymm3
	vpsrlw ymm1, ymm1, 15
	vpsubw ymm0, ymm0, ymm1
	vpmulhrsw ymm0, ymm0, ymm11
	vpand ymm0, ymm0, ymm12
	vpmaddwd ymm0, ymm0, ymm13
	vpsllvd ymm0, ymm0, ymm14
	vpsrldq ymm1, ymm0, 8
	vpsrlvq ymm0, ymm0, ymm7
	vpsllq ymm1, ymm1, 34
	vpaddq ymm0, ymm0, ymm1
	vextracti128 xmm1, ymm0, 1
	vpslldq xmm2, xmm1, 11
	vpor xmm0, xmm0, xmm2
	vmovdqu XMMWORD PTR [r8], xmm0
	vpsrldq xmm1, xmm1, 5
	movq rax, xmm1
	mov DWORD PTR [r8+16], eax
	shr rax, 32
	mov WORD PTR [r8+20], ax
	add rdi, 64
	add r8, 22
	sub rcx, 1
	jne 214b
	vzeroupper
	mov rdi, rbx
	add rdi, 15360
	mov rsi, r13
	add rsi, 3584
	mov eax, 3329
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	vpxor ymm14, ymm14, ymm14
	mov ecx, 16
215:
	vmovdqu ymm2, YMMWORD PTR [rsi]
	vpermq ymm2, ymm2, 216
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpunpcklwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpunpckhwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	add rdi, 64
	add rsi, 32
	sub rcx, 1
	jne 215b
	vzeroupper
	mov rdi, rbx
	add rdi, 15360
	mov esi, 11
	mov rdx, r15
	add rdx, 1056
	mov ecx, 352
	mov r8, rdx
	mov eax, 1979217400
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	mov eax, 2359332
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	mov eax, 1321160383
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 536879104
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov eax, 134154239
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	mov eax, 134217729
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm14, YMMWORD PTR [rax+1440]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm7, YMMWORD PTR [rax+1472]
	mov ecx, 16
216:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rdi+32]
	vpackssdw ymm0, ymm0, ymm1
	vpermq ymm0, ymm0, 216
	vpmullw ymm1, ymm0, ymm8
	vpaddw ymm2, ymm0, ymm9
	vpsllw ymm0, ymm0, 3
	vpmulhw ymm0, ymm0, ymm10
	vpsubw ymm3, ymm1, ymm2
	vpandn ymm1, ymm1, ymm3
	vpsrlw ymm1, ymm1, 15
	vpsubw ymm0, ymm0, ymm1
	vpmulhrsw ymm0, ymm0, ymm11
	vpand ymm0, ymm0, ymm12
	vpmaddwd ymm0, ymm0, ymm13
	vpsllvd ymm0, ymm0, ymm14
	vpsrldq ymm1, ymm0, 8
	vpsrlvq ymm0, ymm0, ymm7
	vpsllq ymm1, ymm1, 34
	vpaddq ymm0, ymm0, ymm1
	vextracti128 xmm1, ymm0, 1
	vpslldq xmm2, xmm1, 11
	vpor xmm0, xmm0, xmm2
	vmovdqu XMMWORD PTR [r8], xmm0
	vpsrldq xmm1, xmm1, 5
	movq rax, xmm1
	mov DWORD PTR [r8+16], eax
	shr rax, 32
	mov WORD PTR [r8+20], ax
	add rdi, 64
	add r8, 22
	sub rcx, 1
	jne 216b
	vzeroupper
	mov rdi, rbx
	add rdi, 16384
	mov rsi, r13
	add rsi, 4096
	mov eax, 3329
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	vpxor ymm14, ymm14, ymm14
	mov ecx, 16
217:
	vmovdqu ymm2, YMMWORD PTR [rsi]
	vpermq ymm2, ymm2, 216
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpunpcklwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+32]
	vpunpckhwd ymm1, ymm2, ymm14
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	add rdi, 64
	add rsi, 32
	sub rcx, 1
	jne 217b
	vzeroupper
	mov rdi, r14
	add rdi, 0
	mov esi, 32
	mov edx, 1
	mov rcx, rbx
	add rcx, 17408
	mov edx, edx
	mov rsi, rcx
	cmp edx, 1
	je 218f
	cmp edx, 4
	je 220f
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+832]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+864]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+896]
	mov eax, 1023
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 512
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov ecx, 31
222:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm8
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpslld ymm1, ymm0, 8
	vpaddd ymm1, ymm1, ymm0
	vpslld ymm2, ymm0, 12
	vpslld ymm3, ymm0, 10
	vpsubd ymm2, ymm2, ymm3
	vpaddd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm11
	vpsrld ymm1, ymm1, 10
	vmovdqu YMMWORD PTR [rsi], ymm1
	add rdi, 10
	add rsi, 32
	sub rcx, 1
	jne 222b
	sub rdi, 6
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm0, ymm0, ymm12
	vpsrlvd ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm10
	vpslld ymm1, ymm0, 8
	vpaddd ymm1, ymm1, ymm0
	vpslld ymm2, ymm0, 12
	vpslld ymm3, ymm0, 10
	vpsubd ymm2, ymm2, ymm3
	vpaddd ymm1, ymm1, ymm2
	vpaddd ymm1, ymm1, ymm11
	vpsrld ymm1, ymm1, 10
	vmovdqu YMMWORD PTR [rsi], ymm1
	vzeroupper
	jmp 221f
220:
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+928]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+960]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm10, YMMWORD PTR [rax+992]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm11, YMMWORD PTR [rax+1024]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+640]
	mov eax, 15
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	mov eax, 8
	vmovq xmm14, rax
	vpbroadcastd ymm14, xmm14
	mov ecx, 8
223:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi+32], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi+64], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm13
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm14
	vpsrld ymm2, ymm2, 4
	vmovdqu YMMWORD PTR [rsi+96], ymm2
	add rdi, 16
	add rsi, 128
	sub rcx, 1
	jne 223b
	vzeroupper
221:
	jmp 219f
218:
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm8, YMMWORD PTR [rax+1056]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+1088]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm10, YMMWORD PTR [rax+1120]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm11, YMMWORD PTR [rax+1152]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm12, YMMWORD PTR [rax+704]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm13, YMMWORD PTR [rax+736]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm14, YMMWORD PTR [rax+768]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm15, YMMWORD PTR [rax+800]
	mov eax, 1
	vmovq xmm6, rax
	vpbroadcastd ymm6, xmm6
	mov ecx, 2
224:
	vbroadcasti128 ymm0, XMMWORD PTR [rdi]
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi], ymm2
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+32], ymm2
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+64], ymm2
	vpshufb ymm1, ymm0, ymm8
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+96], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+128], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+160], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+192], ymm2
	vpshufb ymm1, ymm0, ymm9
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+224], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+256], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+288], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+320], ymm2
	vpshufb ymm1, ymm0, ymm10
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+352], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm12
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+384], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm13
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+416], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm14
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+448], ymm2
	vpshufb ymm1, ymm0, ymm11
	vpsrlvd ymm1, ymm1, ymm15
	vpand ymm1, ymm1, ymm6
	vpslld ymm2, ymm1, 8
	vpaddd ymm2, ymm2, ymm1
	vpslld ymm3, ymm1, 12
	vpslld ymm4, ymm1, 10
	vpsubd ymm3, ymm3, ymm4
	vpaddd ymm2, ymm2, ymm3
	vpaddd ymm2, ymm2, ymm6
	vpsrld ymm2, ymm2, 1
	vmovdqu YMMWORD PTR [rsi+480], ymm2
	add rdi, 16
	add rsi, 512
	sub rcx, 1
	jne 224b
	vzeroupper
219:
	mov rdi, rbx
	add rdi, 16384
	mov rsi, rbx
	add rsi, 17408
	mov eax, 3329
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	mov ecx, 32
225:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rsi]
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm15
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 225b
	vzeroupper
	mov rdi, rbx
	add rdi, 16384
	mov esi, 5
	mov rdx, r15
	add rdx, 1408
	mov ecx, 160
	mov r8, rdx
	mov eax, 1321160383
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 67109888
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov eax, 2031647
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	mov eax, 2097153
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	mov eax, 67108865
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm14, YMMWORD PTR [rax+1344]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm7, YMMWORD PTR [rax+1504]
	lea rax, {VG_MLKEM_YCONSTS}
	vmovdqu ymm9, YMMWORD PTR [rax+1536]
	mov ecx, 8
226:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rdi+32]
	vpackssdw ymm0, ymm0, ymm1
	vpermq ymm0, ymm0, 216
	vpmulhw ymm0, ymm0, ymm10
	vpmulhrsw ymm0, ymm0, ymm11
	vpand ymm0, ymm0, ymm12
	vpmaddwd ymm0, ymm0, ymm13
	vmovdqa ymm4, ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+64]
	vmovdqu ymm1, YMMWORD PTR [rdi+96]
	vpackssdw ymm0, ymm0, ymm1
	vpermq ymm0, ymm0, 216
	vpmulhw ymm0, ymm0, ymm10
	vpmulhrsw ymm0, ymm0, ymm11
	vpand ymm0, ymm0, ymm12
	vpmaddwd ymm0, ymm0, ymm13
	vpackssdw ymm0, ymm4, ymm0
	vpmaddwd ymm0, ymm0, ymm8
	vpsllvd ymm0, ymm0, ymm14
	vpsrlq ymm0, ymm0, 12
	vextracti128 xmm1, ymm0, 1
	vpshufb xmm0, xmm0, xmm7
	vpshufb xmm2, xmm1, xmm9
	vpor xmm0, xmm0, xmm2
	vmovdqu XMMWORD PTR [r8], xmm0
	vpsrldq xmm1, xmm1, 9
	movq rax, xmm1
	mov DWORD PTR [r8+16], eax
	add rdi, 128
	add r8, 20
	sub rcx, 1
	jne 226b
	vzeroupper
	mov r15, QWORD PTR [rbx+19496]
	mov r14, QWORD PTR [rbx+19488]
	mov r13, QWORD PTR [rbx+19480]
	mov r12, QWORD PTR [rbx+19472]
	mov rbp, QWORD PTR [rbx+19464]
	mov rbx, QWORD PTR [rbx+19456]
	ret
	.p2align 6
