// The functions of `src/internal/vg_mlkem1024_kpke_keygen.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_kpke_keygen:
	mov rax, rdi
	mov rdi, rsi
	mov rsi, r8
	mov r8, rdx
	mov rdx, rax
	mov r11, rsi
	lea r9, {VG_MLKEM_ZETAS_AVX2}
	vmovdqu ymm15, YMMWORD PTR [r9]
	vmovdqu ymm10, YMMWORD PTR [r9+32]
	vmovdqu ymm11, YMMWORD PTR [r9+96]
	vmovdqu ymm12, YMMWORD PTR [r9+128]
	mov r10d, 4
20:
	vmovdqu ymm13, YMMWORD PTR [r9+352]
	vmovdqu ymm14, YMMWORD PTR [r9+384]
	mov eax, 0
21:
	vmovdqu ymm0, YMMWORD PTR [rcx+rax*1]
	vmovdqu ymm1, YMMWORD PTR [rcx+rax*1+256]
	vpmullw ymm2, ymm1, ymm14
	vpmulhw ymm1, ymm1, ymm13
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [r11+rax*1], ymm0
	vmovdqu YMMWORD PTR [r11+rax*1+256], ymm3
	add rax, 32
	cmp rax, 256
	jne 21b
	mov eax, 0
22:
	vmovdqu ymm0, YMMWORD PTR [r11]
	vmovdqu ymm1, YMMWORD PTR [r11+32]
	vmovdqu ymm2, YMMWORD PTR [r11+64]
	vmovdqu ymm3, YMMWORD PTR [r11+96]
	vmovdqu ymm4, YMMWORD PTR [r11+128]
	vmovdqu ymm5, YMMWORD PTR [r11+160]
	vmovdqu ymm6, YMMWORD PTR [r11+192]
	vmovdqu ymm7, YMMWORD PTR [r11+224]
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+416]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+448]
	vpmullw ymm8, ymm4, ymm14
	vpmulhw ymm4, ymm4, ymm13
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm4, ymm5, ymm14
	vpmulhw ymm5, ymm5, ymm13
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm5, ymm5, ymm4
	vpsubw ymm4, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm5, ymm6, ymm14
	vpmulhw ymm6, ymm6, ymm13
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm6, ymm6, ymm5
	vpsubw ymm5, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm6, ymm7, ymm14
	vpmulhw ymm7, ymm7, ymm13
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm7, ymm7, ymm6
	vpsubw ymm6, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+480]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+512]
	vpmullw ymm7, ymm2, ymm14
	vpmulhw ymm2, ymm2, ymm13
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm2, ymm2, ymm7
	vpsubw ymm7, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm2, ymm3, ymm14
	vpmulhw ymm3, ymm3, ymm13
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm3, ymm3, ymm2
	vpsubw ymm2, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+544]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+576]
	vpmullw ymm3, ymm5, ymm14
	vpmulhw ymm5, ymm5, ymm13
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm5, ymm5, ymm3
	vpsubw ymm3, ymm8, ymm5
	vpaddw ymm8, ymm8, ymm5
	vpmullw ymm5, ymm6, ymm14
	vpmulhw ymm6, ymm6, ymm13
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm6, ymm6, ymm5
	vpsubw ymm5, ymm4, ymm6
	vpaddw ymm4, ymm4, ymm6
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+608]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+640]
	vpmullw ymm6, ymm1, ymm14
	vpmulhw ymm1, ymm1, ymm13
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm1, ymm1, ymm6
	vpsubw ymm6, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+672]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+704]
	vpmullw ymm1, ymm2, ymm14
	vpmulhw ymm2, ymm2, ymm13
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm2, ymm2, ymm1
	vpsubw ymm1, ymm7, ymm2
	vpaddw ymm7, ymm7, ymm2
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+736]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+768]
	vpmullw ymm2, ymm4, ymm14
	vpmulhw ymm4, ymm4, ymm13
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm8, ymm4
	vpaddw ymm8, ymm8, ymm4
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+800]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+832]
	vpmullw ymm4, ymm5, ymm14
	vpmulhw ymm5, ymm5, ymm13
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm5, ymm5, ymm4
	vpsubw ymm4, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm5, ymm0, ymm6, 32
	vperm2i128 ymm6, ymm0, ymm6, 49
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+864]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+896]
	vpmullw ymm0, ymm6, ymm14
	vpmulhw ymm6, ymm6, ymm13
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm6, ymm6, ymm0
	vpsubw ymm0, ymm5, ymm6
	vpaddw ymm5, ymm5, ymm6
	vperm2i128 ymm6, ymm7, ymm1, 32
	vperm2i128 ymm1, ymm7, ymm1, 49
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+928]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+960]
	vpmullw ymm7, ymm1, ymm14
	vpmulhw ymm1, ymm1, ymm13
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm1, ymm1, ymm7
	vpsubw ymm7, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vperm2i128 ymm1, ymm8, ymm2, 32
	vperm2i128 ymm2, ymm8, ymm2, 49
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+992]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1024]
	vpmullw ymm8, ymm2, ymm14
	vpmulhw ymm2, ymm2, ymm13
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpsubw ymm8, ymm1, ymm2
	vpaddw ymm1, ymm1, ymm2
	vperm2i128 ymm2, ymm3, ymm4, 32
	vperm2i128 ymm4, ymm3, ymm4, 49
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1056]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1088]
	vpmullw ymm3, ymm4, ymm14
	vpmulhw ymm4, ymm4, ymm13
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm4, ymm4, ymm3
	vpsubw ymm3, ymm2, ymm4
	vpaddw ymm2, ymm2, ymm4
	vpunpcklqdq ymm4, ymm5, ymm0
	vpunpckhqdq ymm0, ymm5, ymm0
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1120]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1152]
	vpmullw ymm5, ymm0, ymm14
	vpmulhw ymm0, ymm0, ymm13
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm0, ymm0, ymm5
	vpsubw ymm5, ymm4, ymm0
	vpaddw ymm4, ymm4, ymm0
	vpunpcklqdq ymm0, ymm6, ymm7
	vpunpckhqdq ymm7, ymm6, ymm7
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1184]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1216]
	vpmullw ymm6, ymm7, ymm14
	vpmulhw ymm7, ymm7, ymm13
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm7, ymm7, ymm6
	vpsubw ymm6, ymm0, ymm7
	vpaddw ymm0, ymm0, ymm7
	vpunpcklqdq ymm7, ymm1, ymm8
	vpunpckhqdq ymm8, ymm1, ymm8
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1248]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1280]
	vpmullw ymm1, ymm8, ymm14
	vpmulhw ymm8, ymm8, ymm13
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm8, ymm8, ymm1
	vpsubw ymm1, ymm7, ymm8
	vpaddw ymm7, ymm7, ymm8
	vpunpcklqdq ymm8, ymm2, ymm3
	vpunpckhqdq ymm3, ymm2, ymm3
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1312]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1344]
	vpmullw ymm2, ymm3, ymm14
	vpmulhw ymm3, ymm3, ymm13
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm3, ymm3, ymm2
	vpsubw ymm2, ymm8, ymm3
	vpaddw ymm8, ymm8, ymm3
	vpsllq ymm3, ymm5, 32
	vpblendd ymm3, ymm4, ymm3, 170
	vpsrlq ymm4, ymm4, 32
	vpblendd ymm5, ymm4, ymm5, 170
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1376]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1408]
	vpmullw ymm4, ymm5, ymm14
	vpmulhw ymm5, ymm5, ymm13
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm5, ymm5, ymm4
	vpsubw ymm4, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vpsllq ymm5, ymm6, 32
	vpblendd ymm5, ymm0, ymm5, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm6, ymm0, ymm6, 170
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1440]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1472]
	vpmullw ymm0, ymm6, ymm14
	vpmulhw ymm6, ymm6, ymm13
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm6, ymm6, ymm0
	vpsubw ymm0, ymm5, ymm6
	vpaddw ymm5, ymm5, ymm6
	vpsllq ymm6, ymm1, 32
	vpblendd ymm6, ymm7, ymm6, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm1, ymm7, ymm1, 170
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1504]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1536]
	vpmullw ymm7, ymm1, ymm14
	vpmulhw ymm1, ymm1, ymm13
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm1, ymm1, ymm7
	vpsubw ymm7, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpsllq ymm1, ymm2, 32
	vpblendd ymm1, ymm8, ymm1, 170
	vpsrlq ymm8, ymm8, 32
	vpblendd ymm2, ymm8, ymm2, 170
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1568]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1600]
	vpmullw ymm8, ymm2, ymm14
	vpmulhw ymm2, ymm2, ymm13
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpsubw ymm8, ymm1, ymm2
	vpaddw ymm1, ymm1, ymm2
	vpunpckldq ymm2, ymm3, ymm4
	vpunpckhdq ymm4, ymm3, ymm4
	vperm2i128 ymm3, ymm2, ymm4, 32
	vperm2i128 ymm4, ymm2, ymm4, 49
	vpunpckldq ymm2, ymm5, ymm0
	vpunpckhdq ymm0, ymm5, ymm0
	vperm2i128 ymm5, ymm2, ymm0, 32
	vperm2i128 ymm0, ymm2, ymm0, 49
	vpunpckldq ymm2, ymm6, ymm7
	vpunpckhdq ymm7, ymm6, ymm7
	vperm2i128 ymm6, ymm2, ymm7, 32
	vperm2i128 ymm7, ymm2, ymm7, 49
	vpunpckldq ymm2, ymm1, ymm8
	vpunpckhdq ymm8, ymm1, ymm8
	vperm2i128 ymm1, ymm2, ymm8, 32
	vperm2i128 ymm8, ymm2, ymm8, 49
	vmovdqa ymm9, ymm3
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1632]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1664]
	vpmullw ymm2, ymm9, ymm14
	vpmulhw ymm9, ymm9, ymm13
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm9, ymm9, ymm2
	vmovdqu YMMWORD PTR [r11], ymm9
	vpmullw ymm2, ymm3, ymm12
	vpmulhw ymm3, ymm3, ymm11
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm3, ymm3, ymm2
	vpshufb ymm3, ymm3, ymm10
	vmovdqu YMMWORD PTR [r11+512], ymm3
	vmovdqa ymm9, ymm4
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1696]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1728]
	vpmullw ymm2, ymm9, ymm14
	vpmulhw ymm9, ymm9, ymm13
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm9, ymm9, ymm2
	vmovdqu YMMWORD PTR [r11+32], ymm9
	vpmullw ymm2, ymm4, ymm12
	vpmulhw ymm4, ymm4, ymm11
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpshufb ymm4, ymm4, ymm10
	vmovdqu YMMWORD PTR [r11+544], ymm4
	vmovdqa ymm9, ymm5
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1760]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1792]
	vpmullw ymm2, ymm9, ymm14
	vpmulhw ymm9, ymm9, ymm13
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm9, ymm9, ymm2
	vmovdqu YMMWORD PTR [r11+64], ymm9
	vpmullw ymm2, ymm5, ymm12
	vpmulhw ymm5, ymm5, ymm11
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm5, ymm5, ymm2
	vpshufb ymm5, ymm5, ymm10
	vmovdqu YMMWORD PTR [r11+576], ymm5
	vmovdqa ymm9, ymm0
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1824]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1856]
	vpmullw ymm2, ymm9, ymm14
	vpmulhw ymm9, ymm9, ymm13
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm9, ymm9, ymm2
	vmovdqu YMMWORD PTR [r11+96], ymm9
	vpmullw ymm2, ymm0, ymm12
	vpmulhw ymm0, ymm0, ymm11
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm0, ymm0, ymm2
	vpshufb ymm0, ymm0, ymm10
	vmovdqu YMMWORD PTR [r11+608], ymm0
	vmovdqa ymm9, ymm6
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1888]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1920]
	vpmullw ymm2, ymm9, ymm14
	vpmulhw ymm9, ymm9, ymm13
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm9, ymm9, ymm2
	vmovdqu YMMWORD PTR [r11+128], ymm9
	vpmullw ymm2, ymm6, ymm12
	vpmulhw ymm6, ymm6, ymm11
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm6, ymm6, ymm2
	vpshufb ymm6, ymm6, ymm10
	vmovdqu YMMWORD PTR [r11+640], ymm6
	vmovdqa ymm9, ymm7
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1952]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1984]
	vpmullw ymm2, ymm9, ymm14
	vpmulhw ymm9, ymm9, ymm13
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm9, ymm9, ymm2
	vmovdqu YMMWORD PTR [r11+160], ymm9
	vpmullw ymm2, ymm7, ymm12
	vpmulhw ymm7, ymm7, ymm11
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm7, ymm7, ymm2
	vpshufb ymm7, ymm7, ymm10
	vmovdqu YMMWORD PTR [r11+672], ymm7
	vmovdqa ymm9, ymm1
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+2016]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+2048]
	vpmullw ymm2, ymm9, ymm14
	vpmulhw ymm9, ymm9, ymm13
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm9, ymm9, ymm2
	vmovdqu YMMWORD PTR [r11+192], ymm9
	vpmullw ymm2, ymm1, ymm12
	vpmulhw ymm1, ymm1, ymm11
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpshufb ymm1, ymm1, ymm10
	vmovdqu YMMWORD PTR [r11+704], ymm1
	vmovdqa ymm9, ymm8
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+2080]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+2112]
	vpmullw ymm2, ymm9, ymm14
	vpmulhw ymm9, ymm9, ymm13
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm9, ymm9, ymm2
	vmovdqu YMMWORD PTR [r11+224], ymm9
	vpmullw ymm2, ymm8, ymm12
	vpmulhw ymm8, ymm8, ymm11
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm8, ymm8, ymm2
	vpshufb ymm8, ymm8, ymm10
	vmovdqu YMMWORD PTR [r11+736], ymm8
	add r11, 256
	add rax, 1728
	cmp rax, 3456
	jne 22b
	add rcx, 512
	add r11, 512
	sub r10, 1
	jne 20b
	mov r10d, 4
23:
	vmovdqu ymm13, YMMWORD PTR [r9+352]
	vmovdqu ymm14, YMMWORD PTR [r9+384]
	mov eax, 0
24:
	vmovdqu ymm0, YMMWORD PTR [rcx+rax*1]
	vmovdqu ymm1, YMMWORD PTR [rcx+rax*1+256]
	vpmullw ymm2, ymm1, ymm14
	vpmulhw ymm1, ymm1, ymm13
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [r11+rax*1], ymm0
	vmovdqu YMMWORD PTR [r11+rax*1+256], ymm3
	add rax, 32
	cmp rax, 256
	jne 24b
	mov eax, 0
25:
	vmovdqu ymm0, YMMWORD PTR [r11]
	vmovdqu ymm1, YMMWORD PTR [r11+32]
	vmovdqu ymm2, YMMWORD PTR [r11+64]
	vmovdqu ymm3, YMMWORD PTR [r11+96]
	vmovdqu ymm4, YMMWORD PTR [r11+128]
	vmovdqu ymm5, YMMWORD PTR [r11+160]
	vmovdqu ymm6, YMMWORD PTR [r11+192]
	vmovdqu ymm7, YMMWORD PTR [r11+224]
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+416]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+448]
	vpmullw ymm8, ymm4, ymm14
	vpmulhw ymm4, ymm4, ymm13
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm4, ymm5, ymm14
	vpmulhw ymm5, ymm5, ymm13
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm5, ymm5, ymm4
	vpsubw ymm4, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm5, ymm6, ymm14
	vpmulhw ymm6, ymm6, ymm13
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm6, ymm6, ymm5
	vpsubw ymm5, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm6, ymm7, ymm14
	vpmulhw ymm7, ymm7, ymm13
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm7, ymm7, ymm6
	vpsubw ymm6, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+480]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+512]
	vpmullw ymm7, ymm2, ymm14
	vpmulhw ymm2, ymm2, ymm13
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm2, ymm2, ymm7
	vpsubw ymm7, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm2, ymm3, ymm14
	vpmulhw ymm3, ymm3, ymm13
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm3, ymm3, ymm2
	vpsubw ymm2, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+544]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+576]
	vpmullw ymm3, ymm5, ymm14
	vpmulhw ymm5, ymm5, ymm13
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm5, ymm5, ymm3
	vpsubw ymm3, ymm8, ymm5
	vpaddw ymm8, ymm8, ymm5
	vpmullw ymm5, ymm6, ymm14
	vpmulhw ymm6, ymm6, ymm13
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm6, ymm6, ymm5
	vpsubw ymm5, ymm4, ymm6
	vpaddw ymm4, ymm4, ymm6
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+608]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+640]
	vpmullw ymm6, ymm1, ymm14
	vpmulhw ymm1, ymm1, ymm13
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm1, ymm1, ymm6
	vpsubw ymm6, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+672]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+704]
	vpmullw ymm1, ymm2, ymm14
	vpmulhw ymm2, ymm2, ymm13
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm2, ymm2, ymm1
	vpsubw ymm1, ymm7, ymm2
	vpaddw ymm7, ymm7, ymm2
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+736]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+768]
	vpmullw ymm2, ymm4, ymm14
	vpmulhw ymm4, ymm4, ymm13
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm8, ymm4
	vpaddw ymm8, ymm8, ymm4
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+800]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+832]
	vpmullw ymm4, ymm5, ymm14
	vpmulhw ymm5, ymm5, ymm13
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm5, ymm5, ymm4
	vpsubw ymm4, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm5, ymm0, ymm6, 32
	vperm2i128 ymm6, ymm0, ymm6, 49
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+864]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+896]
	vpmullw ymm0, ymm6, ymm14
	vpmulhw ymm6, ymm6, ymm13
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm6, ymm6, ymm0
	vpsubw ymm0, ymm5, ymm6
	vpaddw ymm5, ymm5, ymm6
	vperm2i128 ymm6, ymm7, ymm1, 32
	vperm2i128 ymm1, ymm7, ymm1, 49
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+928]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+960]
	vpmullw ymm7, ymm1, ymm14
	vpmulhw ymm1, ymm1, ymm13
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm1, ymm1, ymm7
	vpsubw ymm7, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vperm2i128 ymm1, ymm8, ymm2, 32
	vperm2i128 ymm2, ymm8, ymm2, 49
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+992]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1024]
	vpmullw ymm8, ymm2, ymm14
	vpmulhw ymm2, ymm2, ymm13
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpsubw ymm8, ymm1, ymm2
	vpaddw ymm1, ymm1, ymm2
	vperm2i128 ymm2, ymm3, ymm4, 32
	vperm2i128 ymm4, ymm3, ymm4, 49
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1056]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1088]
	vpmullw ymm3, ymm4, ymm14
	vpmulhw ymm4, ymm4, ymm13
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm4, ymm4, ymm3
	vpsubw ymm3, ymm2, ymm4
	vpaddw ymm2, ymm2, ymm4
	vpunpcklqdq ymm4, ymm5, ymm0
	vpunpckhqdq ymm0, ymm5, ymm0
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1120]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1152]
	vpmullw ymm5, ymm0, ymm14
	vpmulhw ymm0, ymm0, ymm13
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm0, ymm0, ymm5
	vpsubw ymm5, ymm4, ymm0
	vpaddw ymm4, ymm4, ymm0
	vpunpcklqdq ymm0, ymm6, ymm7
	vpunpckhqdq ymm7, ymm6, ymm7
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1184]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1216]
	vpmullw ymm6, ymm7, ymm14
	vpmulhw ymm7, ymm7, ymm13
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm7, ymm7, ymm6
	vpsubw ymm6, ymm0, ymm7
	vpaddw ymm0, ymm0, ymm7
	vpunpcklqdq ymm7, ymm1, ymm8
	vpunpckhqdq ymm8, ymm1, ymm8
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1248]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1280]
	vpmullw ymm1, ymm8, ymm14
	vpmulhw ymm8, ymm8, ymm13
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm8, ymm8, ymm1
	vpsubw ymm1, ymm7, ymm8
	vpaddw ymm7, ymm7, ymm8
	vpunpcklqdq ymm8, ymm2, ymm3
	vpunpckhqdq ymm3, ymm2, ymm3
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1312]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1344]
	vpmullw ymm2, ymm3, ymm14
	vpmulhw ymm3, ymm3, ymm13
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm3, ymm3, ymm2
	vpsubw ymm2, ymm8, ymm3
	vpaddw ymm8, ymm8, ymm3
	vpsllq ymm3, ymm5, 32
	vpblendd ymm3, ymm4, ymm3, 170
	vpsrlq ymm4, ymm4, 32
	vpblendd ymm5, ymm4, ymm5, 170
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1376]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1408]
	vpmullw ymm4, ymm5, ymm14
	vpmulhw ymm5, ymm5, ymm13
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm5, ymm5, ymm4
	vpsubw ymm4, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vpsllq ymm5, ymm6, 32
	vpblendd ymm5, ymm0, ymm5, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm6, ymm0, ymm6, 170
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1440]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1472]
	vpmullw ymm0, ymm6, ymm14
	vpmulhw ymm6, ymm6, ymm13
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm6, ymm6, ymm0
	vpsubw ymm0, ymm5, ymm6
	vpaddw ymm5, ymm5, ymm6
	vpsllq ymm6, ymm1, 32
	vpblendd ymm6, ymm7, ymm6, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm1, ymm7, ymm1, 170
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1504]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1536]
	vpmullw ymm7, ymm1, ymm14
	vpmulhw ymm1, ymm1, ymm13
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm1, ymm1, ymm7
	vpsubw ymm7, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpsllq ymm1, ymm2, 32
	vpblendd ymm1, ymm8, ymm1, 170
	vpsrlq ymm8, ymm8, 32
	vpblendd ymm2, ymm8, ymm2, 170
	vmovdqu ymm13, YMMWORD PTR [r9+rax*1+1568]
	vmovdqu ymm14, YMMWORD PTR [r9+rax*1+1600]
	vpmullw ymm8, ymm2, ymm14
	vpmulhw ymm2, ymm2, ymm13
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpsubw ymm8, ymm1, ymm2
	vpaddw ymm1, ymm1, ymm2
	vpunpckldq ymm2, ymm3, ymm4
	vpunpckhdq ymm4, ymm3, ymm4
	vperm2i128 ymm3, ymm2, ymm4, 32
	vperm2i128 ymm4, ymm2, ymm4, 49
	vpunpckldq ymm2, ymm5, ymm0
	vpunpckhdq ymm0, ymm5, ymm0
	vperm2i128 ymm5, ymm2, ymm0, 32
	vperm2i128 ymm0, ymm2, ymm0, 49
	vpunpckldq ymm2, ymm6, ymm7
	vpunpckhdq ymm7, ymm6, ymm7
	vperm2i128 ymm6, ymm2, ymm7, 32
	vperm2i128 ymm7, ymm2, ymm7, 49
	vpunpckldq ymm2, ymm1, ymm8
	vpunpckhdq ymm8, ymm1, ymm8
	vperm2i128 ymm1, ymm2, ymm8, 32
	vperm2i128 ymm8, ymm2, ymm8, 49
	vmovdqu YMMWORD PTR [r11], ymm3
	vmovdqu YMMWORD PTR [r11+32], ymm4
	vmovdqu YMMWORD PTR [r11+64], ymm5
	vmovdqu YMMWORD PTR [r11+96], ymm0
	vmovdqu YMMWORD PTR [r11+128], ymm6
	vmovdqu YMMWORD PTR [r11+160], ymm7
	vmovdqu YMMWORD PTR [r11+192], ymm1
	vmovdqu YMMWORD PTR [r11+224], ymm8
	add r11, 256
	add rax, 1728
	cmp rax, 3456
	jne 25b
	add rcx, 512
	add r11, 512
	sub r10, 1
	jne 23b
	vmovdqu ymm12, YMMWORD PTR [r9+8096]
	vmovdqu ymm11, YMMWORD PTR [r9+6304]
	vmovdqu ymm10, YMMWORD PTR [r9+8032]
	vmovdqu ymm9, YMMWORD PTR [r9+8064]
	vmovdqu ymm8, YMMWORD PTR [r9+32]
	mov r10d, 4
26:
	mov ecx, 16
27:
	vmovdqu ymm0, YMMWORD PTR [rsi+512]
	vpshufb ymm0, ymm0, ymm8
	vpmullw ymm1, ymm0, ymm11
	vpmulhw ymm0, ymm0, ymm12
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm0, ymm0, ymm1
	vpsraw ymm1, ymm0, 15
	vpand ymm1, ymm1, ymm15
	vpaddw ymm0, ymm0, ymm1
	vpmaddwd ymm0, ymm0, ymm10
	vpshufb ymm0, ymm0, ymm9
	vextracti128 xmm1, ymm0, 1
	vpsrldq xmm2, xmm0, 8
	vpslldq xmm1, xmm1, 4
	vpor xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [rdi], xmm0
	vmovdqu XMMWORD PTR [rdi+8], xmm1
	add rdi, 24
	add rsi, 32
	sub rcx, 1
	jne 27b
	add rsi, 512
	sub r10, 1
	jne 26b
	mov r11, rdx
	mov rdx, rsi
	mov rax, rsi
	sub rax, 4096
	mov rsi, r8
	mov r8, rax
	vmovdqu ymm13, YMMWORD PTR [r9+6304]
	vmovdqu ymm14, YMMWORD PTR [r9+6336]
	vmovdqu ymm12, YMMWORD PTR [r9+160]
	vmovdqu ymm11, YMMWORD PTR [r9+192]
	vmovdqu ymm10, YMMWORD PTR [r9+8032]
	vmovdqu ymm9, YMMWORD PTR [r9+8064]
	mov r10d, 4
28:
	mov eax, 0
29:
	vmovdqu ymm0, YMMWORD PTR [rsi+rax*1]
	vpmaddwd ymm3, ymm0, YMMWORD PTR [r8+rax*1]
	vpmaddwd ymm4, ymm0, YMMWORD PTR [r8+rax*1+512]
	vmovdqu ymm0, YMMWORD PTR [rsi+rax*1+512]
	vpmaddwd ymm1, ymm0, YMMWORD PTR [r8+rax*1+1024]
	vpmaddwd ymm2, ymm0, YMMWORD PTR [r8+rax*1+1536]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+rax*1+1024]
	vpmaddwd ymm1, ymm0, YMMWORD PTR [r8+rax*1+2048]
	vpmaddwd ymm2, ymm0, YMMWORD PTR [r8+rax*1+2560]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, YMMWORD PTR [rsi+rax*1+1536]
	vpmaddwd ymm1, ymm0, YMMWORD PTR [r8+rax*1+3072]
	vpmaddwd ymm2, ymm0, YMMWORD PTR [r8+rax*1+3584]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vpmullw ymm1, ymm3, ymm13
	vpmullw ymm2, ymm4, ymm13
	vpmaddwd ymm1, ymm1, ymm14
	vpmaddwd ymm2, ymm2, ymm14
	vpsubd ymm3, ymm3, ymm1
	vpsubd ymm4, ymm4, ymm2
	vpsrld ymm3, ymm3, 16
	vpblendw ymm0, ymm3, ymm4, 170
	vpaddw ymm0, ymm0, YMMWORD PTR [rdx+rax*1]
	vpmullw ymm1, ymm0, ymm11
	vpmulhw ymm0, ymm0, ymm12
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm0, ymm0, ymm1
	vpsraw ymm1, ymm0, 15
	vpand ymm1, ymm1, ymm15
	vpaddw ymm0, ymm0, ymm1
	vpmaddwd ymm0, ymm0, ymm10
	vpshufb ymm0, ymm0, ymm9
	vextracti128 xmm1, ymm0, 1
	vpsrldq xmm2, xmm0, 8
	vpslldq xmm1, xmm1, 4
	vpor xmm1, xmm1, xmm2
	vmovdqu XMMWORD PTR [r11], xmm0
	vmovdqu XMMWORD PTR [r11+8], xmm1
	add r11, 24
	add rax, 32
	cmp rax, 512
	jne 29b
	add rdx, 1024
	add rsi, 2048
	sub r10, 1
	jne 28b
	vzeroupper
	ret
	.p2align 6
