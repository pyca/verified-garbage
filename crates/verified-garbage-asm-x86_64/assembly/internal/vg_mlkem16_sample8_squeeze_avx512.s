// The functions of `src/internal/vg_mlkem16_sample8_squeeze_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem16_sample8_squeeze_avx512:
	mov rcx, rdi
	add rcx, 2368
	mov r8, rcx
	mov r9, rsi
	add r9, 2368
	mov r10d, 3
20:
	mov rdx, rdi
	add rdx, 1600
	vmovdqu64 ymm0, YMMWORD PTR [rdi]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+32]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+64]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+96]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+128]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+160]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+192]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+224]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+256]
	vmovdqu64 ymm21, YMMWORD PTR [rdi+288]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+320]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+352]
	vmovdqu64 ymm23, YMMWORD PTR [rdi+384]
	vmovdqu64 ymm24, YMMWORD PTR [rdi+416]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+448]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+480]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+512]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+544]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+576]
	vmovdqu64 ymm27, YMMWORD PTR [rdi+608]
	vmovdqu64 ymm28, YMMWORD PTR [rdi+640]
	vmovdqu64 ymm29, YMMWORD PTR [rdi+672]
	vmovdqu64 ymm30, YMMWORD PTR [rdi+704]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+736]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+768]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rsi], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rsi+32], 1
	vinserti64x4 zmm16, zmm16, YMMWORD PTR [rsi+64], 1
	vinserti64x4 zmm17, zmm17, YMMWORD PTR [rsi+96], 1
	vinserti64x4 zmm18, zmm18, YMMWORD PTR [rsi+128], 1
	vinserti64x4 zmm19, zmm19, YMMWORD PTR [rsi+160], 1
	vinserti64x4 zmm20, zmm20, YMMWORD PTR [rsi+192], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rsi+224], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rsi+256], 1
	vinserti64x4 zmm21, zmm21, YMMWORD PTR [rsi+288], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rsi+320], 1
	vinserti64x4 zmm22, zmm22, YMMWORD PTR [rsi+352], 1
	vinserti64x4 zmm23, zmm23, YMMWORD PTR [rsi+384], 1
	vinserti64x4 zmm24, zmm24, YMMWORD PTR [rsi+416], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rsi+448], 1
	vinserti64x4 zmm25, zmm25, YMMWORD PTR [rsi+480], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rsi+512], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rsi+544], 1
	vinserti64x4 zmm26, zmm26, YMMWORD PTR [rsi+576], 1
	vinserti64x4 zmm27, zmm27, YMMWORD PTR [rsi+608], 1
	vinserti64x4 zmm28, zmm28, YMMWORD PTR [rsi+640], 1
	vinserti64x4 zmm29, zmm29, YMMWORD PTR [rsi+672], 1
	vinserti64x4 zmm30, zmm30, YMMWORD PTR [rsi+704], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [rsi+736], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [rsi+768], 1
21:
	vmovdqa64 zmm10, zmm0
	vpternlogq zmm10, zmm19, zmm5, 150
	vpternlogq zmm10, zmm25, zmm28, 150
	vmovdqa64 zmm11, zmm1
	vpternlogq zmm11, zmm20, zmm22, 150
	vpternlogq zmm11, zmm6, zmm29, 150
	vmovdqa64 zmm12, zmm2
	vpternlogq zmm12, zmm16, zmm23, 150
	vpternlogq zmm12, zmm7, zmm30, 150
	vmovdqa64 zmm13, zmm3
	vpternlogq zmm13, zmm17, zmm24, 150
	vpternlogq zmm13, zmm26, zmm8, 150
	vmovdqa64 zmm14, zmm4
	vpternlogq zmm14, zmm18, zmm21, 150
	vpternlogq zmm14, zmm27, zmm9, 150
	vprorq zmm15, zmm11, 63
	vpternlogq zmm0, zmm14, zmm15, 150
	vpternlogq zmm19, zmm14, zmm15, 150
	vpternlogq zmm5, zmm14, zmm15, 150
	vpternlogq zmm25, zmm14, zmm15, 150
	vpternlogq zmm28, zmm14, zmm15, 150
	vprorq zmm15, zmm12, 63
	vpternlogq zmm1, zmm10, zmm15, 150
	vpternlogq zmm20, zmm10, zmm15, 150
	vpternlogq zmm22, zmm10, zmm15, 150
	vpternlogq zmm6, zmm10, zmm15, 150
	vpternlogq zmm29, zmm10, zmm15, 150
	vprorq zmm15, zmm13, 63
	vpternlogq zmm16, zmm11, zmm15, 150
	vpternlogq zmm2, zmm11, zmm15, 150
	vpternlogq zmm23, zmm11, zmm15, 150
	vpternlogq zmm7, zmm11, zmm15, 150
	vpternlogq zmm30, zmm11, zmm15, 150
	vprorq zmm15, zmm14, 63
	vpternlogq zmm17, zmm12, zmm15, 150
	vpternlogq zmm3, zmm12, zmm15, 150
	vpternlogq zmm24, zmm12, zmm15, 150
	vpternlogq zmm26, zmm12, zmm15, 150
	vpternlogq zmm8, zmm12, zmm15, 150
	vprorq zmm15, zmm10, 63
	vpternlogq zmm18, zmm13, zmm15, 150
	vpternlogq zmm21, zmm13, zmm15, 150
	vpternlogq zmm4, zmm13, zmm15, 150
	vpternlogq zmm27, zmm13, zmm15, 150
	vpternlogq zmm9, zmm13, zmm15, 150
	vmovdqa64 zmm15, zmm1
	vprorq zmm1, zmm20, 20
	vprorq zmm20, zmm21, 44
	vprorq zmm21, zmm30, 3
	vprorq zmm30, zmm4, 25
	vprorq zmm4, zmm28, 46
	vprorq zmm28, zmm16, 2
	vprorq zmm16, zmm23, 21
	vprorq zmm23, zmm24, 39
	vprorq zmm24, zmm27, 56
	vprorq zmm27, zmm8, 8
	vprorq zmm8, zmm25, 23
	vprorq zmm25, zmm18, 37
	vprorq zmm18, zmm9, 50
	vprorq zmm9, zmm29, 62
	vprorq zmm29, zmm3, 9
	vprorq zmm3, zmm6, 19
	vprorq zmm6, zmm19, 28
	vprorq zmm19, zmm17, 36
	vprorq zmm17, zmm26, 43
	vprorq zmm26, zmm7, 49
	vprorq zmm7, zmm22, 54
	vprorq zmm22, zmm2, 58
	vprorq zmm2, zmm5, 61
	vprorq zmm5, zmm15, 63
	vmovdqa64 zmm10, zmm0
	vmovdqa64 zmm11, zmm1
	vpternlogq zmm0, zmm1, zmm16, 210
	vpternlogq zmm1, zmm16, zmm17, 210
	vpternlogq zmm16, zmm17, zmm18, 210
	vpternlogq zmm17, zmm18, zmm10, 210
	vpternlogq zmm18, zmm10, zmm11, 210
	vmovdqa64 zmm10, zmm2
	vmovdqa64 zmm11, zmm3
	vpternlogq zmm2, zmm3, zmm21, 210
	vpternlogq zmm3, zmm21, zmm19, 210
	vpternlogq zmm21, zmm19, zmm20, 210
	vpternlogq zmm19, zmm20, zmm10, 210
	vpternlogq zmm20, zmm10, zmm11, 210
	vmovdqa64 zmm10, zmm4
	vmovdqa64 zmm11, zmm5
	vpternlogq zmm4, zmm5, zmm22, 210
	vpternlogq zmm5, zmm22, zmm23, 210
	vpternlogq zmm22, zmm23, zmm24, 210
	vpternlogq zmm23, zmm24, zmm10, 210
	vpternlogq zmm24, zmm10, zmm11, 210
	vmovdqa64 zmm10, zmm6
	vmovdqa64 zmm11, zmm7
	vpternlogq zmm6, zmm7, zmm26, 210
	vpternlogq zmm7, zmm26, zmm27, 210
	vpternlogq zmm26, zmm27, zmm25, 210
	vpternlogq zmm27, zmm25, zmm10, 210
	vpternlogq zmm25, zmm10, zmm11, 210
	vmovdqa64 zmm10, zmm8
	vmovdqa64 zmm11, zmm9
	vpternlogq zmm8, zmm9, zmm28, 210
	vpternlogq zmm9, zmm28, zmm29, 210
	vpternlogq zmm28, zmm29, zmm30, 210
	vpternlogq zmm29, zmm30, zmm10, 210
	vpternlogq zmm30, zmm10, zmm11, 210
	vbroadcasti32x4 zmm15, XMMWORD PTR [rdx]
	vpxorq zmm0, zmm0, zmm15
	add rdx, 32
	cmp rdx, rcx
	jne 21b
	vmovdqu64 YMMWORD PTR [rdi], ymm0
	vmovdqu64 YMMWORD PTR [rdi+32], ymm1
	vmovdqu64 YMMWORD PTR [rdi+64], ymm16
	vmovdqu64 YMMWORD PTR [rdi+96], ymm17
	vmovdqu64 YMMWORD PTR [rdi+128], ymm18
	vmovdqu64 YMMWORD PTR [rdi+160], ymm19
	vmovdqu64 YMMWORD PTR [rdi+192], ymm20
	vmovdqu64 YMMWORD PTR [rdi+224], ymm2
	vmovdqu64 YMMWORD PTR [rdi+256], ymm3
	vmovdqu64 YMMWORD PTR [rdi+288], ymm21
	vmovdqu64 YMMWORD PTR [rdi+320], ymm5
	vmovdqu64 YMMWORD PTR [rdi+352], ymm22
	vmovdqu64 YMMWORD PTR [rdi+384], ymm23
	vmovdqu64 YMMWORD PTR [rdi+416], ymm24
	vmovdqu64 YMMWORD PTR [rdi+448], ymm4
	vmovdqu64 YMMWORD PTR [rdi+480], ymm25
	vmovdqu64 YMMWORD PTR [rdi+512], ymm6
	vmovdqu64 YMMWORD PTR [rdi+544], ymm7
	vmovdqu64 YMMWORD PTR [rdi+576], ymm26
	vmovdqu64 YMMWORD PTR [rdi+608], ymm27
	vmovdqu64 YMMWORD PTR [rdi+640], ymm28
	vmovdqu64 YMMWORD PTR [rdi+672], ymm29
	vmovdqu64 YMMWORD PTR [rdi+704], ymm30
	vmovdqu64 YMMWORD PTR [rdi+736], ymm8
	vmovdqu64 YMMWORD PTR [rdi+768], ymm9
	vextracti64x4 YMMWORD PTR [rsi], zmm0, 1
	vextracti64x4 YMMWORD PTR [rsi+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rsi+64], zmm16, 1
	vextracti64x4 YMMWORD PTR [rsi+96], zmm17, 1
	vextracti64x4 YMMWORD PTR [rsi+128], zmm18, 1
	vextracti64x4 YMMWORD PTR [rsi+160], zmm19, 1
	vextracti64x4 YMMWORD PTR [rsi+192], zmm20, 1
	vextracti64x4 YMMWORD PTR [rsi+224], zmm2, 1
	vextracti64x4 YMMWORD PTR [rsi+256], zmm3, 1
	vextracti64x4 YMMWORD PTR [rsi+288], zmm21, 1
	vextracti64x4 YMMWORD PTR [rsi+320], zmm5, 1
	vextracti64x4 YMMWORD PTR [rsi+352], zmm22, 1
	vextracti64x4 YMMWORD PTR [rsi+384], zmm23, 1
	vextracti64x4 YMMWORD PTR [rsi+416], zmm24, 1
	vextracti64x4 YMMWORD PTR [rsi+448], zmm4, 1
	vextracti64x4 YMMWORD PTR [rsi+480], zmm25, 1
	vextracti64x4 YMMWORD PTR [rsi+512], zmm6, 1
	vextracti64x4 YMMWORD PTR [rsi+544], zmm7, 1
	vextracti64x4 YMMWORD PTR [rsi+576], zmm26, 1
	vextracti64x4 YMMWORD PTR [rsi+608], zmm27, 1
	vextracti64x4 YMMWORD PTR [rsi+640], zmm28, 1
	vextracti64x4 YMMWORD PTR [rsi+672], zmm29, 1
	vextracti64x4 YMMWORD PTR [rsi+704], zmm30, 1
	vextracti64x4 YMMWORD PTR [rsi+736], zmm8, 1
	vextracti64x4 YMMWORD PTR [rsi+768], zmm9, 1
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [r8], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [r8+8], rax
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [r8+16], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [r8+24], rax
	mov rax, QWORD PTR [rdi+128]
	mov QWORD PTR [r8+32], rax
	mov rax, QWORD PTR [rdi+160]
	mov QWORD PTR [r8+40], rax
	mov rax, QWORD PTR [rdi+192]
	mov QWORD PTR [r8+48], rax
	mov rax, QWORD PTR [rdi+224]
	mov QWORD PTR [r8+56], rax
	mov rax, QWORD PTR [rdi+256]
	mov QWORD PTR [r8+64], rax
	mov rax, QWORD PTR [rdi+288]
	mov QWORD PTR [r8+72], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [r8+80], rax
	mov rax, QWORD PTR [rdi+352]
	mov QWORD PTR [r8+88], rax
	mov rax, QWORD PTR [rdi+384]
	mov QWORD PTR [r8+96], rax
	mov rax, QWORD PTR [rdi+416]
	mov QWORD PTR [r8+104], rax
	mov rax, QWORD PTR [rdi+448]
	mov QWORD PTR [r8+112], rax
	mov rax, QWORD PTR [rdi+480]
	mov QWORD PTR [r8+120], rax
	mov rax, QWORD PTR [rdi+512]
	mov QWORD PTR [r8+128], rax
	mov rax, QWORD PTR [rdi+544]
	mov QWORD PTR [r8+136], rax
	mov rax, QWORD PTR [rdi+576]
	mov QWORD PTR [r8+144], rax
	mov rax, QWORD PTR [rdi+608]
	mov QWORD PTR [r8+152], rax
	mov rax, QWORD PTR [rdi+640]
	mov QWORD PTR [r8+160], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [r8+504], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [r8+512], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [r8+520], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [r8+528], rax
	mov rax, QWORD PTR [rdi+136]
	mov QWORD PTR [r8+536], rax
	mov rax, QWORD PTR [rdi+168]
	mov QWORD PTR [r8+544], rax
	mov rax, QWORD PTR [rdi+200]
	mov QWORD PTR [r8+552], rax
	mov rax, QWORD PTR [rdi+232]
	mov QWORD PTR [r8+560], rax
	mov rax, QWORD PTR [rdi+264]
	mov QWORD PTR [r8+568], rax
	mov rax, QWORD PTR [rdi+296]
	mov QWORD PTR [r8+576], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [r8+584], rax
	mov rax, QWORD PTR [rdi+360]
	mov QWORD PTR [r8+592], rax
	mov rax, QWORD PTR [rdi+392]
	mov QWORD PTR [r8+600], rax
	mov rax, QWORD PTR [rdi+424]
	mov QWORD PTR [r8+608], rax
	mov rax, QWORD PTR [rdi+456]
	mov QWORD PTR [r8+616], rax
	mov rax, QWORD PTR [rdi+488]
	mov QWORD PTR [r8+624], rax
	mov rax, QWORD PTR [rdi+520]
	mov QWORD PTR [r8+632], rax
	mov rax, QWORD PTR [rdi+552]
	mov QWORD PTR [r8+640], rax
	mov rax, QWORD PTR [rdi+584]
	mov QWORD PTR [r8+648], rax
	mov rax, QWORD PTR [rdi+616]
	mov QWORD PTR [r8+656], rax
	mov rax, QWORD PTR [rdi+648]
	mov QWORD PTR [r8+664], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [r8+1008], rax
	mov rax, QWORD PTR [rdi+48]
	mov QWORD PTR [r8+1016], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [r8+1024], rax
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [r8+1032], rax
	mov rax, QWORD PTR [rdi+144]
	mov QWORD PTR [r8+1040], rax
	mov rax, QWORD PTR [rdi+176]
	mov QWORD PTR [r8+1048], rax
	mov rax, QWORD PTR [rdi+208]
	mov QWORD PTR [r8+1056], rax
	mov rax, QWORD PTR [rdi+240]
	mov QWORD PTR [r8+1064], rax
	mov rax, QWORD PTR [rdi+272]
	mov QWORD PTR [r8+1072], rax
	mov rax, QWORD PTR [rdi+304]
	mov QWORD PTR [r8+1080], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [r8+1088], rax
	mov rax, QWORD PTR [rdi+368]
	mov QWORD PTR [r8+1096], rax
	mov rax, QWORD PTR [rdi+400]
	mov QWORD PTR [r8+1104], rax
	mov rax, QWORD PTR [rdi+432]
	mov QWORD PTR [r8+1112], rax
	mov rax, QWORD PTR [rdi+464]
	mov QWORD PTR [r8+1120], rax
	mov rax, QWORD PTR [rdi+496]
	mov QWORD PTR [r8+1128], rax
	mov rax, QWORD PTR [rdi+528]
	mov QWORD PTR [r8+1136], rax
	mov rax, QWORD PTR [rdi+560]
	mov QWORD PTR [r8+1144], rax
	mov rax, QWORD PTR [rdi+592]
	mov QWORD PTR [r8+1152], rax
	mov rax, QWORD PTR [rdi+624]
	mov QWORD PTR [r8+1160], rax
	mov rax, QWORD PTR [rdi+656]
	mov QWORD PTR [r8+1168], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [r8+1512], rax
	mov rax, QWORD PTR [rdi+56]
	mov QWORD PTR [r8+1520], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [r8+1528], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [r8+1536], rax
	mov rax, QWORD PTR [rdi+152]
	mov QWORD PTR [r8+1544], rax
	mov rax, QWORD PTR [rdi+184]
	mov QWORD PTR [r8+1552], rax
	mov rax, QWORD PTR [rdi+216]
	mov QWORD PTR [r8+1560], rax
	mov rax, QWORD PTR [rdi+248]
	mov QWORD PTR [r8+1568], rax
	mov rax, QWORD PTR [rdi+280]
	mov QWORD PTR [r8+1576], rax
	mov rax, QWORD PTR [rdi+312]
	mov QWORD PTR [r8+1584], rax
	mov rax, QWORD PTR [rdi+344]
	mov QWORD PTR [r8+1592], rax
	mov rax, QWORD PTR [rdi+376]
	mov QWORD PTR [r8+1600], rax
	mov rax, QWORD PTR [rdi+408]
	mov QWORD PTR [r8+1608], rax
	mov rax, QWORD PTR [rdi+440]
	mov QWORD PTR [r8+1616], rax
	mov rax, QWORD PTR [rdi+472]
	mov QWORD PTR [r8+1624], rax
	mov rax, QWORD PTR [rdi+504]
	mov QWORD PTR [r8+1632], rax
	mov rax, QWORD PTR [rdi+536]
	mov QWORD PTR [r8+1640], rax
	mov rax, QWORD PTR [rdi+568]
	mov QWORD PTR [r8+1648], rax
	mov rax, QWORD PTR [rdi+600]
	mov QWORD PTR [r8+1656], rax
	mov rax, QWORD PTR [rdi+632]
	mov QWORD PTR [r8+1664], rax
	mov rax, QWORD PTR [rdi+664]
	mov QWORD PTR [r8+1672], rax
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [r9], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [r9+8], rax
	mov rax, QWORD PTR [rsi+64]
	mov QWORD PTR [r9+16], rax
	mov rax, QWORD PTR [rsi+96]
	mov QWORD PTR [r9+24], rax
	mov rax, QWORD PTR [rsi+128]
	mov QWORD PTR [r9+32], rax
	mov rax, QWORD PTR [rsi+160]
	mov QWORD PTR [r9+40], rax
	mov rax, QWORD PTR [rsi+192]
	mov QWORD PTR [r9+48], rax
	mov rax, QWORD PTR [rsi+224]
	mov QWORD PTR [r9+56], rax
	mov rax, QWORD PTR [rsi+256]
	mov QWORD PTR [r9+64], rax
	mov rax, QWORD PTR [rsi+288]
	mov QWORD PTR [r9+72], rax
	mov rax, QWORD PTR [rsi+320]
	mov QWORD PTR [r9+80], rax
	mov rax, QWORD PTR [rsi+352]
	mov QWORD PTR [r9+88], rax
	mov rax, QWORD PTR [rsi+384]
	mov QWORD PTR [r9+96], rax
	mov rax, QWORD PTR [rsi+416]
	mov QWORD PTR [r9+104], rax
	mov rax, QWORD PTR [rsi+448]
	mov QWORD PTR [r9+112], rax
	mov rax, QWORD PTR [rsi+480]
	mov QWORD PTR [r9+120], rax
	mov rax, QWORD PTR [rsi+512]
	mov QWORD PTR [r9+128], rax
	mov rax, QWORD PTR [rsi+544]
	mov QWORD PTR [r9+136], rax
	mov rax, QWORD PTR [rsi+576]
	mov QWORD PTR [r9+144], rax
	mov rax, QWORD PTR [rsi+608]
	mov QWORD PTR [r9+152], rax
	mov rax, QWORD PTR [rsi+640]
	mov QWORD PTR [r9+160], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [r9+504], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [r9+512], rax
	mov rax, QWORD PTR [rsi+72]
	mov QWORD PTR [r9+520], rax
	mov rax, QWORD PTR [rsi+104]
	mov QWORD PTR [r9+528], rax
	mov rax, QWORD PTR [rsi+136]
	mov QWORD PTR [r9+536], rax
	mov rax, QWORD PTR [rsi+168]
	mov QWORD PTR [r9+544], rax
	mov rax, QWORD PTR [rsi+200]
	mov QWORD PTR [r9+552], rax
	mov rax, QWORD PTR [rsi+232]
	mov QWORD PTR [r9+560], rax
	mov rax, QWORD PTR [rsi+264]
	mov QWORD PTR [r9+568], rax
	mov rax, QWORD PTR [rsi+296]
	mov QWORD PTR [r9+576], rax
	mov rax, QWORD PTR [rsi+328]
	mov QWORD PTR [r9+584], rax
	mov rax, QWORD PTR [rsi+360]
	mov QWORD PTR [r9+592], rax
	mov rax, QWORD PTR [rsi+392]
	mov QWORD PTR [r9+600], rax
	mov rax, QWORD PTR [rsi+424]
	mov QWORD PTR [r9+608], rax
	mov rax, QWORD PTR [rsi+456]
	mov QWORD PTR [r9+616], rax
	mov rax, QWORD PTR [rsi+488]
	mov QWORD PTR [r9+624], rax
	mov rax, QWORD PTR [rsi+520]
	mov QWORD PTR [r9+632], rax
	mov rax, QWORD PTR [rsi+552]
	mov QWORD PTR [r9+640], rax
	mov rax, QWORD PTR [rsi+584]
	mov QWORD PTR [r9+648], rax
	mov rax, QWORD PTR [rsi+616]
	mov QWORD PTR [r9+656], rax
	mov rax, QWORD PTR [rsi+648]
	mov QWORD PTR [r9+664], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [r9+1008], rax
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [r9+1016], rax
	mov rax, QWORD PTR [rsi+80]
	mov QWORD PTR [r9+1024], rax
	mov rax, QWORD PTR [rsi+112]
	mov QWORD PTR [r9+1032], rax
	mov rax, QWORD PTR [rsi+144]
	mov QWORD PTR [r9+1040], rax
	mov rax, QWORD PTR [rsi+176]
	mov QWORD PTR [r9+1048], rax
	mov rax, QWORD PTR [rsi+208]
	mov QWORD PTR [r9+1056], rax
	mov rax, QWORD PTR [rsi+240]
	mov QWORD PTR [r9+1064], rax
	mov rax, QWORD PTR [rsi+272]
	mov QWORD PTR [r9+1072], rax
	mov rax, QWORD PTR [rsi+304]
	mov QWORD PTR [r9+1080], rax
	mov rax, QWORD PTR [rsi+336]
	mov QWORD PTR [r9+1088], rax
	mov rax, QWORD PTR [rsi+368]
	mov QWORD PTR [r9+1096], rax
	mov rax, QWORD PTR [rsi+400]
	mov QWORD PTR [r9+1104], rax
	mov rax, QWORD PTR [rsi+432]
	mov QWORD PTR [r9+1112], rax
	mov rax, QWORD PTR [rsi+464]
	mov QWORD PTR [r9+1120], rax
	mov rax, QWORD PTR [rsi+496]
	mov QWORD PTR [r9+1128], rax
	mov rax, QWORD PTR [rsi+528]
	mov QWORD PTR [r9+1136], rax
	mov rax, QWORD PTR [rsi+560]
	mov QWORD PTR [r9+1144], rax
	mov rax, QWORD PTR [rsi+592]
	mov QWORD PTR [r9+1152], rax
	mov rax, QWORD PTR [rsi+624]
	mov QWORD PTR [r9+1160], rax
	mov rax, QWORD PTR [rsi+656]
	mov QWORD PTR [r9+1168], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [r9+1512], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [r9+1520], rax
	mov rax, QWORD PTR [rsi+88]
	mov QWORD PTR [r9+1528], rax
	mov rax, QWORD PTR [rsi+120]
	mov QWORD PTR [r9+1536], rax
	mov rax, QWORD PTR [rsi+152]
	mov QWORD PTR [r9+1544], rax
	mov rax, QWORD PTR [rsi+184]
	mov QWORD PTR [r9+1552], rax
	mov rax, QWORD PTR [rsi+216]
	mov QWORD PTR [r9+1560], rax
	mov rax, QWORD PTR [rsi+248]
	mov QWORD PTR [r9+1568], rax
	mov rax, QWORD PTR [rsi+280]
	mov QWORD PTR [r9+1576], rax
	mov rax, QWORD PTR [rsi+312]
	mov QWORD PTR [r9+1584], rax
	mov rax, QWORD PTR [rsi+344]
	mov QWORD PTR [r9+1592], rax
	mov rax, QWORD PTR [rsi+376]
	mov QWORD PTR [r9+1600], rax
	mov rax, QWORD PTR [rsi+408]
	mov QWORD PTR [r9+1608], rax
	mov rax, QWORD PTR [rsi+440]
	mov QWORD PTR [r9+1616], rax
	mov rax, QWORD PTR [rsi+472]
	mov QWORD PTR [r9+1624], rax
	mov rax, QWORD PTR [rsi+504]
	mov QWORD PTR [r9+1632], rax
	mov rax, QWORD PTR [rsi+536]
	mov QWORD PTR [r9+1640], rax
	mov rax, QWORD PTR [rsi+568]
	mov QWORD PTR [r9+1648], rax
	mov rax, QWORD PTR [rsi+600]
	mov QWORD PTR [r9+1656], rax
	mov rax, QWORD PTR [rsi+632]
	mov QWORD PTR [r9+1664], rax
	mov rax, QWORD PTR [rsi+664]
	mov QWORD PTR [r9+1672], rax
	add r8, 168
	add r9, 168
	sub r10, 1
	jne 20b
	ret
	.p2align 6
