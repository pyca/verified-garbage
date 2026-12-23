.text

.globl vgp_ntt_y
.hidden vgp_ntt_y
vgp_ntt_y:
	lea r9, [rip+vg_proto_tbl]
	vmovdqu ymm15, ymmword ptr [r9+0]
	vmovdqu ymm0, ymmword ptr [rdi+0]
	vmovdqu ymm1, ymmword ptr [rdi+256]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+0], ymm0
	vmovdqu ymmword ptr [rsi+256], ymm3
	vmovdqu ymm0, ymmword ptr [rdi+32]
	vmovdqu ymm1, ymmword ptr [rdi+288]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+32], ymm0
	vmovdqu ymmword ptr [rsi+288], ymm3
	vmovdqu ymm0, ymmword ptr [rdi+64]
	vmovdqu ymm1, ymmword ptr [rdi+320]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+64], ymm0
	vmovdqu ymmword ptr [rsi+320], ymm3
	vmovdqu ymm0, ymmword ptr [rdi+96]
	vmovdqu ymm1, ymmword ptr [rdi+352]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+96], ymm0
	vmovdqu ymmword ptr [rsi+352], ymm3
	vmovdqu ymm0, ymmword ptr [rdi+128]
	vmovdqu ymm1, ymmword ptr [rdi+384]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+128], ymm0
	vmovdqu ymmword ptr [rsi+384], ymm3
	vmovdqu ymm0, ymmword ptr [rdi+160]
	vmovdqu ymm1, ymmword ptr [rdi+416]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+160], ymm0
	vmovdqu ymmword ptr [rsi+416], ymm3
	vmovdqu ymm0, ymmword ptr [rdi+192]
	vmovdqu ymm1, ymmword ptr [rdi+448]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+192], ymm0
	vmovdqu ymmword ptr [rsi+448], ymm3
	vmovdqu ymm0, ymmword ptr [rdi+224]
	vmovdqu ymm1, ymmword ptr [rdi+480]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+224], ymm0
	vmovdqu ymmword ptr [rsi+480], ymm3
	vmovdqu ymm0, ymmword ptr [rsi+0]
	vmovdqu ymm1, ymmword ptr [rsi+32]
	vmovdqu ymm2, ymmword ptr [rsi+64]
	vmovdqu ymm3, ymmword ptr [rsi+96]
	vmovdqu ymm4, ymmword ptr [rsi+128]
	vmovdqu ymm5, ymmword ptr [rsi+160]
	vmovdqu ymm6, ymmword ptr [rsi+192]
	vmovdqu ymm7, ymmword ptr [rsi+224]
	vpmullw ymm8, ymm4, ymmword ptr [r9+128]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+96]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+128]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+96]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+128]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+96]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+128]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+96]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+192]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+160]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+192]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+160]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+256]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+224]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+256]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+224]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+320]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+288]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+384]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+352]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+448]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+416]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+512]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+480]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+576]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+544]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+640]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+608]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+704]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+672]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+768]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+736]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+832]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+800]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+896]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+864]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+960]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+928]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+1024]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+992]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+1088]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1056]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+1152]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1120]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+1216]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1184]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+1280]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1248]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+1344]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1312]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+0], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+512], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+1504]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1472]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [rsi+32], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+544], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+1568]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1536]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [rsi+64], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+576], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+1632]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1600]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [rsi+96], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+608], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+1696]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+1664]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [rsi+128], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+640], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+1760]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+1728]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [rsi+160], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+672], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+1824]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+1792]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [rsi+192], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+704], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+1888]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1856]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+224], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+736], ymm5
	vmovdqu ymm0, ymmword ptr [rsi+256]
	vmovdqu ymm1, ymmword ptr [rsi+288]
	vmovdqu ymm2, ymmword ptr [rsi+320]
	vmovdqu ymm3, ymmword ptr [rsi+352]
	vmovdqu ymm4, ymmword ptr [rsi+384]
	vmovdqu ymm5, ymmword ptr [rsi+416]
	vmovdqu ymm6, ymmword ptr [rsi+448]
	vmovdqu ymm7, ymmword ptr [rsi+480]
	vpmullw ymm8, ymm4, ymmword ptr [r9+1952]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1920]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+1952]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1920]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+1952]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1920]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+1952]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1920]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+2016]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1984]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+2016]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1984]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+2080]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2048]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+2080]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+2048]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+2144]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2112]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+2208]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+2176]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+2272]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2240]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+2336]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+2304]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+2400]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+2368]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+2464]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+2432]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+2528]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+2496]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+2592]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+2560]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+2656]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2624]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+2720]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2688]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+2784]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2752]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+2848]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+2816]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+2912]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+2880]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+2976]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+2944]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+3040]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3008]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+3104]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3072]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+3168]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3136]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+256], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+768], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+3232]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+3200]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [rsi+288], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+800], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+3296]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3264]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [rsi+320], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+832], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+3360]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3328]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [rsi+352], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+864], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+3424]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+3392]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [rsi+384], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+896], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+3488]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+3456]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [rsi+416], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+928], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+3552]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+3520]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [rsi+448], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+960], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+3616]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3584]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+480], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+992], ymm5
	vzeroupper
	ret

.globl vgp_enc768_y
.hidden vgp_enc768_y
vgp_enc768_y:
	mov r10, r9
	lea r9, [rip+vg_proto_tbl]
	vmovdqu ymm15, ymmword ptr [r9+0]
	mov [r10+16000], rbx
	mov [r10+16008], rbp
	mov rbx, r10
	mov rbp, rcx
	mov r11, rdi
	lea rdi, [rcx+3072]
	vmovdqu ymm5, ymmword ptr [r9+3648]
	vmovdqu ymm6, ymmword ptr [r9+3680]
	vbroadcasti128 ymm4, xmmword ptr [r8]
	vbroadcasti128 ymm3, xmmword ptr [r8+16]
	vmovdqu ymm7, ymmword ptr [r9+3712]
	vmovdqu ymm8, ymmword ptr [r9+3744]
	mov rax, rdi
	mov ecx, 8
.Lvgproto1:
	vpshufb ymm0, ymm4, ymm7
	vpand ymm0, ymm0, ymm5
	vpmullw ymm0, ymm0, ymmword ptr [r9+3776]
	vpsraw ymm0, ymm0, 15
	vpand ymm0, ymm0, ymm6
	vpaddw ymm0, ymm0, ymmword ptr [rax]
	vmovdqu ymmword ptr [rax], ymm0
	vpaddw ymm7, ymm7, ymm8
	add rax, 32
	sub ecx, 1
	jne .Lvgproto1
	vmovdqu ymm7, ymmword ptr [r9+3712]
	mov ecx, 8
.Lvgproto2:
	vpshufb ymm0, ymm3, ymm7
	vpand ymm0, ymm0, ymm5
	vpmullw ymm0, ymm0, ymmword ptr [r9+3776]
	vpsraw ymm0, ymm0, 15
	vpand ymm0, ymm0, ymm6
	vpaddw ymm0, ymm0, ymmword ptr [rax]
	vmovdqu ymmword ptr [rax], ymm0
	vpaddw ymm7, ymm7, ymm8
	add rax, 32
	sub ecx, 1
	jne .Lvgproto2
	mov rcx, rbp
	mov r8, r10
	mov eax, 3
.Lvgproto3:
	vmovdqu ymm0, ymmword ptr [rcx+0]
	vmovdqu ymm1, ymmword ptr [rcx+256]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+0], ymm0
	vmovdqu ymmword ptr [r8+256], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+32]
	vmovdqu ymm1, ymmword ptr [rcx+288]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+32], ymm0
	vmovdqu ymmword ptr [r8+288], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+64]
	vmovdqu ymm1, ymmword ptr [rcx+320]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+64], ymm0
	vmovdqu ymmword ptr [r8+320], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+96]
	vmovdqu ymm1, ymmword ptr [rcx+352]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+96], ymm0
	vmovdqu ymmword ptr [r8+352], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+128]
	vmovdqu ymm1, ymmword ptr [rcx+384]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+128], ymm0
	vmovdqu ymmword ptr [r8+384], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+160]
	vmovdqu ymm1, ymmword ptr [rcx+416]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+160], ymm0
	vmovdqu ymmword ptr [r8+416], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+192]
	vmovdqu ymm1, ymmword ptr [rcx+448]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+192], ymm0
	vmovdqu ymmword ptr [r8+448], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+224]
	vmovdqu ymm1, ymmword ptr [rcx+480]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+224], ymm0
	vmovdqu ymmword ptr [r8+480], ymm3
	vmovdqu ymm0, ymmword ptr [r8+0]
	vmovdqu ymm1, ymmword ptr [r8+32]
	vmovdqu ymm2, ymmword ptr [r8+64]
	vmovdqu ymm3, ymmword ptr [r8+96]
	vmovdqu ymm4, ymmword ptr [r8+128]
	vmovdqu ymm5, ymmword ptr [r8+160]
	vmovdqu ymm6, ymmword ptr [r8+192]
	vmovdqu ymm7, ymmword ptr [r8+224]
	vpmullw ymm8, ymm4, ymmword ptr [r9+128]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+96]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+128]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+96]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+128]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+96]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+128]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+96]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+192]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+160]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+192]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+160]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+256]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+224]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+256]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+224]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+320]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+288]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+384]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+352]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+448]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+416]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+512]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+480]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+576]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+544]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+640]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+608]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+704]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+672]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+768]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+736]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+832]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+800]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+896]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+864]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+960]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+928]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+1024]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+992]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+1088]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1056]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+1152]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1120]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+1216]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1184]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+1280]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1248]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+1344]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1312]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [r8+0], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+512], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+1504]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1472]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [r8+32], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+544], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+1568]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1536]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [r8+64], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+576], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+1632]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1600]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [r8+96], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+608], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+1696]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+1664]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [r8+128], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+640], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+1760]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+1728]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [r8+160], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+672], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+1824]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+1792]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [r8+192], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+704], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+1888]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1856]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [r8+224], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+736], ymm5
	vmovdqu ymm0, ymmword ptr [r8+256]
	vmovdqu ymm1, ymmword ptr [r8+288]
	vmovdqu ymm2, ymmword ptr [r8+320]
	vmovdqu ymm3, ymmword ptr [r8+352]
	vmovdqu ymm4, ymmword ptr [r8+384]
	vmovdqu ymm5, ymmword ptr [r8+416]
	vmovdqu ymm6, ymmword ptr [r8+448]
	vmovdqu ymm7, ymmword ptr [r8+480]
	vpmullw ymm8, ymm4, ymmword ptr [r9+1952]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1920]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+1952]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1920]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+1952]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1920]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+1952]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1920]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+2016]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1984]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+2016]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1984]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+2080]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2048]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+2080]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+2048]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+2144]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2112]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+2208]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+2176]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+2272]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2240]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+2336]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+2304]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+2400]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+2368]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+2464]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+2432]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+2528]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+2496]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+2592]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+2560]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+2656]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2624]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+2720]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2688]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+2784]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2752]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+2848]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+2816]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+2912]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+2880]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+2976]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+2944]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+3040]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3008]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+3104]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3072]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+3168]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3136]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [r8+256], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+768], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+3232]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+3200]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [r8+288], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+800], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+3296]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3264]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [r8+320], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+832], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+3360]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3328]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [r8+352], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+864], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+3424]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+3392]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [r8+384], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+896], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+3488]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+3456]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [r8+416], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+928], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+3552]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+3520]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [r8+448], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+960], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+3616]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3584]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [r8+480], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+992], ymm5
	add rcx, 512
	add r8, 1024
	sub eax, 1
	jne .Lvgproto3
	mov r8, r10
	lea rdi, [r10+3072]
	vmovdqu ymm13, ymmword ptr [r9+3808]
	vmovdqu ymm14, ymmword ptr [r9+3840]
	vmovdqu ymm5, ymmword ptr [r9+3872]
	vmovdqu ymm6, ymmword ptr [r9+3904]
	xor eax, eax
	mov ecx, 16
.Lvgproto4:
	vmovdqu ymm0, ymmword ptr [rdx+0]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm5
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm6
	vpsubw ymm0, ymm0, ymm15
	vpmaddwd ymm3, ymm0, ymmword ptr [r8+rax+0]
	vpmaddwd ymm4, ymm0, ymmword ptr [r8+rax+0+512]
	vmovdqu ymm0, ymmword ptr [rdx+376]
	vpermq ymm0, ymm0, 233
	vpshufb ymm0, ymm0, ymm5
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm6
	vpsubw ymm0, ymm0, ymm15
	vpmaddwd ymm1, ymm0, ymmword ptr [r8+rax+1024]
	vpmaddwd ymm2, ymm0, ymmword ptr [r8+rax+1024+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, ymmword ptr [rdx+760]
	vpermq ymm0, ymm0, 233
	vpshufb ymm0, ymm0, ymm5
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm6
	vpsubw ymm0, ymm0, ymm15
	vpmaddwd ymm1, ymm0, ymmword ptr [r8+rax+2048]
	vpmaddwd ymm2, ymm0, ymmword ptr [r8+rax+2048+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vpmullw ymm1, ymm3, ymm13
	vpmullw ymm2, ymm4, ymm13
	vpmaddwd ymm1, ymm1, ymm14
	vpmaddwd ymm2, ymm2, ymm14
	vpsubd ymm3, ymm3, ymm1
	vpsubd ymm4, ymm4, ymm2
	vpsrld ymm3, ymm3, 16
	vpblendw ymm3, ymm3, ymm4, 170
	vmovdqu ymmword ptr [rdi+rax], ymm3
	add rax, 32
	add rdx, 24
	sub ecx, 1
	jne .Lvgproto4
	add rdi, 512
	mov r10d, 3
.Lvgproto5:
	xor eax, eax
	mov ecx, 16
.Lvgproto6:
	vmovdqu ymm0, ymmword ptr [rsi+rax+0]
	vpmaddwd ymm3, ymm0, ymmword ptr [r8+2*0+rax+0]
	vpmaddwd ymm4, ymm0, ymmword ptr [r8+2*0+rax+0+512]
	vmovdqu ymm0, ymmword ptr [rsi+rax+1536]
	vpmaddwd ymm1, ymm0, ymmword ptr [r8+2*0+rax+1024]
	vpmaddwd ymm2, ymm0, ymmword ptr [r8+2*0+rax+1024+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, ymmword ptr [rsi+rax+3072]
	vpmaddwd ymm1, ymm0, ymmword ptr [r8+2*0+rax+2048]
	vpmaddwd ymm2, ymm0, ymmword ptr [r8+2*0+rax+2048+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vpmullw ymm1, ymm3, ymm13
	vpmullw ymm2, ymm4, ymm13
	vpmaddwd ymm1, ymm1, ymm14
	vpmaddwd ymm2, ymm2, ymm14
	vpsubd ymm3, ymm3, ymm1
	vpsubd ymm4, ymm4, ymm2
	vpsrld ymm3, ymm3, 16
	vpblendw ymm3, ymm3, ymm4, 170
	vmovdqu ymmword ptr [rdi+rax], ymm3
	add rax, 32
	sub ecx, 1
	jne .Lvgproto6
	add rdi, 512
	add rsi, 512
	sub r10d, 1
	jne .Lvgproto5
	sub rdi, 2048
	mov eax, 4
.Lvgproto7:
	vmovdqu ymm0, ymmword ptr [rdi+0]
	vmovdqu ymm1, ymmword ptr [rdi+32]
	vmovdqu ymm2, ymmword ptr [rdi+64]
	vmovdqu ymm3, ymmword ptr [rdi+96]
	vmovdqu ymm4, ymmword ptr [rdi+128]
	vmovdqu ymm5, ymmword ptr [rdi+160]
	vmovdqu ymm6, ymmword ptr [rdi+192]
	vmovdqu ymm7, ymmword ptr [rdi+224]
	vpsllq ymm8, ymm1, 32
	vpblendd ymm8, ymm0, ymm8, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm1, ymm0, ymm1, 170
	vpsubw ymm9, ymm1, ymm8
	vpaddw ymm8, ymm8, ymm1
	vpmullw ymm1, ymm9, ymmword ptr [r9+3968]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+3936]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm9, ymm9, ymm1
	vpsllq ymm10, ymm3, 32
	vpblendd ymm10, ymm2, ymm10, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpsubw ymm11, ymm3, ymm10
	vpaddw ymm10, ymm10, ymm3
	vpmullw ymm3, ymm11, ymmword ptr [r9+4032]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+4000]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm11, ymm11, ymm3
	vpsllq ymm12, ymm5, 32
	vpblendd ymm12, ymm4, ymm12, 170
	vpsrlq ymm4, ymm4, 32
	vpblendd ymm5, ymm4, ymm5, 170
	vpsubw ymm13, ymm5, ymm12
	vpaddw ymm12, ymm12, ymm5
	vpmullw ymm5, ymm13, ymmword ptr [r9+4096]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+4064]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm13, ymm13, ymm5
	vpsllq ymm14, ymm7, 32
	vpblendd ymm14, ymm6, ymm14, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm7, ymm6, ymm7, 170
	vpsubw ymm0, ymm7, ymm14
	vpaddw ymm14, ymm14, ymm7
	vpmullw ymm7, ymm0, ymmword ptr [r9+4160]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+4128]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm0, ymm0, ymm7
	vpunpcklqdq ymm1, ymm8, ymm9
	vpunpckhqdq ymm9, ymm8, ymm9
	vpsubw ymm2, ymm9, ymm1
	vpaddw ymm1, ymm1, ymm9
	vpmullw ymm9, ymm2, ymmword ptr [r9+4224]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+4192]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm2, ymm2, ymm9
	vpunpcklqdq ymm3, ymm10, ymm11
	vpunpckhqdq ymm11, ymm10, ymm11
	vpsubw ymm4, ymm11, ymm3
	vpaddw ymm3, ymm3, ymm11
	vpmullw ymm11, ymm4, ymmword ptr [r9+4288]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+4256]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm4, ymm4, ymm11
	vpunpcklqdq ymm5, ymm12, ymm13
	vpunpckhqdq ymm13, ymm12, ymm13
	vpsubw ymm6, ymm13, ymm5
	vpaddw ymm5, ymm5, ymm13
	vpmullw ymm13, ymm6, ymmword ptr [r9+4352]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+4320]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm6, ymm6, ymm13
	vpunpcklqdq ymm7, ymm14, ymm0
	vpunpckhqdq ymm0, ymm14, ymm0
	vpsubw ymm8, ymm0, ymm7
	vpaddw ymm7, ymm7, ymm0
	vpmullw ymm0, ymm8, ymmword ptr [r9+4416]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+4384]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm8, ymm8, ymm0
	vperm2i128 ymm9, ymm1, ymm2, 32
	vperm2i128 ymm2, ymm1, ymm2, 49
	vpsubw ymm10, ymm2, ymm9
	vpaddw ymm9, ymm9, ymm2
	vpmullw ymm2, ymm10, ymmword ptr [r9+4480]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+4448]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm10, ymm10, ymm2
	vpmullw ymm11, ymm9, ymmword ptr [r9+4544]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+4512]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm9, ymm9, ymm11
	vperm2i128 ymm12, ymm3, ymm4, 32
	vperm2i128 ymm4, ymm3, ymm4, 49
	vpsubw ymm13, ymm4, ymm12
	vpaddw ymm12, ymm12, ymm4
	vpmullw ymm4, ymm13, ymmword ptr [r9+4608]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+4576]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm13, ymm13, ymm4
	vpmullw ymm14, ymm12, ymmword ptr [r9+4544]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+4512]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm12, ymm12, ymm14
	vperm2i128 ymm0, ymm5, ymm6, 32
	vperm2i128 ymm6, ymm5, ymm6, 49
	vpsubw ymm1, ymm6, ymm0
	vpaddw ymm0, ymm0, ymm6
	vpmullw ymm6, ymm1, ymmword ptr [r9+4672]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+4640]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm1, ymm1, ymm6
	vpmullw ymm2, ymm0, ymmword ptr [r9+4544]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+4512]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm0, ymm0, ymm2
	vperm2i128 ymm11, ymm7, ymm8, 32
	vperm2i128 ymm8, ymm7, ymm8, 49
	vpsubw ymm3, ymm8, ymm11
	vpaddw ymm11, ymm11, ymm8
	vpmullw ymm8, ymm3, ymmword ptr [r9+4736]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+4704]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm3, ymm3, ymm8
	vpmullw ymm4, ymm11, ymmword ptr [r9+4544]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+4512]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsllq ymm14, ymm10, 32
	vpblendd ymm14, ymm9, ymm14, 170
	vpsrlq ymm9, ymm9, 32
	vpblendd ymm10, ymm9, ymm10, 170
	vpsubw ymm5, ymm10, ymm14
	vpaddw ymm14, ymm14, ymm10
	vpmullw ymm10, ymm5, ymmword ptr [r9+2336]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+2304]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsllq ymm6, ymm13, 32
	vpblendd ymm6, ymm12, ymm6, 170
	vpsrlq ymm12, ymm12, 32
	vpblendd ymm13, ymm12, ymm13, 170
	vpsubw ymm2, ymm13, ymm6
	vpaddw ymm6, ymm6, ymm13
	vpmullw ymm13, ymm2, ymmword ptr [r9+2272]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+2240]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm2, ymm2, ymm13
	vpsllq ymm7, ymm1, 32
	vpblendd ymm7, ymm0, ymm7, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm1, ymm0, ymm1, 170
	vpsubw ymm8, ymm1, ymm7
	vpaddw ymm7, ymm7, ymm1
	vpmullw ymm1, ymm8, ymmword ptr [r9+2208]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+2176]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm8, ymm8, ymm1
	vpsllq ymm4, ymm3, 32
	vpblendd ymm4, ymm11, ymm4, 170
	vpsrlq ymm11, ymm11, 32
	vpblendd ymm3, ymm11, ymm3, 170
	vpsubw ymm9, ymm3, ymm4
	vpaddw ymm4, ymm4, ymm3
	vpmullw ymm3, ymm9, ymmword ptr [r9+2144]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2112]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm9, ymm9, ymm3
	vpsubw ymm10, ymm6, ymm14
	vpaddw ymm14, ymm14, ymm6
	vpmullw ymm6, ymm10, ymmword ptr [r9+2080]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2048]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm10, ymm10, ymm6
	vpsubw ymm12, ymm2, ymm5
	vpaddw ymm5, ymm5, ymm2
	vpmullw ymm2, ymm12, ymmword ptr [r9+2080]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+2048]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm12, ymm12, ymm2
	vpsubw ymm13, ymm4, ymm7
	vpaddw ymm7, ymm7, ymm4
	vpmullw ymm4, ymm13, ymmword ptr [r9+2016]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1984]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm13, ymm13, ymm4
	vpsubw ymm0, ymm9, ymm8
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm9, ymm0, ymmword ptr [r9+2016]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+1984]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm0, ymm0, ymm9
	vpsubw ymm1, ymm7, ymm14
	vpaddw ymm14, ymm14, ymm7
	vpmullw ymm7, ymm1, ymmword ptr [r9+1952]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+1920]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm1, ymm1, ymm7
	vpsubw ymm11, ymm8, ymm5
	vpaddw ymm5, ymm5, ymm8
	vpmullw ymm8, ymm11, ymmword ptr [r9+1952]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1920]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm11, ymm11, ymm8
	vpsubw ymm3, ymm13, ymm10
	vpaddw ymm10, ymm10, ymm13
	vpmullw ymm13, ymm3, ymmword ptr [r9+1952]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1920]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm6, ymm0, ymm12
	vpaddw ymm12, ymm12, ymm0
	vpmullw ymm0, ymm6, ymmword ptr [r9+1952]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1920]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm6, ymm6, ymm0
	vpmullw ymm2, ymm14, ymmword ptr [r9+4544]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+4512]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm14, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+0], ymm14
	vmovdqu ymmword ptr [rdi+32], ymm5
	vmovdqu ymmword ptr [rdi+64], ymm10
	vmovdqu ymmword ptr [rdi+96], ymm12
	vmovdqu ymmword ptr [rdi+128], ymm1
	vmovdqu ymmword ptr [rdi+160], ymm11
	vmovdqu ymmword ptr [rdi+192], ymm3
	vmovdqu ymmword ptr [rdi+224], ymm6
	vmovdqu ymm0, ymmword ptr [rdi+256]
	vmovdqu ymm1, ymmword ptr [rdi+288]
	vmovdqu ymm2, ymmword ptr [rdi+320]
	vmovdqu ymm3, ymmword ptr [rdi+352]
	vmovdqu ymm4, ymmword ptr [rdi+384]
	vmovdqu ymm5, ymmword ptr [rdi+416]
	vmovdqu ymm6, ymmword ptr [rdi+448]
	vmovdqu ymm7, ymmword ptr [rdi+480]
	vpsllq ymm8, ymm1, 32
	vpblendd ymm8, ymm0, ymm8, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm1, ymm0, ymm1, 170
	vpsubw ymm9, ymm1, ymm8
	vpaddw ymm8, ymm8, ymm1
	vpmullw ymm1, ymm9, ymmword ptr [r9+4800]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+4768]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm9, ymm9, ymm1
	vpsllq ymm10, ymm3, 32
	vpblendd ymm10, ymm2, ymm10, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpsubw ymm11, ymm3, ymm10
	vpaddw ymm10, ymm10, ymm3
	vpmullw ymm3, ymm11, ymmword ptr [r9+4864]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+4832]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm11, ymm11, ymm3
	vpsllq ymm12, ymm5, 32
	vpblendd ymm12, ymm4, ymm12, 170
	vpsrlq ymm4, ymm4, 32
	vpblendd ymm5, ymm4, ymm5, 170
	vpsubw ymm13, ymm5, ymm12
	vpaddw ymm12, ymm12, ymm5
	vpmullw ymm5, ymm13, ymmword ptr [r9+4928]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+4896]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm13, ymm13, ymm5
	vpsllq ymm14, ymm7, 32
	vpblendd ymm14, ymm6, ymm14, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm7, ymm6, ymm7, 170
	vpsubw ymm0, ymm7, ymm14
	vpaddw ymm14, ymm14, ymm7
	vpmullw ymm7, ymm0, ymmword ptr [r9+4992]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+4960]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm0, ymm0, ymm7
	vpunpcklqdq ymm1, ymm8, ymm9
	vpunpckhqdq ymm9, ymm8, ymm9
	vpsubw ymm2, ymm9, ymm1
	vpaddw ymm1, ymm1, ymm9
	vpmullw ymm9, ymm2, ymmword ptr [r9+5056]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5024]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm2, ymm2, ymm9
	vpunpcklqdq ymm3, ymm10, ymm11
	vpunpckhqdq ymm11, ymm10, ymm11
	vpsubw ymm4, ymm11, ymm3
	vpaddw ymm3, ymm3, ymm11
	vpmullw ymm11, ymm4, ymmword ptr [r9+5120]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+5088]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm4, ymm4, ymm11
	vpunpcklqdq ymm5, ymm12, ymm13
	vpunpckhqdq ymm13, ymm12, ymm13
	vpsubw ymm6, ymm13, ymm5
	vpaddw ymm5, ymm5, ymm13
	vpmullw ymm13, ymm6, ymmword ptr [r9+5184]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+5152]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm6, ymm6, ymm13
	vpunpcklqdq ymm7, ymm14, ymm0
	vpunpckhqdq ymm0, ymm14, ymm0
	vpsubw ymm8, ymm0, ymm7
	vpaddw ymm7, ymm7, ymm0
	vpmullw ymm0, ymm8, ymmword ptr [r9+5248]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+5216]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm8, ymm8, ymm0
	vperm2i128 ymm9, ymm1, ymm2, 32
	vperm2i128 ymm2, ymm1, ymm2, 49
	vpsubw ymm10, ymm2, ymm9
	vpaddw ymm9, ymm9, ymm2
	vpmullw ymm2, ymm10, ymmword ptr [r9+5312]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+5280]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm10, ymm10, ymm2
	vpmullw ymm11, ymm9, ymmword ptr [r9+4544]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+4512]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm9, ymm9, ymm11
	vperm2i128 ymm12, ymm3, ymm4, 32
	vperm2i128 ymm4, ymm3, ymm4, 49
	vpsubw ymm13, ymm4, ymm12
	vpaddw ymm12, ymm12, ymm4
	vpmullw ymm4, ymm13, ymmword ptr [r9+5376]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+5344]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm13, ymm13, ymm4
	vpmullw ymm14, ymm12, ymmword ptr [r9+4544]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+4512]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm12, ymm12, ymm14
	vperm2i128 ymm0, ymm5, ymm6, 32
	vperm2i128 ymm6, ymm5, ymm6, 49
	vpsubw ymm1, ymm6, ymm0
	vpaddw ymm0, ymm0, ymm6
	vpmullw ymm6, ymm1, ymmword ptr [r9+5440]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+5408]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm1, ymm1, ymm6
	vpmullw ymm2, ymm0, ymmword ptr [r9+4544]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+4512]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm0, ymm0, ymm2
	vperm2i128 ymm11, ymm7, ymm8, 32
	vperm2i128 ymm8, ymm7, ymm8, 49
	vpsubw ymm3, ymm8, ymm11
	vpaddw ymm11, ymm11, ymm8
	vpmullw ymm8, ymm3, ymmword ptr [r9+5504]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+5472]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm3, ymm3, ymm8
	vpmullw ymm4, ymm11, ymmword ptr [r9+4544]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+4512]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsllq ymm14, ymm10, 32
	vpblendd ymm14, ymm9, ymm14, 170
	vpsrlq ymm9, ymm9, 32
	vpblendd ymm10, ymm9, ymm10, 170
	vpsubw ymm5, ymm10, ymm14
	vpaddw ymm14, ymm14, ymm10
	vpmullw ymm10, ymm5, ymmword ptr [r9+512]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+480]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsllq ymm6, ymm13, 32
	vpblendd ymm6, ymm12, ymm6, 170
	vpsrlq ymm12, ymm12, 32
	vpblendd ymm13, ymm12, ymm13, 170
	vpsubw ymm2, ymm13, ymm6
	vpaddw ymm6, ymm6, ymm13
	vpmullw ymm13, ymm2, ymmword ptr [r9+448]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+416]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm2, ymm2, ymm13
	vpsllq ymm7, ymm1, 32
	vpblendd ymm7, ymm0, ymm7, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm1, ymm0, ymm1, 170
	vpsubw ymm8, ymm1, ymm7
	vpaddw ymm7, ymm7, ymm1
	vpmullw ymm1, ymm8, ymmword ptr [r9+384]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+352]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm8, ymm8, ymm1
	vpsllq ymm4, ymm3, 32
	vpblendd ymm4, ymm11, ymm4, 170
	vpsrlq ymm11, ymm11, 32
	vpblendd ymm3, ymm11, ymm3, 170
	vpsubw ymm9, ymm3, ymm4
	vpaddw ymm4, ymm4, ymm3
	vpmullw ymm3, ymm9, ymmword ptr [r9+320]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+288]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm9, ymm9, ymm3
	vpsubw ymm10, ymm6, ymm14
	vpaddw ymm14, ymm14, ymm6
	vpmullw ymm6, ymm10, ymmword ptr [r9+256]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+224]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm10, ymm10, ymm6
	vpsubw ymm12, ymm2, ymm5
	vpaddw ymm5, ymm5, ymm2
	vpmullw ymm2, ymm12, ymmword ptr [r9+256]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+224]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm12, ymm12, ymm2
	vpsubw ymm13, ymm4, ymm7
	vpaddw ymm7, ymm7, ymm4
	vpmullw ymm4, ymm13, ymmword ptr [r9+192]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+160]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm13, ymm13, ymm4
	vpsubw ymm0, ymm9, ymm8
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm9, ymm0, ymmword ptr [r9+192]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+160]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm0, ymm0, ymm9
	vpsubw ymm1, ymm7, ymm14
	vpaddw ymm14, ymm14, ymm7
	vpmullw ymm7, ymm1, ymmword ptr [r9+128]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+96]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm1, ymm1, ymm7
	vpsubw ymm11, ymm8, ymm5
	vpaddw ymm5, ymm5, ymm8
	vpmullw ymm8, ymm11, ymmword ptr [r9+128]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+96]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm11, ymm11, ymm8
	vpsubw ymm3, ymm13, ymm10
	vpaddw ymm10, ymm10, ymm13
	vpmullw ymm13, ymm3, ymmword ptr [r9+128]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+96]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm6, ymm0, ymm12
	vpaddw ymm12, ymm12, ymm0
	vpmullw ymm0, ymm6, ymmword ptr [r9+128]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+96]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm6, ymm6, ymm0
	vpmullw ymm2, ymm14, ymmword ptr [r9+4544]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+4512]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm14, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+256], ymm14
	vmovdqu ymmword ptr [rdi+288], ymm5
	vmovdqu ymmword ptr [rdi+320], ymm10
	vmovdqu ymmword ptr [rdi+352], ymm12
	vmovdqu ymmword ptr [rdi+384], ymm1
	vmovdqu ymmword ptr [rdi+416], ymm11
	vmovdqu ymmword ptr [rdi+448], ymm3
	vmovdqu ymmword ptr [rdi+480], ymm6
	vmovdqu ymm14, ymmword ptr [r9+5536]
	vmovdqu ymm0, ymmword ptr [rdi+0]
	vmovdqu ymm1, ymmword ptr [rdi+256]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+0], ymm0
	vmovdqu ymmword ptr [rdi+256], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+32]
	vmovdqu ymm1, ymmword ptr [rdi+288]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+32], ymm0
	vmovdqu ymmword ptr [rdi+288], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+64]
	vmovdqu ymm1, ymmword ptr [rdi+320]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+64], ymm0
	vmovdqu ymmword ptr [rdi+320], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+96]
	vmovdqu ymm1, ymmword ptr [rdi+352]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+96], ymm0
	vmovdqu ymmword ptr [rdi+352], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+128]
	vmovdqu ymm1, ymmword ptr [rdi+384]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+128], ymm0
	vmovdqu ymmword ptr [rdi+384], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+160]
	vmovdqu ymm1, ymmword ptr [rdi+416]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+160], ymm0
	vmovdqu ymmword ptr [rdi+416], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+192]
	vmovdqu ymm1, ymmword ptr [rdi+448]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+192], ymm0
	vmovdqu ymmword ptr [rdi+448], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+224]
	vmovdqu ymm1, ymmword ptr [rdi+480]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+224], ymm0
	vmovdqu ymmword ptr [rdi+480], ymm2
	add rdi, 512
	sub eax, 1
	jne .Lvgproto7
	sub rdi, 1536
	lea rdx, [rbp+1536]
	vmovdqu ymm12, ymmword ptr [r9+5664]
	vmovdqu ymm10, ymmword ptr [r9+5696]
	vmovdqu ymm11, ymmword ptr [r9+5728]
	vmovdqu ymm9, ymmword ptr [r9+5760]
	vmovdqu ymm8, ymmword ptr [r9+3808]
	vmovdqu ymm7, ymmword ptr [r9+5792]
	vmovdqu ymm6, ymmword ptr [r9+5824]
	vmovdqu ymm5, ymmword ptr [r9+5856]
	vmovdqu ymm4, ymmword ptr [r9+5888]
	mov ecx, 48
.Lvgproto8:
	vmovdqu ymm0, ymmword ptr [rdi]
	vpaddw ymm0, ymm0, ymmword ptr [rdx]
	vpaddw ymm0, ymm0, ymm12
	vpmullw ymm1, ymm0, ymm11
	vpmulhw ymm0, ymm0, ymm10
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm0, ymm0, ymm1
	vpsraw ymm1, ymm0, 15
	vpand ymm1, ymm1, ymm15
	vpaddw ymm0, ymm0, ymm1
	vpsubw ymm0, ymm9, ymm0
	vpmullw ymm0, ymm0, ymm8
	vpand ymm0, ymm0, ymm7
	vpmaddwd ymm0, ymm0, ymm6
	vpsllvd ymm0, ymm0, ymm5
	vpsrlq ymm0, ymm0, 12
	vpshufb ymm0, ymm0, ymm4
	vmovdqu xmmword ptr [r11], xmm0
	vextracti128 xmm0, ymm0, 1
	vmovdqu xmmword ptr [r11+10], xmm0
	add rdi, 32
	add rdx, 32
	add r11, 20
	sub ecx, 1
	jne .Lvgproto8
	sub rdi, 2048
	vmovdqu ymm12, ymmword ptr [r9+5920]
	vmovdqu ymm10, ymmword ptr [r9+5952]
	vmovdqu ymm11, ymmword ptr [r9+5984]
	vmovdqu ymm9, ymmword ptr [r9+5760]
	vmovdqu ymm8, ymmword ptr [r9+3808]
	vmovdqu ymm7, ymmword ptr [r9+6016]
	vmovdqu ymm6, ymmword ptr [r9+6048]
	vmovdqu ymm5, ymmword ptr [r9+6080]
	vmovdqu ymm4, ymmword ptr [r9+6112]
	mov ecx, 4
.Lvgproto9:
	vmovdqu ymm0, ymmword ptr [rdi+0]
	vpaddw ymm0, ymm0, ymmword ptr [rdx+0]
	vpaddw ymm0, ymm0, ymm12
	vpmullw ymm2, ymm0, ymm11
	vpmulhw ymm0, ymm0, ymm10
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm0, ymm0, ymm2
	vpsraw ymm2, ymm0, 15
	vpand ymm2, ymm2, ymm15
	vpaddw ymm0, ymm0, ymm2
	vpsubw ymm0, ymm9, ymm0
	vpmullw ymm0, ymm0, ymm8
	vpand ymm0, ymm0, ymm7
	vpmaddwd ymm0, ymm0, ymm6
	vmovdqu ymm1, ymmword ptr [rdi+32]
	vpaddw ymm1, ymm1, ymmword ptr [rdx+32]
	vpaddw ymm1, ymm1, ymm12
	vpmullw ymm2, ymm1, ymm11
	vpmulhw ymm1, ymm1, ymm10
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsraw ymm2, ymm1, 15
	vpand ymm2, ymm2, ymm15
	vpaddw ymm1, ymm1, ymm2
	vpsubw ymm1, ymm9, ymm1
	vpmullw ymm1, ymm1, ymm8
	vpand ymm1, ymm1, ymm7
	vpmaddwd ymm1, ymm1, ymm6
	vpslld ymm1, ymm1, 8
	vpor ymm0, ymm0, ymm1
	vmovdqu ymm1, ymmword ptr [rdi+64]
	vpaddw ymm1, ymm1, ymmword ptr [rdx+64]
	vpaddw ymm1, ymm1, ymm12
	vpmullw ymm2, ymm1, ymm11
	vpmulhw ymm1, ymm1, ymm10
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsraw ymm2, ymm1, 15
	vpand ymm2, ymm2, ymm15
	vpaddw ymm1, ymm1, ymm2
	vpsubw ymm1, ymm9, ymm1
	vpmullw ymm1, ymm1, ymm8
	vpand ymm1, ymm1, ymm7
	vpmaddwd ymm1, ymm1, ymm6
	vpslld ymm1, ymm1, 16
	vpor ymm0, ymm0, ymm1
	vmovdqu ymm1, ymmword ptr [rdi+96]
	vpaddw ymm1, ymm1, ymmword ptr [rdx+96]
	vpaddw ymm1, ymm1, ymm12
	vpmullw ymm2, ymm1, ymm11
	vpmulhw ymm1, ymm1, ymm10
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsraw ymm2, ymm1, 15
	vpand ymm2, ymm2, ymm15
	vpaddw ymm1, ymm1, ymm2
	vpsubw ymm1, ymm9, ymm1
	vpmullw ymm1, ymm1, ymm8
	vpand ymm1, ymm1, ymm7
	vpmaddwd ymm1, ymm1, ymm6
	vpslld ymm1, ymm1, 24
	vpor ymm0, ymm0, ymm1
	vpshufb ymm0, ymm0, ymm5
	vpermd ymm0, ymm4, ymm0
	vmovdqu ymmword ptr [r11], ymm0
	add rdi, 128
	add rdx, 128
	add r11, 32
	sub ecx, 1
	jne .Lvgproto9
	mov rbp, [rbx+16008]
	mov rbx, [rbx+16000]
	vzeroupper
	ret

.globl vgp_dec768_y
.hidden vgp_dec768_y
vgp_dec768_y:
	mov r10, rcx
	lea r9, [rip+vg_proto_tbl]
	vmovdqu ymm15, ymmword ptr [r9+0]
	mov r8, rcx
	vmovdqu ymm5, ymmword ptr [r9+6144]
	vmovdqu ymm4, ymmword ptr [r9+6176]
	vmovdqu ymm3, ymmword ptr [r9+6208]
	mov ecx, 48
.Lvgproto10:
	vmovdqu ymm0, ymmword ptr [rdx]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm5
	vpmullw ymm0, ymm0, ymm4
	vpsrlw ymm0, ymm0, 1
	vpand ymm0, ymm0, ymm3
	vpmulhrsw ymm0, ymm0, ymm15
	vmovdqu ymmword ptr [r8], ymm0
	add rdx, 20
	add r8, 32
	sub ecx, 1
	jne .Lvgproto10
	mov r11, rdx
	mov rcx, r10
	lea r8, [r10+2048]
	mov eax, 3
.Lvgproto11:
	vmovdqu ymm0, ymmword ptr [rcx+0]
	vmovdqu ymm1, ymmword ptr [rcx+256]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+0], ymm0
	vmovdqu ymmword ptr [r8+256], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+32]
	vmovdqu ymm1, ymmword ptr [rcx+288]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+32], ymm0
	vmovdqu ymmword ptr [r8+288], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+64]
	vmovdqu ymm1, ymmword ptr [rcx+320]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+64], ymm0
	vmovdqu ymmword ptr [r8+320], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+96]
	vmovdqu ymm1, ymmword ptr [rcx+352]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+96], ymm0
	vmovdqu ymmword ptr [r8+352], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+128]
	vmovdqu ymm1, ymmword ptr [rcx+384]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+128], ymm0
	vmovdqu ymmword ptr [r8+384], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+160]
	vmovdqu ymm1, ymmword ptr [rcx+416]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+160], ymm0
	vmovdqu ymmword ptr [r8+416], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+192]
	vmovdqu ymm1, ymmword ptr [rcx+448]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+192], ymm0
	vmovdqu ymmword ptr [r8+448], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+224]
	vmovdqu ymm1, ymmword ptr [rcx+480]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+224], ymm0
	vmovdqu ymmword ptr [r8+480], ymm3
	vmovdqu ymm0, ymmword ptr [r8+0]
	vmovdqu ymm1, ymmword ptr [r8+32]
	vmovdqu ymm2, ymmword ptr [r8+64]
	vmovdqu ymm3, ymmword ptr [r8+96]
	vmovdqu ymm4, ymmword ptr [r8+128]
	vmovdqu ymm5, ymmword ptr [r8+160]
	vmovdqu ymm6, ymmword ptr [r8+192]
	vmovdqu ymm7, ymmword ptr [r8+224]
	vpmullw ymm8, ymm4, ymmword ptr [r9+128]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+96]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+128]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+96]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+128]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+96]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+128]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+96]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+192]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+160]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+192]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+160]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+256]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+224]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+256]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+224]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+320]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+288]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+384]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+352]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+448]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+416]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+512]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+480]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+576]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+544]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+640]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+608]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+704]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+672]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+768]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+736]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+832]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+800]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+896]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+864]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+960]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+928]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+1024]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+992]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+1088]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1056]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+1152]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1120]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+1216]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1184]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+1280]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1248]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+1344]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1312]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [r8+0], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+512], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+1504]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1472]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [r8+32], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+544], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+1568]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1536]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [r8+64], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+576], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+1632]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1600]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [r8+96], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+608], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+1696]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+1664]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [r8+128], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+640], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+1760]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+1728]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [r8+160], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+672], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+1824]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+1792]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [r8+192], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+704], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+1888]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1856]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [r8+224], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+736], ymm5
	vmovdqu ymm0, ymmword ptr [r8+256]
	vmovdqu ymm1, ymmword ptr [r8+288]
	vmovdqu ymm2, ymmword ptr [r8+320]
	vmovdqu ymm3, ymmword ptr [r8+352]
	vmovdqu ymm4, ymmword ptr [r8+384]
	vmovdqu ymm5, ymmword ptr [r8+416]
	vmovdqu ymm6, ymmword ptr [r8+448]
	vmovdqu ymm7, ymmword ptr [r8+480]
	vpmullw ymm8, ymm4, ymmword ptr [r9+1952]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1920]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+1952]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1920]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+1952]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1920]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+1952]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1920]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+2016]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1984]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+2016]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1984]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+2080]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2048]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+2080]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+2048]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+2144]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2112]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+2208]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+2176]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+2272]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2240]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+2336]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+2304]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+2400]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+2368]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+2464]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+2432]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+2528]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+2496]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+2592]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+2560]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+2656]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2624]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+2720]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2688]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+2784]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2752]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+2848]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+2816]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+2912]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+2880]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+2976]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+2944]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+3040]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3008]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+3104]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3072]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+3168]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3136]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [r8+256], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+768], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+3232]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+3200]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [r8+288], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+800], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+3296]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3264]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [r8+320], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+832], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+3360]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3328]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [r8+352], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+864], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+3424]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+3392]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [r8+384], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+896], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+3488]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+3456]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [r8+416], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+928], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+3552]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+3520]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [r8+448], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+960], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+3616]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3584]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [r8+480], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+992], ymm5
	add rcx, 512
	add r8, 1024
	sub eax, 1
	jne .Lvgproto11
	lea r8, [r10+2048]
	mov rdx, rdi
	mov rdi, r10
	vmovdqu ymm13, ymmword ptr [r9+3808]
	vmovdqu ymm14, ymmword ptr [r9+3840]
	vmovdqu ymm5, ymmword ptr [r9+3872]
	vmovdqu ymm6, ymmword ptr [r9+3904]
	xor eax, eax
	mov ecx, 16
.Lvgproto12:
	vmovdqu ymm0, ymmword ptr [rsi+0]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm5
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm6
	vpsubw ymm0, ymm0, ymm15
	vpmaddwd ymm3, ymm0, ymmword ptr [r8+rax+0]
	vpmaddwd ymm4, ymm0, ymmword ptr [r8+rax+0+512]
	vmovdqu ymm0, ymmword ptr [rsi+376]
	vpermq ymm0, ymm0, 233
	vpshufb ymm0, ymm0, ymm5
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm6
	vpsubw ymm0, ymm0, ymm15
	vpmaddwd ymm1, ymm0, ymmword ptr [r8+rax+1024]
	vpmaddwd ymm2, ymm0, ymmword ptr [r8+rax+1024+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, ymmword ptr [rsi+760]
	vpermq ymm0, ymm0, 233
	vpshufb ymm0, ymm0, ymm5
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm6
	vpsubw ymm0, ymm0, ymm15
	vpmaddwd ymm1, ymm0, ymmword ptr [r8+rax+2048]
	vpmaddwd ymm2, ymm0, ymmword ptr [r8+rax+2048+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vpmullw ymm1, ymm3, ymm13
	vpmullw ymm2, ymm4, ymm13
	vpmaddwd ymm1, ymm1, ymm14
	vpmaddwd ymm2, ymm2, ymm14
	vpsubd ymm3, ymm3, ymm1
	vpsubd ymm4, ymm4, ymm2
	vpsrld ymm3, ymm3, 16
	vpblendw ymm3, ymm3, ymm4, 170
	vmovdqu ymmword ptr [rdi+rax], ymm3
	add rax, 32
	add rsi, 24
	sub ecx, 1
	jne .Lvgproto12
	vmovdqu ymm0, ymmword ptr [rdi+0]
	vmovdqu ymm1, ymmword ptr [rdi+32]
	vmovdqu ymm2, ymmword ptr [rdi+64]
	vmovdqu ymm3, ymmword ptr [rdi+96]
	vmovdqu ymm4, ymmword ptr [rdi+128]
	vmovdqu ymm5, ymmword ptr [rdi+160]
	vmovdqu ymm6, ymmword ptr [rdi+192]
	vmovdqu ymm7, ymmword ptr [rdi+224]
	vpsllq ymm8, ymm1, 32
	vpblendd ymm8, ymm0, ymm8, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm1, ymm0, ymm1, 170
	vpsubw ymm9, ymm1, ymm8
	vpaddw ymm8, ymm8, ymm1
	vpmullw ymm1, ymm9, ymmword ptr [r9+3968]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+3936]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm9, ymm9, ymm1
	vpsllq ymm10, ymm3, 32
	vpblendd ymm10, ymm2, ymm10, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpsubw ymm11, ymm3, ymm10
	vpaddw ymm10, ymm10, ymm3
	vpmullw ymm3, ymm11, ymmword ptr [r9+4032]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+4000]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm11, ymm11, ymm3
	vpsllq ymm12, ymm5, 32
	vpblendd ymm12, ymm4, ymm12, 170
	vpsrlq ymm4, ymm4, 32
	vpblendd ymm5, ymm4, ymm5, 170
	vpsubw ymm13, ymm5, ymm12
	vpaddw ymm12, ymm12, ymm5
	vpmullw ymm5, ymm13, ymmword ptr [r9+4096]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+4064]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm13, ymm13, ymm5
	vpsllq ymm14, ymm7, 32
	vpblendd ymm14, ymm6, ymm14, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm7, ymm6, ymm7, 170
	vpsubw ymm0, ymm7, ymm14
	vpaddw ymm14, ymm14, ymm7
	vpmullw ymm7, ymm0, ymmword ptr [r9+4160]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+4128]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm0, ymm0, ymm7
	vpunpcklqdq ymm1, ymm8, ymm9
	vpunpckhqdq ymm9, ymm8, ymm9
	vpsubw ymm2, ymm9, ymm1
	vpaddw ymm1, ymm1, ymm9
	vpmullw ymm9, ymm2, ymmword ptr [r9+4224]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+4192]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm2, ymm2, ymm9
	vpunpcklqdq ymm3, ymm10, ymm11
	vpunpckhqdq ymm11, ymm10, ymm11
	vpsubw ymm4, ymm11, ymm3
	vpaddw ymm3, ymm3, ymm11
	vpmullw ymm11, ymm4, ymmword ptr [r9+4288]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+4256]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm4, ymm4, ymm11
	vpunpcklqdq ymm5, ymm12, ymm13
	vpunpckhqdq ymm13, ymm12, ymm13
	vpsubw ymm6, ymm13, ymm5
	vpaddw ymm5, ymm5, ymm13
	vpmullw ymm13, ymm6, ymmword ptr [r9+4352]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+4320]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm6, ymm6, ymm13
	vpunpcklqdq ymm7, ymm14, ymm0
	vpunpckhqdq ymm0, ymm14, ymm0
	vpsubw ymm8, ymm0, ymm7
	vpaddw ymm7, ymm7, ymm0
	vpmullw ymm0, ymm8, ymmword ptr [r9+4416]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+4384]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm8, ymm8, ymm0
	vperm2i128 ymm9, ymm1, ymm2, 32
	vperm2i128 ymm2, ymm1, ymm2, 49
	vpsubw ymm10, ymm2, ymm9
	vpaddw ymm9, ymm9, ymm2
	vpmullw ymm2, ymm10, ymmword ptr [r9+4480]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+4448]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm10, ymm10, ymm2
	vpmullw ymm11, ymm9, ymmword ptr [r9+4544]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+4512]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm9, ymm9, ymm11
	vperm2i128 ymm12, ymm3, ymm4, 32
	vperm2i128 ymm4, ymm3, ymm4, 49
	vpsubw ymm13, ymm4, ymm12
	vpaddw ymm12, ymm12, ymm4
	vpmullw ymm4, ymm13, ymmword ptr [r9+4608]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+4576]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm13, ymm13, ymm4
	vpmullw ymm14, ymm12, ymmword ptr [r9+4544]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+4512]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm12, ymm12, ymm14
	vperm2i128 ymm0, ymm5, ymm6, 32
	vperm2i128 ymm6, ymm5, ymm6, 49
	vpsubw ymm1, ymm6, ymm0
	vpaddw ymm0, ymm0, ymm6
	vpmullw ymm6, ymm1, ymmword ptr [r9+4672]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+4640]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm1, ymm1, ymm6
	vpmullw ymm2, ymm0, ymmword ptr [r9+4544]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+4512]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm0, ymm0, ymm2
	vperm2i128 ymm11, ymm7, ymm8, 32
	vperm2i128 ymm8, ymm7, ymm8, 49
	vpsubw ymm3, ymm8, ymm11
	vpaddw ymm11, ymm11, ymm8
	vpmullw ymm8, ymm3, ymmword ptr [r9+4736]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+4704]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm3, ymm3, ymm8
	vpmullw ymm4, ymm11, ymmword ptr [r9+4544]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+4512]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsllq ymm14, ymm10, 32
	vpblendd ymm14, ymm9, ymm14, 170
	vpsrlq ymm9, ymm9, 32
	vpblendd ymm10, ymm9, ymm10, 170
	vpsubw ymm5, ymm10, ymm14
	vpaddw ymm14, ymm14, ymm10
	vpmullw ymm10, ymm5, ymmword ptr [r9+2336]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+2304]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsllq ymm6, ymm13, 32
	vpblendd ymm6, ymm12, ymm6, 170
	vpsrlq ymm12, ymm12, 32
	vpblendd ymm13, ymm12, ymm13, 170
	vpsubw ymm2, ymm13, ymm6
	vpaddw ymm6, ymm6, ymm13
	vpmullw ymm13, ymm2, ymmword ptr [r9+2272]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+2240]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm2, ymm2, ymm13
	vpsllq ymm7, ymm1, 32
	vpblendd ymm7, ymm0, ymm7, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm1, ymm0, ymm1, 170
	vpsubw ymm8, ymm1, ymm7
	vpaddw ymm7, ymm7, ymm1
	vpmullw ymm1, ymm8, ymmword ptr [r9+2208]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+2176]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm8, ymm8, ymm1
	vpsllq ymm4, ymm3, 32
	vpblendd ymm4, ymm11, ymm4, 170
	vpsrlq ymm11, ymm11, 32
	vpblendd ymm3, ymm11, ymm3, 170
	vpsubw ymm9, ymm3, ymm4
	vpaddw ymm4, ymm4, ymm3
	vpmullw ymm3, ymm9, ymmword ptr [r9+2144]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2112]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm9, ymm9, ymm3
	vpsubw ymm10, ymm6, ymm14
	vpaddw ymm14, ymm14, ymm6
	vpmullw ymm6, ymm10, ymmword ptr [r9+2080]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2048]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm10, ymm10, ymm6
	vpsubw ymm12, ymm2, ymm5
	vpaddw ymm5, ymm5, ymm2
	vpmullw ymm2, ymm12, ymmword ptr [r9+2080]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+2048]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm12, ymm12, ymm2
	vpsubw ymm13, ymm4, ymm7
	vpaddw ymm7, ymm7, ymm4
	vpmullw ymm4, ymm13, ymmword ptr [r9+2016]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1984]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm13, ymm13, ymm4
	vpsubw ymm0, ymm9, ymm8
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm9, ymm0, ymmword ptr [r9+2016]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+1984]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm0, ymm0, ymm9
	vpsubw ymm1, ymm7, ymm14
	vpaddw ymm14, ymm14, ymm7
	vpmullw ymm7, ymm1, ymmword ptr [r9+1952]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+1920]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm1, ymm1, ymm7
	vpsubw ymm11, ymm8, ymm5
	vpaddw ymm5, ymm5, ymm8
	vpmullw ymm8, ymm11, ymmword ptr [r9+1952]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1920]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm11, ymm11, ymm8
	vpsubw ymm3, ymm13, ymm10
	vpaddw ymm10, ymm10, ymm13
	vpmullw ymm13, ymm3, ymmword ptr [r9+1952]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1920]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm6, ymm0, ymm12
	vpaddw ymm12, ymm12, ymm0
	vpmullw ymm0, ymm6, ymmword ptr [r9+1952]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1920]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm6, ymm6, ymm0
	vpmullw ymm2, ymm14, ymmword ptr [r9+4544]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+4512]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm14, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+0], ymm14
	vmovdqu ymmword ptr [rdi+32], ymm5
	vmovdqu ymmword ptr [rdi+64], ymm10
	vmovdqu ymmword ptr [rdi+96], ymm12
	vmovdqu ymmword ptr [rdi+128], ymm1
	vmovdqu ymmword ptr [rdi+160], ymm11
	vmovdqu ymmword ptr [rdi+192], ymm3
	vmovdqu ymmword ptr [rdi+224], ymm6
	vmovdqu ymm0, ymmword ptr [rdi+256]
	vmovdqu ymm1, ymmword ptr [rdi+288]
	vmovdqu ymm2, ymmword ptr [rdi+320]
	vmovdqu ymm3, ymmword ptr [rdi+352]
	vmovdqu ymm4, ymmword ptr [rdi+384]
	vmovdqu ymm5, ymmword ptr [rdi+416]
	vmovdqu ymm6, ymmword ptr [rdi+448]
	vmovdqu ymm7, ymmword ptr [rdi+480]
	vpsllq ymm8, ymm1, 32
	vpblendd ymm8, ymm0, ymm8, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm1, ymm0, ymm1, 170
	vpsubw ymm9, ymm1, ymm8
	vpaddw ymm8, ymm8, ymm1
	vpmullw ymm1, ymm9, ymmword ptr [r9+4800]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+4768]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm9, ymm9, ymm1
	vpsllq ymm10, ymm3, 32
	vpblendd ymm10, ymm2, ymm10, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpsubw ymm11, ymm3, ymm10
	vpaddw ymm10, ymm10, ymm3
	vpmullw ymm3, ymm11, ymmword ptr [r9+4864]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+4832]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm11, ymm11, ymm3
	vpsllq ymm12, ymm5, 32
	vpblendd ymm12, ymm4, ymm12, 170
	vpsrlq ymm4, ymm4, 32
	vpblendd ymm5, ymm4, ymm5, 170
	vpsubw ymm13, ymm5, ymm12
	vpaddw ymm12, ymm12, ymm5
	vpmullw ymm5, ymm13, ymmword ptr [r9+4928]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+4896]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm13, ymm13, ymm5
	vpsllq ymm14, ymm7, 32
	vpblendd ymm14, ymm6, ymm14, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm7, ymm6, ymm7, 170
	vpsubw ymm0, ymm7, ymm14
	vpaddw ymm14, ymm14, ymm7
	vpmullw ymm7, ymm0, ymmword ptr [r9+4992]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+4960]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm0, ymm0, ymm7
	vpunpcklqdq ymm1, ymm8, ymm9
	vpunpckhqdq ymm9, ymm8, ymm9
	vpsubw ymm2, ymm9, ymm1
	vpaddw ymm1, ymm1, ymm9
	vpmullw ymm9, ymm2, ymmword ptr [r9+5056]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5024]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm2, ymm2, ymm9
	vpunpcklqdq ymm3, ymm10, ymm11
	vpunpckhqdq ymm11, ymm10, ymm11
	vpsubw ymm4, ymm11, ymm3
	vpaddw ymm3, ymm3, ymm11
	vpmullw ymm11, ymm4, ymmword ptr [r9+5120]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+5088]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm4, ymm4, ymm11
	vpunpcklqdq ymm5, ymm12, ymm13
	vpunpckhqdq ymm13, ymm12, ymm13
	vpsubw ymm6, ymm13, ymm5
	vpaddw ymm5, ymm5, ymm13
	vpmullw ymm13, ymm6, ymmword ptr [r9+5184]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+5152]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm6, ymm6, ymm13
	vpunpcklqdq ymm7, ymm14, ymm0
	vpunpckhqdq ymm0, ymm14, ymm0
	vpsubw ymm8, ymm0, ymm7
	vpaddw ymm7, ymm7, ymm0
	vpmullw ymm0, ymm8, ymmword ptr [r9+5248]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+5216]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm8, ymm8, ymm0
	vperm2i128 ymm9, ymm1, ymm2, 32
	vperm2i128 ymm2, ymm1, ymm2, 49
	vpsubw ymm10, ymm2, ymm9
	vpaddw ymm9, ymm9, ymm2
	vpmullw ymm2, ymm10, ymmword ptr [r9+5312]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+5280]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm10, ymm10, ymm2
	vpmullw ymm11, ymm9, ymmword ptr [r9+4544]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+4512]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm9, ymm9, ymm11
	vperm2i128 ymm12, ymm3, ymm4, 32
	vperm2i128 ymm4, ymm3, ymm4, 49
	vpsubw ymm13, ymm4, ymm12
	vpaddw ymm12, ymm12, ymm4
	vpmullw ymm4, ymm13, ymmword ptr [r9+5376]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+5344]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm13, ymm13, ymm4
	vpmullw ymm14, ymm12, ymmword ptr [r9+4544]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+4512]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm12, ymm12, ymm14
	vperm2i128 ymm0, ymm5, ymm6, 32
	vperm2i128 ymm6, ymm5, ymm6, 49
	vpsubw ymm1, ymm6, ymm0
	vpaddw ymm0, ymm0, ymm6
	vpmullw ymm6, ymm1, ymmword ptr [r9+5440]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+5408]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm1, ymm1, ymm6
	vpmullw ymm2, ymm0, ymmword ptr [r9+4544]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+4512]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm0, ymm0, ymm2
	vperm2i128 ymm11, ymm7, ymm8, 32
	vperm2i128 ymm8, ymm7, ymm8, 49
	vpsubw ymm3, ymm8, ymm11
	vpaddw ymm11, ymm11, ymm8
	vpmullw ymm8, ymm3, ymmword ptr [r9+5504]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+5472]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm3, ymm3, ymm8
	vpmullw ymm4, ymm11, ymmword ptr [r9+4544]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+4512]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsllq ymm14, ymm10, 32
	vpblendd ymm14, ymm9, ymm14, 170
	vpsrlq ymm9, ymm9, 32
	vpblendd ymm10, ymm9, ymm10, 170
	vpsubw ymm5, ymm10, ymm14
	vpaddw ymm14, ymm14, ymm10
	vpmullw ymm10, ymm5, ymmword ptr [r9+512]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+480]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsllq ymm6, ymm13, 32
	vpblendd ymm6, ymm12, ymm6, 170
	vpsrlq ymm12, ymm12, 32
	vpblendd ymm13, ymm12, ymm13, 170
	vpsubw ymm2, ymm13, ymm6
	vpaddw ymm6, ymm6, ymm13
	vpmullw ymm13, ymm2, ymmword ptr [r9+448]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+416]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm2, ymm2, ymm13
	vpsllq ymm7, ymm1, 32
	vpblendd ymm7, ymm0, ymm7, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm1, ymm0, ymm1, 170
	vpsubw ymm8, ymm1, ymm7
	vpaddw ymm7, ymm7, ymm1
	vpmullw ymm1, ymm8, ymmword ptr [r9+384]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+352]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm8, ymm8, ymm1
	vpsllq ymm4, ymm3, 32
	vpblendd ymm4, ymm11, ymm4, 170
	vpsrlq ymm11, ymm11, 32
	vpblendd ymm3, ymm11, ymm3, 170
	vpsubw ymm9, ymm3, ymm4
	vpaddw ymm4, ymm4, ymm3
	vpmullw ymm3, ymm9, ymmword ptr [r9+320]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+288]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm9, ymm9, ymm3
	vpsubw ymm10, ymm6, ymm14
	vpaddw ymm14, ymm14, ymm6
	vpmullw ymm6, ymm10, ymmword ptr [r9+256]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+224]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm10, ymm10, ymm6
	vpsubw ymm12, ymm2, ymm5
	vpaddw ymm5, ymm5, ymm2
	vpmullw ymm2, ymm12, ymmword ptr [r9+256]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+224]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm12, ymm12, ymm2
	vpsubw ymm13, ymm4, ymm7
	vpaddw ymm7, ymm7, ymm4
	vpmullw ymm4, ymm13, ymmword ptr [r9+192]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+160]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm13, ymm13, ymm4
	vpsubw ymm0, ymm9, ymm8
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm9, ymm0, ymmword ptr [r9+192]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+160]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm0, ymm0, ymm9
	vpsubw ymm1, ymm7, ymm14
	vpaddw ymm14, ymm14, ymm7
	vpmullw ymm7, ymm1, ymmword ptr [r9+128]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+96]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm1, ymm1, ymm7
	vpsubw ymm11, ymm8, ymm5
	vpaddw ymm5, ymm5, ymm8
	vpmullw ymm8, ymm11, ymmword ptr [r9+128]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+96]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm11, ymm11, ymm8
	vpsubw ymm3, ymm13, ymm10
	vpaddw ymm10, ymm10, ymm13
	vpmullw ymm13, ymm3, ymmword ptr [r9+128]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+96]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm6, ymm0, ymm12
	vpaddw ymm12, ymm12, ymm0
	vpmullw ymm0, ymm6, ymmword ptr [r9+128]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+96]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm6, ymm6, ymm0
	vpmullw ymm2, ymm14, ymmword ptr [r9+4544]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+4512]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm14, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+256], ymm14
	vmovdqu ymmword ptr [rdi+288], ymm5
	vmovdqu ymmword ptr [rdi+320], ymm10
	vmovdqu ymmword ptr [rdi+352], ymm12
	vmovdqu ymmword ptr [rdi+384], ymm1
	vmovdqu ymmword ptr [rdi+416], ymm11
	vmovdqu ymmword ptr [rdi+448], ymm3
	vmovdqu ymmword ptr [rdi+480], ymm6
	vmovdqu ymm14, ymmword ptr [r9+5536]
	vmovdqu ymm0, ymmword ptr [rdi+0]
	vmovdqu ymm1, ymmword ptr [rdi+256]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+0], ymm0
	vmovdqu ymmword ptr [rdi+256], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+32]
	vmovdqu ymm1, ymmword ptr [rdi+288]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+32], ymm0
	vmovdqu ymmword ptr [rdi+288], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+64]
	vmovdqu ymm1, ymmword ptr [rdi+320]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+64], ymm0
	vmovdqu ymmword ptr [rdi+320], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+96]
	vmovdqu ymm1, ymmword ptr [rdi+352]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+96], ymm0
	vmovdqu ymmword ptr [rdi+352], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+128]
	vmovdqu ymm1, ymmword ptr [rdi+384]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+128], ymm0
	vmovdqu ymmword ptr [rdi+384], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+160]
	vmovdqu ymm1, ymmword ptr [rdi+416]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+160], ymm0
	vmovdqu ymmword ptr [rdi+416], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+192]
	vmovdqu ymm1, ymmword ptr [rdi+448]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+192], ymm0
	vmovdqu ymmword ptr [rdi+448], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+224]
	vmovdqu ymm1, ymmword ptr [rdi+480]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+224], ymm0
	vmovdqu ymmword ptr [rdi+480], ymm2
	vmovdqu ymm5, ymmword ptr [r9+6304]
	vmovdqu ymm6, ymmword ptr [r9+6240]
	vmovdqu ymm7, ymmword ptr [r9+6272]
	vmovdqu ymm8, ymmword ptr [r9+6336]
	vmovdqu ymm9, ymmword ptr [r9+6368]
	mov ecx, 8
.Lvgproto13:
	vbroadcasti128 ymm0, xmmword ptr [r11+0]
	vpshufb ymm0, ymm0, ymm5
	vpand ymm0, ymm0, ymm6
	vpmullw ymm0, ymm0, ymm7
	vpmulhrsw ymm0, ymm0, ymm15
	vmovdqu ymm2, ymmword ptr [rdi+0]
	vpsraw ymm3, ymm2, 15
	vpand ymm3, ymm3, ymm15
	vpaddw ymm2, ymm2, ymm3
	vpsubw ymm0, ymm0, ymm2
	vpsraw ymm3, ymm0, 15
	vpand ymm3, ymm3, ymm15
	vpaddw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm8, ymm0
	vpsubw ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm3
	vpsraw ymm0, ymm0, 15
	vbroadcasti128 ymm1, xmmword ptr [r11+0]
	vpsrldq ymm1, ymm1, 8
	vpshufb ymm1, ymm1, ymm5
	vpand ymm1, ymm1, ymm6
	vpmullw ymm1, ymm1, ymm7
	vpmulhrsw ymm1, ymm1, ymm15
	vmovdqu ymm2, ymmword ptr [rdi+32]
	vpsraw ymm3, ymm2, 15
	vpand ymm3, ymm3, ymm15
	vpaddw ymm2, ymm2, ymm3
	vpsubw ymm1, ymm1, ymm2
	vpsraw ymm3, ymm1, 15
	vpand ymm3, ymm3, ymm15
	vpaddw ymm1, ymm1, ymm3
	vpsubw ymm3, ymm8, ymm1
	vpsubw ymm1, ymm1, ymm9
	vpand ymm1, ymm1, ymm3
	vpsraw ymm1, ymm1, 15
	vpacksswb ymm0, ymm0, ymm1
	vpermq ymm0, ymm0, 216
	vpmovmskb eax, ymm0
	mov [rdx], eax
	add r11, 16
	add rdi, 64
	add rdx, 4
	sub ecx, 1
	jne .Lvgproto13
	vzeroupper
	ret

.globl vgp_kgntt768_y
.hidden vgp_kgntt768_y
vgp_kgntt768_y:
	lea r9, [rip+vg_proto_tbl]
	vmovdqu ymm15, ymmword ptr [r9+0]
	mov r11, rsi
	mov eax, 3
.Lvgproto14:
	vmovdqu ymm0, ymmword ptr [rcx+0]
	vmovdqu ymm1, ymmword ptr [rcx+256]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+0], ymm0
	vmovdqu ymmword ptr [rsi+256], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+32]
	vmovdqu ymm1, ymmword ptr [rcx+288]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+32], ymm0
	vmovdqu ymmword ptr [rsi+288], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+64]
	vmovdqu ymm1, ymmword ptr [rcx+320]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+64], ymm0
	vmovdqu ymmword ptr [rsi+320], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+96]
	vmovdqu ymm1, ymmword ptr [rcx+352]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+96], ymm0
	vmovdqu ymmword ptr [rsi+352], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+128]
	vmovdqu ymm1, ymmword ptr [rcx+384]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+128], ymm0
	vmovdqu ymmword ptr [rsi+384], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+160]
	vmovdqu ymm1, ymmword ptr [rcx+416]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+160], ymm0
	vmovdqu ymmword ptr [rsi+416], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+192]
	vmovdqu ymm1, ymmword ptr [rcx+448]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+192], ymm0
	vmovdqu ymmword ptr [rsi+448], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+224]
	vmovdqu ymm1, ymmword ptr [rcx+480]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+224], ymm0
	vmovdqu ymmword ptr [rsi+480], ymm3
	vmovdqu ymm0, ymmword ptr [rsi+0]
	vmovdqu ymm1, ymmword ptr [rsi+32]
	vmovdqu ymm2, ymmword ptr [rsi+64]
	vmovdqu ymm3, ymmword ptr [rsi+96]
	vmovdqu ymm4, ymmword ptr [rsi+128]
	vmovdqu ymm5, ymmword ptr [rsi+160]
	vmovdqu ymm6, ymmword ptr [rsi+192]
	vmovdqu ymm7, ymmword ptr [rsi+224]
	vpmullw ymm8, ymm4, ymmword ptr [r9+128]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+96]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+128]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+96]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+128]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+96]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+128]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+96]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+192]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+160]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+192]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+160]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+256]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+224]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+256]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+224]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+320]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+288]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+384]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+352]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+448]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+416]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+512]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+480]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+576]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+544]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+640]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+608]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+704]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+672]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+768]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+736]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+832]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+800]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+896]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+864]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+960]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+928]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+1024]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+992]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+1088]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1056]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+1152]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1120]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+1216]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1184]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+1280]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1248]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+1344]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1312]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+0], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+512], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+1504]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1472]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [rsi+32], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+544], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+1568]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1536]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [rsi+64], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+576], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+1632]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1600]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [rsi+96], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+608], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+1696]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+1664]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [rsi+128], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+640], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+1760]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+1728]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [rsi+160], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+672], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+1824]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+1792]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [rsi+192], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+704], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+1888]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1856]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+224], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+736], ymm5
	vmovdqu ymm0, ymmword ptr [rsi+256]
	vmovdqu ymm1, ymmword ptr [rsi+288]
	vmovdqu ymm2, ymmword ptr [rsi+320]
	vmovdqu ymm3, ymmword ptr [rsi+352]
	vmovdqu ymm4, ymmword ptr [rsi+384]
	vmovdqu ymm5, ymmword ptr [rsi+416]
	vmovdqu ymm6, ymmword ptr [rsi+448]
	vmovdqu ymm7, ymmword ptr [rsi+480]
	vpmullw ymm8, ymm4, ymmword ptr [r9+1952]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1920]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+1952]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1920]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+1952]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1920]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+1952]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1920]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+2016]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1984]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+2016]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1984]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+2080]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2048]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+2080]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+2048]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+2144]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2112]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+2208]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+2176]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+2272]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2240]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+2336]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+2304]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+2400]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+2368]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+2464]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+2432]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+2528]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+2496]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+2592]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+2560]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+2656]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2624]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+2720]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2688]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+2784]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2752]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+2848]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+2816]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+2912]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+2880]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+2976]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+2944]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+3040]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3008]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+3104]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3072]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+3168]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3136]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+256], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+768], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+3232]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+3200]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [rsi+288], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+800], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+3296]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3264]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [rsi+320], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+832], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+3360]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3328]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [rsi+352], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+864], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+3424]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+3392]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [rsi+384], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+896], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+3488]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+3456]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [rsi+416], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+928], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+3552]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+3520]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [rsi+448], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+960], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+3616]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3584]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+480], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+992], ymm5
	add rcx, 512
	add rsi, 1024
	sub eax, 1
	jne .Lvgproto14
	mov eax, 3
.Lvgproto15:
	vmovdqu ymm0, ymmword ptr [rcx+0]
	vmovdqu ymm1, ymmword ptr [rcx+256]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+0], ymm0
	vmovdqu ymmword ptr [rdx+256], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+32]
	vmovdqu ymm1, ymmword ptr [rcx+288]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+32], ymm0
	vmovdqu ymmword ptr [rdx+288], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+64]
	vmovdqu ymm1, ymmword ptr [rcx+320]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+64], ymm0
	vmovdqu ymmword ptr [rdx+320], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+96]
	vmovdqu ymm1, ymmword ptr [rcx+352]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+96], ymm0
	vmovdqu ymmword ptr [rdx+352], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+128]
	vmovdqu ymm1, ymmword ptr [rcx+384]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+128], ymm0
	vmovdqu ymmword ptr [rdx+384], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+160]
	vmovdqu ymm1, ymmword ptr [rcx+416]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+160], ymm0
	vmovdqu ymmword ptr [rdx+416], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+192]
	vmovdqu ymm1, ymmword ptr [rcx+448]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+192], ymm0
	vmovdqu ymmword ptr [rdx+448], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+224]
	vmovdqu ymm1, ymmword ptr [rcx+480]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+224], ymm0
	vmovdqu ymmword ptr [rdx+480], ymm3
	vmovdqu ymm0, ymmword ptr [rdx+0]
	vmovdqu ymm1, ymmword ptr [rdx+32]
	vmovdqu ymm2, ymmword ptr [rdx+64]
	vmovdqu ymm3, ymmword ptr [rdx+96]
	vmovdqu ymm4, ymmword ptr [rdx+128]
	vmovdqu ymm5, ymmword ptr [rdx+160]
	vmovdqu ymm6, ymmword ptr [rdx+192]
	vmovdqu ymm7, ymmword ptr [rdx+224]
	vpmullw ymm8, ymm4, ymmword ptr [r9+128]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+96]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+128]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+96]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+128]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+96]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+128]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+96]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+192]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+160]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+192]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+160]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+256]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+224]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+256]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+224]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+320]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+288]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+384]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+352]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+448]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+416]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+512]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+480]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+576]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+544]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+640]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+608]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+704]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+672]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+768]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+736]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+832]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+800]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+896]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+864]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+960]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+928]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+1024]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+992]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+1088]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1056]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+1152]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1120]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+1216]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1184]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+1280]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1248]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqu ymmword ptr [rdx+0], ymm6
	vmovdqu ymmword ptr [rdx+32], ymm11
	vmovdqu ymmword ptr [rdx+64], ymm7
	vmovdqu ymmword ptr [rdx+96], ymm13
	vmovdqu ymmword ptr [rdx+128], ymm2
	vmovdqu ymmword ptr [rdx+160], ymm4
	vmovdqu ymmword ptr [rdx+192], ymm10
	vmovdqu ymmword ptr [rdx+224], ymm5
	vmovdqu ymm0, ymmword ptr [rdx+256]
	vmovdqu ymm1, ymmword ptr [rdx+288]
	vmovdqu ymm2, ymmword ptr [rdx+320]
	vmovdqu ymm3, ymmword ptr [rdx+352]
	vmovdqu ymm4, ymmword ptr [rdx+384]
	vmovdqu ymm5, ymmword ptr [rdx+416]
	vmovdqu ymm6, ymmword ptr [rdx+448]
	vmovdqu ymm7, ymmword ptr [rdx+480]
	vpmullw ymm8, ymm4, ymmword ptr [r9+1952]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1920]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+1952]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1920]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+1952]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1920]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+1952]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1920]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+2016]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1984]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+2016]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1984]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+2080]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2048]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+2080]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+2048]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+2144]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2112]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+2208]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+2176]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+2272]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2240]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+2336]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+2304]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+2400]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+2368]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+2464]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+2432]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+2528]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+2496]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+2592]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+2560]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+2656]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2624]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+2720]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2688]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+2784]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2752]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+2848]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+2816]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+2912]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+2880]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+2976]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+2944]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+3040]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3008]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+3104]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3072]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqu ymmword ptr [rdx+256], ymm6
	vmovdqu ymmword ptr [rdx+288], ymm11
	vmovdqu ymmword ptr [rdx+320], ymm7
	vmovdqu ymmword ptr [rdx+352], ymm13
	vmovdqu ymmword ptr [rdx+384], ymm2
	vmovdqu ymmword ptr [rdx+416], ymm4
	vmovdqu ymmword ptr [rdx+448], ymm10
	vmovdqu ymmword ptr [rdx+480], ymm5
	add rcx, 512
	add rdx, 1024
	sub eax, 1
	jne .Lvgproto15
	vmovdqu ymm12, ymmword ptr [r9+6400]
	vmovdqu ymm11, ymmword ptr [r9+3808]
	vmovdqu ymm10, ymmword ptr [r9+6432]
	vmovdqu ymm9, ymmword ptr [r9+6464]
	vmovdqu ymm8, ymmword ptr [r9+1440]
	mov eax, 3
.Lvgproto16:
	mov ecx, 16
.Lvgproto17:
	vmovdqu ymm0, ymmword ptr [r11+512]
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
	vmovdqu xmmword ptr [rdi], xmm0
	vmovdqu xmmword ptr [rdi+8], xmm1
	add rdi, 24
	add r11, 32
	sub ecx, 1
	jne .Lvgproto17
	add r11, 512
	sub eax, 1
	jne .Lvgproto16
	vzeroupper
	ret

.globl vgp_kgrow768_y
.hidden vgp_kgrow768_y
vgp_kgrow768_y:
	mov r11, rcx
	lea r9, [rip+vg_proto_tbl]
	vmovdqu ymm15, ymmword ptr [r9+0]
	vmovdqu ymm13, ymmword ptr [r9+3808]
	vmovdqu ymm14, ymmword ptr [r9+3840]
	vmovdqu ymm12, ymmword ptr [r9+4512]
	vmovdqu ymm11, ymmword ptr [r9+4544]
	vmovdqu ymm10, ymmword ptr [r9+6432]
	vmovdqu ymm9, ymmword ptr [r9+6464]
	xor eax, eax
	mov ecx, 16
.Lvgproto18:
	vmovdqu ymm0, ymmword ptr [rsi+rax+0]
	vpmaddwd ymm3, ymm0, ymmword ptr [rdx+2*0+rax+0]
	vpmaddwd ymm4, ymm0, ymmword ptr [rdx+2*0+rax+0+512]
	vmovdqu ymm0, ymmword ptr [rsi+rax+512]
	vpmaddwd ymm1, ymm0, ymmword ptr [rdx+2*0+rax+1024]
	vpmaddwd ymm2, ymm0, ymmword ptr [rdx+2*0+rax+1024+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, ymmword ptr [rsi+rax+1024]
	vpmaddwd ymm1, ymm0, ymmword ptr [rdx+2*0+rax+2048]
	vpmaddwd ymm2, ymm0, ymmword ptr [rdx+2*0+rax+2048+512]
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
	vpaddw ymm0, ymm0, ymmword ptr [r11+rax]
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
	vmovdqu xmmword ptr [rdi], xmm0
	vmovdqu xmmword ptr [rdi+8], xmm1
	add rdi, 24
	add rax, 32
	sub ecx, 1
	jne .Lvgproto18
	vzeroupper
	ret

.globl vgp_enc1024_y
.hidden vgp_enc1024_y
vgp_enc1024_y:
	mov r10, r9
	lea r9, [rip+vg_proto_tbl]
	vmovdqu ymm15, ymmword ptr [r9+0]
	mov [r10+16000], rbx
	mov [r10+16008], rbp
	mov rbx, r10
	mov rbp, rcx
	mov r11, rdi
	lea rdi, [rcx+4096]
	vmovdqu ymm5, ymmword ptr [r9+3648]
	vmovdqu ymm6, ymmword ptr [r9+3680]
	vbroadcasti128 ymm4, xmmword ptr [r8]
	vbroadcasti128 ymm3, xmmword ptr [r8+16]
	vmovdqu ymm7, ymmword ptr [r9+3712]
	vmovdqu ymm8, ymmword ptr [r9+3744]
	mov rax, rdi
	mov ecx, 8
.Lvgproto19:
	vpshufb ymm0, ymm4, ymm7
	vpand ymm0, ymm0, ymm5
	vpmullw ymm0, ymm0, ymmword ptr [r9+3776]
	vpsraw ymm0, ymm0, 15
	vpand ymm0, ymm0, ymm6
	vpaddw ymm0, ymm0, ymmword ptr [rax]
	vmovdqu ymmword ptr [rax], ymm0
	vpaddw ymm7, ymm7, ymm8
	add rax, 32
	sub ecx, 1
	jne .Lvgproto19
	vmovdqu ymm7, ymmword ptr [r9+3712]
	mov ecx, 8
.Lvgproto20:
	vpshufb ymm0, ymm3, ymm7
	vpand ymm0, ymm0, ymm5
	vpmullw ymm0, ymm0, ymmword ptr [r9+3776]
	vpsraw ymm0, ymm0, 15
	vpand ymm0, ymm0, ymm6
	vpaddw ymm0, ymm0, ymmword ptr [rax]
	vmovdqu ymmword ptr [rax], ymm0
	vpaddw ymm7, ymm7, ymm8
	add rax, 32
	sub ecx, 1
	jne .Lvgproto20
	mov rcx, rbp
	mov r8, r10
	mov eax, 4
.Lvgproto21:
	vmovdqu ymm0, ymmword ptr [rcx+0]
	vmovdqu ymm1, ymmword ptr [rcx+256]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+0], ymm0
	vmovdqu ymmword ptr [r8+256], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+32]
	vmovdqu ymm1, ymmword ptr [rcx+288]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+32], ymm0
	vmovdqu ymmword ptr [r8+288], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+64]
	vmovdqu ymm1, ymmword ptr [rcx+320]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+64], ymm0
	vmovdqu ymmword ptr [r8+320], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+96]
	vmovdqu ymm1, ymmword ptr [rcx+352]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+96], ymm0
	vmovdqu ymmword ptr [r8+352], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+128]
	vmovdqu ymm1, ymmword ptr [rcx+384]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+128], ymm0
	vmovdqu ymmword ptr [r8+384], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+160]
	vmovdqu ymm1, ymmword ptr [rcx+416]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+160], ymm0
	vmovdqu ymmword ptr [r8+416], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+192]
	vmovdqu ymm1, ymmword ptr [rcx+448]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+192], ymm0
	vmovdqu ymmword ptr [r8+448], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+224]
	vmovdqu ymm1, ymmword ptr [rcx+480]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+224], ymm0
	vmovdqu ymmword ptr [r8+480], ymm3
	vmovdqu ymm0, ymmword ptr [r8+0]
	vmovdqu ymm1, ymmword ptr [r8+32]
	vmovdqu ymm2, ymmword ptr [r8+64]
	vmovdqu ymm3, ymmword ptr [r8+96]
	vmovdqu ymm4, ymmword ptr [r8+128]
	vmovdqu ymm5, ymmword ptr [r8+160]
	vmovdqu ymm6, ymmword ptr [r8+192]
	vmovdqu ymm7, ymmword ptr [r8+224]
	vpmullw ymm8, ymm4, ymmword ptr [r9+128]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+96]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+128]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+96]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+128]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+96]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+128]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+96]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+192]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+160]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+192]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+160]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+256]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+224]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+256]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+224]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+320]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+288]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+384]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+352]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+448]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+416]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+512]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+480]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+576]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+544]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+640]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+608]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+704]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+672]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+768]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+736]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+832]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+800]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+896]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+864]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+960]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+928]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+1024]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+992]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+1088]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1056]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+1152]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1120]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+1216]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1184]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+1280]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1248]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+1344]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1312]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [r8+0], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+512], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+1504]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1472]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [r8+32], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+544], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+1568]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1536]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [r8+64], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+576], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+1632]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1600]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [r8+96], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+608], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+1696]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+1664]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [r8+128], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+640], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+1760]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+1728]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [r8+160], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+672], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+1824]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+1792]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [r8+192], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+704], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+1888]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1856]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [r8+224], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+736], ymm5
	vmovdqu ymm0, ymmword ptr [r8+256]
	vmovdqu ymm1, ymmword ptr [r8+288]
	vmovdqu ymm2, ymmword ptr [r8+320]
	vmovdqu ymm3, ymmword ptr [r8+352]
	vmovdqu ymm4, ymmword ptr [r8+384]
	vmovdqu ymm5, ymmword ptr [r8+416]
	vmovdqu ymm6, ymmword ptr [r8+448]
	vmovdqu ymm7, ymmword ptr [r8+480]
	vpmullw ymm8, ymm4, ymmword ptr [r9+1952]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1920]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+1952]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1920]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+1952]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1920]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+1952]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1920]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+2016]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1984]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+2016]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1984]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+2080]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2048]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+2080]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+2048]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+2144]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2112]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+2208]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+2176]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+2272]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2240]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+2336]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+2304]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+2400]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+2368]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+2464]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+2432]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+2528]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+2496]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+2592]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+2560]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+2656]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2624]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+2720]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2688]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+2784]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2752]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+2848]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+2816]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+2912]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+2880]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+2976]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+2944]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+3040]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3008]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+3104]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3072]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+3168]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3136]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [r8+256], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+768], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+3232]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+3200]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [r8+288], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+800], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+3296]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3264]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [r8+320], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+832], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+3360]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3328]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [r8+352], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+864], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+3424]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+3392]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [r8+384], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+896], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+3488]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+3456]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [r8+416], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+928], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+3552]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+3520]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [r8+448], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+960], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+3616]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3584]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [r8+480], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+992], ymm5
	add rcx, 512
	add r8, 1024
	sub eax, 1
	jne .Lvgproto21
	mov r8, r10
	lea rdi, [r10+4096]
	vmovdqu ymm13, ymmword ptr [r9+3808]
	vmovdqu ymm14, ymmword ptr [r9+3840]
	vmovdqu ymm5, ymmword ptr [r9+3872]
	vmovdqu ymm6, ymmword ptr [r9+3904]
	xor eax, eax
	mov ecx, 16
.Lvgproto22:
	vmovdqu ymm0, ymmword ptr [rdx+0]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm5
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm6
	vpsubw ymm0, ymm0, ymm15
	vpmaddwd ymm3, ymm0, ymmword ptr [r8+rax+0]
	vpmaddwd ymm4, ymm0, ymmword ptr [r8+rax+0+512]
	vmovdqu ymm0, ymmword ptr [rdx+376]
	vpermq ymm0, ymm0, 233
	vpshufb ymm0, ymm0, ymm5
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm6
	vpsubw ymm0, ymm0, ymm15
	vpmaddwd ymm1, ymm0, ymmword ptr [r8+rax+1024]
	vpmaddwd ymm2, ymm0, ymmword ptr [r8+rax+1024+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, ymmword ptr [rdx+760]
	vpermq ymm0, ymm0, 233
	vpshufb ymm0, ymm0, ymm5
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm6
	vpsubw ymm0, ymm0, ymm15
	vpmaddwd ymm1, ymm0, ymmword ptr [r8+rax+2048]
	vpmaddwd ymm2, ymm0, ymmword ptr [r8+rax+2048+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, ymmword ptr [rdx+1144]
	vpermq ymm0, ymm0, 233
	vpshufb ymm0, ymm0, ymm5
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm6
	vpsubw ymm0, ymm0, ymm15
	vpmaddwd ymm1, ymm0, ymmword ptr [r8+rax+3072]
	vpmaddwd ymm2, ymm0, ymmword ptr [r8+rax+3072+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vpmullw ymm1, ymm3, ymm13
	vpmullw ymm2, ymm4, ymm13
	vpmaddwd ymm1, ymm1, ymm14
	vpmaddwd ymm2, ymm2, ymm14
	vpsubd ymm3, ymm3, ymm1
	vpsubd ymm4, ymm4, ymm2
	vpsrld ymm3, ymm3, 16
	vpblendw ymm3, ymm3, ymm4, 170
	vmovdqu ymmword ptr [rdi+rax], ymm3
	add rax, 32
	add rdx, 24
	sub ecx, 1
	jne .Lvgproto22
	add rdi, 512
	mov r10d, 4
.Lvgproto23:
	xor eax, eax
	mov ecx, 16
.Lvgproto24:
	vmovdqu ymm0, ymmword ptr [rsi+rax+0]
	vpmaddwd ymm3, ymm0, ymmword ptr [r8+2*0+rax+0]
	vpmaddwd ymm4, ymm0, ymmword ptr [r8+2*0+rax+0+512]
	vmovdqu ymm0, ymmword ptr [rsi+rax+2048]
	vpmaddwd ymm1, ymm0, ymmword ptr [r8+2*0+rax+1024]
	vpmaddwd ymm2, ymm0, ymmword ptr [r8+2*0+rax+1024+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, ymmword ptr [rsi+rax+4096]
	vpmaddwd ymm1, ymm0, ymmword ptr [r8+2*0+rax+2048]
	vpmaddwd ymm2, ymm0, ymmword ptr [r8+2*0+rax+2048+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, ymmword ptr [rsi+rax+6144]
	vpmaddwd ymm1, ymm0, ymmword ptr [r8+2*0+rax+3072]
	vpmaddwd ymm2, ymm0, ymmword ptr [r8+2*0+rax+3072+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vpmullw ymm1, ymm3, ymm13
	vpmullw ymm2, ymm4, ymm13
	vpmaddwd ymm1, ymm1, ymm14
	vpmaddwd ymm2, ymm2, ymm14
	vpsubd ymm3, ymm3, ymm1
	vpsubd ymm4, ymm4, ymm2
	vpsrld ymm3, ymm3, 16
	vpblendw ymm3, ymm3, ymm4, 170
	vmovdqu ymmword ptr [rdi+rax], ymm3
	add rax, 32
	sub ecx, 1
	jne .Lvgproto24
	add rdi, 512
	add rsi, 512
	sub r10d, 1
	jne .Lvgproto23
	sub rdi, 2560
	mov eax, 5
.Lvgproto25:
	vmovdqu ymm0, ymmword ptr [rdi+0]
	vmovdqu ymm1, ymmword ptr [rdi+32]
	vmovdqu ymm2, ymmword ptr [rdi+64]
	vmovdqu ymm3, ymmword ptr [rdi+96]
	vmovdqu ymm4, ymmword ptr [rdi+128]
	vmovdqu ymm5, ymmword ptr [rdi+160]
	vmovdqu ymm6, ymmword ptr [rdi+192]
	vmovdqu ymm7, ymmword ptr [rdi+224]
	vpsllq ymm8, ymm1, 32
	vpblendd ymm8, ymm0, ymm8, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm1, ymm0, ymm1, 170
	vpsubw ymm9, ymm1, ymm8
	vpaddw ymm8, ymm8, ymm1
	vpmullw ymm1, ymm9, ymmword ptr [r9+3968]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+3936]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm9, ymm9, ymm1
	vpsllq ymm10, ymm3, 32
	vpblendd ymm10, ymm2, ymm10, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpsubw ymm11, ymm3, ymm10
	vpaddw ymm10, ymm10, ymm3
	vpmullw ymm3, ymm11, ymmword ptr [r9+4032]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+4000]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm11, ymm11, ymm3
	vpsllq ymm12, ymm5, 32
	vpblendd ymm12, ymm4, ymm12, 170
	vpsrlq ymm4, ymm4, 32
	vpblendd ymm5, ymm4, ymm5, 170
	vpsubw ymm13, ymm5, ymm12
	vpaddw ymm12, ymm12, ymm5
	vpmullw ymm5, ymm13, ymmword ptr [r9+4096]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+4064]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm13, ymm13, ymm5
	vpsllq ymm14, ymm7, 32
	vpblendd ymm14, ymm6, ymm14, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm7, ymm6, ymm7, 170
	vpsubw ymm0, ymm7, ymm14
	vpaddw ymm14, ymm14, ymm7
	vpmullw ymm7, ymm0, ymmword ptr [r9+4160]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+4128]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm0, ymm0, ymm7
	vpunpcklqdq ymm1, ymm8, ymm9
	vpunpckhqdq ymm9, ymm8, ymm9
	vpsubw ymm2, ymm9, ymm1
	vpaddw ymm1, ymm1, ymm9
	vpmullw ymm9, ymm2, ymmword ptr [r9+4224]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+4192]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm2, ymm2, ymm9
	vpunpcklqdq ymm3, ymm10, ymm11
	vpunpckhqdq ymm11, ymm10, ymm11
	vpsubw ymm4, ymm11, ymm3
	vpaddw ymm3, ymm3, ymm11
	vpmullw ymm11, ymm4, ymmword ptr [r9+4288]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+4256]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm4, ymm4, ymm11
	vpunpcklqdq ymm5, ymm12, ymm13
	vpunpckhqdq ymm13, ymm12, ymm13
	vpsubw ymm6, ymm13, ymm5
	vpaddw ymm5, ymm5, ymm13
	vpmullw ymm13, ymm6, ymmword ptr [r9+4352]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+4320]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm6, ymm6, ymm13
	vpunpcklqdq ymm7, ymm14, ymm0
	vpunpckhqdq ymm0, ymm14, ymm0
	vpsubw ymm8, ymm0, ymm7
	vpaddw ymm7, ymm7, ymm0
	vpmullw ymm0, ymm8, ymmword ptr [r9+4416]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+4384]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm8, ymm8, ymm0
	vperm2i128 ymm9, ymm1, ymm2, 32
	vperm2i128 ymm2, ymm1, ymm2, 49
	vpsubw ymm10, ymm2, ymm9
	vpaddw ymm9, ymm9, ymm2
	vpmullw ymm2, ymm10, ymmword ptr [r9+4480]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+4448]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm10, ymm10, ymm2
	vpmullw ymm11, ymm9, ymmword ptr [r9+4544]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+4512]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm9, ymm9, ymm11
	vperm2i128 ymm12, ymm3, ymm4, 32
	vperm2i128 ymm4, ymm3, ymm4, 49
	vpsubw ymm13, ymm4, ymm12
	vpaddw ymm12, ymm12, ymm4
	vpmullw ymm4, ymm13, ymmword ptr [r9+4608]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+4576]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm13, ymm13, ymm4
	vpmullw ymm14, ymm12, ymmword ptr [r9+4544]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+4512]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm12, ymm12, ymm14
	vperm2i128 ymm0, ymm5, ymm6, 32
	vperm2i128 ymm6, ymm5, ymm6, 49
	vpsubw ymm1, ymm6, ymm0
	vpaddw ymm0, ymm0, ymm6
	vpmullw ymm6, ymm1, ymmword ptr [r9+4672]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+4640]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm1, ymm1, ymm6
	vpmullw ymm2, ymm0, ymmword ptr [r9+4544]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+4512]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm0, ymm0, ymm2
	vperm2i128 ymm11, ymm7, ymm8, 32
	vperm2i128 ymm8, ymm7, ymm8, 49
	vpsubw ymm3, ymm8, ymm11
	vpaddw ymm11, ymm11, ymm8
	vpmullw ymm8, ymm3, ymmword ptr [r9+4736]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+4704]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm3, ymm3, ymm8
	vpmullw ymm4, ymm11, ymmword ptr [r9+4544]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+4512]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsllq ymm14, ymm10, 32
	vpblendd ymm14, ymm9, ymm14, 170
	vpsrlq ymm9, ymm9, 32
	vpblendd ymm10, ymm9, ymm10, 170
	vpsubw ymm5, ymm10, ymm14
	vpaddw ymm14, ymm14, ymm10
	vpmullw ymm10, ymm5, ymmword ptr [r9+2336]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+2304]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsllq ymm6, ymm13, 32
	vpblendd ymm6, ymm12, ymm6, 170
	vpsrlq ymm12, ymm12, 32
	vpblendd ymm13, ymm12, ymm13, 170
	vpsubw ymm2, ymm13, ymm6
	vpaddw ymm6, ymm6, ymm13
	vpmullw ymm13, ymm2, ymmword ptr [r9+2272]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+2240]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm2, ymm2, ymm13
	vpsllq ymm7, ymm1, 32
	vpblendd ymm7, ymm0, ymm7, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm1, ymm0, ymm1, 170
	vpsubw ymm8, ymm1, ymm7
	vpaddw ymm7, ymm7, ymm1
	vpmullw ymm1, ymm8, ymmword ptr [r9+2208]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+2176]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm8, ymm8, ymm1
	vpsllq ymm4, ymm3, 32
	vpblendd ymm4, ymm11, ymm4, 170
	vpsrlq ymm11, ymm11, 32
	vpblendd ymm3, ymm11, ymm3, 170
	vpsubw ymm9, ymm3, ymm4
	vpaddw ymm4, ymm4, ymm3
	vpmullw ymm3, ymm9, ymmword ptr [r9+2144]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2112]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm9, ymm9, ymm3
	vpsubw ymm10, ymm6, ymm14
	vpaddw ymm14, ymm14, ymm6
	vpmullw ymm6, ymm10, ymmword ptr [r9+2080]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2048]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm10, ymm10, ymm6
	vpsubw ymm12, ymm2, ymm5
	vpaddw ymm5, ymm5, ymm2
	vpmullw ymm2, ymm12, ymmword ptr [r9+2080]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+2048]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm12, ymm12, ymm2
	vpsubw ymm13, ymm4, ymm7
	vpaddw ymm7, ymm7, ymm4
	vpmullw ymm4, ymm13, ymmword ptr [r9+2016]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1984]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm13, ymm13, ymm4
	vpsubw ymm0, ymm9, ymm8
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm9, ymm0, ymmword ptr [r9+2016]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+1984]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm0, ymm0, ymm9
	vpsubw ymm1, ymm7, ymm14
	vpaddw ymm14, ymm14, ymm7
	vpmullw ymm7, ymm1, ymmword ptr [r9+1952]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+1920]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm1, ymm1, ymm7
	vpsubw ymm11, ymm8, ymm5
	vpaddw ymm5, ymm5, ymm8
	vpmullw ymm8, ymm11, ymmword ptr [r9+1952]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1920]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm11, ymm11, ymm8
	vpsubw ymm3, ymm13, ymm10
	vpaddw ymm10, ymm10, ymm13
	vpmullw ymm13, ymm3, ymmword ptr [r9+1952]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1920]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm6, ymm0, ymm12
	vpaddw ymm12, ymm12, ymm0
	vpmullw ymm0, ymm6, ymmword ptr [r9+1952]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1920]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm6, ymm6, ymm0
	vpmullw ymm2, ymm14, ymmword ptr [r9+4544]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+4512]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm14, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+0], ymm14
	vmovdqu ymmword ptr [rdi+32], ymm5
	vmovdqu ymmword ptr [rdi+64], ymm10
	vmovdqu ymmword ptr [rdi+96], ymm12
	vmovdqu ymmword ptr [rdi+128], ymm1
	vmovdqu ymmword ptr [rdi+160], ymm11
	vmovdqu ymmword ptr [rdi+192], ymm3
	vmovdqu ymmword ptr [rdi+224], ymm6
	vmovdqu ymm0, ymmword ptr [rdi+256]
	vmovdqu ymm1, ymmword ptr [rdi+288]
	vmovdqu ymm2, ymmword ptr [rdi+320]
	vmovdqu ymm3, ymmword ptr [rdi+352]
	vmovdqu ymm4, ymmword ptr [rdi+384]
	vmovdqu ymm5, ymmword ptr [rdi+416]
	vmovdqu ymm6, ymmword ptr [rdi+448]
	vmovdqu ymm7, ymmword ptr [rdi+480]
	vpsllq ymm8, ymm1, 32
	vpblendd ymm8, ymm0, ymm8, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm1, ymm0, ymm1, 170
	vpsubw ymm9, ymm1, ymm8
	vpaddw ymm8, ymm8, ymm1
	vpmullw ymm1, ymm9, ymmword ptr [r9+4800]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+4768]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm9, ymm9, ymm1
	vpsllq ymm10, ymm3, 32
	vpblendd ymm10, ymm2, ymm10, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpsubw ymm11, ymm3, ymm10
	vpaddw ymm10, ymm10, ymm3
	vpmullw ymm3, ymm11, ymmword ptr [r9+4864]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+4832]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm11, ymm11, ymm3
	vpsllq ymm12, ymm5, 32
	vpblendd ymm12, ymm4, ymm12, 170
	vpsrlq ymm4, ymm4, 32
	vpblendd ymm5, ymm4, ymm5, 170
	vpsubw ymm13, ymm5, ymm12
	vpaddw ymm12, ymm12, ymm5
	vpmullw ymm5, ymm13, ymmword ptr [r9+4928]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+4896]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm13, ymm13, ymm5
	vpsllq ymm14, ymm7, 32
	vpblendd ymm14, ymm6, ymm14, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm7, ymm6, ymm7, 170
	vpsubw ymm0, ymm7, ymm14
	vpaddw ymm14, ymm14, ymm7
	vpmullw ymm7, ymm0, ymmword ptr [r9+4992]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+4960]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm0, ymm0, ymm7
	vpunpcklqdq ymm1, ymm8, ymm9
	vpunpckhqdq ymm9, ymm8, ymm9
	vpsubw ymm2, ymm9, ymm1
	vpaddw ymm1, ymm1, ymm9
	vpmullw ymm9, ymm2, ymmword ptr [r9+5056]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5024]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm2, ymm2, ymm9
	vpunpcklqdq ymm3, ymm10, ymm11
	vpunpckhqdq ymm11, ymm10, ymm11
	vpsubw ymm4, ymm11, ymm3
	vpaddw ymm3, ymm3, ymm11
	vpmullw ymm11, ymm4, ymmword ptr [r9+5120]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+5088]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm4, ymm4, ymm11
	vpunpcklqdq ymm5, ymm12, ymm13
	vpunpckhqdq ymm13, ymm12, ymm13
	vpsubw ymm6, ymm13, ymm5
	vpaddw ymm5, ymm5, ymm13
	vpmullw ymm13, ymm6, ymmword ptr [r9+5184]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+5152]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm6, ymm6, ymm13
	vpunpcklqdq ymm7, ymm14, ymm0
	vpunpckhqdq ymm0, ymm14, ymm0
	vpsubw ymm8, ymm0, ymm7
	vpaddw ymm7, ymm7, ymm0
	vpmullw ymm0, ymm8, ymmword ptr [r9+5248]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+5216]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm8, ymm8, ymm0
	vperm2i128 ymm9, ymm1, ymm2, 32
	vperm2i128 ymm2, ymm1, ymm2, 49
	vpsubw ymm10, ymm2, ymm9
	vpaddw ymm9, ymm9, ymm2
	vpmullw ymm2, ymm10, ymmword ptr [r9+5312]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+5280]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm10, ymm10, ymm2
	vpmullw ymm11, ymm9, ymmword ptr [r9+4544]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+4512]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm9, ymm9, ymm11
	vperm2i128 ymm12, ymm3, ymm4, 32
	vperm2i128 ymm4, ymm3, ymm4, 49
	vpsubw ymm13, ymm4, ymm12
	vpaddw ymm12, ymm12, ymm4
	vpmullw ymm4, ymm13, ymmword ptr [r9+5376]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+5344]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm13, ymm13, ymm4
	vpmullw ymm14, ymm12, ymmword ptr [r9+4544]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+4512]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm12, ymm12, ymm14
	vperm2i128 ymm0, ymm5, ymm6, 32
	vperm2i128 ymm6, ymm5, ymm6, 49
	vpsubw ymm1, ymm6, ymm0
	vpaddw ymm0, ymm0, ymm6
	vpmullw ymm6, ymm1, ymmword ptr [r9+5440]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+5408]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm1, ymm1, ymm6
	vpmullw ymm2, ymm0, ymmword ptr [r9+4544]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+4512]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm0, ymm0, ymm2
	vperm2i128 ymm11, ymm7, ymm8, 32
	vperm2i128 ymm8, ymm7, ymm8, 49
	vpsubw ymm3, ymm8, ymm11
	vpaddw ymm11, ymm11, ymm8
	vpmullw ymm8, ymm3, ymmword ptr [r9+5504]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+5472]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm3, ymm3, ymm8
	vpmullw ymm4, ymm11, ymmword ptr [r9+4544]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+4512]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsllq ymm14, ymm10, 32
	vpblendd ymm14, ymm9, ymm14, 170
	vpsrlq ymm9, ymm9, 32
	vpblendd ymm10, ymm9, ymm10, 170
	vpsubw ymm5, ymm10, ymm14
	vpaddw ymm14, ymm14, ymm10
	vpmullw ymm10, ymm5, ymmword ptr [r9+512]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+480]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsllq ymm6, ymm13, 32
	vpblendd ymm6, ymm12, ymm6, 170
	vpsrlq ymm12, ymm12, 32
	vpblendd ymm13, ymm12, ymm13, 170
	vpsubw ymm2, ymm13, ymm6
	vpaddw ymm6, ymm6, ymm13
	vpmullw ymm13, ymm2, ymmword ptr [r9+448]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+416]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm2, ymm2, ymm13
	vpsllq ymm7, ymm1, 32
	vpblendd ymm7, ymm0, ymm7, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm1, ymm0, ymm1, 170
	vpsubw ymm8, ymm1, ymm7
	vpaddw ymm7, ymm7, ymm1
	vpmullw ymm1, ymm8, ymmword ptr [r9+384]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+352]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm8, ymm8, ymm1
	vpsllq ymm4, ymm3, 32
	vpblendd ymm4, ymm11, ymm4, 170
	vpsrlq ymm11, ymm11, 32
	vpblendd ymm3, ymm11, ymm3, 170
	vpsubw ymm9, ymm3, ymm4
	vpaddw ymm4, ymm4, ymm3
	vpmullw ymm3, ymm9, ymmword ptr [r9+320]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+288]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm9, ymm9, ymm3
	vpsubw ymm10, ymm6, ymm14
	vpaddw ymm14, ymm14, ymm6
	vpmullw ymm6, ymm10, ymmword ptr [r9+256]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+224]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm10, ymm10, ymm6
	vpsubw ymm12, ymm2, ymm5
	vpaddw ymm5, ymm5, ymm2
	vpmullw ymm2, ymm12, ymmword ptr [r9+256]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+224]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm12, ymm12, ymm2
	vpsubw ymm13, ymm4, ymm7
	vpaddw ymm7, ymm7, ymm4
	vpmullw ymm4, ymm13, ymmword ptr [r9+192]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+160]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm13, ymm13, ymm4
	vpsubw ymm0, ymm9, ymm8
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm9, ymm0, ymmword ptr [r9+192]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+160]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm0, ymm0, ymm9
	vpsubw ymm1, ymm7, ymm14
	vpaddw ymm14, ymm14, ymm7
	vpmullw ymm7, ymm1, ymmword ptr [r9+128]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+96]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm1, ymm1, ymm7
	vpsubw ymm11, ymm8, ymm5
	vpaddw ymm5, ymm5, ymm8
	vpmullw ymm8, ymm11, ymmword ptr [r9+128]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+96]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm11, ymm11, ymm8
	vpsubw ymm3, ymm13, ymm10
	vpaddw ymm10, ymm10, ymm13
	vpmullw ymm13, ymm3, ymmword ptr [r9+128]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+96]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm6, ymm0, ymm12
	vpaddw ymm12, ymm12, ymm0
	vpmullw ymm0, ymm6, ymmword ptr [r9+128]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+96]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm6, ymm6, ymm0
	vpmullw ymm2, ymm14, ymmword ptr [r9+4544]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+4512]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm14, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+256], ymm14
	vmovdqu ymmword ptr [rdi+288], ymm5
	vmovdqu ymmword ptr [rdi+320], ymm10
	vmovdqu ymmword ptr [rdi+352], ymm12
	vmovdqu ymmword ptr [rdi+384], ymm1
	vmovdqu ymmword ptr [rdi+416], ymm11
	vmovdqu ymmword ptr [rdi+448], ymm3
	vmovdqu ymmword ptr [rdi+480], ymm6
	vmovdqu ymm14, ymmword ptr [r9+5536]
	vmovdqu ymm0, ymmword ptr [rdi+0]
	vmovdqu ymm1, ymmword ptr [rdi+256]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+0], ymm0
	vmovdqu ymmword ptr [rdi+256], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+32]
	vmovdqu ymm1, ymmword ptr [rdi+288]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+32], ymm0
	vmovdqu ymmword ptr [rdi+288], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+64]
	vmovdqu ymm1, ymmword ptr [rdi+320]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+64], ymm0
	vmovdqu ymmword ptr [rdi+320], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+96]
	vmovdqu ymm1, ymmword ptr [rdi+352]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+96], ymm0
	vmovdqu ymmword ptr [rdi+352], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+128]
	vmovdqu ymm1, ymmword ptr [rdi+384]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+128], ymm0
	vmovdqu ymmword ptr [rdi+384], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+160]
	vmovdqu ymm1, ymmword ptr [rdi+416]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+160], ymm0
	vmovdqu ymmword ptr [rdi+416], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+192]
	vmovdqu ymm1, ymmword ptr [rdi+448]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+192], ymm0
	vmovdqu ymmword ptr [rdi+448], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+224]
	vmovdqu ymm1, ymmword ptr [rdi+480]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+224], ymm0
	vmovdqu ymmword ptr [rdi+480], ymm2
	add rdi, 512
	sub eax, 1
	jne .Lvgproto25
	sub rdi, 2048
	lea rdx, [rbp+2048]
	vmovdqu ymm12, ymmword ptr [r9+6496]
	vmovdqu ymm10, ymmword ptr [r9+6528]
	vmovdqu ymm11, ymmword ptr [r9+6560]
	vmovdqu ymm9, ymmword ptr [r9+5760]
	vmovdqu ymm8, ymmword ptr [r9+3808]
	vmovdqu ymm7, ymmword ptr [r9+6592]
	vmovdqu ymm6, ymmword ptr [r9+6624]
	vmovdqu ymm5, ymmword ptr [r9+6656]
	vmovdqu ymm4, ymmword ptr [r9+6688]
	mov ecx, 64
.Lvgproto26:
	vmovdqu ymm0, ymmword ptr [rdi]
	vpaddw ymm0, ymm0, ymmword ptr [rdx]
	vpaddw ymm0, ymm0, ymm12
	vpmullw ymm1, ymm0, ymm11
	vpmulhw ymm0, ymm0, ymm10
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm0, ymm0, ymm1
	vpsraw ymm1, ymm0, 15
	vpand ymm1, ymm1, ymm15
	vpaddw ymm0, ymm0, ymm1
	vpsubw ymm0, ymm9, ymm0
	vpmullw ymm0, ymm0, ymm8
	vpand ymm0, ymm0, ymm7
	vpmaddwd ymm0, ymm0, ymm6
	vpsllvd ymm0, ymm0, ymm5
	vpsrlq ymm0, ymm0, 10
	vpsrldq ymm1, ymm0, 8
	vpsllq ymm1, ymm1, 44
	vpsrlvq ymm0, ymm0, ymm4
	vpor ymm0, ymm0, ymm1
	vmovdqu xmmword ptr [r11], xmm0
	vextracti128 xmm0, ymm0, 1
	vmovdqu xmmword ptr [r11+11], xmm0
	add rdi, 32
	add rdx, 32
	add r11, 22
	sub ecx, 1
	jne .Lvgproto26
	sub rdi, 2560
	vmovdqu ymm12, ymmword ptr [r9+6720]
	vmovdqu ymm10, ymmword ptr [r9+6752]
	vmovdqu ymm11, ymmword ptr [r9+6784]
	vmovdqu ymm9, ymmword ptr [r9+5760]
	vmovdqu ymm8, ymmword ptr [r9+3808]
	vmovdqu ymm7, ymmword ptr [r9+6816]
	vmovdqu ymm6, ymmword ptr [r9+6848]
	vmovdqu ymm5, ymmword ptr [r9+6880]
	vmovdqu ymm4, ymmword ptr [r9+6688]
	mov ecx, 8
.Lvgproto27:
	vmovdqu ymm0, ymmword ptr [rdi+0]
	vpaddw ymm0, ymm0, ymmword ptr [rdx+0]
	vpaddw ymm0, ymm0, ymm12
	vpmullw ymm2, ymm0, ymm11
	vpmulhw ymm0, ymm0, ymm10
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm0, ymm0, ymm2
	vpsraw ymm2, ymm0, 15
	vpand ymm2, ymm2, ymm15
	vpaddw ymm0, ymm0, ymm2
	vpsubw ymm0, ymm9, ymm0
	vpmullw ymm0, ymm0, ymm8
	vpand ymm0, ymm0, ymm7
	vpmaddwd ymm0, ymm0, ymm6
	vpsllvd ymm0, ymm0, ymm5
	vpsrlq ymm0, ymm0, 22
	vmovdqu ymm1, ymmword ptr [rdi+32]
	vpaddw ymm1, ymm1, ymmword ptr [rdx+32]
	vpaddw ymm1, ymm1, ymm12
	vpmullw ymm2, ymm1, ymm11
	vpmulhw ymm1, ymm1, ymm10
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsraw ymm2, ymm1, 15
	vpand ymm2, ymm2, ymm15
	vpaddw ymm1, ymm1, ymm2
	vpsubw ymm1, ymm9, ymm1
	vpmullw ymm1, ymm1, ymm8
	vpand ymm1, ymm1, ymm7
	vpmaddwd ymm1, ymm1, ymm6
	vpsllvd ymm1, ymm1, ymm5
	vpsrlq ymm1, ymm1, 22
	vpsrldq ymm2, ymm0, 8
	vpsllq ymm2, ymm2, 20
	vpor ymm0, ymm0, ymm2
	vpsrldq ymm2, ymm1, 8
	vpsllq ymm2, ymm2, 20
	vpor ymm1, ymm1, ymm2
	vpunpcklqdq ymm0, ymm0, ymm1
	vextracti128 xmm1, ymm0, 1
	vpunpcklqdq xmm2, xmm0, xmm1
	vpunpckhqdq xmm3, xmm0, xmm1
	vpshufb xmm2, xmm2, xmmword ptr [r9+6912]
	vpshufb xmm3, xmm3, xmmword ptr [r9+6912]
	vpslldq xmm0, xmm3, 10
	vpor xmm2, xmm2, xmm0
	vmovdqu xmmword ptr [r11], xmm2
	vpsrldq xmm3, xmm3, 6
	vmovq rax, xmm3
	mov [r11+16], eax
	add rdi, 64
	add rdx, 64
	add r11, 20
	sub ecx, 1
	jne .Lvgproto27
	mov rbp, [rbx+16008]
	mov rbx, [rbx+16000]
	vzeroupper
	ret

.globl vgp_dec1024_y
.hidden vgp_dec1024_y
vgp_dec1024_y:
	mov r10, rcx
	lea r9, [rip+vg_proto_tbl]
	vmovdqu ymm15, ymmword ptr [r9+0]
	mov r8, rcx
	vmovdqu ymm5, ymmword ptr [r9+6944]
	vmovdqu ymm6, ymmword ptr [r9+6976]
	vmovdqu ymm7, ymmword ptr [r9+7008]
	vmovdqu ymm4, ymmword ptr [r9+7040]
	vmovdqu ymm3, ymmword ptr [r9+7072]
	mov ecx, 64
.Lvgproto28:
	vmovdqu ymm0, ymmword ptr [rdx]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm5
	vpsrlvd ymm0, ymm0, ymm6
	vpsrlvq ymm0, ymm0, ymm7
	vpmullw ymm0, ymm0, ymm4
	vpsrlw ymm0, ymm0, 1
	vpand ymm0, ymm0, ymm3
	vpmulhrsw ymm0, ymm0, ymm15
	vmovdqu ymmword ptr [r8], ymm0
	add rdx, 22
	add r8, 32
	sub ecx, 1
	jne .Lvgproto28
	mov r11, rdx
	mov rcx, r10
	lea r8, [r10+2048]
	mov eax, 4
.Lvgproto29:
	vmovdqu ymm0, ymmword ptr [rcx+0]
	vmovdqu ymm1, ymmword ptr [rcx+256]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+0], ymm0
	vmovdqu ymmword ptr [r8+256], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+32]
	vmovdqu ymm1, ymmword ptr [rcx+288]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+32], ymm0
	vmovdqu ymmword ptr [r8+288], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+64]
	vmovdqu ymm1, ymmword ptr [rcx+320]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+64], ymm0
	vmovdqu ymmword ptr [r8+320], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+96]
	vmovdqu ymm1, ymmword ptr [rcx+352]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+96], ymm0
	vmovdqu ymmword ptr [r8+352], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+128]
	vmovdqu ymm1, ymmword ptr [rcx+384]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+128], ymm0
	vmovdqu ymmword ptr [r8+384], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+160]
	vmovdqu ymm1, ymmword ptr [rcx+416]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+160], ymm0
	vmovdqu ymmword ptr [r8+416], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+192]
	vmovdqu ymm1, ymmword ptr [rcx+448]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+192], ymm0
	vmovdqu ymmword ptr [r8+448], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+224]
	vmovdqu ymm1, ymmword ptr [rcx+480]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [r8+224], ymm0
	vmovdqu ymmword ptr [r8+480], ymm3
	vmovdqu ymm0, ymmword ptr [r8+0]
	vmovdqu ymm1, ymmword ptr [r8+32]
	vmovdqu ymm2, ymmword ptr [r8+64]
	vmovdqu ymm3, ymmword ptr [r8+96]
	vmovdqu ymm4, ymmword ptr [r8+128]
	vmovdqu ymm5, ymmword ptr [r8+160]
	vmovdqu ymm6, ymmword ptr [r8+192]
	vmovdqu ymm7, ymmword ptr [r8+224]
	vpmullw ymm8, ymm4, ymmword ptr [r9+128]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+96]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+128]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+96]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+128]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+96]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+128]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+96]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+192]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+160]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+192]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+160]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+256]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+224]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+256]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+224]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+320]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+288]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+384]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+352]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+448]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+416]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+512]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+480]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+576]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+544]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+640]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+608]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+704]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+672]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+768]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+736]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+832]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+800]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+896]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+864]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+960]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+928]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+1024]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+992]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+1088]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1056]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+1152]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1120]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+1216]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1184]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+1280]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1248]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+1344]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1312]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [r8+0], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+512], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+1504]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1472]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [r8+32], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+544], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+1568]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1536]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [r8+64], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+576], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+1632]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1600]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [r8+96], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+608], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+1696]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+1664]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [r8+128], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+640], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+1760]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+1728]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [r8+160], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+672], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+1824]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+1792]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [r8+192], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+704], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+1888]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1856]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [r8+224], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+736], ymm5
	vmovdqu ymm0, ymmword ptr [r8+256]
	vmovdqu ymm1, ymmword ptr [r8+288]
	vmovdqu ymm2, ymmword ptr [r8+320]
	vmovdqu ymm3, ymmword ptr [r8+352]
	vmovdqu ymm4, ymmword ptr [r8+384]
	vmovdqu ymm5, ymmword ptr [r8+416]
	vmovdqu ymm6, ymmword ptr [r8+448]
	vmovdqu ymm7, ymmword ptr [r8+480]
	vpmullw ymm8, ymm4, ymmword ptr [r9+1952]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1920]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+1952]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1920]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+1952]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1920]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+1952]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1920]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+2016]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1984]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+2016]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1984]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+2080]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2048]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+2080]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+2048]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+2144]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2112]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+2208]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+2176]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+2272]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2240]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+2336]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+2304]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+2400]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+2368]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+2464]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+2432]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+2528]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+2496]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+2592]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+2560]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+2656]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2624]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+2720]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2688]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+2784]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2752]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+2848]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+2816]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+2912]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+2880]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+2976]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+2944]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+3040]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3008]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+3104]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3072]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+3168]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3136]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [r8+256], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+768], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+3232]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+3200]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [r8+288], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+800], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+3296]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3264]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [r8+320], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+832], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+3360]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3328]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [r8+352], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+864], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+3424]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+3392]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [r8+384], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+896], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+3488]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+3456]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [r8+416], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+928], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+3552]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+3520]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [r8+448], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+960], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+3616]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3584]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [r8+480], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [r8+992], ymm5
	add rcx, 512
	add r8, 1024
	sub eax, 1
	jne .Lvgproto29
	lea r8, [r10+2048]
	mov rdx, rdi
	mov rdi, r10
	vmovdqu ymm13, ymmword ptr [r9+3808]
	vmovdqu ymm14, ymmword ptr [r9+3840]
	vmovdqu ymm5, ymmword ptr [r9+3872]
	vmovdqu ymm6, ymmword ptr [r9+3904]
	xor eax, eax
	mov ecx, 16
.Lvgproto30:
	vmovdqu ymm0, ymmword ptr [rsi+0]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm5
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm6
	vpsubw ymm0, ymm0, ymm15
	vpmaddwd ymm3, ymm0, ymmword ptr [r8+rax+0]
	vpmaddwd ymm4, ymm0, ymmword ptr [r8+rax+0+512]
	vmovdqu ymm0, ymmword ptr [rsi+376]
	vpermq ymm0, ymm0, 233
	vpshufb ymm0, ymm0, ymm5
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm6
	vpsubw ymm0, ymm0, ymm15
	vpmaddwd ymm1, ymm0, ymmword ptr [r8+rax+1024]
	vpmaddwd ymm2, ymm0, ymmword ptr [r8+rax+1024+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, ymmword ptr [rsi+760]
	vpermq ymm0, ymm0, 233
	vpshufb ymm0, ymm0, ymm5
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm6
	vpsubw ymm0, ymm0, ymm15
	vpmaddwd ymm1, ymm0, ymmword ptr [r8+rax+2048]
	vpmaddwd ymm2, ymm0, ymmword ptr [r8+rax+2048+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, ymmword ptr [rsi+1144]
	vpermq ymm0, ymm0, 233
	vpshufb ymm0, ymm0, ymm5
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm6
	vpsubw ymm0, ymm0, ymm15
	vpmaddwd ymm1, ymm0, ymmword ptr [r8+rax+3072]
	vpmaddwd ymm2, ymm0, ymmword ptr [r8+rax+3072+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vpmullw ymm1, ymm3, ymm13
	vpmullw ymm2, ymm4, ymm13
	vpmaddwd ymm1, ymm1, ymm14
	vpmaddwd ymm2, ymm2, ymm14
	vpsubd ymm3, ymm3, ymm1
	vpsubd ymm4, ymm4, ymm2
	vpsrld ymm3, ymm3, 16
	vpblendw ymm3, ymm3, ymm4, 170
	vmovdqu ymmword ptr [rdi+rax], ymm3
	add rax, 32
	add rsi, 24
	sub ecx, 1
	jne .Lvgproto30
	vmovdqu ymm0, ymmword ptr [rdi+0]
	vmovdqu ymm1, ymmword ptr [rdi+32]
	vmovdqu ymm2, ymmword ptr [rdi+64]
	vmovdqu ymm3, ymmword ptr [rdi+96]
	vmovdqu ymm4, ymmword ptr [rdi+128]
	vmovdqu ymm5, ymmword ptr [rdi+160]
	vmovdqu ymm6, ymmword ptr [rdi+192]
	vmovdqu ymm7, ymmword ptr [rdi+224]
	vpsllq ymm8, ymm1, 32
	vpblendd ymm8, ymm0, ymm8, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm1, ymm0, ymm1, 170
	vpsubw ymm9, ymm1, ymm8
	vpaddw ymm8, ymm8, ymm1
	vpmullw ymm1, ymm9, ymmword ptr [r9+3968]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+3936]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm9, ymm9, ymm1
	vpsllq ymm10, ymm3, 32
	vpblendd ymm10, ymm2, ymm10, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpsubw ymm11, ymm3, ymm10
	vpaddw ymm10, ymm10, ymm3
	vpmullw ymm3, ymm11, ymmword ptr [r9+4032]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+4000]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm11, ymm11, ymm3
	vpsllq ymm12, ymm5, 32
	vpblendd ymm12, ymm4, ymm12, 170
	vpsrlq ymm4, ymm4, 32
	vpblendd ymm5, ymm4, ymm5, 170
	vpsubw ymm13, ymm5, ymm12
	vpaddw ymm12, ymm12, ymm5
	vpmullw ymm5, ymm13, ymmword ptr [r9+4096]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+4064]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm13, ymm13, ymm5
	vpsllq ymm14, ymm7, 32
	vpblendd ymm14, ymm6, ymm14, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm7, ymm6, ymm7, 170
	vpsubw ymm0, ymm7, ymm14
	vpaddw ymm14, ymm14, ymm7
	vpmullw ymm7, ymm0, ymmword ptr [r9+4160]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+4128]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm0, ymm0, ymm7
	vpunpcklqdq ymm1, ymm8, ymm9
	vpunpckhqdq ymm9, ymm8, ymm9
	vpsubw ymm2, ymm9, ymm1
	vpaddw ymm1, ymm1, ymm9
	vpmullw ymm9, ymm2, ymmword ptr [r9+4224]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+4192]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm2, ymm2, ymm9
	vpunpcklqdq ymm3, ymm10, ymm11
	vpunpckhqdq ymm11, ymm10, ymm11
	vpsubw ymm4, ymm11, ymm3
	vpaddw ymm3, ymm3, ymm11
	vpmullw ymm11, ymm4, ymmword ptr [r9+4288]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+4256]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm4, ymm4, ymm11
	vpunpcklqdq ymm5, ymm12, ymm13
	vpunpckhqdq ymm13, ymm12, ymm13
	vpsubw ymm6, ymm13, ymm5
	vpaddw ymm5, ymm5, ymm13
	vpmullw ymm13, ymm6, ymmword ptr [r9+4352]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+4320]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm6, ymm6, ymm13
	vpunpcklqdq ymm7, ymm14, ymm0
	vpunpckhqdq ymm0, ymm14, ymm0
	vpsubw ymm8, ymm0, ymm7
	vpaddw ymm7, ymm7, ymm0
	vpmullw ymm0, ymm8, ymmword ptr [r9+4416]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+4384]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm8, ymm8, ymm0
	vperm2i128 ymm9, ymm1, ymm2, 32
	vperm2i128 ymm2, ymm1, ymm2, 49
	vpsubw ymm10, ymm2, ymm9
	vpaddw ymm9, ymm9, ymm2
	vpmullw ymm2, ymm10, ymmword ptr [r9+4480]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+4448]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm10, ymm10, ymm2
	vpmullw ymm11, ymm9, ymmword ptr [r9+4544]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+4512]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm9, ymm9, ymm11
	vperm2i128 ymm12, ymm3, ymm4, 32
	vperm2i128 ymm4, ymm3, ymm4, 49
	vpsubw ymm13, ymm4, ymm12
	vpaddw ymm12, ymm12, ymm4
	vpmullw ymm4, ymm13, ymmword ptr [r9+4608]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+4576]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm13, ymm13, ymm4
	vpmullw ymm14, ymm12, ymmword ptr [r9+4544]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+4512]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm12, ymm12, ymm14
	vperm2i128 ymm0, ymm5, ymm6, 32
	vperm2i128 ymm6, ymm5, ymm6, 49
	vpsubw ymm1, ymm6, ymm0
	vpaddw ymm0, ymm0, ymm6
	vpmullw ymm6, ymm1, ymmword ptr [r9+4672]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+4640]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm1, ymm1, ymm6
	vpmullw ymm2, ymm0, ymmword ptr [r9+4544]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+4512]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm0, ymm0, ymm2
	vperm2i128 ymm11, ymm7, ymm8, 32
	vperm2i128 ymm8, ymm7, ymm8, 49
	vpsubw ymm3, ymm8, ymm11
	vpaddw ymm11, ymm11, ymm8
	vpmullw ymm8, ymm3, ymmword ptr [r9+4736]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+4704]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm3, ymm3, ymm8
	vpmullw ymm4, ymm11, ymmword ptr [r9+4544]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+4512]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsllq ymm14, ymm10, 32
	vpblendd ymm14, ymm9, ymm14, 170
	vpsrlq ymm9, ymm9, 32
	vpblendd ymm10, ymm9, ymm10, 170
	vpsubw ymm5, ymm10, ymm14
	vpaddw ymm14, ymm14, ymm10
	vpmullw ymm10, ymm5, ymmword ptr [r9+2336]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+2304]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsllq ymm6, ymm13, 32
	vpblendd ymm6, ymm12, ymm6, 170
	vpsrlq ymm12, ymm12, 32
	vpblendd ymm13, ymm12, ymm13, 170
	vpsubw ymm2, ymm13, ymm6
	vpaddw ymm6, ymm6, ymm13
	vpmullw ymm13, ymm2, ymmword ptr [r9+2272]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+2240]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm2, ymm2, ymm13
	vpsllq ymm7, ymm1, 32
	vpblendd ymm7, ymm0, ymm7, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm1, ymm0, ymm1, 170
	vpsubw ymm8, ymm1, ymm7
	vpaddw ymm7, ymm7, ymm1
	vpmullw ymm1, ymm8, ymmword ptr [r9+2208]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+2176]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm8, ymm8, ymm1
	vpsllq ymm4, ymm3, 32
	vpblendd ymm4, ymm11, ymm4, 170
	vpsrlq ymm11, ymm11, 32
	vpblendd ymm3, ymm11, ymm3, 170
	vpsubw ymm9, ymm3, ymm4
	vpaddw ymm4, ymm4, ymm3
	vpmullw ymm3, ymm9, ymmword ptr [r9+2144]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2112]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm9, ymm9, ymm3
	vpsubw ymm10, ymm6, ymm14
	vpaddw ymm14, ymm14, ymm6
	vpmullw ymm6, ymm10, ymmword ptr [r9+2080]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2048]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm10, ymm10, ymm6
	vpsubw ymm12, ymm2, ymm5
	vpaddw ymm5, ymm5, ymm2
	vpmullw ymm2, ymm12, ymmword ptr [r9+2080]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+2048]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm12, ymm12, ymm2
	vpsubw ymm13, ymm4, ymm7
	vpaddw ymm7, ymm7, ymm4
	vpmullw ymm4, ymm13, ymmword ptr [r9+2016]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1984]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm13, ymm13, ymm4
	vpsubw ymm0, ymm9, ymm8
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm9, ymm0, ymmword ptr [r9+2016]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+1984]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm0, ymm0, ymm9
	vpsubw ymm1, ymm7, ymm14
	vpaddw ymm14, ymm14, ymm7
	vpmullw ymm7, ymm1, ymmword ptr [r9+1952]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+1920]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm1, ymm1, ymm7
	vpsubw ymm11, ymm8, ymm5
	vpaddw ymm5, ymm5, ymm8
	vpmullw ymm8, ymm11, ymmword ptr [r9+1952]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1920]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm11, ymm11, ymm8
	vpsubw ymm3, ymm13, ymm10
	vpaddw ymm10, ymm10, ymm13
	vpmullw ymm13, ymm3, ymmword ptr [r9+1952]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1920]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm6, ymm0, ymm12
	vpaddw ymm12, ymm12, ymm0
	vpmullw ymm0, ymm6, ymmword ptr [r9+1952]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1920]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm6, ymm6, ymm0
	vpmullw ymm2, ymm14, ymmword ptr [r9+4544]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+4512]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm14, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+0], ymm14
	vmovdqu ymmword ptr [rdi+32], ymm5
	vmovdqu ymmword ptr [rdi+64], ymm10
	vmovdqu ymmword ptr [rdi+96], ymm12
	vmovdqu ymmword ptr [rdi+128], ymm1
	vmovdqu ymmword ptr [rdi+160], ymm11
	vmovdqu ymmword ptr [rdi+192], ymm3
	vmovdqu ymmword ptr [rdi+224], ymm6
	vmovdqu ymm0, ymmword ptr [rdi+256]
	vmovdqu ymm1, ymmword ptr [rdi+288]
	vmovdqu ymm2, ymmword ptr [rdi+320]
	vmovdqu ymm3, ymmword ptr [rdi+352]
	vmovdqu ymm4, ymmword ptr [rdi+384]
	vmovdqu ymm5, ymmword ptr [rdi+416]
	vmovdqu ymm6, ymmword ptr [rdi+448]
	vmovdqu ymm7, ymmword ptr [rdi+480]
	vpsllq ymm8, ymm1, 32
	vpblendd ymm8, ymm0, ymm8, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm1, ymm0, ymm1, 170
	vpsubw ymm9, ymm1, ymm8
	vpaddw ymm8, ymm8, ymm1
	vpmullw ymm1, ymm9, ymmword ptr [r9+4800]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+4768]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm9, ymm9, ymm1
	vpsllq ymm10, ymm3, 32
	vpblendd ymm10, ymm2, ymm10, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpsubw ymm11, ymm3, ymm10
	vpaddw ymm10, ymm10, ymm3
	vpmullw ymm3, ymm11, ymmword ptr [r9+4864]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+4832]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm11, ymm11, ymm3
	vpsllq ymm12, ymm5, 32
	vpblendd ymm12, ymm4, ymm12, 170
	vpsrlq ymm4, ymm4, 32
	vpblendd ymm5, ymm4, ymm5, 170
	vpsubw ymm13, ymm5, ymm12
	vpaddw ymm12, ymm12, ymm5
	vpmullw ymm5, ymm13, ymmword ptr [r9+4928]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+4896]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm13, ymm13, ymm5
	vpsllq ymm14, ymm7, 32
	vpblendd ymm14, ymm6, ymm14, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm7, ymm6, ymm7, 170
	vpsubw ymm0, ymm7, ymm14
	vpaddw ymm14, ymm14, ymm7
	vpmullw ymm7, ymm0, ymmword ptr [r9+4992]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+4960]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm0, ymm0, ymm7
	vpunpcklqdq ymm1, ymm8, ymm9
	vpunpckhqdq ymm9, ymm8, ymm9
	vpsubw ymm2, ymm9, ymm1
	vpaddw ymm1, ymm1, ymm9
	vpmullw ymm9, ymm2, ymmword ptr [r9+5056]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5024]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm2, ymm2, ymm9
	vpunpcklqdq ymm3, ymm10, ymm11
	vpunpckhqdq ymm11, ymm10, ymm11
	vpsubw ymm4, ymm11, ymm3
	vpaddw ymm3, ymm3, ymm11
	vpmullw ymm11, ymm4, ymmword ptr [r9+5120]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+5088]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm4, ymm4, ymm11
	vpunpcklqdq ymm5, ymm12, ymm13
	vpunpckhqdq ymm13, ymm12, ymm13
	vpsubw ymm6, ymm13, ymm5
	vpaddw ymm5, ymm5, ymm13
	vpmullw ymm13, ymm6, ymmword ptr [r9+5184]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+5152]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm6, ymm6, ymm13
	vpunpcklqdq ymm7, ymm14, ymm0
	vpunpckhqdq ymm0, ymm14, ymm0
	vpsubw ymm8, ymm0, ymm7
	vpaddw ymm7, ymm7, ymm0
	vpmullw ymm0, ymm8, ymmword ptr [r9+5248]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+5216]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm8, ymm8, ymm0
	vperm2i128 ymm9, ymm1, ymm2, 32
	vperm2i128 ymm2, ymm1, ymm2, 49
	vpsubw ymm10, ymm2, ymm9
	vpaddw ymm9, ymm9, ymm2
	vpmullw ymm2, ymm10, ymmword ptr [r9+5312]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+5280]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm10, ymm10, ymm2
	vpmullw ymm11, ymm9, ymmword ptr [r9+4544]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+4512]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm9, ymm9, ymm11
	vperm2i128 ymm12, ymm3, ymm4, 32
	vperm2i128 ymm4, ymm3, ymm4, 49
	vpsubw ymm13, ymm4, ymm12
	vpaddw ymm12, ymm12, ymm4
	vpmullw ymm4, ymm13, ymmword ptr [r9+5376]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+5344]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm13, ymm13, ymm4
	vpmullw ymm14, ymm12, ymmword ptr [r9+4544]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+4512]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm12, ymm12, ymm14
	vperm2i128 ymm0, ymm5, ymm6, 32
	vperm2i128 ymm6, ymm5, ymm6, 49
	vpsubw ymm1, ymm6, ymm0
	vpaddw ymm0, ymm0, ymm6
	vpmullw ymm6, ymm1, ymmword ptr [r9+5440]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+5408]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm1, ymm1, ymm6
	vpmullw ymm2, ymm0, ymmword ptr [r9+4544]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+4512]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm0, ymm0, ymm2
	vperm2i128 ymm11, ymm7, ymm8, 32
	vperm2i128 ymm8, ymm7, ymm8, 49
	vpsubw ymm3, ymm8, ymm11
	vpaddw ymm11, ymm11, ymm8
	vpmullw ymm8, ymm3, ymmword ptr [r9+5504]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+5472]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm3, ymm3, ymm8
	vpmullw ymm4, ymm11, ymmword ptr [r9+4544]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+4512]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsllq ymm14, ymm10, 32
	vpblendd ymm14, ymm9, ymm14, 170
	vpsrlq ymm9, ymm9, 32
	vpblendd ymm10, ymm9, ymm10, 170
	vpsubw ymm5, ymm10, ymm14
	vpaddw ymm14, ymm14, ymm10
	vpmullw ymm10, ymm5, ymmword ptr [r9+512]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+480]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsllq ymm6, ymm13, 32
	vpblendd ymm6, ymm12, ymm6, 170
	vpsrlq ymm12, ymm12, 32
	vpblendd ymm13, ymm12, ymm13, 170
	vpsubw ymm2, ymm13, ymm6
	vpaddw ymm6, ymm6, ymm13
	vpmullw ymm13, ymm2, ymmword ptr [r9+448]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+416]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm2, ymm2, ymm13
	vpsllq ymm7, ymm1, 32
	vpblendd ymm7, ymm0, ymm7, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm1, ymm0, ymm1, 170
	vpsubw ymm8, ymm1, ymm7
	vpaddw ymm7, ymm7, ymm1
	vpmullw ymm1, ymm8, ymmword ptr [r9+384]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+352]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm8, ymm8, ymm1
	vpsllq ymm4, ymm3, 32
	vpblendd ymm4, ymm11, ymm4, 170
	vpsrlq ymm11, ymm11, 32
	vpblendd ymm3, ymm11, ymm3, 170
	vpsubw ymm9, ymm3, ymm4
	vpaddw ymm4, ymm4, ymm3
	vpmullw ymm3, ymm9, ymmword ptr [r9+320]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+288]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm9, ymm9, ymm3
	vpsubw ymm10, ymm6, ymm14
	vpaddw ymm14, ymm14, ymm6
	vpmullw ymm6, ymm10, ymmword ptr [r9+256]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+224]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm10, ymm10, ymm6
	vpsubw ymm12, ymm2, ymm5
	vpaddw ymm5, ymm5, ymm2
	vpmullw ymm2, ymm12, ymmword ptr [r9+256]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+224]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm12, ymm12, ymm2
	vpsubw ymm13, ymm4, ymm7
	vpaddw ymm7, ymm7, ymm4
	vpmullw ymm4, ymm13, ymmword ptr [r9+192]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+160]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm13, ymm13, ymm4
	vpsubw ymm0, ymm9, ymm8
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm9, ymm0, ymmword ptr [r9+192]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+160]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm0, ymm0, ymm9
	vpsubw ymm1, ymm7, ymm14
	vpaddw ymm14, ymm14, ymm7
	vpmullw ymm7, ymm1, ymmword ptr [r9+128]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+96]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm1, ymm1, ymm7
	vpsubw ymm11, ymm8, ymm5
	vpaddw ymm5, ymm5, ymm8
	vpmullw ymm8, ymm11, ymmword ptr [r9+128]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+96]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm11, ymm11, ymm8
	vpsubw ymm3, ymm13, ymm10
	vpaddw ymm10, ymm10, ymm13
	vpmullw ymm13, ymm3, ymmword ptr [r9+128]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+96]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm6, ymm0, ymm12
	vpaddw ymm12, ymm12, ymm0
	vpmullw ymm0, ymm6, ymmword ptr [r9+128]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+96]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm6, ymm6, ymm0
	vpmullw ymm2, ymm14, ymmword ptr [r9+4544]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+4512]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm14, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+256], ymm14
	vmovdqu ymmword ptr [rdi+288], ymm5
	vmovdqu ymmword ptr [rdi+320], ymm10
	vmovdqu ymmword ptr [rdi+352], ymm12
	vmovdqu ymmword ptr [rdi+384], ymm1
	vmovdqu ymmword ptr [rdi+416], ymm11
	vmovdqu ymmword ptr [rdi+448], ymm3
	vmovdqu ymmword ptr [rdi+480], ymm6
	vmovdqu ymm14, ymmword ptr [r9+5536]
	vmovdqu ymm0, ymmword ptr [rdi+0]
	vmovdqu ymm1, ymmword ptr [rdi+256]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+0], ymm0
	vmovdqu ymmword ptr [rdi+256], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+32]
	vmovdqu ymm1, ymmword ptr [rdi+288]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+32], ymm0
	vmovdqu ymmword ptr [rdi+288], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+64]
	vmovdqu ymm1, ymmword ptr [rdi+320]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+64], ymm0
	vmovdqu ymmword ptr [rdi+320], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+96]
	vmovdqu ymm1, ymmword ptr [rdi+352]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+96], ymm0
	vmovdqu ymmword ptr [rdi+352], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+128]
	vmovdqu ymm1, ymmword ptr [rdi+384]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+128], ymm0
	vmovdqu ymmword ptr [rdi+384], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+160]
	vmovdqu ymm1, ymmword ptr [rdi+416]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+160], ymm0
	vmovdqu ymmword ptr [rdi+416], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+192]
	vmovdqu ymm1, ymmword ptr [rdi+448]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+192], ymm0
	vmovdqu ymmword ptr [rdi+448], ymm2
	vmovdqu ymm0, ymmword ptr [rdi+224]
	vmovdqu ymm1, ymmword ptr [rdi+480]
	vpsubw ymm2, ymm1, ymm0
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm3, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+5568]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpmullw ymm3, ymm2, ymmword ptr [r9+5632]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+5600]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm2, ymm2, ymm3
	vpermd ymm0, ymm14, ymm0
	vpermd ymm2, ymm14, ymm2
	vmovdqu ymmword ptr [rdi+224], ymm0
	vmovdqu ymmword ptr [rdi+480], ymm2
	vmovdqu ymm5, ymmword ptr [r9+7168]
	vmovdqu ymm6, ymmword ptr [r9+7104]
	vmovdqu ymm7, ymmword ptr [r9+7136]
	vmovdqu ymm8, ymmword ptr [r9+6336]
	vmovdqu ymm9, ymmword ptr [r9+6368]
	mov ecx, 8
.Lvgproto31:
	vbroadcasti128 ymm0, xmmword ptr [r11]
	vpshufb ymm0, ymm0, ymm5
	vpand ymm0, ymm0, ymm6
	vpmullw ymm0, ymm0, ymm7
	vpmulhrsw ymm0, ymm0, ymm15
	vmovdqu ymm2, ymmword ptr [rdi+0]
	vpsraw ymm3, ymm2, 15
	vpand ymm3, ymm3, ymm15
	vpaddw ymm2, ymm2, ymm3
	vpsubw ymm0, ymm0, ymm2
	vpsraw ymm3, ymm0, 15
	vpand ymm3, ymm3, ymm15
	vpaddw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm8, ymm0
	vpsubw ymm0, ymm0, ymm9
	vpand ymm0, ymm0, ymm3
	vpsraw ymm0, ymm0, 15
	vbroadcasti128 ymm1, xmmword ptr [r11+4]
	vpsrldq ymm1, ymm1, 6
	vpshufb ymm1, ymm1, ymm5
	vpand ymm1, ymm1, ymm6
	vpmullw ymm1, ymm1, ymm7
	vpmulhrsw ymm1, ymm1, ymm15
	vmovdqu ymm2, ymmword ptr [rdi+32]
	vpsraw ymm3, ymm2, 15
	vpand ymm3, ymm3, ymm15
	vpaddw ymm2, ymm2, ymm3
	vpsubw ymm1, ymm1, ymm2
	vpsraw ymm3, ymm1, 15
	vpand ymm3, ymm3, ymm15
	vpaddw ymm1, ymm1, ymm3
	vpsubw ymm3, ymm8, ymm1
	vpsubw ymm1, ymm1, ymm9
	vpand ymm1, ymm1, ymm3
	vpsraw ymm1, ymm1, 15
	vpacksswb ymm0, ymm0, ymm1
	vpermq ymm0, ymm0, 216
	vpmovmskb eax, ymm0
	mov [rdx], eax
	add r11, 20
	add rdi, 64
	add rdx, 4
	sub ecx, 1
	jne .Lvgproto31
	vzeroupper
	ret

.globl vgp_kgntt1024_y
.hidden vgp_kgntt1024_y
vgp_kgntt1024_y:
	lea r9, [rip+vg_proto_tbl]
	vmovdqu ymm15, ymmword ptr [r9+0]
	mov r11, rsi
	mov eax, 4
.Lvgproto32:
	vmovdqu ymm0, ymmword ptr [rcx+0]
	vmovdqu ymm1, ymmword ptr [rcx+256]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+0], ymm0
	vmovdqu ymmword ptr [rsi+256], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+32]
	vmovdqu ymm1, ymmword ptr [rcx+288]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+32], ymm0
	vmovdqu ymmword ptr [rsi+288], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+64]
	vmovdqu ymm1, ymmword ptr [rcx+320]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+64], ymm0
	vmovdqu ymmword ptr [rsi+320], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+96]
	vmovdqu ymm1, ymmword ptr [rcx+352]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+96], ymm0
	vmovdqu ymmword ptr [rsi+352], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+128]
	vmovdqu ymm1, ymmword ptr [rcx+384]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+128], ymm0
	vmovdqu ymmword ptr [rsi+384], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+160]
	vmovdqu ymm1, ymmword ptr [rcx+416]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+160], ymm0
	vmovdqu ymmword ptr [rsi+416], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+192]
	vmovdqu ymm1, ymmword ptr [rcx+448]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+192], ymm0
	vmovdqu ymmword ptr [rsi+448], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+224]
	vmovdqu ymm1, ymmword ptr [rcx+480]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+224], ymm0
	vmovdqu ymmword ptr [rsi+480], ymm3
	vmovdqu ymm0, ymmword ptr [rsi+0]
	vmovdqu ymm1, ymmword ptr [rsi+32]
	vmovdqu ymm2, ymmword ptr [rsi+64]
	vmovdqu ymm3, ymmword ptr [rsi+96]
	vmovdqu ymm4, ymmword ptr [rsi+128]
	vmovdqu ymm5, ymmword ptr [rsi+160]
	vmovdqu ymm6, ymmword ptr [rsi+192]
	vmovdqu ymm7, ymmword ptr [rsi+224]
	vpmullw ymm8, ymm4, ymmword ptr [r9+128]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+96]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+128]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+96]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+128]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+96]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+128]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+96]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+192]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+160]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+192]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+160]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+256]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+224]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+256]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+224]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+320]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+288]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+384]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+352]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+448]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+416]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+512]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+480]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+576]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+544]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+640]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+608]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+704]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+672]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+768]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+736]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+832]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+800]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+896]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+864]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+960]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+928]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+1024]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+992]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+1088]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1056]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+1152]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1120]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+1216]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1184]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+1280]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1248]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+1344]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1312]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+0], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+512], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+1504]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1472]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [rsi+32], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+544], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+1568]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1536]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [rsi+64], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+576], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+1632]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1600]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [rsi+96], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+608], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+1696]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+1664]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [rsi+128], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+640], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+1760]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+1728]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [rsi+160], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+672], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+1824]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+1792]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [rsi+192], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+704], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+1888]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1856]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+224], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+736], ymm5
	vmovdqu ymm0, ymmword ptr [rsi+256]
	vmovdqu ymm1, ymmword ptr [rsi+288]
	vmovdqu ymm2, ymmword ptr [rsi+320]
	vmovdqu ymm3, ymmword ptr [rsi+352]
	vmovdqu ymm4, ymmword ptr [rsi+384]
	vmovdqu ymm5, ymmword ptr [rsi+416]
	vmovdqu ymm6, ymmword ptr [rsi+448]
	vmovdqu ymm7, ymmword ptr [rsi+480]
	vpmullw ymm8, ymm4, ymmword ptr [r9+1952]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1920]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+1952]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1920]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+1952]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1920]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+1952]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1920]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+2016]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1984]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+2016]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1984]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+2080]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2048]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+2080]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+2048]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+2144]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2112]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+2208]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+2176]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+2272]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2240]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+2336]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+2304]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+2400]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+2368]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+2464]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+2432]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+2528]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+2496]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+2592]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+2560]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+2656]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2624]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+2720]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2688]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+2784]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2752]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+2848]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+2816]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+2912]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+2880]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+2976]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+2944]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+3040]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3008]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+3104]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3072]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+3168]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3136]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+256], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+768], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+3232]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+3200]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [rsi+288], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+800], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+3296]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3264]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [rsi+320], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+832], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+3360]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3328]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [rsi+352], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+864], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+3424]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+3392]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [rsi+384], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+896], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+3488]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+3456]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [rsi+416], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+928], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+3552]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+3520]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [rsi+448], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+960], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+3616]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3584]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+480], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+992], ymm5
	add rcx, 512
	add rsi, 1024
	sub eax, 1
	jne .Lvgproto32
	mov eax, 4
.Lvgproto33:
	vmovdqu ymm0, ymmword ptr [rcx+0]
	vmovdqu ymm1, ymmword ptr [rcx+256]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+0], ymm0
	vmovdqu ymmword ptr [rdx+256], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+32]
	vmovdqu ymm1, ymmword ptr [rcx+288]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+32], ymm0
	vmovdqu ymmword ptr [rdx+288], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+64]
	vmovdqu ymm1, ymmword ptr [rcx+320]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+64], ymm0
	vmovdqu ymmword ptr [rdx+320], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+96]
	vmovdqu ymm1, ymmword ptr [rcx+352]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+96], ymm0
	vmovdqu ymmword ptr [rdx+352], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+128]
	vmovdqu ymm1, ymmword ptr [rcx+384]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+128], ymm0
	vmovdqu ymmword ptr [rdx+384], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+160]
	vmovdqu ymm1, ymmword ptr [rcx+416]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+160], ymm0
	vmovdqu ymmword ptr [rdx+416], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+192]
	vmovdqu ymm1, ymmword ptr [rcx+448]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+192], ymm0
	vmovdqu ymmword ptr [rdx+448], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+224]
	vmovdqu ymm1, ymmword ptr [rcx+480]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+224], ymm0
	vmovdqu ymmword ptr [rdx+480], ymm3
	vmovdqu ymm0, ymmword ptr [rdx+0]
	vmovdqu ymm1, ymmword ptr [rdx+32]
	vmovdqu ymm2, ymmword ptr [rdx+64]
	vmovdqu ymm3, ymmword ptr [rdx+96]
	vmovdqu ymm4, ymmword ptr [rdx+128]
	vmovdqu ymm5, ymmword ptr [rdx+160]
	vmovdqu ymm6, ymmword ptr [rdx+192]
	vmovdqu ymm7, ymmword ptr [rdx+224]
	vpmullw ymm8, ymm4, ymmword ptr [r9+128]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+96]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+128]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+96]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+128]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+96]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+128]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+96]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+192]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+160]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+192]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+160]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+256]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+224]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+256]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+224]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+320]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+288]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+384]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+352]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+448]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+416]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+512]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+480]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+576]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+544]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+640]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+608]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+704]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+672]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+768]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+736]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+832]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+800]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+896]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+864]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+960]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+928]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+1024]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+992]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+1088]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1056]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+1152]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1120]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+1216]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1184]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+1280]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1248]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqu ymmword ptr [rdx+0], ymm6
	vmovdqu ymmword ptr [rdx+32], ymm11
	vmovdqu ymmword ptr [rdx+64], ymm7
	vmovdqu ymmword ptr [rdx+96], ymm13
	vmovdqu ymmword ptr [rdx+128], ymm2
	vmovdqu ymmword ptr [rdx+160], ymm4
	vmovdqu ymmword ptr [rdx+192], ymm10
	vmovdqu ymmword ptr [rdx+224], ymm5
	vmovdqu ymm0, ymmword ptr [rdx+256]
	vmovdqu ymm1, ymmword ptr [rdx+288]
	vmovdqu ymm2, ymmword ptr [rdx+320]
	vmovdqu ymm3, ymmword ptr [rdx+352]
	vmovdqu ymm4, ymmword ptr [rdx+384]
	vmovdqu ymm5, ymmword ptr [rdx+416]
	vmovdqu ymm6, ymmword ptr [rdx+448]
	vmovdqu ymm7, ymmword ptr [rdx+480]
	vpmullw ymm8, ymm4, ymmword ptr [r9+1952]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1920]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+1952]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1920]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+1952]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1920]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+1952]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1920]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+2016]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1984]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+2016]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1984]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+2080]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2048]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+2080]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+2048]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+2144]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2112]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+2208]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+2176]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+2272]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2240]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+2336]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+2304]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+2400]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+2368]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+2464]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+2432]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+2528]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+2496]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+2592]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+2560]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+2656]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2624]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+2720]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2688]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+2784]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2752]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+2848]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+2816]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+2912]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+2880]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+2976]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+2944]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+3040]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3008]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+3104]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3072]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqu ymmword ptr [rdx+256], ymm6
	vmovdqu ymmword ptr [rdx+288], ymm11
	vmovdqu ymmword ptr [rdx+320], ymm7
	vmovdqu ymmword ptr [rdx+352], ymm13
	vmovdqu ymmword ptr [rdx+384], ymm2
	vmovdqu ymmword ptr [rdx+416], ymm4
	vmovdqu ymmword ptr [rdx+448], ymm10
	vmovdqu ymmword ptr [rdx+480], ymm5
	add rcx, 512
	add rdx, 1024
	sub eax, 1
	jne .Lvgproto33
	vmovdqu ymm12, ymmword ptr [r9+6400]
	vmovdqu ymm11, ymmword ptr [r9+3808]
	vmovdqu ymm10, ymmword ptr [r9+6432]
	vmovdqu ymm9, ymmword ptr [r9+6464]
	vmovdqu ymm8, ymmword ptr [r9+1440]
	mov eax, 4
.Lvgproto34:
	mov ecx, 16
.Lvgproto35:
	vmovdqu ymm0, ymmword ptr [r11+512]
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
	vmovdqu xmmword ptr [rdi], xmm0
	vmovdqu xmmword ptr [rdi+8], xmm1
	add rdi, 24
	add r11, 32
	sub ecx, 1
	jne .Lvgproto35
	add r11, 512
	sub eax, 1
	jne .Lvgproto34
	vzeroupper
	ret

.globl vgp_kgrow1024_y
.hidden vgp_kgrow1024_y
vgp_kgrow1024_y:
	mov r11, rcx
	lea r9, [rip+vg_proto_tbl]
	vmovdqu ymm15, ymmword ptr [r9+0]
	vmovdqu ymm13, ymmword ptr [r9+3808]
	vmovdqu ymm14, ymmword ptr [r9+3840]
	vmovdqu ymm12, ymmword ptr [r9+4512]
	vmovdqu ymm11, ymmword ptr [r9+4544]
	vmovdqu ymm10, ymmword ptr [r9+6432]
	vmovdqu ymm9, ymmword ptr [r9+6464]
	xor eax, eax
	mov ecx, 16
.Lvgproto36:
	vmovdqu ymm0, ymmword ptr [rsi+rax+0]
	vpmaddwd ymm3, ymm0, ymmword ptr [rdx+2*0+rax+0]
	vpmaddwd ymm4, ymm0, ymmword ptr [rdx+2*0+rax+0+512]
	vmovdqu ymm0, ymmword ptr [rsi+rax+512]
	vpmaddwd ymm1, ymm0, ymmword ptr [rdx+2*0+rax+1024]
	vpmaddwd ymm2, ymm0, ymmword ptr [rdx+2*0+rax+1024+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, ymmword ptr [rsi+rax+1024]
	vpmaddwd ymm1, ymm0, ymmword ptr [rdx+2*0+rax+2048]
	vpmaddwd ymm2, ymm0, ymmword ptr [rdx+2*0+rax+2048+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, ymmword ptr [rsi+rax+1536]
	vpmaddwd ymm1, ymm0, ymmword ptr [rdx+2*0+rax+3072]
	vpmaddwd ymm2, ymm0, ymmword ptr [rdx+2*0+rax+3072+512]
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
	vpaddw ymm0, ymm0, ymmword ptr [r11+rax]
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
	vmovdqu xmmword ptr [rdi], xmm0
	vmovdqu xmmword ptr [rdi+8], xmm1
	add rdi, 24
	add rax, 32
	sub ecx, 1
	jne .Lvgproto36
	vzeroupper
	ret

.globl vgp_kg1024_y
.hidden vgp_kg1024_y
vgp_kg1024_y:
	lea r9, [rip+vg_proto_tbl]
	vmovdqu ymm15, ymmword ptr [r9+0]
	mov [r8+16000], rdi
	mov r10, rdx
	mov rdi, rsi
	mov rsi, r8
	lea rdx, [r8+4096]
	mov r11, rsi
	mov eax, 4
.Lvgproto37:
	vmovdqu ymm0, ymmword ptr [rcx+0]
	vmovdqu ymm1, ymmword ptr [rcx+256]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+0], ymm0
	vmovdqu ymmword ptr [rsi+256], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+32]
	vmovdqu ymm1, ymmword ptr [rcx+288]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+32], ymm0
	vmovdqu ymmword ptr [rsi+288], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+64]
	vmovdqu ymm1, ymmword ptr [rcx+320]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+64], ymm0
	vmovdqu ymmword ptr [rsi+320], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+96]
	vmovdqu ymm1, ymmword ptr [rcx+352]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+96], ymm0
	vmovdqu ymmword ptr [rsi+352], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+128]
	vmovdqu ymm1, ymmword ptr [rcx+384]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+128], ymm0
	vmovdqu ymmword ptr [rsi+384], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+160]
	vmovdqu ymm1, ymmword ptr [rcx+416]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+160], ymm0
	vmovdqu ymmword ptr [rsi+416], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+192]
	vmovdqu ymm1, ymmword ptr [rcx+448]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+192], ymm0
	vmovdqu ymmword ptr [rsi+448], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+224]
	vmovdqu ymm1, ymmword ptr [rcx+480]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+224], ymm0
	vmovdqu ymmword ptr [rsi+480], ymm3
	vmovdqu ymm0, ymmword ptr [rsi+0]
	vmovdqu ymm1, ymmword ptr [rsi+32]
	vmovdqu ymm2, ymmword ptr [rsi+64]
	vmovdqu ymm3, ymmword ptr [rsi+96]
	vmovdqu ymm4, ymmword ptr [rsi+128]
	vmovdqu ymm5, ymmword ptr [rsi+160]
	vmovdqu ymm6, ymmword ptr [rsi+192]
	vmovdqu ymm7, ymmword ptr [rsi+224]
	vpmullw ymm8, ymm4, ymmword ptr [r9+128]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+96]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+128]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+96]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+128]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+96]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+128]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+96]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+192]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+160]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+192]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+160]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+256]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+224]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+256]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+224]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+320]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+288]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+384]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+352]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+448]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+416]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+512]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+480]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+576]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+544]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+640]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+608]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+704]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+672]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+768]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+736]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+832]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+800]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+896]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+864]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+960]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+928]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+1024]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+992]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+1088]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1056]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+1152]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1120]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+1216]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1184]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+1280]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1248]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+1344]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1312]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+0], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+512], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+1504]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1472]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [rsi+32], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+544], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+1568]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1536]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [rsi+64], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+576], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+1632]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1600]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [rsi+96], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+608], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+1696]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+1664]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [rsi+128], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+640], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+1760]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+1728]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [rsi+160], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+672], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+1824]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+1792]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [rsi+192], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+704], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+1888]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1856]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+224], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+736], ymm5
	vmovdqu ymm0, ymmword ptr [rsi+256]
	vmovdqu ymm1, ymmword ptr [rsi+288]
	vmovdqu ymm2, ymmword ptr [rsi+320]
	vmovdqu ymm3, ymmword ptr [rsi+352]
	vmovdqu ymm4, ymmword ptr [rsi+384]
	vmovdqu ymm5, ymmword ptr [rsi+416]
	vmovdqu ymm6, ymmword ptr [rsi+448]
	vmovdqu ymm7, ymmword ptr [rsi+480]
	vpmullw ymm8, ymm4, ymmword ptr [r9+1952]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1920]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+1952]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1920]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+1952]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1920]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+1952]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1920]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+2016]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1984]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+2016]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1984]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+2080]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2048]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+2080]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+2048]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+2144]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2112]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+2208]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+2176]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+2272]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2240]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+2336]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+2304]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+2400]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+2368]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+2464]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+2432]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+2528]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+2496]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+2592]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+2560]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+2656]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2624]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+2720]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2688]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+2784]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2752]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+2848]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+2816]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+2912]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+2880]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+2976]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+2944]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+3040]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3008]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+3104]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3072]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+3168]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3136]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+256], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+768], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+3232]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+3200]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [rsi+288], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+800], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+3296]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3264]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [rsi+320], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+832], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+3360]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3328]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [rsi+352], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+864], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+3424]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+3392]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [rsi+384], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+896], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+3488]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+3456]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [rsi+416], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+928], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+3552]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+3520]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [rsi+448], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+960], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+3616]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3584]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+480], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+992], ymm5
	add rcx, 512
	add rsi, 1024
	sub eax, 1
	jne .Lvgproto37
	mov eax, 4
.Lvgproto38:
	vmovdqu ymm0, ymmword ptr [rcx+0]
	vmovdqu ymm1, ymmword ptr [rcx+256]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+0], ymm0
	vmovdqu ymmword ptr [rdx+256], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+32]
	vmovdqu ymm1, ymmword ptr [rcx+288]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+32], ymm0
	vmovdqu ymmword ptr [rdx+288], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+64]
	vmovdqu ymm1, ymmword ptr [rcx+320]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+64], ymm0
	vmovdqu ymmword ptr [rdx+320], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+96]
	vmovdqu ymm1, ymmword ptr [rcx+352]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+96], ymm0
	vmovdqu ymmword ptr [rdx+352], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+128]
	vmovdqu ymm1, ymmword ptr [rcx+384]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+128], ymm0
	vmovdqu ymmword ptr [rdx+384], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+160]
	vmovdqu ymm1, ymmword ptr [rcx+416]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+160], ymm0
	vmovdqu ymmword ptr [rdx+416], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+192]
	vmovdqu ymm1, ymmword ptr [rcx+448]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+192], ymm0
	vmovdqu ymmword ptr [rdx+448], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+224]
	vmovdqu ymm1, ymmword ptr [rcx+480]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+224], ymm0
	vmovdqu ymmword ptr [rdx+480], ymm3
	vmovdqu ymm0, ymmword ptr [rdx+0]
	vmovdqu ymm1, ymmword ptr [rdx+32]
	vmovdqu ymm2, ymmword ptr [rdx+64]
	vmovdqu ymm3, ymmword ptr [rdx+96]
	vmovdqu ymm4, ymmword ptr [rdx+128]
	vmovdqu ymm5, ymmword ptr [rdx+160]
	vmovdqu ymm6, ymmword ptr [rdx+192]
	vmovdqu ymm7, ymmword ptr [rdx+224]
	vpmullw ymm8, ymm4, ymmword ptr [r9+128]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+96]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+128]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+96]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+128]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+96]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+128]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+96]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+192]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+160]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+192]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+160]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+256]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+224]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+256]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+224]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+320]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+288]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+384]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+352]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+448]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+416]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+512]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+480]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+576]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+544]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+640]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+608]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+704]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+672]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+768]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+736]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+832]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+800]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+896]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+864]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+960]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+928]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+1024]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+992]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+1088]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1056]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+1152]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1120]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+1216]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1184]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+1280]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1248]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqu ymmword ptr [rdx+0], ymm6
	vmovdqu ymmword ptr [rdx+32], ymm11
	vmovdqu ymmword ptr [rdx+64], ymm7
	vmovdqu ymmword ptr [rdx+96], ymm13
	vmovdqu ymmword ptr [rdx+128], ymm2
	vmovdqu ymmword ptr [rdx+160], ymm4
	vmovdqu ymmword ptr [rdx+192], ymm10
	vmovdqu ymmword ptr [rdx+224], ymm5
	vmovdqu ymm0, ymmword ptr [rdx+256]
	vmovdqu ymm1, ymmword ptr [rdx+288]
	vmovdqu ymm2, ymmword ptr [rdx+320]
	vmovdqu ymm3, ymmword ptr [rdx+352]
	vmovdqu ymm4, ymmword ptr [rdx+384]
	vmovdqu ymm5, ymmword ptr [rdx+416]
	vmovdqu ymm6, ymmword ptr [rdx+448]
	vmovdqu ymm7, ymmword ptr [rdx+480]
	vpmullw ymm8, ymm4, ymmword ptr [r9+1952]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1920]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+1952]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1920]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+1952]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1920]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+1952]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1920]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+2016]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1984]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+2016]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1984]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+2080]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2048]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+2080]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+2048]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+2144]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2112]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+2208]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+2176]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+2272]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2240]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+2336]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+2304]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+2400]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+2368]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+2464]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+2432]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+2528]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+2496]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+2592]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+2560]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+2656]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2624]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+2720]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2688]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+2784]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2752]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+2848]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+2816]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+2912]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+2880]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+2976]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+2944]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+3040]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3008]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+3104]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3072]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqu ymmword ptr [rdx+256], ymm6
	vmovdqu ymmword ptr [rdx+288], ymm11
	vmovdqu ymmword ptr [rdx+320], ymm7
	vmovdqu ymmword ptr [rdx+352], ymm13
	vmovdqu ymmword ptr [rdx+384], ymm2
	vmovdqu ymmword ptr [rdx+416], ymm4
	vmovdqu ymmword ptr [rdx+448], ymm10
	vmovdqu ymmword ptr [rdx+480], ymm5
	add rcx, 512
	add rdx, 1024
	sub eax, 1
	jne .Lvgproto38
	vmovdqu ymm12, ymmword ptr [r9+6400]
	vmovdqu ymm11, ymmword ptr [r9+3808]
	vmovdqu ymm10, ymmword ptr [r9+6432]
	vmovdqu ymm9, ymmword ptr [r9+6464]
	vmovdqu ymm8, ymmword ptr [r9+1440]
	mov eax, 4
.Lvgproto39:
	mov ecx, 16
.Lvgproto40:
	vmovdqu ymm0, ymmword ptr [r11+512]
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
	vmovdqu xmmword ptr [rdi], xmm0
	vmovdqu xmmword ptr [rdi+8], xmm1
	add rdi, 24
	add r11, 32
	sub ecx, 1
	jne .Lvgproto40
	add r11, 512
	sub eax, 1
	jne .Lvgproto39
	mov rdi, [r8+16000]
	mov rsi, r10
	mov rdx, r8
	lea r11, [r8+4096]
	vmovdqu ymm13, ymmword ptr [r9+3808]
	vmovdqu ymm14, ymmword ptr [r9+3840]
	vmovdqu ymm12, ymmword ptr [r9+4512]
	vmovdqu ymm11, ymmword ptr [r9+4544]
	vmovdqu ymm10, ymmword ptr [r9+6432]
	vmovdqu ymm9, ymmword ptr [r9+6464]
	mov r10d, 4
.Lvgproto41:
	xor eax, eax
	mov ecx, 16
.Lvgproto42:
	vmovdqu ymm0, ymmword ptr [rsi+rax+0]
	vpmaddwd ymm3, ymm0, ymmword ptr [rdx+2*0+rax+0]
	vpmaddwd ymm4, ymm0, ymmword ptr [rdx+2*0+rax+0+512]
	vmovdqu ymm0, ymmword ptr [rsi+rax+512]
	vpmaddwd ymm1, ymm0, ymmword ptr [rdx+2*0+rax+1024]
	vpmaddwd ymm2, ymm0, ymmword ptr [rdx+2*0+rax+1024+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, ymmword ptr [rsi+rax+1024]
	vpmaddwd ymm1, ymm0, ymmword ptr [rdx+2*0+rax+2048]
	vpmaddwd ymm2, ymm0, ymmword ptr [rdx+2*0+rax+2048+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, ymmword ptr [rsi+rax+1536]
	vpmaddwd ymm1, ymm0, ymmword ptr [rdx+2*0+rax+3072]
	vpmaddwd ymm2, ymm0, ymmword ptr [rdx+2*0+rax+3072+512]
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
	vpaddw ymm0, ymm0, ymmword ptr [r11+rax]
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
	vmovdqu xmmword ptr [rdi], xmm0
	vmovdqu xmmword ptr [rdi+8], xmm1
	add rdi, 24
	add rax, 32
	sub ecx, 1
	jne .Lvgproto42
	add rsi, 2048
	add r11, 1024
	sub r10d, 1
	jne .Lvgproto41
	vzeroupper
	ret

.globl vgp_kg768_y
.hidden vgp_kg768_y
vgp_kg768_y:
	lea r9, [rip+vg_proto_tbl]
	vmovdqu ymm15, ymmword ptr [r9+0]
	mov [r8+16000], rdi
	mov r10, rdx
	mov rdi, rsi
	mov rsi, r8
	lea rdx, [r8+3072]
	mov r11, rsi
	mov eax, 3
.Lvgproto43:
	vmovdqu ymm0, ymmword ptr [rcx+0]
	vmovdqu ymm1, ymmword ptr [rcx+256]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+0], ymm0
	vmovdqu ymmword ptr [rsi+256], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+32]
	vmovdqu ymm1, ymmword ptr [rcx+288]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+32], ymm0
	vmovdqu ymmword ptr [rsi+288], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+64]
	vmovdqu ymm1, ymmword ptr [rcx+320]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+64], ymm0
	vmovdqu ymmword ptr [rsi+320], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+96]
	vmovdqu ymm1, ymmword ptr [rcx+352]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+96], ymm0
	vmovdqu ymmword ptr [rsi+352], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+128]
	vmovdqu ymm1, ymmword ptr [rcx+384]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+128], ymm0
	vmovdqu ymmword ptr [rsi+384], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+160]
	vmovdqu ymm1, ymmword ptr [rcx+416]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+160], ymm0
	vmovdqu ymmword ptr [rsi+416], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+192]
	vmovdqu ymm1, ymmword ptr [rcx+448]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+192], ymm0
	vmovdqu ymmword ptr [rsi+448], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+224]
	vmovdqu ymm1, ymmword ptr [rcx+480]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rsi+224], ymm0
	vmovdqu ymmword ptr [rsi+480], ymm3
	vmovdqu ymm0, ymmword ptr [rsi+0]
	vmovdqu ymm1, ymmword ptr [rsi+32]
	vmovdqu ymm2, ymmword ptr [rsi+64]
	vmovdqu ymm3, ymmword ptr [rsi+96]
	vmovdqu ymm4, ymmword ptr [rsi+128]
	vmovdqu ymm5, ymmword ptr [rsi+160]
	vmovdqu ymm6, ymmword ptr [rsi+192]
	vmovdqu ymm7, ymmword ptr [rsi+224]
	vpmullw ymm8, ymm4, ymmword ptr [r9+128]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+96]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+128]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+96]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+128]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+96]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+128]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+96]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+192]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+160]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+192]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+160]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+256]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+224]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+256]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+224]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+320]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+288]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+384]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+352]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+448]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+416]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+512]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+480]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+576]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+544]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+640]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+608]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+704]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+672]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+768]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+736]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+832]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+800]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+896]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+864]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+960]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+928]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+1024]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+992]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+1088]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1056]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+1152]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1120]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+1216]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1184]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+1280]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1248]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+1344]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1312]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+0], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+512], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+1504]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1472]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [rsi+32], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+544], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+1568]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1536]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [rsi+64], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+576], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+1632]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1600]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [rsi+96], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+608], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+1696]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+1664]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [rsi+128], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+640], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+1760]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+1728]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [rsi+160], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+672], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+1824]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+1792]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [rsi+192], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+704], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+1888]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1856]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+224], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+736], ymm5
	vmovdqu ymm0, ymmword ptr [rsi+256]
	vmovdqu ymm1, ymmword ptr [rsi+288]
	vmovdqu ymm2, ymmword ptr [rsi+320]
	vmovdqu ymm3, ymmword ptr [rsi+352]
	vmovdqu ymm4, ymmword ptr [rsi+384]
	vmovdqu ymm5, ymmword ptr [rsi+416]
	vmovdqu ymm6, ymmword ptr [rsi+448]
	vmovdqu ymm7, ymmword ptr [rsi+480]
	vpmullw ymm8, ymm4, ymmword ptr [r9+1952]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1920]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+1952]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1920]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+1952]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1920]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+1952]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1920]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+2016]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1984]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+2016]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1984]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+2080]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2048]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+2080]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+2048]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+2144]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2112]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+2208]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+2176]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+2272]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2240]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+2336]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+2304]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+2400]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+2368]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+2464]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+2432]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+2528]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+2496]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+2592]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+2560]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+2656]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2624]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+2720]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2688]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+2784]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2752]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+2848]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+2816]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+2912]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+2880]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+2976]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+2944]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+3040]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3008]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+3104]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3072]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqa ymm12, ymm6
	vpmullw ymm1, ymm12, ymmword ptr [r9+3168]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3136]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+256], ymm12
	vpmullw ymm1, ymm6, ymmword ptr [r9+1408]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpshufb ymm6, ymm6, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+768], ymm6
	vmovdqa ymm8, ymm11
	vpmullw ymm9, ymm8, ymmword ptr [r9+3232]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+3200]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vmovdqu ymmword ptr [rsi+288], ymm8
	vpmullw ymm9, ymm11, ymmword ptr [r9+1408]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+1376]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vpshufb ymm11, ymm11, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+800], ymm11
	vmovdqa ymm14, ymm7
	vpmullw ymm0, ymm14, ymmword ptr [r9+3296]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3264]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm14, ymm14, ymm0
	vmovdqu ymmword ptr [rsi+320], ymm14
	vpmullw ymm0, ymm7, ymmword ptr [r9+1408]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1376]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm7, ymm7, ymm0
	vpshufb ymm7, ymm7, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+832], ymm7
	vmovdqa ymm3, ymm13
	vpmullw ymm12, ymm3, ymmword ptr [r9+3360]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3328]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm3, ymm3, ymm12
	vmovdqu ymmword ptr [rsi+352], ymm3
	vpmullw ymm12, ymm13, ymmword ptr [r9+1408]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+1376]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm13, ymm13, ymm12
	vpshufb ymm13, ymm13, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+864], ymm13
	vmovdqa ymm1, ymm2
	vpmullw ymm8, ymm1, ymmword ptr [r9+3424]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+3392]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vmovdqu ymmword ptr [rsi+384], ymm1
	vpmullw ymm8, ymm2, ymmword ptr [r9+1408]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1376]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm2, ymm2, ymm8
	vpshufb ymm2, ymm2, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+896], ymm2
	vmovdqa ymm9, ymm4
	vpmullw ymm14, ymm9, ymmword ptr [r9+3488]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+3456]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vmovdqu ymmword ptr [rsi+416], ymm9
	vpmullw ymm14, ymm4, ymmword ptr [r9+1408]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1376]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vpshufb ymm4, ymm4, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+928], ymm4
	vmovdqa ymm0, ymm10
	vpmullw ymm3, ymm0, ymmword ptr [r9+3552]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+3520]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vmovdqu ymmword ptr [rsi+448], ymm0
	vpmullw ymm3, ymm10, ymmword ptr [r9+1408]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+1376]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm10, ymm10, ymm3
	vpshufb ymm10, ymm10, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+960], ymm10
	vmovdqa ymm12, ymm5
	vpmullw ymm1, ymm12, ymmword ptr [r9+3616]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+3584]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm12, ymm12, ymm1
	vmovdqu ymmword ptr [rsi+480], ymm12
	vpmullw ymm1, ymm5, ymmword ptr [r9+1408]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1376]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm5, ymm5, ymm1
	vpshufb ymm5, ymm5, ymmword ptr [r9+1440]
	vmovdqu ymmword ptr [rsi+992], ymm5
	add rcx, 512
	add rsi, 1024
	sub eax, 1
	jne .Lvgproto43
	mov eax, 3
.Lvgproto44:
	vmovdqu ymm0, ymmword ptr [rcx+0]
	vmovdqu ymm1, ymmword ptr [rcx+256]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+0], ymm0
	vmovdqu ymmword ptr [rdx+256], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+32]
	vmovdqu ymm1, ymmword ptr [rcx+288]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+32], ymm0
	vmovdqu ymmword ptr [rdx+288], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+64]
	vmovdqu ymm1, ymmword ptr [rcx+320]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+64], ymm0
	vmovdqu ymmword ptr [rdx+320], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+96]
	vmovdqu ymm1, ymmword ptr [rcx+352]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+96], ymm0
	vmovdqu ymmword ptr [rdx+352], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+128]
	vmovdqu ymm1, ymmword ptr [rcx+384]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+128], ymm0
	vmovdqu ymmword ptr [rdx+384], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+160]
	vmovdqu ymm1, ymmword ptr [rcx+416]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+160], ymm0
	vmovdqu ymmword ptr [rdx+416], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+192]
	vmovdqu ymm1, ymmword ptr [rcx+448]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+192], ymm0
	vmovdqu ymmword ptr [rdx+448], ymm3
	vmovdqu ymm0, ymmword ptr [rcx+224]
	vmovdqu ymm1, ymmword ptr [rcx+480]
	vpmullw ymm2, ymm1, ymmword ptr [r9+64]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+32]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm1, ymm1, ymm2
	vpsubw ymm3, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vmovdqu ymmword ptr [rdx+224], ymm0
	vmovdqu ymmword ptr [rdx+480], ymm3
	vmovdqu ymm0, ymmword ptr [rdx+0]
	vmovdqu ymm1, ymmword ptr [rdx+32]
	vmovdqu ymm2, ymmword ptr [rdx+64]
	vmovdqu ymm3, ymmword ptr [rdx+96]
	vmovdqu ymm4, ymmword ptr [rdx+128]
	vmovdqu ymm5, ymmword ptr [rdx+160]
	vmovdqu ymm6, ymmword ptr [rdx+192]
	vmovdqu ymm7, ymmword ptr [rdx+224]
	vpmullw ymm8, ymm4, ymmword ptr [r9+128]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+96]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+128]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+96]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+128]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+96]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+128]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+96]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+192]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+160]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+192]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+160]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+256]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+224]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+256]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+224]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+320]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+288]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+384]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+352]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+448]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+416]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+512]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+480]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+576]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+544]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+640]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+608]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+704]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+672]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+768]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+736]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+832]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+800]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+896]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+864]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+960]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+928]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+1024]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+992]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+1088]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+1056]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+1152]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+1120]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+1216]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+1184]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+1280]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1248]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqu ymmword ptr [rdx+0], ymm6
	vmovdqu ymmword ptr [rdx+32], ymm11
	vmovdqu ymmword ptr [rdx+64], ymm7
	vmovdqu ymmword ptr [rdx+96], ymm13
	vmovdqu ymmword ptr [rdx+128], ymm2
	vmovdqu ymmword ptr [rdx+160], ymm4
	vmovdqu ymmword ptr [rdx+192], ymm10
	vmovdqu ymmword ptr [rdx+224], ymm5
	vmovdqu ymm0, ymmword ptr [rdx+256]
	vmovdqu ymm1, ymmword ptr [rdx+288]
	vmovdqu ymm2, ymmword ptr [rdx+320]
	vmovdqu ymm3, ymmword ptr [rdx+352]
	vmovdqu ymm4, ymmword ptr [rdx+384]
	vmovdqu ymm5, ymmword ptr [rdx+416]
	vmovdqu ymm6, ymmword ptr [rdx+448]
	vmovdqu ymm7, ymmword ptr [rdx+480]
	vpmullw ymm8, ymm4, ymmword ptr [r9+1952]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+1920]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm4, ymm4, ymm8
	vpsubw ymm8, ymm0, ymm4
	vpaddw ymm0, ymm0, ymm4
	vpmullw ymm9, ymm5, ymmword ptr [r9+1952]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+1920]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm5, ymm5, ymm9
	vpsubw ymm9, ymm1, ymm5
	vpaddw ymm1, ymm1, ymm5
	vpmullw ymm10, ymm6, ymmword ptr [r9+1952]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+1920]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm10, ymm2, ymm6
	vpaddw ymm2, ymm2, ymm6
	vpmullw ymm11, ymm7, ymmword ptr [r9+1952]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+1920]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm7, ymm7, ymm11
	vpsubw ymm11, ymm3, ymm7
	vpaddw ymm3, ymm3, ymm7
	vpmullw ymm12, ymm2, ymmword ptr [r9+2016]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+1984]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpsubw ymm12, ymm0, ymm2
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm13, ymm3, ymmword ptr [r9+2016]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+1984]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm3, ymm3, ymm13
	vpsubw ymm13, ymm1, ymm3
	vpaddw ymm1, ymm1, ymm3
	vpmullw ymm14, ymm10, ymmword ptr [r9+2080]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2048]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsubw ymm14, ymm8, ymm10
	vpaddw ymm8, ymm8, ymm10
	vpmullw ymm4, ymm11, ymmword ptr [r9+2080]
	vpmulhw ymm11, ymm11, ymmword ptr [r9+2048]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm11, ymm11, ymm4
	vpsubw ymm4, ymm9, ymm11
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm5, ymm1, ymmword ptr [r9+2144]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2112]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm1, ymm1, ymm5
	vpsubw ymm5, ymm0, ymm1
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm13, ymmword ptr [r9+2208]
	vpmulhw ymm13, ymm13, ymmword ptr [r9+2176]
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vpsubw ymm6, ymm12, ymm13
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm7, ymm9, ymmword ptr [r9+2272]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2240]
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm9, ymm9, ymm7
	vpsubw ymm7, ymm8, ymm9
	vpaddw ymm8, ymm8, ymm9
	vpmullw ymm2, ymm4, ymmword ptr [r9+2336]
	vpmulhw ymm4, ymm4, ymmword ptr [r9+2304]
	vpmulhw ymm2, ymm2, ymm15
	vpsubw ymm4, ymm4, ymm2
	vpsubw ymm2, ymm14, ymm4
	vpaddw ymm14, ymm14, ymm4
	vperm2i128 ymm3, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vpmullw ymm10, ymm5, ymmword ptr [r9+2400]
	vpmulhw ymm5, ymm5, ymmword ptr [r9+2368]
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm5, ymm5, ymm10
	vpsubw ymm10, ymm3, ymm5
	vpaddw ymm3, ymm3, ymm5
	vperm2i128 ymm11, ymm12, ymm6, 32
	vperm2i128 ymm6, ymm12, ymm6, 49
	vpmullw ymm1, ymm6, ymmword ptr [r9+2464]
	vpmulhw ymm6, ymm6, ymmword ptr [r9+2432]
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm6, ymm6, ymm1
	vpsubw ymm1, ymm11, ymm6
	vpaddw ymm11, ymm11, ymm6
	vperm2i128 ymm13, ymm8, ymm7, 32
	vperm2i128 ymm7, ymm8, ymm7, 49
	vpmullw ymm9, ymm7, ymmword ptr [r9+2528]
	vpmulhw ymm7, ymm7, ymmword ptr [r9+2496]
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm7, ymm7, ymm9
	vpsubw ymm9, ymm13, ymm7
	vpaddw ymm13, ymm13, ymm7
	vperm2i128 ymm4, ymm14, ymm2, 32
	vperm2i128 ymm2, ymm14, ymm2, 49
	vpmullw ymm0, ymm2, ymmword ptr [r9+2592]
	vpmulhw ymm2, ymm2, ymmword ptr [r9+2560]
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm2, ymm2, ymm0
	vpsubw ymm0, ymm4, ymm2
	vpaddw ymm4, ymm4, ymm2
	vpunpcklqdq ymm5, ymm3, ymm10
	vpunpckhqdq ymm10, ymm3, ymm10
	vpmullw ymm12, ymm10, ymmword ptr [r9+2656]
	vpmulhw ymm10, ymm10, ymmword ptr [r9+2624]
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm10, ymm10, ymm12
	vpsubw ymm12, ymm5, ymm10
	vpaddw ymm5, ymm5, ymm10
	vpunpcklqdq ymm6, ymm11, ymm1
	vpunpckhqdq ymm1, ymm11, ymm1
	vpmullw ymm8, ymm1, ymmword ptr [r9+2720]
	vpmulhw ymm1, ymm1, ymmword ptr [r9+2688]
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm1, ymm1, ymm8
	vpsubw ymm8, ymm6, ymm1
	vpaddw ymm6, ymm6, ymm1
	vpunpcklqdq ymm7, ymm13, ymm9
	vpunpckhqdq ymm9, ymm13, ymm9
	vpmullw ymm14, ymm9, ymmword ptr [r9+2784]
	vpmulhw ymm9, ymm9, ymmword ptr [r9+2752]
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm9, ymm9, ymm14
	vpsubw ymm14, ymm7, ymm9
	vpaddw ymm7, ymm7, ymm9
	vpunpcklqdq ymm2, ymm4, ymm0
	vpunpckhqdq ymm0, ymm4, ymm0
	vpmullw ymm3, ymm0, ymmword ptr [r9+2848]
	vpmulhw ymm0, ymm0, ymmword ptr [r9+2816]
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm0, ymm0, ymm3
	vpsubw ymm3, ymm2, ymm0
	vpaddw ymm2, ymm2, ymm0
	vpsllq ymm10, ymm12, 32
	vpblendd ymm10, ymm5, ymm10, 170
	vpsrlq ymm5, ymm5, 32
	vpblendd ymm12, ymm5, ymm12, 170
	vpmullw ymm11, ymm12, ymmword ptr [r9+2912]
	vpmulhw ymm12, ymm12, ymmword ptr [r9+2880]
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vpsubw ymm11, ymm10, ymm12
	vpaddw ymm10, ymm10, ymm12
	vpsllq ymm1, ymm8, 32
	vpblendd ymm1, ymm6, ymm1, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm8, ymm6, ymm8, 170
	vpmullw ymm13, ymm8, ymmword ptr [r9+2976]
	vpmulhw ymm8, ymm8, ymmword ptr [r9+2944]
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm8, ymm8, ymm13
	vpsubw ymm13, ymm1, ymm8
	vpaddw ymm1, ymm1, ymm8
	vpsllq ymm9, ymm14, 32
	vpblendd ymm9, ymm7, ymm9, 170
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm14, ymm7, ymm14, 170
	vpmullw ymm4, ymm14, ymmword ptr [r9+3040]
	vpmulhw ymm14, ymm14, ymmword ptr [r9+3008]
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm14, ymm14, ymm4
	vpsubw ymm4, ymm9, ymm14
	vpaddw ymm9, ymm9, ymm14
	vpsllq ymm0, ymm3, 32
	vpblendd ymm0, ymm2, ymm0, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm3, ymm2, ymm3, 170
	vpmullw ymm5, ymm3, ymmword ptr [r9+3104]
	vpmulhw ymm3, ymm3, ymmword ptr [r9+3072]
	vpmulhw ymm5, ymm5, ymm15
	vpsubw ymm3, ymm3, ymm5
	vpsubw ymm5, ymm0, ymm3
	vpaddw ymm0, ymm0, ymm3
	vpunpckldq ymm12, ymm10, ymm11
	vpunpckhdq ymm11, ymm10, ymm11
	vperm2i128 ymm6, ymm12, ymm11, 32
	vperm2i128 ymm11, ymm12, ymm11, 49
	vpunpckldq ymm8, ymm1, ymm13
	vpunpckhdq ymm13, ymm1, ymm13
	vperm2i128 ymm7, ymm8, ymm13, 32
	vperm2i128 ymm13, ymm8, ymm13, 49
	vpunpckldq ymm14, ymm9, ymm4
	vpunpckhdq ymm4, ymm9, ymm4
	vperm2i128 ymm2, ymm14, ymm4, 32
	vperm2i128 ymm4, ymm14, ymm4, 49
	vpunpckldq ymm3, ymm0, ymm5
	vpunpckhdq ymm5, ymm0, ymm5
	vperm2i128 ymm10, ymm3, ymm5, 32
	vperm2i128 ymm5, ymm3, ymm5, 49
	vmovdqu ymmword ptr [rdx+256], ymm6
	vmovdqu ymmword ptr [rdx+288], ymm11
	vmovdqu ymmword ptr [rdx+320], ymm7
	vmovdqu ymmword ptr [rdx+352], ymm13
	vmovdqu ymmword ptr [rdx+384], ymm2
	vmovdqu ymmword ptr [rdx+416], ymm4
	vmovdqu ymmword ptr [rdx+448], ymm10
	vmovdqu ymmword ptr [rdx+480], ymm5
	add rcx, 512
	add rdx, 1024
	sub eax, 1
	jne .Lvgproto44
	vmovdqu ymm12, ymmword ptr [r9+6400]
	vmovdqu ymm11, ymmword ptr [r9+3808]
	vmovdqu ymm10, ymmword ptr [r9+6432]
	vmovdqu ymm9, ymmword ptr [r9+6464]
	vmovdqu ymm8, ymmword ptr [r9+1440]
	mov eax, 3
.Lvgproto45:
	mov ecx, 16
.Lvgproto46:
	vmovdqu ymm0, ymmword ptr [r11+512]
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
	vmovdqu xmmword ptr [rdi], xmm0
	vmovdqu xmmword ptr [rdi+8], xmm1
	add rdi, 24
	add r11, 32
	sub ecx, 1
	jne .Lvgproto46
	add r11, 512
	sub eax, 1
	jne .Lvgproto45
	mov rdi, [r8+16000]
	mov rsi, r10
	mov rdx, r8
	lea r11, [r8+3072]
	vmovdqu ymm13, ymmword ptr [r9+3808]
	vmovdqu ymm14, ymmword ptr [r9+3840]
	vmovdqu ymm12, ymmword ptr [r9+4512]
	vmovdqu ymm11, ymmword ptr [r9+4544]
	vmovdqu ymm10, ymmword ptr [r9+6432]
	vmovdqu ymm9, ymmword ptr [r9+6464]
	mov r10d, 3
.Lvgproto47:
	xor eax, eax
	mov ecx, 16
.Lvgproto48:
	vmovdqu ymm0, ymmword ptr [rsi+rax+0]
	vpmaddwd ymm3, ymm0, ymmword ptr [rdx+2*0+rax+0]
	vpmaddwd ymm4, ymm0, ymmword ptr [rdx+2*0+rax+0+512]
	vmovdqu ymm0, ymmword ptr [rsi+rax+512]
	vpmaddwd ymm1, ymm0, ymmword ptr [rdx+2*0+rax+1024]
	vpmaddwd ymm2, ymm0, ymmword ptr [rdx+2*0+rax+1024+512]
	vpaddd ymm3, ymm3, ymm1
	vpaddd ymm4, ymm4, ymm2
	vmovdqu ymm0, ymmword ptr [rsi+rax+1024]
	vpmaddwd ymm1, ymm0, ymmword ptr [rdx+2*0+rax+2048]
	vpmaddwd ymm2, ymm0, ymmword ptr [rdx+2*0+rax+2048+512]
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
	vpaddw ymm0, ymm0, ymmword ptr [r11+rax]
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
	vmovdqu xmmword ptr [rdi], xmm0
	vmovdqu xmmword ptr [rdi+8], xmm1
	add rdi, 24
	add rax, 32
	sub ecx, 1
	jne .Lvgproto48
	add rsi, 1536
	add r11, 1024
	sub r10d, 1
	jne .Lvgproto47
	vzeroupper
	ret
.section .rodata.vgproto,"a",@progbits
.p2align 6
vg_proto_tbl:
.word 3329,3329,3329,3329,3329,3329,3329,3329,3329,3329,3329,3329,3329,3329,3329,3329
.word 2571,2571,2571,2571,2571,2571,2571,2571,2571,2571,2571,2571,2571,2571,2571,2571
.word 31499,31499,31499,31499,31499,31499,31499,31499,31499,31499,31499,31499,31499,31499,31499,31499
.word 2970,2970,2970,2970,2970,2970,2970,2970,2970,2970,2970,2970,2970,2970,2970,2970
.word 14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746
.word 1493,1493,1493,1493,1493,1493,1493,1493,1493,1493,1493,1493,1493,1493,1493,1493
.word 13525,13525,13525,13525,13525,13525,13525,13525,13525,13525,13525,13525,13525,13525,13525,13525
.word 1422,1422,1422,1422,1422,1422,1422,1422,1422,1422,1422,1422,1422,1422,1422,1422
.word 53134,53134,53134,53134,53134,53134,53134,53134,53134,53134,53134,53134,53134,53134,53134,53134
.word 3158,3158,3158,3158,3158,3158,3158,3158,3158,3158,3158,3158,3158,3158,3158,3158
.word 44630,44630,44630,44630,44630,44630,44630,44630,44630,44630,44630,44630,44630,44630,44630,44630
.word 622,622,622,622,622,622,622,622,622,622,622,622,622,622,622,622
.word 27758,27758,27758,27758,27758,27758,27758,27758,27758,27758,27758,27758,27758,27758,27758,27758
.word 1577,1577,1577,1577,1577,1577,1577,1577,1577,1577,1577,1577,1577,1577,1577,1577
.word 61737,61737,61737,61737,61737,61737,61737,61737,61737,61737,61737,61737,61737,61737,61737,61737
.word 182,182,182,182,182,182,182,182,182,182,182,182,182,182,182,182
.word 49846,49846,49846,49846,49846,49846,49846,49846,49846,49846,49846,49846,49846,49846,49846,49846
.word 573,573,573,573,573,573,573,573,2004,2004,2004,2004,2004,2004,2004,2004
.word 59709,59709,59709,59709,59709,59709,59709,59709,17364,17364,17364,17364,17364,17364,17364,17364
.word 264,264,264,264,264,264,264,264,383,383,383,383,383,383,383,383
.word 39176,39176,39176,39176,39176,39176,39176,39176,36479,36479,36479,36479,36479,36479,36479,36479
.word 2500,2500,2500,2500,2500,2500,2500,2500,1458,1458,1458,1458,1458,1458,1458,1458
.word 5572,5572,5572,5572,5572,5572,5572,5572,64434,64434,64434,64434,64434,64434,64434,64434
.word 1727,1727,1727,1727,1727,1727,1727,1727,3199,3199,3199,3199,3199,3199,3199,3199
.word 21439,21439,21439,21439,21439,21439,21439,21439,39295,39295,39295,39295,39295,39295,39295,39295
.word 1223,1223,1223,1223,652,652,652,652,2777,2777,2777,2777,1015,1015,1015,1015
.word 59847,59847,59847,59847,59020,59020,59020,59020,1497,1497,1497,1497,30967,30967,30967,30967
.word 2036,2036,2036,2036,1491,1491,1491,1491,3047,3047,3047,3047,1785,1785,1785,1785
.word 41972,41972,41972,41972,20179,20179,20179,20179,20711,20711,20711,20711,25081,25081,25081,25081
.word 516,516,516,516,3321,3321,3321,3321,3009,3009,3009,3009,2663,2663,2663,2663
.word 52740,52740,52740,52740,26617,26617,26617,26617,16065,16065,16065,16065,53095,53095,53095,53095
.word 1711,1711,1711,1711,2167,2167,2167,2167,126,126,126,126,1469,1469,1469,1469
.word 9135,9135,9135,9135,64887,64887,64887,64887,39550,39550,39550,39550,27837,27837,27837,27837
.word 2226,2226,430,430,555,555,843,843,2078,2078,871,871,1550,1550,105,105
.word 65202,65202,11182,11182,54059,54059,13387,13387,33310,33310,51303,51303,20494,20494,43881,43881
.word 422,422,587,587,177,177,3094,3094,3038,3038,2869,2869,1574,1574,1653,1653
.word 37798,37798,13131,13131,945,945,60950,60950,50654,50654,23093,23093,6182,6182,5493,5493
.word 3083,3083,778,778,1159,1159,3182,3182,2552,2552,1483,1483,2727,2727,1119,1119
.word 32011,32011,33034,33034,10631,10631,30318,30318,29176,29176,46795,46795,36775,36775,12639,12639
.word 1739,1739,644,644,2457,2457,349,349,418,418,329,329,3173,3173,3254,3254
.word 47051,47051,20100,20100,17561,17561,18525,18525,51106,51106,19529,19529,60261,60261,52918,52918
.word 1353,3027,1353,302,1353,495,1353,2834,1353,3155,1353,174,1353,2093,1353,1236
.word 20553,21715,20553,43822,20553,57071,20553,8466,20553,54611,20553,10926,20553,48941,20553,16596
.word 1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353,1353
.word 20553,20553,20553,20553,20553,20553,20553,20553,20553,20553,20553,20553,20553,20553,20553,20553
.word 770,256,1798,1284,2826,2312,3854,3340,770,256,1798,1284,2826,2312,3854,3340
.word 1353,1076,1353,2253,1353,2822,1353,507,1353,3023,1353,306,1353,237,1353,3092
.word 20553,24628,20553,40909,20553,48390,20553,17147,20553,35023,20553,30514,20553,63469,20553,2068
.word 1353,2189,1353,1140,1353,3037,1353,292,1353,1636,1353,1693,1353,2323,1353,1006
.word 20553,57229,20553,8308,20553,53981,20553,11556,20553,62052,20553,3485,20553,4627,20553,60910
.word 1353,865,1353,2464,1353,864,1353,2465,1353,1270,1353,2059,1353,2019,1353,1310
.word 20553,5729,20553,59808,20553,9056,20553,56481,20553,34550,20553,30987,20553,32995,20553,32542
.word 1353,491,1353,2838,1353,44,1353,3285,1353,1760,1353,1569,1353,334,1353,2995
.word 20553,4843,20553,60694,20553,50220,20553,15317,20553,42720,20553,22817,20553,2894,20553,62643
.word 1353,2241,1353,1088,1353,3062,1353,267,1353,2636,1353,693,1353,243,1353,3086
.word 20553,15297,20553,50240,20553,36342,20553,29195,20553,11852,20553,53685,20553,43507,20553,22030
.word 1353,2118,1353,1211,1353,122,1353,3207,1353,1551,1353,1778,1353,1834,1353,1495
.word 20553,31302,20553,34235,20553,52858,20553,12679,20553,17167,20553,48370,20553,58666,20553,6871
.word 1353,3036,1353,293,1353,2740,1353,589,1353,3072,1353,257,1353,1733,1353,1596
.word 20553,57308,20553,8229,20553,59060,20553,6477,20553,3072,20553,62465,20553,1477,20553,64060
.word 1812,1812,1812,1812,1812,1812,1812,1812,1812,1812,1812,1812,1812,1812,1812,1812
.word 788,788,788,788,788,788,788,788,788,788,788,788,788,788,788,788
.word 287,287,287,287,287,287,287,287,287,287,287,287,287,287,287,287
.word 28191,28191,28191,28191,28191,28191,28191,28191,28191,28191,28191,28191,28191,28191,28191,28191
.word 202,202,202,202,202,202,202,202,202,202,202,202,202,202,202,202
.word 48842,48842,48842,48842,48842,48842,48842,48842,48842,48842,48842,48842,48842,48842,48842,48842
.word 962,962,962,962,962,962,962,962,962,962,962,962,962,962,962,962
.word 10690,10690,10690,10690,10690,10690,10690,10690,10690,10690,10690,10690,10690,10690,10690,10690
.word 2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127,2127
.word 1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359,1359
.word 1855,1855,1855,1855,1855,1855,1855,1855,1855,1855,1855,1855,1855,1855,1855,1855
.word 54335,54335,54335,54335,54335,54335,54335,54335,54335,54335,54335,54335,54335,54335,54335,54335
.word 1468,1468,1468,1468,1468,1468,1468,1468,1468,1468,1468,1468,1468,1468,1468,1468
.word 31164,31164,31164,31164,31164,31164,31164,31164,31164,31164,31164,31164,31164,31164,31164,31164
.word 2648,2648,2648,2648,2648,2648,2648,2648,1017,1017,1017,1017,1017,1017,1017,1017
.word 37464,37464,37464,37464,37464,37464,37464,37464,24313,24313,24313,24313,24313,24313,24313,24313
.word 732,732,732,732,732,732,732,732,608,608,608,608,608,608,608,608
.word 55004,55004,55004,55004,55004,55004,55004,55004,8800,8800,8800,8800,8800,8800,8800,8800
.word 1787,1787,1787,1787,1787,1787,1787,1787,411,411,411,411,411,411,411,411
.word 18427,18427,18427,18427,18427,18427,18427,18427,8859,8859,8859,8859,8859,8859,8859,8859
.word 3124,3124,3124,3124,3124,3124,3124,3124,1758,1758,1758,1758,1758,1758,1758,1758
.word 26676,26676,26676,26676,26676,26676,26676,26676,49374,49374,49374,49374,49374,49374,49374,49374
.word 2476,2476,2476,2476,3239,3239,3239,3239,3058,3058,3058,3058,830,830,830,830
.word 19884,19884,19884,19884,37287,37287,37287,37287,49650,49650,49650,49650,56638,56638,56638,56638
.word 107,107,107,107,1908,1908,1908,1908,3082,3082,3082,3082,2378,2378,2378,2378
.word 37227,37227,37227,37227,9076,9076,9076,9076,35338,35338,35338,35338,18250,18250,18250,18250
.word 2931,2931,2931,2931,961,961,961,961,1821,1821,1821,1821,2604,2604,2604,2604
.word 13427,13427,13427,13427,14017,14017,14017,14017,36381,36381,36381,36381,52780,52780,52780,52780
.word 448,448,448,448,2264,2264,2264,2264,677,677,677,677,2054,2054,2054,2054
.word 16832,16832,16832,16832,4312,4312,4312,4312,41381,41381,41381,41381,47622,47622,47622,47622
.word 817,817,1097,1097,603,603,610,610,1322,1322,2044,2044,1864,1864,384,384
.word 34353,34353,20297,20297,25435,25435,2146,2146,58154,58154,15356,15356,24392,24392,33152,33152
.word 2114,2114,3193,3193,1218,1218,1994,1994,2455,2455,220,220,2142,2142,1670,1670
.word 44610,44610,59257,59257,10946,10946,50634,50634,24215,24215,54492,54492,16990,16990,14470,14470
.word 2144,2144,1799,1799,2051,2051,794,794,1819,1819,2475,2475,2459,2459,478,478
.word 10336,10336,44039,44039,57603,57603,45338,45338,43035,43035,23211,23211,10907,10907,48094,48094
.word 3221,3221,3021,3021,996,996,991,991,958,958,1869,1869,1522,1522,1628,1628
.word 31637,31637,41677,41677,28644,28644,45279,45279,23998,23998,7757,7757,48114,48114,23132,23132
.word 1353,2605,1353,724,1353,3237,1353,92,1353,2978,1353,351,1353,2328,1353,1001
.word 20553,49453,20553,16084,20553,43941,20553,21596,20553,53666,20553,11871,20553,53528,20553,12009
.word 1353,1367,1353,1962,1353,3282,1353,47,1353,1449,1353,1880,1353,1913,1353,1416
.word 20553,39511,20553,26026,20553,25298,20553,40239,20553,28841,20553,36696,20553,57977,20553,7560
.word 1353,111,1353,3218,1353,2166,1353,1163,1353,86,1353,3243,1353,2218,1353,1111
.word 20553,23919,20553,41618,20553,2678,20553,62859,20553,41558,20553,23979,20553,26282,20553,39255
.word 1353,310,1353,3019,1353,21,1353,3308,1353,840,1353,2489,1353,916,1353,2413
.word 20553,17206,20553,48331,20553,61205,20553,4332,20553,23368,20553,42169,20553,32660,20553,32877
.word 1353,2081,1353,1248,1353,2729,1353,600,1353,2632,1353,697,1353,3314,1353,15
.word 20553,23329,20553,42208,20553,30121,20553,35416,20553,25160,20553,40377,20553,49906,20553,15631
.word 1353,1823,1353,1506,1353,2733,1353,596,1353,2792,1353,537,1353,318,1353,3011
.word 20553,29727,20553,35810,20553,16813,20553,48724,20553,17128,20553,48409,20553,56126,20553,9411
.word 1353,2895,1353,434,1353,1968,1353,1361,1353,2153,1353,1176,1353,715,1353,2614
.word 20553,2127,20553,63410,20553,6064,20553,59473,20553,45929,20553,19608,20553,46027,20553,19510
.word 1353,1877,1353,1452,1353,2887,1353,442,1353,2294,1353,1035,1353,1487,1353,1842
.word 20553,46677,20553,18860,20553,28743,20553,36794,20553,35574,20553,29963,20553,33487,20553,32050
.word 1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768
.word 1665,1665,1665,1665,1665,1665,1665,1665,1665,1665,1665,1665,1665,1665,1665,1665
.word 256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256
.word 514,514,514,514,514,514,514,514,514,514,514,514,514,514,514,514
.word 32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1
.word 62209,62209,62209,62209,62209,62209,62209,62209,62209,62209,62209,62209,62209,62209,62209,62209
.word 3329,0,3329,0,3329,0,3329,0,3329,0,3329,0,3329,0,3329,0
.word 256,513,1027,1284,1798,2055,2569,2826,1284,1541,2055,2312,2826,3083,3597,3854
.word 4095,4095,4095,4095,4095,4095,4095,4095,4095,4095,4095,4095,4095,4095,4095,4095
.word 1628,1628,991,991,1522,1522,996,996,1869,1869,3021,3021,958,958,3221,3221
.word 23132,23132,45279,45279,48114,48114,28644,28644,7757,7757,41677,41677,23998,23998,31637,31637
.word 478,478,794,794,2459,2459,2051,2051,2475,2475,1799,1799,1819,1819,2144,2144
.word 48094,48094,45338,45338,10907,10907,57603,57603,23211,23211,44039,44039,43035,43035,10336,10336
.word 1670,1670,1994,1994,2142,2142,1218,1218,220,220,3193,3193,2455,2455,2114,2114
.word 14470,14470,50634,50634,16990,16990,10946,10946,54492,54492,59257,59257,24215,24215,44610,44610
.word 384,384,610,610,1864,1864,603,603,2044,2044,1097,1097,1322,1322,817,817
.word 33152,33152,2146,2146,24392,24392,25435,25435,15356,15356,20297,20297,58154,58154,34353,34353
.word 2054,2054,2264,2264,2054,2054,2264,2264,677,677,448,448,677,677,448,448
.word 47622,47622,4312,4312,47622,47622,4312,4312,41381,41381,16832,16832,41381,41381,16832,16832
.word 2604,2604,961,961,2604,2604,961,961,1821,1821,2931,2931,1821,1821,2931,2931
.word 52780,52780,14017,14017,52780,52780,14017,14017,36381,36381,13427,13427,36381,36381,13427,13427
.word 2378,2378,1908,1908,2378,2378,1908,1908,3082,3082,107,107,3082,3082,107,107
.word 18250,18250,9076,9076,18250,18250,9076,9076,35338,35338,37227,37227,35338,35338,37227,37227
.word 830,830,3239,3239,830,830,3239,3239,3058,3058,2476,2476,3058,3058,2476,2476
.word 56638,56638,37287,37287,56638,56638,37287,37287,49650,49650,19884,19884,49650,49650,19884,19884
.word 1758,1758,3124,3124,1758,1758,3124,3124,1758,1758,3124,3124,1758,1758,3124,3124
.word 49374,49374,26676,26676,49374,49374,26676,26676,49374,49374,26676,26676,49374,49374,26676,26676
.word 2285,2285,2285,2285,2285,2285,2285,2285,2285,2285,2285,2285,2285,2285,2285,2285
.word 65517,65517,65517,65517,65517,65517,65517,65517,65517,65517,65517,65517,65517,65517,65517,65517
.word 411,411,1787,1787,411,411,1787,1787,411,411,1787,1787,411,411,1787,1787
.word 8859,8859,18427,18427,8859,8859,18427,18427,8859,8859,18427,18427,8859,8859,18427,18427
.word 608,608,732,732,608,608,732,732,608,608,732,732,608,608,732,732
.word 8800,8800,55004,55004,8800,8800,55004,55004,8800,8800,55004,55004,8800,8800,55004,55004
.word 1017,1017,2648,2648,1017,1017,2648,2648,1017,1017,2648,2648,1017,1017,2648,2648
.word 24313,24313,37464,37464,24313,24313,37464,37464,24313,24313,37464,37464,24313,24313,37464,37464
.word 3254,3254,349,349,3173,3173,2457,2457,329,329,644,644,418,418,1739,1739
.word 52918,52918,18525,18525,60261,60261,17561,17561,19529,19529,20100,20100,51106,51106,47051,47051
.word 1119,1119,3182,3182,2727,2727,1159,1159,1483,1483,778,778,2552,2552,3083,3083
.word 12639,12639,30318,30318,36775,36775,10631,10631,46795,46795,33034,33034,29176,29176,32011,32011
.word 1653,1653,3094,3094,1574,1574,177,177,2869,2869,587,587,3038,3038,422,422
.word 5493,5493,60950,60950,6182,6182,945,945,23093,23093,13131,13131,50654,50654,37798,37798
.word 105,105,843,843,1550,1550,555,555,871,871,430,430,2078,2078,2226,2226
.word 43881,43881,13387,13387,20494,20494,54059,54059,51303,51303,11182,11182,33310,33310,65202,65202
.word 1469,1469,2167,2167,1469,1469,2167,2167,126,126,1711,1711,126,126,1711,1711
.word 27837,27837,64887,64887,27837,27837,64887,64887,39550,39550,9135,9135,39550,39550,9135,9135
.word 2663,2663,3321,3321,2663,2663,3321,3321,3009,3009,516,516,3009,3009,516,516
.word 53095,53095,26617,26617,53095,53095,26617,26617,16065,16065,52740,52740,16065,16065,52740,52740
.word 1785,1785,1491,1491,1785,1785,1491,1491,3047,3047,2036,2036,3047,3047,2036,2036
.word 25081,25081,20179,20179,25081,25081,20179,20179,20711,20711,41972,41972,20711,20711,41972,41972
.word 1015,1015,652,652,1015,1015,652,652,2777,2777,1223,1223,2777,2777,1223,1223
.word 30967,30967,59020,59020,30967,30967,59020,59020,1497,1497,59847,59847,1497,1497,59847,59847
.word 3199,3199,1727,1727,3199,3199,1727,1727,3199,3199,1727,1727,3199,3199,1727,1727
.word 39295,39295,21439,21439,39295,39295,21439,21439,39295,39295,21439,21439,39295,39295,21439,21439
.word 1458,1458,2500,2500,1458,1458,2500,2500,1458,1458,2500,2500,1458,1458,2500,2500
.word 64434,64434,5572,5572,64434,64434,5572,5572,64434,64434,5572,5572,64434,64434,5572,5572
.word 383,383,264,264,383,383,264,264,383,383,264,264,383,383,264,264
.word 36479,36479,39176,39176,36479,36479,39176,39176,36479,36479,39176,39176,36479,36479,39176,39176
.word 2004,2004,573,573,2004,2004,573,573,2004,2004,573,573,2004,2004,573,573
.word 17364,17364,59709,59709,17364,17364,59709,59709,17364,17364,59709,59709,17364,17364,59709,59709
.word 0,0,2,0,4,0,6,0,1,0,3,0,5,0,7,0
.word 512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512
.word 3063,3063,3063,3063,3063,3063,3063,3063,3063,3063,3063,3063,3063,3063,3063,3063
.word 33015,33015,33015,33015,33015,33015,33015,33015,33015,33015,33015,33015,33015,33015,33015,33015
.word 1250,1250,1250,1250,1250,1250,1250,1250,1250,1250,1250,1250,1250,1250,1250,1250
.word 2882,2882,2882,2882,2882,2882,2882,2882,2882,2882,2882,2882,2882,2882,2882,2882
.word 45378,45378,45378,45378,45378,45378,45378,45378,45378,45378,45378,45378,45378,45378,45378,45378
.word 1664,1664,1664,1664,1664,1664,1664,1664,1664,1664,1664,1664,1664,1664,1664,1664
.word 1023,1023,1023,1023,1023,1023,1023,1023,1023,1023,1023,1023,1023,1023,1023,1023
.word 1,1024,1,1024,1,1024,1,1024,1,1024,1,1024,1,1024,1,1024
.word 12,0,0,0,12,0,0,0,12,0,0,0,12,0,0,0
.word 256,770,2052,2569,3083,32896,32896,32896,256,770,2052,2569,3083,32896,32896,32896
.word 104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104
.word 3270,3270,3270,3270,3270,3270,3270,3270,3270,3270,3270,3270,3270,3270,3270,3270
.word 65222,65222,65222,65222,65222,65222,65222,65222,65222,65222,65222,65222,65222,65222,65222,65222
.word 15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15
.word 1,16,1,16,1,16,1,16,1,16,1,16,1,16,1,16
.word 1024,3080,1281,3337,1538,3594,1795,3851,1024,3080,1281,3337,1538,3594,1795,3851
.word 0,0,4,0,1,0,5,0,2,0,6,0,3,0,7,0
.word 256,513,770,1027,1541,1798,2055,2312,770,1027,1284,1541,2055,2312,2569,2826
.word 64,16,4,1,64,16,4,1,64,16,4,1,64,16,4,1
.word 32736,32736,32736,32736,32736,32736,32736,32736,32736,32736,32736,32736,32736,32736,32736,32736
.word 15,240,15,240,15,240,15,240,15,240,15,240,15,240,15,240
.word 2048,128,2048,128,2048,128,2048,128,2048,128,2048,128,2048,128,2048,128
.word 0,0,257,257,514,514,771,771,1028,1028,1285,1285,1542,1542,1799,1799
.word 832,832,832,832,832,832,832,832,832,832,832,832,832,832,832,832
.word 2497,2497,2497,2497,2497,2497,2497,2497,2497,2497,2497,2497,2497,2497,2497,2497
.word 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1
.word 1,4096,1,4096,1,4096,1,4096,1,4096,1,4096,1,4096,1,4096
.word 256,1026,1541,2312,3082,3597,32896,32896,256,1026,1541,2312,3082,3597,32896,32896
.word 625,625,625,625,625,625,625,625,625,625,625,625,625,625,625,625
.word 2435,2435,2435,2435,2435,2435,2435,2435,2435,2435,2435,2435,2435,2435,2435,2435
.word 25219,25219,25219,25219,25219,25219,25219,25219,25219,25219,25219,25219,25219,25219,25219,25219
.word 2047,2047,2047,2047,2047,2047,2047,2047,2047,2047,2047,2047,2047,2047,2047,2047
.word 1,2048,1,2048,1,2048,1,2048,1,2048,1,2048,1,2048,1,2048
.word 10,0,0,0,10,0,0,0,10,0,0,0,10,0,0,0
.word 0,0,0,0,20,0,0,0,0,0,0,0,20,0,0,0
.word 52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52
.word 3211,3211,3211,3211,3211,3211,3211,3211,3211,3211,3211,3211,3211,3211,3211,3211
.word 64907,64907,64907,64907,64907,64907,64907,64907,64907,64907,64907,64907,64907,64907,64907,64907
.word 31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31
.word 1,32,1,32,1,32,1,32,1,32,1,32,1,32,1,32
.word 22,0,0,0,22,0,0,0,22,0,0,0,22,0,0,0
.word 256,770,2052,2569,3083,32896,32896,32896,0,0,0,0,0,0,0,0
.word 256,513,770,1284,1541,1798,2312,2569,1027,1284,1541,2055,2312,2569,3083,3340
.word 0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0
.word 0,0,0,0,2,0,0,0,0,0,0,0,2,0,0,0
.word 32,4,1,32,8,1,32,4,32,4,1,32,8,1,32,4
.word 32752,32752,32752,32752,32752,32752,32752,32752,32752,32752,32752,32752,32752,32752,32752,32752
.word 31,992,124,3968,496,62,1984,248,31,992,124,3968,496,62,1984,248
.word 1024,32,256,8,64,512,16,128,1024,32,256,8,64,512,16,128
.word 256,256,513,513,770,1027,1027,1284,1541,1541,1798,1798,2055,2312,2312,2569
.text
