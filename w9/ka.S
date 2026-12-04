.intel_syntax noprefix
.text
.globl vg_p384_sqr4_avx2
.p2align 5
vg_p384_sqr4_avx2:
	vmovdqu ymm15, YMMWORD PTR [r10+32]
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+96]
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+128]
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+96]
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+96]
	vpaddq ymm5, ymm5, YMMWORD PTR [r10+96]
	vpaddq ymm6, ymm6, YMMWORD PTR [r10+96]
	vpaddq ymm7, ymm7, YMMWORD PTR [r10+96]
	vpsrlq ymm8, ymm7, 48
	vpsllq ymm9, ymm8, 32
	vpaddq ymm0, ymm0, ymm8
	vpsubq ymm0, ymm0, ymm9
	vpaddq ymm2, ymm2, ymm8
	vpaddq ymm2, ymm2, ymm9
	vpsrlq ymm12, ymm7, 24
	vpand ymm13, ymm7, ymm15
	vpand ymm11, ymm12, ymm15
	vpsrlq ymm14, ymm6, 48
	vpaddq ymm10, ymm13, ymm14
	vmovdqu YMMWORD PTR [rdi+1440], ymm10
	vpsllq ymm9, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+1184], ymm9
	vmovdqu YMMWORD PTR [rdi+1472], ymm11
	vpsllq ymm9, ymm11, 1
	vmovdqu YMMWORD PTR [rdi+1216], ymm9
	vpsrlq ymm12, ymm6, 24
	vpand ymm13, ymm6, ymm15
	vpand ymm11, ymm12, ymm15
	vpsrlq ymm14, ymm5, 48
	vpaddq ymm10, ymm13, ymm14
	vmovdqu YMMWORD PTR [rdi+1376], ymm10
	vpsllq ymm9, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+1120], ymm9
	vmovdqu YMMWORD PTR [rdi+1408], ymm11
	vpsllq ymm9, ymm11, 1
	vmovdqu YMMWORD PTR [rdi+1152], ymm9
	vpsrlq ymm12, ymm5, 24
	vpand ymm13, ymm5, ymm15
	vpand ymm11, ymm12, ymm15
	vpsrlq ymm14, ymm4, 48
	vpaddq ymm10, ymm13, ymm14
	vmovdqu YMMWORD PTR [rdi+1312], ymm10
	vpsllq ymm9, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+1056], ymm9
	vmovdqu YMMWORD PTR [rdi+1344], ymm11
	vpsllq ymm9, ymm11, 1
	vmovdqu YMMWORD PTR [rdi+1088], ymm9
	vpsrlq ymm12, ymm4, 24
	vpand ymm13, ymm4, ymm15
	vpand ymm11, ymm12, ymm15
	vpsrlq ymm14, ymm3, 48
	vpaddq ymm10, ymm13, ymm14
	vmovdqu YMMWORD PTR [rdi+1248], ymm10
	vpsllq ymm9, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+992], ymm9
	vmovdqu YMMWORD PTR [rdi+1280], ymm11
	vpsllq ymm9, ymm11, 1
	vmovdqu YMMWORD PTR [rdi+1024], ymm9
	vpsrlq ymm12, ymm3, 24
	vpand ymm13, ymm3, ymm15
	vpand ymm7, ymm12, ymm15
	vpsrlq ymm14, ymm2, 48
	vpaddq ymm6, ymm13, ymm14
	vpsllq ymm9, ymm6, 1
	vmovdqu YMMWORD PTR [rdi+928], ymm9
	vpsllq ymm9, ymm7, 1
	vmovdqu YMMWORD PTR [rdi+960], ymm9
	vpsrlq ymm12, ymm2, 24
	vpand ymm13, ymm2, ymm15
	vpand ymm5, ymm12, ymm15
	vpsrlq ymm14, ymm1, 48
	vpaddq ymm4, ymm13, ymm14
	vpsllq ymm9, ymm4, 1
	vmovdqu YMMWORD PTR [rdi+864], ymm9
	vpsllq ymm9, ymm5, 1
	vmovdqu YMMWORD PTR [rdi+896], ymm9
	vpsrlq ymm12, ymm1, 24
	vpand ymm13, ymm1, ymm15
	vpand ymm3, ymm12, ymm15
	vpsrlq ymm14, ymm0, 48
	vpaddq ymm2, ymm13, ymm14
	vpsllq ymm9, ymm2, 1
	vmovdqu YMMWORD PTR [rdi+704], ymm9
	vpsllq ymm9, ymm3, 1
	vmovdqu YMMWORD PTR [rdi+832], ymm9
	vpsrlq ymm12, ymm0, 24
	vpand ymm13, ymm0, ymm15
	vpand ymm1, ymm12, ymm15
	vmovdqa ymm0, ymm13
	vpsllq ymm9, ymm1, 1
	vmovdqu YMMWORD PTR [rdi+672], ymm9
	vpmuludq ymm8, ymm0, ymm0
	vmovdqa ymm10, ymm8
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+672]
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+8096], ymm10
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+704]
	vpmuludq ymm9, ymm1, ymm1
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+832]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+704]
	vpaddq ymm8, ymm8, ymm9
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm12, ymm10, ymm9
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+864]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+832]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, ymm2
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+896]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+864]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+832]
	vpaddq ymm8, ymm8, ymm9
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm13, ymm10, ymm9
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+928]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+896]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+864]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, ymm3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+960]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+928]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+896]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+864]
	vpaddq ymm8, ymm8, ymm9
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm14, ymm10, ymm9
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+992]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+960]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+928]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+896]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, ymm4
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+1504], ymm8
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1024]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+992]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+960]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+928]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+896]
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+1792], ymm8
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1056]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+992]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+960]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+928]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, ymm5
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+1824], ymm8
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1088]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+992]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+960]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+928]
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+1856], ymm8
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1120]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+992]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+960]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, ymm6
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+1952], ymm8
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1152]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+992]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+960]
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+2048], ymm8
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1184]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+992]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, ymm7
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+2080], ymm8
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+992]
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+3264], ymm8
	vpmuludq ymm8, ymm1, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+3968], ymm8
	vpmuludq ymm8, ymm2, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+4000], ymm8
	vpmuludq ymm8, ymm3, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+7936], ymm8
	vpmuludq ymm8, ymm4, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+7968], ymm8
	vpmuludq ymm8, ymm5, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+8000], ymm8
	vpmuludq ymm8, ymm6, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vmovdqu YMMWORD PTR [rdi+8032], ymm8
	vpmuludq ymm8, ymm7, YMMWORD PTR [rdi+1216]
	vmovdqu YMMWORD PTR [rdi+8064], ymm8
	vmovdqu ymm0, YMMWORD PTR [rdi+1248]
	vmovdqu ymm1, YMMWORD PTR [rdi+1280]
	vmovdqu ymm2, YMMWORD PTR [rdi+1312]
	vmovdqu ymm3, YMMWORD PTR [rdi+1344]
	vmovdqu ymm4, YMMWORD PTR [rdi+1376]
	vmovdqu ymm5, YMMWORD PTR [rdi+1408]
	vmovdqu ymm6, YMMWORD PTR [rdi+1440]
	vmovdqu ymm7, YMMWORD PTR [rdi+1472]
	vmovdqu ymm8, YMMWORD PTR [rdi+1504]
	vpaddq ymm10, ymm8, ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+1792]
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+1792], ymm10
	vmovdqu ymm8, YMMWORD PTR [rdi+1824]
	vpaddq ymm10, ymm8, ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+1856]
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+1856], ymm10
	vmovdqu ymm8, YMMWORD PTR [rdi+1952]
	vpaddq ymm10, ymm8, ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+2048]
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+2048], ymm10
	vmovdqu ymm8, YMMWORD PTR [rdi+2080]
	vpaddq ymm10, ymm8, ymm11
	vmovdqu ymm8, YMMWORD PTR [rdi+3264]
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+3264], ymm10
	vpmuludq ymm8, ymm0, ymm0
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+3968]
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1024]
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+4000]
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+4000], ymm10
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1056]
	vpmuludq ymm9, ymm1, ymm1
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+7936]
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1088]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1056]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+7968]
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+7968], ymm10
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1120]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, ymm2
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+8000]
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1152]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1088]
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+8032]
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+8032], ymm10
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1184]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, ymm3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, YMMWORD PTR [rdi+8064]
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1120]
	vpaddq ymm8, ymm8, ymm9
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+1248], ymm10
	vpmuludq ymm8, ymm1, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, ymm4
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm2, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1152]
	vpaddq ymm8, ymm8, ymm9
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+1280], ymm10
	vpmuludq ymm8, ymm3, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpmuludq ymm9, ymm5, ymm5
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm4, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1184]
	vpaddq ymm8, ymm8, ymm9
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+1312], ymm10
	vpmuludq ymm8, ymm5, YMMWORD PTR [rdi+1216]
	vpmuludq ymm9, ymm6, ymm6
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm10, ymm8, ymm11
	vpmuludq ymm8, ymm6, YMMWORD PTR [rdi+1216]
	vpand ymm9, ymm8, ymm15
	vpsrlq ymm11, ymm8, 24
	vpsllq ymm9, ymm9, 24
	vpaddq ymm10, ymm10, ymm9
	vmovdqu YMMWORD PTR [rdi+1344], ymm10
	vpmuludq ymm8, ymm7, ymm7
	vpaddq ymm10, ymm8, ymm11
	vmovdqu YMMWORD PTR [rdi+1376], ymm10
	vmovdqu YMMWORD PTR [rdi+1408], ymm12
	vmovdqu YMMWORD PTR [rdi+1440], ymm13
	vmovdqu YMMWORD PTR [rdi+1472], ymm14
	vmovdqu ymm15, YMMWORD PTR [r10]
	vmovdqu ymm8, YMMWORD PTR [rdi+4000]
	vpsllq ymm9, ymm8, 32
	vpand ymm9, ymm9, ymm15
	vpaddq ymm13, ymm8, ymm9
	vpsubq ymm9, ymm8, ymm9
	vpaddq ymm0, ymm9, YMMWORD PTR [rdi+8096]
	vmovdqa ymm10, ymm13
	vmovdqu ymm12, YMMWORD PTR [rdi+7968]
	vpsllq ymm9, ymm12, 32
	vpand ymm9, ymm9, ymm15
	vpsrlq ymm8, ymm8, 16
	vpaddq ymm9, ymm9, ymm8
	vpaddq ymm13, ymm12, ymm9
	vpsubq ymm9, ymm12, ymm9
	vpaddq ymm1, ymm9, YMMWORD PTR [rdi+1408]
	vmovdqa ymm11, ymm13
	vmovdqu ymm8, YMMWORD PTR [rdi+8032]
	vpsllq ymm9, ymm8, 32
	vpand ymm9, ymm9, ymm15
	vpsrlq ymm12, ymm12, 16
	vpaddq ymm9, ymm9, ymm12
	vpaddq ymm13, ymm8, ymm9
	vpsubq ymm9, ymm8, ymm9
	vpaddq ymm2, ymm9, YMMWORD PTR [rdi+1440]
	vpaddq ymm2, ymm2, ymm10
	vmovdqa ymm10, ymm13
	vmovdqu ymm12, YMMWORD PTR [rdi+1248]
	vpsllq ymm9, ymm12, 32
	vpand ymm9, ymm9, ymm15
	vpsrlq ymm8, ymm8, 16
	vpaddq ymm9, ymm9, ymm8
	vpaddq ymm13, ymm12, ymm9
	vpsubq ymm9, ymm12, ymm9
	vpaddq ymm3, ymm9, YMMWORD PTR [rdi+1472]
	vpaddq ymm3, ymm3, ymm11
	vmovdqa ymm11, ymm13
	vmovdqu ymm8, YMMWORD PTR [rdi+1280]
	vpsllq ymm9, ymm8, 32
	vpand ymm9, ymm9, ymm15
	vpsrlq ymm12, ymm12, 16
	vpaddq ymm9, ymm9, ymm12
	vpaddq ymm13, ymm8, ymm9
	vpsubq ymm9, ymm8, ymm9
	vpaddq ymm4, ymm9, YMMWORD PTR [rdi+1792]
	vpaddq ymm4, ymm4, ymm10
	vmovdqa ymm10, ymm13
	vmovdqu ymm12, YMMWORD PTR [rdi+1312]
	vpsllq ymm9, ymm12, 32
	vpand ymm9, ymm9, ymm15
	vpsrlq ymm8, ymm8, 16
	vpaddq ymm9, ymm9, ymm8
	vpaddq ymm13, ymm12, ymm9
	vpsubq ymm9, ymm12, ymm9
	vpaddq ymm5, ymm9, YMMWORD PTR [rdi+1856]
	vpaddq ymm5, ymm5, ymm11
	vmovdqa ymm11, ymm13
	vmovdqu ymm8, YMMWORD PTR [rdi+1344]
	vpsllq ymm9, ymm8, 32
	vpand ymm9, ymm9, ymm15
	vpsrlq ymm12, ymm12, 16
	vpaddq ymm9, ymm9, ymm12
	vpaddq ymm13, ymm8, ymm9
	vpsubq ymm9, ymm8, ymm9
	vpaddq ymm6, ymm9, YMMWORD PTR [rdi+2048]
	vpaddq ymm6, ymm6, ymm10
	vmovdqa ymm10, ymm13
	vmovdqu ymm12, YMMWORD PTR [rdi+1376]
	vpsllq ymm9, ymm12, 32
	vpand ymm9, ymm9, ymm15
	vpsrlq ymm8, ymm8, 16
	vpaddq ymm9, ymm9, ymm8
	vpaddq ymm13, ymm12, ymm9
	vpsubq ymm9, ymm12, ymm9
	vpaddq ymm7, ymm9, YMMWORD PTR [rdi+3264]
	vpaddq ymm7, ymm7, ymm11
	vmovdqa ymm11, ymm13
	vpsrlq ymm12, ymm12, 16
	vpsubq ymm10, ymm10, ymm12
	vpaddq ymm13, ymm10, YMMWORD PTR [r10+160]
	vpsllq ymm9, ymm13, 32
	vpand ymm9, ymm9, ymm15
	vpaddq ymm0, ymm0, ymm10
	vpsubq ymm0, ymm0, ymm9
	vpaddq ymm2, ymm2, ymm10
	vpaddq ymm2, ymm2, ymm9
	vpsrlq ymm13, ymm13, 16
	vmovdqu ymm8, YMMWORD PTR [r10+192]
	vpsubq ymm13, ymm13, ymm8
	vpsllq ymm9, ymm11, 32
	vpand ymm9, ymm9, ymm15
	vpaddq ymm9, ymm9, ymm13
	vpaddq ymm1, ymm1, ymm11
	vpsubq ymm1, ymm1, ymm9
	vpaddq ymm3, ymm3, ymm11
	vpaddq ymm3, ymm3, ymm9
	vpsrlq ymm13, ymm11, 16
	vpsllq ymm9, ymm12, 32
	vpand ymm9, ymm9, ymm15
	vpaddq ymm9, ymm9, ymm13
	vpaddq ymm2, ymm2, ymm12
	vpsubq ymm2, ymm2, ymm9
	vpaddq ymm4, ymm4, ymm12
	vpaddq ymm4, ymm4, ymm9
	vpsrlq ymm13, ymm12, 16
	vpsubq ymm3, ymm3, ymm13
	vpaddq ymm5, ymm5, ymm13
	ret
.globl oa
.p2align 5
oa:
	call vg_p384_sqr4_avx2
	vpxor ymm15, ymm15, ymm15
	vpermq ymm8, ymm0, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2496]
	vmovdqu YMMWORD PTR [rdi+3008], ymm0
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm0, ymm0, ymm8
	vpsubq ymm0, ymm0, ymm9
	vmovdqu YMMWORD PTR [rdi+2496], ymm0
	vpermq ymm8, ymm1, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2528]
	vmovdqu YMMWORD PTR [rdi+3040], ymm1
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm1, ymm1, ymm8
	vpsubq ymm1, ymm1, ymm9
	vmovdqu YMMWORD PTR [rdi+2528], ymm1
	vpermq ymm8, ymm2, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2560]
	vmovdqu YMMWORD PTR [rdi+3072], ymm2
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm2, ymm2, ymm8
	vpsubq ymm2, ymm2, ymm9
	vmovdqu YMMWORD PTR [rdi+2560], ymm2
	vpermq ymm8, ymm3, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2592]
	vmovdqu YMMWORD PTR [rdi+3104], ymm3
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm3, ymm3, ymm8
	vpsubq ymm3, ymm3, ymm9
	vmovdqu YMMWORD PTR [rdi+2592], ymm3
	vpermq ymm8, ymm4, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2624]
	vmovdqu YMMWORD PTR [rdi+3136], ymm4
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm4, ymm4, ymm8
	vpsubq ymm4, ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi+2624], ymm4
	vpermq ymm8, ymm5, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2656]
	vmovdqu YMMWORD PTR [rdi+3168], ymm5
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm5, ymm5, ymm8
	vpsubq ymm5, ymm5, ymm9
	vmovdqu YMMWORD PTR [rdi+2656], ymm5
	vpermq ymm8, ymm6, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2688]
	vmovdqu YMMWORD PTR [rdi+3200], ymm6
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm6, ymm6, ymm8
	vpsubq ymm6, ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+2688], ymm6
	vpermq ymm8, ymm7, 85
	vmovdqu ymm9, YMMWORD PTR [rdi+2720]
	vmovdqu YMMWORD PTR [rdi+3232], ymm7
	vpblendd ymm8, ymm15, ymm8, 192
	vpblendd ymm9, ymm15, ymm9, 240
	vpsubq ymm7, ymm7, ymm8
	vpsubq ymm7, ymm7, ymm9
	vmovdqu YMMWORD PTR [rdi+2720], ymm7
	call vg_p384_sqr4_avx2
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm14, YMMWORD PTR [rdi+2752]
	vpermq ymm10, ymm0, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3008]
	vpsubq ymm8, ymm0, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2496]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3008], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm0, 192
	vmovdqa ymm0, ymm8
	vmovdqu YMMWORD PTR [rdi+2496], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2784]
	vpermq ymm10, ymm1, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3040]
	vpsubq ymm8, ymm1, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2528]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3040], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm1, 192
	vmovdqa ymm1, ymm8
	vmovdqu YMMWORD PTR [rdi+2528], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2816]
	vpermq ymm10, ymm2, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3072]
	vpsubq ymm8, ymm2, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2560]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3072], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm2, 192
	vmovdqa ymm2, ymm8
	vmovdqu YMMWORD PTR [rdi+2560], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2848]
	vpermq ymm10, ymm3, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3104]
	vpsubq ymm8, ymm3, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2592]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3104], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm3, 192
	vmovdqa ymm3, ymm8
	vmovdqu YMMWORD PTR [rdi+2592], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2880]
	vpermq ymm10, ymm4, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3136]
	vpsubq ymm8, ymm4, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2624]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3136], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm4, 192
	vmovdqa ymm4, ymm8
	vmovdqu YMMWORD PTR [rdi+2624], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2912]
	vpermq ymm10, ymm5, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3168]
	vpsubq ymm8, ymm5, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2656]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3168], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm5, 192
	vmovdqa ymm5, ymm8
	vmovdqu YMMWORD PTR [rdi+2656], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2944]
	vpermq ymm10, ymm6, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3200]
	vpsubq ymm8, ymm6, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2688]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3200], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm6, 192
	vmovdqa ymm6, ymm8
	vmovdqu YMMWORD PTR [rdi+2688], ymm8
	vmovdqu ymm14, YMMWORD PTR [rdi+2976]
	vpermq ymm10, ymm7, 85
	vmovdqu ymm11, YMMWORD PTR [rdi+3232]
	vpsubq ymm8, ymm7, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu ymm12, YMMWORD PTR [rdi+2720]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpblendd ymm12, ymm15, ymm12, 192
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu YMMWORD PTR [rdi+3232], ymm13
	vpblendd ymm9, ymm15, ymm9, 15
	vpsubq ymm8, ymm8, ymm11
	vpblendd ymm14, ymm15, ymm14, 3
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpblendd ymm8, ymm8, ymm7, 192
	vmovdqa ymm7, ymm8
	vmovdqu YMMWORD PTR [rdi+2720], ymm8
	call vg_p384_sqr4_avx2
	vpxor ymm15, ymm15, ymm15
	vpermq ymm8, ymm0, 2
	vpermq ymm9, ymm0, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3008]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm0, ymm0, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2752], ymm0
	vmovdqa ymm0, ymm11
	vpermq ymm8, ymm1, 2
	vpermq ymm9, ymm1, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3040]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm1, ymm1, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2784], ymm1
	vmovdqa ymm1, ymm11
	vpermq ymm8, ymm2, 2
	vpermq ymm9, ymm2, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3072]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm2, ymm2, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2816], ymm2
	vmovdqa ymm2, ymm11
	vpermq ymm8, ymm3, 2
	vpermq ymm9, ymm3, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3104]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm3, ymm3, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2848], ymm3
	vmovdqa ymm3, ymm11
	vpermq ymm8, ymm4, 2
	vpermq ymm9, ymm4, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3136]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm4, ymm4, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2880], ymm4
	vmovdqa ymm4, ymm11
	vpermq ymm8, ymm5, 2
	vpermq ymm9, ymm5, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3168]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm5, ymm5, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2912], ymm5
	vmovdqa ymm5, ymm11
	vpermq ymm8, ymm6, 2
	vpermq ymm9, ymm6, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3200]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm6, ymm6, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2944], ymm6
	vmovdqa ymm6, ymm11
	vpermq ymm8, ymm7, 2
	vpermq ymm9, ymm7, 87
	vmovdqu ymm10, YMMWORD PTR [rdi+3232]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpblendd ymm11, ymm11, ymm10, 3
	vpblendd ymm7, ymm7, ymm11, 207
	vmovdqu YMMWORD PTR [rdi+2976], ymm7
	vmovdqa ymm7, ymm11
	ret
.globl na
.p2align 5
na:
call vg_p384_sqr4_avx2
vpsrldq xmm8, xmm0, 8
vmovdqu xmm9, [rdi+2512]
vpsubq ymm0, ymm0, ymm8
vpsubq ymm0, ymm0, ymm9
vmovdqu [rdi+2496], ymm0
vmovdqu [rdi+2752], xmm0
vpsrldq xmm8, xmm1, 8
vmovdqu xmm9, [rdi+2544]
vpsubq ymm1, ymm1, ymm8
vpsubq ymm1, ymm1, ymm9
vmovdqu [rdi+2528], ymm1
vmovdqu [rdi+2784], xmm1
vpsrldq xmm8, xmm2, 8
vmovdqu xmm9, [rdi+2576]
vpsubq ymm2, ymm2, ymm8
vpsubq ymm2, ymm2, ymm9
vmovdqu [rdi+2560], ymm2
vmovdqu [rdi+2816], xmm2
vpsrldq xmm8, xmm3, 8
vmovdqu xmm9, [rdi+2608]
vpsubq ymm3, ymm3, ymm8
vpsubq ymm3, ymm3, ymm9
vmovdqu [rdi+2592], ymm3
vmovdqu [rdi+2848], xmm3
vpsrldq xmm8, xmm4, 8
vmovdqu xmm9, [rdi+2640]
vpsubq ymm4, ymm4, ymm8
vpsubq ymm4, ymm4, ymm9
vmovdqu [rdi+2624], ymm4
vmovdqu [rdi+2880], xmm4
vpsrldq xmm8, xmm5, 8
vmovdqu xmm9, [rdi+2672]
vpsubq ymm5, ymm5, ymm8
vpsubq ymm5, ymm5, ymm9
vmovdqu [rdi+2656], ymm5
vmovdqu [rdi+2912], xmm5
vpsrldq xmm8, xmm6, 8
vmovdqu xmm9, [rdi+2704]
vpsubq ymm6, ymm6, ymm8
vpsubq ymm6, ymm6, ymm9
vmovdqu [rdi+2688], ymm6
vmovdqu [rdi+2944], xmm6
vpsrldq xmm8, xmm7, 8
vmovdqu xmm9, [rdi+2736]
vpsubq ymm7, ymm7, ymm8
vpsubq ymm7, ymm7, ymm9
vmovdqu [rdi+2720], ymm7
vmovdqu [rdi+2976], xmm7
call vg_p384_sqr4_avx2
vpermq ymm8, ymm0, 69
vpermq ymm9, ymm0, 255
vpsllq ymm0, ymm0, 3
vpbroadcastq ymm10, QWORD PTR [rdi+3032]
vpsubq ymm9, ymm8, ymm9
vmovdqu [rdi+3008], ymm0
vpbroadcastq ymm11, QWORD PTR [rdi+2512]
vpsubq ymm9, ymm9, ymm10
vpsubq ymm11, ymm9, ymm11
vpaddq xmm9, xmm9, xmm9
vpsllq ymm11, ymm11, 2
vmovdqu xmm10, [rdi+2768]
vpaddq ymm9, ymm9, ymm10
vpaddq ymm11, ymm11, ymm9
vpblendd ymm0, ymm11, ymm8, 48
vmovdqu [rdi+2496], ymm0
vpermq ymm8, ymm1, 69
vpermq ymm9, ymm1, 255
vpsllq ymm1, ymm1, 3
vpbroadcastq ymm10, QWORD PTR [rdi+3064]
vpsubq ymm9, ymm8, ymm9
vmovdqu [rdi+3040], ymm1
vpbroadcastq ymm11, QWORD PTR [rdi+2544]
vpsubq ymm9, ymm9, ymm10
vpsubq ymm11, ymm9, ymm11
vpaddq xmm9, xmm9, xmm9
vpsllq ymm11, ymm11, 2
vmovdqu xmm10, [rdi+2800]
vpaddq ymm9, ymm9, ymm10
vpaddq ymm11, ymm11, ymm9
vpblendd ymm1, ymm11, ymm8, 48
vmovdqu [rdi+2528], ymm1
vpermq ymm8, ymm2, 69
vpermq ymm9, ymm2, 255
vpsllq ymm2, ymm2, 3
vpbroadcastq ymm10, QWORD PTR [rdi+3096]
vpsubq ymm9, ymm8, ymm9
vmovdqu [rdi+3072], ymm2
vpbroadcastq ymm11, QWORD PTR [rdi+2576]
vpsubq ymm9, ymm9, ymm10
vpsubq ymm11, ymm9, ymm11
vpaddq xmm9, xmm9, xmm9
vpsllq ymm11, ymm11, 2
vmovdqu xmm10, [rdi+2832]
vpaddq ymm9, ymm9, ymm10
vpaddq ymm11, ymm11, ymm9
vpblendd ymm2, ymm11, ymm8, 48
vmovdqu [rdi+2560], ymm2
vpermq ymm8, ymm3, 69
vpermq ymm9, ymm3, 255
vpsllq ymm3, ymm3, 3
vpbroadcastq ymm10, QWORD PTR [rdi+3128]
vpsubq ymm9, ymm8, ymm9
vmovdqu [rdi+3104], ymm3
vpbroadcastq ymm11, QWORD PTR [rdi+2608]
vpsubq ymm9, ymm9, ymm10
vpsubq ymm11, ymm9, ymm11
vpaddq xmm9, xmm9, xmm9
vpsllq ymm11, ymm11, 2
vmovdqu xmm10, [rdi+2864]
vpaddq ymm9, ymm9, ymm10
vpaddq ymm11, ymm11, ymm9
vpblendd ymm3, ymm11, ymm8, 48
vmovdqu [rdi+2592], ymm3
vpermq ymm8, ymm4, 69
vpermq ymm9, ymm4, 255
vpsllq ymm4, ymm4, 3
vpbroadcastq ymm10, QWORD PTR [rdi+3160]
vpsubq ymm9, ymm8, ymm9
vmovdqu [rdi+3136], ymm4
vpbroadcastq ymm11, QWORD PTR [rdi+2640]
vpsubq ymm9, ymm9, ymm10
vpsubq ymm11, ymm9, ymm11
vpaddq xmm9, xmm9, xmm9
vpsllq ymm11, ymm11, 2
vmovdqu xmm10, [rdi+2896]
vpaddq ymm9, ymm9, ymm10
vpaddq ymm11, ymm11, ymm9
vpblendd ymm4, ymm11, ymm8, 48
vmovdqu [rdi+2624], ymm4
vpermq ymm8, ymm5, 69
vpermq ymm9, ymm5, 255
vpsllq ymm5, ymm5, 3
vpbroadcastq ymm10, QWORD PTR [rdi+3192]
vpsubq ymm9, ymm8, ymm9
vmovdqu [rdi+3168], ymm5
vpbroadcastq ymm11, QWORD PTR [rdi+2672]
vpsubq ymm9, ymm9, ymm10
vpsubq ymm11, ymm9, ymm11
vpaddq xmm9, xmm9, xmm9
vpsllq ymm11, ymm11, 2
vmovdqu xmm10, [rdi+2928]
vpaddq ymm9, ymm9, ymm10
vpaddq ymm11, ymm11, ymm9
vpblendd ymm5, ymm11, ymm8, 48
vmovdqu [rdi+2656], ymm5
vpermq ymm8, ymm6, 69
vpermq ymm9, ymm6, 255
vpsllq ymm6, ymm6, 3
vpbroadcastq ymm10, QWORD PTR [rdi+3224]
vpsubq ymm9, ymm8, ymm9
vmovdqu [rdi+3200], ymm6
vpbroadcastq ymm11, QWORD PTR [rdi+2704]
vpsubq ymm9, ymm9, ymm10
vpsubq ymm11, ymm9, ymm11
vpaddq xmm9, xmm9, xmm9
vpsllq ymm11, ymm11, 2
vmovdqu xmm10, [rdi+2960]
vpaddq ymm9, ymm9, ymm10
vpaddq ymm11, ymm11, ymm9
vpblendd ymm6, ymm11, ymm8, 48
vmovdqu [rdi+2688], ymm6
vpermq ymm8, ymm7, 69
vpermq ymm9, ymm7, 255
vpsllq ymm7, ymm7, 3
vpbroadcastq ymm10, QWORD PTR [rdi+3256]
vpsubq ymm9, ymm8, ymm9
vmovdqu [rdi+3232], ymm7
vpbroadcastq ymm11, QWORD PTR [rdi+2736]
vpsubq ymm9, ymm9, ymm10
vpsubq ymm11, ymm9, ymm11
vpaddq xmm9, xmm9, xmm9
vpsllq ymm11, ymm11, 2
vmovdqu xmm10, [rdi+2992]
vpaddq ymm9, ymm9, ymm10
vpaddq ymm11, ymm11, ymm9
vpblendd ymm7, ymm11, ymm8, 48
vmovdqu [rdi+2720], ymm7
call vg_p384_sqr4_avx2
vmovdqu ymm11, YMMWORD PTR cnt[rip]
vpshufd ymm8, ymm0, 78
vmovdqu xmm9, [rdi+3024]
vmovdqu [rdi+3008], ymm0
vpsubq ymm0, ymm0, ymm8
vpsllvq ymm8, ymm0, ymm11
vmovq xmm10, QWORD PTR [rdi+2752]
vpsubq ymm0, ymm0, ymm9
vmovdqu [rdi+2496], xmm10
vpaddq ymm0, ymm0, ymm8
vmovdqu [rdi+2752], ymm0
vpermq ymm0, ymm0, 117
vpaddq ymm0, ymm0, ymm10
vpshufd ymm8, ymm1, 78
vmovdqu xmm9, [rdi+3056]
vmovdqu [rdi+3040], ymm1
vpsubq ymm1, ymm1, ymm8
vpsllvq ymm8, ymm1, ymm11
vmovq xmm10, QWORD PTR [rdi+2784]
vpsubq ymm1, ymm1, ymm9
vmovdqu [rdi+2528], xmm10
vpaddq ymm1, ymm1, ymm8
vmovdqu [rdi+2784], ymm1
vpermq ymm1, ymm1, 117
vpaddq ymm1, ymm1, ymm10
vpshufd ymm8, ymm2, 78
vmovdqu xmm9, [rdi+3088]
vmovdqu [rdi+3072], ymm2
vpsubq ymm2, ymm2, ymm8
vpsllvq ymm8, ymm2, ymm11
vmovq xmm10, QWORD PTR [rdi+2816]
vpsubq ymm2, ymm2, ymm9
vmovdqu [rdi+2560], xmm10
vpaddq ymm2, ymm2, ymm8
vmovdqu [rdi+2816], ymm2
vpermq ymm2, ymm2, 117
vpaddq ymm2, ymm2, ymm10
vpshufd ymm8, ymm3, 78
vmovdqu xmm9, [rdi+3120]
vmovdqu [rdi+3104], ymm3
vpsubq ymm3, ymm3, ymm8
vpsllvq ymm8, ymm3, ymm11
vmovq xmm10, QWORD PTR [rdi+2848]
vpsubq ymm3, ymm3, ymm9
vmovdqu [rdi+2592], xmm10
vpaddq ymm3, ymm3, ymm8
vmovdqu [rdi+2848], ymm3
vpermq ymm3, ymm3, 117
vpaddq ymm3, ymm3, ymm10
vpshufd ymm8, ymm4, 78
vmovdqu xmm9, [rdi+3152]
vmovdqu [rdi+3136], ymm4
vpsubq ymm4, ymm4, ymm8
vpsllvq ymm8, ymm4, ymm11
vmovq xmm10, QWORD PTR [rdi+2880]
vpsubq ymm4, ymm4, ymm9
vmovdqu [rdi+2624], xmm10
vpaddq ymm4, ymm4, ymm8
vmovdqu [rdi+2880], ymm4
vpermq ymm4, ymm4, 117
vpaddq ymm4, ymm4, ymm10
vpshufd ymm8, ymm5, 78
vmovdqu xmm9, [rdi+3184]
vmovdqu [rdi+3168], ymm5
vpsubq ymm5, ymm5, ymm8
vpsllvq ymm8, ymm5, ymm11
vmovq xmm10, QWORD PTR [rdi+2912]
vpsubq ymm5, ymm5, ymm9
vmovdqu [rdi+2656], xmm10
vpaddq ymm5, ymm5, ymm8
vmovdqu [rdi+2912], ymm5
vpermq ymm5, ymm5, 117
vpaddq ymm5, ymm5, ymm10
vpshufd ymm8, ymm6, 78
vmovdqu xmm9, [rdi+3216]
vmovdqu [rdi+3200], ymm6
vpsubq ymm6, ymm6, ymm8
vpsllvq ymm8, ymm6, ymm11
vmovq xmm10, QWORD PTR [rdi+2944]
vpsubq ymm6, ymm6, ymm9
vmovdqu [rdi+2688], xmm10
vpaddq ymm6, ymm6, ymm8
vmovdqu [rdi+2944], ymm6
vpermq ymm6, ymm6, 117
vpaddq ymm6, ymm6, ymm10
vpshufd ymm8, ymm7, 78
vmovdqu xmm9, [rdi+3248]
vmovdqu [rdi+3232], ymm7
vpsubq ymm7, ymm7, ymm8
vpsllvq ymm8, ymm7, ymm11
vmovq xmm10, QWORD PTR [rdi+2976]
vpsubq ymm7, ymm7, ymm9
vmovdqu [rdi+2720], xmm10
vpaddq ymm7, ymm7, ymm8
vmovdqu [rdi+2976], ymm7
vpermq ymm7, ymm7, 117
vpaddq ymm7, ymm7, ymm10
ret
.section .rodata
.p2align 5
cnt: .quad 64,64,1,1
cnt2: .quad 0,0,1,1
msk1: .quad -1,0,0,0
msk2: .quad 0,-1,0,0
msk4: .quad 0,0,-1,0
msk8: .quad 0,0,0,-1
msk6: .quad 0,-1,-1,0
.section .note.GNU-stack,"",@progbits
