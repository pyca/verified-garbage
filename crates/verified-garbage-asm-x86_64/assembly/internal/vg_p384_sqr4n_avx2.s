// The functions of `src/internal/vg_p384_sqr4n_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_sqr4n_avx2:
	vmovdqu ymm15, YMMWORD PTR [r10+32]
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+256]
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+288]
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+320]
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+288]
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+288]
	vpaddq ymm5, ymm5, YMMWORD PTR [r10+288]
	vpaddq ymm6, ymm6, YMMWORD PTR [r10+288]
	vpaddq ymm7, ymm7, YMMWORD PTR [r10+288]
	vpsrlq ymm11, ymm7, 24
	vpand ymm10, ymm7, ymm15
	vmovdqu YMMWORD PTR [rdi+1440], ymm10
	vpsllq ymm9, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+1184], ymm9
	vmovdqu YMMWORD PTR [rdi+1472], ymm11
	vpsllq ymm9, ymm11, 1
	vmovdqu YMMWORD PTR [rdi+1216], ymm9
	vpsrlq ymm11, ymm6, 24
	vpand ymm10, ymm6, ymm15
	vmovdqu YMMWORD PTR [rdi+1376], ymm10
	vpsllq ymm9, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+1120], ymm9
	vmovdqu YMMWORD PTR [rdi+1408], ymm11
	vpsllq ymm9, ymm11, 1
	vmovdqu YMMWORD PTR [rdi+1152], ymm9
	vpsrlq ymm11, ymm5, 24
	vpand ymm10, ymm5, ymm15
	vmovdqu YMMWORD PTR [rdi+1312], ymm10
	vpsllq ymm9, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+1056], ymm9
	vmovdqu YMMWORD PTR [rdi+1344], ymm11
	vpsllq ymm9, ymm11, 1
	vmovdqu YMMWORD PTR [rdi+1088], ymm9
	vpsrlq ymm11, ymm4, 24
	vpand ymm10, ymm4, ymm15
	vmovdqu YMMWORD PTR [rdi+1248], ymm10
	vpsllq ymm9, ymm10, 1
	vmovdqu YMMWORD PTR [rdi+992], ymm9
	vmovdqu YMMWORD PTR [rdi+1280], ymm11
	vpsllq ymm9, ymm11, 1
	vmovdqu YMMWORD PTR [rdi+1024], ymm9
	vpsrlq ymm7, ymm3, 24
	vpand ymm6, ymm3, ymm15
	vpsllq ymm9, ymm6, 1
	vmovdqu YMMWORD PTR [rdi+928], ymm9
	vpsllq ymm9, ymm7, 1
	vmovdqu YMMWORD PTR [rdi+960], ymm9
	vpsrlq ymm5, ymm2, 24
	vpand ymm4, ymm2, ymm15
	vpsllq ymm9, ymm4, 1
	vmovdqu YMMWORD PTR [rdi+864], ymm9
	vpsllq ymm9, ymm5, 1
	vmovdqu YMMWORD PTR [rdi+896], ymm9
	vpsrlq ymm3, ymm1, 24
	vpand ymm2, ymm1, ymm15
	vpsllq ymm9, ymm2, 1
	vmovdqu YMMWORD PTR [rdi+704], ymm9
	vpsllq ymm9, ymm3, 1
	vmovdqu YMMWORD PTR [rdi+832], ymm9
	vpsrlq ymm1, ymm0, 24
	vpand ymm0, ymm0, ymm15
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
	vpaddq ymm0, ymm0, YMMWORD PTR [r10+256]
	vpaddq ymm1, ymm1, YMMWORD PTR [r10+288]
	vpaddq ymm2, ymm2, YMMWORD PTR [r10+320]
	vpaddq ymm3, ymm3, YMMWORD PTR [r10+288]
	vpaddq ymm4, ymm4, YMMWORD PTR [r10+288]
	vpaddq ymm5, ymm5, YMMWORD PTR [r10+288]
	vpaddq ymm6, ymm6, YMMWORD PTR [r10+288]
	vpaddq ymm7, ymm7, YMMWORD PTR [r10+288]
	vpsrlq ymm8, ymm7, 48
	vpsllq ymm9, ymm8, 32
	vpaddq ymm0, ymm0, ymm8
	vpsubq ymm0, ymm0, ymm9
	vpaddq ymm2, ymm2, ymm8
	vpaddq ymm2, ymm2, ymm9
	vmovdqu ymm15, YMMWORD PTR [r10]
	vpand ymm7, ymm7, ymm15
	vpsrlq ymm10, ymm6, 48
	vpaddq ymm7, ymm7, ymm10
	vpand ymm6, ymm6, ymm15
	vpsrlq ymm10, ymm5, 48
	vpaddq ymm6, ymm6, ymm10
	vpand ymm5, ymm5, ymm15
	vpsrlq ymm10, ymm4, 48
	vpaddq ymm5, ymm5, ymm10
	vpand ymm4, ymm4, ymm15
	vpsrlq ymm10, ymm3, 48
	vpaddq ymm4, ymm4, ymm10
	vpand ymm3, ymm3, ymm15
	vpsrlq ymm10, ymm2, 48
	vpaddq ymm3, ymm3, ymm10
	vpand ymm2, ymm2, ymm15
	vpsrlq ymm10, ymm1, 48
	vpaddq ymm2, ymm2, ymm10
	vpand ymm1, ymm1, ymm15
	vpsrlq ymm10, ymm0, 48
	vpaddq ymm1, ymm1, ymm10
	vpand ymm0, ymm0, ymm15
	ret
	.p2align 6
