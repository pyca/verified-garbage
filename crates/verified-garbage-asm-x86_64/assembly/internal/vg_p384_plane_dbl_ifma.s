// The functions of `src/internal/vg_p384_plane_dbl_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_plane_dbl_ifma:
	mov eax, 5
	kmovw k6, eax
	vmovdqu64 YMMWORD PTR [rdi+896], ymm0
	vpermq ymm16, ymm0, 179
	vpsubq ymm16 {k6}, ymm16, QWORD PTR [rdi+896]{1to4}
	vpsubq ymm16 {k2}, ymm16, QWORD PTR [rdi+912]{1to4}
	vmovdqu64 ymm19, YMMWORD PTR [rdi+640]
	vpaddq ymm0, ymm16, ymm19
	vpermq ymm8, ymm0, 224
	vmovdqu64 YMMWORD PTR [rdi+928], ymm1
	vpermq ymm16, ymm1, 179
	vpsubq ymm16 {k6}, ymm16, QWORD PTR [rdi+928]{1to4}
	vpsubq ymm16 {k2}, ymm16, QWORD PTR [rdi+944]{1to4}
	vmovdqu64 ymm19, YMMWORD PTR [rdi+672]
	vpaddq ymm1, ymm16, ymm19
	vpermq ymm9, ymm1, 224
	vmovdqu64 YMMWORD PTR [rdi+960], ymm2
	vpermq ymm16, ymm2, 179
	vpsubq ymm16 {k6}, ymm16, QWORD PTR [rdi+960]{1to4}
	vpsubq ymm16 {k2}, ymm16, QWORD PTR [rdi+976]{1to4}
	vmovdqu64 ymm19, YMMWORD PTR [rdi+704]
	vpaddq ymm2, ymm16, ymm19
	vpermq ymm10, ymm2, 224
	vmovdqu64 YMMWORD PTR [rdi+992], ymm3
	vpermq ymm16, ymm3, 179
	vpsubq ymm16 {k6}, ymm16, QWORD PTR [rdi+992]{1to4}
	vpsubq ymm16 {k2}, ymm16, QWORD PTR [rdi+1008]{1to4}
	vmovdqu64 ymm19, YMMWORD PTR [rdi+736]
	vpaddq ymm3, ymm16, ymm19
	vpermq ymm11, ymm3, 224
	vmovdqu64 YMMWORD PTR [rdi+1024], ymm4
	vpermq ymm16, ymm4, 179
	vpsubq ymm16 {k6}, ymm16, QWORD PTR [rdi+1024]{1to4}
	vpsubq ymm16 {k2}, ymm16, QWORD PTR [rdi+1040]{1to4}
	vmovdqu64 ymm19, YMMWORD PTR [rdi+768]
	vpaddq ymm4, ymm16, ymm19
	vpermq ymm12, ymm4, 224
	vmovdqu64 YMMWORD PTR [rdi+1056], ymm5
	vpermq ymm16, ymm5, 179
	vpsubq ymm16 {k6}, ymm16, QWORD PTR [rdi+1056]{1to4}
	vpsubq ymm16 {k2}, ymm16, QWORD PTR [rdi+1072]{1to4}
	vmovdqu64 ymm19, YMMWORD PTR [rdi+800]
	vpaddq ymm5, ymm16, ymm19
	vpermq ymm13, ymm5, 224
	vmovdqu64 YMMWORD PTR [rdi+1088], ymm6
	vpermq ymm16, ymm6, 179
	vpsubq ymm16 {k6}, ymm16, QWORD PTR [rdi+1088]{1to4}
	vpsubq ymm16 {k2}, ymm16, QWORD PTR [rdi+1104]{1to4}
	vmovdqu64 ymm19, YMMWORD PTR [rdi+832]
	vpaddq ymm6, ymm16, ymm19
	vpermq ymm14, ymm6, 224
	vmovdqu64 YMMWORD PTR [rdi+1120], ymm7
	vpermq ymm16, ymm7, 179
	vpsubq ymm16 {k6}, ymm16, QWORD PTR [rdi+1120]{1to4}
	vpsubq ymm16 {k2}, ymm16, QWORD PTR [rdi+1136]{1to4}
	vmovdqu64 ymm19, YMMWORD PTR [rdi+864]
	vpaddq ymm7, ymm16, ymm19
	vpermq ymm15, ymm7, 224
	call {vg_p384_mulni_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+1280]
	vmovdqu64 ymm29, YMMWORD PTR [r10+1152]
	vmovdqu64 ymm30, YMMWORD PTR [r10+1248]
	vmovdqu64 ymm31, YMMWORD PTR [r10+1184]
	vpermq ymm16, ymm0, 85
	vpermq ymm17, ymm0, 170
	vpsubq ymm17, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+640]
	vpaddq ymm8, ymm17, ymm18
	vpternlogq ymm0, ymm8, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+896]
	vpternlogq ymm0, ymm19, ymm31, 216
	vpternlogq ymm8, ymm16, ymm29, 216
	vpermq ymm16, ymm1, 85
	vpermq ymm17, ymm1, 170
	vpsubq ymm17, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+672]
	vpaddq ymm9, ymm17, ymm18
	vpternlogq ymm1, ymm9, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+928]
	vpternlogq ymm1, ymm19, ymm31, 216
	vpternlogq ymm9, ymm16, ymm29, 216
	vpermq ymm16, ymm2, 85
	vpermq ymm17, ymm2, 170
	vpsubq ymm17, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+704]
	vpaddq ymm10, ymm17, ymm18
	vpternlogq ymm2, ymm10, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+960]
	vpternlogq ymm2, ymm19, ymm31, 216
	vpternlogq ymm10, ymm16, ymm29, 216
	vpermq ymm16, ymm3, 85
	vpermq ymm17, ymm3, 170
	vpsubq ymm17, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+736]
	vpaddq ymm11, ymm17, ymm18
	vpternlogq ymm3, ymm11, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+992]
	vpternlogq ymm3, ymm19, ymm31, 216
	vpternlogq ymm11, ymm16, ymm29, 216
	vpermq ymm16, ymm4, 85
	vpermq ymm17, ymm4, 170
	vpsubq ymm17, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+768]
	vpaddq ymm12, ymm17, ymm18
	vpternlogq ymm4, ymm12, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1024]
	vpternlogq ymm4, ymm19, ymm31, 216
	vpternlogq ymm12, ymm16, ymm29, 216
	vpermq ymm16, ymm5, 85
	vpermq ymm17, ymm5, 170
	vpsubq ymm17, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+800]
	vpaddq ymm13, ymm17, ymm18
	vpternlogq ymm5, ymm13, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1056]
	vpternlogq ymm5, ymm19, ymm31, 216
	vpternlogq ymm13, ymm16, ymm29, 216
	vpermq ymm16, ymm6, 85
	vpermq ymm17, ymm6, 170
	vpsubq ymm17, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+832]
	vpaddq ymm14, ymm17, ymm18
	vpternlogq ymm6, ymm14, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1088]
	vpternlogq ymm6, ymm19, ymm31, 216
	vpternlogq ymm14, ymm16, ymm29, 216
	vpermq ymm16, ymm7, 85
	vpermq ymm17, ymm7, 170
	vpsubq ymm17, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+864]
	vpaddq ymm15, ymm17, ymm18
	vpternlogq ymm7, ymm15, ymm30, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+1120]
	vpternlogq ymm7, ymm19, ymm31, 216
	vpternlogq ymm15, ymm16, ymm29, 216
	call {vg_p384_mulni_ifma}
	ret
	.p2align 6
