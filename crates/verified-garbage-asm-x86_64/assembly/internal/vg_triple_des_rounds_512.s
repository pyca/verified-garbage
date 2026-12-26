// The functions of `src/internal/vg_triple_des_rounds_512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_rounds_512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
20:
	mov rax, QWORD PTR [r8]
	add r8, r9
	ror rax, 48
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm5, ZMMWORD PTR [r12]
	vpxord zmm5, zmm5, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm4, ZMMWORD PTR [r12+3968]
	vpxord zmm4, zmm4, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm3, ZMMWORD PTR [r12+3456]
	vpxord zmm3, zmm3, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm2, ZMMWORD PTR [r12+2944]
	vpxord zmm2, zmm2, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm1, ZMMWORD PTR [r12+2432]
	vpxord zmm1, zmm1, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm0, ZMMWORD PTR [r12+1920]
	vpxord zmm0, zmm0, zmm15
	vpandnq zmm6, zmm1, zmm5
	vpxord zmm7, zmm2, zmm6
	vporq zmm8, zmm3, zmm0
	vpxord zmm9, zmm5, zmm3
	vpandq zmm10, zmm8, zmm9
	vpxord zmm11, zmm2, zmm10
	vpandnq zmm12, zmm7, zmm11
	vpxord zmm13, zmm1, zmm0
	vmovdqa64 zmm14, zmm7
	vpternlogd zmm14, zmm3, zmm13, 144
	vpternlogd zmm14, zmm0, zmm10, 30
	vpandnq zmm10, zmm12, zmm14
	vporq zmm0, zmm5, zmm0
	vporq zmm15, zmm14, zmm0
	vpandnq zmm11, zmm11, zmm1
	vpternlogd zmm2, zmm11, zmm0, 156
	vpternlogd zmm2, zmm13, zmm9, 244
	vpandnq zmm6, zmm6, zmm3
	vpternlogd zmm6, zmm7, zmm15, 6
	vpternlogd zmm14, zmm6, zmm8, 147
	vmovdqa64 zmm3, zmm4
	vpternlogd zmm3, zmm15, zmm11, 6
	vpxord zmm3, zmm3, zmm14
	vpternlogd zmm11, zmm13, zmm6, 246
	vpternlogd zmm5, zmm8, zmm11, 150
	vpxord zmm14, zmm14, zmm5
	vpternlogd zmm12, zmm14, zmm4, 54
	vpternlogd zmm8, zmm2, zmm15, 222
	vpxord zmm8, zmm5, zmm8
	vpternlogd zmm13, zmm8, zmm14, 54
	vpternlogd zmm13, zmm10, zmm4, 30
	vpternlogd zmm8, zmm1, zmm7, 14
	vpternlogd zmm8, zmm10, zmm5, 120
	vpternlogd zmm2, zmm8, zmm4, 30
	vmovdqa64 zmm0, zmm2
	vmovdqa64 zmm1, zmm3
	vmovdqa64 zmm2, zmm13
	vmovdqa64 zmm3, zmm12
	vmovdqu32 zmm15, ZMMWORD PTR [r13+512]
	vpxord zmm0, zmm0, zmm15
	vmovdqu32 ZMMWORD PTR [r13+512], zmm0
	vmovdqu32 zmm15, ZMMWORD PTR [r13+640]
	vpxord zmm1, zmm1, zmm15
	vmovdqu32 ZMMWORD PTR [r13+640], zmm1
	vmovdqu32 zmm15, ZMMWORD PTR [r13+3712]
	vpxord zmm2, zmm2, zmm15
	vmovdqu32 ZMMWORD PTR [r13+3712], zmm2
	vmovdqu32 zmm15, ZMMWORD PTR [r13+3840]
	vpxord zmm3, zmm3, zmm15
	vmovdqu32 ZMMWORD PTR [r13+3840], zmm3
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm5, ZMMWORD PTR [r12+2432]
	vpxord zmm5, zmm5, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm4, ZMMWORD PTR [r12+1920]
	vpxord zmm4, zmm4, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm3, ZMMWORD PTR [r12+1408]
	vpxord zmm3, zmm3, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm2, ZMMWORD PTR [r12+896]
	vpxord zmm2, zmm2, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm1, ZMMWORD PTR [r12+384]
	vpxord zmm1, zmm1, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm0, ZMMWORD PTR [r12+3840]
	vpxord zmm0, zmm0, zmm15
	vpxord zmm6, zmm4, zmm1
	vmovdqa64 zmm7, zmm1
	vpternlogd zmm7, zmm5, zmm0, 176
	vporq zmm8, zmm4, zmm7
	vpandnq zmm9, zmm0, zmm6
	vpternlogd zmm1, zmm5, zmm6, 120
	vpandq zmm10, zmm3, zmm0
	vpternlogd zmm7, zmm8, zmm9, 72
	vpandq zmm11, zmm3, zmm7
	vpternlogd zmm5, zmm11, zmm11, 195
	vpxord zmm0, zmm0, zmm6
	vpandnq zmm12, zmm10, zmm0
	vpxord zmm13, zmm5, zmm12
	vmovdqa64 zmm14, zmm2
	vpternlogd zmm14, zmm7, zmm10, 176
	vpxord zmm14, zmm14, zmm13
	vpandnq zmm12, zmm12, zmm4
	vpxord zmm4, zmm1, zmm12
	vpxord zmm3, zmm3, zmm0
	vpternlogd zmm5, zmm3, zmm4, 156
	vmovdqa64 zmm15, zmm5
	vpternlogd zmm15, zmm8, zmm2, 180
	vpternlogd zmm3, zmm11, zmm12, 246
	vpxord zmm8, zmm8, zmm13
	vporq zmm10, zmm10, zmm8
	vpxord zmm12, zmm3, zmm10
	vpternlogd zmm5, zmm7, zmm13, 150
	vpandq zmm3, zmm6, zmm3
	vpternlogd zmm3, zmm10, zmm5, 120
	vpternlogd zmm12, zmm3, zmm2, 30
	vporq zmm8, zmm0, zmm8
	vpternlogd zmm8, zmm3, zmm4, 180
	vpternlogd zmm2, zmm1, zmm9, 244
	vpxord zmm8, zmm2, zmm8
	vmovdqa64 zmm0, zmm8
	vmovdqa64 zmm1, zmm12
	vmovdqa64 zmm2, zmm14
	vmovdqa64 zmm3, zmm15
	vmovdqu32 zmm15, ZMMWORD PTR [r13+3200]
	vpxord zmm0, zmm0, zmm15
	vmovdqu32 ZMMWORD PTR [r13+3200], zmm0
	vmovdqu32 zmm15, ZMMWORD PTR [r13+3456]
	vpxord zmm1, zmm1, zmm15
	vmovdqu32 ZMMWORD PTR [r13+3456], zmm1
	vmovdqu32 zmm15, ZMMWORD PTR [r13+2048]
	vpxord zmm2, zmm2, zmm15
	vmovdqu32 ZMMWORD PTR [r13+2048], zmm2
	vmovdqu32 zmm15, ZMMWORD PTR [r13+1792]
	vpxord zmm3, zmm3, zmm15
	vmovdqu32 ZMMWORD PTR [r13+1792], zmm3
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm5, ZMMWORD PTR [r12+384]
	vpxord zmm5, zmm5, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm4, ZMMWORD PTR [r12+3840]
	vpxord zmm4, zmm4, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm3, ZMMWORD PTR [r12+3328]
	vpxord zmm3, zmm3, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm2, ZMMWORD PTR [r12+2816]
	vpxord zmm2, zmm2, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm1, ZMMWORD PTR [r12+2304]
	vpxord zmm1, zmm1, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm0, ZMMWORD PTR [r12+1792]
	vpxord zmm0, zmm0, zmm15
	vpandnq zmm6, zmm4, zmm5
	vpxord zmm7, zmm3, zmm0
	vporq zmm8, zmm6, zmm7
	vpxord zmm9, zmm2, zmm0
	vpandnq zmm10, zmm5, zmm9
	vpxord zmm11, zmm8, zmm10
	vpxord zmm12, zmm4, zmm7
	vpternlogd zmm8, zmm12, zmm0, 180
	vmovdqa64 zmm13, zmm2
	vpternlogd zmm13, zmm0, zmm11, 248
	vpternlogd zmm13, zmm12, zmm5, 108
	vmovdqa64 zmm14, zmm13
	vpternlogd zmm14, zmm11, zmm1, 180
	vpxord zmm15, zmm5, zmm2
	vmovdqu32 ZMMWORD PTR [rcx], zmm14
	vmovdqa64 zmm14, zmm3
	vpternlogd zmm14, zmm8, zmm15, 246
	vpternlogd zmm14, zmm7, zmm9, 112
	vporq zmm15, zmm10, zmm15
	vpandq zmm0, zmm2, zmm0
	vpandnq zmm10, zmm4, zmm0
	vpternlogd zmm10, zmm13, zmm15, 180
	vpandq zmm9, zmm8, zmm10
	vpternlogd zmm9, zmm12, zmm0, 14
	vpxord zmm9, zmm5, zmm9
	vpternlogd zmm14, zmm9, zmm1, 108
	vmovdqa64 zmm5, zmm11
	vpternlogd zmm5, zmm11, zmm11, 15
	vpternlogd zmm3, zmm4, zmm5, 254
	vpxord zmm3, zmm12, zmm3
	vpternlogd zmm11, zmm1, zmm8, 140
	vpternlogd zmm11, zmm15, zmm3, 150
	vpternlogd zmm13, zmm2, zmm5, 120
	vpxord zmm9, zmm6, zmm9
	vpternlogd zmm9, zmm3, zmm13, 30
	vpternlogd zmm9, zmm10, zmm1, 30
	vmovdqu32 zmm0, ZMMWORD PTR [rcx]
	vmovdqa64 zmm1, zmm9
	vmovdqa64 zmm2, zmm14
	vmovdqa64 zmm3, zmm11
	vmovdqu32 zmm15, ZMMWORD PTR [r13+1408]
	vpxord zmm0, zmm0, zmm15
	vmovdqu32 ZMMWORD PTR [r13+1408], zmm0
	vmovdqu32 zmm15, ZMMWORD PTR [r13+1024]
	vpxord zmm1, zmm1, zmm15
	vmovdqu32 ZMMWORD PTR [r13+1024], zmm1
	vmovdqu32 zmm15, ZMMWORD PTR [r13+256]
	vpxord zmm2, zmm2, zmm15
	vmovdqu32 ZMMWORD PTR [r13+256], zmm2
	vmovdqu32 zmm15, ZMMWORD PTR [r13+128]
	vpxord zmm3, zmm3, zmm15
	vmovdqu32 ZMMWORD PTR [r13+128], zmm3
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm5, ZMMWORD PTR [r12+2304]
	vpxord zmm5, zmm5, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm4, ZMMWORD PTR [r12+1792]
	vpxord zmm4, zmm4, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm3, ZMMWORD PTR [r12+1280]
	vpxord zmm3, zmm3, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm2, ZMMWORD PTR [r12+768]
	vpxord zmm2, zmm2, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm1, ZMMWORD PTR [r12+256]
	vpxord zmm1, zmm1, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm0, ZMMWORD PTR [r12+3712]
	vpxord zmm0, zmm0, zmm15
	vpxord zmm5, zmm5, zmm3
	vpxord zmm3, zmm3, zmm1
	vmovdqa64 zmm6, zmm1
	vpternlogd zmm6, zmm4, zmm2, 30
	vpandnq zmm6, zmm6, zmm3
	vpandnq zmm7, zmm4, zmm3
	vpxord zmm8, zmm2, zmm7
	vmovdqa64 zmm9, zmm6
	vpternlogd zmm9, zmm5, zmm8, 14
	vpxord zmm10, zmm4, zmm9
	vpandq zmm8, zmm8, zmm10
	vpxord zmm5, zmm5, zmm10
	vpternlogd zmm3, zmm5, zmm8, 140
	vpxord zmm3, zmm6, zmm3
	vpxord zmm2, zmm4, zmm2
	vpternlogd zmm5, zmm1, zmm7, 30
	vpternlogd zmm9, zmm5, zmm2, 180
	vmovdqa64 zmm7, zmm9
	vpternlogd zmm7, zmm0, zmm3, 180
	vpternlogd zmm9, zmm9, zmm9, 15
	vmovdqa64 zmm1, zmm9
	vpternlogd zmm1, zmm3, zmm0, 180
	vpternlogd zmm2, zmm3, zmm9, 6
	vpternlogd zmm5, zmm8, zmm2, 30
	vmovdqa64 zmm2, zmm5
	vpternlogd zmm2, zmm10, zmm0, 30
	vpternlogd zmm5, zmm0, zmm10, 120
	vmovdqa64 zmm0, zmm5
	vmovdqu32 ZMMWORD PTR [rcx], zmm1
	vmovdqa64 zmm1, zmm2
	vmovdqu32 zmm2, ZMMWORD PTR [rcx]
	vmovdqa64 zmm3, zmm7
	vmovdqu32 zmm15, ZMMWORD PTR [r13+3968]
	vpxord zmm0, zmm0, zmm15
	vmovdqu32 ZMMWORD PTR [r13+3968], zmm0
	vmovdqu32 zmm15, ZMMWORD PTR [r13+3328]
	vpxord zmm1, zmm1, zmm15
	vmovdqu32 ZMMWORD PTR [r13+3328], zmm1
	vmovdqu32 zmm15, ZMMWORD PTR [r13+2176]
	vpxord zmm2, zmm2, zmm15
	vmovdqu32 ZMMWORD PTR [r13+2176], zmm2
	vmovdqu32 zmm15, ZMMWORD PTR [r13+3072]
	vpxord zmm3, zmm3, zmm15
	vmovdqu32 ZMMWORD PTR [r13+3072], zmm3
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm5, ZMMWORD PTR [r12+256]
	vpxord zmm5, zmm5, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm4, ZMMWORD PTR [r12+3712]
	vpxord zmm4, zmm4, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm3, ZMMWORD PTR [r12+3200]
	vpxord zmm3, zmm3, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm2, ZMMWORD PTR [r12+2688]
	vpxord zmm2, zmm2, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm1, ZMMWORD PTR [r12+2176]
	vpxord zmm1, zmm1, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm0, ZMMWORD PTR [r12+1664]
	vpxord zmm0, zmm0, zmm15
	vporq zmm6, zmm5, zmm3
	vpandnq zmm7, zmm0, zmm6
	vpxord zmm8, zmm5, zmm7
	vpxord zmm9, zmm3, zmm8
	vporq zmm10, zmm2, zmm9
	vpternlogd zmm3, zmm7, zmm2, 180
	vporq zmm9, zmm5, zmm9
	vmovdqa64 zmm7, zmm9
	vpternlogd zmm7, zmm1, zmm3, 120
	vpxord zmm7, zmm2, zmm7
	vpxord zmm0, zmm0, zmm7
	vporq zmm11, zmm8, zmm0
	vpandq zmm12, zmm1, zmm11
	vpandq zmm13, zmm2, zmm9
	vpternlogd zmm13, zmm8, zmm12, 150
	vpandnq zmm11, zmm5, zmm11
	vpxord zmm1, zmm1, zmm10
	vmovdqa64 zmm14, zmm1
	vpternlogd zmm14, zmm3, zmm11, 111
	vpternlogd zmm7, zmm14, zmm4, 180
	vpternlogd zmm11, zmm13, zmm1, 222
	vpternlogd zmm11, zmm3, zmm12, 176
	vpternlogd zmm1, zmm0, zmm11, 120
	vpternlogd zmm9, zmm1, zmm3, 236
	vpternlogd zmm12, zmm4, zmm9, 72
	vpxord zmm13, zmm12, zmm13
	vpternlogd zmm5, zmm11, zmm6, 150
	vpternlogd zmm5, zmm2, zmm1, 120
	vpternlogd zmm11, zmm4, zmm10, 206
	vpxord zmm11, zmm11, zmm5
	vpternlogd zmm5, zmm10, zmm3, 6
	vpternlogd zmm5, zmm8, zmm1, 150
	vpternlogd zmm5, zmm10, zmm4, 120
	vmovdqa64 zmm0, zmm13
	vmovdqa64 zmm1, zmm7
	vmovdqa64 zmm2, zmm5
	vmovdqa64 zmm3, zmm11
	vmovdqu32 zmm15, ZMMWORD PTR [r13+2944]
	vpxord zmm0, zmm0, zmm15
	vmovdqu32 ZMMWORD PTR [r13+2944], zmm0
	vmovdqu32 zmm15, ZMMWORD PTR [r13+3584]
	vpxord zmm1, zmm1, zmm15
	vmovdqu32 ZMMWORD PTR [r13+3584], zmm1
	vmovdqu32 zmm15, ZMMWORD PTR [r13+1280]
	vpxord zmm2, zmm2, zmm15
	vmovdqu32 ZMMWORD PTR [r13+1280], zmm2
	vmovdqu32 zmm15, ZMMWORD PTR [r13+384]
	vpxord zmm3, zmm3, zmm15
	vmovdqu32 ZMMWORD PTR [r13+384], zmm3
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm5, ZMMWORD PTR [r12+2176]
	vpxord zmm5, zmm5, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm4, ZMMWORD PTR [r12+1664]
	vpxord zmm4, zmm4, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm3, ZMMWORD PTR [r12+1152]
	vpxord zmm3, zmm3, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm2, ZMMWORD PTR [r12+640]
	vpxord zmm2, zmm2, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm1, ZMMWORD PTR [r12+128]
	vpxord zmm1, zmm1, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm0, ZMMWORD PTR [r12+3584]
	vpxord zmm0, zmm0, zmm15
	vmovdqa64 zmm6, zmm5
	vpternlogd zmm6, zmm4, zmm0, 224
	vmovdqa64 zmm7, zmm6
	vpternlogd zmm7, zmm4, zmm1, 150
	vpxord zmm8, zmm0, zmm7
	vpandnq zmm9, zmm8, zmm1
	vpandq zmm8, zmm5, zmm8
	vpxord zmm10, zmm4, zmm8
	vpxord zmm11, zmm5, zmm3
	vporq zmm12, zmm10, zmm11
	vpxord zmm13, zmm7, zmm12
	vpandq zmm14, zmm3, zmm13
	vpandnq zmm15, zmm0, zmm14
	vporq zmm10, zmm9, zmm10
	vmovdqu32 ZMMWORD PTR [rcx], zmm8
	vpxord zmm8, zmm15, zmm10
	vmovdqu32 ZMMWORD PTR [rcx+64], zmm7
	vmovdqa64 zmm7, zmm13
	vpternlogd zmm7, zmm8, zmm2, 120
	vpxord zmm12, zmm4, zmm12
	vpternlogd zmm3, zmm0, zmm12, 180
	vmovdqu32 ZMMWORD PTR [rcx+128], zmm7
	vmovdqa64 zmm7, zmm3
	vpternlogd zmm7, zmm1, zmm14, 244
	vporq zmm11, zmm4, zmm11
	vporq zmm6, zmm6, zmm7
	vpternlogd zmm6, zmm8, zmm11, 150
	vpternlogd zmm10, zmm5, zmm13, 224
	vpxord zmm10, zmm3, zmm10
	vpandnq zmm15, zmm15, zmm10
	vpternlogd zmm15, zmm9, zmm2, 30
	vmovdqu32 zmm9, ZMMWORD PTR [rcx+64]
	vpternlogd zmm1, zmm9, zmm10, 144
	vpternlogd zmm12, zmm11, zmm11, 195
	vpternlogd zmm1, zmm2, zmm12, 18
	vpxord zmm6, zmm1, zmm6
	vpxord zmm3, zmm5, zmm3
	vmovdqu32 zmm5, ZMMWORD PTR [rcx]
	vpternlogd zmm3, zmm0, zmm5, 96
	vpternlogd zmm3, zmm14, zmm12, 150
	vpternlogd zmm3, zmm7, zmm2, 180
	vmovdqu32 zmm0, ZMMWORD PTR [rcx+128]
	vmovdqa64 zmm1, zmm15
	vmovdqa64 zmm2, zmm6
	vmovdqu32 zmm15, ZMMWORD PTR [r13+2688]
	vpxord zmm0, zmm0, zmm15
	vmovdqu32 ZMMWORD PTR [r13+2688], zmm0
	vmovdqu32 zmm15, ZMMWORD PTR [r13+2816]
	vpxord zmm1, zmm1, zmm15
	vmovdqu32 ZMMWORD PTR [r13+2816], zmm1
	vmovdqu32 zmm15, ZMMWORD PTR [r13+1536]
	vpxord zmm2, zmm2, zmm15
	vmovdqu32 ZMMWORD PTR [r13+1536], zmm2
	vmovdqu32 zmm15, ZMMWORD PTR [r13+2432]
	vpxord zmm3, zmm3, zmm15
	vmovdqu32 ZMMWORD PTR [r13+2432], zmm3
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm5, ZMMWORD PTR [r12+128]
	vpxord zmm5, zmm5, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm4, ZMMWORD PTR [r12+3584]
	vpxord zmm4, zmm4, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm3, ZMMWORD PTR [r12+3072]
	vpxord zmm3, zmm3, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm2, ZMMWORD PTR [r12+2560]
	vpxord zmm2, zmm2, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm1, ZMMWORD PTR [r12+2048]
	vpxord zmm1, zmm1, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm0, ZMMWORD PTR [r12+1536]
	vpxord zmm0, zmm0, zmm15
	vpxord zmm6, zmm2, zmm1
	vpxord zmm7, zmm3, zmm6
	vpandq zmm8, zmm0, zmm7
	vpandq zmm9, zmm2, zmm6
	vpxord zmm10, zmm4, zmm9
	vpandq zmm11, zmm8, zmm10
	vpandq zmm12, zmm0, zmm9
	vpxord zmm13, zmm3, zmm12
	vporq zmm14, zmm10, zmm13
	vpxord zmm6, zmm0, zmm6
	vpxord zmm15, zmm14, zmm6
	vpternlogd zmm15, zmm5, zmm11, 180
	vpandnq zmm7, zmm7, zmm1
	vpxord zmm13, zmm8, zmm13
	vmovdqu32 ZMMWORD PTR [rcx], zmm15
	vmovdqa64 zmm15, zmm13
	vpternlogd zmm15, zmm10, zmm7, 30
	vpxord zmm6, zmm8, zmm6
	vpandnq zmm2, zmm6, zmm2
	vpxord zmm13, zmm1, zmm13
	vpternlogd zmm13, zmm10, zmm2, 180
	vpandnq zmm12, zmm12, zmm6
	vporq zmm2, zmm2, zmm12
	vpternlogd zmm14, zmm13, zmm4, 72
	vpxord zmm14, zmm2, zmm14
	vmovdqa64 zmm6, zmm13
	vpternlogd zmm6, zmm14, zmm5, 120
	vpternlogd zmm12, zmm10, zmm3, 244
	vpternlogd zmm12, zmm9, zmm13, 224
	vpternlogd zmm0, zmm7, zmm2, 96
	vporq zmm0, zmm11, zmm0
	vpxord zmm11, zmm12, zmm0
	vmovdqa64 zmm2, zmm15
	vpternlogd zmm2, zmm11, zmm5, 180
	vpternlogd zmm15, zmm4, zmm0, 135
	vpternlogd zmm5, zmm14, zmm12, 246
	vpternlogd zmm5, zmm11, zmm15, 150
	vmovdqu32 zmm0, ZMMWORD PTR [rcx]
	vmovdqa64 zmm1, zmm6
	vmovdqu32 ZMMWORD PTR [rcx+64], zmm2
	vmovdqa64 zmm2, zmm5
	vmovdqu32 zmm3, ZMMWORD PTR [rcx+64]
	vmovdqu32 zmm15, ZMMWORD PTR [r13+896]
	vpxord zmm0, zmm0, zmm15
	vmovdqu32 ZMMWORD PTR [r13+896], zmm0
	vmovdqu32 zmm15, ZMMWORD PTR [r13+1152]
	vpxord zmm1, zmm1, zmm15
	vmovdqu32 ZMMWORD PTR [r13+1152], zmm1
	vmovdqu32 zmm15, ZMMWORD PTR [r13+2304]
	vpxord zmm2, zmm2, zmm15
	vmovdqu32 ZMMWORD PTR [r13+2304], zmm2
	vmovdqu32 zmm15, ZMMWORD PTR [r13]
	vpxord zmm3, zmm3, zmm15
	vmovdqu32 ZMMWORD PTR [r13], zmm3
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm5, ZMMWORD PTR [r12+2048]
	vpxord zmm5, zmm5, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm4, ZMMWORD PTR [r12+1536]
	vpxord zmm4, zmm4, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm3, ZMMWORD PTR [r12+1024]
	vpxord zmm3, zmm3, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm2, ZMMWORD PTR [r12+512]
	vpxord zmm2, zmm2, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm1, ZMMWORD PTR [r12]
	vpxord zmm1, zmm1, zmm15
	add rax, rax
	sbb rbx, rbx
	vmovq xmm15, rbx
	vpbroadcastq zmm15, xmm15
	vmovdqu32 zmm0, ZMMWORD PTR [r12+3968]
	vpxord zmm0, zmm0, zmm15
	vpandnq zmm6, zmm4, zmm3
	vmovdqa64 zmm7, zmm2
	vpternlogd zmm7, zmm1, zmm3, 180
	vpandq zmm8, zmm5, zmm7
	vpandnq zmm9, zmm6, zmm8
	vpandnq zmm10, zmm7, zmm4
	vporq zmm11, zmm5, zmm10
	vmovdqa64 zmm12, zmm1
	vpternlogd zmm12, zmm4, zmm3, 180
	vpandq zmm13, zmm11, zmm12
	vporq zmm8, zmm8, zmm13
	vpandnq zmm11, zmm11, zmm3
	vpternlogd zmm11, zmm13, zmm7, 105
	vpxord zmm6, zmm6, zmm11
	vmovdqa64 zmm7, zmm6
	vpternlogd zmm7, zmm9, zmm0, 30
	vpxord zmm6, zmm5, zmm6
	vpxord zmm11, zmm4, zmm11
	vmovdqa64 zmm13, zmm11
	vpternlogd zmm13, zmm1, zmm6, 120
	vpxord zmm10, zmm10, zmm13
	vpternlogd zmm4, zmm8, zmm13, 246
	vpternlogd zmm4, zmm1, zmm6, 150
	vpternlogd zmm8, zmm4, zmm0, 108
	vpxord zmm12, zmm12, zmm10
	vpternlogd zmm11, zmm12, zmm2, 54
	vpternlogd zmm5, zmm0, zmm11, 72
	vpxord zmm5, zmm5, zmm10
	vpternlogd zmm4, zmm12, zmm2, 64
	vpternlogd zmm4, zmm9, zmm11, 150
	vpternlogd zmm10, zmm4, zmm0, 30
	vmovdqa64 zmm0, zmm5
	vmovdqa64 zmm1, zmm8
	vmovdqa64 zmm2, zmm7
	vmovdqa64 zmm3, zmm10
	vmovdqu32 zmm15, ZMMWORD PTR [r13+1664]
	vpxord zmm0, zmm0, zmm15
	vmovdqu32 ZMMWORD PTR [r13+1664], zmm0
	vmovdqu32 zmm15, ZMMWORD PTR [r13+768]
	vpxord zmm1, zmm1, zmm15
	vmovdqu32 ZMMWORD PTR [r13+768], zmm1
	vmovdqu32 zmm15, ZMMWORD PTR [r13+2560]
	vpxord zmm2, zmm2, zmm15
	vmovdqu32 ZMMWORD PTR [r13+2560], zmm2
	vmovdqu32 zmm15, ZMMWORD PTR [r13+1920]
	vpxord zmm3, zmm3, zmm15
	vmovdqu32 ZMMWORD PTR [r13+1920], zmm3
	mov rbx, r12
	mov r12, r13
	mov r13, rbx
	sub r10, 1
	jne 20b
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+64]
	vmovdqu32 ZMMWORD PTR [rsi], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+64], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+512]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+576]
	vmovdqu32 ZMMWORD PTR [rsi+512], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+576], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+1024]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+1088]
	vmovdqu32 ZMMWORD PTR [rsi+1024], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+1088], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+1536]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+1600]
	vmovdqu32 ZMMWORD PTR [rsi+1536], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+1600], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+2048]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+2112]
	vmovdqu32 ZMMWORD PTR [rsi+2048], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+2112], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+2560]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+2624]
	vmovdqu32 ZMMWORD PTR [rsi+2560], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+2624], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+3072]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+3136]
	vmovdqu32 ZMMWORD PTR [rsi+3072], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+3136], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+3584]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+3648]
	vmovdqu32 ZMMWORD PTR [rsi+3584], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+3648], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+128]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+192]
	vmovdqu32 ZMMWORD PTR [rsi+128], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+192], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+640]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+704]
	vmovdqu32 ZMMWORD PTR [rsi+640], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+704], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+1152]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+1216]
	vmovdqu32 ZMMWORD PTR [rsi+1152], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+1216], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+1664]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+1728]
	vmovdqu32 ZMMWORD PTR [rsi+1664], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+1728], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+2176]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+2240]
	vmovdqu32 ZMMWORD PTR [rsi+2176], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+2240], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+2688]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+2752]
	vmovdqu32 ZMMWORD PTR [rsi+2688], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+2752], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+3200]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+3264]
	vmovdqu32 ZMMWORD PTR [rsi+3200], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+3264], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+3712]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+3776]
	vmovdqu32 ZMMWORD PTR [rsi+3712], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+3776], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+256]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+320]
	vmovdqu32 ZMMWORD PTR [rsi+256], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+320], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+768]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+832]
	vmovdqu32 ZMMWORD PTR [rsi+768], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+832], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+1280]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+1344]
	vmovdqu32 ZMMWORD PTR [rsi+1280], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+1344], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+1792]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+1856]
	vmovdqu32 ZMMWORD PTR [rsi+1792], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+1856], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+2304]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+2368]
	vmovdqu32 ZMMWORD PTR [rsi+2304], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+2368], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+2816]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+2880]
	vmovdqu32 ZMMWORD PTR [rsi+2816], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+2880], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+3328]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+3392]
	vmovdqu32 ZMMWORD PTR [rsi+3328], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+3392], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+3840]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+3904]
	vmovdqu32 ZMMWORD PTR [rsi+3840], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+3904], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+384]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+448]
	vmovdqu32 ZMMWORD PTR [rsi+384], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+448], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+896]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+960]
	vmovdqu32 ZMMWORD PTR [rsi+896], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+960], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+1408]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+1472]
	vmovdqu32 ZMMWORD PTR [rsi+1408], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+1472], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+1920]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+1984]
	vmovdqu32 ZMMWORD PTR [rsi+1920], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+1984], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+2432]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+2496]
	vmovdqu32 ZMMWORD PTR [rsi+2432], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+2496], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+2944]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+3008]
	vmovdqu32 ZMMWORD PTR [rsi+2944], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+3008], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+3456]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+3520]
	vmovdqu32 ZMMWORD PTR [rsi+3456], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+3520], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+3968]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+4032]
	vmovdqu32 ZMMWORD PTR [rsi+3968], zmm1
	vmovdqu32 ZMMWORD PTR [rsi+4032], zmm0
	sub r11, 1
	ret
	.cfi_endproc
	.p2align 6
