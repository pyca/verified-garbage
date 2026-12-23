// The functions of `src/internal/vg_keccak_f1600_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_keccak_f1600_avx512:
	mov rax, 31
	lea r8, {VG_KECCAK_ZMM_TBL}
	mov rcx, -768
	kmovw k1, eax
	vmovdqu64 zmm5 {k1}{z}, ZMMWORD PTR [rdi]
	kmovw k1, eax
	vmovdqu64 zmm6 {k1}{z}, ZMMWORD PTR [rdi+40]
	kmovw k1, eax
	vmovdqu64 zmm7 {k1}{z}, ZMMWORD PTR [rdi+80]
	kmovw k1, eax
	vmovdqu64 zmm8 {k1}{z}, ZMMWORD PTR [rdi+120]
	kmovw k1, eax
	vmovdqu64 zmm9 {k1}{z}, ZMMWORD PTR [rdi+160]
	vmovdqa64 zmm0, zmm5
	vmovdqu32 zmm11, ZMMWORD PTR [r8+928]
	vpternlogd zmm0, zmm6, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+968]
	vpternlogd zmm0, zmm8, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+1008]
	vpternlogd zmm0, zmm9, zmm11, 216
	vmovdqa64 zmm1, zmm9
	vmovdqu32 zmm11, ZMMWORD PTR [r8+928]
	vpternlogd zmm1, zmm5, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+968]
	vpternlogd zmm1, zmm7, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+1008]
	vpternlogd zmm1, zmm8, zmm11, 216
	vmovdqa64 zmm2, zmm8
	vmovdqu32 zmm11, ZMMWORD PTR [r8+928]
	vpternlogd zmm2, zmm9, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+968]
	vpternlogd zmm2, zmm6, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+1008]
	vpternlogd zmm2, zmm7, zmm11, 216
	vmovdqa64 zmm3, zmm7
	vmovdqu32 zmm11, ZMMWORD PTR [r8+928]
	vpternlogd zmm3, zmm8, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+968]
	vpternlogd zmm3, zmm5, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+1008]
	vpternlogd zmm3, zmm6, zmm11, 216
	vmovdqa64 zmm4, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r8+928]
	vpternlogd zmm4, zmm7, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+968]
	vpternlogd zmm4, zmm9, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+1008]
	vpternlogd zmm4, zmm5, zmm11, 216
	vmovdqu32 zmm12, ZMMWORD PTR [r8+768]
	vmovdqu32 zmm13, ZMMWORD PTR [r8+808]
	vmovdqu32 zmm14, ZMMWORD PTR [r8+848]
	vmovdqu32 zmm15, ZMMWORD PTR [r8+888]
20:
	vmovdqa64 zmm6, zmm1
	vpternlogd zmm6, zmm2, zmm3, 150
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1048]
	vpternlogd zmm5, zmm2, zmm0, 202
	vpternlogd zmm6, zmm4, zmm0, 150
	vpermq zmm7, zmm15, zmm6
	vprorq zmm10, zmm7, 63
	vmovdqu32 zmm11, ZMMWORD PTR [r8+1048]
	vpternlogd zmm11, zmm4, zmm2, 202
	vmovdqu32 zmm9, ZMMWORD PTR [r8+1048]
	vpternlogd zmm9, zmm3, zmm1, 202
	vpermq zmm7, zmm12, zmm6
	vpternlogd zmm9, zmm7, zmm10, 150
	vpternlogd zmm11, zmm7, zmm10, 150
	vmovdqu32 zmm6, ZMMWORD PTR [r8+1088]
	vprolvq zmm2, zmm9, zmm6
	vmovdqu32 zmm6, ZMMWORD PTR [r8+1048]
	vpternlogd zmm6, zmm0, zmm3, 202
	vpternlogd zmm5, zmm7, zmm10, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1128]
	vprolvq zmm9, zmm11, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1168]
	vprolvq zmm11, zmm5, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1208]
	vmovdqa64 zmm3, zmm2
	vpermt2d zmm3, zmm8, zmm9
	vpternlogd zmm6, zmm7, zmm10, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1048]
	vpternlogd zmm8, zmm1, zmm4, 202
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1248]
	vprolvq zmm1, zmm6, zmm5
	vmovdqu32 zmm6, ZMMWORD PTR [r8+1288]
	vpermt2d zmm9, zmm6, zmm1
	vpternlogd zmm8, zmm7, zmm10, 150
	vmovdqu32 zmm7, ZMMWORD PTR [r8+1328]
	vprolvq zmm10, zmm8, zmm7
	vmovdqu32 zmm6, ZMMWORD PTR [r8+1368]
	vpermt2d zmm1, zmm6, zmm10
	vmovdqu32 zmm6, ZMMWORD PTR [r8+1408]
	vpermt2d zmm2, zmm6, zmm11
	vmovdqu32 zmm6, ZMMWORD PTR [r8+968]
	vpternlogd zmm6, zmm10, zmm11, 202
	vmovdqa64 zmm10, zmm3
	vpternlogd zmm10, zmm1, zmm2, 210
	vmovdqa64 zmm11, zmm6
	vpternlogd zmm11, zmm3, zmm1, 210
	vpternlogd zmm1, zmm2, zmm9, 210
	vpternlogd zmm2, zmm9, zmm6, 210
	vpermq zmm2, zmm12, zmm2
	vpermq zmm7, zmm13, zmm10
	vpternlogd zmm9, zmm6, zmm3, 210
	vpermq zmm1, zmm15, zmm1
	vmovdqu ymm0, YMMWORD PTR [r8+rcx*1+768]
	vpxord zmm10, zmm11, zmm0
	vmovdqa64 zmm6, zmm7
	vpternlogd zmm6, zmm1, zmm2, 150
	vpermq zmm5, zmm14, zmm9
	vpternlogd zmm6, zmm5, zmm10, 150
	vpermq zmm4, zmm14, zmm6
	vprorq zmm9, zmm4, 63
	vpermq zmm8, zmm13, zmm6
	vpternlogd zmm7, zmm8, zmm9, 150
	vmovdqu32 zmm11, ZMMWORD PTR [r8+1448]
	vprolvq zmm7, zmm7, zmm11
	vpternlogd zmm5, zmm8, zmm9, 150
	vmovdqu32 zmm11, ZMMWORD PTR [r8+1488]
	vprolvq zmm5, zmm5, zmm11
	vpternlogd zmm2, zmm8, zmm9, 150
	vmovdqu32 zmm3, ZMMWORD PTR [r8+1528]
	vprolvq zmm2, zmm2, zmm3
	vpternlogd zmm1, zmm8, zmm9, 150
	vpermq zmm6, zmm15, zmm5
	vmovdqu32 zmm11, ZMMWORD PTR [r8+1568]
	vprolvq zmm1, zmm1, zmm11
	vpermq zmm2, zmm14, zmm2
	vpternlogd zmm10, zmm8, zmm9, 150
	vpermq zmm1, zmm13, zmm1
	vpermq zmm11, zmm12, zmm7
	vmovdqu32 zmm9, ZMMWORD PTR [r8+1608]
	vprolvq zmm4, zmm10, zmm9
	vmovdqa64 zmm5, zmm6
	vpternlogd zmm5, zmm1, zmm4, 210
	vmovdqa64 zmm9, zmm4
	vpternlogd zmm9, zmm2, zmm11, 210
	vmovdqu ymm8, YMMWORD PTR [r8+rcx*1+800]
	vpxord zmm8, zmm9, zmm8
	vmovdqa64 zmm10, zmm2
	vpternlogd zmm10, zmm11, zmm6, 210
	vpternlogd zmm11, zmm6, zmm1, 210
	vpermq zmm9, zmm14, zmm5
	vpermq zmm5, zmm12, zmm10
	vpermq zmm10, zmm13, zmm11
	vpternlogd zmm1, zmm4, zmm2, 210
	vpermq zmm1, zmm15, zmm1
	vmovdqa64 zmm7, zmm5
	vpternlogd zmm7, zmm10, zmm9, 150
	vpternlogd zmm7, zmm1, zmm8, 150
	vpermq zmm3, zmm15, zmm7
	vpermq zmm11, zmm12, zmm7
	vprorq zmm2, zmm3, 63
	vpternlogd zmm5, zmm11, zmm2, 150
	vpternlogd zmm1, zmm11, zmm2, 150
	vmovdqu32 zmm7, ZMMWORD PTR [r8+1648]
	vprolvq zmm1, zmm1, zmm7
	vpermq zmm1, zmm14, zmm1
	vpternlogd zmm10, zmm11, zmm2, 150
	vmovdqu32 zmm7, ZMMWORD PTR [r8+1688]
	vprolvq zmm7, zmm10, zmm7
	vmovdqu32 zmm6, ZMMWORD PTR [r8+1728]
	vprolvq zmm6, zmm5, zmm6
	vpternlogd zmm9, zmm11, zmm2, 150
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1768]
	vprolvq zmm10, zmm9, zmm5
	vpermq zmm4, zmm12, zmm10
	vpternlogd zmm8, zmm11, zmm2, 150
	vpermq zmm9, zmm15, zmm7
	vmovdqu32 zmm11, ZMMWORD PTR [r8+1808]
	vprolvq zmm8, zmm8, zmm11
	vmovdqa64 zmm11, zmm8
	vpternlogd zmm11, zmm9, zmm1, 210
	vpermq zmm2, zmm13, zmm6
	vmovdqa64 zmm6, zmm9
	vpternlogd zmm6, zmm1, zmm2, 210
	vpternlogd zmm1, zmm2, zmm4, 210
	vpternlogd zmm2, zmm4, zmm8, 210
	vpternlogd zmm4, zmm8, zmm9, 210
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1848]
	vmovdqa64 zmm0, zmm11
	vpermt2d zmm0, zmm5, zmm6
	vmovdqu32 zmm9, ZMMWORD PTR [r8+1888]
	vmovdqa64 zmm3, zmm2
	vpermt2d zmm3, zmm9, zmm4
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1928]
	vpermt2d zmm2, zmm5, zmm1
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1968]
	vpermt2d zmm1, zmm8, zmm6
	vmovdqu32 zmm8, ZMMWORD PTR [r8+2008]
	vpermt2d zmm4, zmm8, zmm11
	vmovdqu ymm11, YMMWORD PTR [r8+rcx*1+832]
	vpxord zmm0, zmm0, zmm11
	add rcx, 96
	jne 20b
	vmovdqa64 zmm5, zmm0
	vmovdqu32 zmm11, ZMMWORD PTR [r8+928]
	vpternlogd zmm5, zmm1, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+968]
	vpternlogd zmm5, zmm3, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+1008]
	vpternlogd zmm5, zmm4, zmm11, 216
	vmovdqa64 zmm6, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r8+928]
	vpternlogd zmm6, zmm0, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+968]
	vpternlogd zmm6, zmm2, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+1008]
	vpternlogd zmm6, zmm3, zmm11, 216
	vmovdqa64 zmm7, zmm3
	vmovdqu32 zmm11, ZMMWORD PTR [r8+928]
	vpternlogd zmm7, zmm4, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+968]
	vpternlogd zmm7, zmm1, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+1008]
	vpternlogd zmm7, zmm2, zmm11, 216
	vmovdqa64 zmm8, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r8+928]
	vpternlogd zmm8, zmm3, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+968]
	vpternlogd zmm8, zmm0, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+1008]
	vpternlogd zmm8, zmm1, zmm11, 216
	vmovdqa64 zmm9, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r8+928]
	vpternlogd zmm9, zmm2, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+968]
	vpternlogd zmm9, zmm4, zmm11, 216
	vmovdqu32 zmm11, ZMMWORD PTR [r8+1008]
	vpternlogd zmm9, zmm0, zmm11, 216
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi] {k1}, zmm5
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi+40] {k1}, zmm6
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi+80] {k1}, zmm7
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi+120] {k1}, zmm8
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi+160] {k1}, zmm9
	vzeroupper
	ret
	.p2align 6
