// The functions of `src/internal/vg_keccak_absorb_blocks_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_keccak_absorb_blocks_avx512:
	mov r11, 1
	mov rcx, r15
	shr rcx, 3
	shl r11, cl
	sub r11, 1
	mov rax, 31
	lea r8, {VG_KECCAK_ZMM_TBL}
	mov rcx, -768
	vmovdqu32 zmm15, ZMMWORD PTR [r8+768]
	vmovdqu32 zmm14, ZMMWORD PTR [r8+1048]
	vmovdqu32 zmm13, ZMMWORD PTR [r8+1088]
	vmovdqu32 zmm12, ZMMWORD PTR [r8+808]
	kmovw k1, eax
	vmovdqu64 zmm0 {k1}{z}, ZMMWORD PTR [rdi]
	kmovw k1, eax
	vmovdqu64 zmm1 {k1}{z}, ZMMWORD PTR [rdi+40]
	kmovw k1, eax
	vmovdqu64 zmm3 {k1}{z}, ZMMWORD PTR [rdi+80]
	kmovw k1, eax
	vmovdqu64 zmm8 {k1}{z}, ZMMWORD PTR [rdi+120]
	kmovw k1, eax
	vmovdqu64 zmm4 {k1}{z}, ZMMWORD PTR [rdi+160]
20:
21:
	vmovdqa64 zmm7, zmm0
	vpternlogd zmm7, zmm1, zmm3, 150
	vpternlogd zmm7, zmm8, zmm4, 150
	vpermq zmm2, zmm15, zmm7
	vpermq zmm6, zmm12, zmm7
	vprorq zmm5, zmm2, 63
	vpternlogd zmm8, zmm6, zmm5, 150
	vmovdqu32 zmm7, ZMMWORD PTR [r8+848]
	vpternlogd zmm1, zmm6, zmm5, 150
	vprolvq zmm7, zmm1, zmm7
	vpermq zmm1, zmm15, zmm7
	vmovdqu32 zmm7, ZMMWORD PTR [r8+888]
	vpternlogd zmm3, zmm6, zmm5, 150
	vprolvq zmm7, zmm3, zmm7
	vmovdqu32 zmm3, ZMMWORD PTR [r8+928]
	vprolvq zmm2, zmm8, zmm3
	vmovdqu32 zmm9, ZMMWORD PTR [r8+968]
	vpternlogd zmm4, zmm6, zmm5, 150
	vprolvq zmm3, zmm4, zmm9
	vmovdqu32 zmm4, ZMMWORD PTR [r8+1008]
	vpermq zmm3, zmm12, zmm3
	vpternlogd zmm0, zmm6, zmm5, 150
	vpermq zmm5, zmm14, zmm7
	vpermq zmm2, zmm13, zmm2
	vprolvq zmm6, zmm0, zmm4
	vmovdqa64 zmm0, zmm6
	vpternlogd zmm0, zmm1, zmm5, 210
	vmovdqu ymm4, YMMWORD PTR [r8+rcx*1+768]
	vpxord zmm4, zmm0, zmm4
	vmovdqa64 zmm0, zmm1
	vpternlogd zmm0, zmm5, zmm2, 210
	vpternlogd zmm5, zmm2, zmm3, 210
	vpternlogd zmm2, zmm3, zmm6, 210
	vpternlogd zmm3, zmm6, zmm1, 210
	vpermq zmm10, zmm15, zmm4
	vpermq zmm9, zmm15, zmm0
	vpermq zmm11, zmm15, zmm2
	vpermq zmm7, zmm12, zmm4
	vpermq zmm1, zmm12, zmm0
	vpermq zmm8, zmm15, zmm5
	vpxord zmm6, zmm4, zmm10
	vpermq zmm10, zmm14, zmm6
	vpxord zmm9, zmm0, zmm9
	vpternlogd zmm6, zmm10, zmm7, 150
	vpermq zmm10, zmm14, zmm9
	vpternlogd zmm9, zmm10, zmm1, 150
	vpxord zmm1, zmm5, zmm8
	vpermq zmm8, zmm14, zmm1
	vpermq zmm10, zmm12, zmm5
	vpternlogd zmm1, zmm8, zmm10, 150
	vpermq zmm8, zmm15, zmm3
	vpxord zmm11, zmm2, zmm11
	vpermq zmm7, zmm12, zmm2
	vpermq zmm10, zmm14, zmm11
	vpternlogd zmm11, zmm10, zmm7, 150
	vpxord zmm10, zmm3, zmm8
	vpermq zmm7, zmm12, zmm3
	vpermq zmm8, zmm14, zmm10
	vpternlogd zmm10, zmm8, zmm7, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1128]
	vprorq zmm7, zmm6, 63
	vpternlogd zmm3, zmm11, zmm7, 150
	vprorq zmm7, zmm9, 63
	vprorq zmm11, zmm11, 63
	vpternlogd zmm5, zmm9, zmm11, 150
	vprorq zmm11, zmm1, 63
	vpternlogd zmm0, zmm6, zmm11, 150
	vprorq zmm11, zmm10, 63
	vmovdqu32 zmm9, ZMMWORD PTR [r8+1168]
	vprolvq zmm6, zmm5, zmm9
	vprolvq zmm8, zmm3, zmm8
	vpermq zmm6, zmm15, zmm6
	vpternlogd zmm4, zmm10, zmm7, 150
	vmovdqu32 zmm7, ZMMWORD PTR [r8+1248]
	vprolvq zmm3, zmm0, zmm7
	vpermq zmm7, zmm14, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1208]
	vprolvq zmm5, zmm4, zmm8
	vpternlogd zmm2, zmm1, zmm11, 150
	vmovdqu32 zmm1, ZMMWORD PTR [r8+1288]
	vmovdqa64 zmm4, zmm7
	vprolvq zmm0, zmm2, zmm1
	vpermq zmm2, zmm12, zmm0
	vpermq zmm0, zmm13, zmm3
	vmovdqa64 zmm1, zmm5
	vpternlogd zmm4, zmm5, zmm0, 210
	vpternlogd zmm1, zmm0, zmm6, 210
	vpternlogd zmm0, zmm6, zmm2, 210
	vpternlogd zmm6, zmm2, zmm7, 210
	vpternlogd zmm2, zmm7, zmm5, 210
	vmovdqu ymm3, YMMWORD PTR [r8+rcx*1+800]
	vpermq zmm0, zmm14, zmm0
	vpermq zmm5, zmm13, zmm4
	vpxord zmm4, zmm1, zmm3
	vpermq zmm3, zmm12, zmm6
	vpermq zmm7, zmm15, zmm2
	vmovdqa64 zmm6, zmm4
	vpternlogd zmm6, zmm0, zmm3, 150
	vpternlogd zmm6, zmm7, zmm5, 150
	vmovdqu32 zmm9, ZMMWORD PTR [r8+1328]
	vpermq zmm1, zmm13, zmm6
	vprorq zmm2, zmm1, 63
	vpermq zmm6, zmm14, zmm6
	vpternlogd zmm0, zmm6, zmm2, 150
	vpternlogd zmm5, zmm6, zmm2, 150
	vprolvq zmm1, zmm0, zmm9
	vpternlogd zmm4, zmm6, zmm2, 150
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1368]
	vpternlogd zmm3, zmm6, zmm2, 150
	vpternlogd zmm7, zmm6, zmm2, 150
	vprolvq zmm2, zmm3, zmm8
	vmovdqu32 zmm8, ZMMWORD PTR [r8+1448]
	vmovdqu32 zmm6, ZMMWORD PTR [r8+1488]
	vmovdqu32 zmm0, ZMMWORD PTR [r8+1408]
	vprolvq zmm5, zmm5, zmm0
	vprolvq zmm0, zmm7, zmm8
	vprolvq zmm6, zmm4, zmm6
	vpermq zmm3, zmm14, zmm1
	vmovdqa64 zmm4, zmm3
	vpermq zmm7, zmm15, zmm0
	vpermq zmm2, zmm12, zmm2
	vmovdqa64 zmm0, zmm2
	vpternlogd zmm0, zmm3, zmm6, 210
	vpermq zmm8, zmm13, zmm5
	vpternlogd zmm4, zmm6, zmm8, 210
	vpermq zmm1, zmm14, zmm0
	vpermq zmm0, zmm15, zmm4
	vpternlogd zmm3, zmm2, zmm7, 154
	vpternlogd zmm6, zmm8, zmm7, 210
	vpternlogd zmm2, zmm7, zmm8, 154
	vpermq zmm5, zmm12, zmm2
	vmovdqu ymm2, YMMWORD PTR [r8+rcx*1+832]
	vpxord zmm2, zmm6, zmm2
	vpermq zmm4, zmm13, zmm3
	vmovdqa64 zmm9, zmm2
	vpternlogd zmm9, zmm0, zmm1, 150
	vpternlogd zmm9, zmm4, zmm5, 150
	vpermq zmm8, zmm15, zmm9
	vmovdqu32 zmm6, ZMMWORD PTR [r8+1608]
	vprorq zmm3, zmm8, 63
	vpermq zmm7, zmm12, zmm9
	vpternlogd zmm2, zmm7, zmm3, 150
	vpternlogd zmm4, zmm7, zmm3, 150
	vpternlogd zmm1, zmm7, zmm3, 150
	vpternlogd zmm5, zmm7, zmm3, 150
	vmovdqu32 zmm9, ZMMWORD PTR [r8+1528]
	vpternlogd zmm0, zmm7, zmm3, 150
	vprolvq zmm3, zmm0, zmm9
	vmovdqu32 zmm0, ZMMWORD PTR [r8+1568]
	vprolvq zmm4, zmm4, zmm6
	vprolvq zmm1, zmm1, zmm0
	vmovdqu32 zmm6, ZMMWORD PTR [r8+1648]
	vprolvq zmm7, zmm5, zmm6
	vpermq zmm0, zmm15, zmm1
	vmovdqa64 zmm9, zmm0
	vpermq zmm1, zmm13, zmm3
	vpermq zmm8, zmm12, zmm4
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1688]
	vprolvq zmm6, zmm2, zmm5
	vmovdqa64 zmm3, zmm1
	vpternlogd zmm3, zmm8, zmm6, 210
	vpermq zmm5, zmm15, zmm3
	vmovdqa64 zmm4, zmm8
	vpternlogd zmm4, zmm6, zmm0, 210
	vpermq zmm10, zmm14, zmm7
	vpternlogd zmm9, zmm10, zmm1, 210
	vpermq zmm2, zmm14, zmm9
	vpternlogd zmm1, zmm10, zmm8, 198
	vpermq zmm7, zmm12, zmm1
	vpternlogd zmm6, zmm0, zmm10, 210
	vpermq zmm1, zmm13, zmm4
	vmovdqu ymm3, YMMWORD PTR [r8+rcx*1+864]
	vpxord zmm0, zmm6, zmm3
	vmovdqa64 zmm8, zmm0
	vpternlogd zmm8, zmm5, zmm2, 150
	vpternlogd zmm8, zmm1, zmm7, 150
	vpermq zmm4, zmm13, zmm8
	vpermq zmm6, zmm14, zmm8
	vprorq zmm3, zmm4, 63
	vpternlogd zmm2, zmm6, zmm3, 150
	vpternlogd zmm5, zmm6, zmm3, 150
	vpternlogd zmm1, zmm6, zmm3, 150
	vmovdqu32 zmm9, ZMMWORD PTR [r8+1728]
	vprolvq zmm8, zmm5, zmm9
	vpermq zmm4, zmm14, zmm8
	vmovdqu32 zmm9, ZMMWORD PTR [r8+1808]
	vpternlogd zmm7, zmm6, zmm3, 150
	vprolvq zmm5, zmm7, zmm9
	vpternlogd zmm0, zmm6, zmm3, 150
	vmovdqu32 zmm3, ZMMWORD PTR [r8+1768]
	vprolvq zmm3, zmm2, zmm3
	vmovdqu32 zmm2, ZMMWORD PTR [r8+1848]
	vprolvq zmm2, zmm1, zmm2
	vpermq zmm1, zmm13, zmm5
	vpermq zmm6, zmm15, zmm2
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1888]
	vprolvq zmm2, zmm0, zmm5
	vmovdqa64 zmm0, zmm4
	vpermq zmm5, zmm12, zmm3
	vmovdqa64 zmm3, zmm5
	vpternlogd zmm3, zmm4, zmm2, 210
	vpermq zmm3, zmm12, zmm3
	vpternlogd zmm0, zmm2, zmm1, 210
	vpermq zmm8, zmm14, zmm0
	vpternlogd zmm4, zmm5, zmm6, 154
	vpternlogd zmm5, zmm6, zmm1, 154
	vmovdqu ymm7, YMMWORD PTR [r8+rcx*1+896]
	vpternlogd zmm2, zmm1, zmm6, 210
	vpxord zmm0, zmm2, zmm7
	vmovdqa64 zmm1, zmm0
	vpternlogd zmm1, zmm8, zmm3, 150
	vpermq zmm5, zmm13, zmm5
	vpermq zmm6, zmm15, zmm4
	vpternlogd zmm1, zmm6, zmm5, 150
	vpermq zmm2, zmm14, zmm1
	vprorq zmm4, zmm2, 63
	vmovdqu32 zmm2, ZMMWORD PTR [r8+1928]
	vpermq zmm10, zmm13, zmm1
	vpternlogd zmm0, zmm10, zmm4, 150
	vprolvq zmm0, zmm0, zmm2
	vpternlogd zmm8, zmm10, zmm4, 150
	vmovdqu32 zmm2, ZMMWORD PTR [r8+2008]
	vmovdqu32 zmm1, ZMMWORD PTR [r8+1968]
	vprolvq zmm9, zmm8, zmm1
	vmovdqu32 zmm7, ZMMWORD PTR [r8+2208]
	vmovdqu32 zmm1, ZMMWORD PTR [r8+2168]
	vpternlogd zmm3, zmm10, zmm4, 150
	vprolvq zmm11, zmm3, zmm2
	vpternlogd zmm6, zmm10, zmm4, 150
	vmovdqu32 zmm2, ZMMWORD PTR [r8+2048]
	vprolvq zmm3, zmm6, zmm2
	vmovdqu32 zmm2, ZMMWORD PTR [r8+2128]
	vpternlogd zmm5, zmm10, zmm4, 150
	vmovdqu32 zmm6, ZMMWORD PTR [r8+2088]
	vprolvq zmm5, zmm5, zmm6
	vmovdqu32 zmm6, ZMMWORD PTR [r8+2168]
	vpermq zmm8, zmm6, zmm9
	vpermq zmm7, zmm7, zmm0
	vpermq zmm10, zmm1, zmm0
	vmovdqu32 zmm1, ZMMWORD PTR [r8+2248]
	vpermq zmm6, zmm1, zmm9
	vmovdqu32 zmm4, ZMMWORD PTR [r8+2128]
	vpermq zmm9, zmm2, zmm9
	vmovdqu32 zmm2, ZMMWORD PTR [r8+2288]
	vmovdqu32 zmm1, ZMMWORD PTR [r8+2248]
	vpermq zmm0, zmm4, zmm0
	vpternlogd zmm7, zmm10, zmm0, 154
	vpermq zmm0, zmm1, zmm11
	vmovdqu32 zmm4, ZMMWORD PTR [r8+2128]
	vpermq zmm1, zmm4, zmm11
	vmovdqu32 zmm10, ZMMWORD PTR [r8+2208]
	vpermq zmm11, zmm2, zmm11
	vmovdqu32 zmm4, ZMMWORD PTR [r8+2248]
	vpermq zmm4, zmm4, zmm3
	vmovdqu32 zmm2, ZMMWORD PTR [r8+2288]
	vpermq zmm10, zmm10, zmm3
	vpermq zmm3, zmm2, zmm3
	vmovdqu32 zmm2, ZMMWORD PTR [r8+2208]
	vpternlogd zmm4, zmm3, zmm10, 154
	vpternlogd zmm1, zmm0, zmm11, 154
	vmovdqu ymm0, YMMWORD PTR [r8+rcx*1+928]
	vmovdqu32 zmm10, ZMMWORD PTR [r8+2168]
	vpternlogd zmm8, zmm9, zmm6, 154
	vpermq zmm6, zmm10, zmm5
	vmovdqu32 zmm3, ZMMWORD PTR [r8+2288]
	vpermq zmm3, zmm3, zmm5
	vpxord zmm0, zmm7, zmm0
	vpermq zmm7, zmm2, zmm5
	vpternlogd zmm3, zmm7, zmm6, 154
	add rcx, 192
	jne 21b
	cmp r14, r15
	jb 22f
	mov r10, r11
	kmovw k1, r10d
	vmovdqu64 zmm5 {k1}{z}, ZMMWORD PTR [r13]
	vpxord zmm0, zmm0, zmm5
	mov r10, r11
	shr r10, 5
	kmovw k1, r10d
	vmovdqu64 zmm5 {k1}{z}, ZMMWORD PTR [r13+40]
	vpxord zmm1, zmm1, zmm5
	mov r10, r11
	shr r10, 10
	kmovw k1, r10d
	vmovdqu64 zmm5 {k1}{z}, ZMMWORD PTR [r13+80]
	vpxord zmm3, zmm3, zmm5
	mov r10, r11
	shr r10, 15
	kmovw k1, r10d
	vmovdqu64 zmm5 {k1}{z}, ZMMWORD PTR [r13+120]
	vpxord zmm8, zmm8, zmm5
	mov r10, r11
	shr r10, 20
	kmovw k1, r10d
	vmovdqu64 zmm5 {k1}{z}, ZMMWORD PTR [r13+160]
	vpxord zmm4, zmm4, zmm5
	add r13, r15
	sub r14, r15
	mov rcx, -768
22:
	test rcx, rcx
	jne 20b
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi] {k1}, zmm0
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi+40] {k1}, zmm1
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi+80] {k1}, zmm3
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi+120] {k1}, zmm8
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi+160] {k1}, zmm4
	vzeroupper
	ret
	.p2align 6
