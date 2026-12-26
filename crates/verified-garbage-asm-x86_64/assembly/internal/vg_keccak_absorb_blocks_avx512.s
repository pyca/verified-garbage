// The functions of `src/internal/vg_keccak_absorb_blocks_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_keccak_absorb_blocks_avx512:
	.cfi_startproc
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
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
	vmovdqu64 zmm2 {k1}{z}, ZMMWORD PTR [rdi]
	kmovw k1, eax
	vmovdqu64 zmm4 {k1}{z}, ZMMWORD PTR [rdi+40]
	kmovw k1, eax
	vmovdqu64 zmm1 {k1}{z}, ZMMWORD PTR [rdi+80]
	kmovw k1, eax
	vmovdqu64 zmm3 {k1}{z}, ZMMWORD PTR [rdi+120]
	kmovw k1, eax
	vmovdqu64 zmm0 {k1}{z}, ZMMWORD PTR [rdi+160]
20:
21:
	vmovdqa64 zmm5, zmm2
	vpternlogd zmm5, zmm4, zmm1, 150
	vpternlogd zmm5, zmm3, zmm0, 150
	vpermq zmm6, zmm15, zmm5
	vpermq zmm5, zmm12, zmm5
	vprorq zmm6, zmm6, 63
	vpternlogd zmm4, zmm5, zmm6, 150
	vpternlogd zmm1, zmm5, zmm6, 150
	vpternlogd zmm3, zmm5, zmm6, 150
	vpternlogd zmm0, zmm5, zmm6, 150
	vpternlogd zmm2, zmm5, zmm6, 150
	vmovdqu32 zmm5, ZMMWORD PTR [r8+848]
	vprolvq zmm4, zmm4, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+888]
	vprolvq zmm1, zmm1, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+928]
	vprolvq zmm3, zmm3, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+968]
	vprolvq zmm0, zmm0, zmm5
	vpermq zmm4, zmm15, zmm4
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1008]
	vprolvq zmm2, zmm2, zmm5
	vpermq zmm1, zmm14, zmm1
	vpermq zmm3, zmm13, zmm3
	vpermq zmm0, zmm12, zmm0
	vmovdqa64 zmm5, zmm2
	vpternlogd zmm5, zmm4, zmm1, 210
	vmovdqu ymm6, YMMWORD PTR [r8+rcx*1+768]
	vpxord zmm5, zmm5, zmm6
	vmovdqa64 zmm6, zmm4
	vpternlogd zmm6, zmm1, zmm3, 210
	vpternlogd zmm1, zmm3, zmm0, 210
	vpternlogd zmm3, zmm0, zmm2, 210
	vpternlogd zmm0, zmm2, zmm4, 210
	vpermq zmm2, zmm15, zmm5
	vpermq zmm4, zmm15, zmm6
	vpermq zmm7, zmm12, zmm5
	vpermq zmm8, zmm12, zmm6
	vpermq zmm9, zmm15, zmm1
	vpermq zmm10, zmm15, zmm3
	vpxord zmm2, zmm5, zmm2
	vpxord zmm4, zmm6, zmm4
	vpxord zmm9, zmm1, zmm9
	vpxord zmm10, zmm3, zmm10
	vpermq zmm11, zmm14, zmm2
	vpternlogd zmm2, zmm11, zmm7, 150
	vpermq zmm7, zmm12, zmm1
	vpermq zmm11, zmm14, zmm4
	vpternlogd zmm4, zmm11, zmm8, 150
	vpermq zmm8, zmm12, zmm3
	vpermq zmm11, zmm14, zmm9
	vpternlogd zmm9, zmm11, zmm7, 150
	vpermq zmm7, zmm15, zmm0
	vpxord zmm7, zmm0, zmm7
	vpermq zmm11, zmm14, zmm10
	vpternlogd zmm10, zmm11, zmm8, 150
	vpermq zmm8, zmm12, zmm0
	vpermq zmm11, zmm14, zmm7
	vpternlogd zmm7, zmm11, zmm8, 150
	vprorq zmm8, zmm2, 63
	vpternlogd zmm0, zmm10, zmm8, 150
	vprorq zmm8, zmm4, 63
	vprorq zmm10, zmm10, 63
	vmovdqu32 zmm11, ZMMWORD PTR [r8+1128]
	vprolvq zmm0, zmm0, zmm11
	vpternlogd zmm1, zmm4, zmm10, 150
	vprorq zmm4, zmm9, 63
	vprorq zmm10, zmm7, 63
	vpternlogd zmm5, zmm7, zmm8, 150
	vmovdqu32 zmm7, ZMMWORD PTR [r8+1168]
	vprolvq zmm1, zmm1, zmm7
	vpermq zmm0, zmm14, zmm0
	vpternlogd zmm6, zmm2, zmm4, 150
	vpternlogd zmm3, zmm9, zmm10, 150
	vpermq zmm1, zmm15, zmm1
	vmovdqu32 zmm2, ZMMWORD PTR [r8+1208]
	vprolvq zmm2, zmm5, zmm2
	vmovdqu32 zmm4, ZMMWORD PTR [r8+1248]
	vprolvq zmm4, zmm6, zmm4
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1288]
	vprolvq zmm3, zmm3, zmm5
	vpermq zmm4, zmm13, zmm4
	vpermq zmm3, zmm12, zmm3
	vmovdqa64 zmm5, zmm0
	vpternlogd zmm5, zmm2, zmm4, 210
	vmovdqa64 zmm6, zmm2
	vpternlogd zmm6, zmm4, zmm1, 210
	vpternlogd zmm4, zmm1, zmm3, 210
	vpternlogd zmm1, zmm3, zmm0, 210
	vpternlogd zmm3, zmm0, zmm2, 210
	vpermq zmm0, zmm13, zmm5
	vmovdqu ymm2, YMMWORD PTR [r8+rcx*1+800]
	vpxord zmm2, zmm6, zmm2
	vpermq zmm4, zmm14, zmm4
	vpermq zmm1, zmm12, zmm1
	vpermq zmm3, zmm15, zmm3
	vmovdqa64 zmm5, zmm2
	vpternlogd zmm5, zmm4, zmm1, 150
	vpternlogd zmm5, zmm3, zmm0, 150
	vpermq zmm6, zmm13, zmm5
	vpermq zmm5, zmm14, zmm5
	vprorq zmm6, zmm6, 63
	vpternlogd zmm4, zmm5, zmm6, 150
	vpternlogd zmm1, zmm5, zmm6, 150
	vpternlogd zmm0, zmm5, zmm6, 150
	vpternlogd zmm3, zmm5, zmm6, 150
	vpternlogd zmm2, zmm5, zmm6, 150
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1328]
	vprolvq zmm4, zmm4, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1368]
	vprolvq zmm1, zmm1, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1408]
	vprolvq zmm0, zmm0, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1448]
	vprolvq zmm3, zmm3, zmm5
	vpermq zmm4, zmm14, zmm4
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1488]
	vprolvq zmm2, zmm2, zmm5
	vpermq zmm1, zmm12, zmm1
	vpermq zmm0, zmm13, zmm0
	vpermq zmm3, zmm15, zmm3
	vmovdqa64 zmm5, zmm1
	vpternlogd zmm5, zmm4, zmm2, 210
	vmovdqa64 zmm6, zmm4
	vpternlogd zmm6, zmm2, zmm0, 210
	vpermq zmm5, zmm14, zmm5
	vpermq zmm6, zmm15, zmm6
	vpternlogd zmm4, zmm1, zmm3, 154
	vpternlogd zmm1, zmm3, zmm0, 154
	vpternlogd zmm2, zmm0, zmm3, 210
	vpermq zmm0, zmm13, zmm4
	vpermq zmm1, zmm12, zmm1
	vmovdqu ymm3, YMMWORD PTR [r8+rcx*1+832]
	vpxord zmm2, zmm2, zmm3
	vmovdqa64 zmm3, zmm2
	vpternlogd zmm3, zmm6, zmm5, 150
	vpternlogd zmm3, zmm0, zmm1, 150
	vpermq zmm4, zmm15, zmm3
	vpermq zmm3, zmm12, zmm3
	vprorq zmm4, zmm4, 63
	vpternlogd zmm6, zmm3, zmm4, 150
	vpternlogd zmm5, zmm3, zmm4, 150
	vpternlogd zmm0, zmm3, zmm4, 150
	vpternlogd zmm1, zmm3, zmm4, 150
	vpternlogd zmm2, zmm3, zmm4, 150
	vmovdqu32 zmm3, ZMMWORD PTR [r8+1528]
	vprolvq zmm3, zmm6, zmm3
	vmovdqu32 zmm4, ZMMWORD PTR [r8+1568]
	vprolvq zmm4, zmm5, zmm4
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1608]
	vprolvq zmm0, zmm0, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1648]
	vprolvq zmm1, zmm1, zmm5
	vpermq zmm3, zmm13, zmm3
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1688]
	vprolvq zmm2, zmm2, zmm5
	vpermq zmm4, zmm15, zmm4
	vpermq zmm0, zmm12, zmm0
	vpermq zmm1, zmm14, zmm1
	vmovdqa64 zmm5, zmm3
	vpternlogd zmm5, zmm0, zmm2, 210
	vmovdqa64 zmm6, zmm0
	vpternlogd zmm6, zmm2, zmm4, 210
	vmovdqa64 zmm7, zmm4
	vpternlogd zmm7, zmm1, zmm3, 210
	vpermq zmm5, zmm15, zmm5
	vpternlogd zmm3, zmm1, zmm0, 198
	vpternlogd zmm2, zmm4, zmm1, 210
	vpermq zmm0, zmm13, zmm6
	vpermq zmm1, zmm14, zmm7
	vpermq zmm3, zmm12, zmm3
	vmovdqu ymm4, YMMWORD PTR [r8+rcx*1+864]
	vpxord zmm2, zmm2, zmm4
	vmovdqa64 zmm4, zmm2
	vpternlogd zmm4, zmm5, zmm1, 150
	vpternlogd zmm4, zmm0, zmm3, 150
	vpermq zmm6, zmm13, zmm4
	vpermq zmm4, zmm14, zmm4
	vprorq zmm6, zmm6, 63
	vpternlogd zmm5, zmm4, zmm6, 150
	vpternlogd zmm1, zmm4, zmm6, 150
	vpternlogd zmm3, zmm4, zmm6, 150
	vpternlogd zmm0, zmm4, zmm6, 150
	vpternlogd zmm2, zmm4, zmm6, 150
	vmovdqu32 zmm4, ZMMWORD PTR [r8+1728]
	vprolvq zmm4, zmm5, zmm4
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1768]
	vprolvq zmm1, zmm1, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1808]
	vprolvq zmm3, zmm3, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1848]
	vprolvq zmm0, zmm0, zmm5
	vpermq zmm4, zmm14, zmm4
	vmovdqu32 zmm5, ZMMWORD PTR [r8+1888]
	vprolvq zmm2, zmm2, zmm5
	vpermq zmm1, zmm12, zmm1
	vpermq zmm3, zmm13, zmm3
	vpermq zmm0, zmm15, zmm0
	vmovdqa64 zmm5, zmm1
	vpternlogd zmm5, zmm4, zmm2, 210
	vmovdqa64 zmm6, zmm4
	vpternlogd zmm6, zmm2, zmm3, 210
	vpermq zmm5, zmm12, zmm5
	vpermq zmm6, zmm14, zmm6
	vpternlogd zmm4, zmm1, zmm0, 154
	vpternlogd zmm1, zmm0, zmm3, 154
	vpternlogd zmm2, zmm3, zmm0, 210
	vpermq zmm0, zmm15, zmm4
	vpermq zmm1, zmm13, zmm1
	vmovdqu ymm3, YMMWORD PTR [r8+rcx*1+896]
	vpxord zmm2, zmm2, zmm3
	vmovdqa64 zmm3, zmm2
	vpternlogd zmm3, zmm6, zmm5, 150
	vpternlogd zmm3, zmm0, zmm1, 150
	vpermq zmm4, zmm14, zmm3
	vpermq zmm3, zmm13, zmm3
	vprorq zmm4, zmm4, 63
	vpternlogd zmm2, zmm3, zmm4, 150
	vpternlogd zmm6, zmm3, zmm4, 150
	vpternlogd zmm5, zmm3, zmm4, 150
	vpternlogd zmm0, zmm3, zmm4, 150
	vpternlogd zmm1, zmm3, zmm4, 150
	vmovdqu32 zmm3, ZMMWORD PTR [r8+1928]
	vprolvq zmm2, zmm2, zmm3
	vmovdqu32 zmm3, ZMMWORD PTR [r8+1968]
	vprolvq zmm3, zmm6, zmm3
	vmovdqu32 zmm4, ZMMWORD PTR [r8+2008]
	vprolvq zmm4, zmm5, zmm4
	vmovdqu32 zmm5, ZMMWORD PTR [r8+2048]
	vprolvq zmm0, zmm0, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+2088]
	vprolvq zmm1, zmm1, zmm5
	vmovdqu32 zmm5, ZMMWORD PTR [r8+2128]
	vpermq zmm5, zmm5, zmm2
	vmovdqu32 zmm6, ZMMWORD PTR [r8+2168]
	vpermq zmm6, zmm6, zmm2
	vmovdqu32 zmm7, ZMMWORD PTR [r8+2208]
	vpermq zmm2, zmm7, zmm2
	vmovdqu32 zmm7, ZMMWORD PTR [r8+2248]
	vpermq zmm7, zmm7, zmm3
	vmovdqu32 zmm8, ZMMWORD PTR [r8+2128]
	vpermq zmm8, zmm8, zmm3
	vmovdqu32 zmm9, ZMMWORD PTR [r8+2168]
	vpermq zmm3, zmm9, zmm3
	vmovdqu32 zmm9, ZMMWORD PTR [r8+2288]
	vpermq zmm9, zmm9, zmm4
	vmovdqu32 zmm10, ZMMWORD PTR [r8+2248]
	vpermq zmm10, zmm10, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r8+2128]
	vpermq zmm4, zmm11, zmm4
	vpternlogd zmm2, zmm6, zmm5, 154
	vmovdqu32 zmm5, ZMMWORD PTR [r8+2208]
	vpermq zmm5, zmm5, zmm0
	vmovdqu32 zmm6, ZMMWORD PTR [r8+2288]
	vpermq zmm6, zmm6, zmm0
	vmovdqu32 zmm11, ZMMWORD PTR [r8+2248]
	vpermq zmm0, zmm11, zmm0
	vmovdqu ymm11, YMMWORD PTR [r8+rcx*1+928]
	vpxord zmm2, zmm2, zmm11
	vpternlogd zmm3, zmm8, zmm7, 154
	vmovdqu32 zmm7, ZMMWORD PTR [r8+2168]
	vpermq zmm7, zmm7, zmm1
	vmovdqu32 zmm8, ZMMWORD PTR [r8+2208]
	vpermq zmm8, zmm8, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r8+2288]
	vpermq zmm1, zmm11, zmm1
	vpternlogd zmm4, zmm10, zmm9, 154
	vpternlogd zmm0, zmm6, zmm5, 154
	vpternlogd zmm1, zmm8, zmm7, 154
	add rcx, 192
	jne 21b
	cmp r14, r15
	jb 22f
	mov r10, r11
	kmovw k1, r10d
	vmovdqu64 zmm5 {k1}{z}, ZMMWORD PTR [r13]
	vpxord zmm2, zmm2, zmm5
	mov r10, r11
	shr r10, 5
	kmovw k1, r10d
	vmovdqu64 zmm5 {k1}{z}, ZMMWORD PTR [r13+40]
	vpxord zmm4, zmm4, zmm5
	mov r10, r11
	shr r10, 10
	kmovw k1, r10d
	vmovdqu64 zmm5 {k1}{z}, ZMMWORD PTR [r13+80]
	vpxord zmm1, zmm1, zmm5
	mov r10, r11
	shr r10, 15
	kmovw k1, r10d
	vmovdqu64 zmm5 {k1}{z}, ZMMWORD PTR [r13+120]
	vpxord zmm3, zmm3, zmm5
	mov r10, r11
	shr r10, 20
	kmovw k1, r10d
	vmovdqu64 zmm5 {k1}{z}, ZMMWORD PTR [r13+160]
	vpxord zmm0, zmm0, zmm5
	add r13, r15
	sub r14, r15
	mov rcx, -768
22:
	test rcx, rcx
	jne 20b
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi] {k1}, zmm2
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi+40] {k1}, zmm4
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi+80] {k1}, zmm1
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi+120] {k1}, zmm3
	kmovw k1, eax
	vmovdqu64 ZMMWORD PTR [rdi+160] {k1}, zmm0
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
