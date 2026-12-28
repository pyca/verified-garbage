// The functions of `src/internal/vg_p521_comb_look8_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_comb_look8_ifma:
	vpbroadcastq zmm30, QWORD PTR [rdi+rbx*1+4383]
	vpbroadcastq zmm31, QWORD PTR [rdi+rbx*1+4384]
	vmovdqu64 zmm26, ZMMWORD PTR [r10+3136]
	vpsrlvq zmm30, zmm30, zmm26
	vpsrlvq zmm31, zmm31, zmm26
	vpsllq zmm28, zmm30, 59
	vpsraq zmm28, zmm28, 63
	vpsllq zmm29, zmm31, 59
	vpsraq zmm29, zmm29, 63
	vpsllq zmm27, zmm31, 58
	vpsraq zmm27, zmm27, 63
	lea r11, QWORD PTR [rdi]
	lea r9, QWORD PTR [rdi+10496]
	mov ecx, 11
20:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13984]
	vinserti64x4 zmm16, zmm16, YMMWORD PTR [r11+6240], 1
	vmovdqu64 ymm17, YMMWORD PTR [r11+5888]
	vinserti64x4 zmm17, zmm17, YMMWORD PTR [r11+10112], 1
	vmovdqu64 ymm18, YMMWORD PTR [r11+12576]
	vinserti64x4 zmm18, zmm18, YMMWORD PTR [r11+9760], 1
	vmovdqu64 ymm19, YMMWORD PTR [r11+12928]
	vinserti64x4 zmm19, zmm19, YMMWORD PTR [r11+4032], 1
	vmovdqa64 zmm20, zmm30
	vmovdqa64 zmm22, zmm30
	vpermi2q zmm20, zmm16, zmm17
	vpermi2q zmm22, zmm18, zmm19
	vpternlogq zmm20, zmm22, zmm28, 216
	vmovdqu64 ymm16, YMMWORD PTR [r11+14336]
	vinserti64x4 zmm16, zmm16, YMMWORD PTR [r11+15392], 1
	vmovdqu64 ymm17, YMMWORD PTR [r11+5536]
	vinserti64x4 zmm17, zmm17, YMMWORD PTR [r11+14688], 1
	vmovdqu64 ymm18, YMMWORD PTR [r11+8704]
	vinserti64x4 zmm18, zmm18, YMMWORD PTR [r11+7648], 1
	vmovdqu64 ymm19, YMMWORD PTR [r11+7296]
	vinserti64x4 zmm19, zmm19, YMMWORD PTR [r11+13280], 1
	vmovdqa64 zmm21, zmm31
	vmovdqa64 zmm22, zmm31
	vpermi2q zmm21, zmm16, zmm17
	vpermi2q zmm22, zmm18, zmm19
	vpternlogq zmm21, zmm22, zmm29, 216
	vpbroadcastq zmm23, QWORD PTR [r11+3688]
	vpsubq zmm23, zmm23, zmm21
	vpternlogq zmm23, zmm21, zmm27, 216
	vmovdqu64 ZMMWORD PTR [r9], zmm20
	vmovdqu64 ZMMWORD PTR [r9-3904], zmm23
	add r11, 32
	add r9, 64
	sub rcx, 1
	jne 20b
	ret
	.p2align 6
