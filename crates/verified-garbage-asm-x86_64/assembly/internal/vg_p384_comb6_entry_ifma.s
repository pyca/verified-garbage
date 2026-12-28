// The functions of `src/internal/vg_p384_comb6_entry_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_comb6_entry_ifma:
	mov eax, 3
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
20:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1152]
	vpxorq ymm17, ymm17, ymm17
	vpaddq ymm17 {k6}, ymm17, ymm16
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k6}, ymm18, QWORD PTR [r11+1168]{1to4}
	vmovdqu64 YMMWORD PTR [r11+2240], ymm17
	vmovdqu64 YMMWORD PTR [r11+2496], ymm18
	add r11, 32
	sub rcx, 1
	jne 20b
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulmm_ifma}
	mov eax, 3
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
21:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1152]
	vmovdqu64 ymm18, YMMWORD PTR [r11+640]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm16, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpaddq ymm19 {k3}, ymm19, QWORD PTR [r11+2752]{1to4}
	vpaddq ymm19 {k3}, ymm19, ymm18
	vpsubq ymm19 {k3}, ymm19, QWORD PTR [r11+1176]{1to4}
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm16, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpermq ymm30, ymm16, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpermq ymm30, ymm17, 236
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k6}, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [r11+2240], ymm19
	vmovdqu64 YMMWORD PTR [r11+2496], ymm20
	vmovdqu64 YMMWORD PTR [r11+1664], ymm21
	add r11, 32
	sub rcx, 1
	jne 21b
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulmm_ifma}
	mov eax, 6
	kmovw k6, eax
	mov eax, 7
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
22:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1664]
	vpxorq ymm18, ymm18, ymm18
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18 {k2}, ymm18, ymm30
	vpermq ymm30, ymm16, 196
	vpaddq ymm18 {k6}, ymm18, ymm30
	vpermq ymm19, ymm18, 230
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpaddq ymm20 {k4}, ymm20, QWORD PTR [r11+2760]{1to4}
	vmovdqu64 YMMWORD PTR [r11+2240], ymm18
	vmovdqu64 YMMWORD PTR [r11+2496], ymm19
	vmovdqu64 YMMWORD PTR [r11+1664], ymm20
	add r11, 32
	sub rcx, 1
	jne 22b
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulmm_ifma}
	mov eax, 3
	kmovw k6, eax
	mov eax, 9
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
23:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1664]
	vmovdqu64 ymm18, YMMWORD PTR [r11+640]
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k2}, ymm19, QWORD PTR [r11+1680]{1to4}
	vpaddq ymm19 {k3}, ymm19, QWORD PTR [r11+2752]{1to4}
	vpaddq ymm19 {k3}, ymm19, ymm18
	vpsubq ymm19 {k3}, ymm19, ymm16
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+2752]{1to4}
	vpaddq ymm20 {k6}, ymm20, ymm18
	vpsubq ymm20 {k6}, ymm20, QWORD PTR [r11+2760]{1to4}
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm16, 164
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm18
	vpaddq ymm21 {k3}, ymm21, ymm17
	vpsubq ymm21 {k2}, ymm21, QWORD PTR [r11+2760]{1to4}
	vmovdqu64 YMMWORD PTR [r11+2240], ymm19
	vmovdqu64 YMMWORD PTR [r11+2496], ymm20
	vmovdqu64 YMMWORD PTR [r11+1664], ymm21
	add r11, 32
	sub rcx, 1
	jne 23b
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulmm_ifma}
	mov eax, 12
	kmovw k6, eax
	mov eax, 6
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
24:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1664]
	vmovdqu64 ymm18, YMMWORD PTR [r11+640]
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k2}, ymm19, QWORD PTR [r11+2760]{1to4}
	vpsllq ymm30, ymm17, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm16, 4
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k6}, ymm19, ymm30
	vpaddq ymm19 {k6}, ymm19, ymm18
	vpsubq ymm19 {k6}, ymm19, QWORD PTR [r11+1688]{1to4}
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, ymm17
	vpaddq ymm20 {k5}, ymm20, ymm17
	vpermq ymm30, ymm16, 192
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k7}, ymm20, ymm30
	vpaddq ymm20 {k7}, ymm20, ymm18
	vpsubq ymm20 {k7}, ymm20, QWORD PTR [r11+1688]{1to4}
	vmovdqu64 YMMWORD PTR [r11+2240], ymm19
	vmovdqu64 YMMWORD PTR [r11+2496], ymm20
	add r11, 32
	sub rcx, 1
	jne 24b
	lea r8, QWORD PTR [rdi+2240]
	lea r9, QWORD PTR [rdi+2496]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulmm_ifma}
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
	vmovdqa64 ymm0, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
	vmovdqa64 ymm1, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
	vmovdqa64 ymm2, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
	vmovdqa64 ymm3, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
	vmovdqa64 ymm4, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
	vmovdqa64 ymm5, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
	vmovdqa64 ymm6, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
	vmovdqa64 ymm7, ymm16
	ret
	.p2align 6
