// The functions of `src/internal/vg_p384_chain_win_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_chain_win_ifma:
	mov eax, 7
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
20:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3776]
	vpermq ymm17, ymm16, 189
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm16, 205
	vpaddq ymm18 {k6}, ymm18, ymm30
	vpaddq ymm18 {k5}, ymm18, QWORD PTR [r11+904]{1to4}
	vmovdqu64 YMMWORD PTR [r11+2496], ymm17
	vmovdqu64 YMMWORD PTR [r11+2240], ymm18
	add r11, 32
	sub rcx, 1
	jne 20b
	lea r8, QWORD PTR [rdi+2496]
	lea r9, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+2496]
	call {vg_p384_mulmm_ifma}
	mov eax, 5
	kmovw k6, eax
	mov eax, 6
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
21:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3776]
	vmovdqu64 ymm18, YMMWORD PTR [r11+1920]
	vmovdqu64 ymm19, YMMWORD PTR [r11+640]
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+2496]{1to4}
	vpaddq ymm20 {k3}, ymm20, QWORD PTR [r11+3800]{1to4}
	vpaddq ymm20 {k5}, ymm20, ymm18
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, ymm17
	vpermq ymm30, ymm16, 196
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm19
	vpaddq ymm21 {k5}, ymm21, ymm18
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpsubq ymm21 {k4}, ymm21, ymm30
	vmovdqu64 YMMWORD PTR [r11+2240], ymm16
	vmovdqu64 YMMWORD PTR [r11+2752], ymm20
	vmovdqu64 YMMWORD PTR [r11+3008], ymm21
	add r11, 32
	sub rcx, 1
	jne 21b
	lea r8, QWORD PTR [rdi+2752]
	lea r9, QWORD PTR [rdi+3008]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mulmm_ifma}
	mov eax, 6
	kmovw k6, eax
	mov eax, 9
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
22:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm18, YMMWORD PTR [r11+640]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm17, 229
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpaddq ymm19 {k2}, ymm19, ymm18
	vpaddq ymm19 {k3}, ymm19, QWORD PTR [r11+3800]{1to4}
	vpaddq ymm19 {k4}, ymm19, ymm16
	vpermq ymm30, ymm16, 212
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k4}, ymm19, ymm30
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [r11+2248]{1to4}
	vpaddq ymm20 {k2}, ymm20, ymm18
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+2768]{1to4}
	vpermq ymm30, ymm16, 212
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpaddq ymm20 {k5}, ymm20, QWORD PTR [r11+3784]{1to4}
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm20 {k2}, ymm20, ymm30
	vmovdqu64 YMMWORD PTR [r11+2496], ymm16
	vmovdqu64 YMMWORD PTR [r11+3008], ymm19
	vmovdqu64 YMMWORD PTR [r11+384], ymm20
	add r11, 32
	sub rcx, 1
	jne 22b
	lea r8, QWORD PTR [rdi+3008]
	lea r9, QWORD PTR [rdi+384]
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_mulmm_ifma}
	mov eax, 6
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
23:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm18, YMMWORD PTR [r11+640]
	vpermq ymm19, ymm16, 226
	vpaddq ymm19 {k3}, ymm19, ymm16
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [r11+2248]{1to4}
	vpaddq ymm20 {k2}, ymm20, ymm18
	vpermq ymm30, ymm16, 224
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm16
	vpaddq ymm20 {k5}, ymm20, QWORD PTR [r11+2512]{1to4}
	vpermq ymm30, ymm17, 100
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k5}, ymm20, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm20 {k2}, ymm20, ymm30
	vmovdqu64 YMMWORD PTR [r11+2752], ymm16
	vmovdqu64 YMMWORD PTR [r11+3776], ymm19
	vmovdqu64 YMMWORD PTR [r11+384], ymm20
	add r11, 32
	sub rcx, 1
	jne 23b
	lea r8, QWORD PTR [rdi+3776]
	lea r9, QWORD PTR [rdi+384]
	lea rdx, QWORD PTR [rdi+3776]
	call {vg_p384_mulmm_ifma}
	mov eax, 5
	kmovw k6, eax
	mov eax, 7
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
24:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3776]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2752]
	vmovdqu64 ymm18, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm19, YMMWORD PTR [r11+1920]
	vmovdqu64 ymm20, YMMWORD PTR [r11+640]
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k6}, ymm21, QWORD PTR [r11+2752]{1to4}
	vpaddq ymm21 {k6}, ymm21, QWORD PTR [r11+2760]{1to4}
	vpaddq ymm21 {k3}, ymm21, ymm16
	vpaddq ymm21 {k3}, ymm21, ymm20
	vpaddq ymm21 {k5}, ymm21, ymm19
	vpermq ymm30, ymm16, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm21 {k3}, ymm21, ymm30
	vpxorq ymm22, ymm22, ymm22
	vpermq ymm30, ymm16, 229
	vpaddq ymm22 {k7}, ymm22, ymm30
	vpaddq ymm22 {k2}, ymm22, ymm20
	vpaddq ymm22 {k3}, ymm22, ymm20
	vpaddq ymm22 {k5}, ymm22, ymm18
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm22 {k2}, ymm22, ymm30
	vpsubq ymm22 {k3}, ymm22, QWORD PTR [r11+3776]{1to4}
	vmovdqu64 YMMWORD PTR [r11+2240], ymm16
	vmovdqu64 YMMWORD PTR [r11+3008], ymm21
	vmovdqu64 YMMWORD PTR [r11+384], ymm22
	add r11, 32
	sub rcx, 1
	jne 24b
	lea r8, QWORD PTR [rdi+3008]
	lea r9, QWORD PTR [rdi+384]
	lea rdx, QWORD PTR [rdi+3008]
	call {vg_p384_mulmm_ifma}
	mov eax, 9
	kmovw k6, eax
	mov eax, 6
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
25:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm18, YMMWORD PTR [r11+640]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm17, 230
	vpaddq ymm19 {k6}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpaddq ymm19 {k7}, ymm19, QWORD PTR [r11+3024]{1to4}
	vpermq ymm30, ymm16, 212
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+2256]{1to4}
	vpaddq ymm20 {k4}, ymm20, QWORD PTR [r11+2248]{1to4}
	vpermq ymm30, ymm16, 36
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, QWORD PTR [r11+3024]{1to4}
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpaddq ymm20 {k4}, ymm20, ymm18
	vpermq ymm30, ymm17, 196
	vpsllq ymm30, ymm30, 1
	vpsubq ymm20 {k4}, ymm20, ymm30
	vmovdqu64 YMMWORD PTR [r11+2752], ymm16
	vmovdqu64 YMMWORD PTR [r11+3776], ymm19
	vmovdqu64 YMMWORD PTR [r11+384], ymm20
	add r11, 32
	sub rcx, 1
	jne 25b
	lea r8, QWORD PTR [rdi+3776]
	lea r9, QWORD PTR [rdi+384]
	call {vg_p384_mulmr_ifma}
	mov eax, 5
	kmovw k6, eax
	mov eax, 6
	kmovw k7, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2240]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+640]
	vpxorq ymm8, ymm8, ymm8
	vpaddq ymm8 {k2}, ymm8, QWORD PTR [rdi+2248]{1to4}
	vpaddq ymm8 {k6}, ymm8, ymm18
	vpermq ymm30, ymm0, 196
	vpaddq ymm8 {k7}, ymm8, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm8 {k2}, ymm8, ymm30
	vmovdqa64 ymm30, ymm0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpsubq ymm8 {k4}, ymm8, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm0, 196
	vpaddq ymm21 {k6}, ymm21, ymm30
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+2768]{1to4}
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vmovdqa64 ymm0, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2272]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+672]
	vpxorq ymm9, ymm9, ymm9
	vpaddq ymm9 {k2}, ymm9, QWORD PTR [rdi+2280]{1to4}
	vpaddq ymm9 {k6}, ymm9, ymm18
	vpermq ymm30, ymm1, 196
	vpaddq ymm9 {k7}, ymm9, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm9 {k2}, ymm9, ymm30
	vmovdqa64 ymm30, ymm1
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpsubq ymm9 {k4}, ymm9, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm1, 196
	vpaddq ymm21 {k6}, ymm21, ymm30
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+2800]{1to4}
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vmovdqa64 ymm1, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2304]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+704]
	vpxorq ymm10, ymm10, ymm10
	vpaddq ymm10 {k2}, ymm10, QWORD PTR [rdi+2312]{1to4}
	vpaddq ymm10 {k6}, ymm10, ymm18
	vpermq ymm30, ymm2, 196
	vpaddq ymm10 {k7}, ymm10, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm10 {k2}, ymm10, ymm30
	vmovdqa64 ymm30, ymm2
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpsubq ymm10 {k4}, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm2, 196
	vpaddq ymm21 {k6}, ymm21, ymm30
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+2832]{1to4}
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vmovdqa64 ymm2, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2336]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+736]
	vpxorq ymm11, ymm11, ymm11
	vpaddq ymm11 {k2}, ymm11, QWORD PTR [rdi+2344]{1to4}
	vpaddq ymm11 {k6}, ymm11, ymm18
	vpermq ymm30, ymm3, 196
	vpaddq ymm11 {k7}, ymm11, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm11 {k2}, ymm11, ymm30
	vmovdqa64 ymm30, ymm3
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpsubq ymm11 {k4}, ymm11, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm3, 196
	vpaddq ymm21 {k6}, ymm21, ymm30
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+2864]{1to4}
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vmovdqa64 ymm3, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2368]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+768]
	vpxorq ymm12, ymm12, ymm12
	vpaddq ymm12 {k2}, ymm12, QWORD PTR [rdi+2376]{1to4}
	vpaddq ymm12 {k6}, ymm12, ymm18
	vpermq ymm30, ymm4, 196
	vpaddq ymm12 {k7}, ymm12, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm12 {k2}, ymm12, ymm30
	vmovdqa64 ymm30, ymm4
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpsubq ymm12 {k4}, ymm12, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm4, 196
	vpaddq ymm21 {k6}, ymm21, ymm30
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+2896]{1to4}
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vmovdqa64 ymm4, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2400]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+800]
	vpxorq ymm13, ymm13, ymm13
	vpaddq ymm13 {k2}, ymm13, QWORD PTR [rdi+2408]{1to4}
	vpaddq ymm13 {k6}, ymm13, ymm18
	vpermq ymm30, ymm5, 196
	vpaddq ymm13 {k7}, ymm13, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm13 {k2}, ymm13, ymm30
	vmovdqa64 ymm30, ymm5
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpsubq ymm13 {k4}, ymm13, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm5, 196
	vpaddq ymm21 {k6}, ymm21, ymm30
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+2928]{1to4}
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vmovdqa64 ymm5, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2432]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+832]
	vpxorq ymm14, ymm14, ymm14
	vpaddq ymm14 {k2}, ymm14, QWORD PTR [rdi+2440]{1to4}
	vpaddq ymm14 {k6}, ymm14, ymm18
	vpermq ymm30, ymm6, 196
	vpaddq ymm14 {k7}, ymm14, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm14 {k2}, ymm14, ymm30
	vmovdqa64 ymm30, ymm6
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpsubq ymm14 {k4}, ymm14, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm6, 196
	vpaddq ymm21 {k6}, ymm21, ymm30
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+2960]{1to4}
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vmovdqa64 ymm6, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2464]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+864]
	vpxorq ymm15, ymm15, ymm15
	vpaddq ymm15 {k2}, ymm15, QWORD PTR [rdi+2472]{1to4}
	vpaddq ymm15 {k6}, ymm15, ymm18
	vpermq ymm30, ymm7, 196
	vpaddq ymm15 {k7}, ymm15, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm15 {k2}, ymm15, ymm30
	vmovdqa64 ymm30, ymm7
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpsubq ymm15 {k4}, ymm15, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm7, 196
	vpaddq ymm21 {k6}, ymm21, ymm30
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+2992]{1to4}
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vmovdqa64 ymm7, ymm21
	call {vg_p384_mulni_ifma}
	mov eax, 14
	kmovw k6, eax
	mov eax, 9
	kmovw k7, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+640]
	vpxorq ymm8, ymm8, ymm8
	vpaddq ymm8 {k2}, ymm8, QWORD PTR [rdi+3016]{1to4}
	vpaddq ymm8 {k2}, ymm8, ymm18
	vpermq ymm30, ymm0, 168
	vpaddq ymm8 {k6}, ymm8, ymm30
	vpermq ymm30, ymm0, 84
	vpsllq ymm30, ymm30, 1
	vpaddq ymm8 {k6}, ymm8, ymm30
	vmovdqa64 ymm30, ymm0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm8 {k2}, ymm8, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm16, 229
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm18
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+2768]{1to4}
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm0
	vpermq ymm30, ymm0, 212
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vmovdqa64 ymm30, ymm0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm21 {k2}, ymm21, ymm30
	vmovdqa64 ymm0, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+672]
	vpxorq ymm9, ymm9, ymm9
	vpaddq ymm9 {k2}, ymm9, QWORD PTR [rdi+3048]{1to4}
	vpaddq ymm9 {k2}, ymm9, ymm18
	vpermq ymm30, ymm1, 168
	vpaddq ymm9 {k6}, ymm9, ymm30
	vpermq ymm30, ymm1, 84
	vpsllq ymm30, ymm30, 1
	vpaddq ymm9 {k6}, ymm9, ymm30
	vmovdqa64 ymm30, ymm1
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm9 {k2}, ymm9, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm16, 229
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm18
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+2800]{1to4}
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm1
	vpermq ymm30, ymm1, 212
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vmovdqa64 ymm30, ymm1
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm21 {k2}, ymm21, ymm30
	vmovdqa64 ymm1, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+704]
	vpxorq ymm10, ymm10, ymm10
	vpaddq ymm10 {k2}, ymm10, QWORD PTR [rdi+3080]{1to4}
	vpaddq ymm10 {k2}, ymm10, ymm18
	vpermq ymm30, ymm2, 168
	vpaddq ymm10 {k6}, ymm10, ymm30
	vpermq ymm30, ymm2, 84
	vpsllq ymm30, ymm30, 1
	vpaddq ymm10 {k6}, ymm10, ymm30
	vmovdqa64 ymm30, ymm2
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm10 {k2}, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm16, 229
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm18
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+2832]{1to4}
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm2
	vpermq ymm30, ymm2, 212
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vmovdqa64 ymm30, ymm2
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm21 {k2}, ymm21, ymm30
	vmovdqa64 ymm2, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+736]
	vpxorq ymm11, ymm11, ymm11
	vpaddq ymm11 {k2}, ymm11, QWORD PTR [rdi+3112]{1to4}
	vpaddq ymm11 {k2}, ymm11, ymm18
	vpermq ymm30, ymm3, 168
	vpaddq ymm11 {k6}, ymm11, ymm30
	vpermq ymm30, ymm3, 84
	vpsllq ymm30, ymm30, 1
	vpaddq ymm11 {k6}, ymm11, ymm30
	vmovdqa64 ymm30, ymm3
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm11 {k2}, ymm11, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm16, 229
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm18
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+2864]{1to4}
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm3
	vpermq ymm30, ymm3, 212
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vmovdqa64 ymm30, ymm3
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm21 {k2}, ymm21, ymm30
	vmovdqa64 ymm3, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+768]
	vpxorq ymm12, ymm12, ymm12
	vpaddq ymm12 {k2}, ymm12, QWORD PTR [rdi+3144]{1to4}
	vpaddq ymm12 {k2}, ymm12, ymm18
	vpermq ymm30, ymm4, 168
	vpaddq ymm12 {k6}, ymm12, ymm30
	vpermq ymm30, ymm4, 84
	vpsllq ymm30, ymm30, 1
	vpaddq ymm12 {k6}, ymm12, ymm30
	vmovdqa64 ymm30, ymm4
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm12 {k2}, ymm12, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm16, 229
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm18
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+2896]{1to4}
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm4
	vpermq ymm30, ymm4, 212
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vmovdqa64 ymm30, ymm4
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm21 {k2}, ymm21, ymm30
	vmovdqa64 ymm4, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+800]
	vpxorq ymm13, ymm13, ymm13
	vpaddq ymm13 {k2}, ymm13, QWORD PTR [rdi+3176]{1to4}
	vpaddq ymm13 {k2}, ymm13, ymm18
	vpermq ymm30, ymm5, 168
	vpaddq ymm13 {k6}, ymm13, ymm30
	vpermq ymm30, ymm5, 84
	vpsllq ymm30, ymm30, 1
	vpaddq ymm13 {k6}, ymm13, ymm30
	vmovdqa64 ymm30, ymm5
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm13 {k2}, ymm13, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm16, 229
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm18
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+2928]{1to4}
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm5
	vpermq ymm30, ymm5, 212
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vmovdqa64 ymm30, ymm5
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm21 {k2}, ymm21, ymm30
	vmovdqa64 ymm5, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+832]
	vpxorq ymm14, ymm14, ymm14
	vpaddq ymm14 {k2}, ymm14, QWORD PTR [rdi+3208]{1to4}
	vpaddq ymm14 {k2}, ymm14, ymm18
	vpermq ymm30, ymm6, 168
	vpaddq ymm14 {k6}, ymm14, ymm30
	vpermq ymm30, ymm6, 84
	vpsllq ymm30, ymm30, 1
	vpaddq ymm14 {k6}, ymm14, ymm30
	vmovdqa64 ymm30, ymm6
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm14 {k2}, ymm14, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm16, 229
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm18
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+2960]{1to4}
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm6
	vpermq ymm30, ymm6, 212
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vmovdqa64 ymm30, ymm6
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm21 {k2}, ymm21, ymm30
	vmovdqa64 ymm6, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+864]
	vpxorq ymm15, ymm15, ymm15
	vpaddq ymm15 {k2}, ymm15, QWORD PTR [rdi+3240]{1to4}
	vpaddq ymm15 {k2}, ymm15, ymm18
	vpermq ymm30, ymm7, 168
	vpaddq ymm15 {k6}, ymm15, ymm30
	vpermq ymm30, ymm7, 84
	vpsllq ymm30, ymm30, 1
	vpaddq ymm15 {k6}, ymm15, ymm30
	vmovdqa64 ymm30, ymm7
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm15 {k2}, ymm15, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm16, 229
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm18
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+2992]{1to4}
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k3}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm7
	vpermq ymm30, ymm7, 212
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vmovdqa64 ymm30, ymm7
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm21 {k2}, ymm21, ymm30
	vmovdqa64 ymm7, ymm21
	call {vg_p384_mulni_ifma}
	mov eax, 14
	kmovw k6, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+640]
	vpxorq ymm8, ymm8, ymm8
	vpaddq ymm8 {k2}, ymm8, QWORD PTR [rdi+3016]{1to4}
	vpaddq ymm8 {k2}, ymm8, ymm17
	vpermq ymm30, ymm0, 224
	vpaddq ymm8 {k6}, ymm8, ymm30
	vpaddq ymm8 {k3}, ymm8, ymm0
	vpsllq ymm30, ymm16, 1
	vpsubq ymm8 {k2}, ymm8, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm0
	vpermq ymm20, ymm8, 230
	vmovdqa64 ymm0, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+672]
	vpxorq ymm9, ymm9, ymm9
	vpaddq ymm9 {k2}, ymm9, QWORD PTR [rdi+3048]{1to4}
	vpaddq ymm9 {k2}, ymm9, ymm17
	vpermq ymm30, ymm1, 224
	vpaddq ymm9 {k6}, ymm9, ymm30
	vpaddq ymm9 {k3}, ymm9, ymm1
	vpsllq ymm30, ymm16, 1
	vpsubq ymm9 {k2}, ymm9, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm1
	vpermq ymm20, ymm9, 230
	vmovdqa64 ymm1, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+704]
	vpxorq ymm10, ymm10, ymm10
	vpaddq ymm10 {k2}, ymm10, QWORD PTR [rdi+3080]{1to4}
	vpaddq ymm10 {k2}, ymm10, ymm17
	vpermq ymm30, ymm2, 224
	vpaddq ymm10 {k6}, ymm10, ymm30
	vpaddq ymm10 {k3}, ymm10, ymm2
	vpsllq ymm30, ymm16, 1
	vpsubq ymm10 {k2}, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm2
	vpermq ymm20, ymm10, 230
	vmovdqa64 ymm2, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+736]
	vpxorq ymm11, ymm11, ymm11
	vpaddq ymm11 {k2}, ymm11, QWORD PTR [rdi+3112]{1to4}
	vpaddq ymm11 {k2}, ymm11, ymm17
	vpermq ymm30, ymm3, 224
	vpaddq ymm11 {k6}, ymm11, ymm30
	vpaddq ymm11 {k3}, ymm11, ymm3
	vpsllq ymm30, ymm16, 1
	vpsubq ymm11 {k2}, ymm11, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm3
	vpermq ymm20, ymm11, 230
	vmovdqa64 ymm3, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+768]
	vpxorq ymm12, ymm12, ymm12
	vpaddq ymm12 {k2}, ymm12, QWORD PTR [rdi+3144]{1to4}
	vpaddq ymm12 {k2}, ymm12, ymm17
	vpermq ymm30, ymm4, 224
	vpaddq ymm12 {k6}, ymm12, ymm30
	vpaddq ymm12 {k3}, ymm12, ymm4
	vpsllq ymm30, ymm16, 1
	vpsubq ymm12 {k2}, ymm12, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm4
	vpermq ymm20, ymm12, 230
	vmovdqa64 ymm4, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+800]
	vpxorq ymm13, ymm13, ymm13
	vpaddq ymm13 {k2}, ymm13, QWORD PTR [rdi+3176]{1to4}
	vpaddq ymm13 {k2}, ymm13, ymm17
	vpermq ymm30, ymm5, 224
	vpaddq ymm13 {k6}, ymm13, ymm30
	vpaddq ymm13 {k3}, ymm13, ymm5
	vpsllq ymm30, ymm16, 1
	vpsubq ymm13 {k2}, ymm13, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm5
	vpermq ymm20, ymm13, 230
	vmovdqa64 ymm5, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+832]
	vpxorq ymm14, ymm14, ymm14
	vpaddq ymm14 {k2}, ymm14, QWORD PTR [rdi+3208]{1to4}
	vpaddq ymm14 {k2}, ymm14, ymm17
	vpermq ymm30, ymm6, 224
	vpaddq ymm14 {k6}, ymm14, ymm30
	vpaddq ymm14 {k3}, ymm14, ymm6
	vpsllq ymm30, ymm16, 1
	vpsubq ymm14 {k2}, ymm14, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm6
	vpermq ymm20, ymm14, 230
	vmovdqa64 ymm6, ymm20
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+864]
	vpxorq ymm15, ymm15, ymm15
	vpaddq ymm15 {k2}, ymm15, QWORD PTR [rdi+3240]{1to4}
	vpaddq ymm15 {k2}, ymm15, ymm17
	vpermq ymm30, ymm7, 224
	vpaddq ymm15 {k6}, ymm15, ymm30
	vpaddq ymm15 {k3}, ymm15, ymm7
	vpsllq ymm30, ymm16, 1
	vpsubq ymm15 {k2}, ymm15, ymm30
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm7
	vpermq ymm20, ymm15, 230
	vmovdqa64 ymm7, ymm20
	call {vg_p384_mulni_ifma}
	mov eax, 3
	kmovw k6, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3776]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1664]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+640]
	vpxorq ymm8, ymm8, ymm8
	vpermq ymm30, ymm0, 237
	vpaddq ymm8 {k6}, ymm8, ymm30
	vpaddq ymm8 {k2}, ymm8, ymm18
	vpaddq ymm8 {k4}, ymm8, QWORD PTR [rdi+2520]{1to4}
	vpaddq ymm8 {k5}, ymm8, ymm16
	vmovdqa64 ymm30, ymm0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm8 {k2}, ymm8, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, ymm16
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [rdi+3784]{1to4}
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+1176]{1to4}
	vpermq ymm30, ymm0, 212
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm18
	vpaddq ymm21 {k5}, ymm21, ymm17
	vpermq ymm30, ymm0, 196
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21 {k4}, ymm21, ymm30
	vmovdqa64 ymm0, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3808]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1696]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+672]
	vpxorq ymm9, ymm9, ymm9
	vpermq ymm30, ymm1, 237
	vpaddq ymm9 {k6}, ymm9, ymm30
	vpaddq ymm9 {k2}, ymm9, ymm18
	vpaddq ymm9 {k4}, ymm9, QWORD PTR [rdi+2552]{1to4}
	vpaddq ymm9 {k5}, ymm9, ymm16
	vmovdqa64 ymm30, ymm1
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm9 {k2}, ymm9, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, ymm16
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [rdi+3816]{1to4}
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+1208]{1to4}
	vpermq ymm30, ymm1, 212
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm18
	vpaddq ymm21 {k5}, ymm21, ymm17
	vpermq ymm30, ymm1, 196
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21 {k4}, ymm21, ymm30
	vmovdqa64 ymm1, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3840]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1728]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+704]
	vpxorq ymm10, ymm10, ymm10
	vpermq ymm30, ymm2, 237
	vpaddq ymm10 {k6}, ymm10, ymm30
	vpaddq ymm10 {k2}, ymm10, ymm18
	vpaddq ymm10 {k4}, ymm10, QWORD PTR [rdi+2584]{1to4}
	vpaddq ymm10 {k5}, ymm10, ymm16
	vmovdqa64 ymm30, ymm2
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm10 {k2}, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, ymm16
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [rdi+3848]{1to4}
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+1240]{1to4}
	vpermq ymm30, ymm2, 212
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm18
	vpaddq ymm21 {k5}, ymm21, ymm17
	vpermq ymm30, ymm2, 196
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21 {k4}, ymm21, ymm30
	vmovdqa64 ymm2, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3872]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1760]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+736]
	vpxorq ymm11, ymm11, ymm11
	vpermq ymm30, ymm3, 237
	vpaddq ymm11 {k6}, ymm11, ymm30
	vpaddq ymm11 {k2}, ymm11, ymm18
	vpaddq ymm11 {k4}, ymm11, QWORD PTR [rdi+2616]{1to4}
	vpaddq ymm11 {k5}, ymm11, ymm16
	vmovdqa64 ymm30, ymm3
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm11 {k2}, ymm11, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, ymm16
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [rdi+3880]{1to4}
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+1272]{1to4}
	vpermq ymm30, ymm3, 212
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm18
	vpaddq ymm21 {k5}, ymm21, ymm17
	vpermq ymm30, ymm3, 196
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21 {k4}, ymm21, ymm30
	vmovdqa64 ymm3, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3904]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1792]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+768]
	vpxorq ymm12, ymm12, ymm12
	vpermq ymm30, ymm4, 237
	vpaddq ymm12 {k6}, ymm12, ymm30
	vpaddq ymm12 {k2}, ymm12, ymm18
	vpaddq ymm12 {k4}, ymm12, QWORD PTR [rdi+2648]{1to4}
	vpaddq ymm12 {k5}, ymm12, ymm16
	vmovdqa64 ymm30, ymm4
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm12 {k2}, ymm12, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, ymm16
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [rdi+3912]{1to4}
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+1304]{1to4}
	vpermq ymm30, ymm4, 212
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm18
	vpaddq ymm21 {k5}, ymm21, ymm17
	vpermq ymm30, ymm4, 196
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21 {k4}, ymm21, ymm30
	vmovdqa64 ymm4, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3936]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1824]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+800]
	vpxorq ymm13, ymm13, ymm13
	vpermq ymm30, ymm5, 237
	vpaddq ymm13 {k6}, ymm13, ymm30
	vpaddq ymm13 {k2}, ymm13, ymm18
	vpaddq ymm13 {k4}, ymm13, QWORD PTR [rdi+2680]{1to4}
	vpaddq ymm13 {k5}, ymm13, ymm16
	vmovdqa64 ymm30, ymm5
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm13 {k2}, ymm13, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, ymm16
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [rdi+3944]{1to4}
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+1336]{1to4}
	vpermq ymm30, ymm5, 212
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm18
	vpaddq ymm21 {k5}, ymm21, ymm17
	vpermq ymm30, ymm5, 196
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21 {k4}, ymm21, ymm30
	vmovdqa64 ymm5, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3968]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1856]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+832]
	vpxorq ymm14, ymm14, ymm14
	vpermq ymm30, ymm6, 237
	vpaddq ymm14 {k6}, ymm14, ymm30
	vpaddq ymm14 {k2}, ymm14, ymm18
	vpaddq ymm14 {k4}, ymm14, QWORD PTR [rdi+2712]{1to4}
	vpaddq ymm14 {k5}, ymm14, ymm16
	vmovdqa64 ymm30, ymm6
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm14 {k2}, ymm14, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, ymm16
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [rdi+3976]{1to4}
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+1368]{1to4}
	vpermq ymm30, ymm6, 212
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm18
	vpaddq ymm21 {k5}, ymm21, ymm17
	vpermq ymm30, ymm6, 196
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21 {k4}, ymm21, ymm30
	vmovdqa64 ymm6, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+4000]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1888]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+864]
	vpxorq ymm15, ymm15, ymm15
	vpermq ymm30, ymm7, 237
	vpaddq ymm15 {k6}, ymm15, ymm30
	vpaddq ymm15 {k2}, ymm15, ymm18
	vpaddq ymm15 {k4}, ymm15, QWORD PTR [rdi+2744]{1to4}
	vpaddq ymm15 {k5}, ymm15, ymm16
	vmovdqa64 ymm30, ymm7
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm15 {k2}, ymm15, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, ymm16
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [rdi+4008]{1to4}
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [rdi+1400]{1to4}
	vpermq ymm30, ymm7, 212
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, ymm18
	vpaddq ymm21 {k5}, ymm21, ymm17
	vpermq ymm30, ymm7, 196
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21 {k4}, ymm21, ymm30
	vmovdqa64 ymm7, ymm21
	call {vg_p384_mulni_ifma}
	mov eax, 10
	kmovw k6, eax
	mov eax, 3
	kmovw k7, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2496]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+640]
	vpxorq ymm8, ymm8, ymm8
	vpermq ymm30, ymm0, 229
	vpaddq ymm8 {k2}, ymm8, ymm30
	vpaddq ymm8 {k2}, ymm8, ymm18
	vpaddq ymm8 {k6}, ymm8, QWORD PTR [rdi+2264]{1to4}
	vpaddq ymm8 {k4}, ymm8, QWORD PTR [rdi+2776]{1to4}
	vpermq ymm30, ymm0, 230
	vpsubq ymm8 {k2}, ymm8, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm0, 237
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm18
	vpaddq ymm21 {k4}, ymm21, ymm16
	vpermq ymm30, ymm0, 196
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpaddq ymm21 {k5}, ymm21, ymm17
	vpermq ymm30, ymm0, 230
	vpsubq ymm21 {k2}, ymm21, ymm30
	vmovdqa64 ymm0, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+672]
	vpxorq ymm9, ymm9, ymm9
	vpermq ymm30, ymm1, 229
	vpaddq ymm9 {k2}, ymm9, ymm30
	vpaddq ymm9 {k2}, ymm9, ymm18
	vpaddq ymm9 {k6}, ymm9, QWORD PTR [rdi+2296]{1to4}
	vpaddq ymm9 {k4}, ymm9, QWORD PTR [rdi+2808]{1to4}
	vpermq ymm30, ymm1, 230
	vpsubq ymm9 {k2}, ymm9, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm1, 237
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm18
	vpaddq ymm21 {k4}, ymm21, ymm16
	vpermq ymm30, ymm1, 196
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpaddq ymm21 {k5}, ymm21, ymm17
	vpermq ymm30, ymm1, 230
	vpsubq ymm21 {k2}, ymm21, ymm30
	vmovdqa64 ymm1, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2560]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+704]
	vpxorq ymm10, ymm10, ymm10
	vpermq ymm30, ymm2, 229
	vpaddq ymm10 {k2}, ymm10, ymm30
	vpaddq ymm10 {k2}, ymm10, ymm18
	vpaddq ymm10 {k6}, ymm10, QWORD PTR [rdi+2328]{1to4}
	vpaddq ymm10 {k4}, ymm10, QWORD PTR [rdi+2840]{1to4}
	vpermq ymm30, ymm2, 230
	vpsubq ymm10 {k2}, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm2, 237
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm18
	vpaddq ymm21 {k4}, ymm21, ymm16
	vpermq ymm30, ymm2, 196
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpaddq ymm21 {k5}, ymm21, ymm17
	vpermq ymm30, ymm2, 230
	vpsubq ymm21 {k2}, ymm21, ymm30
	vmovdqa64 ymm2, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2592]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+736]
	vpxorq ymm11, ymm11, ymm11
	vpermq ymm30, ymm3, 229
	vpaddq ymm11 {k2}, ymm11, ymm30
	vpaddq ymm11 {k2}, ymm11, ymm18
	vpaddq ymm11 {k6}, ymm11, QWORD PTR [rdi+2360]{1to4}
	vpaddq ymm11 {k4}, ymm11, QWORD PTR [rdi+2872]{1to4}
	vpermq ymm30, ymm3, 230
	vpsubq ymm11 {k2}, ymm11, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm3, 237
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm18
	vpaddq ymm21 {k4}, ymm21, ymm16
	vpermq ymm30, ymm3, 196
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpaddq ymm21 {k5}, ymm21, ymm17
	vpermq ymm30, ymm3, 230
	vpsubq ymm21 {k2}, ymm21, ymm30
	vmovdqa64 ymm3, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2624]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+768]
	vpxorq ymm12, ymm12, ymm12
	vpermq ymm30, ymm4, 229
	vpaddq ymm12 {k2}, ymm12, ymm30
	vpaddq ymm12 {k2}, ymm12, ymm18
	vpaddq ymm12 {k6}, ymm12, QWORD PTR [rdi+2392]{1to4}
	vpaddq ymm12 {k4}, ymm12, QWORD PTR [rdi+2904]{1to4}
	vpermq ymm30, ymm4, 230
	vpsubq ymm12 {k2}, ymm12, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm4, 237
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm18
	vpaddq ymm21 {k4}, ymm21, ymm16
	vpermq ymm30, ymm4, 196
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpaddq ymm21 {k5}, ymm21, ymm17
	vpermq ymm30, ymm4, 230
	vpsubq ymm21 {k2}, ymm21, ymm30
	vmovdqa64 ymm4, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2656]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+800]
	vpxorq ymm13, ymm13, ymm13
	vpermq ymm30, ymm5, 229
	vpaddq ymm13 {k2}, ymm13, ymm30
	vpaddq ymm13 {k2}, ymm13, ymm18
	vpaddq ymm13 {k6}, ymm13, QWORD PTR [rdi+2424]{1to4}
	vpaddq ymm13 {k4}, ymm13, QWORD PTR [rdi+2936]{1to4}
	vpermq ymm30, ymm5, 230
	vpsubq ymm13 {k2}, ymm13, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm5, 237
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm18
	vpaddq ymm21 {k4}, ymm21, ymm16
	vpermq ymm30, ymm5, 196
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpaddq ymm21 {k5}, ymm21, ymm17
	vpermq ymm30, ymm5, 230
	vpsubq ymm21 {k2}, ymm21, ymm30
	vmovdqa64 ymm5, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2688]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+832]
	vpxorq ymm14, ymm14, ymm14
	vpermq ymm30, ymm6, 229
	vpaddq ymm14 {k2}, ymm14, ymm30
	vpaddq ymm14 {k2}, ymm14, ymm18
	vpaddq ymm14 {k6}, ymm14, QWORD PTR [rdi+2456]{1to4}
	vpaddq ymm14 {k4}, ymm14, QWORD PTR [rdi+2968]{1to4}
	vpermq ymm30, ymm6, 230
	vpsubq ymm14 {k2}, ymm14, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm6, 237
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm18
	vpaddq ymm21 {k4}, ymm21, ymm16
	vpermq ymm30, ymm6, 196
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpaddq ymm21 {k5}, ymm21, ymm17
	vpermq ymm30, ymm6, 230
	vpsubq ymm21 {k2}, ymm21, ymm30
	vmovdqa64 ymm6, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2720]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+864]
	vpxorq ymm15, ymm15, ymm15
	vpermq ymm30, ymm7, 229
	vpaddq ymm15 {k2}, ymm15, ymm30
	vpaddq ymm15 {k2}, ymm15, ymm18
	vpaddq ymm15 {k6}, ymm15, QWORD PTR [rdi+2488]{1to4}
	vpaddq ymm15 {k4}, ymm15, QWORD PTR [rdi+3000]{1to4}
	vpermq ymm30, ymm7, 230
	vpsubq ymm15 {k2}, ymm15, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm7, 237
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm18
	vpaddq ymm21 {k4}, ymm21, ymm16
	vpermq ymm30, ymm7, 196
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpaddq ymm21 {k5}, ymm21, ymm17
	vpermq ymm30, ymm7, 230
	vpsubq ymm21 {k2}, ymm21, ymm30
	vmovdqa64 ymm7, ymm21
	lea rdx, QWORD PTR [rdi+2496]
	call {vg_p384_mulrm_ifma}
	mov eax, 6
	kmovw k6, eax
	mov eax, 5
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
26:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm18, YMMWORD PTR [r11+640]
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k2}, ymm19, QWORD PTR [r11+2504]{1to4}
	vpaddq ymm19 {k7}, ymm19, ymm18
	vpermq ymm30, ymm17, 216
	vpaddq ymm19 {k6}, ymm19, ymm30
	vpermq ymm30, ymm16, 36
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19 {k5}, ymm19, ymm30
	vpsubq ymm19 {k2}, ymm19, QWORD PTR [r11+2512]{1to4}
	vpsubq ymm19 {k4}, ymm19, ymm17
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [r11+2504]{1to4}
	vpaddq ymm20 {k5}, ymm20, QWORD PTR [r11+2520]{1to4}
	vpaddq ymm20 {k2}, ymm20, ymm18
	vpermq ymm30, ymm16, 192
	vpsllq ymm30, ymm30, 2
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpsubq ymm20 {k2}, ymm20, QWORD PTR [r11+2512]{1to4}
	vmovdqu64 YMMWORD PTR [r11+2240], ymm16
	vmovdqu64 YMMWORD PTR [r11+2752], ymm19
	vmovdqu64 YMMWORD PTR [r11+384], ymm20
	add r11, 32
	sub rcx, 1
	jne 26b
	lea r8, QWORD PTR [rdi+2752]
	lea r9, QWORD PTR [rdi+384]
	call {vg_p384_mulmr_ifma}
	mov eax, 5
	kmovw k6, eax
	mov eax, 7
	kmovw k7, eax
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3776]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+1920]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+640]
	vpxorq ymm8, ymm8, ymm8
	vpermq ymm30, ymm0, 200
	vpaddq ymm8 {k7}, ymm8, ymm30
	vpaddq ymm8 {k6}, ymm8, ymm19
	vpermq ymm30, ymm0, 244
	vpaddq ymm8 {k4}, ymm8, ymm30
	vpaddq ymm8 {k5}, ymm8, ymm17
	vpermq ymm30, ymm0, 230
	vpsubq ymm8 {k6}, ymm8, ymm30
	vpermq ymm30, ymm0, 229
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm8 {k2}, ymm8, ymm30
	vpermq ymm30, ymm0, 212
	vpsllq ymm30, ymm30, 1
	vpsubq ymm8 {k4}, ymm8, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k2}, ymm22, QWORD PTR [rdi+2248]{1to4}
	vpaddq ymm22 {k3}, ymm22, QWORD PTR [rdi+2256]{1to4}
	vpaddq ymm22 {k6}, ymm22, ymm19
	vpermq ymm30, ymm0, 196
	vpaddq ymm22 {k4}, ymm22, ymm30
	vpaddq ymm22 {k5}, ymm22, ymm18
	vpsubq ymm22 {k2}, ymm22, QWORD PTR [rdi+2256]{1to4}
	vpsubq ymm22 {k4}, ymm22, ymm0
	vpermq ymm30, ymm0, 212
	vpsllq ymm30, ymm30, 1
	vpsubq ymm22 {k4}, ymm22, ymm30
	vpermq ymm30, ymm0, 244
	vpsubq ymm22 {k4}, ymm22, ymm30
	vmovdqa64 ymm0, ymm22
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3808]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+1952]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+672]
	vpxorq ymm9, ymm9, ymm9
	vpermq ymm30, ymm1, 200
	vpaddq ymm9 {k7}, ymm9, ymm30
	vpaddq ymm9 {k6}, ymm9, ymm19
	vpermq ymm30, ymm1, 244
	vpaddq ymm9 {k4}, ymm9, ymm30
	vpaddq ymm9 {k5}, ymm9, ymm17
	vpermq ymm30, ymm1, 230
	vpsubq ymm9 {k6}, ymm9, ymm30
	vpermq ymm30, ymm1, 229
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm9 {k2}, ymm9, ymm30
	vpermq ymm30, ymm1, 212
	vpsllq ymm30, ymm30, 1
	vpsubq ymm9 {k4}, ymm9, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k2}, ymm22, QWORD PTR [rdi+2280]{1to4}
	vpaddq ymm22 {k3}, ymm22, QWORD PTR [rdi+2288]{1to4}
	vpaddq ymm22 {k6}, ymm22, ymm19
	vpermq ymm30, ymm1, 196
	vpaddq ymm22 {k4}, ymm22, ymm30
	vpaddq ymm22 {k5}, ymm22, ymm18
	vpsubq ymm22 {k2}, ymm22, QWORD PTR [rdi+2288]{1to4}
	vpsubq ymm22 {k4}, ymm22, ymm1
	vpermq ymm30, ymm1, 212
	vpsllq ymm30, ymm30, 1
	vpsubq ymm22 {k4}, ymm22, ymm30
	vpermq ymm30, ymm1, 244
	vpsubq ymm22 {k4}, ymm22, ymm30
	vmovdqa64 ymm1, ymm22
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3840]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+1984]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+704]
	vpxorq ymm10, ymm10, ymm10
	vpermq ymm30, ymm2, 200
	vpaddq ymm10 {k7}, ymm10, ymm30
	vpaddq ymm10 {k6}, ymm10, ymm19
	vpermq ymm30, ymm2, 244
	vpaddq ymm10 {k4}, ymm10, ymm30
	vpaddq ymm10 {k5}, ymm10, ymm17
	vpermq ymm30, ymm2, 230
	vpsubq ymm10 {k6}, ymm10, ymm30
	vpermq ymm30, ymm2, 229
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm10 {k2}, ymm10, ymm30
	vpermq ymm30, ymm2, 212
	vpsllq ymm30, ymm30, 1
	vpsubq ymm10 {k4}, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k2}, ymm22, QWORD PTR [rdi+2312]{1to4}
	vpaddq ymm22 {k3}, ymm22, QWORD PTR [rdi+2320]{1to4}
	vpaddq ymm22 {k6}, ymm22, ymm19
	vpermq ymm30, ymm2, 196
	vpaddq ymm22 {k4}, ymm22, ymm30
	vpaddq ymm22 {k5}, ymm22, ymm18
	vpsubq ymm22 {k2}, ymm22, QWORD PTR [rdi+2320]{1to4}
	vpsubq ymm22 {k4}, ymm22, ymm2
	vpermq ymm30, ymm2, 212
	vpsllq ymm30, ymm30, 1
	vpsubq ymm22 {k4}, ymm22, ymm30
	vpermq ymm30, ymm2, 244
	vpsubq ymm22 {k4}, ymm22, ymm30
	vmovdqa64 ymm2, ymm22
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3872]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2016]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+736]
	vpxorq ymm11, ymm11, ymm11
	vpermq ymm30, ymm3, 200
	vpaddq ymm11 {k7}, ymm11, ymm30
	vpaddq ymm11 {k6}, ymm11, ymm19
	vpermq ymm30, ymm3, 244
	vpaddq ymm11 {k4}, ymm11, ymm30
	vpaddq ymm11 {k5}, ymm11, ymm17
	vpermq ymm30, ymm3, 230
	vpsubq ymm11 {k6}, ymm11, ymm30
	vpermq ymm30, ymm3, 229
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm11 {k2}, ymm11, ymm30
	vpermq ymm30, ymm3, 212
	vpsllq ymm30, ymm30, 1
	vpsubq ymm11 {k4}, ymm11, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k2}, ymm22, QWORD PTR [rdi+2344]{1to4}
	vpaddq ymm22 {k3}, ymm22, QWORD PTR [rdi+2352]{1to4}
	vpaddq ymm22 {k6}, ymm22, ymm19
	vpermq ymm30, ymm3, 196
	vpaddq ymm22 {k4}, ymm22, ymm30
	vpaddq ymm22 {k5}, ymm22, ymm18
	vpsubq ymm22 {k2}, ymm22, QWORD PTR [rdi+2352]{1to4}
	vpsubq ymm22 {k4}, ymm22, ymm3
	vpermq ymm30, ymm3, 212
	vpsllq ymm30, ymm30, 1
	vpsubq ymm22 {k4}, ymm22, ymm30
	vpermq ymm30, ymm3, 244
	vpsubq ymm22 {k4}, ymm22, ymm30
	vmovdqa64 ymm3, ymm22
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3904]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2048]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+768]
	vpxorq ymm12, ymm12, ymm12
	vpermq ymm30, ymm4, 200
	vpaddq ymm12 {k7}, ymm12, ymm30
	vpaddq ymm12 {k6}, ymm12, ymm19
	vpermq ymm30, ymm4, 244
	vpaddq ymm12 {k4}, ymm12, ymm30
	vpaddq ymm12 {k5}, ymm12, ymm17
	vpermq ymm30, ymm4, 230
	vpsubq ymm12 {k6}, ymm12, ymm30
	vpermq ymm30, ymm4, 229
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm12 {k2}, ymm12, ymm30
	vpermq ymm30, ymm4, 212
	vpsllq ymm30, ymm30, 1
	vpsubq ymm12 {k4}, ymm12, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k2}, ymm22, QWORD PTR [rdi+2376]{1to4}
	vpaddq ymm22 {k3}, ymm22, QWORD PTR [rdi+2384]{1to4}
	vpaddq ymm22 {k6}, ymm22, ymm19
	vpermq ymm30, ymm4, 196
	vpaddq ymm22 {k4}, ymm22, ymm30
	vpaddq ymm22 {k5}, ymm22, ymm18
	vpsubq ymm22 {k2}, ymm22, QWORD PTR [rdi+2384]{1to4}
	vpsubq ymm22 {k4}, ymm22, ymm4
	vpermq ymm30, ymm4, 212
	vpsllq ymm30, ymm30, 1
	vpsubq ymm22 {k4}, ymm22, ymm30
	vpermq ymm30, ymm4, 244
	vpsubq ymm22 {k4}, ymm22, ymm30
	vmovdqa64 ymm4, ymm22
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3936]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2080]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+800]
	vpxorq ymm13, ymm13, ymm13
	vpermq ymm30, ymm5, 200
	vpaddq ymm13 {k7}, ymm13, ymm30
	vpaddq ymm13 {k6}, ymm13, ymm19
	vpermq ymm30, ymm5, 244
	vpaddq ymm13 {k4}, ymm13, ymm30
	vpaddq ymm13 {k5}, ymm13, ymm17
	vpermq ymm30, ymm5, 230
	vpsubq ymm13 {k6}, ymm13, ymm30
	vpermq ymm30, ymm5, 229
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm13 {k2}, ymm13, ymm30
	vpermq ymm30, ymm5, 212
	vpsllq ymm30, ymm30, 1
	vpsubq ymm13 {k4}, ymm13, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k2}, ymm22, QWORD PTR [rdi+2408]{1to4}
	vpaddq ymm22 {k3}, ymm22, QWORD PTR [rdi+2416]{1to4}
	vpaddq ymm22 {k6}, ymm22, ymm19
	vpermq ymm30, ymm5, 196
	vpaddq ymm22 {k4}, ymm22, ymm30
	vpaddq ymm22 {k5}, ymm22, ymm18
	vpsubq ymm22 {k2}, ymm22, QWORD PTR [rdi+2416]{1to4}
	vpsubq ymm22 {k4}, ymm22, ymm5
	vpermq ymm30, ymm5, 212
	vpsllq ymm30, ymm30, 1
	vpsubq ymm22 {k4}, ymm22, ymm30
	vpermq ymm30, ymm5, 244
	vpsubq ymm22 {k4}, ymm22, ymm30
	vmovdqa64 ymm5, ymm22
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3968]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2112]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+832]
	vpxorq ymm14, ymm14, ymm14
	vpermq ymm30, ymm6, 200
	vpaddq ymm14 {k7}, ymm14, ymm30
	vpaddq ymm14 {k6}, ymm14, ymm19
	vpermq ymm30, ymm6, 244
	vpaddq ymm14 {k4}, ymm14, ymm30
	vpaddq ymm14 {k5}, ymm14, ymm17
	vpermq ymm30, ymm6, 230
	vpsubq ymm14 {k6}, ymm14, ymm30
	vpermq ymm30, ymm6, 229
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm14 {k2}, ymm14, ymm30
	vpermq ymm30, ymm6, 212
	vpsllq ymm30, ymm30, 1
	vpsubq ymm14 {k4}, ymm14, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k2}, ymm22, QWORD PTR [rdi+2440]{1to4}
	vpaddq ymm22 {k3}, ymm22, QWORD PTR [rdi+2448]{1to4}
	vpaddq ymm22 {k6}, ymm22, ymm19
	vpermq ymm30, ymm6, 196
	vpaddq ymm22 {k4}, ymm22, ymm30
	vpaddq ymm22 {k5}, ymm22, ymm18
	vpsubq ymm22 {k2}, ymm22, QWORD PTR [rdi+2448]{1to4}
	vpsubq ymm22 {k4}, ymm22, ymm6
	vpermq ymm30, ymm6, 212
	vpsllq ymm30, ymm30, 1
	vpsubq ymm22 {k4}, ymm22, ymm30
	vpermq ymm30, ymm6, 244
	vpsubq ymm22 {k4}, ymm22, ymm30
	vmovdqa64 ymm6, ymm22
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4000]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2144]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+864]
	vpxorq ymm15, ymm15, ymm15
	vpermq ymm30, ymm7, 200
	vpaddq ymm15 {k7}, ymm15, ymm30
	vpaddq ymm15 {k6}, ymm15, ymm19
	vpermq ymm30, ymm7, 244
	vpaddq ymm15 {k4}, ymm15, ymm30
	vpaddq ymm15 {k5}, ymm15, ymm17
	vpermq ymm30, ymm7, 230
	vpsubq ymm15 {k6}, ymm15, ymm30
	vpermq ymm30, ymm7, 229
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm15 {k2}, ymm15, ymm30
	vpermq ymm30, ymm7, 212
	vpsllq ymm30, ymm30, 1
	vpsubq ymm15 {k4}, ymm15, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k2}, ymm22, QWORD PTR [rdi+2472]{1to4}
	vpaddq ymm22 {k3}, ymm22, QWORD PTR [rdi+2480]{1to4}
	vpaddq ymm22 {k6}, ymm22, ymm19
	vpermq ymm30, ymm7, 196
	vpaddq ymm22 {k4}, ymm22, ymm30
	vpaddq ymm22 {k5}, ymm22, ymm18
	vpsubq ymm22 {k2}, ymm22, QWORD PTR [rdi+2480]{1to4}
	vpsubq ymm22 {k4}, ymm22, ymm7
	vpermq ymm30, ymm7, 212
	vpsllq ymm30, ymm30, 1
	vpsubq ymm22 {k4}, ymm22, ymm30
	vpermq ymm30, ymm7, 244
	vpsubq ymm22 {k4}, ymm22, ymm30
	vmovdqa64 ymm7, ymm22
	lea rdx, QWORD PTR [rdi+2240]
	call {vg_p384_mulrm_ifma}
	mov eax, 7
	kmovw k6, eax
	mov eax, 13
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 8
27:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2240]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2496]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3008]
	vmovdqu64 ymm19, YMMWORD PTR [r11+896]
	vmovdqu64 ymm20, YMMWORD PTR [r11+640]
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, ymm17
	vpaddq ymm21 {k6}, ymm21, ymm20
	vpaddq ymm21 {k4}, ymm21, QWORD PTR [r11+3016]{1to4}
	vpermq ymm30, ymm16, 164
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k5}, ymm21, ymm30
	vpsubq ymm21 {k2}, ymm21, QWORD PTR [r11+2512]{1to4}
	vpermq ymm30, ymm17, 229
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21 {k2}, ymm21, ymm30
	vpermq ymm30, ymm16, 224
	vpsllq ymm30, ymm30, 1
	vpsubq ymm21 {k3}, ymm21, ymm30
	vpsllq ymm30, ymm16, 1
	vpsubq ymm21 {k3}, ymm21, ymm30
	vpsubq ymm21 {k4}, ymm21, ymm18
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k7}, ymm22, ymm19
	vpermq ymm30, ymm16, 236
	vpsllq ymm30, ymm30, 1
	vpaddq ymm22 {k3}, ymm22, ymm30
	vmovdqu64 YMMWORD PTR [r11+3776], ymm21
	vmovdqu64 YMMWORD PTR [r11+896], ymm22
	add r11, 32
	sub rcx, 1
	jne 27b
	ret
	.p2align 6
