// The functions of `src/internal/vg_p384_mul_base_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_base_ifma:
	mov QWORD PTR [rdi+640], rbx
	mov QWORD PTR [rdi+656], r12
	mov QWORD PTR [rdi+664], r13
	mov QWORD PTR [rdi+672], r14
	mov QWORD PTR [rdi+680], r15
	movq rsi, xmm10
	mov r9d, 928
	mov r8d, 1552
	call {vg_p384_copy}
	mov r9d, 976
	mov r8d, 1600
	call {vg_p384_copy}
	mov r9d, 1024
	mov r8d, 1648
	call {vg_p384_copy}
	mov r9d, 688
	mov r8d, 2176
	call {vg_p384_copy}
	movabs rax, -8536024116973704378
	mov QWORD PTR [rdi+736], rax
	movabs rax, 6049171194801269826
	mov QWORD PTR [rdi+744], rax
	movabs rax, 2039665808462080272
	mov QWORD PTR [rdi+752], rax
	xor eax, eax
	mov QWORD PTR [rdi+760], rax
	mov QWORD PTR [rdi+768], rax
	mov QWORD PTR [rdi+776], rax
	mov QWORD PTR [rdi+784], rax
	mov r8, QWORD PTR [rdi+736]
	add r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+736], r8
	mov r8, QWORD PTR [rdi+744]
	adc r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+744], r8
	mov r8, QWORD PTR [rdi+752]
	adc r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+752], r8
	mov r8, QWORD PTR [rdi+760]
	adc r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+760], r8
	mov r8, QWORD PTR [rdi+768]
	adc r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+768], r8
	mov r8, QWORD PTR [rdi+776]
	adc r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+776], r8
	mov r8, QWORD PTR [rdi+784]
	adc r8, 0
	mov QWORD PTR [rdi+784], r8
	lea r10, {VG_P384_COMB_IFMA}
	lea r9, {VG_P384_HCOMB64}
	mov eax, 17
	kmovw k1, eax
	mov eax, 34
	kmovw k2, eax
	mov eax, 68
	kmovw k3, eax
	mov eax, 136
	kmovw k4, eax
	mov eax, 51
	kmovw k5, eax
	mov eax, 204
	kmovw k6, eax
	lea rbx, QWORD PTR [rdi+736]
	lea rdx, QWORD PTR [r9]
	call {vg_p384_sel_x8_ifma}
	lea r8, QWORD PTR [rdi+1088]
	call {vg_p384_store8_ifma}
	lea rbx, QWORD PTR [rdi+739]
	lea rdx, QWORD PTR [r9+3072]
	call {vg_p384_sel_x8_ifma}
	lea r8, QWORD PTR [rdi+1088]
	lea rcx, QWORD PTR [rdi+1600]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+742]
	lea rdx, QWORD PTR [r9+6144]
	call {vg_p384_sel_x8_ifma}
	lea r8, QWORD PTR [rdi+2112]
	call {vg_p384_store8_ifma}
	lea rbx, QWORD PTR [rdi+745]
	lea rdx, QWORD PTR [r9+9216]
	call {vg_p384_sel_x8_ifma}
	lea r8, QWORD PTR [rdi+2112]
	lea rcx, QWORD PTR [rdi+2624]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+748]
	lea rdx, QWORD PTR [r9+12288]
	call {vg_p384_sel_x8_ifma}
	lea r8, QWORD PTR [rdi+3136]
	call {vg_p384_store8_ifma}
	lea rbx, QWORD PTR [rdi+751]
	lea rdx, QWORD PTR [r9+15360]
	call {vg_p384_sel_x8_ifma}
	lea r8, QWORD PTR [rdi+3136]
	lea rcx, QWORD PTR [rdi+3648]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+754]
	lea rdx, QWORD PTR [r9+18432]
	call {vg_p384_sel_x8_ifma}
	lea r8, QWORD PTR [rdi+4160]
	call {vg_p384_store8_ifma}
	lea rbx, QWORD PTR [rdi+757]
	lea rdx, QWORD PTR [r9+21504]
	call {vg_p384_sel_x8_ifma}
	lea r8, QWORD PTR [rdi+4160]
	lea rcx, QWORD PTR [rdi+4672]
	call {vg_p384_pair8_ifma}
	lea r8, QWORD PTR [rdi+2112]
	lea rcx, QWORD PTR [rdi+1088]
	lea rdx, QWORD PTR [rdi+5184]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+3136]
	lea rcx, QWORD PTR [rdi+5184]
	lea rdx, QWORD PTR [rdi+5696]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+4160]
	lea rcx, QWORD PTR [rdi+5184]
	lea rdx, QWORD PTR [rdi+5184]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+3136]
	lea rcx, QWORD PTR [rdi+4160]
	lea rdx, QWORD PTR [rdi+3136]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+5696]
	lea rcx, QWORD PTR [rdi+4160]
	lea rdx, QWORD PTR [rdi+4160]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+3136]
	lea rcx, QWORD PTR [rdi+1088]
	lea rdx, QWORD PTR [rdi+1088]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+3136]
	lea rcx, QWORD PTR [rdi+2112]
	lea rdx, QWORD PTR [rdi+3136]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+4160]
	lea rdx, QWORD PTR [rdi+2112]
	call {vg_p384_sqr8_slot_ifma}
	lea r8, QWORD PTR [rdi+1600]
	lea rcx, QWORD PTR [rdi+2112]
	lea rdx, QWORD PTR [rdi+1600]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+2624]
	lea rcx, QWORD PTR [rdi+2112]
	lea rdx, QWORD PTR [rdi+2624]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+3648]
	lea rcx, QWORD PTR [rdi+2112]
	lea rdx, QWORD PTR [rdi+3648]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+4672]
	lea rcx, QWORD PTR [rdi+2112]
	lea rdx, QWORD PTR [rdi+4672]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+2112]
	lea rcx, QWORD PTR [rdi+4160]
	lea rdx, QWORD PTR [rdi+2112]
	call {vg_p384_mul8_slot_ifma}
	lea rbx, QWORD PTR [rdi+754]
	lea rdx, QWORD PTR [r9+18432]
	call {vg_p384_sel_y8_ifma}
	lea r8, QWORD PTR [rdi+6208]
	call {vg_p384_store8_ifma}
	lea rbx, QWORD PTR [rdi+757]
	lea rdx, QWORD PTR [r9+21504]
	call {vg_p384_sel_y8_ifma}
	lea r8, QWORD PTR [rdi+6208]
	lea rcx, QWORD PTR [rdi+5696]
	call {vg_p384_rise8_ifma}
	lea r8, QWORD PTR [rdi+5696]
	lea rcx, QWORD PTR [rdi+4672]
	lea rdx, QWORD PTR [rdi+6208]
	lea rbx, QWORD PTR [rdi+2112]
	call {vg_p384_chord8_ifma}
	lea rbx, QWORD PTR [rdi+748]
	lea rdx, QWORD PTR [r9+12288]
	call {vg_p384_sel_y8_ifma}
	lea r8, QWORD PTR [rdi+5696]
	call {vg_p384_store8_ifma}
	lea rbx, QWORD PTR [rdi+751]
	lea rdx, QWORD PTR [r9+15360]
	call {vg_p384_sel_y8_ifma}
	lea r8, QWORD PTR [rdi+5696]
	lea rcx, QWORD PTR [rdi+5184]
	call {vg_p384_rise8_ifma}
	lea r8, QWORD PTR [rdi+5184]
	lea rcx, QWORD PTR [rdi+3648]
	lea rdx, QWORD PTR [rdi+5696]
	lea rbx, QWORD PTR [rdi+2112]
	call {vg_p384_chord8_ifma}
	lea rbx, QWORD PTR [rdi+742]
	lea rdx, QWORD PTR [r9+6144]
	call {vg_p384_sel_y8_ifma}
	lea r8, QWORD PTR [rdi+5184]
	call {vg_p384_store8_ifma}
	lea rbx, QWORD PTR [rdi+745]
	lea rdx, QWORD PTR [r9+9216]
	call {vg_p384_sel_y8_ifma}
	lea r8, QWORD PTR [rdi+5184]
	lea rcx, QWORD PTR [rdi+1088]
	call {vg_p384_rise8_ifma}
	lea r8, QWORD PTR [rdi+1088]
	lea rcx, QWORD PTR [rdi+2624]
	lea rdx, QWORD PTR [rdi+5184]
	lea rbx, QWORD PTR [rdi+2112]
	call {vg_p384_chord8_ifma}
	lea rbx, QWORD PTR [rdi+736]
	lea rdx, QWORD PTR [r9]
	call {vg_p384_sel_y8_ifma}
	lea r8, QWORD PTR [rdi+1088]
	call {vg_p384_store8_ifma}
	lea rbx, QWORD PTR [rdi+739]
	lea rdx, QWORD PTR [r9+3072]
	call {vg_p384_sel_y8_ifma}
	lea r8, QWORD PTR [rdi+1088]
	lea rcx, QWORD PTR [rdi+3136]
	call {vg_p384_rise8_ifma}
	lea r8, QWORD PTR [rdi+3136]
	lea rcx, QWORD PTR [rdi+1600]
	lea rdx, QWORD PTR [rdi+1088]
	lea rbx, QWORD PTR [rdi+2112]
	call {vg_p384_chord8_ifma}
	mov eax, 64
20:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+1536]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+2560]
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0, zmm0, zmm31
	vpaddq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2560], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+1536], zmm1
	sub rax, 8
	jne 20b
	mov eax, 64
21:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+3584]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+4608]
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0, zmm0, zmm31
	vpaddq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+4608], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3584], zmm1
	sub rax, 8
	jne 21b
	mov eax, 64
22:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+1024]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+5120]
	vmovdqa64 zmm0, zmm31
	vpaddq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5120], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+1024], zmm1
	sub rax, 8
	jne 22b
	mov eax, 64
23:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+5632]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+6144]
	vmovdqa64 zmm0, zmm31
	vpaddq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6144], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5632], zmm1
	sub rax, 8
	jne 23b
	lea r8, QWORD PTR [rdi+3648]
	lea rcx, QWORD PTR [rdi+1600]
	lea rdx, QWORD PTR [rdi+2112]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+1088]
	lea rcx, QWORD PTR [rdi+3648]
	lea rdx, QWORD PTR [rdi+3648]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+5696]
	lea rcx, QWORD PTR [rdi+1600]
	lea rdx, QWORD PTR [rdi+1600]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
24:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2048]
	vpsllq zmm30, zmm31, 1
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5632], zmm0
	sub rax, 8
	jne 24b
	lea r8, QWORD PTR [rdi+4160]
	lea rcx, QWORD PTR [rdi+5696]
	lea rdx, QWORD PTR [rdi+4160]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+5696]
	lea rdx, QWORD PTR [rdi+5696]
	call {vg_p384_sqr8_slot_ifma}
	lea r8, QWORD PTR [rdi+2624]
	lea rcx, QWORD PTR [rdi+5696]
	lea rdx, QWORD PTR [rdi+2624]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+4672]
	lea rcx, QWORD PTR [rdi+5696]
	lea rdx, QWORD PTR [rdi+4672]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+5696]
	lea rcx, QWORD PTR [rdi+2112]
	lea rdx, QWORD PTR [rdi+2112]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+3648]
	lea rcx, QWORD PTR [rdi+2624]
	lea rdx, QWORD PTR [rdi+5184]
	lea rbx, QWORD PTR [rdi+2112]
	call {vg_p384_chord8_ifma}
	lea r8, QWORD PTR [rdi+1600]
	lea rcx, QWORD PTR [rdi+4672]
	lea rdx, QWORD PTR [rdi+6208]
	lea rbx, QWORD PTR [rdi+2112]
	call {vg_p384_chord8_ifma}
	mov eax, 64
25:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2560]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+4608]
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0, zmm0, zmm31
	vpaddq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+4608], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2560], zmm1
	sub rax, 8
	jne 25b
	mov eax, 64
26:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+5120]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+6144]
	vmovdqa64 zmm0, zmm31
	vpaddq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6144], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5120], zmm1
	sub rax, 8
	jne 26b
	lea r8, QWORD PTR [rdi+2624]
	lea rcx, QWORD PTR [rdi+4160]
	lea rdx, QWORD PTR [rdi+4160]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
27:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+4096]
	vpermq zmm30, zmm31, 177
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2048], zmm0
	sub rax, 8
	jne 27b
	lea r8, QWORD PTR [rdi+4160]
	lea rcx, QWORD PTR [rdi+2112]
	lea rdx, QWORD PTR [rdi+1600]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
28:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+1536]
	vpermq zmm30, zmm31, 78
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3584], zmm0
	sub rax, 8
	jne 28b
	lea r8, QWORD PTR [rdi+1600]
	lea rcx, QWORD PTR [rdi+3648]
	lea rdx, QWORD PTR [rdi+1600]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+2112]
	lea rcx, QWORD PTR [rdi+3648]
	lea rdx, QWORD PTR [rdi+2112]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+1600]
	lea rdx, QWORD PTR [rdi+1600]
	call {vg_p384_swap8_ifma}
	lea r8, QWORD PTR [rdi+2112]
	lea rcx, QWORD PTR [rdi+1600]
	lea rdx, QWORD PTR [rdi+1600]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+4160]
	lea rcx, QWORD PTR [rdi+1600]
	lea rdx, QWORD PTR [rdi+4160]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+2624]
	lea rcx, QWORD PTR [rdi+1600]
	lea rdx, QWORD PTR [rdi+2624]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+5184]
	lea rcx, QWORD PTR [rdi+1600]
	lea rdx, QWORD PTR [rdi+1600]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
29:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2560]
	vpsllq zmm30, zmm31, 1
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5120], zmm0
	sub rax, 8
	jne 29b
	lea r8, QWORD PTR [rdi+5184]
	lea rdx, QWORD PTR [rdi+5184]
	call {vg_p384_sqr8_slot_ifma}
	lea r8, QWORD PTR [rdi+4672]
	lea rcx, QWORD PTR [rdi+5184]
	lea rdx, QWORD PTR [rdi+4672]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+5184]
	lea rcx, QWORD PTR [rdi+2624]
	lea rdx, QWORD PTR [rdi+2624]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+1600]
	lea rcx, QWORD PTR [rdi+4672]
	lea rdx, QWORD PTR [rdi+6208]
	lea rbx, QWORD PTR [rdi+2624]
	call {vg_p384_chord8_ifma}
	lea r8, QWORD PTR [rdi+4672]
	lea rdx, QWORD PTR [rdi+2624]
	call {vg_p384_swap8_ifma}
	lea r8, QWORD PTR [rdi+6208]
	lea rdx, QWORD PTR [rdi+1600]
	call {vg_p384_swap8_ifma}
	mov eax, 64
210:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2560]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+1536]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+4608]
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+rax*8+6144]
	vpermq zmm27, zmm31, 237
	vpermq zmm26, zmm30, 212
	vpermq zmm25, zmm29, 237
	vpermq zmm24, zmm28, 212
	vpermq zmm23, zmm29, 141
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0 {k5}, zmm0, zmm27
	vpaddq zmm0 {k6}, zmm0, zmm26
	vpsubq zmm0 {k5}, zmm0, zmm25
	vpsubq zmm0 {k6}, zmm0, zmm24
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2560], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1, zmm1, zmm23
	vpaddq zmm1 {k5}, zmm1, zmm27
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5120], zmm1
	sub rax, 8
	jne 210b
	mov eax, 64
211:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2560]
	vpermq zmm30, zmm31, 56
	vpermq zmm29, zmm31, 5
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2560], zmm0
	vmovdqa64 zmm1, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2048], zmm1
	sub rax, 8
	jne 211b
	lea r8, QWORD PTR [rdi+2624]
	lea rcx, QWORD PTR [rdi+2112]
	lea rdx, QWORD PTR [rdi+2112]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
212:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2048]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+4096]
	vpermq zmm29, zmm30, 36
	vpermq zmm28, zmm31, 36
	vpsllq zmm27, zmm31, 1
	vpsllq zmm26, zmm28, 1
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm31
	vpaddq zmm0 {k1}, zmm2, zmm27
	vpaddq zmm0 {k4}, zmm2, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+4096], zmm0
	vmovdqa64 zmm1, zmm26
	vpaddq zmm1 {k2}, zmm2, zmm31
	vpaddq zmm1 {k3}, zmm2, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2560], zmm1
	sub rax, 8
	jne 212b
	lea r8, QWORD PTR [rdi+4160]
	lea rcx, QWORD PTR [rdi+2624]
	lea rdx, QWORD PTR [rdi+2624]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
213:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2560]
	vpermq zmm30, zmm31, 0
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+4608], zmm0
	sub rax, 8
	jne 213b
	lea r8, QWORD PTR [rdi+5184]
	lea rcx, QWORD PTR [rdi+4672]
	lea rdx, QWORD PTR [rdi+4672]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
214:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2048]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+2560]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+4608]
	vpermq zmm28, zmm31, 36
	vpermq zmm27, zmm30, 36
	vpermq zmm26, zmm29, 208
	vpsllq zmm25, zmm30, 1
	vpsllq zmm24, zmm26, 1
	vpaddq zmm24, zmm24, zmm26
	vmovdqa64 zmm0, zmm28
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2048], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1 {k1}, zmm1, zmm27
	vpaddq zmm1 {k4}, zmm1, zmm27
	vpaddq zmm1 {k2}, zmm1, zmm25
	vpaddq zmm1 {k3}, zmm1, zmm25
	vpsubq zmm1 {k2}, zmm1, zmm24
	vpsubq zmm1 {k3}, zmm1, zmm24
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5120], zmm1
	sub rax, 8
	jne 214b
	lea r8, QWORD PTR [rdi+2112]
	lea rcx, QWORD PTR [rdi+5184]
	lea rdx, QWORD PTR [rdi+5184]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
215:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+6144]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+1536]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+5120]
	vpermq zmm28, zmm31, 141
	vpermq zmm27, zmm30, 237
	vpermq zmm26, zmm29, 224
	vpermq zmm25, zmm29, 4
	vpsllq zmm24, zmm25, 1
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm28
	vpaddq zmm0 {k5}, zmm0, zmm27
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+1536], zmm0
	vmovdqa64 zmm1, zmm26
	vpaddq zmm1 {k6}, zmm2, zmm24
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6144], zmm1
	sub rax, 8
	jne 215b
	lea r8, QWORD PTR [rdi+1600]
	lea rcx, QWORD PTR [rdi+6208]
	lea rdx, QWORD PTR [rdi+6208]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
216:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+4608]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+2560]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+6144]
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+rax*8+5120]
	vpermq zmm27, zmm31, 238
	vpermq zmm26, zmm30, 233
	vpermq zmm25, zmm28, 148
	vpermq zmm24, zmm29, 68
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0 {k5}, zmm0, zmm27
	vpaddq zmm0 {k5}, zmm0, zmm31
	vpsubq zmm0 {k5}, zmm0, zmm26
	vpsubq zmm0 {k6}, zmm0, zmm29
	vpsubq zmm0 {k6}, zmm0, zmm25
	vpsubq zmm0 {k6}, zmm0, zmm24
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6144], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1 {k5}, zmm1, zmm27
	vpaddq zmm1 {k5}, zmm1, zmm26
	vpaddq zmm1 {k6}, zmm1, zmm25
	vpaddq zmm1 {k6}, zmm1, zmm24
	vpsubq zmm1 {k5}, zmm1, zmm31
	vpsubq zmm1 {k6}, zmm1, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5120], zmm1
	sub rax, 8
	jne 216b
	mov eax, 64
217:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+6144]
	vpermq zmm30, zmm31, 56
	vpermq zmm29, zmm31, 5
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6144], zmm0
	vmovdqa64 zmm1, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+4608], zmm1
	sub rax, 8
	jne 217b
	lea r8, QWORD PTR [rdi+6208]
	lea rcx, QWORD PTR [rdi+4672]
	lea rdx, QWORD PTR [rdi+4672]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+4672]
	lea rdx, QWORD PTR [rdi+6208]
	call {vg_p384_swap8_ifma}
	mov eax, 64
218:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+6144]
	vpermq zmm30, zmm31, 0
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6144], zmm0
	sub rax, 8
	jne 218b
	lea r8, QWORD PTR [rdi+4672]
	lea rcx, QWORD PTR [rdi+6208]
	lea rdx, QWORD PTR [rdi+6208]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
219:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+6144]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+2560]
	vpermq zmm29, zmm31, 36
	vpsllq zmm28, zmm31, 1
	vpsllq zmm27, zmm29, 1
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm31
	vpaddq zmm0 {k1}, zmm2, zmm28
	vpaddq zmm0 {k4}, zmm2, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2560], zmm0
	vmovdqa64 zmm1, zmm27
	vpaddq zmm1 {k2}, zmm2, zmm31
	vpaddq zmm1 {k3}, zmm2, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+4608], zmm1
	sub rax, 8
	jne 219b
	lea r8, QWORD PTR [rdi+2624]
	lea rcx, QWORD PTR [rdi+4672]
	lea rdx, QWORD PTR [rdi+4672]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
220:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+5120]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+6144]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+4608]
	vpermq zmm28, zmm30, 4
	vpermq zmm27, zmm29, 0
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm31
	vpaddq zmm0 {k6}, zmm2, zmm28
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2560], zmm0
	vmovdqa64 zmm1, zmm27
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+1536], zmm1
	sub rax, 8
	jne 220b
	lea r8, QWORD PTR [rdi+2624]
	lea rcx, QWORD PTR [rdi+1600]
	lea rdx, QWORD PTR [rdi+1600]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
221:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+5120]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+6144]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+1536]
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+rax*8+4608]
	vpermq zmm27, zmm31, 238
	vpermq zmm26, zmm30, 148
	vpermq zmm25, zmm29, 234
	vpermq zmm24, zmm28, 148
	vpermq zmm23, zmm29, 68
	vpsllq zmm22, zmm24, 1
	vpsllq zmm21, zmm23, 1
	vpaddq zmm21, zmm21, zmm23
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm27
	vpaddq zmm0 {k6}, zmm2, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6144], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1 {k5}, zmm1, zmm25
	vpaddq zmm1 {k6}, zmm1, zmm22
	vpsubq zmm1 {k6}, zmm1, zmm21
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5120], zmm1
	sub rax, 8
	jne 221b
	lea r8, QWORD PTR [rdi+6208]
	lea rcx, QWORD PTR [rdi+5184]
	lea rdx, QWORD PTR [rdi+5184]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
222:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+4608]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+5120]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+1536]
	vpermq zmm28, zmm31, 233
	vpermq zmm27, zmm30, 68
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm28
	vpaddq zmm0 {k6}, zmm2, zmm27
	vpaddq zmm0 {k6}, zmm0, zmm30
	vpsubq zmm0 {k5}, zmm0, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5120], zmm0
	sub rax, 8
	jne 222b
	lea r8, QWORD PTR [rdi+5184]
	lea rdx, QWORD PTR [rdi+1600]
	call {vg_p384_swap8_ifma}
	mov eax, 64
223:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+5120]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+1536]
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0, zmm0, zmm31
	vpaddq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+1536], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5120], zmm1
	sub rax, 8
	jne 223b
	mov eax, 64
224:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+5120]
	vpermq zmm30, zmm31, 56
	vpermq zmm29, zmm31, 5
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5120], zmm0
	vmovdqa64 zmm1, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6144], zmm1
	sub rax, 8
	jne 224b
	lea r8, QWORD PTR [rdi+5184]
	lea rcx, QWORD PTR [rdi+6208]
	lea rdx, QWORD PTR [rdi+6208]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
225:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+6144]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+4608]
	vpermq zmm29, zmm31, 36
	vpsllq zmm28, zmm31, 1
	vpsllq zmm27, zmm29, 1
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm31
	vpaddq zmm0 {k1}, zmm2, zmm28
	vpaddq zmm0 {k4}, zmm2, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+4608], zmm0
	vmovdqa64 zmm1, zmm27
	vpaddq zmm1 {k2}, zmm2, zmm31
	vpaddq zmm1 {k3}, zmm2, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5120], zmm1
	sub rax, 8
	jne 225b
	lea r8, QWORD PTR [rdi+4672]
	lea rcx, QWORD PTR [rdi+5184]
	lea rdx, QWORD PTR [rdi+5184]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
226:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+1536]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+6144]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+5120]
	vpermq zmm28, zmm30, 196
	vpermq zmm27, zmm29, 192
	vpsllq zmm26, zmm29, 1
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm31
	vpaddq zmm0 {k3}, zmm2, zmm28
	vpaddq zmm0 {k4}, zmm2, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+4608], zmm0
	vmovdqa64 zmm1, zmm27
	vpaddq zmm1 {k4}, zmm2, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2560], zmm1
	sub rax, 8
	jne 226b
	lea r8, QWORD PTR [rdi+4672]
	lea rcx, QWORD PTR [rdi+2624]
	lea rdx, QWORD PTR [rdi+2624]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
227:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+1536]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+6144]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+2560]
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+rax*8+5120]
	vpermq zmm27, zmm31, 238
	vpermq zmm26, zmm30, 148
	vpermq zmm25, zmm29, 234
	vpermq zmm24, zmm28, 148
	vpermq zmm23, zmm29, 68
	vpsllq zmm22, zmm24, 1
	vpsllq zmm21, zmm23, 1
	vpaddq zmm21, zmm21, zmm23
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm27
	vpaddq zmm0 {k6}, zmm2, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6144], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1 {k5}, zmm1, zmm25
	vpaddq zmm1 {k6}, zmm1, zmm22
	vpsubq zmm1 {k6}, zmm1, zmm21
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+1536], zmm1
	sub rax, 8
	jne 227b
	lea r8, QWORD PTR [rdi+6208]
	lea rcx, QWORD PTR [rdi+1600]
	lea rdx, QWORD PTR [rdi+1600]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
228:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+5120]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+1536]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+2560]
	vpermq zmm28, zmm31, 233
	vpermq zmm27, zmm30, 68
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm28
	vpaddq zmm0 {k6}, zmm2, zmm27
	vpaddq zmm0 {k6}, zmm0, zmm30
	vpsubq zmm0 {k5}, zmm0, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+1536], zmm0
	sub rax, 8
	jne 228b
	mov eax, 64
229:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+1536]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+2560]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+5120]
	vpermq zmm28, zmm31, 109
	vpermq zmm27, zmm30, 244
	vpermq zmm26, zmm30, 231
	vpermq zmm25, zmm29, 244
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0 {k4}, zmm0, zmm28
	vpaddq zmm0 {k5}, zmm0, zmm28
	vpaddq zmm0 {k3}, zmm0, zmm27
	vpsubq zmm0 {k1}, zmm0, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5120], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1 {k4}, zmm1, zmm28
	vpaddq zmm1 {k5}, zmm1, zmm28
	vpaddq zmm1 {k1}, zmm1, zmm26
	vpaddq zmm1 {k4}, zmm1, zmm26
	vpaddq zmm1 {k3}, zmm1, zmm25
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6144], zmm1
	sub rax, 8
	jne 229b
	lea r8, QWORD PTR [rdi+5184]
	lea rcx, QWORD PTR [rdi+6208]
	lea rdx, QWORD PTR [rdi+6208]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
230:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+1536]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+6144]
	vpermq zmm29, zmm31, 52
	vpermq zmm28, zmm30, 84
	vpsllq zmm27, zmm30, 1
	vpaddq zmm27, zmm27, zmm30
	vpxorq zmm2, zmm2, zmm2
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0 {k6}, zmm0, zmm29
	vpaddq zmm0 {k1}, zmm0, zmm27
	vpsubq zmm0 {k2}, zmm0, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5120], zmm0
	vmovdqa64 zmm1, zmm28
	vpaddq zmm1 {k1}, zmm2, zmm27
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+4608], zmm1
	sub rax, 8
	jne 230b
	lea r8, QWORD PTR [rdi+5184]
	lea rcx, QWORD PTR [rdi+4672]
	lea rdx, QWORD PTR [rdi+4672]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
231:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+6144]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+4608]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+1536]
	vpermq zmm28, zmm30, 212
	vpermq zmm27, zmm30, 196
	vpermq zmm26, zmm30, 164
	vpermq zmm25, zmm30, 244
	vpermq zmm24, zmm30, 229
	vpermq zmm23, zmm29, 164
	vpsllq zmm22, zmm31, 1
	vpaddq zmm22, zmm22, zmm31
	vpsllq zmm21, zmm28, 1
	vpsllq zmm20, zmm24, 1
	vpaddq zmm20, zmm20, zmm24
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0 {k1}, zmm0, zmm22
	vpaddq zmm0 {k2}, zmm0, zmm31
	vpaddq zmm0 {k3}, zmm0, zmm21
	vpaddq zmm0 {k3}, zmm0, zmm27
	vpaddq zmm0 {k4}, zmm0, zmm26
	vpsubq zmm0 {k3}, zmm0, zmm25
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5120], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1 {k1}, zmm1, zmm20
	vpaddq zmm1 {k1}, zmm1, zmm30
	vpaddq zmm1 {k2}, zmm1, zmm31
	vpaddq zmm1 {k3}, zmm1, zmm21
	vpaddq zmm1 {k3}, zmm1, zmm27
	vpaddq zmm1 {k4}, zmm1, zmm23
	vpsubq zmm1 {k3}, zmm1, zmm25
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2048], zmm1
	sub rax, 8
	jne 231b
	lea r8, QWORD PTR [rdi+5184]
	lea rcx, QWORD PTR [rdi+2112]
	lea rdx, QWORD PTR [rdi+2112]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
232:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2048]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+4608]
	vpermq zmm29, zmm31, 224
	vpermq zmm28, zmm31, 229
	vpermq zmm27, zmm30, 84
	vpermq zmm26, zmm30, 4
	vpermq zmm25, zmm31, 236
	vpermq zmm24, zmm30, 244
	vpsllq zmm23, zmm29, 1
	vpsllq zmm22, zmm27, 1
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm23
	vpaddq zmm0, zmm0, zmm28
	vpaddq zmm0 {k6}, zmm2, zmm22
	vpaddq zmm0 {k6}, zmm0, zmm26
	vpaddq zmm0 {k2}, zmm0, zmm25
	vpsubq zmm0 {k3}, zmm0, zmm24
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5120], zmm0
	sub rax, 8
	jne 232b
	mov eax, 64
233:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+5120]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+6144]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+4608]
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+rax*8+2560]
	vmovdqu64 zmm27, ZMMWORD PTR [rdi+rax*8+2048]
	vpermq zmm26, zmm31, 229
	vpermq zmm25, zmm28, 236
	vpermq zmm24, zmm31, 196
	vpermq zmm23, zmm27, 164
	vpsllq zmm22, zmm31, 1
	vpsllq zmm21, zmm24, 1
	vpsllq zmm20, zmm23, 2
	vpxorq zmm2, zmm2, zmm2
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0 {k1}, zmm0, zmm26
	vpaddq zmm0 {k3}, zmm0, zmm26
	vpaddq zmm0 {k2}, zmm0, zmm30
	vpaddq zmm0 {k4}, zmm0, zmm22
	vpaddq zmm0 {k4}, zmm0, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+4096], zmm0
	vmovdqa64 zmm1, zmm26
	vpaddq zmm1 {k2}, zmm2, zmm25
	vpaddq zmm1 {k3}, zmm2, zmm21
	vpaddq zmm1 {k4}, zmm2, zmm20
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3584], zmm1
	sub rax, 8
	jne 233b
	lea r8, QWORD PTR [rdi+4160]
	lea rcx, QWORD PTR [rdi+3648]
	lea rdx, QWORD PTR [rdi+3648]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
234:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+3584]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+5120]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+4608]
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+rax*8+2048]
	vpermq zmm27, zmm31, 128
	vpermq zmm26, zmm31, 255
	vpermq zmm25, zmm30, 229
	vpermq zmm24, zmm31, 224
	vpermq zmm23, zmm28, 164
	vpermq zmm22, zmm31, 236
	vpsllq zmm21, zmm23, 2
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0, zmm0, zmm27
	vpsubq zmm0 {k3}, zmm0, zmm26
	vpsubq zmm0 {k5}, zmm0, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2560], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1 {k1}, zmm1, zmm25
	vpaddq zmm1 {k2}, zmm1, zmm24
	vpaddq zmm1 {k3}, zmm1, zmm29
	vpaddq zmm1 {k4}, zmm1, zmm21
	vpsubq zmm1 {k2}, zmm1, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+4096], zmm1
	sub rax, 8
	jne 234b
	lea r8, QWORD PTR [rdi+2624]
	lea rcx, QWORD PTR [rdi+4160]
	lea rdx, QWORD PTR [rdi+4160]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
235:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+5120]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+4608]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+4096]
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+rax*8+3584]
	vpermq zmm27, zmm30, 236
	vpermq zmm26, zmm28, 100
	vpermq zmm25, zmm29, 84
	vpermq zmm24, zmm29, 231
	vpsllq zmm23, zmm31, 1
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm23
	vpaddq zmm0 {k2}, zmm2, zmm27
	vpaddq zmm0 {k3}, zmm2, zmm29
	vpaddq zmm0 {k4}, zmm2, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2048], zmm0
	vmovdqa64 zmm1, zmm25
	vpaddq zmm1 {k1}, zmm1, zmm24
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2560], zmm1
	sub rax, 8
	jne 235b
	lea r8, QWORD PTR [rdi+2112]
	lea rcx, QWORD PTR [rdi+2624]
	lea rdx, QWORD PTR [rdi+2624]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
236:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2560]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+3584]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+4096]
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+rax*8+1536]
	vmovdqu64 zmm27, ZMMWORD PTR [rdi+rax*8+6144]
	vpermq zmm26, zmm31, 164
	vpermq zmm25, zmm30, 232
	vpermq zmm24, zmm29, 229
	vpermq zmm23, zmm29, 224
	vpermq zmm22, zmm29, 239
	vpermq zmm21, zmm27, 164
	vpsllq zmm20, zmm23, 1
	vpxorq zmm2, zmm2, zmm2
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0 {k1}, zmm0, zmm26
	vpaddq zmm0 {k6}, zmm0, zmm26
	vpaddq zmm0 {k2}, zmm0, zmm25
	vpsubq zmm0 {k1}, zmm0, zmm24
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5120], zmm0
	vmovdqa64 zmm1, zmm20
	vpaddq zmm1, zmm1, zmm22
	vpaddq zmm1 {k3}, zmm2, zmm28
	vpaddq zmm1 {k4}, zmm2, zmm21
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+4608], zmm1
	sub rax, 8
	jne 236b
	lea r8, QWORD PTR [rdi+5184]
	lea rcx, QWORD PTR [rdi+4672]
	lea rdx, QWORD PTR [rdi+4672]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
237:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2560]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+4608]
	vpermq zmm29, zmm31, 245
	vpermq zmm28, zmm30, 225
	vpermq zmm27, zmm30, 232
	vpermq zmm26, zmm30, 247
	vpermq zmm25, zmm31, 236
	vpsllq zmm24, zmm26, 2
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm29
	vpaddq zmm0 {k1}, zmm0, zmm28
	vpaddq zmm0 {k2}, zmm2, zmm28
	vpaddq zmm0 {k2}, zmm0, zmm27
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+1536], zmm0
	vmovdqa64 zmm1, zmm24
	vpaddq zmm1 {k2}, zmm2, zmm25
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+4096], zmm1
	sub rax, 8
	jne 237b
	lea r8, QWORD PTR [rdi+1600]
	lea rcx, QWORD PTR [rdi+4160]
	lea rdx, QWORD PTR [rdi+4160]
	call {vg_p384_mul8_slot_ifma}
	vmovdqu64 ymm0, YMMWORD PTR [rdi+4160]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+4224]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+4288]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+4352]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+4416]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+4480]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+4544]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+4608]
	movabs rax, 4611756387171549184
	mov QWORD PTR [rdi+3296], rax
	mov QWORD PTR [rdi+3304], rax
	mov QWORD PTR [rdi+3312], rax
	mov QWORD PTR [rdi+3320], rax
	movabs rax, 4611686018427371520
	mov QWORD PTR [rdi+3328], rax
	mov QWORD PTR [rdi+3336], rax
	mov QWORD PTR [rdi+3344], rax
	mov QWORD PTR [rdi+3352], rax
	movabs rax, 4611615649683177472
	mov QWORD PTR [rdi+3360], rax
	mov QWORD PTR [rdi+3368], rax
	mov QWORD PTR [rdi+3376], rax
	mov QWORD PTR [rdi+3384], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+3392], rax
	mov QWORD PTR [rdi+3400], rax
	mov QWORD PTR [rdi+3408], rax
	mov QWORD PTR [rdi+3416], rax
	xor eax, eax
	mov QWORD PTR [rdi+3424], rax
	mov QWORD PTR [rdi+3432], rax
	mov rax, -1
	mov QWORD PTR [rdi+3440], rax
	xor eax, eax
	mov QWORD PTR [rdi+3448], rax
	mov QWORD PTR [rdi+3456], rax
	mov QWORD PTR [rdi+3464], rax
	mov rax, -1
	mov QWORD PTR [rdi+3472], rax
	mov QWORD PTR [rdi+3480], rax
	xor eax, eax
	mov QWORD PTR [rdi+3488], rax
	mov QWORD PTR [rdi+3496], rax
	movabs rax, -9187342138168278912
	mov QWORD PTR [rdi+3504], rax
	movabs rax, -9187333307715518336
	mov QWORD PTR [rdi+3512], rax
	movabs rax, -9187342138168278912
	mov QWORD PTR [rdi+3520], rax
	movabs rax, -9187333307715518336
	mov QWORD PTR [rdi+3528], rax
	lea r10, QWORD PTR [rdi+3296]
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpaddq ymm31, ymm0, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpaddq ymm30, ymm1, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10+64]
	vpaddq ymm29, ymm2, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [r10+32]
	vpaddq ymm28, ymm3, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [r10+32]
	vpaddq ymm27, ymm4, ymm27
	vmovdqu64 ymm26, YMMWORD PTR [r10+32]
	vpaddq ymm26, ymm5, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+32]
	vpaddq ymm25, ymm6, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10+32]
	vpaddq ymm24, ymm7, ymm24
	vpsrlq ymm23, ymm24, 48
	vpsllq ymm22, ymm23, 32
	vmovdqu64 ymm21, YMMWORD PTR [r10+96]
	vpandq ymm21, ymm24, ymm21
	vpsubq ymm31, ymm31, ymm22
	vpaddq ymm31, ymm31, ymm23
	vpaddq ymm29, ymm29, ymm22
	vpaddq ymm29, ymm29, ymm23
	vmovdqu64 ymm0, YMMWORD PTR [r10+96]
	vpandq ymm0, ymm31, ymm0
	vmovdqu64 ymm24, YMMWORD PTR [r10+96]
	vpandq ymm24, ymm30, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10+96]
	vpandq ymm23, ymm29, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10+96]
	vpandq ymm22, ymm28, ymm22
	vmovdqu64 ymm20, YMMWORD PTR [r10+96]
	vpandq ymm20, ymm27, ymm20
	vmovdqu64 ymm19, YMMWORD PTR [r10+96]
	vpandq ymm19, ymm26, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [r10+96]
	vpandq ymm18, ymm25, ymm18
	vpsrlq ymm31, ymm31, 48
	vpsrlq ymm30, ymm30, 48
	vpsrlq ymm29, ymm29, 48
	vpsrlq ymm28, ymm28, 48
	vpsrlq ymm27, ymm27, 48
	vpsrlq ymm26, ymm26, 48
	vpsrlq ymm25, ymm25, 48
	vpaddq ymm1, ymm24, ymm31
	vpaddq ymm2, ymm23, ymm30
	vpaddq ymm3, ymm22, ymm29
	vpaddq ymm4, ymm20, ymm28
	vpaddq ymm5, ymm19, ymm27
	vpaddq ymm6, ymm18, ymm26
	vpaddq ymm7, ymm21, ymm25
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vzeroupper
	movq xmm10, rsi
	mov rax, QWORD PTR [rdi+3040]
	mov rcx, QWORD PTR [rdi+3104]
	mov rdx, QWORD PTR [rdi+3168]
	mov r14, QWORD PTR [rdi+3232]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], rax
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], rdx
	mov QWORD PTR [rdi+776], r11
	mov r8, QWORD PTR [rdi+3008]
	mov r9, QWORD PTR [rdi+3072]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3136]
	mov r12, QWORD PTR [rdi+3200]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+736]
	adc r9, QWORD PTR [rdi+744]
	adc r10, QWORD PTR [rdi+752]
	adc r11, QWORD PTR [rdi+760]
	adc r12, QWORD PTR [rdi+768]
	adc r13, QWORD PTR [rdi+776]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], r9
	mov QWORD PTR [rdi+752], r10
	mov QWORD PTR [rdi+760], r11
	mov QWORD PTR [rdi+768], r12
	mov QWORD PTR [rdi+776], r13
	mov rax, QWORD PTR [rdi+3048]
	mov rcx, QWORD PTR [rdi+3112]
	mov rdx, QWORD PTR [rdi+3176]
	mov r14, QWORD PTR [rdi+3240]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], rax
	mov QWORD PTR [rdi+800], r9
	mov QWORD PTR [rdi+808], r10
	mov QWORD PTR [rdi+816], rdx
	mov QWORD PTR [rdi+824], r11
	mov r8, QWORD PTR [rdi+3016]
	mov r9, QWORD PTR [rdi+3080]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3144]
	mov r12, QWORD PTR [rdi+3208]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+784]
	adc r9, QWORD PTR [rdi+792]
	adc r10, QWORD PTR [rdi+800]
	adc r11, QWORD PTR [rdi+808]
	adc r12, QWORD PTR [rdi+816]
	adc r13, QWORD PTR [rdi+824]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], r9
	mov QWORD PTR [rdi+800], r10
	mov QWORD PTR [rdi+808], r11
	mov QWORD PTR [rdi+816], r12
	mov QWORD PTR [rdi+824], r13
	mov rax, QWORD PTR [rdi+3056]
	mov rcx, QWORD PTR [rdi+3120]
	mov rdx, QWORD PTR [rdi+3184]
	mov r14, QWORD PTR [rdi+3248]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], rax
	mov QWORD PTR [rdi+848], r9
	mov QWORD PTR [rdi+856], r10
	mov QWORD PTR [rdi+864], rdx
	mov QWORD PTR [rdi+872], r11
	mov r8, QWORD PTR [rdi+3024]
	mov r9, QWORD PTR [rdi+3088]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3152]
	mov r12, QWORD PTR [rdi+3216]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+832]
	adc r9, QWORD PTR [rdi+840]
	adc r10, QWORD PTR [rdi+848]
	adc r11, QWORD PTR [rdi+856]
	adc r12, QWORD PTR [rdi+864]
	adc r13, QWORD PTR [rdi+872]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	movabs rax, -8589934591
	mov QWORD PTR [rdi+880], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+888], rax
	movabs rax, -8589934592
	mov QWORD PTR [rdi+896], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+904], rax
	mov eax, 1
	mov QWORD PTR [rdi+912], rax
	xor eax, eax
	mov QWORD PTR [rdi+920], rax
	mov esi, 736
	mov edx, 736
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov esi, 784
	mov edx, 784
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov esi, 832
	mov edx, 832
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov r9d, 1552
	mov r8d, 928
	call {vg_p384_copy}
	mov r9d, 1600
	mov r8d, 976
	call {vg_p384_copy}
	mov r9d, 1648
	mov r8d, 1024
	call {vg_p384_copy}
	mov r9d, 2176
	mov r8d, 688
	call {vg_p384_copy}
	mov rbx, QWORD PTR [rdi+640]
	mov r12, QWORD PTR [rdi+656]
	mov r13, QWORD PTR [rdi+664]
	mov r14, QWORD PTR [rdi+672]
	mov r15, QWORD PTR [rdi+680]
	ret
	.p2align 6
