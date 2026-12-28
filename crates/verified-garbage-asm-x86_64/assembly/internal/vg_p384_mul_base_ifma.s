// The functions of `src/internal/vg_p384_mul_base_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_base_ifma:
	mov QWORD PTR [rdi+1456], rbx
	mov QWORD PTR [rdi+1472], r12
	mov QWORD PTR [rdi+1480], r13
	mov QWORD PTR [rdi+1488], r14
	mov QWORD PTR [rdi+1496], r15
	movq rsi, xmm10
	movabs rax, -8536024116973704378
	mov QWORD PTR [rdi+1696], rax
	movabs rax, 6049171194801269826
	mov QWORD PTR [rdi+1704], rax
	movabs rax, 2039665808462080272
	mov QWORD PTR [rdi+1712], rax
	xor eax, eax
	mov QWORD PTR [rdi+1720], rax
	mov QWORD PTR [rdi+1728], rax
	mov QWORD PTR [rdi+1736], rax
	mov QWORD PTR [rdi+1744], rax
	mov r8, QWORD PTR [rdi+1696]
	add r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+1696], r8
	mov r8, QWORD PTR [rdi+1704]
	adc r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+1704], r8
	mov r8, QWORD PTR [rdi+1712]
	adc r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+1712], r8
	mov r8, QWORD PTR [rdi+1720]
	adc r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+1720], r8
	mov r8, QWORD PTR [rdi+1728]
	adc r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+1728], r8
	mov r8, QWORD PTR [rdi+1736]
	adc r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+1736], r8
	mov r8, QWORD PTR [rdi+1744]
	adc r8, 0
	mov QWORD PTR [rdi+1744], r8
	movabs rax, 21474770420889
	mov QWORD PTR [rdi+1760], rax
	movabs rax, 15045402493565
	mov QWORD PTR [rdi+1768], rax
	movabs rax, 13086696144269
	mov QWORD PTR [rdi+1776], rax
	movabs rax, 21805481853209
	mov QWORD PTR [rdi+1784], rax
	movabs rax, 22011640283685
	mov QWORD PTR [rdi+1792], rax
	movabs rax, 30532855398847
	mov QWORD PTR [rdi+1800], rax
	movabs rax, 13198367392419
	mov QWORD PTR [rdi+1808], rax
	movabs rax, 56589733177851924
	mov QWORD PTR [rdi+1816], rax
	movabs rax, 42236030053515280
	mov QWORD PTR [rdi+1824], rax
	movabs rax, 76005884188098528
	mov QWORD PTR [rdi+1832], rax
	movabs rax, 61651957726576614
	mov QWORD PTR [rdi+1840], rax
	movabs rax, 94870330010501079
	mov QWORD PTR [rdi+1848], rax
	movabs rax, 75730104608620512
	mov QWORD PTR [rdi+1856], rax
	movabs rax, 104163402288463872
	mov QWORD PTR [rdi+1864], rax
	movabs rax, 80238102282502144
	mov QWORD PTR [rdi+1872], rax
	movabs rax, 21865611658278
	mov QWORD PTR [rdi+1880], rax
	movabs rax, 13692489367708
	mov QWORD PTR [rdi+1888], rax
	movabs rax, 13176892030050
	mov QWORD PTR [rdi+1896], rax
	movabs rax, 21947215773754
	mov QWORD PTR [rdi+1904], rax
	movabs rax, 22003050348679
	mov QWORD PTR [rdi+1912], rax
	movabs rax, 30678884286573
	mov QWORD PTR [rdi+1920], rax
	movabs rax, 13164007653551
	mov QWORD PTR [rdi+1928], rax
	movabs rax, 15212860061777930
	mov QWORD PTR [rdi+1936], rax
	movabs rax, 10991147996676104
	mov QWORD PTR [rdi+1944], rax
	movabs rax, 20556164181196784
	mov QWORD PTR [rdi+1952], rax
	movabs rax, 16334383396945907
	mov QWORD PTR [rdi+1960], rax
	movabs rax, 25627434200072172
	mov QWORD PTR [rdi+1968], rax
	movabs rax, 19997956140695536
	mov QWORD PTR [rdi+1976], rax
	movabs rax, 28165107036979200
	mov QWORD PTR [rdi+1984], rax
	movabs rax, 21128254094049280
	mov QWORD PTR [rdi+1992], rax
	movabs rax, 32567663272289
	mov QWORD PTR [rdi+2000], rax
	movabs rax, 60742648727681
	mov QWORD PTR [rdi+2008], rax
	movabs rax, 4294967296
	mov QWORD PTR [rdi+2016], rax
	mov eax, -1
	mov QWORD PTR [rdi+2024], rax
	movabs rax, -9187342138168278912
	mov QWORD PTR [rdi+2032], rax
	movabs rax, -9187333307715518336
	mov QWORD PTR [rdi+2040], rax
	movabs rax, -9187342138168278912
	mov QWORD PTR [rdi+2048], rax
	movabs rax, -9187333307715518336
	mov QWORD PTR [rdi+2056], rax
	movabs rax, 1125917086711804
	mov QWORD PTR [rdi+2064], rax
	movabs rax, 1125899906842620
	mov QWORD PTR [rdi+2072], rax
	movabs rax, 1407357703684088
	mov QWORD PTR [rdi+2080], rax
	movabs rax, 1407374883553275
	mov QWORD PTR [rdi+2088], rax
	mov QWORD PTR [rdi+2096], rax
	mov QWORD PTR [rdi+2104], rax
	mov QWORD PTR [rdi+2112], rax
	movabs rax, 1125899906842619
	mov QWORD PTR [rdi+2120], rax
	xor eax, eax
	mov QWORD PTR [rdi+7936], rax
	mov eax, 63
	mov QWORD PTR [rdi+7944], rax
	mov eax, 62
	mov QWORD PTR [rdi+7952], rax
	mov eax, 61
	mov QWORD PTR [rdi+7960], rax
	xor eax, eax
	mov QWORD PTR [rdi+7968], rax
	mov eax, 63
	mov QWORD PTR [rdi+7976], rax
	mov eax, 62
	mov QWORD PTR [rdi+7984], rax
	mov eax, 61
	mov QWORD PTR [rdi+7992], rax
	mov eax, 69905
	mov QWORD PTR [rdi+8000], rax
	mov eax, 4369
	mov QWORD PTR [rdi+8008], rax
	movabs rax, 128849018910
	mov QWORD PTR [rdi+8016], rax
	movabs rax, 4294967296
	mov QWORD PTR [rdi+8024], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+8032], rax
	movabs rax, 281483566645246
	mov QWORD PTR [rdi+8040], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+8048], rax
	movabs rax, 562941363486717
	mov QWORD PTR [rdi+8056], rax
	movabs rax, 562949953421310
	mov QWORD PTR [rdi+8064], rax
	mov QWORD PTR [rdi+8072], rax
	mov QWORD PTR [rdi+8080], rax
	mov QWORD PTR [rdi+8088], rax
	mov QWORD PTR [rdi+8096], rax
	lea r10, QWORD PTR [rdi+1760]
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
	lea rbx, QWORD PTR [rdi+1696]
	lea rdx, QWORD PTR [r9]
	call {vg_p384_sel_x8_ifma}
	lea r8, QWORD PTR [rdi+2240]
	call {vg_p384_store8_ifma}
	lea rbx, QWORD PTR [rdi+1699]
	lea rdx, QWORD PTR [r9+3072]
	call {vg_p384_sel_x8_ifma}
	lea r8, QWORD PTR [rdi+2240]
	lea rcx, QWORD PTR [rdi+2752]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+1702]
	lea rdx, QWORD PTR [r9+6144]
	call {vg_p384_sel_x8_ifma}
	lea r8, QWORD PTR [rdi+3264]
	call {vg_p384_store8_ifma}
	lea rbx, QWORD PTR [rdi+1705]
	lea rdx, QWORD PTR [r9+9216]
	call {vg_p384_sel_x8_ifma}
	lea r8, QWORD PTR [rdi+3264]
	lea rcx, QWORD PTR [rdi+3776]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+1708]
	lea rdx, QWORD PTR [r9+12288]
	call {vg_p384_sel_x8_ifma}
	lea r8, QWORD PTR [rdi+4288]
	call {vg_p384_store8_ifma}
	lea rbx, QWORD PTR [rdi+1711]
	lea rdx, QWORD PTR [r9+15360]
	call {vg_p384_sel_x8_ifma}
	lea r8, QWORD PTR [rdi+4288]
	lea rcx, QWORD PTR [rdi+4800]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+1714]
	lea rdx, QWORD PTR [r9+18432]
	call {vg_p384_sel_x8_ifma}
	lea r8, QWORD PTR [rdi+5312]
	call {vg_p384_store8_ifma}
	lea rbx, QWORD PTR [rdi+1717]
	lea rdx, QWORD PTR [r9+21504]
	call {vg_p384_sel_x8_ifma}
	lea r8, QWORD PTR [rdi+5312]
	lea rcx, QWORD PTR [rdi+5824]
	call {vg_p384_pair8_ifma}
	lea r8, QWORD PTR [rdi+3264]
	lea rcx, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+6336]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+4288]
	lea rcx, QWORD PTR [rdi+6336]
	lea rdx, QWORD PTR [rdi+6848]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+5312]
	lea rcx, QWORD PTR [rdi+6336]
	lea rdx, QWORD PTR [rdi+6336]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+4288]
	lea rcx, QWORD PTR [rdi+5312]
	lea rdx, QWORD PTR [rdi+4288]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+6848]
	lea rcx, QWORD PTR [rdi+5312]
	lea rdx, QWORD PTR [rdi+5312]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+4288]
	lea rcx, QWORD PTR [rdi+2240]
	lea rdx, QWORD PTR [rdi+2240]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+4288]
	lea rcx, QWORD PTR [rdi+3264]
	lea rdx, QWORD PTR [rdi+4288]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+5312]
	lea rdx, QWORD PTR [rdi+3264]
	call {vg_p384_sqr8_slot_ifma}
	lea r8, QWORD PTR [rdi+2752]
	lea rcx, QWORD PTR [rdi+3264]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+3776]
	lea rcx, QWORD PTR [rdi+3264]
	lea rdx, QWORD PTR [rdi+3776]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+4800]
	lea rcx, QWORD PTR [rdi+3264]
	lea rdx, QWORD PTR [rdi+4800]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+5824]
	lea rcx, QWORD PTR [rdi+3264]
	lea rdx, QWORD PTR [rdi+5824]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+3264]
	lea rcx, QWORD PTR [rdi+5312]
	lea rdx, QWORD PTR [rdi+3264]
	call {vg_p384_mul8_slot_ifma}
	lea rbx, QWORD PTR [rdi+1714]
	lea rdx, QWORD PTR [r9+18432]
	call {vg_p384_sel_y8_ifma}
	lea r8, QWORD PTR [rdi+7360]
	call {vg_p384_store8_ifma}
	lea rbx, QWORD PTR [rdi+1717]
	lea rdx, QWORD PTR [r9+21504]
	call {vg_p384_sel_y8_ifma}
	lea r8, QWORD PTR [rdi+7360]
	lea rcx, QWORD PTR [rdi+6848]
	call {vg_p384_rise8_ifma}
	lea r8, QWORD PTR [rdi+6848]
	lea rcx, QWORD PTR [rdi+5824]
	lea rdx, QWORD PTR [rdi+7360]
	lea rbx, QWORD PTR [rdi+3264]
	call {vg_p384_chord8_ifma}
	lea rbx, QWORD PTR [rdi+1708]
	lea rdx, QWORD PTR [r9+12288]
	call {vg_p384_sel_y8_ifma}
	lea r8, QWORD PTR [rdi+6848]
	call {vg_p384_store8_ifma}
	lea rbx, QWORD PTR [rdi+1711]
	lea rdx, QWORD PTR [r9+15360]
	call {vg_p384_sel_y8_ifma}
	lea r8, QWORD PTR [rdi+6848]
	lea rcx, QWORD PTR [rdi+6336]
	call {vg_p384_rise8_ifma}
	lea r8, QWORD PTR [rdi+6336]
	lea rcx, QWORD PTR [rdi+4800]
	lea rdx, QWORD PTR [rdi+6848]
	lea rbx, QWORD PTR [rdi+3264]
	call {vg_p384_chord8_ifma}
	lea rbx, QWORD PTR [rdi+1702]
	lea rdx, QWORD PTR [r9+6144]
	call {vg_p384_sel_y8_ifma}
	lea r8, QWORD PTR [rdi+6336]
	call {vg_p384_store8_ifma}
	lea rbx, QWORD PTR [rdi+1705]
	lea rdx, QWORD PTR [r9+9216]
	call {vg_p384_sel_y8_ifma}
	lea r8, QWORD PTR [rdi+6336]
	lea rcx, QWORD PTR [rdi+2240]
	call {vg_p384_rise8_ifma}
	lea r8, QWORD PTR [rdi+2240]
	lea rcx, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+6336]
	lea rbx, QWORD PTR [rdi+3264]
	call {vg_p384_chord8_ifma}
	lea rbx, QWORD PTR [rdi+1696]
	lea rdx, QWORD PTR [r9]
	call {vg_p384_sel_y8_ifma}
	lea r8, QWORD PTR [rdi+2240]
	call {vg_p384_store8_ifma}
	lea rbx, QWORD PTR [rdi+1699]
	lea rdx, QWORD PTR [r9+3072]
	call {vg_p384_sel_y8_ifma}
	lea r8, QWORD PTR [rdi+2240]
	lea rcx, QWORD PTR [rdi+4288]
	call {vg_p384_rise8_ifma}
	lea r8, QWORD PTR [rdi+4288]
	lea rcx, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+2240]
	lea rbx, QWORD PTR [rdi+3264]
	call {vg_p384_chord8_ifma}
	mov eax, 64
20:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2688]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+3712]
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0, zmm0, zmm31
	vpaddq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3712], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2688], zmm1
	sub rax, 8
	jne 20b
	mov eax, 64
21:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+4736]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+5760]
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0, zmm0, zmm31
	vpaddq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5760], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+4736], zmm1
	sub rax, 8
	jne 21b
	mov eax, 64
22:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2176]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+6272]
	vmovdqa64 zmm0, zmm31
	vpaddq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6272], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2176], zmm1
	sub rax, 8
	jne 22b
	mov eax, 64
23:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+6784]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+7296]
	vmovdqa64 zmm0, zmm31
	vpaddq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+7296], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6784], zmm1
	sub rax, 8
	jne 23b
	lea r8, QWORD PTR [rdi+4800]
	lea rcx, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+3264]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+2240]
	lea rcx, QWORD PTR [rdi+4800]
	lea rdx, QWORD PTR [rdi+4800]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+6848]
	lea rcx, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
24:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+3200]
	vpsllq zmm30, zmm31, 1
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6784], zmm0
	sub rax, 8
	jne 24b
	lea r8, QWORD PTR [rdi+5312]
	lea rcx, QWORD PTR [rdi+6848]
	lea rdx, QWORD PTR [rdi+5312]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+6848]
	lea rdx, QWORD PTR [rdi+6848]
	call {vg_p384_sqr8_slot_ifma}
	lea r8, QWORD PTR [rdi+3776]
	lea rcx, QWORD PTR [rdi+6848]
	lea rdx, QWORD PTR [rdi+3776]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+5824]
	lea rcx, QWORD PTR [rdi+6848]
	lea rdx, QWORD PTR [rdi+5824]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+6848]
	lea rcx, QWORD PTR [rdi+3264]
	lea rdx, QWORD PTR [rdi+3264]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+4800]
	lea rcx, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+6336]
	lea rbx, QWORD PTR [rdi+3264]
	call {vg_p384_chord8_ifma}
	lea r8, QWORD PTR [rdi+2752]
	lea rcx, QWORD PTR [rdi+5824]
	lea rdx, QWORD PTR [rdi+7360]
	lea rbx, QWORD PTR [rdi+3264]
	call {vg_p384_chord8_ifma}
	mov eax, 64
25:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+3712]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+5760]
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0, zmm0, zmm31
	vpaddq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5760], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3712], zmm1
	sub rax, 8
	jne 25b
	mov eax, 64
26:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+6272]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+7296]
	vmovdqa64 zmm0, zmm31
	vpaddq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+7296], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6272], zmm1
	sub rax, 8
	jne 26b
	lea r8, QWORD PTR [rdi+3776]
	lea rcx, QWORD PTR [rdi+5312]
	lea rdx, QWORD PTR [rdi+5312]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
27:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+5248]
	vpermq zmm30, zmm31, 177
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3200], zmm0
	sub rax, 8
	jne 27b
	lea r8, QWORD PTR [rdi+5312]
	lea rcx, QWORD PTR [rdi+3264]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
28:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2688]
	vpermq zmm30, zmm31, 78
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+4736], zmm0
	sub rax, 8
	jne 28b
	lea r8, QWORD PTR [rdi+2752]
	lea rcx, QWORD PTR [rdi+4800]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+3264]
	lea rcx, QWORD PTR [rdi+4800]
	lea rdx, QWORD PTR [rdi+3264]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_swap8_ifma}
	lea r8, QWORD PTR [rdi+3264]
	lea rcx, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+5312]
	lea rcx, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+5312]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+3776]
	lea rcx, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+3776]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+6336]
	lea rcx, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
29:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+3712]
	vpsllq zmm30, zmm31, 1
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6272], zmm0
	sub rax, 8
	jne 29b
	lea r8, QWORD PTR [rdi+6336]
	lea rdx, QWORD PTR [rdi+6336]
	call {vg_p384_sqr8_slot_ifma}
	lea r8, QWORD PTR [rdi+5824]
	lea rcx, QWORD PTR [rdi+6336]
	lea rdx, QWORD PTR [rdi+5824]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+6336]
	lea rcx, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+3776]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+2752]
	lea rcx, QWORD PTR [rdi+5824]
	lea rdx, QWORD PTR [rdi+7360]
	lea rbx, QWORD PTR [rdi+3776]
	call {vg_p384_chord8_ifma}
	lea r8, QWORD PTR [rdi+5824]
	lea rdx, QWORD PTR [rdi+3776]
	call {vg_p384_swap8_ifma}
	lea r8, QWORD PTR [rdi+7360]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_swap8_ifma}
	mov eax, 64
210:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+3712]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+2688]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+5760]
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+rax*8+7296]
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
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3712], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1, zmm1, zmm23
	vpaddq zmm1 {k5}, zmm1, zmm27
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6272], zmm1
	sub rax, 8
	jne 210b
	mov eax, 64
211:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+3712]
	vpermq zmm30, zmm31, 56
	vpermq zmm29, zmm31, 5
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3712], zmm0
	vmovdqa64 zmm1, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3200], zmm1
	sub rax, 8
	jne 211b
	lea r8, QWORD PTR [rdi+3776]
	lea rcx, QWORD PTR [rdi+3264]
	lea rdx, QWORD PTR [rdi+3264]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
212:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+3200]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+5248]
	vpermq zmm29, zmm30, 36
	vpermq zmm28, zmm31, 36
	vpsllq zmm27, zmm31, 1
	vpsllq zmm26, zmm28, 1
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm31
	vpaddq zmm0 {k1}, zmm2, zmm27
	vpaddq zmm0 {k4}, zmm2, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5248], zmm0
	vmovdqa64 zmm1, zmm26
	vpaddq zmm1 {k2}, zmm2, zmm31
	vpaddq zmm1 {k3}, zmm2, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3712], zmm1
	sub rax, 8
	jne 212b
	lea r8, QWORD PTR [rdi+5312]
	lea rcx, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+3776]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
213:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+3712]
	vpermq zmm30, zmm31, 0
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5760], zmm0
	sub rax, 8
	jne 213b
	lea r8, QWORD PTR [rdi+6336]
	lea rcx, QWORD PTR [rdi+5824]
	lea rdx, QWORD PTR [rdi+5824]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
214:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+3200]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+3712]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+5760]
	vpermq zmm28, zmm31, 36
	vpermq zmm27, zmm30, 36
	vpermq zmm26, zmm29, 208
	vpsllq zmm25, zmm30, 1
	vpsllq zmm24, zmm26, 1
	vpaddq zmm24, zmm24, zmm26
	vmovdqa64 zmm0, zmm28
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3200], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1 {k1}, zmm1, zmm27
	vpaddq zmm1 {k4}, zmm1, zmm27
	vpaddq zmm1 {k2}, zmm1, zmm25
	vpaddq zmm1 {k3}, zmm1, zmm25
	vpsubq zmm1 {k2}, zmm1, zmm24
	vpsubq zmm1 {k3}, zmm1, zmm24
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6272], zmm1
	sub rax, 8
	jne 214b
	lea r8, QWORD PTR [rdi+3264]
	lea rcx, QWORD PTR [rdi+6336]
	lea rdx, QWORD PTR [rdi+6336]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
215:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+7296]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+2688]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+6272]
	vpermq zmm28, zmm31, 141
	vpermq zmm27, zmm30, 237
	vpermq zmm26, zmm29, 224
	vpermq zmm25, zmm29, 4
	vpsllq zmm24, zmm25, 1
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm28
	vpaddq zmm0 {k5}, zmm0, zmm27
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2688], zmm0
	vmovdqa64 zmm1, zmm26
	vpaddq zmm1 {k6}, zmm2, zmm24
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+7296], zmm1
	sub rax, 8
	jne 215b
	lea r8, QWORD PTR [rdi+2752]
	lea rcx, QWORD PTR [rdi+7360]
	lea rdx, QWORD PTR [rdi+7360]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
216:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+5760]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+3712]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+7296]
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+rax*8+6272]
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
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+7296], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1 {k5}, zmm1, zmm27
	vpaddq zmm1 {k5}, zmm1, zmm26
	vpaddq zmm1 {k6}, zmm1, zmm25
	vpaddq zmm1 {k6}, zmm1, zmm24
	vpsubq zmm1 {k5}, zmm1, zmm31
	vpsubq zmm1 {k6}, zmm1, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6272], zmm1
	sub rax, 8
	jne 216b
	mov eax, 64
217:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+7296]
	vpermq zmm30, zmm31, 56
	vpermq zmm29, zmm31, 5
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+7296], zmm0
	vmovdqa64 zmm1, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5760], zmm1
	sub rax, 8
	jne 217b
	lea r8, QWORD PTR [rdi+7360]
	lea rcx, QWORD PTR [rdi+5824]
	lea rdx, QWORD PTR [rdi+5824]
	call {vg_p384_mul8_slot_ifma}
	lea r8, QWORD PTR [rdi+5824]
	lea rdx, QWORD PTR [rdi+7360]
	call {vg_p384_swap8_ifma}
	mov eax, 64
218:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+7296]
	vpermq zmm30, zmm31, 0
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+7296], zmm0
	sub rax, 8
	jne 218b
	lea r8, QWORD PTR [rdi+5824]
	lea rcx, QWORD PTR [rdi+7360]
	lea rdx, QWORD PTR [rdi+7360]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
219:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+7296]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+3712]
	vpermq zmm29, zmm31, 36
	vpsllq zmm28, zmm31, 1
	vpsllq zmm27, zmm29, 1
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm31
	vpaddq zmm0 {k1}, zmm2, zmm28
	vpaddq zmm0 {k4}, zmm2, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3712], zmm0
	vmovdqa64 zmm1, zmm27
	vpaddq zmm1 {k2}, zmm2, zmm31
	vpaddq zmm1 {k3}, zmm2, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5760], zmm1
	sub rax, 8
	jne 219b
	lea r8, QWORD PTR [rdi+3776]
	lea rcx, QWORD PTR [rdi+5824]
	lea rdx, QWORD PTR [rdi+5824]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
220:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+6272]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+7296]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+5760]
	vpermq zmm28, zmm30, 4
	vpermq zmm27, zmm29, 0
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm31
	vpaddq zmm0 {k6}, zmm2, zmm28
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3712], zmm0
	vmovdqa64 zmm1, zmm27
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2688], zmm1
	sub rax, 8
	jne 220b
	lea r8, QWORD PTR [rdi+3776]
	lea rcx, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
221:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+6272]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+7296]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+2688]
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+rax*8+5760]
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
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+7296], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1 {k5}, zmm1, zmm25
	vpaddq zmm1 {k6}, zmm1, zmm22
	vpsubq zmm1 {k6}, zmm1, zmm21
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6272], zmm1
	sub rax, 8
	jne 221b
	lea r8, QWORD PTR [rdi+7360]
	lea rcx, QWORD PTR [rdi+6336]
	lea rdx, QWORD PTR [rdi+6336]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
222:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+5760]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+6272]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+2688]
	vpermq zmm28, zmm31, 233
	vpermq zmm27, zmm30, 68
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm28
	vpaddq zmm0 {k6}, zmm2, zmm27
	vpaddq zmm0 {k6}, zmm0, zmm30
	vpsubq zmm0 {k5}, zmm0, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6272], zmm0
	sub rax, 8
	jne 222b
	lea r8, QWORD PTR [rdi+6336]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_swap8_ifma}
	mov eax, 64
223:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+6272]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+2688]
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0, zmm0, zmm31
	vpaddq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2688], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6272], zmm1
	sub rax, 8
	jne 223b
	mov eax, 64
224:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+6272]
	vpermq zmm30, zmm31, 56
	vpermq zmm29, zmm31, 5
	vmovdqa64 zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6272], zmm0
	vmovdqa64 zmm1, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+7296], zmm1
	sub rax, 8
	jne 224b
	lea r8, QWORD PTR [rdi+6336]
	lea rcx, QWORD PTR [rdi+7360]
	lea rdx, QWORD PTR [rdi+7360]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
225:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+7296]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+5760]
	vpermq zmm29, zmm31, 36
	vpsllq zmm28, zmm31, 1
	vpsllq zmm27, zmm29, 1
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm31
	vpaddq zmm0 {k1}, zmm2, zmm28
	vpaddq zmm0 {k4}, zmm2, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5760], zmm0
	vmovdqa64 zmm1, zmm27
	vpaddq zmm1 {k2}, zmm2, zmm31
	vpaddq zmm1 {k3}, zmm2, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6272], zmm1
	sub rax, 8
	jne 225b
	lea r8, QWORD PTR [rdi+5824]
	lea rcx, QWORD PTR [rdi+6336]
	lea rdx, QWORD PTR [rdi+6336]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
226:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2688]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+7296]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+6272]
	vpermq zmm28, zmm30, 196
	vpermq zmm27, zmm29, 192
	vpsllq zmm26, zmm29, 1
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm31
	vpaddq zmm0 {k3}, zmm2, zmm28
	vpaddq zmm0 {k4}, zmm2, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5760], zmm0
	vmovdqa64 zmm1, zmm27
	vpaddq zmm1 {k4}, zmm2, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3712], zmm1
	sub rax, 8
	jne 226b
	lea r8, QWORD PTR [rdi+5824]
	lea rcx, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+3776]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
227:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2688]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+7296]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+3712]
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+rax*8+6272]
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
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+7296], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1 {k5}, zmm1, zmm25
	vpaddq zmm1 {k6}, zmm1, zmm22
	vpsubq zmm1 {k6}, zmm1, zmm21
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2688], zmm1
	sub rax, 8
	jne 227b
	lea r8, QWORD PTR [rdi+7360]
	lea rcx, QWORD PTR [rdi+2752]
	lea rdx, QWORD PTR [rdi+2752]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
228:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+6272]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+2688]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+3712]
	vpermq zmm28, zmm31, 233
	vpermq zmm27, zmm30, 68
	vpxorq zmm2, zmm2, zmm2
	vmovdqa64 zmm0, zmm28
	vpaddq zmm0 {k6}, zmm2, zmm27
	vpaddq zmm0 {k6}, zmm0, zmm30
	vpsubq zmm0 {k5}, zmm0, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2688], zmm0
	sub rax, 8
	jne 228b
	mov eax, 64
229:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2688]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+3712]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+6272]
	vpermq zmm28, zmm31, 109
	vpermq zmm27, zmm30, 244
	vpermq zmm26, zmm30, 231
	vpermq zmm25, zmm29, 244
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0 {k4}, zmm0, zmm28
	vpaddq zmm0 {k5}, zmm0, zmm28
	vpaddq zmm0 {k3}, zmm0, zmm27
	vpsubq zmm0 {k1}, zmm0, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6272], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1 {k4}, zmm1, zmm28
	vpaddq zmm1 {k5}, zmm1, zmm28
	vpaddq zmm1 {k1}, zmm1, zmm26
	vpaddq zmm1 {k4}, zmm1, zmm26
	vpaddq zmm1 {k3}, zmm1, zmm25
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+7296], zmm1
	sub rax, 8
	jne 229b
	lea r8, QWORD PTR [rdi+6336]
	lea rcx, QWORD PTR [rdi+7360]
	lea rdx, QWORD PTR [rdi+7360]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
230:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+2688]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+7296]
	vpermq zmm29, zmm31, 52
	vpermq zmm28, zmm30, 84
	vpsllq zmm27, zmm30, 1
	vpaddq zmm27, zmm27, zmm30
	vpxorq zmm2, zmm2, zmm2
	vpbroadcastq zmm0, QWORD PTR [r10+rax*1+296]
	vpaddq zmm0 {k6}, zmm0, zmm29
	vpaddq zmm0 {k1}, zmm0, zmm27
	vpsubq zmm0 {k2}, zmm0, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6272], zmm0
	vmovdqa64 zmm1, zmm28
	vpaddq zmm1 {k1}, zmm2, zmm27
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5760], zmm1
	sub rax, 8
	jne 230b
	lea r8, QWORD PTR [rdi+6336]
	lea rcx, QWORD PTR [rdi+5824]
	lea rdx, QWORD PTR [rdi+5824]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
231:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+7296]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+5760]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+2688]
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
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6272], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1 {k1}, zmm1, zmm20
	vpaddq zmm1 {k1}, zmm1, zmm30
	vpaddq zmm1 {k2}, zmm1, zmm31
	vpaddq zmm1 {k3}, zmm1, zmm21
	vpaddq zmm1 {k3}, zmm1, zmm27
	vpaddq zmm1 {k4}, zmm1, zmm23
	vpsubq zmm1 {k3}, zmm1, zmm25
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3200], zmm1
	sub rax, 8
	jne 231b
	lea r8, QWORD PTR [rdi+6336]
	lea rcx, QWORD PTR [rdi+3264]
	lea rdx, QWORD PTR [rdi+3264]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
232:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+3200]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+5760]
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
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6272], zmm0
	sub rax, 8
	jne 232b
	mov eax, 64
233:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+6272]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+7296]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+5760]
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+rax*8+3712]
	vmovdqu64 zmm27, ZMMWORD PTR [rdi+rax*8+3200]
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
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5248], zmm0
	vmovdqa64 zmm1, zmm26
	vpaddq zmm1 {k2}, zmm2, zmm25
	vpaddq zmm1 {k3}, zmm2, zmm21
	vpaddq zmm1 {k4}, zmm2, zmm20
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+4736], zmm1
	sub rax, 8
	jne 233b
	lea r8, QWORD PTR [rdi+5312]
	lea rcx, QWORD PTR [rdi+4800]
	lea rdx, QWORD PTR [rdi+4800]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
234:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+4736]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+6272]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+5760]
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+rax*8+3200]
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
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3712], zmm0
	vpbroadcastq zmm1, QWORD PTR [r10+rax*1+296]
	vpaddq zmm1 {k1}, zmm1, zmm25
	vpaddq zmm1 {k2}, zmm1, zmm24
	vpaddq zmm1 {k3}, zmm1, zmm29
	vpaddq zmm1 {k4}, zmm1, zmm21
	vpsubq zmm1 {k2}, zmm1, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5248], zmm1
	sub rax, 8
	jne 234b
	lea r8, QWORD PTR [rdi+3776]
	lea rcx, QWORD PTR [rdi+5312]
	lea rdx, QWORD PTR [rdi+5312]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
235:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+6272]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+5760]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+5248]
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+rax*8+4736]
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
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3200], zmm0
	vmovdqa64 zmm1, zmm25
	vpaddq zmm1 {k1}, zmm1, zmm24
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+3712], zmm1
	sub rax, 8
	jne 235b
	lea r8, QWORD PTR [rdi+3264]
	lea rcx, QWORD PTR [rdi+3776]
	lea rdx, QWORD PTR [rdi+3776]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
236:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+3712]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+4736]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+rax*8+5248]
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+rax*8+2688]
	vmovdqu64 zmm27, ZMMWORD PTR [rdi+rax*8+7296]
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
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+6272], zmm0
	vmovdqa64 zmm1, zmm20
	vpaddq zmm1, zmm1, zmm22
	vpaddq zmm1 {k3}, zmm2, zmm28
	vpaddq zmm1 {k4}, zmm2, zmm21
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5760], zmm1
	sub rax, 8
	jne 236b
	lea r8, QWORD PTR [rdi+6336]
	lea rcx, QWORD PTR [rdi+5824]
	lea rdx, QWORD PTR [rdi+5824]
	call {vg_p384_mul8_slot_ifma}
	mov eax, 64
237:
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+rax*8+3712]
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+rax*8+5760]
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
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+2688], zmm0
	vmovdqa64 zmm1, zmm24
	vpaddq zmm1 {k2}, zmm2, zmm25
	vmovdqu64 ZMMWORD PTR [rdi+rax*8+5248], zmm1
	sub rax, 8
	jne 237b
	lea r8, QWORD PTR [rdi+2752]
	lea rcx, QWORD PTR [rdi+5312]
	lea rdx, QWORD PTR [rdi+5312]
	call {vg_p384_mul8_slot_ifma}
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5312]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+5376]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+5440]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+5504]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+5568]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+5632]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+5696]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+5760]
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
	mov rbx, QWORD PTR [rdi+1456]
	mov r12, QWORD PTR [rdi+1472]
	mov r13, QWORD PTR [rdi+1480]
	mov r14, QWORD PTR [rdi+1488]
	mov r15, QWORD PTR [rdi+1496]
	ret
	.p2align 6
