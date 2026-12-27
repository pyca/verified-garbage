// Unproven prototype (bench branch): four-lane [k]G over VG_P521_HCOMB6.
//! The internal function `vg_p521_mul_base_ifma` for `x86_64`, whose text is in
//! `assembly/internal/vg_p521_mul_base_ifma.s`.
#![allow(dead_code)]

/// An internal function of the verified functions of this crate (`VG.Rust.Internal`): code that they call, which is not itself an artifact. It has no contract of its own: the proof of each function that calls it covers its code, which the model runs for the call (`Code.call`), and the emitter checks that every call of it is of this code.
///
/// # Safety
///
/// * Only the verified functions of this crate may call it, as their code does: it is not visible outside the crate.
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p521_mul_base_ifma() {
    core::arch::naked_asm!(
        r#"	mov QWORD PTR [rdi+2152], rbx
	mov QWORD PTR [rdi+2168], r12
	mov QWORD PTR [rdi+2176], r13
	mov QWORD PTR [rdi+2184], r14
	mov QWORD PTR [rdi+2192], r15
	movq rsi, xmm10
	movabs rax, -6753107574710350341
	mov QWORD PTR [rdi+3024], rax
	movabs rax, -2151283406721131480
	mov QWORD PTR [rdi+3032], rax
	movabs rax, 4619003661374926103
	mov QWORD PTR [rdi+3040], rax
	movabs rax, -2937265881934711606
	mov QWORD PTR [rdi+3048], rax
	mov eax, 2
	mov QWORD PTR [rdi+3056], rax
	xor eax, eax
	mov QWORD PTR [rdi+3064], rax
	mov QWORD PTR [rdi+3072], rax
	mov QWORD PTR [rdi+3080], rax
	mov eax, 32512
	mov QWORD PTR [rdi+3088], rax
	xor eax, eax
	mov QWORD PTR [rdi+3096], rax
	mov r8, QWORD PTR [rdi+3024]
	add r8, QWORD PTR [rdi+2296]
	mov QWORD PTR [rdi+3024], r8
	mov r8, QWORD PTR [rdi+3032]
	adc r8, QWORD PTR [rdi+2304]
	mov QWORD PTR [rdi+3032], r8
	mov r8, QWORD PTR [rdi+3040]
	adc r8, QWORD PTR [rdi+2312]
	mov QWORD PTR [rdi+3040], r8
	mov r8, QWORD PTR [rdi+3048]
	adc r8, QWORD PTR [rdi+2320]
	mov QWORD PTR [rdi+3048], r8
	mov r8, QWORD PTR [rdi+3056]
	adc r8, QWORD PTR [rdi+2328]
	mov QWORD PTR [rdi+3056], r8
	mov r8, QWORD PTR [rdi+3064]
	adc r8, QWORD PTR [rdi+2336]
	mov QWORD PTR [rdi+3064], r8
	mov r8, QWORD PTR [rdi+3072]
	adc r8, QWORD PTR [rdi+2344]
	mov QWORD PTR [rdi+3072], r8
	mov r8, QWORD PTR [rdi+3080]
	adc r8, QWORD PTR [rdi+2352]
	mov QWORD PTR [rdi+3080], r8
	mov r8, QWORD PTR [rdi+3088]
	adc r8, QWORD PTR [rdi+2360]
	mov QWORD PTR [rdi+3088], r8
	mov r8, QWORD PTR [rdi+3096]
	adc r8, 0
	mov QWORD PTR [rdi+3096], r8
	mov eax, 1
	mov QWORD PTR [rdi+3104], rax
	xor eax, eax
	mov QWORD PTR [rdi+3112], rax
	mov QWORD PTR [rdi+3120], rax
	mov QWORD PTR [rdi+3128], rax
	mov QWORD PTR [rdi+3136], rax
	mov QWORD PTR [rdi+3144], rax
	mov QWORD PTR [rdi+3152], rax
	mov QWORD PTR [rdi+3160], rax
	mov QWORD PTR [rdi+3168], rax
	mov QWORD PTR [rdi+3176], rax
	mov QWORD PTR [rdi+3184], rax
	movabs rax, 4611686018427355136
	mov QWORD PTR [rdi+2560], rax
	mov QWORD PTR [rdi+2568], rax
	mov QWORD PTR [rdi+2576], rax
	mov QWORD PTR [rdi+2584], rax
	movabs rax, 4611686018427371520
	mov QWORD PTR [rdi+2592], rax
	mov QWORD PTR [rdi+2600], rax
	mov QWORD PTR [rdi+2608], rax
	mov QWORD PTR [rdi+2616], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+2624], rax
	mov QWORD PTR [rdi+2632], rax
	mov QWORD PTR [rdi+2640], rax
	mov QWORD PTR [rdi+2648], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+2656], rax
	mov QWORD PTR [rdi+2664], rax
	mov QWORD PTR [rdi+2672], rax
	mov QWORD PTR [rdi+2680], rax
	xor eax, eax
	mov QWORD PTR [rdi+2688], rax
	mov QWORD PTR [rdi+2696], rax
	mov rax, -1
	mov QWORD PTR [rdi+2704], rax
	xor eax, eax
	mov QWORD PTR [rdi+2712], rax
	mov QWORD PTR [rdi+2720], rax
	mov QWORD PTR [rdi+2728], rax
	mov rax, -1
	mov QWORD PTR [rdi+2736], rax
	mov QWORD PTR [rdi+2744], rax
	xor eax, eax
	mov QWORD PTR [rdi+2752], rax
	mov QWORD PTR [rdi+2760], rax
	mov QWORD PTR [rdi+2768], rax
	mov QWORD PTR [rdi+2776], rax
	mov QWORD PTR [rdi+2784], rax
	mov QWORD PTR [rdi+2792], rax
	mov QWORD PTR [rdi+2800], rax
	mov QWORD PTR [rdi+2808], rax
	mov QWORD PTR [rdi+2816], rax
	mov QWORD PTR [rdi+2824], rax
	mov r10, rdi
	add r10, 2560
	xor ebx, ebx
	mov r14, rsp
	sub rsp, 24064
	and rsp, -64
	mov r13, rsp
	movabs rax, 281474976710655
	mov QWORD PTR [r13+0], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [r13+8], rax
	movabs rax, 18014398509481920
	mov QWORD PTR [r13+16], rax
	mov rax, 1
	mov QWORD PTR [r13+24], rax
	movabs rax, 140737488355327
	mov QWORD PTR [r13+32], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [r13+40], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [r13+48], rax
	mov rax, 0
	mov QWORD PTR [r13+56], rax
	movabs rax, 281474976710655
	mov QWORD PTR [r13+64], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [r13+72], rax
	movabs rax, 18014398509481920
	mov QWORD PTR [r13+80], rax
	mov rax, 0
	mov QWORD PTR [r13+88], rax
	movabs rax, 140737488355327
	mov QWORD PTR [r13+96], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [r13+104], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [r13+112], rax
	mov rax, 0
	mov QWORD PTR [r13+120], rax
	movabs rax, 140737488355327
	mov QWORD PTR [r13+128], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [r13+136], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [r13+144], rax
	mov rax, 0
	mov QWORD PTR [r13+152], rax
	movabs rax, 281474976710655
	mov QWORD PTR [r13+160], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [r13+168], rax
	movabs rax, 18014398509481920
	mov QWORD PTR [r13+176], rax
	mov rax, 0
	mov QWORD PTR [r13+184], rax
	movabs rax, 140737488355327
	mov QWORD PTR [r13+192], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [r13+200], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [r13+208], rax
	mov rax, 0
	mov QWORD PTR [r13+216], rax
	movabs rax, 140737488355327
	mov QWORD PTR [r13+224], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [r13+232], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [r13+240], rax
	mov rax, 0
	mov QWORD PTR [r13+248], rax
	movabs rax, 281474976710655
	mov QWORD PTR [r13+256], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [r13+264], rax
	movabs rax, 18014398509481920
	mov QWORD PTR [r13+272], rax
	mov rax, 0
	mov QWORD PTR [r13+280], rax
	movabs rax, 140737488355327
	mov QWORD PTR [r13+288], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [r13+296], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [r13+304], rax
	mov rax, 0
	mov QWORD PTR [r13+312], rax
	movabs rax, 140737488355327
	mov QWORD PTR [r13+320], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [r13+328], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [r13+336], rax
	mov rax, 0
	mov QWORD PTR [r13+344], rax
	lea r15, [r13+352]
	xor ebx, ebx
30:
	call vg_bench_bc_point
	vmovq QWORD PTR [r15+0], xmm0
	vpextrq QWORD PTR [r15+352], xmm0, 1
	vmovq QWORD PTR [r15+32], xmm1
	vpextrq QWORD PTR [r15+384], xmm1, 1
	vmovq QWORD PTR [r15+64], xmm2
	vpextrq QWORD PTR [r15+416], xmm2, 1
	vmovq QWORD PTR [r15+96], xmm3
	vpextrq QWORD PTR [r15+448], xmm3, 1
	vmovq QWORD PTR [r15+128], xmm4
	vpextrq QWORD PTR [r15+480], xmm4, 1
	vmovq QWORD PTR [r15+160], xmm5
	vpextrq QWORD PTR [r15+512], xmm5, 1
	vmovq QWORD PTR [r15+192], xmm6
	vpextrq QWORD PTR [r15+544], xmm6, 1
	vmovq QWORD PTR [r15+224], xmm7
	vpextrq QWORD PTR [r15+576], xmm7, 1
	vmovq QWORD PTR [r15+256], xmm8
	vpextrq QWORD PTR [r15+608], xmm8, 1
	vmovq QWORD PTR [r15+288], xmm9
	vpextrq QWORD PTR [r15+640], xmm9, 1
	vmovq QWORD PTR [r15+320], xmm10
	vpextrq QWORD PTR [r15+672], xmm10, 1
	add ebx, 1
	call vg_bench_bc_point
	vmovq QWORD PTR [r15+8], xmm0
	vpextrq QWORD PTR [r15+360], xmm0, 1
	vmovq QWORD PTR [r15+40], xmm1
	vpextrq QWORD PTR [r15+392], xmm1, 1
	vmovq QWORD PTR [r15+72], xmm2
	vpextrq QWORD PTR [r15+424], xmm2, 1
	vmovq QWORD PTR [r15+104], xmm3
	vpextrq QWORD PTR [r15+456], xmm3, 1
	vmovq QWORD PTR [r15+136], xmm4
	vpextrq QWORD PTR [r15+488], xmm4, 1
	vmovq QWORD PTR [r15+168], xmm5
	vpextrq QWORD PTR [r15+520], xmm5, 1
	vmovq QWORD PTR [r15+200], xmm6
	vpextrq QWORD PTR [r15+552], xmm6, 1
	vmovq QWORD PTR [r15+232], xmm7
	vpextrq QWORD PTR [r15+584], xmm7, 1
	vmovq QWORD PTR [r15+264], xmm8
	vpextrq QWORD PTR [r15+616], xmm8, 1
	vmovq QWORD PTR [r15+296], xmm9
	vpextrq QWORD PTR [r15+648], xmm9, 1
	vmovq QWORD PTR [r15+328], xmm10
	vpextrq QWORD PTR [r15+680], xmm10, 1
	add ebx, 1
	call vg_bench_bc_point
	vmovq QWORD PTR [r15+16], xmm0
	vpextrq QWORD PTR [r15+368], xmm0, 1
	vmovq QWORD PTR [r15+48], xmm1
	vpextrq QWORD PTR [r15+400], xmm1, 1
	vmovq QWORD PTR [r15+80], xmm2
	vpextrq QWORD PTR [r15+432], xmm2, 1
	vmovq QWORD PTR [r15+112], xmm3
	vpextrq QWORD PTR [r15+464], xmm3, 1
	vmovq QWORD PTR [r15+144], xmm4
	vpextrq QWORD PTR [r15+496], xmm4, 1
	vmovq QWORD PTR [r15+176], xmm5
	vpextrq QWORD PTR [r15+528], xmm5, 1
	vmovq QWORD PTR [r15+208], xmm6
	vpextrq QWORD PTR [r15+560], xmm6, 1
	vmovq QWORD PTR [r15+240], xmm7
	vpextrq QWORD PTR [r15+592], xmm7, 1
	vmovq QWORD PTR [r15+272], xmm8
	vpextrq QWORD PTR [r15+624], xmm8, 1
	vmovq QWORD PTR [r15+304], xmm9
	vpextrq QWORD PTR [r15+656], xmm9, 1
	vmovq QWORD PTR [r15+336], xmm10
	vpextrq QWORD PTR [r15+688], xmm10, 1
	add ebx, 1
	call vg_bench_bc_point
	vmovq QWORD PTR [r15+24], xmm0
	vpextrq QWORD PTR [r15+376], xmm0, 1
	vmovq QWORD PTR [r15+56], xmm1
	vpextrq QWORD PTR [r15+408], xmm1, 1
	vmovq QWORD PTR [r15+88], xmm2
	vpextrq QWORD PTR [r15+440], xmm2, 1
	vmovq QWORD PTR [r15+120], xmm3
	vpextrq QWORD PTR [r15+472], xmm3, 1
	vmovq QWORD PTR [r15+152], xmm4
	vpextrq QWORD PTR [r15+504], xmm4, 1
	vmovq QWORD PTR [r15+184], xmm5
	vpextrq QWORD PTR [r15+536], xmm5, 1
	vmovq QWORD PTR [r15+216], xmm6
	vpextrq QWORD PTR [r15+568], xmm6, 1
	vmovq QWORD PTR [r15+248], xmm7
	vpextrq QWORD PTR [r15+600], xmm7, 1
	vmovq QWORD PTR [r15+280], xmm8
	vpextrq QWORD PTR [r15+632], xmm8, 1
	vmovq QWORD PTR [r15+312], xmm9
	vpextrq QWORD PTR [r15+664], xmm9, 1
	vmovq QWORD PTR [r15+344], xmm10
	vpextrq QWORD PTR [r15+696], xmm10, 1
	add ebx, 1
	add r15, 704
	cmp ebx, 88
	jne 30b
	lea r10, [rip + {VG_P521_ECDH_IFMA}]
	lea r11, QWORD PTR [r13]
	mov ecx, 11
20:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1056]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+2464]
	vmovdqu64 ymm20, YMMWORD PTR [r11+1760]
	vmovdqu64 ymm21, YMMWORD PTR [r11+3872]
	vmovdqu64 ymm22, YMMWORD PTR [r11+3168]
	vmovdqu64 ymm23, YMMWORD PTR [r11+5280]
	vmovdqu64 ymm24, YMMWORD PTR [r11+4576]
	vmovdqa64 ymm25, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm25, ymm25, ymm30
	vpsubq ymm25, ymm25, ymm17
	vmovdqa64 ymm26, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm26, ymm26, ymm30
	vpsubq ymm26, ymm26, ymm20
	vmovdqa64 ymm27, ymm21
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm27, ymm27, ymm30
	vpsubq ymm27, ymm27, ymm22
	vmovdqa64 ymm28, ymm23
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm28, ymm28, ymm30
	vpsubq ymm28, ymm28, ymm24
	vmovdqu64 YMMWORD PTR [r11+15840], ymm25
	vmovdqu64 YMMWORD PTR [r11+16192], ymm26
	vmovdqu64 YMMWORD PTR [r11+16544], ymm27
	vmovdqu64 YMMWORD PTR [r11+16896], ymm28
	add r11, 32
	sub rcx, 1
	jne 20b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
21:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6688]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5984]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+8800]
	vmovdqu64 ymm20, YMMWORD PTR [r11+8096]
	vmovdqu64 ymm21, YMMWORD PTR [r11+10208]
	vmovdqu64 ymm22, YMMWORD PTR [r11+9504]
	vmovdqu64 ymm23, YMMWORD PTR [r11+11616]
	vmovdqu64 ymm24, YMMWORD PTR [r11+10912]
	vmovdqa64 ymm25, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm25, ymm25, ymm30
	vpsubq ymm25, ymm25, ymm17
	vmovdqa64 ymm26, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm26, ymm26, ymm30
	vpsubq ymm26, ymm26, ymm20
	vmovdqa64 ymm27, ymm21
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm27, ymm27, ymm30
	vpsubq ymm27, ymm27, ymm22
	vmovdqa64 ymm28, ymm23
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm28, ymm28, ymm30
	vpsubq ymm28, ymm28, ymm24
	vmovdqu64 YMMWORD PTR [r11+17248], ymm25
	vmovdqu64 YMMWORD PTR [r11+17600], ymm26
	vmovdqu64 YMMWORD PTR [r11+17952], ymm27
	vmovdqu64 YMMWORD PTR [r11+18304], ymm28
	add r11, 32
	sub rcx, 1
	jne 21b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
22:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13024]
	vmovdqu64 ymm17, YMMWORD PTR [r11+12320]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+14432]
	vmovdqu64 ymm20, YMMWORD PTR [r11+13728]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+18656], ymm21
	vmovdqu64 YMMWORD PTR [r11+19008], ymm22
	add r11, 32
	sub rcx, 1
	jne 22b
	lea r8, QWORD PTR [r13+15840]
	lea r9, QWORD PTR [r13+16192]
	lea rdx, QWORD PTR [r13+19360]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [r13+19360]
	lea r9, QWORD PTR [r13+16544]
	lea rdx, QWORD PTR [r13+19712]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+19712]
	lea r9, QWORD PTR [r13+16896]
	lea rdx, QWORD PTR [r13+20064]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+20064]
	lea r9, QWORD PTR [r13+17248]
	lea rdx, QWORD PTR [r13+20416]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+20416]
	lea r9, QWORD PTR [r13+17600]
	lea rdx, QWORD PTR [r13+20768]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+20768]
	lea r9, QWORD PTR [r13+17952]
	lea rdx, QWORD PTR [r13+21120]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+21120]
	lea r9, QWORD PTR [r13+18304]
	lea rdx, QWORD PTR [r13+21472]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+21472]
	lea r9, QWORD PTR [r13+18656]
	lea rdx, QWORD PTR [r13+21824]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+19008]
	lea r9, QWORD PTR [r13+18656]
	lea rdx, QWORD PTR [r13+22176]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [r13+22176]
	lea r9, QWORD PTR [r13+18304]
	lea rdx, QWORD PTR [r13+18656]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+18656]
	lea r9, QWORD PTR [r13+17952]
	lea rdx, QWORD PTR [r13+18304]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+18304]
	lea r9, QWORD PTR [r13+17600]
	lea rdx, QWORD PTR [r13+17952]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+17952]
	lea r9, QWORD PTR [r13+17248]
	lea rdx, QWORD PTR [r13+17600]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+17600]
	lea r9, QWORD PTR [r13+16896]
	lea rdx, QWORD PTR [r13+17248]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+17248]
	lea r9, QWORD PTR [r13+16544]
	lea rdx, QWORD PTR [r13+16896]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+16896]
	lea r9, QWORD PTR [r13+16192]
	lea rdx, QWORD PTR [r13+16544]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+16896]
	lea r9, QWORD PTR [r13+15840]
	lea rdx, QWORD PTR [r13+16192]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+19360]
	lea r9, QWORD PTR [r13+17248]
	lea rdx, QWORD PTR [r13+16896]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+19712]
	lea r9, QWORD PTR [r13+17600]
	lea rdx, QWORD PTR [r13+19360]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+20064]
	lea r9, QWORD PTR [r13+17952]
	lea rdx, QWORD PTR [r13+17600]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+20416]
	lea r9, QWORD PTR [r13+18304]
	lea rdx, QWORD PTR [r13+17952]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+20768]
	lea r9, QWORD PTR [r13+18656]
	lea rdx, QWORD PTR [r13+20416]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+21120]
	lea r9, QWORD PTR [r13+22176]
	lea rdx, QWORD PTR [r13+20768]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+21472]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+22176]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+21824]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+21472]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+21472]
	lea r9, QWORD PTR [r13+21472]
	lea rdx, QWORD PTR [r13+19008]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+19008]
	lea r9, QWORD PTR [r13+21472]
	lea rdx, QWORD PTR [r13+21120]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
23:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1408]
	vmovdqu64 ymm17, YMMWORD PTR [r11+704]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+18656], ymm19
	add r11, 32
	sub rcx, 1
	jne 23b
	lea r8, QWORD PTR [r13+16544]
	lea r9, QWORD PTR [r13+18656]
	lea rdx, QWORD PTR [r13+1408]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+1408]
	lea r9, QWORD PTR [r13+1408]
	lea rdx, QWORD PTR [r13+16544]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
24:
	vmovdqu64 ymm16, YMMWORD PTR [r11+352]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1056]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+18656], ymm18
	add r11, 32
	sub rcx, 1
	jne 24b
	lea r8, QWORD PTR [r13+19008]
	lea r9, QWORD PTR [r13+18656]
	lea rdx, QWORD PTR [r13+1056]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+352]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+18656]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
25:
	vmovdqu64 ymm16, YMMWORD PTR [r11+16544]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1056]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+352], ymm19
	add r11, 32
	sub rcx, 1
	jne 25b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
26:
	vmovdqu64 ymm16, YMMWORD PTR [r11+18656]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+1056], ymm19
	add r11, 32
	sub rcx, 1
	jne 26b
	lea r8, QWORD PTR [r13+1408]
	lea r9, QWORD PTR [r13+1056]
	lea rdx, QWORD PTR [r13+18656]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+704]
	lea r9, QWORD PTR [r13+21120]
	lea rdx, QWORD PTR [r13+1408]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
27:
	vmovdqu64 ymm16, YMMWORD PTR [r11+18656]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1408]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+2816]
	vmovdqu64 ymm20, YMMWORD PTR [r11+2112]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+704], ymm21
	vmovdqu64 YMMWORD PTR [r11+1408], ymm22
	add r11, 32
	sub rcx, 1
	jne 27b
	lea r8, QWORD PTR [r13+16192]
	lea r9, QWORD PTR [r13+1408]
	lea rdx, QWORD PTR [r13+2816]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+2816]
	lea r9, QWORD PTR [r13+2816]
	lea rdx, QWORD PTR [r13+16192]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
28:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1760]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2464]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+1408], ymm18
	add r11, 32
	sub rcx, 1
	jne 28b
	lea r8, QWORD PTR [r13+19008]
	lea r9, QWORD PTR [r13+1408]
	lea rdx, QWORD PTR [r13+2464]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+1760]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+1408]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
29:
	vmovdqu64 ymm16, YMMWORD PTR [r11+16192]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2464]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+1760], ymm19
	add r11, 32
	sub rcx, 1
	jne 29b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
210:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1408]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1760]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+16192], ymm19
	add r11, 32
	sub rcx, 1
	jne 210b
	lea r8, QWORD PTR [r13+2816]
	lea r9, QWORD PTR [r13+16192]
	lea rdx, QWORD PTR [r13+1408]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+2112]
	lea r9, QWORD PTR [r13+21120]
	lea rdx, QWORD PTR [r13+2816]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
211:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1408]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2816]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+4224]
	vmovdqu64 ymm20, YMMWORD PTR [r11+3520]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+2112], ymm21
	vmovdqu64 YMMWORD PTR [r11+2816], ymm22
	add r11, 32
	sub rcx, 1
	jne 211b
	lea r8, QWORD PTR [r13+16896]
	lea r9, QWORD PTR [r13+2816]
	lea rdx, QWORD PTR [r13+4224]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+4224]
	lea r9, QWORD PTR [r13+4224]
	lea rdx, QWORD PTR [r13+2816]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
212:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3168]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3872]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+16896], ymm18
	add r11, 32
	sub rcx, 1
	jne 212b
	lea r8, QWORD PTR [r13+19008]
	lea r9, QWORD PTR [r13+16896]
	lea rdx, QWORD PTR [r13+3872]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+3168]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+16896]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
213:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2816]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3872]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+3168], ymm19
	add r11, 32
	sub rcx, 1
	jne 213b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
214:
	vmovdqu64 ymm16, YMMWORD PTR [r11+16896]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3168]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+3872], ymm19
	add r11, 32
	sub rcx, 1
	jne 214b
	lea r8, QWORD PTR [r13+4224]
	lea r9, QWORD PTR [r13+3872]
	lea rdx, QWORD PTR [r13+16896]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+3520]
	lea r9, QWORD PTR [r13+21120]
	lea rdx, QWORD PTR [r13+3872]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
215:
	vmovdqu64 ymm16, YMMWORD PTR [r11+16896]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3872]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+5632]
	vmovdqu64 ymm20, YMMWORD PTR [r11+4928]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+3520], ymm21
	vmovdqu64 YMMWORD PTR [r11+3872], ymm22
	add r11, 32
	sub rcx, 1
	jne 215b
	lea r8, QWORD PTR [r13+19360]
	lea r9, QWORD PTR [r13+3872]
	lea rdx, QWORD PTR [r13+5632]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+5632]
	lea r9, QWORD PTR [r13+5632]
	lea rdx, QWORD PTR [r13+3872]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
216:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4576]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5280]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+19360], ymm18
	add r11, 32
	sub rcx, 1
	jne 216b
	lea r8, QWORD PTR [r13+19008]
	lea r9, QWORD PTR [r13+19360]
	lea rdx, QWORD PTR [r13+5280]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+4576]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+19360]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
217:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3872]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5280]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+4576], ymm19
	add r11, 32
	sub rcx, 1
	jne 217b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
218:
	vmovdqu64 ymm16, YMMWORD PTR [r11+19360]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4576]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+5280], ymm19
	add r11, 32
	sub rcx, 1
	jne 218b
	lea r8, QWORD PTR [r13+5632]
	lea r9, QWORD PTR [r13+5280]
	lea rdx, QWORD PTR [r13+19360]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+4928]
	lea r9, QWORD PTR [r13+21120]
	lea rdx, QWORD PTR [r13+5632]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
219:
	vmovdqu64 ymm16, YMMWORD PTR [r11+19360]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5632]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+7040]
	vmovdqu64 ymm20, YMMWORD PTR [r11+6336]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+4928], ymm21
	vmovdqu64 YMMWORD PTR [r11+5632], ymm22
	add r11, 32
	sub rcx, 1
	jne 219b
	lea r8, QWORD PTR [r13+17600]
	lea r9, QWORD PTR [r13+5632]
	lea rdx, QWORD PTR [r13+7040]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+7040]
	lea r9, QWORD PTR [r13+7040]
	lea rdx, QWORD PTR [r13+5632]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
220:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5984]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6688]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+17600], ymm18
	add r11, 32
	sub rcx, 1
	jne 220b
	lea r8, QWORD PTR [r13+19008]
	lea r9, QWORD PTR [r13+17600]
	lea rdx, QWORD PTR [r13+6688]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+5984]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+17600]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
221:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5632]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6688]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+5984], ymm19
	add r11, 32
	sub rcx, 1
	jne 221b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
222:
	vmovdqu64 ymm16, YMMWORD PTR [r11+17600]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5984]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+6688], ymm19
	add r11, 32
	sub rcx, 1
	jne 222b
	lea r8, QWORD PTR [r13+7040]
	lea r9, QWORD PTR [r13+6688]
	lea rdx, QWORD PTR [r13+17600]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+6336]
	lea r9, QWORD PTR [r13+21120]
	lea rdx, QWORD PTR [r13+7040]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
223:
	vmovdqu64 ymm16, YMMWORD PTR [r11+17600]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7040]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+9152]
	vmovdqu64 ymm20, YMMWORD PTR [r11+8448]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+6336], ymm21
	vmovdqu64 YMMWORD PTR [r11+7040], ymm22
	add r11, 32
	sub rcx, 1
	jne 223b
	lea r8, QWORD PTR [r13+17952]
	lea r9, QWORD PTR [r13+7040]
	lea rdx, QWORD PTR [r13+9152]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+9152]
	lea r9, QWORD PTR [r13+9152]
	lea rdx, QWORD PTR [r13+17952]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
224:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8096]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8800]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+7040], ymm18
	add r11, 32
	sub rcx, 1
	jne 224b
	lea r8, QWORD PTR [r13+19008]
	lea r9, QWORD PTR [r13+7040]
	lea rdx, QWORD PTR [r13+8800]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+8096]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+7040]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
225:
	vmovdqu64 ymm16, YMMWORD PTR [r11+17952]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8800]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+8096], ymm19
	add r11, 32
	sub rcx, 1
	jne 225b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
226:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7040]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8096]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+8800], ymm19
	add r11, 32
	sub rcx, 1
	jne 226b
	lea r8, QWORD PTR [r13+9152]
	lea r9, QWORD PTR [r13+8800]
	lea rdx, QWORD PTR [r13+7040]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+8448]
	lea r9, QWORD PTR [r13+21120]
	lea rdx, QWORD PTR [r13+9152]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
227:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7040]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9152]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+10560]
	vmovdqu64 ymm20, YMMWORD PTR [r11+9856]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+8448], ymm21
	vmovdqu64 YMMWORD PTR [r11+9152], ymm22
	add r11, 32
	sub rcx, 1
	jne 227b
	lea r8, QWORD PTR [r13+20416]
	lea r9, QWORD PTR [r13+9152]
	lea rdx, QWORD PTR [r13+10560]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+10560]
	lea r9, QWORD PTR [r13+10560]
	lea rdx, QWORD PTR [r13+20416]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
228:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9504]
	vmovdqu64 ymm17, YMMWORD PTR [r11+10208]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+9152], ymm18
	add r11, 32
	sub rcx, 1
	jne 228b
	lea r8, QWORD PTR [r13+19008]
	lea r9, QWORD PTR [r13+9152]
	lea rdx, QWORD PTR [r13+10208]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+9504]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+9152]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
229:
	vmovdqu64 ymm16, YMMWORD PTR [r11+20416]
	vmovdqu64 ymm17, YMMWORD PTR [r11+10208]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+9504], ymm19
	add r11, 32
	sub rcx, 1
	jne 229b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
230:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9152]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9504]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+20416], ymm19
	add r11, 32
	sub rcx, 1
	jne 230b
	lea r8, QWORD PTR [r13+10560]
	lea r9, QWORD PTR [r13+20416]
	lea rdx, QWORD PTR [r13+9152]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+9856]
	lea r9, QWORD PTR [r13+21120]
	lea rdx, QWORD PTR [r13+10560]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
231:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9152]
	vmovdqu64 ymm17, YMMWORD PTR [r11+10560]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+11968]
	vmovdqu64 ymm20, YMMWORD PTR [r11+11264]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+9856], ymm21
	vmovdqu64 YMMWORD PTR [r11+10560], ymm22
	add r11, 32
	sub rcx, 1
	jne 231b
	lea r8, QWORD PTR [r13+20768]
	lea r9, QWORD PTR [r13+10560]
	lea rdx, QWORD PTR [r13+11968]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+11968]
	lea r9, QWORD PTR [r13+11968]
	lea rdx, QWORD PTR [r13+10560]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
232:
	vmovdqu64 ymm16, YMMWORD PTR [r11+10912]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11616]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+20768], ymm18
	add r11, 32
	sub rcx, 1
	jne 232b
	lea r8, QWORD PTR [r13+19008]
	lea r9, QWORD PTR [r13+20768]
	lea rdx, QWORD PTR [r13+11616]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+10912]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+20768]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
233:
	vmovdqu64 ymm16, YMMWORD PTR [r11+10560]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11616]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+10912], ymm19
	add r11, 32
	sub rcx, 1
	jne 233b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
234:
	vmovdqu64 ymm16, YMMWORD PTR [r11+20768]
	vmovdqu64 ymm17, YMMWORD PTR [r11+10912]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+11616], ymm19
	add r11, 32
	sub rcx, 1
	jne 234b
	lea r8, QWORD PTR [r13+11968]
	lea r9, QWORD PTR [r13+11616]
	lea rdx, QWORD PTR [r13+20768]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+11264]
	lea r9, QWORD PTR [r13+21120]
	lea rdx, QWORD PTR [r13+11616]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
235:
	vmovdqu64 ymm16, YMMWORD PTR [r11+20768]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11616]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+13376]
	vmovdqu64 ymm20, YMMWORD PTR [r11+12672]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+11264], ymm21
	vmovdqu64 YMMWORD PTR [r11+20768], ymm22
	add r11, 32
	sub rcx, 1
	jne 235b
	lea r8, QWORD PTR [r13+22176]
	lea r9, QWORD PTR [r13+20768]
	lea rdx, QWORD PTR [r13+13376]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+13376]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+22176]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
236:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12320]
	vmovdqu64 ymm17, YMMWORD PTR [r11+13024]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+20768], ymm18
	add r11, 32
	sub rcx, 1
	jne 236b
	lea r8, QWORD PTR [r13+19008]
	lea r9, QWORD PTR [r13+20768]
	lea rdx, QWORD PTR [r13+13024]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+12320]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+20768]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
237:
	vmovdqu64 ymm16, YMMWORD PTR [r11+22176]
	vmovdqu64 ymm17, YMMWORD PTR [r11+13024]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+12320], ymm19
	add r11, 32
	sub rcx, 1
	jne 237b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
238:
	vmovdqu64 ymm16, YMMWORD PTR [r11+20768]
	vmovdqu64 ymm17, YMMWORD PTR [r11+12320]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+13024], ymm19
	add r11, 32
	sub rcx, 1
	jne 238b
	lea r8, QWORD PTR [r13+13376]
	lea r9, QWORD PTR [r13+13024]
	lea rdx, QWORD PTR [r13+20768]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+12672]
	lea r9, QWORD PTR [r13+21120]
	lea rdx, QWORD PTR [r13+13376]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
239:
	vmovdqu64 ymm16, YMMWORD PTR [r11+20768]
	vmovdqu64 ymm17, YMMWORD PTR [r11+13376]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+14784]
	vmovdqu64 ymm20, YMMWORD PTR [r11+14080]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+12672], ymm21
	vmovdqu64 YMMWORD PTR [r11+13376], ymm22
	add r11, 32
	sub rcx, 1
	jne 239b
	lea r8, QWORD PTR [r13+21824]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+14784]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+14784]
	lea r9, QWORD PTR [r13+14784]
	lea rdx, QWORD PTR [r13+21824]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
240:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13728]
	vmovdqu64 ymm17, YMMWORD PTR [r11+14432]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+13376], ymm18
	add r11, 32
	sub rcx, 1
	jne 240b
	lea r8, QWORD PTR [r13+19008]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+14432]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+13376]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
241:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21824]
	vmovdqu64 ymm17, YMMWORD PTR [r11+14432]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+13728], ymm19
	add r11, 32
	sub rcx, 1
	jne 241b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
242:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13376]
	vmovdqu64 ymm17, YMMWORD PTR [r11+13728]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+21824], ymm19
	add r11, 32
	sub rcx, 1
	jne 242b
	lea r8, QWORD PTR [r13+14784]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+13376]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+14080]
	lea r9, QWORD PTR [r13+21120]
	lea rdx, QWORD PTR [r13+14784]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
243:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13376]
	vmovdqu64 ymm17, YMMWORD PTR [r11+14784]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+14080], ymm19
	add r11, 32
	sub rcx, 1
	jne 243b
	lea r8, QWORD PTR [r13+7392]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+14784]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+7744]
	lea r9, QWORD PTR [r13+21120]
	lea rdx, QWORD PTR [r13+7392]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+7744]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+15488]
	lea r9, QWORD PTR [r13+21120]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
244:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1760]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+4576]
	vmovdqu64 ymm20, YMMWORD PTR [r11+3168]
	vmovdqu64 ymm21, YMMWORD PTR [r11+14784]
	vmovdqu64 ymm22, YMMWORD PTR [r11+5984]
	vmovdqu64 ymm23, YMMWORD PTR [r11+9504]
	vmovdqu64 ymm24, YMMWORD PTR [r11+8096]
	vmovdqa64 ymm25, ymm16
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm25, ymm25, ymm30
	vpsubq ymm25, ymm25, ymm17
	vmovdqa64 ymm26, ymm19
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm26, ymm26, ymm30
	vpsubq ymm26, ymm26, ymm20
	vmovdqa64 ymm27, ymm21
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm27, ymm27, ymm30
	vpsubq ymm27, ymm27, ymm22
	vmovdqa64 ymm28, ymm23
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm28, ymm28, ymm30
	vpsubq ymm28, ymm28, ymm24
	vmovdqu64 YMMWORD PTR [r11+15488], ymm25
	vmovdqu64 YMMWORD PTR [r11+21120], ymm26
	vmovdqu64 YMMWORD PTR [r11+19008], ymm27
	vmovdqu64 YMMWORD PTR [r11+13376], ymm28
	add r11, 32
	sub rcx, 1
	jne 244b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
245:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12320]
	vmovdqu64 ymm17, YMMWORD PTR [r11+10912]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+7744]
	vmovdqu64 ymm20, YMMWORD PTR [r11+13728]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+21824], ymm21
	vmovdqu64 YMMWORD PTR [r11+14432], ymm22
	add r11, 32
	sub rcx, 1
	jne 245b
	lea r8, QWORD PTR [r13+15488]
	lea r9, QWORD PTR [r13+21120]
	lea rdx, QWORD PTR [r13+20768]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+20768]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+13024]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+22176]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+22176]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+11616]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+11968]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+11968]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+21824]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+21824]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+13376]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13376]
	lea r9, QWORD PTR [r13+21120]
	lea rdx, QWORD PTR [r13+19008]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13376]
	lea r9, QWORD PTR [r13+15488]
	lea rdx, QWORD PTR [r13+21120]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+20768]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+15488]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+11968]
	lea rdx, QWORD PTR [r13+21824]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+22176]
	lea r9, QWORD PTR [r13+14432]
	lea rdx, QWORD PTR [r13+11968]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+11616]
	lea r9, QWORD PTR [r13+14432]
	lea rdx, QWORD PTR [r13+22176]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+22176]
	lea r9, QWORD PTR [r13+22176]
	lea rdx, QWORD PTR [r13+14432]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+22176]
	lea rdx, QWORD PTR [r13+13024]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
246:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2112]
	vmovdqu64 ymm17, YMMWORD PTR [r11+704]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+20768], ymm19
	add r11, 32
	sub rcx, 1
	jne 246b
	lea r8, QWORD PTR [r13+19008]
	lea r9, QWORD PTR [r13+20768]
	lea rdx, QWORD PTR [r13+2112]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+2112]
	lea r9, QWORD PTR [r13+2112]
	lea rdx, QWORD PTR [r13+20768]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
247:
	vmovdqu64 ymm16, YMMWORD PTR [r11+352]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1760]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+19008], ymm18
	add r11, 32
	sub rcx, 1
	jne 247b
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+1760]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+352]
	lea rdx, QWORD PTR [r13+19008]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
248:
	vmovdqu64 ymm16, YMMWORD PTR [r11+20768]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1760]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+352], ymm19
	add r11, 32
	sub rcx, 1
	jne 248b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
249:
	vmovdqu64 ymm16, YMMWORD PTR [r11+19008]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+1760], ymm19
	add r11, 32
	sub rcx, 1
	jne 249b
	lea r8, QWORD PTR [r13+2112]
	lea r9, QWORD PTR [r13+1760]
	lea rdx, QWORD PTR [r13+19008]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+704]
	lea rdx, QWORD PTR [r13+2112]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
250:
	vmovdqu64 ymm16, YMMWORD PTR [r11+19008]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2112]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+4928]
	vmovdqu64 ymm20, YMMWORD PTR [r11+3520]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+704], ymm21
	vmovdqu64 YMMWORD PTR [r11+2112], ymm22
	add r11, 32
	sub rcx, 1
	jne 250b
	lea r8, QWORD PTR [r13+21120]
	lea r9, QWORD PTR [r13+2112]
	lea rdx, QWORD PTR [r13+4928]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+4928]
	lea r9, QWORD PTR [r13+4928]
	lea rdx, QWORD PTR [r13+2112]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
251:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3168]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4576]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+21120], ymm18
	add r11, 32
	sub rcx, 1
	jne 251b
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+21120]
	lea rdx, QWORD PTR [r13+4576]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+3168]
	lea rdx, QWORD PTR [r13+21120]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
252:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2112]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4576]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+3168], ymm19
	add r11, 32
	sub rcx, 1
	jne 252b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
253:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21120]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3168]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+2112], ymm19
	add r11, 32
	sub rcx, 1
	jne 253b
	lea r8, QWORD PTR [r13+4928]
	lea r9, QWORD PTR [r13+2112]
	lea rdx, QWORD PTR [r13+21120]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+3520]
	lea rdx, QWORD PTR [r13+4928]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
254:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21120]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4928]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+7392]
	vmovdqu64 ymm20, YMMWORD PTR [r11+6336]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+3520], ymm21
	vmovdqu64 YMMWORD PTR [r11+4928], ymm22
	add r11, 32
	sub rcx, 1
	jne 254b
	lea r8, QWORD PTR [r13+15488]
	lea r9, QWORD PTR [r13+4928]
	lea rdx, QWORD PTR [r13+7392]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+7392]
	lea r9, QWORD PTR [r13+7392]
	lea rdx, QWORD PTR [r13+4928]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
255:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5984]
	vmovdqu64 ymm17, YMMWORD PTR [r11+14784]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+15488], ymm18
	add r11, 32
	sub rcx, 1
	jne 255b
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+15488]
	lea rdx, QWORD PTR [r13+14784]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+5984]
	lea rdx, QWORD PTR [r13+15488]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
256:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4928]
	vmovdqu64 ymm17, YMMWORD PTR [r11+14784]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+5984], ymm19
	add r11, 32
	sub rcx, 1
	jne 256b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
257:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15488]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5984]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+14784], ymm19
	add r11, 32
	sub rcx, 1
	jne 257b
	lea r8, QWORD PTR [r13+7392]
	lea r9, QWORD PTR [r13+14784]
	lea rdx, QWORD PTR [r13+15488]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+6336]
	lea rdx, QWORD PTR [r13+14784]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
258:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15488]
	vmovdqu64 ymm17, YMMWORD PTR [r11+14784]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+9856]
	vmovdqu64 ymm20, YMMWORD PTR [r11+8448]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+6336], ymm21
	vmovdqu64 YMMWORD PTR [r11+15488], ymm22
	add r11, 32
	sub rcx, 1
	jne 258b
	lea r8, QWORD PTR [r13+21824]
	lea r9, QWORD PTR [r13+15488]
	lea rdx, QWORD PTR [r13+9856]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+9856]
	lea r9, QWORD PTR [r13+9856]
	lea rdx, QWORD PTR [r13+21824]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
259:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8096]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9504]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+15488], ymm18
	add r11, 32
	sub rcx, 1
	jne 259b
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+15488]
	lea rdx, QWORD PTR [r13+9504]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+8096]
	lea rdx, QWORD PTR [r13+15488]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
260:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21824]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9504]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+8096], ymm19
	add r11, 32
	sub rcx, 1
	jne 260b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
261:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15488]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8096]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+9504], ymm19
	add r11, 32
	sub rcx, 1
	jne 261b
	lea r8, QWORD PTR [r13+9856]
	lea r9, QWORD PTR [r13+9504]
	lea rdx, QWORD PTR [r13+15488]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+8448]
	lea rdx, QWORD PTR [r13+9856]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
262:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15488]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9856]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+12672]
	vmovdqu64 ymm20, YMMWORD PTR [r11+11264]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+8448], ymm21
	vmovdqu64 YMMWORD PTR [r11+9856], ymm22
	add r11, 32
	sub rcx, 1
	jne 262b
	lea r8, QWORD PTR [r13+11968]
	lea r9, QWORD PTR [r13+9856]
	lea rdx, QWORD PTR [r13+12672]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+12672]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+11968]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
263:
	vmovdqu64 ymm16, YMMWORD PTR [r11+10912]
	vmovdqu64 ymm17, YMMWORD PTR [r11+12320]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+9856], ymm18
	add r11, 32
	sub rcx, 1
	jne 263b
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+9856]
	lea rdx, QWORD PTR [r13+12320]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+10912]
	lea rdx, QWORD PTR [r13+9856]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
264:
	vmovdqu64 ymm16, YMMWORD PTR [r11+11968]
	vmovdqu64 ymm17, YMMWORD PTR [r11+12320]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+10912], ymm19
	add r11, 32
	sub rcx, 1
	jne 264b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
265:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9856]
	vmovdqu64 ymm17, YMMWORD PTR [r11+10912]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+11968], ymm19
	add r11, 32
	sub rcx, 1
	jne 265b
	lea r8, QWORD PTR [r13+12672]
	lea r9, QWORD PTR [r13+11968]
	lea rdx, QWORD PTR [r13+9856]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+11264]
	lea rdx, QWORD PTR [r13+12672]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
266:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9856]
	vmovdqu64 ymm17, YMMWORD PTR [r11+12672]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+15136]
	vmovdqu64 ymm20, YMMWORD PTR [r11+14080]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+11264], ymm21
	vmovdqu64 YMMWORD PTR [r11+12672], ymm22
	add r11, 32
	sub rcx, 1
	jne 266b
	lea r8, QWORD PTR [r13+11616]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+15136]
	lea rdx, QWORD PTR [r13+11616]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
267:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13728]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7744]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+12672], ymm18
	add r11, 32
	sub rcx, 1
	jne 267b
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+7744]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+13728]
	lea rdx, QWORD PTR [r13+12672]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
268:
	vmovdqu64 ymm16, YMMWORD PTR [r11+11616]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7744]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+14432], ymm19
	add r11, 32
	sub rcx, 1
	jne 268b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
269:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12672]
	vmovdqu64 ymm17, YMMWORD PTR [r11+14432]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+7744], ymm19
	add r11, 32
	sub rcx, 1
	jne 269b
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+7744]
	lea rdx, QWORD PTR [r13+12672]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+14080]
	lea rdx, QWORD PTR [r13+7744]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
270:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12672]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7744]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+14080], ymm19
	add r11, 32
	sub rcx, 1
	jne 270b
	lea r8, QWORD PTR [r13+21472]
	lea r9, QWORD PTR [r13+22176]
	lea rdx, QWORD PTR [r13+7744]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
271:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3168]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+10912]
	vmovdqu64 ymm20, YMMWORD PTR [r11+8096]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+21472], ymm21
	vmovdqu64 YMMWORD PTR [r11+22176], ymm22
	add r11, 32
	sub rcx, 1
	jne 271b
	lea r8, QWORD PTR [r13+21472]
	lea r9, QWORD PTR [r13+22176]
	lea rdx, QWORD PTR [r13+12672]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+12672]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+13024]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
272:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3520]
	vmovdqu64 ymm17, YMMWORD PTR [r11+704]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+11616], ymm19
	add r11, 32
	sub rcx, 1
	jne 272b
	lea r8, QWORD PTR [r13+11616]
	lea r9, QWORD PTR [r13+22176]
	lea rdx, QWORD PTR [r13+3520]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+3520]
	lea r9, QWORD PTR [r13+3520]
	lea rdx, QWORD PTR [r13+22176]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
273:
	vmovdqu64 ymm16, YMMWORD PTR [r11+352]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3168]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+11616], ymm18
	add r11, 32
	sub rcx, 1
	jne 273b
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+11616]
	lea rdx, QWORD PTR [r13+3168]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+352]
	lea rdx, QWORD PTR [r13+11616]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
274:
	vmovdqu64 ymm16, YMMWORD PTR [r11+22176]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3168]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+352], ymm19
	add r11, 32
	sub rcx, 1
	jne 274b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
275:
	vmovdqu64 ymm16, YMMWORD PTR [r11+11616]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+3168], ymm19
	add r11, 32
	sub rcx, 1
	jne 275b
	lea r8, QWORD PTR [r13+3520]
	lea r9, QWORD PTR [r13+3168]
	lea rdx, QWORD PTR [r13+11616]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+704]
	lea rdx, QWORD PTR [r13+3520]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
276:
	vmovdqu64 ymm16, YMMWORD PTR [r11+11616]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3520]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+11264]
	vmovdqu64 ymm20, YMMWORD PTR [r11+8448]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+704], ymm21
	vmovdqu64 YMMWORD PTR [r11+3520], ymm22
	add r11, 32
	sub rcx, 1
	jne 276b
	lea r8, QWORD PTR [r13+3520]
	lea r9, QWORD PTR [r13+21472]
	lea rdx, QWORD PTR [r13+11264]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+11264]
	lea r9, QWORD PTR [r13+11264]
	lea rdx, QWORD PTR [r13+21472]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
277:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8096]
	vmovdqu64 ymm17, YMMWORD PTR [r11+10912]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+3520], ymm18
	add r11, 32
	sub rcx, 1
	jne 277b
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+3520]
	lea rdx, QWORD PTR [r13+10912]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+8096]
	lea rdx, QWORD PTR [r13+3520]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
278:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21472]
	vmovdqu64 ymm17, YMMWORD PTR [r11+10912]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+8096], ymm19
	add r11, 32
	sub rcx, 1
	jne 278b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
279:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3520]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8096]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+21472], ymm19
	add r11, 32
	sub rcx, 1
	jne 279b
	lea r8, QWORD PTR [r13+11264]
	lea r9, QWORD PTR [r13+21472]
	lea rdx, QWORD PTR [r13+3520]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+8448]
	lea rdx, QWORD PTR [r13+11264]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
280:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3520]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11264]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+8448], ymm19
	add r11, 32
	sub rcx, 1
	jne 280b
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+5984]
	lea rdx, QWORD PTR [r13+11264]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+6336]
	lea rdx, QWORD PTR [r13+5984]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+14432]
	lea rdx, QWORD PTR [r13+6336]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+14080]
	lea rdx, QWORD PTR [r13+13024]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+7744]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+14080]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
281:
	vmovdqu64 ymm16, YMMWORD PTR [r11+11264]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+6336]
	vmovdqu64 ymm20, YMMWORD PTR [r11+8096]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+12672], ymm21
	vmovdqu64 YMMWORD PTR [r11+7744], ymm22
	add r11, 32
	sub rcx, 1
	jne 281b
	lea r8, QWORD PTR [r13+12672]
	lea r9, QWORD PTR [r13+7744]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+15136]
	lea rdx, QWORD PTR [r13+14432]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+15136]
	lea rdx, QWORD PTR [r13+3520]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
282:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5984]
	vmovdqu64 ymm17, YMMWORD PTR [r11+704]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+21472], ymm19
	add r11, 32
	sub rcx, 1
	jne 282b
	lea r8, QWORD PTR [r13+21472]
	lea r9, QWORD PTR [r13+7744]
	lea rdx, QWORD PTR [r13+5984]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+5984]
	lea r9, QWORD PTR [r13+5984]
	lea rdx, QWORD PTR [r13+7744]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
283:
	vmovdqu64 ymm16, YMMWORD PTR [r11+352]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11264]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+21472], ymm18
	add r11, 32
	sub rcx, 1
	jne 283b
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+21472]
	lea rdx, QWORD PTR [r13+11264]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+352]
	lea rdx, QWORD PTR [r13+21472]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
284:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7744]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11264]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+352], ymm19
	add r11, 32
	sub rcx, 1
	jne 284b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
285:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21472]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+11264], ymm19
	add r11, 32
	sub rcx, 1
	jne 285b
	lea r8, QWORD PTR [r13+5984]
	lea r9, QWORD PTR [r13+11264]
	lea rdx, QWORD PTR [r13+21472]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+3520]
	lea r9, QWORD PTR [r13+704]
	lea rdx, QWORD PTR [r13+5984]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
286:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21472]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5984]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+13024]
	vmovdqu64 ymm20, YMMWORD PTR [r11+8448]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+704], ymm21
	vmovdqu64 YMMWORD PTR [r11+5984], ymm22
	add r11, 32
	sub rcx, 1
	jne 286b
	lea r8, QWORD PTR [r13+5984]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+13024]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+13024]
	lea rdx, QWORD PTR [r13+12672]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
287:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8096]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6336]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+5984], ymm18
	add r11, 32
	sub rcx, 1
	jne 287b
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+5984]
	lea rdx, QWORD PTR [r13+6336]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+8096]
	lea rdx, QWORD PTR [r13+5984]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
288:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12672]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6336]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+14432], ymm19
	add r11, 32
	sub rcx, 1
	jne 288b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
289:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5984]
	vmovdqu64 ymm17, YMMWORD PTR [r11+14432]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+12672], ymm19
	add r11, 32
	sub rcx, 1
	jne 289b
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+5984]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+3520]
	lea r9, QWORD PTR [r13+8448]
	lea rdx, QWORD PTR [r13+13024]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
290:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5984]
	vmovdqu64 ymm17, YMMWORD PTR [r11+13024]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+8448], ymm19
	add r11, 32
	sub rcx, 1
	jne 290b
	lea r8, QWORD PTR [r13+14080]
	lea r9, QWORD PTR [r13+15136]
	lea rdx, QWORD PTR [r13+13024]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
291:
	vmovdqu64 ymm16, YMMWORD PTR [r11+14432]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+8448]
	vmovdqu64 ymm20, YMMWORD PTR [r11+704]
	vmovdqa64 ymm21, ymm16
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm17
	vmovdqa64 ymm22, ymm19
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm20
	vmovdqu64 YMMWORD PTR [r11+15136], ymm21
	vmovdqu64 YMMWORD PTR [r11+14080], ymm22
	add r11, 32
	sub rcx, 1
	jne 291b
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+15136]
	lea rdx, QWORD PTR [r13+5984]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+14080]
	lea r9, QWORD PTR [r13+14080]
	lea rdx, QWORD PTR [r13+3520]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
292:
	vmovdqu64 ymm16, YMMWORD PTR [r11+14432]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15136]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+12672], ymm19
	add r11, 32
	sub rcx, 1
	jne 292b
	lea r8, QWORD PTR [r13+5984]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+14432]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
293:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3520]
	vmovdqu64 ymm17, YMMWORD PTR [r11+14432]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+12672], ymm19
	add r11, 32
	sub rcx, 1
	jne 293b
	lea r8, QWORD PTR [r13+8448]
	lea r9, QWORD PTR [r13+15136]
	lea rdx, QWORD PTR [r13+14432]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+5984]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+12672]
	lea r9, QWORD PTR [r13+14080]
	lea rdx, QWORD PTR [r13+5984]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
294:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15136]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5984]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+14080], ymm18
	add r11, 32
	sub rcx, 1
	jne 294b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
295:
	vmovdqu64 ymm16, YMMWORD PTR [r11+14080]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15136]
	vpxorq ymm18, ymm18, ymm18
	vpsllq ymm30, ymm16, 1
	vpaddq ymm18, ymm18, ymm30
	vpsllq ymm30, ymm17, 1
	vpaddq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+5984], ymm18
	add r11, 32
	sub rcx, 1
	jne 295b
	lea r8, QWORD PTR [r13+8448]
	lea r9, QWORD PTR [r13+5984]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+12672]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+8448]
	call {vg_p521_mul_ca_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
296:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15136]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8448]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+5984], ymm19
	add r11, 32
	sub rcx, 1
	jne 296b
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+14080]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+8448]
	lea r9, QWORD PTR [r13+352]
	lea rdx, QWORD PTR [r13+14432]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
297:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15136]
	vmovdqu64 ymm17, YMMWORD PTR [r11+14432]
	vpxorq ymm18, ymm18, ymm18
	vpsllq ymm30, ymm16, 2
	vpaddq ymm18, ymm18, ymm30
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r11+352], ymm18
	add r11, 32
	sub rcx, 1
	jne 297b
	lea r8, QWORD PTR [r13+8448]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+14080]
	lea r9, QWORD PTR [r13+5984]
	lea rdx, QWORD PTR [r13+8448]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+704]
	lea rdx, QWORD PTR [r13+5984]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
298:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8448]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5984]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vpxorq ymm19, ymm19, ymm19
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19, ymm19, ymm30
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+704], ymm19
	add r11, 32
	sub rcx, 1
	jne 298b
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+5984]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
299:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5984]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+13024], ymm17
	add r11, 32
	sub rcx, 1
	jne 299b
	lea r8, QWORD PTR [r13+5984]
	lea r9, QWORD PTR [r13+13024]
	lea rdx, QWORD PTR [r13+12672]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2100:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12672]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+8448], ymm17
	add r11, 32
	sub rcx, 1
	jne 2100b
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+8448]
	lea rdx, QWORD PTR [r13+12672]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+5984]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+13024]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+12672]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+5984]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+5984]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+8448]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+5984]
	lea r9, QWORD PTR [r13+352]
	lea rdx, QWORD PTR [r13+12672]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+8448]
	lea r9, QWORD PTR [r13+704]
	lea rdx, QWORD PTR [r13+5984]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2101:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12672]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5984]
	vpermq ymm18, ymm16, 57
	vpermq ymm19, ymm17, 57
	vmovdqu64 YMMWORD PTR [r11+8448], ymm18
	vmovdqu64 YMMWORD PTR [r11+704], ymm19
	add r11, 32
	sub rcx, 1
	jne 2101b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2102:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8448]
	vmovdqu64 ymm17, YMMWORD PTR [r11+12672]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+352], ymm19
	add r11, 32
	sub rcx, 1
	jne 2102b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2103:
	vmovdqu64 ymm16, YMMWORD PTR [r11+352]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+15136], ymm17
	add r11, 32
	sub rcx, 1
	jne 2103b
	lea r8, QWORD PTR [r13+352]
	lea r9, QWORD PTR [r13+15136]
	lea rdx, QWORD PTR [r13+14080]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [r13+14080]
	lea r9, QWORD PTR [r13+14080]
	lea rdx, QWORD PTR [r13+352]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+352]
	lea r9, QWORD PTR [r13+14080]
	lea rdx, QWORD PTR [r13+14432]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2104:
	vmovdqu64 ymm16, YMMWORD PTR [r11+704]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5984]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+3520], ymm19
	add r11, 32
	sub rcx, 1
	jne 2104b
	lea r8, QWORD PTR [r13+3520]
	lea r9, QWORD PTR [r13+15136]
	lea rdx, QWORD PTR [r13+704]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [r13+704]
	lea r9, QWORD PTR [r13+704]
	lea rdx, QWORD PTR [r13+3520]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2105:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12672]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8448]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+15136], ymm18
	add r11, 32
	sub rcx, 1
	jne 2105b
	lea r8, QWORD PTR [r13+352]
	lea r9, QWORD PTR [r13+15136]
	lea rdx, QWORD PTR [r13+8448]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+12672]
	lea r9, QWORD PTR [r13+352]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2106:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3520]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8448]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+12672], ymm19
	add r11, 32
	sub rcx, 1
	jne 2106b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2107:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15136]
	vmovdqu64 ymm17, YMMWORD PTR [r11+12672]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+8448], ymm19
	add r11, 32
	sub rcx, 1
	jne 2107b
	lea r8, QWORD PTR [r13+704]
	lea r9, QWORD PTR [r13+8448]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+5984]
	lea r9, QWORD PTR [r13+14432]
	lea rdx, QWORD PTR [r13+8448]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2108:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15136]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8448]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqu64 ymm19, YMMWORD PTR [r11+12672]
	vmovdqa64 ymm20, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20, ymm20, ymm30
	vpsubq ymm20, ymm20, ymm17
	vpermq ymm21, ymm19, 78
	vmovdqu64 YMMWORD PTR [r11+5984], ymm20
	vmovdqu64 YMMWORD PTR [r11+15136], ymm21
	add r11, 32
	sub rcx, 1
	jne 2108b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2109:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5984]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15136]
	vmovdqu64 ymm18, YMMWORD PTR [r11+12672]
	vmovdqu64 ymm19, YMMWORD PTR [r11]
	vpermq ymm20, ymm16, 78
	vmovdqa64 ymm21, ymm17
	vpermq ymm30, ymm19, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm18
	vmovdqu64 YMMWORD PTR [r11+8448], ymm20
	vmovdqu64 YMMWORD PTR [r11+14432], ymm21
	add r11, 32
	sub rcx, 1
	jne 2109b
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+14432]
	lea rdx, QWORD PTR [r13+704]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+704]
	lea r9, QWORD PTR [r13+14432]
	lea rdx, QWORD PTR [r13+3520]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2110:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8448]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5984]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+352], ymm19
	add r11, 32
	sub rcx, 1
	jne 2110b
	lea r8, QWORD PTR [r13+352]
	lea r9, QWORD PTR [r13+352]
	lea rdx, QWORD PTR [r13+8448]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2111:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12672]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15136]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+6336], ymm18
	add r11, 32
	sub rcx, 1
	jne 2111b
	lea r8, QWORD PTR [r13+704]
	lea r9, QWORD PTR [r13+6336]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+704]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+6336]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2112:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8448]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15136]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+12672], ymm19
	add r11, 32
	sub rcx, 1
	jne 2112b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2113:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6336]
	vmovdqu64 ymm17, YMMWORD PTR [r11+12672]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+15136], ymm19
	add r11, 32
	sub rcx, 1
	jne 2113b
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+352]
	lea rdx, QWORD PTR [r13+6336]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+3520]
	lea r9, QWORD PTR [r13+5984]
	lea rdx, QWORD PTR [r13+352]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2114:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6336]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+3520], ymm19
	add r11, 32
	sub rcx, 1
	jne 2114b
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+14080]
	lea rdx, QWORD PTR [r13+352]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+352]
	lea r9, QWORD PTR [r13+14432]
	lea rdx, QWORD PTR [r13+14080]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+14080]
	lea r9, QWORD PTR [r13+14080]
	lea rdx, QWORD PTR [r13+14432]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+14080]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+352]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+14080]
	lea rdx, QWORD PTR [r13+12672]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+3520]
	lea rdx, QWORD PTR [r13+14432]
	call {vg_p521_carry_ifma}
	mov rax, QWORD PTR [r13+352]
	mov QWORD PTR [r13+0], rax
	mov rax, QWORD PTR [r13+14432]
	mov QWORD PTR [r13+8], rax
	mov rax, QWORD PTR [r13+12672]
	mov QWORD PTR [r13+16], rax
	mov QWORD PTR [r13+24], 0
	mov rax, QWORD PTR [r13+384]
	mov QWORD PTR [r13+32], rax
	mov rax, QWORD PTR [r13+14464]
	mov QWORD PTR [r13+40], rax
	mov rax, QWORD PTR [r13+12704]
	mov QWORD PTR [r13+48], rax
	mov QWORD PTR [r13+56], 0
	mov rax, QWORD PTR [r13+416]
	mov QWORD PTR [r13+64], rax
	mov rax, QWORD PTR [r13+14496]
	mov QWORD PTR [r13+72], rax
	mov rax, QWORD PTR [r13+12736]
	mov QWORD PTR [r13+80], rax
	mov QWORD PTR [r13+88], 0
	mov rax, QWORD PTR [r13+448]
	mov QWORD PTR [r13+96], rax
	mov rax, QWORD PTR [r13+14528]
	mov QWORD PTR [r13+104], rax
	mov rax, QWORD PTR [r13+12768]
	mov QWORD PTR [r13+112], rax
	mov QWORD PTR [r13+120], 0
	mov rax, QWORD PTR [r13+480]
	mov QWORD PTR [r13+128], rax
	mov rax, QWORD PTR [r13+14560]
	mov QWORD PTR [r13+136], rax
	mov rax, QWORD PTR [r13+12800]
	mov QWORD PTR [r13+144], rax
	mov QWORD PTR [r13+152], 0
	mov rax, QWORD PTR [r13+512]
	mov QWORD PTR [r13+160], rax
	mov rax, QWORD PTR [r13+14592]
	mov QWORD PTR [r13+168], rax
	mov rax, QWORD PTR [r13+12832]
	mov QWORD PTR [r13+176], rax
	mov QWORD PTR [r13+184], 0
	mov rax, QWORD PTR [r13+544]
	mov QWORD PTR [r13+192], rax
	mov rax, QWORD PTR [r13+14624]
	mov QWORD PTR [r13+200], rax
	mov rax, QWORD PTR [r13+12864]
	mov QWORD PTR [r13+208], rax
	mov QWORD PTR [r13+216], 0
	mov rax, QWORD PTR [r13+576]
	mov QWORD PTR [r13+224], rax
	mov rax, QWORD PTR [r13+14656]
	mov QWORD PTR [r13+232], rax
	mov rax, QWORD PTR [r13+12896]
	mov QWORD PTR [r13+240], rax
	mov QWORD PTR [r13+248], 0
	mov rax, QWORD PTR [r13+608]
	mov QWORD PTR [r13+256], rax
	mov rax, QWORD PTR [r13+14688]
	mov QWORD PTR [r13+264], rax
	mov rax, QWORD PTR [r13+12928]
	mov QWORD PTR [r13+272], rax
	mov QWORD PTR [r13+280], 0
	mov rax, QWORD PTR [r13+640]
	mov QWORD PTR [r13+288], rax
	mov rax, QWORD PTR [r13+14720]
	mov QWORD PTR [r13+296], rax
	mov rax, QWORD PTR [r13+12960]
	mov QWORD PTR [r13+304], rax
	mov QWORD PTR [r13+312], 0
	mov rax, QWORD PTR [r13+672]
	mov QWORD PTR [r13+320], rax
	mov rax, QWORD PTR [r13+14752]
	mov QWORD PTR [r13+328], rax
	mov rax, QWORD PTR [r13+12992]
	mov QWORD PTR [r13+336], rax
	mov QWORD PTR [r13+344], 0
	vmovdqu64 ymm0, YMMWORD PTR [r13+0]
	vmovdqu64 ymm1, YMMWORD PTR [r13+32]
	vmovdqu64 ymm2, YMMWORD PTR [r13+64]
	vmovdqu64 ymm3, YMMWORD PTR [r13+96]
	vmovdqu64 ymm4, YMMWORD PTR [r13+128]
	vmovdqu64 ymm5, YMMWORD PTR [r13+160]
	vmovdqu64 ymm6, YMMWORD PTR [r13+192]
	vmovdqu64 ymm7, YMMWORD PTR [r13+224]
	vmovdqu64 ymm8, YMMWORD PTR [r13+256]
	vmovdqu64 ymm9, YMMWORD PTR [r13+288]
	vmovdqu64 ymm10, YMMWORD PTR [r13+320]
	mov r10, rdi
	add r10, 2560
	mov rsp, r14
	call {vg_p521_words_ifma}
	add rdi, 1072
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 920
	xor eax, eax
	cmp rax, -1
	adc rsi, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -920
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rsi, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rsi
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1072
	add rdi, 1144
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 920
	xor eax, eax
	cmp rax, -1
	adc rsi, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -920
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rsi, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rsi
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1144
	add rdi, 1216
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	xor eax, eax
	cmp rax, -1
	adc rsi, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rsi, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rsi
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1216
	mov esi, 1072
	mov edx, 1072
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov esi, 1144
	mov edx, 1144
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov esi, 1216
	mov edx, 1216
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rbx, QWORD PTR [rdi+2152]
	mov r12, QWORD PTR [rdi+2168]
	mov r13, QWORD PTR [rdi+2176]
	mov r14, QWORD PTR [rdi+2184]
	mov r15, QWORD PTR [rdi+2192]
	ret
	.p2align 6
vg_bench_bc_point:
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	mov rdx, rcx
	add rdx, 1
	and rcx, 44
	add rax, rcx
	mov rcx, rax
	shl rcx, 1
	add rcx, rax
	shl rcx, 2
	add rcx, rdx
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+3024]
	and rcx, 7
	shr rax, cl
	and rax, 1365
	mov rdx, rax
	shr rdx, 1
	or rax, rdx
	and rax, 819
	mov rdx, rax
	shr rdx, 2
	or rax, rdx
	and rax, 3855
	mov rdx, rax
	shr rdx, 4
	or rax, rdx
	and rax, 255
	mov rdx, rax
	shr rdx, 5
	sub rdx, 1
	mov r9, rdx
	and rdx, 31
	and rax, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	sub rax, 44
	sbb rcx, rcx
	and rcx, 44
	add rax, rcx
	mov ecx, 4608
	mul rcx
	lea rdx, [rip + {VG_P521_HCOMB6}]
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov r11, rdi
	add r11, 7232
	mov ecx, 9
20:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+576]
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 20b
	mov rdx, rdi
	add rdx, 7232
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+2880], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+2944], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+2960], zmm0
	vzeroupper
	mov rdx, rdi
	add rdx, 2880
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm26, YMMWORD PTR [r10+176]
	vmovdqu64 ymm27, YMMWORD PTR [r10+64]
	vmovdqu64 ymm28, YMMWORD PTR [r10+96]
	vpandq ymm27, ymm27, ymm26
	vpandq ymm28, ymm28, ymm26
	vpbroadcastq ymm0, QWORD PTR [rdx+6]
	vpbroadcastq ymm17, QWORD PTR [rdx+78]
	vpternlogq ymm0, ymm17, ymm29, 216
	vpsrlq ymm0, ymm0, 7
	vpandq ymm0, ymm0, ymm28
	vpbroadcastq ymm1, QWORD PTR [rdx+12]
	vpbroadcastq ymm17, QWORD PTR [rdx+84]
	vpternlogq ymm1, ymm17, ymm29, 216
	vpsrlq ymm1, ymm1, 7
	vpandq ymm1, ymm1, ymm27
	vpbroadcastq ymm2, QWORD PTR [rdx+18]
	vpbroadcastq ymm17, QWORD PTR [rdx+90]
	vpternlogq ymm2, ymm17, ymm29, 216
	vpsrlq ymm2, ymm2, 6
	vpandq ymm2, ymm2, ymm28
	vpbroadcastq ymm3, QWORD PTR [rdx+24]
	vpbroadcastq ymm17, QWORD PTR [rdx+96]
	vpternlogq ymm3, ymm17, ymm29, 216
	vpsrlq ymm3, ymm3, 6
	vpandq ymm3, ymm3, ymm27
	vpbroadcastq ymm4, QWORD PTR [rdx+30]
	vpbroadcastq ymm17, QWORD PTR [rdx+102]
	vpternlogq ymm4, ymm17, ymm29, 216
	vpsrlq ymm4, ymm4, 5
	vpandq ymm4, ymm4, ymm27
	vpbroadcastq ymm5, QWORD PTR [rdx+36]
	vpbroadcastq ymm17, QWORD PTR [rdx+108]
	vpternlogq ymm5, ymm17, ymm29, 216
	vpsrlq ymm5, ymm5, 4
	vpandq ymm5, ymm5, ymm28
	vpbroadcastq ymm6, QWORD PTR [rdx+42]
	vpbroadcastq ymm17, QWORD PTR [rdx+114]
	vpternlogq ymm6, ymm17, ymm29, 216
	vpsrlq ymm6, ymm6, 4
	vpandq ymm6, ymm6, ymm27
	vpbroadcastq ymm7, QWORD PTR [rdx+48]
	vpbroadcastq ymm17, QWORD PTR [rdx+120]
	vpternlogq ymm7, ymm17, ymm29, 216
	vpsrlq ymm7, ymm7, 3
	vpandq ymm7, ymm7, ymm27
	vpbroadcastq ymm8, QWORD PTR [rdx+54]
	vpbroadcastq ymm17, QWORD PTR [rdx+126]
	vpternlogq ymm8, ymm17, ymm29, 216
	vpsrlq ymm8, ymm8, 2
	vpandq ymm8, ymm8, ymm28
	vpbroadcastq ymm9, QWORD PTR [rdx+60]
	vpbroadcastq ymm17, QWORD PTR [rdx+132]
	vpternlogq ymm9, ymm17, ymm29, 216
	vpsrlq ymm9, ymm9, 2
	vpbroadcastq ymm18, QWORD PTR [rdx]
	vpbroadcastq ymm17, QWORD PTR [rdx+72]
	vpternlogq ymm18, ymm17, ymm29, 216
	vpsllq ymm18, ymm18, 39
	vpaddq ymm9, ymm9, ymm18
	vpandq ymm9, ymm9, ymm27
	vpbroadcastq ymm10, QWORD PTR [rdx+1]
	vpbroadcastq ymm17, QWORD PTR [rdx+73]
	vpternlogq ymm10, ymm17, ymm29, 216
	vpsrlq ymm10, ymm10, 0
	vpandq ymm10, ymm10, ymm27
	vmovq xmm30, r9
	vpermq ymm30, ymm30, 81
	vpternlogq ymm0, ymm30, ymm28, 120
	vpternlogq ymm1, ymm30, ymm27, 120
	vpternlogq ymm2, ymm30, ymm28, 120
	vpternlogq ymm3, ymm30, ymm27, 120
	vpternlogq ymm4, ymm30, ymm27, 120
	vpternlogq ymm5, ymm30, ymm28, 120
	vpternlogq ymm6, ymm30, ymm27, 120
	vpternlogq ymm7, ymm30, ymm27, 120
	vpternlogq ymm8, ymm30, ymm28, 120
	vpternlogq ymm9, ymm30, ymm27, 120
	vpternlogq ymm10, ymm30, ymm27, 120
	ret
"#,
        VG_P521_ECDH_IFMA = sym crate::consts::VG_P521_ECDH_IFMA,
        VG_P521_HCOMB6 = sym crate::consts::VG_P521_HCOMB6,
        vg_p521_carry_ifma = sym crate::ecdh_p521::vg_p521_carry_ifma::vg_p521_carry_ifma,
        vg_p521_mul_ca_cb_ifma = sym crate::ecdh_p521::vg_p521_mul_ca_cb_ifma::vg_p521_mul_ca_cb_ifma,
        vg_p521_mul_ca_ifma = sym crate::ecdh_p521::vg_p521_mul_ca_ifma::vg_p521_mul_ca_ifma,
        vg_p521_mul_cb_ifma = sym crate::ecdh_p521::vg_p521_mul_cb_ifma::vg_p521_mul_cb_ifma,
        vg_p521_mul_ifma = sym crate::ecdh_p521::vg_p521_mul_ifma::vg_p521_mul_ifma,
        vg_p521_mul_mod_p_adx = sym crate::ec_p521::vg_p521_mul_mod_p_adx::vg_p521_mul_mod_p_adx,
        vg_p521_words_ifma = sym crate::ec_p521::vg_p521_words_ifma::vg_p521_words_ifma,
    )
}
