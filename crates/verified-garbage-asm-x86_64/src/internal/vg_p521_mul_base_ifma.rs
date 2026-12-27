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
	mov QWORD PTR [r13+3680], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [r13+3688], rax
	movabs rax, 18014398509481920
	mov QWORD PTR [r13+3696], rax
	mov rax, 1
	mov QWORD PTR [r13+3704], rax
	movabs rax, 140737488355327
	mov QWORD PTR [r13+3712], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [r13+3720], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [r13+3728], rax
	mov rax, 0
	mov QWORD PTR [r13+3736], rax
	movabs rax, 281474976710655
	mov QWORD PTR [r13+3744], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [r13+3752], rax
	movabs rax, 18014398509481920
	mov QWORD PTR [r13+3760], rax
	mov rax, 0
	mov QWORD PTR [r13+3768], rax
	movabs rax, 140737488355327
	mov QWORD PTR [r13+3776], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [r13+3784], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [r13+3792], rax
	mov rax, 0
	mov QWORD PTR [r13+3800], rax
	movabs rax, 140737488355327
	mov QWORD PTR [r13+3808], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [r13+3816], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [r13+3824], rax
	mov rax, 0
	mov QWORD PTR [r13+3832], rax
	movabs rax, 281474976710655
	mov QWORD PTR [r13+3840], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [r13+3848], rax
	movabs rax, 18014398509481920
	mov QWORD PTR [r13+3856], rax
	mov rax, 0
	mov QWORD PTR [r13+3864], rax
	movabs rax, 140737488355327
	mov QWORD PTR [r13+3872], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [r13+3880], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [r13+3888], rax
	mov rax, 0
	mov QWORD PTR [r13+3896], rax
	movabs rax, 140737488355327
	mov QWORD PTR [r13+3904], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [r13+3912], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [r13+3920], rax
	mov rax, 0
	mov QWORD PTR [r13+3928], rax
	movabs rax, 281474976710655
	mov QWORD PTR [r13+3936], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [r13+3944], rax
	movabs rax, 18014398509481920
	mov QWORD PTR [r13+3952], rax
	mov rax, 0
	mov QWORD PTR [r13+3960], rax
	movabs rax, 140737488355327
	mov QWORD PTR [r13+3968], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [r13+3976], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [r13+3984], rax
	mov rax, 0
	mov QWORD PTR [r13+3992], rax
	movabs rax, 140737488355327
	mov QWORD PTR [r13+4000], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [r13+4008], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [r13+4016], rax
	mov rax, 0
	mov QWORD PTR [r13+4024], rax
	mov ebx, 0
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+352], xmm0
	vpextrq QWORD PTR [r13+704], xmm0, 1
	vmovq QWORD PTR [r13+384], xmm1
	vpextrq QWORD PTR [r13+736], xmm1, 1
	vmovq QWORD PTR [r13+416], xmm2
	vpextrq QWORD PTR [r13+768], xmm2, 1
	vmovq QWORD PTR [r13+448], xmm3
	vpextrq QWORD PTR [r13+800], xmm3, 1
	vmovq QWORD PTR [r13+480], xmm4
	vpextrq QWORD PTR [r13+832], xmm4, 1
	vmovq QWORD PTR [r13+512], xmm5
	vpextrq QWORD PTR [r13+864], xmm5, 1
	vmovq QWORD PTR [r13+544], xmm6
	vpextrq QWORD PTR [r13+896], xmm6, 1
	vmovq QWORD PTR [r13+576], xmm7
	vpextrq QWORD PTR [r13+928], xmm7, 1
	vmovq QWORD PTR [r13+608], xmm8
	vpextrq QWORD PTR [r13+960], xmm8, 1
	vmovq QWORD PTR [r13+640], xmm9
	vpextrq QWORD PTR [r13+992], xmm9, 1
	vmovq QWORD PTR [r13+672], xmm10
	vpextrq QWORD PTR [r13+1024], xmm10, 1
	mov ebx, 1
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+360], xmm0
	vpextrq QWORD PTR [r13+712], xmm0, 1
	vmovq QWORD PTR [r13+392], xmm1
	vpextrq QWORD PTR [r13+744], xmm1, 1
	vmovq QWORD PTR [r13+424], xmm2
	vpextrq QWORD PTR [r13+776], xmm2, 1
	vmovq QWORD PTR [r13+456], xmm3
	vpextrq QWORD PTR [r13+808], xmm3, 1
	vmovq QWORD PTR [r13+488], xmm4
	vpextrq QWORD PTR [r13+840], xmm4, 1
	vmovq QWORD PTR [r13+520], xmm5
	vpextrq QWORD PTR [r13+872], xmm5, 1
	vmovq QWORD PTR [r13+552], xmm6
	vpextrq QWORD PTR [r13+904], xmm6, 1
	vmovq QWORD PTR [r13+584], xmm7
	vpextrq QWORD PTR [r13+936], xmm7, 1
	vmovq QWORD PTR [r13+616], xmm8
	vpextrq QWORD PTR [r13+968], xmm8, 1
	vmovq QWORD PTR [r13+648], xmm9
	vpextrq QWORD PTR [r13+1000], xmm9, 1
	vmovq QWORD PTR [r13+680], xmm10
	vpextrq QWORD PTR [r13+1032], xmm10, 1
	mov ebx, 2
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+368], xmm0
	vpextrq QWORD PTR [r13+720], xmm0, 1
	vmovq QWORD PTR [r13+400], xmm1
	vpextrq QWORD PTR [r13+752], xmm1, 1
	vmovq QWORD PTR [r13+432], xmm2
	vpextrq QWORD PTR [r13+784], xmm2, 1
	vmovq QWORD PTR [r13+464], xmm3
	vpextrq QWORD PTR [r13+816], xmm3, 1
	vmovq QWORD PTR [r13+496], xmm4
	vpextrq QWORD PTR [r13+848], xmm4, 1
	vmovq QWORD PTR [r13+528], xmm5
	vpextrq QWORD PTR [r13+880], xmm5, 1
	vmovq QWORD PTR [r13+560], xmm6
	vpextrq QWORD PTR [r13+912], xmm6, 1
	vmovq QWORD PTR [r13+592], xmm7
	vpextrq QWORD PTR [r13+944], xmm7, 1
	vmovq QWORD PTR [r13+624], xmm8
	vpextrq QWORD PTR [r13+976], xmm8, 1
	vmovq QWORD PTR [r13+656], xmm9
	vpextrq QWORD PTR [r13+1008], xmm9, 1
	vmovq QWORD PTR [r13+688], xmm10
	vpextrq QWORD PTR [r13+1040], xmm10, 1
	mov ebx, 3
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+376], xmm0
	vpextrq QWORD PTR [r13+728], xmm0, 1
	vmovq QWORD PTR [r13+408], xmm1
	vpextrq QWORD PTR [r13+760], xmm1, 1
	vmovq QWORD PTR [r13+440], xmm2
	vpextrq QWORD PTR [r13+792], xmm2, 1
	vmovq QWORD PTR [r13+472], xmm3
	vpextrq QWORD PTR [r13+824], xmm3, 1
	vmovq QWORD PTR [r13+504], xmm4
	vpextrq QWORD PTR [r13+856], xmm4, 1
	vmovq QWORD PTR [r13+536], xmm5
	vpextrq QWORD PTR [r13+888], xmm5, 1
	vmovq QWORD PTR [r13+568], xmm6
	vpextrq QWORD PTR [r13+920], xmm6, 1
	vmovq QWORD PTR [r13+600], xmm7
	vpextrq QWORD PTR [r13+952], xmm7, 1
	vmovq QWORD PTR [r13+632], xmm8
	vpextrq QWORD PTR [r13+984], xmm8, 1
	vmovq QWORD PTR [r13+664], xmm9
	vpextrq QWORD PTR [r13+1016], xmm9, 1
	vmovq QWORD PTR [r13+696], xmm10
	vpextrq QWORD PTR [r13+1048], xmm10, 1
	mov ebx, 4
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+1056], xmm0
	vpextrq QWORD PTR [r13+1408], xmm0, 1
	vmovq QWORD PTR [r13+1088], xmm1
	vpextrq QWORD PTR [r13+1440], xmm1, 1
	vmovq QWORD PTR [r13+1120], xmm2
	vpextrq QWORD PTR [r13+1472], xmm2, 1
	vmovq QWORD PTR [r13+1152], xmm3
	vpextrq QWORD PTR [r13+1504], xmm3, 1
	vmovq QWORD PTR [r13+1184], xmm4
	vpextrq QWORD PTR [r13+1536], xmm4, 1
	vmovq QWORD PTR [r13+1216], xmm5
	vpextrq QWORD PTR [r13+1568], xmm5, 1
	vmovq QWORD PTR [r13+1248], xmm6
	vpextrq QWORD PTR [r13+1600], xmm6, 1
	vmovq QWORD PTR [r13+1280], xmm7
	vpextrq QWORD PTR [r13+1632], xmm7, 1
	vmovq QWORD PTR [r13+1312], xmm8
	vpextrq QWORD PTR [r13+1664], xmm8, 1
	vmovq QWORD PTR [r13+1344], xmm9
	vpextrq QWORD PTR [r13+1696], xmm9, 1
	vmovq QWORD PTR [r13+1376], xmm10
	vpextrq QWORD PTR [r13+1728], xmm10, 1
	mov ebx, 5
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+1064], xmm0
	vpextrq QWORD PTR [r13+1416], xmm0, 1
	vmovq QWORD PTR [r13+1096], xmm1
	vpextrq QWORD PTR [r13+1448], xmm1, 1
	vmovq QWORD PTR [r13+1128], xmm2
	vpextrq QWORD PTR [r13+1480], xmm2, 1
	vmovq QWORD PTR [r13+1160], xmm3
	vpextrq QWORD PTR [r13+1512], xmm3, 1
	vmovq QWORD PTR [r13+1192], xmm4
	vpextrq QWORD PTR [r13+1544], xmm4, 1
	vmovq QWORD PTR [r13+1224], xmm5
	vpextrq QWORD PTR [r13+1576], xmm5, 1
	vmovq QWORD PTR [r13+1256], xmm6
	vpextrq QWORD PTR [r13+1608], xmm6, 1
	vmovq QWORD PTR [r13+1288], xmm7
	vpextrq QWORD PTR [r13+1640], xmm7, 1
	vmovq QWORD PTR [r13+1320], xmm8
	vpextrq QWORD PTR [r13+1672], xmm8, 1
	vmovq QWORD PTR [r13+1352], xmm9
	vpextrq QWORD PTR [r13+1704], xmm9, 1
	vmovq QWORD PTR [r13+1384], xmm10
	vpextrq QWORD PTR [r13+1736], xmm10, 1
	mov ebx, 6
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+1072], xmm0
	vpextrq QWORD PTR [r13+1424], xmm0, 1
	vmovq QWORD PTR [r13+1104], xmm1
	vpextrq QWORD PTR [r13+1456], xmm1, 1
	vmovq QWORD PTR [r13+1136], xmm2
	vpextrq QWORD PTR [r13+1488], xmm2, 1
	vmovq QWORD PTR [r13+1168], xmm3
	vpextrq QWORD PTR [r13+1520], xmm3, 1
	vmovq QWORD PTR [r13+1200], xmm4
	vpextrq QWORD PTR [r13+1552], xmm4, 1
	vmovq QWORD PTR [r13+1232], xmm5
	vpextrq QWORD PTR [r13+1584], xmm5, 1
	vmovq QWORD PTR [r13+1264], xmm6
	vpextrq QWORD PTR [r13+1616], xmm6, 1
	vmovq QWORD PTR [r13+1296], xmm7
	vpextrq QWORD PTR [r13+1648], xmm7, 1
	vmovq QWORD PTR [r13+1328], xmm8
	vpextrq QWORD PTR [r13+1680], xmm8, 1
	vmovq QWORD PTR [r13+1360], xmm9
	vpextrq QWORD PTR [r13+1712], xmm9, 1
	vmovq QWORD PTR [r13+1392], xmm10
	vpextrq QWORD PTR [r13+1744], xmm10, 1
	mov ebx, 7
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+1080], xmm0
	vpextrq QWORD PTR [r13+1432], xmm0, 1
	vmovq QWORD PTR [r13+1112], xmm1
	vpextrq QWORD PTR [r13+1464], xmm1, 1
	vmovq QWORD PTR [r13+1144], xmm2
	vpextrq QWORD PTR [r13+1496], xmm2, 1
	vmovq QWORD PTR [r13+1176], xmm3
	vpextrq QWORD PTR [r13+1528], xmm3, 1
	vmovq QWORD PTR [r13+1208], xmm4
	vpextrq QWORD PTR [r13+1560], xmm4, 1
	vmovq QWORD PTR [r13+1240], xmm5
	vpextrq QWORD PTR [r13+1592], xmm5, 1
	vmovq QWORD PTR [r13+1272], xmm6
	vpextrq QWORD PTR [r13+1624], xmm6, 1
	vmovq QWORD PTR [r13+1304], xmm7
	vpextrq QWORD PTR [r13+1656], xmm7, 1
	vmovq QWORD PTR [r13+1336], xmm8
	vpextrq QWORD PTR [r13+1688], xmm8, 1
	vmovq QWORD PTR [r13+1368], xmm9
	vpextrq QWORD PTR [r13+1720], xmm9, 1
	vmovq QWORD PTR [r13+1400], xmm10
	vpextrq QWORD PTR [r13+1752], xmm10, 1
	mov ebx, 8
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+1760], xmm0
	vpextrq QWORD PTR [r13+2112], xmm0, 1
	vmovq QWORD PTR [r13+1792], xmm1
	vpextrq QWORD PTR [r13+2144], xmm1, 1
	vmovq QWORD PTR [r13+1824], xmm2
	vpextrq QWORD PTR [r13+2176], xmm2, 1
	vmovq QWORD PTR [r13+1856], xmm3
	vpextrq QWORD PTR [r13+2208], xmm3, 1
	vmovq QWORD PTR [r13+1888], xmm4
	vpextrq QWORD PTR [r13+2240], xmm4, 1
	vmovq QWORD PTR [r13+1920], xmm5
	vpextrq QWORD PTR [r13+2272], xmm5, 1
	vmovq QWORD PTR [r13+1952], xmm6
	vpextrq QWORD PTR [r13+2304], xmm6, 1
	vmovq QWORD PTR [r13+1984], xmm7
	vpextrq QWORD PTR [r13+2336], xmm7, 1
	vmovq QWORD PTR [r13+2016], xmm8
	vpextrq QWORD PTR [r13+2368], xmm8, 1
	vmovq QWORD PTR [r13+2048], xmm9
	vpextrq QWORD PTR [r13+2400], xmm9, 1
	vmovq QWORD PTR [r13+2080], xmm10
	vpextrq QWORD PTR [r13+2432], xmm10, 1
	mov ebx, 9
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+1768], xmm0
	vpextrq QWORD PTR [r13+2120], xmm0, 1
	vmovq QWORD PTR [r13+1800], xmm1
	vpextrq QWORD PTR [r13+2152], xmm1, 1
	vmovq QWORD PTR [r13+1832], xmm2
	vpextrq QWORD PTR [r13+2184], xmm2, 1
	vmovq QWORD PTR [r13+1864], xmm3
	vpextrq QWORD PTR [r13+2216], xmm3, 1
	vmovq QWORD PTR [r13+1896], xmm4
	vpextrq QWORD PTR [r13+2248], xmm4, 1
	vmovq QWORD PTR [r13+1928], xmm5
	vpextrq QWORD PTR [r13+2280], xmm5, 1
	vmovq QWORD PTR [r13+1960], xmm6
	vpextrq QWORD PTR [r13+2312], xmm6, 1
	vmovq QWORD PTR [r13+1992], xmm7
	vpextrq QWORD PTR [r13+2344], xmm7, 1
	vmovq QWORD PTR [r13+2024], xmm8
	vpextrq QWORD PTR [r13+2376], xmm8, 1
	vmovq QWORD PTR [r13+2056], xmm9
	vpextrq QWORD PTR [r13+2408], xmm9, 1
	vmovq QWORD PTR [r13+2088], xmm10
	vpextrq QWORD PTR [r13+2440], xmm10, 1
	mov ebx, 10
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+1776], xmm0
	vpextrq QWORD PTR [r13+2128], xmm0, 1
	vmovq QWORD PTR [r13+1808], xmm1
	vpextrq QWORD PTR [r13+2160], xmm1, 1
	vmovq QWORD PTR [r13+1840], xmm2
	vpextrq QWORD PTR [r13+2192], xmm2, 1
	vmovq QWORD PTR [r13+1872], xmm3
	vpextrq QWORD PTR [r13+2224], xmm3, 1
	vmovq QWORD PTR [r13+1904], xmm4
	vpextrq QWORD PTR [r13+2256], xmm4, 1
	vmovq QWORD PTR [r13+1936], xmm5
	vpextrq QWORD PTR [r13+2288], xmm5, 1
	vmovq QWORD PTR [r13+1968], xmm6
	vpextrq QWORD PTR [r13+2320], xmm6, 1
	vmovq QWORD PTR [r13+2000], xmm7
	vpextrq QWORD PTR [r13+2352], xmm7, 1
	vmovq QWORD PTR [r13+2032], xmm8
	vpextrq QWORD PTR [r13+2384], xmm8, 1
	vmovq QWORD PTR [r13+2064], xmm9
	vpextrq QWORD PTR [r13+2416], xmm9, 1
	vmovq QWORD PTR [r13+2096], xmm10
	vpextrq QWORD PTR [r13+2448], xmm10, 1
	mov ebx, 11
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+1784], xmm0
	vpextrq QWORD PTR [r13+2136], xmm0, 1
	vmovq QWORD PTR [r13+1816], xmm1
	vpextrq QWORD PTR [r13+2168], xmm1, 1
	vmovq QWORD PTR [r13+1848], xmm2
	vpextrq QWORD PTR [r13+2200], xmm2, 1
	vmovq QWORD PTR [r13+1880], xmm3
	vpextrq QWORD PTR [r13+2232], xmm3, 1
	vmovq QWORD PTR [r13+1912], xmm4
	vpextrq QWORD PTR [r13+2264], xmm4, 1
	vmovq QWORD PTR [r13+1944], xmm5
	vpextrq QWORD PTR [r13+2296], xmm5, 1
	vmovq QWORD PTR [r13+1976], xmm6
	vpextrq QWORD PTR [r13+2328], xmm6, 1
	vmovq QWORD PTR [r13+2008], xmm7
	vpextrq QWORD PTR [r13+2360], xmm7, 1
	vmovq QWORD PTR [r13+2040], xmm8
	vpextrq QWORD PTR [r13+2392], xmm8, 1
	vmovq QWORD PTR [r13+2072], xmm9
	vpextrq QWORD PTR [r13+2424], xmm9, 1
	vmovq QWORD PTR [r13+2104], xmm10
	vpextrq QWORD PTR [r13+2456], xmm10, 1
	mov ebx, 12
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+2464], xmm0
	vpextrq QWORD PTR [r13+2816], xmm0, 1
	vmovq QWORD PTR [r13+2496], xmm1
	vpextrq QWORD PTR [r13+2848], xmm1, 1
	vmovq QWORD PTR [r13+2528], xmm2
	vpextrq QWORD PTR [r13+2880], xmm2, 1
	vmovq QWORD PTR [r13+2560], xmm3
	vpextrq QWORD PTR [r13+2912], xmm3, 1
	vmovq QWORD PTR [r13+2592], xmm4
	vpextrq QWORD PTR [r13+2944], xmm4, 1
	vmovq QWORD PTR [r13+2624], xmm5
	vpextrq QWORD PTR [r13+2976], xmm5, 1
	vmovq QWORD PTR [r13+2656], xmm6
	vpextrq QWORD PTR [r13+3008], xmm6, 1
	vmovq QWORD PTR [r13+2688], xmm7
	vpextrq QWORD PTR [r13+3040], xmm7, 1
	vmovq QWORD PTR [r13+2720], xmm8
	vpextrq QWORD PTR [r13+3072], xmm8, 1
	vmovq QWORD PTR [r13+2752], xmm9
	vpextrq QWORD PTR [r13+3104], xmm9, 1
	vmovq QWORD PTR [r13+2784], xmm10
	vpextrq QWORD PTR [r13+3136], xmm10, 1
	mov ebx, 13
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+2472], xmm0
	vpextrq QWORD PTR [r13+2824], xmm0, 1
	vmovq QWORD PTR [r13+2504], xmm1
	vpextrq QWORD PTR [r13+2856], xmm1, 1
	vmovq QWORD PTR [r13+2536], xmm2
	vpextrq QWORD PTR [r13+2888], xmm2, 1
	vmovq QWORD PTR [r13+2568], xmm3
	vpextrq QWORD PTR [r13+2920], xmm3, 1
	vmovq QWORD PTR [r13+2600], xmm4
	vpextrq QWORD PTR [r13+2952], xmm4, 1
	vmovq QWORD PTR [r13+2632], xmm5
	vpextrq QWORD PTR [r13+2984], xmm5, 1
	vmovq QWORD PTR [r13+2664], xmm6
	vpextrq QWORD PTR [r13+3016], xmm6, 1
	vmovq QWORD PTR [r13+2696], xmm7
	vpextrq QWORD PTR [r13+3048], xmm7, 1
	vmovq QWORD PTR [r13+2728], xmm8
	vpextrq QWORD PTR [r13+3080], xmm8, 1
	vmovq QWORD PTR [r13+2760], xmm9
	vpextrq QWORD PTR [r13+3112], xmm9, 1
	vmovq QWORD PTR [r13+2792], xmm10
	vpextrq QWORD PTR [r13+3144], xmm10, 1
	mov ebx, 14
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+2480], xmm0
	vpextrq QWORD PTR [r13+2832], xmm0, 1
	vmovq QWORD PTR [r13+2512], xmm1
	vpextrq QWORD PTR [r13+2864], xmm1, 1
	vmovq QWORD PTR [r13+2544], xmm2
	vpextrq QWORD PTR [r13+2896], xmm2, 1
	vmovq QWORD PTR [r13+2576], xmm3
	vpextrq QWORD PTR [r13+2928], xmm3, 1
	vmovq QWORD PTR [r13+2608], xmm4
	vpextrq QWORD PTR [r13+2960], xmm4, 1
	vmovq QWORD PTR [r13+2640], xmm5
	vpextrq QWORD PTR [r13+2992], xmm5, 1
	vmovq QWORD PTR [r13+2672], xmm6
	vpextrq QWORD PTR [r13+3024], xmm6, 1
	vmovq QWORD PTR [r13+2704], xmm7
	vpextrq QWORD PTR [r13+3056], xmm7, 1
	vmovq QWORD PTR [r13+2736], xmm8
	vpextrq QWORD PTR [r13+3088], xmm8, 1
	vmovq QWORD PTR [r13+2768], xmm9
	vpextrq QWORD PTR [r13+3120], xmm9, 1
	vmovq QWORD PTR [r13+2800], xmm10
	vpextrq QWORD PTR [r13+3152], xmm10, 1
	mov ebx, 15
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+2488], xmm0
	vpextrq QWORD PTR [r13+2840], xmm0, 1
	vmovq QWORD PTR [r13+2520], xmm1
	vpextrq QWORD PTR [r13+2872], xmm1, 1
	vmovq QWORD PTR [r13+2552], xmm2
	vpextrq QWORD PTR [r13+2904], xmm2, 1
	vmovq QWORD PTR [r13+2584], xmm3
	vpextrq QWORD PTR [r13+2936], xmm3, 1
	vmovq QWORD PTR [r13+2616], xmm4
	vpextrq QWORD PTR [r13+2968], xmm4, 1
	vmovq QWORD PTR [r13+2648], xmm5
	vpextrq QWORD PTR [r13+3000], xmm5, 1
	vmovq QWORD PTR [r13+2680], xmm6
	vpextrq QWORD PTR [r13+3032], xmm6, 1
	vmovq QWORD PTR [r13+2712], xmm7
	vpextrq QWORD PTR [r13+3064], xmm7, 1
	vmovq QWORD PTR [r13+2744], xmm8
	vpextrq QWORD PTR [r13+3096], xmm8, 1
	vmovq QWORD PTR [r13+2776], xmm9
	vpextrq QWORD PTR [r13+3128], xmm9, 1
	vmovq QWORD PTR [r13+2808], xmm10
	vpextrq QWORD PTR [r13+3160], xmm10, 1
	mov ebx, 16
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+3168], xmm0
	vpextrq QWORD PTR [r13+4224], xmm0, 1
	vmovq QWORD PTR [r13+3200], xmm1
	vpextrq QWORD PTR [r13+4256], xmm1, 1
	vmovq QWORD PTR [r13+3232], xmm2
	vpextrq QWORD PTR [r13+4288], xmm2, 1
	vmovq QWORD PTR [r13+3264], xmm3
	vpextrq QWORD PTR [r13+4320], xmm3, 1
	vmovq QWORD PTR [r13+3296], xmm4
	vpextrq QWORD PTR [r13+4352], xmm4, 1
	vmovq QWORD PTR [r13+3328], xmm5
	vpextrq QWORD PTR [r13+4384], xmm5, 1
	vmovq QWORD PTR [r13+3360], xmm6
	vpextrq QWORD PTR [r13+4416], xmm6, 1
	vmovq QWORD PTR [r13+3392], xmm7
	vpextrq QWORD PTR [r13+4448], xmm7, 1
	vmovq QWORD PTR [r13+3424], xmm8
	vpextrq QWORD PTR [r13+4480], xmm8, 1
	vmovq QWORD PTR [r13+3456], xmm9
	vpextrq QWORD PTR [r13+4512], xmm9, 1
	vmovq QWORD PTR [r13+3488], xmm10
	vpextrq QWORD PTR [r13+4544], xmm10, 1
	mov ebx, 17
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+3176], xmm0
	vpextrq QWORD PTR [r13+4232], xmm0, 1
	vmovq QWORD PTR [r13+3208], xmm1
	vpextrq QWORD PTR [r13+4264], xmm1, 1
	vmovq QWORD PTR [r13+3240], xmm2
	vpextrq QWORD PTR [r13+4296], xmm2, 1
	vmovq QWORD PTR [r13+3272], xmm3
	vpextrq QWORD PTR [r13+4328], xmm3, 1
	vmovq QWORD PTR [r13+3304], xmm4
	vpextrq QWORD PTR [r13+4360], xmm4, 1
	vmovq QWORD PTR [r13+3336], xmm5
	vpextrq QWORD PTR [r13+4392], xmm5, 1
	vmovq QWORD PTR [r13+3368], xmm6
	vpextrq QWORD PTR [r13+4424], xmm6, 1
	vmovq QWORD PTR [r13+3400], xmm7
	vpextrq QWORD PTR [r13+4456], xmm7, 1
	vmovq QWORD PTR [r13+3432], xmm8
	vpextrq QWORD PTR [r13+4488], xmm8, 1
	vmovq QWORD PTR [r13+3464], xmm9
	vpextrq QWORD PTR [r13+4520], xmm9, 1
	vmovq QWORD PTR [r13+3496], xmm10
	vpextrq QWORD PTR [r13+4552], xmm10, 1
	mov ebx, 18
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+3184], xmm0
	vpextrq QWORD PTR [r13+4240], xmm0, 1
	vmovq QWORD PTR [r13+3216], xmm1
	vpextrq QWORD PTR [r13+4272], xmm1, 1
	vmovq QWORD PTR [r13+3248], xmm2
	vpextrq QWORD PTR [r13+4304], xmm2, 1
	vmovq QWORD PTR [r13+3280], xmm3
	vpextrq QWORD PTR [r13+4336], xmm3, 1
	vmovq QWORD PTR [r13+3312], xmm4
	vpextrq QWORD PTR [r13+4368], xmm4, 1
	vmovq QWORD PTR [r13+3344], xmm5
	vpextrq QWORD PTR [r13+4400], xmm5, 1
	vmovq QWORD PTR [r13+3376], xmm6
	vpextrq QWORD PTR [r13+4432], xmm6, 1
	vmovq QWORD PTR [r13+3408], xmm7
	vpextrq QWORD PTR [r13+4464], xmm7, 1
	vmovq QWORD PTR [r13+3440], xmm8
	vpextrq QWORD PTR [r13+4496], xmm8, 1
	vmovq QWORD PTR [r13+3472], xmm9
	vpextrq QWORD PTR [r13+4528], xmm9, 1
	vmovq QWORD PTR [r13+3504], xmm10
	vpextrq QWORD PTR [r13+4560], xmm10, 1
	mov ebx, 19
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+3192], xmm0
	vpextrq QWORD PTR [r13+4248], xmm0, 1
	vmovq QWORD PTR [r13+3224], xmm1
	vpextrq QWORD PTR [r13+4280], xmm1, 1
	vmovq QWORD PTR [r13+3256], xmm2
	vpextrq QWORD PTR [r13+4312], xmm2, 1
	vmovq QWORD PTR [r13+3288], xmm3
	vpextrq QWORD PTR [r13+4344], xmm3, 1
	vmovq QWORD PTR [r13+3320], xmm4
	vpextrq QWORD PTR [r13+4376], xmm4, 1
	vmovq QWORD PTR [r13+3352], xmm5
	vpextrq QWORD PTR [r13+4408], xmm5, 1
	vmovq QWORD PTR [r13+3384], xmm6
	vpextrq QWORD PTR [r13+4440], xmm6, 1
	vmovq QWORD PTR [r13+3416], xmm7
	vpextrq QWORD PTR [r13+4472], xmm7, 1
	vmovq QWORD PTR [r13+3448], xmm8
	vpextrq QWORD PTR [r13+4504], xmm8, 1
	vmovq QWORD PTR [r13+3480], xmm9
	vpextrq QWORD PTR [r13+4536], xmm9, 1
	vmovq QWORD PTR [r13+3512], xmm10
	vpextrq QWORD PTR [r13+4568], xmm10, 1
	mov ebx, 20
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+4576], xmm0
	vpextrq QWORD PTR [r13+4928], xmm0, 1
	vmovq QWORD PTR [r13+4608], xmm1
	vpextrq QWORD PTR [r13+4960], xmm1, 1
	vmovq QWORD PTR [r13+4640], xmm2
	vpextrq QWORD PTR [r13+4992], xmm2, 1
	vmovq QWORD PTR [r13+4672], xmm3
	vpextrq QWORD PTR [r13+5024], xmm3, 1
	vmovq QWORD PTR [r13+4704], xmm4
	vpextrq QWORD PTR [r13+5056], xmm4, 1
	vmovq QWORD PTR [r13+4736], xmm5
	vpextrq QWORD PTR [r13+5088], xmm5, 1
	vmovq QWORD PTR [r13+4768], xmm6
	vpextrq QWORD PTR [r13+5120], xmm6, 1
	vmovq QWORD PTR [r13+4800], xmm7
	vpextrq QWORD PTR [r13+5152], xmm7, 1
	vmovq QWORD PTR [r13+4832], xmm8
	vpextrq QWORD PTR [r13+5184], xmm8, 1
	vmovq QWORD PTR [r13+4864], xmm9
	vpextrq QWORD PTR [r13+5216], xmm9, 1
	vmovq QWORD PTR [r13+4896], xmm10
	vpextrq QWORD PTR [r13+5248], xmm10, 1
	mov ebx, 21
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+4584], xmm0
	vpextrq QWORD PTR [r13+4936], xmm0, 1
	vmovq QWORD PTR [r13+4616], xmm1
	vpextrq QWORD PTR [r13+4968], xmm1, 1
	vmovq QWORD PTR [r13+4648], xmm2
	vpextrq QWORD PTR [r13+5000], xmm2, 1
	vmovq QWORD PTR [r13+4680], xmm3
	vpextrq QWORD PTR [r13+5032], xmm3, 1
	vmovq QWORD PTR [r13+4712], xmm4
	vpextrq QWORD PTR [r13+5064], xmm4, 1
	vmovq QWORD PTR [r13+4744], xmm5
	vpextrq QWORD PTR [r13+5096], xmm5, 1
	vmovq QWORD PTR [r13+4776], xmm6
	vpextrq QWORD PTR [r13+5128], xmm6, 1
	vmovq QWORD PTR [r13+4808], xmm7
	vpextrq QWORD PTR [r13+5160], xmm7, 1
	vmovq QWORD PTR [r13+4840], xmm8
	vpextrq QWORD PTR [r13+5192], xmm8, 1
	vmovq QWORD PTR [r13+4872], xmm9
	vpextrq QWORD PTR [r13+5224], xmm9, 1
	vmovq QWORD PTR [r13+4904], xmm10
	vpextrq QWORD PTR [r13+5256], xmm10, 1
	mov ebx, 22
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+4592], xmm0
	vpextrq QWORD PTR [r13+4944], xmm0, 1
	vmovq QWORD PTR [r13+4624], xmm1
	vpextrq QWORD PTR [r13+4976], xmm1, 1
	vmovq QWORD PTR [r13+4656], xmm2
	vpextrq QWORD PTR [r13+5008], xmm2, 1
	vmovq QWORD PTR [r13+4688], xmm3
	vpextrq QWORD PTR [r13+5040], xmm3, 1
	vmovq QWORD PTR [r13+4720], xmm4
	vpextrq QWORD PTR [r13+5072], xmm4, 1
	vmovq QWORD PTR [r13+4752], xmm5
	vpextrq QWORD PTR [r13+5104], xmm5, 1
	vmovq QWORD PTR [r13+4784], xmm6
	vpextrq QWORD PTR [r13+5136], xmm6, 1
	vmovq QWORD PTR [r13+4816], xmm7
	vpextrq QWORD PTR [r13+5168], xmm7, 1
	vmovq QWORD PTR [r13+4848], xmm8
	vpextrq QWORD PTR [r13+5200], xmm8, 1
	vmovq QWORD PTR [r13+4880], xmm9
	vpextrq QWORD PTR [r13+5232], xmm9, 1
	vmovq QWORD PTR [r13+4912], xmm10
	vpextrq QWORD PTR [r13+5264], xmm10, 1
	mov ebx, 23
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+4600], xmm0
	vpextrq QWORD PTR [r13+4952], xmm0, 1
	vmovq QWORD PTR [r13+4632], xmm1
	vpextrq QWORD PTR [r13+4984], xmm1, 1
	vmovq QWORD PTR [r13+4664], xmm2
	vpextrq QWORD PTR [r13+5016], xmm2, 1
	vmovq QWORD PTR [r13+4696], xmm3
	vpextrq QWORD PTR [r13+5048], xmm3, 1
	vmovq QWORD PTR [r13+4728], xmm4
	vpextrq QWORD PTR [r13+5080], xmm4, 1
	vmovq QWORD PTR [r13+4760], xmm5
	vpextrq QWORD PTR [r13+5112], xmm5, 1
	vmovq QWORD PTR [r13+4792], xmm6
	vpextrq QWORD PTR [r13+5144], xmm6, 1
	vmovq QWORD PTR [r13+4824], xmm7
	vpextrq QWORD PTR [r13+5176], xmm7, 1
	vmovq QWORD PTR [r13+4856], xmm8
	vpextrq QWORD PTR [r13+5208], xmm8, 1
	vmovq QWORD PTR [r13+4888], xmm9
	vpextrq QWORD PTR [r13+5240], xmm9, 1
	vmovq QWORD PTR [r13+4920], xmm10
	vpextrq QWORD PTR [r13+5272], xmm10, 1
	mov ebx, 24
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+5280], xmm0
	vpextrq QWORD PTR [r13+5632], xmm0, 1
	vmovq QWORD PTR [r13+5312], xmm1
	vpextrq QWORD PTR [r13+5664], xmm1, 1
	vmovq QWORD PTR [r13+5344], xmm2
	vpextrq QWORD PTR [r13+5696], xmm2, 1
	vmovq QWORD PTR [r13+5376], xmm3
	vpextrq QWORD PTR [r13+5728], xmm3, 1
	vmovq QWORD PTR [r13+5408], xmm4
	vpextrq QWORD PTR [r13+5760], xmm4, 1
	vmovq QWORD PTR [r13+5440], xmm5
	vpextrq QWORD PTR [r13+5792], xmm5, 1
	vmovq QWORD PTR [r13+5472], xmm6
	vpextrq QWORD PTR [r13+5824], xmm6, 1
	vmovq QWORD PTR [r13+5504], xmm7
	vpextrq QWORD PTR [r13+5856], xmm7, 1
	vmovq QWORD PTR [r13+5536], xmm8
	vpextrq QWORD PTR [r13+5888], xmm8, 1
	vmovq QWORD PTR [r13+5568], xmm9
	vpextrq QWORD PTR [r13+5920], xmm9, 1
	vmovq QWORD PTR [r13+5600], xmm10
	vpextrq QWORD PTR [r13+5952], xmm10, 1
	mov ebx, 25
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+5288], xmm0
	vpextrq QWORD PTR [r13+5640], xmm0, 1
	vmovq QWORD PTR [r13+5320], xmm1
	vpextrq QWORD PTR [r13+5672], xmm1, 1
	vmovq QWORD PTR [r13+5352], xmm2
	vpextrq QWORD PTR [r13+5704], xmm2, 1
	vmovq QWORD PTR [r13+5384], xmm3
	vpextrq QWORD PTR [r13+5736], xmm3, 1
	vmovq QWORD PTR [r13+5416], xmm4
	vpextrq QWORD PTR [r13+5768], xmm4, 1
	vmovq QWORD PTR [r13+5448], xmm5
	vpextrq QWORD PTR [r13+5800], xmm5, 1
	vmovq QWORD PTR [r13+5480], xmm6
	vpextrq QWORD PTR [r13+5832], xmm6, 1
	vmovq QWORD PTR [r13+5512], xmm7
	vpextrq QWORD PTR [r13+5864], xmm7, 1
	vmovq QWORD PTR [r13+5544], xmm8
	vpextrq QWORD PTR [r13+5896], xmm8, 1
	vmovq QWORD PTR [r13+5576], xmm9
	vpextrq QWORD PTR [r13+5928], xmm9, 1
	vmovq QWORD PTR [r13+5608], xmm10
	vpextrq QWORD PTR [r13+5960], xmm10, 1
	mov ebx, 26
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+5296], xmm0
	vpextrq QWORD PTR [r13+5648], xmm0, 1
	vmovq QWORD PTR [r13+5328], xmm1
	vpextrq QWORD PTR [r13+5680], xmm1, 1
	vmovq QWORD PTR [r13+5360], xmm2
	vpextrq QWORD PTR [r13+5712], xmm2, 1
	vmovq QWORD PTR [r13+5392], xmm3
	vpextrq QWORD PTR [r13+5744], xmm3, 1
	vmovq QWORD PTR [r13+5424], xmm4
	vpextrq QWORD PTR [r13+5776], xmm4, 1
	vmovq QWORD PTR [r13+5456], xmm5
	vpextrq QWORD PTR [r13+5808], xmm5, 1
	vmovq QWORD PTR [r13+5488], xmm6
	vpextrq QWORD PTR [r13+5840], xmm6, 1
	vmovq QWORD PTR [r13+5520], xmm7
	vpextrq QWORD PTR [r13+5872], xmm7, 1
	vmovq QWORD PTR [r13+5552], xmm8
	vpextrq QWORD PTR [r13+5904], xmm8, 1
	vmovq QWORD PTR [r13+5584], xmm9
	vpextrq QWORD PTR [r13+5936], xmm9, 1
	vmovq QWORD PTR [r13+5616], xmm10
	vpextrq QWORD PTR [r13+5968], xmm10, 1
	mov ebx, 27
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+5304], xmm0
	vpextrq QWORD PTR [r13+5656], xmm0, 1
	vmovq QWORD PTR [r13+5336], xmm1
	vpextrq QWORD PTR [r13+5688], xmm1, 1
	vmovq QWORD PTR [r13+5368], xmm2
	vpextrq QWORD PTR [r13+5720], xmm2, 1
	vmovq QWORD PTR [r13+5400], xmm3
	vpextrq QWORD PTR [r13+5752], xmm3, 1
	vmovq QWORD PTR [r13+5432], xmm4
	vpextrq QWORD PTR [r13+5784], xmm4, 1
	vmovq QWORD PTR [r13+5464], xmm5
	vpextrq QWORD PTR [r13+5816], xmm5, 1
	vmovq QWORD PTR [r13+5496], xmm6
	vpextrq QWORD PTR [r13+5848], xmm6, 1
	vmovq QWORD PTR [r13+5528], xmm7
	vpextrq QWORD PTR [r13+5880], xmm7, 1
	vmovq QWORD PTR [r13+5560], xmm8
	vpextrq QWORD PTR [r13+5912], xmm8, 1
	vmovq QWORD PTR [r13+5592], xmm9
	vpextrq QWORD PTR [r13+5944], xmm9, 1
	vmovq QWORD PTR [r13+5624], xmm10
	vpextrq QWORD PTR [r13+5976], xmm10, 1
	mov ebx, 28
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+5984], xmm0
	vpextrq QWORD PTR [r13+6336], xmm0, 1
	vmovq QWORD PTR [r13+6016], xmm1
	vpextrq QWORD PTR [r13+6368], xmm1, 1
	vmovq QWORD PTR [r13+6048], xmm2
	vpextrq QWORD PTR [r13+6400], xmm2, 1
	vmovq QWORD PTR [r13+6080], xmm3
	vpextrq QWORD PTR [r13+6432], xmm3, 1
	vmovq QWORD PTR [r13+6112], xmm4
	vpextrq QWORD PTR [r13+6464], xmm4, 1
	vmovq QWORD PTR [r13+6144], xmm5
	vpextrq QWORD PTR [r13+6496], xmm5, 1
	vmovq QWORD PTR [r13+6176], xmm6
	vpextrq QWORD PTR [r13+6528], xmm6, 1
	vmovq QWORD PTR [r13+6208], xmm7
	vpextrq QWORD PTR [r13+6560], xmm7, 1
	vmovq QWORD PTR [r13+6240], xmm8
	vpextrq QWORD PTR [r13+6592], xmm8, 1
	vmovq QWORD PTR [r13+6272], xmm9
	vpextrq QWORD PTR [r13+6624], xmm9, 1
	vmovq QWORD PTR [r13+6304], xmm10
	vpextrq QWORD PTR [r13+6656], xmm10, 1
	mov ebx, 29
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+5992], xmm0
	vpextrq QWORD PTR [r13+6344], xmm0, 1
	vmovq QWORD PTR [r13+6024], xmm1
	vpextrq QWORD PTR [r13+6376], xmm1, 1
	vmovq QWORD PTR [r13+6056], xmm2
	vpextrq QWORD PTR [r13+6408], xmm2, 1
	vmovq QWORD PTR [r13+6088], xmm3
	vpextrq QWORD PTR [r13+6440], xmm3, 1
	vmovq QWORD PTR [r13+6120], xmm4
	vpextrq QWORD PTR [r13+6472], xmm4, 1
	vmovq QWORD PTR [r13+6152], xmm5
	vpextrq QWORD PTR [r13+6504], xmm5, 1
	vmovq QWORD PTR [r13+6184], xmm6
	vpextrq QWORD PTR [r13+6536], xmm6, 1
	vmovq QWORD PTR [r13+6216], xmm7
	vpextrq QWORD PTR [r13+6568], xmm7, 1
	vmovq QWORD PTR [r13+6248], xmm8
	vpextrq QWORD PTR [r13+6600], xmm8, 1
	vmovq QWORD PTR [r13+6280], xmm9
	vpextrq QWORD PTR [r13+6632], xmm9, 1
	vmovq QWORD PTR [r13+6312], xmm10
	vpextrq QWORD PTR [r13+6664], xmm10, 1
	mov ebx, 30
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+6000], xmm0
	vpextrq QWORD PTR [r13+6352], xmm0, 1
	vmovq QWORD PTR [r13+6032], xmm1
	vpextrq QWORD PTR [r13+6384], xmm1, 1
	vmovq QWORD PTR [r13+6064], xmm2
	vpextrq QWORD PTR [r13+6416], xmm2, 1
	vmovq QWORD PTR [r13+6096], xmm3
	vpextrq QWORD PTR [r13+6448], xmm3, 1
	vmovq QWORD PTR [r13+6128], xmm4
	vpextrq QWORD PTR [r13+6480], xmm4, 1
	vmovq QWORD PTR [r13+6160], xmm5
	vpextrq QWORD PTR [r13+6512], xmm5, 1
	vmovq QWORD PTR [r13+6192], xmm6
	vpextrq QWORD PTR [r13+6544], xmm6, 1
	vmovq QWORD PTR [r13+6224], xmm7
	vpextrq QWORD PTR [r13+6576], xmm7, 1
	vmovq QWORD PTR [r13+6256], xmm8
	vpextrq QWORD PTR [r13+6608], xmm8, 1
	vmovq QWORD PTR [r13+6288], xmm9
	vpextrq QWORD PTR [r13+6640], xmm9, 1
	vmovq QWORD PTR [r13+6320], xmm10
	vpextrq QWORD PTR [r13+6672], xmm10, 1
	mov ebx, 31
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+6008], xmm0
	vpextrq QWORD PTR [r13+6360], xmm0, 1
	vmovq QWORD PTR [r13+6040], xmm1
	vpextrq QWORD PTR [r13+6392], xmm1, 1
	vmovq QWORD PTR [r13+6072], xmm2
	vpextrq QWORD PTR [r13+6424], xmm2, 1
	vmovq QWORD PTR [r13+6104], xmm3
	vpextrq QWORD PTR [r13+6456], xmm3, 1
	vmovq QWORD PTR [r13+6136], xmm4
	vpextrq QWORD PTR [r13+6488], xmm4, 1
	vmovq QWORD PTR [r13+6168], xmm5
	vpextrq QWORD PTR [r13+6520], xmm5, 1
	vmovq QWORD PTR [r13+6200], xmm6
	vpextrq QWORD PTR [r13+6552], xmm6, 1
	vmovq QWORD PTR [r13+6232], xmm7
	vpextrq QWORD PTR [r13+6584], xmm7, 1
	vmovq QWORD PTR [r13+6264], xmm8
	vpextrq QWORD PTR [r13+6616], xmm8, 1
	vmovq QWORD PTR [r13+6296], xmm9
	vpextrq QWORD PTR [r13+6648], xmm9, 1
	vmovq QWORD PTR [r13+6328], xmm10
	vpextrq QWORD PTR [r13+6680], xmm10, 1
	mov ebx, 32
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+6688], xmm0
	vpextrq QWORD PTR [r13+7040], xmm0, 1
	vmovq QWORD PTR [r13+6720], xmm1
	vpextrq QWORD PTR [r13+7072], xmm1, 1
	vmovq QWORD PTR [r13+6752], xmm2
	vpextrq QWORD PTR [r13+7104], xmm2, 1
	vmovq QWORD PTR [r13+6784], xmm3
	vpextrq QWORD PTR [r13+7136], xmm3, 1
	vmovq QWORD PTR [r13+6816], xmm4
	vpextrq QWORD PTR [r13+7168], xmm4, 1
	vmovq QWORD PTR [r13+6848], xmm5
	vpextrq QWORD PTR [r13+7200], xmm5, 1
	vmovq QWORD PTR [r13+6880], xmm6
	vpextrq QWORD PTR [r13+7232], xmm6, 1
	vmovq QWORD PTR [r13+6912], xmm7
	vpextrq QWORD PTR [r13+7264], xmm7, 1
	vmovq QWORD PTR [r13+6944], xmm8
	vpextrq QWORD PTR [r13+7296], xmm8, 1
	vmovq QWORD PTR [r13+6976], xmm9
	vpextrq QWORD PTR [r13+7328], xmm9, 1
	vmovq QWORD PTR [r13+7008], xmm10
	vpextrq QWORD PTR [r13+7360], xmm10, 1
	mov ebx, 33
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+6696], xmm0
	vpextrq QWORD PTR [r13+7048], xmm0, 1
	vmovq QWORD PTR [r13+6728], xmm1
	vpextrq QWORD PTR [r13+7080], xmm1, 1
	vmovq QWORD PTR [r13+6760], xmm2
	vpextrq QWORD PTR [r13+7112], xmm2, 1
	vmovq QWORD PTR [r13+6792], xmm3
	vpextrq QWORD PTR [r13+7144], xmm3, 1
	vmovq QWORD PTR [r13+6824], xmm4
	vpextrq QWORD PTR [r13+7176], xmm4, 1
	vmovq QWORD PTR [r13+6856], xmm5
	vpextrq QWORD PTR [r13+7208], xmm5, 1
	vmovq QWORD PTR [r13+6888], xmm6
	vpextrq QWORD PTR [r13+7240], xmm6, 1
	vmovq QWORD PTR [r13+6920], xmm7
	vpextrq QWORD PTR [r13+7272], xmm7, 1
	vmovq QWORD PTR [r13+6952], xmm8
	vpextrq QWORD PTR [r13+7304], xmm8, 1
	vmovq QWORD PTR [r13+6984], xmm9
	vpextrq QWORD PTR [r13+7336], xmm9, 1
	vmovq QWORD PTR [r13+7016], xmm10
	vpextrq QWORD PTR [r13+7368], xmm10, 1
	mov ebx, 34
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+6704], xmm0
	vpextrq QWORD PTR [r13+7056], xmm0, 1
	vmovq QWORD PTR [r13+6736], xmm1
	vpextrq QWORD PTR [r13+7088], xmm1, 1
	vmovq QWORD PTR [r13+6768], xmm2
	vpextrq QWORD PTR [r13+7120], xmm2, 1
	vmovq QWORD PTR [r13+6800], xmm3
	vpextrq QWORD PTR [r13+7152], xmm3, 1
	vmovq QWORD PTR [r13+6832], xmm4
	vpextrq QWORD PTR [r13+7184], xmm4, 1
	vmovq QWORD PTR [r13+6864], xmm5
	vpextrq QWORD PTR [r13+7216], xmm5, 1
	vmovq QWORD PTR [r13+6896], xmm6
	vpextrq QWORD PTR [r13+7248], xmm6, 1
	vmovq QWORD PTR [r13+6928], xmm7
	vpextrq QWORD PTR [r13+7280], xmm7, 1
	vmovq QWORD PTR [r13+6960], xmm8
	vpextrq QWORD PTR [r13+7312], xmm8, 1
	vmovq QWORD PTR [r13+6992], xmm9
	vpextrq QWORD PTR [r13+7344], xmm9, 1
	vmovq QWORD PTR [r13+7024], xmm10
	vpextrq QWORD PTR [r13+7376], xmm10, 1
	mov ebx, 35
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+6712], xmm0
	vpextrq QWORD PTR [r13+7064], xmm0, 1
	vmovq QWORD PTR [r13+6744], xmm1
	vpextrq QWORD PTR [r13+7096], xmm1, 1
	vmovq QWORD PTR [r13+6776], xmm2
	vpextrq QWORD PTR [r13+7128], xmm2, 1
	vmovq QWORD PTR [r13+6808], xmm3
	vpextrq QWORD PTR [r13+7160], xmm3, 1
	vmovq QWORD PTR [r13+6840], xmm4
	vpextrq QWORD PTR [r13+7192], xmm4, 1
	vmovq QWORD PTR [r13+6872], xmm5
	vpextrq QWORD PTR [r13+7224], xmm5, 1
	vmovq QWORD PTR [r13+6904], xmm6
	vpextrq QWORD PTR [r13+7256], xmm6, 1
	vmovq QWORD PTR [r13+6936], xmm7
	vpextrq QWORD PTR [r13+7288], xmm7, 1
	vmovq QWORD PTR [r13+6968], xmm8
	vpextrq QWORD PTR [r13+7320], xmm8, 1
	vmovq QWORD PTR [r13+7000], xmm9
	vpextrq QWORD PTR [r13+7352], xmm9, 1
	vmovq QWORD PTR [r13+7032], xmm10
	vpextrq QWORD PTR [r13+7384], xmm10, 1
	mov ebx, 36
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+7392], xmm0
	vpextrq QWORD PTR [r13+7744], xmm0, 1
	vmovq QWORD PTR [r13+7424], xmm1
	vpextrq QWORD PTR [r13+7776], xmm1, 1
	vmovq QWORD PTR [r13+7456], xmm2
	vpextrq QWORD PTR [r13+7808], xmm2, 1
	vmovq QWORD PTR [r13+7488], xmm3
	vpextrq QWORD PTR [r13+7840], xmm3, 1
	vmovq QWORD PTR [r13+7520], xmm4
	vpextrq QWORD PTR [r13+7872], xmm4, 1
	vmovq QWORD PTR [r13+7552], xmm5
	vpextrq QWORD PTR [r13+7904], xmm5, 1
	vmovq QWORD PTR [r13+7584], xmm6
	vpextrq QWORD PTR [r13+7936], xmm6, 1
	vmovq QWORD PTR [r13+7616], xmm7
	vpextrq QWORD PTR [r13+7968], xmm7, 1
	vmovq QWORD PTR [r13+7648], xmm8
	vpextrq QWORD PTR [r13+8000], xmm8, 1
	vmovq QWORD PTR [r13+7680], xmm9
	vpextrq QWORD PTR [r13+8032], xmm9, 1
	vmovq QWORD PTR [r13+7712], xmm10
	vpextrq QWORD PTR [r13+8064], xmm10, 1
	mov ebx, 37
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+7400], xmm0
	vpextrq QWORD PTR [r13+7752], xmm0, 1
	vmovq QWORD PTR [r13+7432], xmm1
	vpextrq QWORD PTR [r13+7784], xmm1, 1
	vmovq QWORD PTR [r13+7464], xmm2
	vpextrq QWORD PTR [r13+7816], xmm2, 1
	vmovq QWORD PTR [r13+7496], xmm3
	vpextrq QWORD PTR [r13+7848], xmm3, 1
	vmovq QWORD PTR [r13+7528], xmm4
	vpextrq QWORD PTR [r13+7880], xmm4, 1
	vmovq QWORD PTR [r13+7560], xmm5
	vpextrq QWORD PTR [r13+7912], xmm5, 1
	vmovq QWORD PTR [r13+7592], xmm6
	vpextrq QWORD PTR [r13+7944], xmm6, 1
	vmovq QWORD PTR [r13+7624], xmm7
	vpextrq QWORD PTR [r13+7976], xmm7, 1
	vmovq QWORD PTR [r13+7656], xmm8
	vpextrq QWORD PTR [r13+8008], xmm8, 1
	vmovq QWORD PTR [r13+7688], xmm9
	vpextrq QWORD PTR [r13+8040], xmm9, 1
	vmovq QWORD PTR [r13+7720], xmm10
	vpextrq QWORD PTR [r13+8072], xmm10, 1
	mov ebx, 38
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+7408], xmm0
	vpextrq QWORD PTR [r13+7760], xmm0, 1
	vmovq QWORD PTR [r13+7440], xmm1
	vpextrq QWORD PTR [r13+7792], xmm1, 1
	vmovq QWORD PTR [r13+7472], xmm2
	vpextrq QWORD PTR [r13+7824], xmm2, 1
	vmovq QWORD PTR [r13+7504], xmm3
	vpextrq QWORD PTR [r13+7856], xmm3, 1
	vmovq QWORD PTR [r13+7536], xmm4
	vpextrq QWORD PTR [r13+7888], xmm4, 1
	vmovq QWORD PTR [r13+7568], xmm5
	vpextrq QWORD PTR [r13+7920], xmm5, 1
	vmovq QWORD PTR [r13+7600], xmm6
	vpextrq QWORD PTR [r13+7952], xmm6, 1
	vmovq QWORD PTR [r13+7632], xmm7
	vpextrq QWORD PTR [r13+7984], xmm7, 1
	vmovq QWORD PTR [r13+7664], xmm8
	vpextrq QWORD PTR [r13+8016], xmm8, 1
	vmovq QWORD PTR [r13+7696], xmm9
	vpextrq QWORD PTR [r13+8048], xmm9, 1
	vmovq QWORD PTR [r13+7728], xmm10
	vpextrq QWORD PTR [r13+8080], xmm10, 1
	mov ebx, 39
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+7416], xmm0
	vpextrq QWORD PTR [r13+7768], xmm0, 1
	vmovq QWORD PTR [r13+7448], xmm1
	vpextrq QWORD PTR [r13+7800], xmm1, 1
	vmovq QWORD PTR [r13+7480], xmm2
	vpextrq QWORD PTR [r13+7832], xmm2, 1
	vmovq QWORD PTR [r13+7512], xmm3
	vpextrq QWORD PTR [r13+7864], xmm3, 1
	vmovq QWORD PTR [r13+7544], xmm4
	vpextrq QWORD PTR [r13+7896], xmm4, 1
	vmovq QWORD PTR [r13+7576], xmm5
	vpextrq QWORD PTR [r13+7928], xmm5, 1
	vmovq QWORD PTR [r13+7608], xmm6
	vpextrq QWORD PTR [r13+7960], xmm6, 1
	vmovq QWORD PTR [r13+7640], xmm7
	vpextrq QWORD PTR [r13+7992], xmm7, 1
	vmovq QWORD PTR [r13+7672], xmm8
	vpextrq QWORD PTR [r13+8024], xmm8, 1
	vmovq QWORD PTR [r13+7704], xmm9
	vpextrq QWORD PTR [r13+8056], xmm9, 1
	vmovq QWORD PTR [r13+7736], xmm10
	vpextrq QWORD PTR [r13+8088], xmm10, 1
	mov ebx, 40
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+8096], xmm0
	vpextrq QWORD PTR [r13+8448], xmm0, 1
	vmovq QWORD PTR [r13+8128], xmm1
	vpextrq QWORD PTR [r13+8480], xmm1, 1
	vmovq QWORD PTR [r13+8160], xmm2
	vpextrq QWORD PTR [r13+8512], xmm2, 1
	vmovq QWORD PTR [r13+8192], xmm3
	vpextrq QWORD PTR [r13+8544], xmm3, 1
	vmovq QWORD PTR [r13+8224], xmm4
	vpextrq QWORD PTR [r13+8576], xmm4, 1
	vmovq QWORD PTR [r13+8256], xmm5
	vpextrq QWORD PTR [r13+8608], xmm5, 1
	vmovq QWORD PTR [r13+8288], xmm6
	vpextrq QWORD PTR [r13+8640], xmm6, 1
	vmovq QWORD PTR [r13+8320], xmm7
	vpextrq QWORD PTR [r13+8672], xmm7, 1
	vmovq QWORD PTR [r13+8352], xmm8
	vpextrq QWORD PTR [r13+8704], xmm8, 1
	vmovq QWORD PTR [r13+8384], xmm9
	vpextrq QWORD PTR [r13+8736], xmm9, 1
	vmovq QWORD PTR [r13+8416], xmm10
	vpextrq QWORD PTR [r13+8768], xmm10, 1
	mov ebx, 41
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+8104], xmm0
	vpextrq QWORD PTR [r13+8456], xmm0, 1
	vmovq QWORD PTR [r13+8136], xmm1
	vpextrq QWORD PTR [r13+8488], xmm1, 1
	vmovq QWORD PTR [r13+8168], xmm2
	vpextrq QWORD PTR [r13+8520], xmm2, 1
	vmovq QWORD PTR [r13+8200], xmm3
	vpextrq QWORD PTR [r13+8552], xmm3, 1
	vmovq QWORD PTR [r13+8232], xmm4
	vpextrq QWORD PTR [r13+8584], xmm4, 1
	vmovq QWORD PTR [r13+8264], xmm5
	vpextrq QWORD PTR [r13+8616], xmm5, 1
	vmovq QWORD PTR [r13+8296], xmm6
	vpextrq QWORD PTR [r13+8648], xmm6, 1
	vmovq QWORD PTR [r13+8328], xmm7
	vpextrq QWORD PTR [r13+8680], xmm7, 1
	vmovq QWORD PTR [r13+8360], xmm8
	vpextrq QWORD PTR [r13+8712], xmm8, 1
	vmovq QWORD PTR [r13+8392], xmm9
	vpextrq QWORD PTR [r13+8744], xmm9, 1
	vmovq QWORD PTR [r13+8424], xmm10
	vpextrq QWORD PTR [r13+8776], xmm10, 1
	mov ebx, 42
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+8112], xmm0
	vpextrq QWORD PTR [r13+8464], xmm0, 1
	vmovq QWORD PTR [r13+8144], xmm1
	vpextrq QWORD PTR [r13+8496], xmm1, 1
	vmovq QWORD PTR [r13+8176], xmm2
	vpextrq QWORD PTR [r13+8528], xmm2, 1
	vmovq QWORD PTR [r13+8208], xmm3
	vpextrq QWORD PTR [r13+8560], xmm3, 1
	vmovq QWORD PTR [r13+8240], xmm4
	vpextrq QWORD PTR [r13+8592], xmm4, 1
	vmovq QWORD PTR [r13+8272], xmm5
	vpextrq QWORD PTR [r13+8624], xmm5, 1
	vmovq QWORD PTR [r13+8304], xmm6
	vpextrq QWORD PTR [r13+8656], xmm6, 1
	vmovq QWORD PTR [r13+8336], xmm7
	vpextrq QWORD PTR [r13+8688], xmm7, 1
	vmovq QWORD PTR [r13+8368], xmm8
	vpextrq QWORD PTR [r13+8720], xmm8, 1
	vmovq QWORD PTR [r13+8400], xmm9
	vpextrq QWORD PTR [r13+8752], xmm9, 1
	vmovq QWORD PTR [r13+8432], xmm10
	vpextrq QWORD PTR [r13+8784], xmm10, 1
	mov ebx, 43
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+8120], xmm0
	vpextrq QWORD PTR [r13+8472], xmm0, 1
	vmovq QWORD PTR [r13+8152], xmm1
	vpextrq QWORD PTR [r13+8504], xmm1, 1
	vmovq QWORD PTR [r13+8184], xmm2
	vpextrq QWORD PTR [r13+8536], xmm2, 1
	vmovq QWORD PTR [r13+8216], xmm3
	vpextrq QWORD PTR [r13+8568], xmm3, 1
	vmovq QWORD PTR [r13+8248], xmm4
	vpextrq QWORD PTR [r13+8600], xmm4, 1
	vmovq QWORD PTR [r13+8280], xmm5
	vpextrq QWORD PTR [r13+8632], xmm5, 1
	vmovq QWORD PTR [r13+8312], xmm6
	vpextrq QWORD PTR [r13+8664], xmm6, 1
	vmovq QWORD PTR [r13+8344], xmm7
	vpextrq QWORD PTR [r13+8696], xmm7, 1
	vmovq QWORD PTR [r13+8376], xmm8
	vpextrq QWORD PTR [r13+8728], xmm8, 1
	vmovq QWORD PTR [r13+8408], xmm9
	vpextrq QWORD PTR [r13+8760], xmm9, 1
	vmovq QWORD PTR [r13+8440], xmm10
	vpextrq QWORD PTR [r13+8792], xmm10, 1
	mov ebx, 44
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+8800], xmm0
	vpextrq QWORD PTR [r13+9152], xmm0, 1
	vmovq QWORD PTR [r13+8832], xmm1
	vpextrq QWORD PTR [r13+9184], xmm1, 1
	vmovq QWORD PTR [r13+8864], xmm2
	vpextrq QWORD PTR [r13+9216], xmm2, 1
	vmovq QWORD PTR [r13+8896], xmm3
	vpextrq QWORD PTR [r13+9248], xmm3, 1
	vmovq QWORD PTR [r13+8928], xmm4
	vpextrq QWORD PTR [r13+9280], xmm4, 1
	vmovq QWORD PTR [r13+8960], xmm5
	vpextrq QWORD PTR [r13+9312], xmm5, 1
	vmovq QWORD PTR [r13+8992], xmm6
	vpextrq QWORD PTR [r13+9344], xmm6, 1
	vmovq QWORD PTR [r13+9024], xmm7
	vpextrq QWORD PTR [r13+9376], xmm7, 1
	vmovq QWORD PTR [r13+9056], xmm8
	vpextrq QWORD PTR [r13+9408], xmm8, 1
	vmovq QWORD PTR [r13+9088], xmm9
	vpextrq QWORD PTR [r13+9440], xmm9, 1
	vmovq QWORD PTR [r13+9120], xmm10
	vpextrq QWORD PTR [r13+9472], xmm10, 1
	mov ebx, 45
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+8808], xmm0
	vpextrq QWORD PTR [r13+9160], xmm0, 1
	vmovq QWORD PTR [r13+8840], xmm1
	vpextrq QWORD PTR [r13+9192], xmm1, 1
	vmovq QWORD PTR [r13+8872], xmm2
	vpextrq QWORD PTR [r13+9224], xmm2, 1
	vmovq QWORD PTR [r13+8904], xmm3
	vpextrq QWORD PTR [r13+9256], xmm3, 1
	vmovq QWORD PTR [r13+8936], xmm4
	vpextrq QWORD PTR [r13+9288], xmm4, 1
	vmovq QWORD PTR [r13+8968], xmm5
	vpextrq QWORD PTR [r13+9320], xmm5, 1
	vmovq QWORD PTR [r13+9000], xmm6
	vpextrq QWORD PTR [r13+9352], xmm6, 1
	vmovq QWORD PTR [r13+9032], xmm7
	vpextrq QWORD PTR [r13+9384], xmm7, 1
	vmovq QWORD PTR [r13+9064], xmm8
	vpextrq QWORD PTR [r13+9416], xmm8, 1
	vmovq QWORD PTR [r13+9096], xmm9
	vpextrq QWORD PTR [r13+9448], xmm9, 1
	vmovq QWORD PTR [r13+9128], xmm10
	vpextrq QWORD PTR [r13+9480], xmm10, 1
	mov ebx, 46
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+8816], xmm0
	vpextrq QWORD PTR [r13+9168], xmm0, 1
	vmovq QWORD PTR [r13+8848], xmm1
	vpextrq QWORD PTR [r13+9200], xmm1, 1
	vmovq QWORD PTR [r13+8880], xmm2
	vpextrq QWORD PTR [r13+9232], xmm2, 1
	vmovq QWORD PTR [r13+8912], xmm3
	vpextrq QWORD PTR [r13+9264], xmm3, 1
	vmovq QWORD PTR [r13+8944], xmm4
	vpextrq QWORD PTR [r13+9296], xmm4, 1
	vmovq QWORD PTR [r13+8976], xmm5
	vpextrq QWORD PTR [r13+9328], xmm5, 1
	vmovq QWORD PTR [r13+9008], xmm6
	vpextrq QWORD PTR [r13+9360], xmm6, 1
	vmovq QWORD PTR [r13+9040], xmm7
	vpextrq QWORD PTR [r13+9392], xmm7, 1
	vmovq QWORD PTR [r13+9072], xmm8
	vpextrq QWORD PTR [r13+9424], xmm8, 1
	vmovq QWORD PTR [r13+9104], xmm9
	vpextrq QWORD PTR [r13+9456], xmm9, 1
	vmovq QWORD PTR [r13+9136], xmm10
	vpextrq QWORD PTR [r13+9488], xmm10, 1
	mov ebx, 47
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+8824], xmm0
	vpextrq QWORD PTR [r13+9176], xmm0, 1
	vmovq QWORD PTR [r13+8856], xmm1
	vpextrq QWORD PTR [r13+9208], xmm1, 1
	vmovq QWORD PTR [r13+8888], xmm2
	vpextrq QWORD PTR [r13+9240], xmm2, 1
	vmovq QWORD PTR [r13+8920], xmm3
	vpextrq QWORD PTR [r13+9272], xmm3, 1
	vmovq QWORD PTR [r13+8952], xmm4
	vpextrq QWORD PTR [r13+9304], xmm4, 1
	vmovq QWORD PTR [r13+8984], xmm5
	vpextrq QWORD PTR [r13+9336], xmm5, 1
	vmovq QWORD PTR [r13+9016], xmm6
	vpextrq QWORD PTR [r13+9368], xmm6, 1
	vmovq QWORD PTR [r13+9048], xmm7
	vpextrq QWORD PTR [r13+9400], xmm7, 1
	vmovq QWORD PTR [r13+9080], xmm8
	vpextrq QWORD PTR [r13+9432], xmm8, 1
	vmovq QWORD PTR [r13+9112], xmm9
	vpextrq QWORD PTR [r13+9464], xmm9, 1
	vmovq QWORD PTR [r13+9144], xmm10
	vpextrq QWORD PTR [r13+9496], xmm10, 1
	mov ebx, 48
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+9504], xmm0
	vpextrq QWORD PTR [r13+9856], xmm0, 1
	vmovq QWORD PTR [r13+9536], xmm1
	vpextrq QWORD PTR [r13+9888], xmm1, 1
	vmovq QWORD PTR [r13+9568], xmm2
	vpextrq QWORD PTR [r13+9920], xmm2, 1
	vmovq QWORD PTR [r13+9600], xmm3
	vpextrq QWORD PTR [r13+9952], xmm3, 1
	vmovq QWORD PTR [r13+9632], xmm4
	vpextrq QWORD PTR [r13+9984], xmm4, 1
	vmovq QWORD PTR [r13+9664], xmm5
	vpextrq QWORD PTR [r13+10016], xmm5, 1
	vmovq QWORD PTR [r13+9696], xmm6
	vpextrq QWORD PTR [r13+10048], xmm6, 1
	vmovq QWORD PTR [r13+9728], xmm7
	vpextrq QWORD PTR [r13+10080], xmm7, 1
	vmovq QWORD PTR [r13+9760], xmm8
	vpextrq QWORD PTR [r13+10112], xmm8, 1
	vmovq QWORD PTR [r13+9792], xmm9
	vpextrq QWORD PTR [r13+10144], xmm9, 1
	vmovq QWORD PTR [r13+9824], xmm10
	vpextrq QWORD PTR [r13+10176], xmm10, 1
	mov ebx, 49
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+9512], xmm0
	vpextrq QWORD PTR [r13+9864], xmm0, 1
	vmovq QWORD PTR [r13+9544], xmm1
	vpextrq QWORD PTR [r13+9896], xmm1, 1
	vmovq QWORD PTR [r13+9576], xmm2
	vpextrq QWORD PTR [r13+9928], xmm2, 1
	vmovq QWORD PTR [r13+9608], xmm3
	vpextrq QWORD PTR [r13+9960], xmm3, 1
	vmovq QWORD PTR [r13+9640], xmm4
	vpextrq QWORD PTR [r13+9992], xmm4, 1
	vmovq QWORD PTR [r13+9672], xmm5
	vpextrq QWORD PTR [r13+10024], xmm5, 1
	vmovq QWORD PTR [r13+9704], xmm6
	vpextrq QWORD PTR [r13+10056], xmm6, 1
	vmovq QWORD PTR [r13+9736], xmm7
	vpextrq QWORD PTR [r13+10088], xmm7, 1
	vmovq QWORD PTR [r13+9768], xmm8
	vpextrq QWORD PTR [r13+10120], xmm8, 1
	vmovq QWORD PTR [r13+9800], xmm9
	vpextrq QWORD PTR [r13+10152], xmm9, 1
	vmovq QWORD PTR [r13+9832], xmm10
	vpextrq QWORD PTR [r13+10184], xmm10, 1
	mov ebx, 50
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+9520], xmm0
	vpextrq QWORD PTR [r13+9872], xmm0, 1
	vmovq QWORD PTR [r13+9552], xmm1
	vpextrq QWORD PTR [r13+9904], xmm1, 1
	vmovq QWORD PTR [r13+9584], xmm2
	vpextrq QWORD PTR [r13+9936], xmm2, 1
	vmovq QWORD PTR [r13+9616], xmm3
	vpextrq QWORD PTR [r13+9968], xmm3, 1
	vmovq QWORD PTR [r13+9648], xmm4
	vpextrq QWORD PTR [r13+10000], xmm4, 1
	vmovq QWORD PTR [r13+9680], xmm5
	vpextrq QWORD PTR [r13+10032], xmm5, 1
	vmovq QWORD PTR [r13+9712], xmm6
	vpextrq QWORD PTR [r13+10064], xmm6, 1
	vmovq QWORD PTR [r13+9744], xmm7
	vpextrq QWORD PTR [r13+10096], xmm7, 1
	vmovq QWORD PTR [r13+9776], xmm8
	vpextrq QWORD PTR [r13+10128], xmm8, 1
	vmovq QWORD PTR [r13+9808], xmm9
	vpextrq QWORD PTR [r13+10160], xmm9, 1
	vmovq QWORD PTR [r13+9840], xmm10
	vpextrq QWORD PTR [r13+10192], xmm10, 1
	mov ebx, 51
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+9528], xmm0
	vpextrq QWORD PTR [r13+9880], xmm0, 1
	vmovq QWORD PTR [r13+9560], xmm1
	vpextrq QWORD PTR [r13+9912], xmm1, 1
	vmovq QWORD PTR [r13+9592], xmm2
	vpextrq QWORD PTR [r13+9944], xmm2, 1
	vmovq QWORD PTR [r13+9624], xmm3
	vpextrq QWORD PTR [r13+9976], xmm3, 1
	vmovq QWORD PTR [r13+9656], xmm4
	vpextrq QWORD PTR [r13+10008], xmm4, 1
	vmovq QWORD PTR [r13+9688], xmm5
	vpextrq QWORD PTR [r13+10040], xmm5, 1
	vmovq QWORD PTR [r13+9720], xmm6
	vpextrq QWORD PTR [r13+10072], xmm6, 1
	vmovq QWORD PTR [r13+9752], xmm7
	vpextrq QWORD PTR [r13+10104], xmm7, 1
	vmovq QWORD PTR [r13+9784], xmm8
	vpextrq QWORD PTR [r13+10136], xmm8, 1
	vmovq QWORD PTR [r13+9816], xmm9
	vpextrq QWORD PTR [r13+10168], xmm9, 1
	vmovq QWORD PTR [r13+9848], xmm10
	vpextrq QWORD PTR [r13+10200], xmm10, 1
	mov ebx, 52
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+10208], xmm0
	vpextrq QWORD PTR [r13+10560], xmm0, 1
	vmovq QWORD PTR [r13+10240], xmm1
	vpextrq QWORD PTR [r13+10592], xmm1, 1
	vmovq QWORD PTR [r13+10272], xmm2
	vpextrq QWORD PTR [r13+10624], xmm2, 1
	vmovq QWORD PTR [r13+10304], xmm3
	vpextrq QWORD PTR [r13+10656], xmm3, 1
	vmovq QWORD PTR [r13+10336], xmm4
	vpextrq QWORD PTR [r13+10688], xmm4, 1
	vmovq QWORD PTR [r13+10368], xmm5
	vpextrq QWORD PTR [r13+10720], xmm5, 1
	vmovq QWORD PTR [r13+10400], xmm6
	vpextrq QWORD PTR [r13+10752], xmm6, 1
	vmovq QWORD PTR [r13+10432], xmm7
	vpextrq QWORD PTR [r13+10784], xmm7, 1
	vmovq QWORD PTR [r13+10464], xmm8
	vpextrq QWORD PTR [r13+10816], xmm8, 1
	vmovq QWORD PTR [r13+10496], xmm9
	vpextrq QWORD PTR [r13+10848], xmm9, 1
	vmovq QWORD PTR [r13+10528], xmm10
	vpextrq QWORD PTR [r13+10880], xmm10, 1
	mov ebx, 53
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+10216], xmm0
	vpextrq QWORD PTR [r13+10568], xmm0, 1
	vmovq QWORD PTR [r13+10248], xmm1
	vpextrq QWORD PTR [r13+10600], xmm1, 1
	vmovq QWORD PTR [r13+10280], xmm2
	vpextrq QWORD PTR [r13+10632], xmm2, 1
	vmovq QWORD PTR [r13+10312], xmm3
	vpextrq QWORD PTR [r13+10664], xmm3, 1
	vmovq QWORD PTR [r13+10344], xmm4
	vpextrq QWORD PTR [r13+10696], xmm4, 1
	vmovq QWORD PTR [r13+10376], xmm5
	vpextrq QWORD PTR [r13+10728], xmm5, 1
	vmovq QWORD PTR [r13+10408], xmm6
	vpextrq QWORD PTR [r13+10760], xmm6, 1
	vmovq QWORD PTR [r13+10440], xmm7
	vpextrq QWORD PTR [r13+10792], xmm7, 1
	vmovq QWORD PTR [r13+10472], xmm8
	vpextrq QWORD PTR [r13+10824], xmm8, 1
	vmovq QWORD PTR [r13+10504], xmm9
	vpextrq QWORD PTR [r13+10856], xmm9, 1
	vmovq QWORD PTR [r13+10536], xmm10
	vpextrq QWORD PTR [r13+10888], xmm10, 1
	mov ebx, 54
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+10224], xmm0
	vpextrq QWORD PTR [r13+10576], xmm0, 1
	vmovq QWORD PTR [r13+10256], xmm1
	vpextrq QWORD PTR [r13+10608], xmm1, 1
	vmovq QWORD PTR [r13+10288], xmm2
	vpextrq QWORD PTR [r13+10640], xmm2, 1
	vmovq QWORD PTR [r13+10320], xmm3
	vpextrq QWORD PTR [r13+10672], xmm3, 1
	vmovq QWORD PTR [r13+10352], xmm4
	vpextrq QWORD PTR [r13+10704], xmm4, 1
	vmovq QWORD PTR [r13+10384], xmm5
	vpextrq QWORD PTR [r13+10736], xmm5, 1
	vmovq QWORD PTR [r13+10416], xmm6
	vpextrq QWORD PTR [r13+10768], xmm6, 1
	vmovq QWORD PTR [r13+10448], xmm7
	vpextrq QWORD PTR [r13+10800], xmm7, 1
	vmovq QWORD PTR [r13+10480], xmm8
	vpextrq QWORD PTR [r13+10832], xmm8, 1
	vmovq QWORD PTR [r13+10512], xmm9
	vpextrq QWORD PTR [r13+10864], xmm9, 1
	vmovq QWORD PTR [r13+10544], xmm10
	vpextrq QWORD PTR [r13+10896], xmm10, 1
	mov ebx, 55
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+10232], xmm0
	vpextrq QWORD PTR [r13+10584], xmm0, 1
	vmovq QWORD PTR [r13+10264], xmm1
	vpextrq QWORD PTR [r13+10616], xmm1, 1
	vmovq QWORD PTR [r13+10296], xmm2
	vpextrq QWORD PTR [r13+10648], xmm2, 1
	vmovq QWORD PTR [r13+10328], xmm3
	vpextrq QWORD PTR [r13+10680], xmm3, 1
	vmovq QWORD PTR [r13+10360], xmm4
	vpextrq QWORD PTR [r13+10712], xmm4, 1
	vmovq QWORD PTR [r13+10392], xmm5
	vpextrq QWORD PTR [r13+10744], xmm5, 1
	vmovq QWORD PTR [r13+10424], xmm6
	vpextrq QWORD PTR [r13+10776], xmm6, 1
	vmovq QWORD PTR [r13+10456], xmm7
	vpextrq QWORD PTR [r13+10808], xmm7, 1
	vmovq QWORD PTR [r13+10488], xmm8
	vpextrq QWORD PTR [r13+10840], xmm8, 1
	vmovq QWORD PTR [r13+10520], xmm9
	vpextrq QWORD PTR [r13+10872], xmm9, 1
	vmovq QWORD PTR [r13+10552], xmm10
	vpextrq QWORD PTR [r13+10904], xmm10, 1
	mov ebx, 56
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+10912], xmm0
	vpextrq QWORD PTR [r13+11264], xmm0, 1
	vmovq QWORD PTR [r13+10944], xmm1
	vpextrq QWORD PTR [r13+11296], xmm1, 1
	vmovq QWORD PTR [r13+10976], xmm2
	vpextrq QWORD PTR [r13+11328], xmm2, 1
	vmovq QWORD PTR [r13+11008], xmm3
	vpextrq QWORD PTR [r13+11360], xmm3, 1
	vmovq QWORD PTR [r13+11040], xmm4
	vpextrq QWORD PTR [r13+11392], xmm4, 1
	vmovq QWORD PTR [r13+11072], xmm5
	vpextrq QWORD PTR [r13+11424], xmm5, 1
	vmovq QWORD PTR [r13+11104], xmm6
	vpextrq QWORD PTR [r13+11456], xmm6, 1
	vmovq QWORD PTR [r13+11136], xmm7
	vpextrq QWORD PTR [r13+11488], xmm7, 1
	vmovq QWORD PTR [r13+11168], xmm8
	vpextrq QWORD PTR [r13+11520], xmm8, 1
	vmovq QWORD PTR [r13+11200], xmm9
	vpextrq QWORD PTR [r13+11552], xmm9, 1
	vmovq QWORD PTR [r13+11232], xmm10
	vpextrq QWORD PTR [r13+11584], xmm10, 1
	mov ebx, 57
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+10920], xmm0
	vpextrq QWORD PTR [r13+11272], xmm0, 1
	vmovq QWORD PTR [r13+10952], xmm1
	vpextrq QWORD PTR [r13+11304], xmm1, 1
	vmovq QWORD PTR [r13+10984], xmm2
	vpextrq QWORD PTR [r13+11336], xmm2, 1
	vmovq QWORD PTR [r13+11016], xmm3
	vpextrq QWORD PTR [r13+11368], xmm3, 1
	vmovq QWORD PTR [r13+11048], xmm4
	vpextrq QWORD PTR [r13+11400], xmm4, 1
	vmovq QWORD PTR [r13+11080], xmm5
	vpextrq QWORD PTR [r13+11432], xmm5, 1
	vmovq QWORD PTR [r13+11112], xmm6
	vpextrq QWORD PTR [r13+11464], xmm6, 1
	vmovq QWORD PTR [r13+11144], xmm7
	vpextrq QWORD PTR [r13+11496], xmm7, 1
	vmovq QWORD PTR [r13+11176], xmm8
	vpextrq QWORD PTR [r13+11528], xmm8, 1
	vmovq QWORD PTR [r13+11208], xmm9
	vpextrq QWORD PTR [r13+11560], xmm9, 1
	vmovq QWORD PTR [r13+11240], xmm10
	vpextrq QWORD PTR [r13+11592], xmm10, 1
	mov ebx, 58
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+10928], xmm0
	vpextrq QWORD PTR [r13+11280], xmm0, 1
	vmovq QWORD PTR [r13+10960], xmm1
	vpextrq QWORD PTR [r13+11312], xmm1, 1
	vmovq QWORD PTR [r13+10992], xmm2
	vpextrq QWORD PTR [r13+11344], xmm2, 1
	vmovq QWORD PTR [r13+11024], xmm3
	vpextrq QWORD PTR [r13+11376], xmm3, 1
	vmovq QWORD PTR [r13+11056], xmm4
	vpextrq QWORD PTR [r13+11408], xmm4, 1
	vmovq QWORD PTR [r13+11088], xmm5
	vpextrq QWORD PTR [r13+11440], xmm5, 1
	vmovq QWORD PTR [r13+11120], xmm6
	vpextrq QWORD PTR [r13+11472], xmm6, 1
	vmovq QWORD PTR [r13+11152], xmm7
	vpextrq QWORD PTR [r13+11504], xmm7, 1
	vmovq QWORD PTR [r13+11184], xmm8
	vpextrq QWORD PTR [r13+11536], xmm8, 1
	vmovq QWORD PTR [r13+11216], xmm9
	vpextrq QWORD PTR [r13+11568], xmm9, 1
	vmovq QWORD PTR [r13+11248], xmm10
	vpextrq QWORD PTR [r13+11600], xmm10, 1
	mov ebx, 59
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+10936], xmm0
	vpextrq QWORD PTR [r13+11288], xmm0, 1
	vmovq QWORD PTR [r13+10968], xmm1
	vpextrq QWORD PTR [r13+11320], xmm1, 1
	vmovq QWORD PTR [r13+11000], xmm2
	vpextrq QWORD PTR [r13+11352], xmm2, 1
	vmovq QWORD PTR [r13+11032], xmm3
	vpextrq QWORD PTR [r13+11384], xmm3, 1
	vmovq QWORD PTR [r13+11064], xmm4
	vpextrq QWORD PTR [r13+11416], xmm4, 1
	vmovq QWORD PTR [r13+11096], xmm5
	vpextrq QWORD PTR [r13+11448], xmm5, 1
	vmovq QWORD PTR [r13+11128], xmm6
	vpextrq QWORD PTR [r13+11480], xmm6, 1
	vmovq QWORD PTR [r13+11160], xmm7
	vpextrq QWORD PTR [r13+11512], xmm7, 1
	vmovq QWORD PTR [r13+11192], xmm8
	vpextrq QWORD PTR [r13+11544], xmm8, 1
	vmovq QWORD PTR [r13+11224], xmm9
	vpextrq QWORD PTR [r13+11576], xmm9, 1
	vmovq QWORD PTR [r13+11256], xmm10
	vpextrq QWORD PTR [r13+11608], xmm10, 1
	mov ebx, 60
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+11616], xmm0
	vpextrq QWORD PTR [r13+11968], xmm0, 1
	vmovq QWORD PTR [r13+11648], xmm1
	vpextrq QWORD PTR [r13+12000], xmm1, 1
	vmovq QWORD PTR [r13+11680], xmm2
	vpextrq QWORD PTR [r13+12032], xmm2, 1
	vmovq QWORD PTR [r13+11712], xmm3
	vpextrq QWORD PTR [r13+12064], xmm3, 1
	vmovq QWORD PTR [r13+11744], xmm4
	vpextrq QWORD PTR [r13+12096], xmm4, 1
	vmovq QWORD PTR [r13+11776], xmm5
	vpextrq QWORD PTR [r13+12128], xmm5, 1
	vmovq QWORD PTR [r13+11808], xmm6
	vpextrq QWORD PTR [r13+12160], xmm6, 1
	vmovq QWORD PTR [r13+11840], xmm7
	vpextrq QWORD PTR [r13+12192], xmm7, 1
	vmovq QWORD PTR [r13+11872], xmm8
	vpextrq QWORD PTR [r13+12224], xmm8, 1
	vmovq QWORD PTR [r13+11904], xmm9
	vpextrq QWORD PTR [r13+12256], xmm9, 1
	vmovq QWORD PTR [r13+11936], xmm10
	vpextrq QWORD PTR [r13+12288], xmm10, 1
	mov ebx, 61
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+11624], xmm0
	vpextrq QWORD PTR [r13+11976], xmm0, 1
	vmovq QWORD PTR [r13+11656], xmm1
	vpextrq QWORD PTR [r13+12008], xmm1, 1
	vmovq QWORD PTR [r13+11688], xmm2
	vpextrq QWORD PTR [r13+12040], xmm2, 1
	vmovq QWORD PTR [r13+11720], xmm3
	vpextrq QWORD PTR [r13+12072], xmm3, 1
	vmovq QWORD PTR [r13+11752], xmm4
	vpextrq QWORD PTR [r13+12104], xmm4, 1
	vmovq QWORD PTR [r13+11784], xmm5
	vpextrq QWORD PTR [r13+12136], xmm5, 1
	vmovq QWORD PTR [r13+11816], xmm6
	vpextrq QWORD PTR [r13+12168], xmm6, 1
	vmovq QWORD PTR [r13+11848], xmm7
	vpextrq QWORD PTR [r13+12200], xmm7, 1
	vmovq QWORD PTR [r13+11880], xmm8
	vpextrq QWORD PTR [r13+12232], xmm8, 1
	vmovq QWORD PTR [r13+11912], xmm9
	vpextrq QWORD PTR [r13+12264], xmm9, 1
	vmovq QWORD PTR [r13+11944], xmm10
	vpextrq QWORD PTR [r13+12296], xmm10, 1
	mov ebx, 62
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+11632], xmm0
	vpextrq QWORD PTR [r13+11984], xmm0, 1
	vmovq QWORD PTR [r13+11664], xmm1
	vpextrq QWORD PTR [r13+12016], xmm1, 1
	vmovq QWORD PTR [r13+11696], xmm2
	vpextrq QWORD PTR [r13+12048], xmm2, 1
	vmovq QWORD PTR [r13+11728], xmm3
	vpextrq QWORD PTR [r13+12080], xmm3, 1
	vmovq QWORD PTR [r13+11760], xmm4
	vpextrq QWORD PTR [r13+12112], xmm4, 1
	vmovq QWORD PTR [r13+11792], xmm5
	vpextrq QWORD PTR [r13+12144], xmm5, 1
	vmovq QWORD PTR [r13+11824], xmm6
	vpextrq QWORD PTR [r13+12176], xmm6, 1
	vmovq QWORD PTR [r13+11856], xmm7
	vpextrq QWORD PTR [r13+12208], xmm7, 1
	vmovq QWORD PTR [r13+11888], xmm8
	vpextrq QWORD PTR [r13+12240], xmm8, 1
	vmovq QWORD PTR [r13+11920], xmm9
	vpextrq QWORD PTR [r13+12272], xmm9, 1
	vmovq QWORD PTR [r13+11952], xmm10
	vpextrq QWORD PTR [r13+12304], xmm10, 1
	mov ebx, 63
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+11640], xmm0
	vpextrq QWORD PTR [r13+11992], xmm0, 1
	vmovq QWORD PTR [r13+11672], xmm1
	vpextrq QWORD PTR [r13+12024], xmm1, 1
	vmovq QWORD PTR [r13+11704], xmm2
	vpextrq QWORD PTR [r13+12056], xmm2, 1
	vmovq QWORD PTR [r13+11736], xmm3
	vpextrq QWORD PTR [r13+12088], xmm3, 1
	vmovq QWORD PTR [r13+11768], xmm4
	vpextrq QWORD PTR [r13+12120], xmm4, 1
	vmovq QWORD PTR [r13+11800], xmm5
	vpextrq QWORD PTR [r13+12152], xmm5, 1
	vmovq QWORD PTR [r13+11832], xmm6
	vpextrq QWORD PTR [r13+12184], xmm6, 1
	vmovq QWORD PTR [r13+11864], xmm7
	vpextrq QWORD PTR [r13+12216], xmm7, 1
	vmovq QWORD PTR [r13+11896], xmm8
	vpextrq QWORD PTR [r13+12248], xmm8, 1
	vmovq QWORD PTR [r13+11928], xmm9
	vpextrq QWORD PTR [r13+12280], xmm9, 1
	vmovq QWORD PTR [r13+11960], xmm10
	vpextrq QWORD PTR [r13+12312], xmm10, 1
	mov ebx, 64
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+12320], xmm0
	vpextrq QWORD PTR [r13+12672], xmm0, 1
	vmovq QWORD PTR [r13+12352], xmm1
	vpextrq QWORD PTR [r13+12704], xmm1, 1
	vmovq QWORD PTR [r13+12384], xmm2
	vpextrq QWORD PTR [r13+12736], xmm2, 1
	vmovq QWORD PTR [r13+12416], xmm3
	vpextrq QWORD PTR [r13+12768], xmm3, 1
	vmovq QWORD PTR [r13+12448], xmm4
	vpextrq QWORD PTR [r13+12800], xmm4, 1
	vmovq QWORD PTR [r13+12480], xmm5
	vpextrq QWORD PTR [r13+12832], xmm5, 1
	vmovq QWORD PTR [r13+12512], xmm6
	vpextrq QWORD PTR [r13+12864], xmm6, 1
	vmovq QWORD PTR [r13+12544], xmm7
	vpextrq QWORD PTR [r13+12896], xmm7, 1
	vmovq QWORD PTR [r13+12576], xmm8
	vpextrq QWORD PTR [r13+12928], xmm8, 1
	vmovq QWORD PTR [r13+12608], xmm9
	vpextrq QWORD PTR [r13+12960], xmm9, 1
	vmovq QWORD PTR [r13+12640], xmm10
	vpextrq QWORD PTR [r13+12992], xmm10, 1
	mov ebx, 65
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+12328], xmm0
	vpextrq QWORD PTR [r13+12680], xmm0, 1
	vmovq QWORD PTR [r13+12360], xmm1
	vpextrq QWORD PTR [r13+12712], xmm1, 1
	vmovq QWORD PTR [r13+12392], xmm2
	vpextrq QWORD PTR [r13+12744], xmm2, 1
	vmovq QWORD PTR [r13+12424], xmm3
	vpextrq QWORD PTR [r13+12776], xmm3, 1
	vmovq QWORD PTR [r13+12456], xmm4
	vpextrq QWORD PTR [r13+12808], xmm4, 1
	vmovq QWORD PTR [r13+12488], xmm5
	vpextrq QWORD PTR [r13+12840], xmm5, 1
	vmovq QWORD PTR [r13+12520], xmm6
	vpextrq QWORD PTR [r13+12872], xmm6, 1
	vmovq QWORD PTR [r13+12552], xmm7
	vpextrq QWORD PTR [r13+12904], xmm7, 1
	vmovq QWORD PTR [r13+12584], xmm8
	vpextrq QWORD PTR [r13+12936], xmm8, 1
	vmovq QWORD PTR [r13+12616], xmm9
	vpextrq QWORD PTR [r13+12968], xmm9, 1
	vmovq QWORD PTR [r13+12648], xmm10
	vpextrq QWORD PTR [r13+13000], xmm10, 1
	mov ebx, 66
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+12336], xmm0
	vpextrq QWORD PTR [r13+12688], xmm0, 1
	vmovq QWORD PTR [r13+12368], xmm1
	vpextrq QWORD PTR [r13+12720], xmm1, 1
	vmovq QWORD PTR [r13+12400], xmm2
	vpextrq QWORD PTR [r13+12752], xmm2, 1
	vmovq QWORD PTR [r13+12432], xmm3
	vpextrq QWORD PTR [r13+12784], xmm3, 1
	vmovq QWORD PTR [r13+12464], xmm4
	vpextrq QWORD PTR [r13+12816], xmm4, 1
	vmovq QWORD PTR [r13+12496], xmm5
	vpextrq QWORD PTR [r13+12848], xmm5, 1
	vmovq QWORD PTR [r13+12528], xmm6
	vpextrq QWORD PTR [r13+12880], xmm6, 1
	vmovq QWORD PTR [r13+12560], xmm7
	vpextrq QWORD PTR [r13+12912], xmm7, 1
	vmovq QWORD PTR [r13+12592], xmm8
	vpextrq QWORD PTR [r13+12944], xmm8, 1
	vmovq QWORD PTR [r13+12624], xmm9
	vpextrq QWORD PTR [r13+12976], xmm9, 1
	vmovq QWORD PTR [r13+12656], xmm10
	vpextrq QWORD PTR [r13+13008], xmm10, 1
	mov ebx, 67
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+12344], xmm0
	vpextrq QWORD PTR [r13+12696], xmm0, 1
	vmovq QWORD PTR [r13+12376], xmm1
	vpextrq QWORD PTR [r13+12728], xmm1, 1
	vmovq QWORD PTR [r13+12408], xmm2
	vpextrq QWORD PTR [r13+12760], xmm2, 1
	vmovq QWORD PTR [r13+12440], xmm3
	vpextrq QWORD PTR [r13+12792], xmm3, 1
	vmovq QWORD PTR [r13+12472], xmm4
	vpextrq QWORD PTR [r13+12824], xmm4, 1
	vmovq QWORD PTR [r13+12504], xmm5
	vpextrq QWORD PTR [r13+12856], xmm5, 1
	vmovq QWORD PTR [r13+12536], xmm6
	vpextrq QWORD PTR [r13+12888], xmm6, 1
	vmovq QWORD PTR [r13+12568], xmm7
	vpextrq QWORD PTR [r13+12920], xmm7, 1
	vmovq QWORD PTR [r13+12600], xmm8
	vpextrq QWORD PTR [r13+12952], xmm8, 1
	vmovq QWORD PTR [r13+12632], xmm9
	vpextrq QWORD PTR [r13+12984], xmm9, 1
	vmovq QWORD PTR [r13+12664], xmm10
	vpextrq QWORD PTR [r13+13016], xmm10, 1
	mov ebx, 68
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+13024], xmm0
	vpextrq QWORD PTR [r13+13376], xmm0, 1
	vmovq QWORD PTR [r13+13056], xmm1
	vpextrq QWORD PTR [r13+13408], xmm1, 1
	vmovq QWORD PTR [r13+13088], xmm2
	vpextrq QWORD PTR [r13+13440], xmm2, 1
	vmovq QWORD PTR [r13+13120], xmm3
	vpextrq QWORD PTR [r13+13472], xmm3, 1
	vmovq QWORD PTR [r13+13152], xmm4
	vpextrq QWORD PTR [r13+13504], xmm4, 1
	vmovq QWORD PTR [r13+13184], xmm5
	vpextrq QWORD PTR [r13+13536], xmm5, 1
	vmovq QWORD PTR [r13+13216], xmm6
	vpextrq QWORD PTR [r13+13568], xmm6, 1
	vmovq QWORD PTR [r13+13248], xmm7
	vpextrq QWORD PTR [r13+13600], xmm7, 1
	vmovq QWORD PTR [r13+13280], xmm8
	vpextrq QWORD PTR [r13+13632], xmm8, 1
	vmovq QWORD PTR [r13+13312], xmm9
	vpextrq QWORD PTR [r13+13664], xmm9, 1
	vmovq QWORD PTR [r13+13344], xmm10
	vpextrq QWORD PTR [r13+13696], xmm10, 1
	mov ebx, 69
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+13032], xmm0
	vpextrq QWORD PTR [r13+13384], xmm0, 1
	vmovq QWORD PTR [r13+13064], xmm1
	vpextrq QWORD PTR [r13+13416], xmm1, 1
	vmovq QWORD PTR [r13+13096], xmm2
	vpextrq QWORD PTR [r13+13448], xmm2, 1
	vmovq QWORD PTR [r13+13128], xmm3
	vpextrq QWORD PTR [r13+13480], xmm3, 1
	vmovq QWORD PTR [r13+13160], xmm4
	vpextrq QWORD PTR [r13+13512], xmm4, 1
	vmovq QWORD PTR [r13+13192], xmm5
	vpextrq QWORD PTR [r13+13544], xmm5, 1
	vmovq QWORD PTR [r13+13224], xmm6
	vpextrq QWORD PTR [r13+13576], xmm6, 1
	vmovq QWORD PTR [r13+13256], xmm7
	vpextrq QWORD PTR [r13+13608], xmm7, 1
	vmovq QWORD PTR [r13+13288], xmm8
	vpextrq QWORD PTR [r13+13640], xmm8, 1
	vmovq QWORD PTR [r13+13320], xmm9
	vpextrq QWORD PTR [r13+13672], xmm9, 1
	vmovq QWORD PTR [r13+13352], xmm10
	vpextrq QWORD PTR [r13+13704], xmm10, 1
	mov ebx, 70
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+13040], xmm0
	vpextrq QWORD PTR [r13+13392], xmm0, 1
	vmovq QWORD PTR [r13+13072], xmm1
	vpextrq QWORD PTR [r13+13424], xmm1, 1
	vmovq QWORD PTR [r13+13104], xmm2
	vpextrq QWORD PTR [r13+13456], xmm2, 1
	vmovq QWORD PTR [r13+13136], xmm3
	vpextrq QWORD PTR [r13+13488], xmm3, 1
	vmovq QWORD PTR [r13+13168], xmm4
	vpextrq QWORD PTR [r13+13520], xmm4, 1
	vmovq QWORD PTR [r13+13200], xmm5
	vpextrq QWORD PTR [r13+13552], xmm5, 1
	vmovq QWORD PTR [r13+13232], xmm6
	vpextrq QWORD PTR [r13+13584], xmm6, 1
	vmovq QWORD PTR [r13+13264], xmm7
	vpextrq QWORD PTR [r13+13616], xmm7, 1
	vmovq QWORD PTR [r13+13296], xmm8
	vpextrq QWORD PTR [r13+13648], xmm8, 1
	vmovq QWORD PTR [r13+13328], xmm9
	vpextrq QWORD PTR [r13+13680], xmm9, 1
	vmovq QWORD PTR [r13+13360], xmm10
	vpextrq QWORD PTR [r13+13712], xmm10, 1
	mov ebx, 71
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+13048], xmm0
	vpextrq QWORD PTR [r13+13400], xmm0, 1
	vmovq QWORD PTR [r13+13080], xmm1
	vpextrq QWORD PTR [r13+13432], xmm1, 1
	vmovq QWORD PTR [r13+13112], xmm2
	vpextrq QWORD PTR [r13+13464], xmm2, 1
	vmovq QWORD PTR [r13+13144], xmm3
	vpextrq QWORD PTR [r13+13496], xmm3, 1
	vmovq QWORD PTR [r13+13176], xmm4
	vpextrq QWORD PTR [r13+13528], xmm4, 1
	vmovq QWORD PTR [r13+13208], xmm5
	vpextrq QWORD PTR [r13+13560], xmm5, 1
	vmovq QWORD PTR [r13+13240], xmm6
	vpextrq QWORD PTR [r13+13592], xmm6, 1
	vmovq QWORD PTR [r13+13272], xmm7
	vpextrq QWORD PTR [r13+13624], xmm7, 1
	vmovq QWORD PTR [r13+13304], xmm8
	vpextrq QWORD PTR [r13+13656], xmm8, 1
	vmovq QWORD PTR [r13+13336], xmm9
	vpextrq QWORD PTR [r13+13688], xmm9, 1
	vmovq QWORD PTR [r13+13368], xmm10
	vpextrq QWORD PTR [r13+13720], xmm10, 1
	mov ebx, 72
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+13728], xmm0
	vpextrq QWORD PTR [r13+14080], xmm0, 1
	vmovq QWORD PTR [r13+13760], xmm1
	vpextrq QWORD PTR [r13+14112], xmm1, 1
	vmovq QWORD PTR [r13+13792], xmm2
	vpextrq QWORD PTR [r13+14144], xmm2, 1
	vmovq QWORD PTR [r13+13824], xmm3
	vpextrq QWORD PTR [r13+14176], xmm3, 1
	vmovq QWORD PTR [r13+13856], xmm4
	vpextrq QWORD PTR [r13+14208], xmm4, 1
	vmovq QWORD PTR [r13+13888], xmm5
	vpextrq QWORD PTR [r13+14240], xmm5, 1
	vmovq QWORD PTR [r13+13920], xmm6
	vpextrq QWORD PTR [r13+14272], xmm6, 1
	vmovq QWORD PTR [r13+13952], xmm7
	vpextrq QWORD PTR [r13+14304], xmm7, 1
	vmovq QWORD PTR [r13+13984], xmm8
	vpextrq QWORD PTR [r13+14336], xmm8, 1
	vmovq QWORD PTR [r13+14016], xmm9
	vpextrq QWORD PTR [r13+14368], xmm9, 1
	vmovq QWORD PTR [r13+14048], xmm10
	vpextrq QWORD PTR [r13+14400], xmm10, 1
	mov ebx, 73
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+13736], xmm0
	vpextrq QWORD PTR [r13+14088], xmm0, 1
	vmovq QWORD PTR [r13+13768], xmm1
	vpextrq QWORD PTR [r13+14120], xmm1, 1
	vmovq QWORD PTR [r13+13800], xmm2
	vpextrq QWORD PTR [r13+14152], xmm2, 1
	vmovq QWORD PTR [r13+13832], xmm3
	vpextrq QWORD PTR [r13+14184], xmm3, 1
	vmovq QWORD PTR [r13+13864], xmm4
	vpextrq QWORD PTR [r13+14216], xmm4, 1
	vmovq QWORD PTR [r13+13896], xmm5
	vpextrq QWORD PTR [r13+14248], xmm5, 1
	vmovq QWORD PTR [r13+13928], xmm6
	vpextrq QWORD PTR [r13+14280], xmm6, 1
	vmovq QWORD PTR [r13+13960], xmm7
	vpextrq QWORD PTR [r13+14312], xmm7, 1
	vmovq QWORD PTR [r13+13992], xmm8
	vpextrq QWORD PTR [r13+14344], xmm8, 1
	vmovq QWORD PTR [r13+14024], xmm9
	vpextrq QWORD PTR [r13+14376], xmm9, 1
	vmovq QWORD PTR [r13+14056], xmm10
	vpextrq QWORD PTR [r13+14408], xmm10, 1
	mov ebx, 74
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+13744], xmm0
	vpextrq QWORD PTR [r13+14096], xmm0, 1
	vmovq QWORD PTR [r13+13776], xmm1
	vpextrq QWORD PTR [r13+14128], xmm1, 1
	vmovq QWORD PTR [r13+13808], xmm2
	vpextrq QWORD PTR [r13+14160], xmm2, 1
	vmovq QWORD PTR [r13+13840], xmm3
	vpextrq QWORD PTR [r13+14192], xmm3, 1
	vmovq QWORD PTR [r13+13872], xmm4
	vpextrq QWORD PTR [r13+14224], xmm4, 1
	vmovq QWORD PTR [r13+13904], xmm5
	vpextrq QWORD PTR [r13+14256], xmm5, 1
	vmovq QWORD PTR [r13+13936], xmm6
	vpextrq QWORD PTR [r13+14288], xmm6, 1
	vmovq QWORD PTR [r13+13968], xmm7
	vpextrq QWORD PTR [r13+14320], xmm7, 1
	vmovq QWORD PTR [r13+14000], xmm8
	vpextrq QWORD PTR [r13+14352], xmm8, 1
	vmovq QWORD PTR [r13+14032], xmm9
	vpextrq QWORD PTR [r13+14384], xmm9, 1
	vmovq QWORD PTR [r13+14064], xmm10
	vpextrq QWORD PTR [r13+14416], xmm10, 1
	mov ebx, 75
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+13752], xmm0
	vpextrq QWORD PTR [r13+14104], xmm0, 1
	vmovq QWORD PTR [r13+13784], xmm1
	vpextrq QWORD PTR [r13+14136], xmm1, 1
	vmovq QWORD PTR [r13+13816], xmm2
	vpextrq QWORD PTR [r13+14168], xmm2, 1
	vmovq QWORD PTR [r13+13848], xmm3
	vpextrq QWORD PTR [r13+14200], xmm3, 1
	vmovq QWORD PTR [r13+13880], xmm4
	vpextrq QWORD PTR [r13+14232], xmm4, 1
	vmovq QWORD PTR [r13+13912], xmm5
	vpextrq QWORD PTR [r13+14264], xmm5, 1
	vmovq QWORD PTR [r13+13944], xmm6
	vpextrq QWORD PTR [r13+14296], xmm6, 1
	vmovq QWORD PTR [r13+13976], xmm7
	vpextrq QWORD PTR [r13+14328], xmm7, 1
	vmovq QWORD PTR [r13+14008], xmm8
	vpextrq QWORD PTR [r13+14360], xmm8, 1
	vmovq QWORD PTR [r13+14040], xmm9
	vpextrq QWORD PTR [r13+14392], xmm9, 1
	vmovq QWORD PTR [r13+14072], xmm10
	vpextrq QWORD PTR [r13+14424], xmm10, 1
	mov ebx, 76
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+14432], xmm0
	vpextrq QWORD PTR [r13+14784], xmm0, 1
	vmovq QWORD PTR [r13+14464], xmm1
	vpextrq QWORD PTR [r13+14816], xmm1, 1
	vmovq QWORD PTR [r13+14496], xmm2
	vpextrq QWORD PTR [r13+14848], xmm2, 1
	vmovq QWORD PTR [r13+14528], xmm3
	vpextrq QWORD PTR [r13+14880], xmm3, 1
	vmovq QWORD PTR [r13+14560], xmm4
	vpextrq QWORD PTR [r13+14912], xmm4, 1
	vmovq QWORD PTR [r13+14592], xmm5
	vpextrq QWORD PTR [r13+14944], xmm5, 1
	vmovq QWORD PTR [r13+14624], xmm6
	vpextrq QWORD PTR [r13+14976], xmm6, 1
	vmovq QWORD PTR [r13+14656], xmm7
	vpextrq QWORD PTR [r13+15008], xmm7, 1
	vmovq QWORD PTR [r13+14688], xmm8
	vpextrq QWORD PTR [r13+15040], xmm8, 1
	vmovq QWORD PTR [r13+14720], xmm9
	vpextrq QWORD PTR [r13+15072], xmm9, 1
	vmovq QWORD PTR [r13+14752], xmm10
	vpextrq QWORD PTR [r13+15104], xmm10, 1
	mov ebx, 77
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+14440], xmm0
	vpextrq QWORD PTR [r13+14792], xmm0, 1
	vmovq QWORD PTR [r13+14472], xmm1
	vpextrq QWORD PTR [r13+14824], xmm1, 1
	vmovq QWORD PTR [r13+14504], xmm2
	vpextrq QWORD PTR [r13+14856], xmm2, 1
	vmovq QWORD PTR [r13+14536], xmm3
	vpextrq QWORD PTR [r13+14888], xmm3, 1
	vmovq QWORD PTR [r13+14568], xmm4
	vpextrq QWORD PTR [r13+14920], xmm4, 1
	vmovq QWORD PTR [r13+14600], xmm5
	vpextrq QWORD PTR [r13+14952], xmm5, 1
	vmovq QWORD PTR [r13+14632], xmm6
	vpextrq QWORD PTR [r13+14984], xmm6, 1
	vmovq QWORD PTR [r13+14664], xmm7
	vpextrq QWORD PTR [r13+15016], xmm7, 1
	vmovq QWORD PTR [r13+14696], xmm8
	vpextrq QWORD PTR [r13+15048], xmm8, 1
	vmovq QWORD PTR [r13+14728], xmm9
	vpextrq QWORD PTR [r13+15080], xmm9, 1
	vmovq QWORD PTR [r13+14760], xmm10
	vpextrq QWORD PTR [r13+15112], xmm10, 1
	mov ebx, 78
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+14448], xmm0
	vpextrq QWORD PTR [r13+14800], xmm0, 1
	vmovq QWORD PTR [r13+14480], xmm1
	vpextrq QWORD PTR [r13+14832], xmm1, 1
	vmovq QWORD PTR [r13+14512], xmm2
	vpextrq QWORD PTR [r13+14864], xmm2, 1
	vmovq QWORD PTR [r13+14544], xmm3
	vpextrq QWORD PTR [r13+14896], xmm3, 1
	vmovq QWORD PTR [r13+14576], xmm4
	vpextrq QWORD PTR [r13+14928], xmm4, 1
	vmovq QWORD PTR [r13+14608], xmm5
	vpextrq QWORD PTR [r13+14960], xmm5, 1
	vmovq QWORD PTR [r13+14640], xmm6
	vpextrq QWORD PTR [r13+14992], xmm6, 1
	vmovq QWORD PTR [r13+14672], xmm7
	vpextrq QWORD PTR [r13+15024], xmm7, 1
	vmovq QWORD PTR [r13+14704], xmm8
	vpextrq QWORD PTR [r13+15056], xmm8, 1
	vmovq QWORD PTR [r13+14736], xmm9
	vpextrq QWORD PTR [r13+15088], xmm9, 1
	vmovq QWORD PTR [r13+14768], xmm10
	vpextrq QWORD PTR [r13+15120], xmm10, 1
	mov ebx, 79
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+14456], xmm0
	vpextrq QWORD PTR [r13+14808], xmm0, 1
	vmovq QWORD PTR [r13+14488], xmm1
	vpextrq QWORD PTR [r13+14840], xmm1, 1
	vmovq QWORD PTR [r13+14520], xmm2
	vpextrq QWORD PTR [r13+14872], xmm2, 1
	vmovq QWORD PTR [r13+14552], xmm3
	vpextrq QWORD PTR [r13+14904], xmm3, 1
	vmovq QWORD PTR [r13+14584], xmm4
	vpextrq QWORD PTR [r13+14936], xmm4, 1
	vmovq QWORD PTR [r13+14616], xmm5
	vpextrq QWORD PTR [r13+14968], xmm5, 1
	vmovq QWORD PTR [r13+14648], xmm6
	vpextrq QWORD PTR [r13+15000], xmm6, 1
	vmovq QWORD PTR [r13+14680], xmm7
	vpextrq QWORD PTR [r13+15032], xmm7, 1
	vmovq QWORD PTR [r13+14712], xmm8
	vpextrq QWORD PTR [r13+15064], xmm8, 1
	vmovq QWORD PTR [r13+14744], xmm9
	vpextrq QWORD PTR [r13+15096], xmm9, 1
	vmovq QWORD PTR [r13+14776], xmm10
	vpextrq QWORD PTR [r13+15128], xmm10, 1
	mov ebx, 80
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+15136], xmm0
	vpextrq QWORD PTR [r13+15488], xmm0, 1
	vmovq QWORD PTR [r13+15168], xmm1
	vpextrq QWORD PTR [r13+15520], xmm1, 1
	vmovq QWORD PTR [r13+15200], xmm2
	vpextrq QWORD PTR [r13+15552], xmm2, 1
	vmovq QWORD PTR [r13+15232], xmm3
	vpextrq QWORD PTR [r13+15584], xmm3, 1
	vmovq QWORD PTR [r13+15264], xmm4
	vpextrq QWORD PTR [r13+15616], xmm4, 1
	vmovq QWORD PTR [r13+15296], xmm5
	vpextrq QWORD PTR [r13+15648], xmm5, 1
	vmovq QWORD PTR [r13+15328], xmm6
	vpextrq QWORD PTR [r13+15680], xmm6, 1
	vmovq QWORD PTR [r13+15360], xmm7
	vpextrq QWORD PTR [r13+15712], xmm7, 1
	vmovq QWORD PTR [r13+15392], xmm8
	vpextrq QWORD PTR [r13+15744], xmm8, 1
	vmovq QWORD PTR [r13+15424], xmm9
	vpextrq QWORD PTR [r13+15776], xmm9, 1
	vmovq QWORD PTR [r13+15456], xmm10
	vpextrq QWORD PTR [r13+15808], xmm10, 1
	mov ebx, 81
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+15144], xmm0
	vpextrq QWORD PTR [r13+15496], xmm0, 1
	vmovq QWORD PTR [r13+15176], xmm1
	vpextrq QWORD PTR [r13+15528], xmm1, 1
	vmovq QWORD PTR [r13+15208], xmm2
	vpextrq QWORD PTR [r13+15560], xmm2, 1
	vmovq QWORD PTR [r13+15240], xmm3
	vpextrq QWORD PTR [r13+15592], xmm3, 1
	vmovq QWORD PTR [r13+15272], xmm4
	vpextrq QWORD PTR [r13+15624], xmm4, 1
	vmovq QWORD PTR [r13+15304], xmm5
	vpextrq QWORD PTR [r13+15656], xmm5, 1
	vmovq QWORD PTR [r13+15336], xmm6
	vpextrq QWORD PTR [r13+15688], xmm6, 1
	vmovq QWORD PTR [r13+15368], xmm7
	vpextrq QWORD PTR [r13+15720], xmm7, 1
	vmovq QWORD PTR [r13+15400], xmm8
	vpextrq QWORD PTR [r13+15752], xmm8, 1
	vmovq QWORD PTR [r13+15432], xmm9
	vpextrq QWORD PTR [r13+15784], xmm9, 1
	vmovq QWORD PTR [r13+15464], xmm10
	vpextrq QWORD PTR [r13+15816], xmm10, 1
	mov ebx, 82
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+15152], xmm0
	vpextrq QWORD PTR [r13+15504], xmm0, 1
	vmovq QWORD PTR [r13+15184], xmm1
	vpextrq QWORD PTR [r13+15536], xmm1, 1
	vmovq QWORD PTR [r13+15216], xmm2
	vpextrq QWORD PTR [r13+15568], xmm2, 1
	vmovq QWORD PTR [r13+15248], xmm3
	vpextrq QWORD PTR [r13+15600], xmm3, 1
	vmovq QWORD PTR [r13+15280], xmm4
	vpextrq QWORD PTR [r13+15632], xmm4, 1
	vmovq QWORD PTR [r13+15312], xmm5
	vpextrq QWORD PTR [r13+15664], xmm5, 1
	vmovq QWORD PTR [r13+15344], xmm6
	vpextrq QWORD PTR [r13+15696], xmm6, 1
	vmovq QWORD PTR [r13+15376], xmm7
	vpextrq QWORD PTR [r13+15728], xmm7, 1
	vmovq QWORD PTR [r13+15408], xmm8
	vpextrq QWORD PTR [r13+15760], xmm8, 1
	vmovq QWORD PTR [r13+15440], xmm9
	vpextrq QWORD PTR [r13+15792], xmm9, 1
	vmovq QWORD PTR [r13+15472], xmm10
	vpextrq QWORD PTR [r13+15824], xmm10, 1
	mov ebx, 83
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+15160], xmm0
	vpextrq QWORD PTR [r13+15512], xmm0, 1
	vmovq QWORD PTR [r13+15192], xmm1
	vpextrq QWORD PTR [r13+15544], xmm1, 1
	vmovq QWORD PTR [r13+15224], xmm2
	vpextrq QWORD PTR [r13+15576], xmm2, 1
	vmovq QWORD PTR [r13+15256], xmm3
	vpextrq QWORD PTR [r13+15608], xmm3, 1
	vmovq QWORD PTR [r13+15288], xmm4
	vpextrq QWORD PTR [r13+15640], xmm4, 1
	vmovq QWORD PTR [r13+15320], xmm5
	vpextrq QWORD PTR [r13+15672], xmm5, 1
	vmovq QWORD PTR [r13+15352], xmm6
	vpextrq QWORD PTR [r13+15704], xmm6, 1
	vmovq QWORD PTR [r13+15384], xmm7
	vpextrq QWORD PTR [r13+15736], xmm7, 1
	vmovq QWORD PTR [r13+15416], xmm8
	vpextrq QWORD PTR [r13+15768], xmm8, 1
	vmovq QWORD PTR [r13+15448], xmm9
	vpextrq QWORD PTR [r13+15800], xmm9, 1
	vmovq QWORD PTR [r13+15480], xmm10
	vpextrq QWORD PTR [r13+15832], xmm10, 1
	mov ebx, 84
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+15840], xmm0
	vpextrq QWORD PTR [r13+16192], xmm0, 1
	vmovq QWORD PTR [r13+15872], xmm1
	vpextrq QWORD PTR [r13+16224], xmm1, 1
	vmovq QWORD PTR [r13+15904], xmm2
	vpextrq QWORD PTR [r13+16256], xmm2, 1
	vmovq QWORD PTR [r13+15936], xmm3
	vpextrq QWORD PTR [r13+16288], xmm3, 1
	vmovq QWORD PTR [r13+15968], xmm4
	vpextrq QWORD PTR [r13+16320], xmm4, 1
	vmovq QWORD PTR [r13+16000], xmm5
	vpextrq QWORD PTR [r13+16352], xmm5, 1
	vmovq QWORD PTR [r13+16032], xmm6
	vpextrq QWORD PTR [r13+16384], xmm6, 1
	vmovq QWORD PTR [r13+16064], xmm7
	vpextrq QWORD PTR [r13+16416], xmm7, 1
	vmovq QWORD PTR [r13+16096], xmm8
	vpextrq QWORD PTR [r13+16448], xmm8, 1
	vmovq QWORD PTR [r13+16128], xmm9
	vpextrq QWORD PTR [r13+16480], xmm9, 1
	vmovq QWORD PTR [r13+16160], xmm10
	vpextrq QWORD PTR [r13+16512], xmm10, 1
	mov ebx, 85
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+15848], xmm0
	vpextrq QWORD PTR [r13+16200], xmm0, 1
	vmovq QWORD PTR [r13+15880], xmm1
	vpextrq QWORD PTR [r13+16232], xmm1, 1
	vmovq QWORD PTR [r13+15912], xmm2
	vpextrq QWORD PTR [r13+16264], xmm2, 1
	vmovq QWORD PTR [r13+15944], xmm3
	vpextrq QWORD PTR [r13+16296], xmm3, 1
	vmovq QWORD PTR [r13+15976], xmm4
	vpextrq QWORD PTR [r13+16328], xmm4, 1
	vmovq QWORD PTR [r13+16008], xmm5
	vpextrq QWORD PTR [r13+16360], xmm5, 1
	vmovq QWORD PTR [r13+16040], xmm6
	vpextrq QWORD PTR [r13+16392], xmm6, 1
	vmovq QWORD PTR [r13+16072], xmm7
	vpextrq QWORD PTR [r13+16424], xmm7, 1
	vmovq QWORD PTR [r13+16104], xmm8
	vpextrq QWORD PTR [r13+16456], xmm8, 1
	vmovq QWORD PTR [r13+16136], xmm9
	vpextrq QWORD PTR [r13+16488], xmm9, 1
	vmovq QWORD PTR [r13+16168], xmm10
	vpextrq QWORD PTR [r13+16520], xmm10, 1
	mov ebx, 86
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+15856], xmm0
	vpextrq QWORD PTR [r13+16208], xmm0, 1
	vmovq QWORD PTR [r13+15888], xmm1
	vpextrq QWORD PTR [r13+16240], xmm1, 1
	vmovq QWORD PTR [r13+15920], xmm2
	vpextrq QWORD PTR [r13+16272], xmm2, 1
	vmovq QWORD PTR [r13+15952], xmm3
	vpextrq QWORD PTR [r13+16304], xmm3, 1
	vmovq QWORD PTR [r13+15984], xmm4
	vpextrq QWORD PTR [r13+16336], xmm4, 1
	vmovq QWORD PTR [r13+16016], xmm5
	vpextrq QWORD PTR [r13+16368], xmm5, 1
	vmovq QWORD PTR [r13+16048], xmm6
	vpextrq QWORD PTR [r13+16400], xmm6, 1
	vmovq QWORD PTR [r13+16080], xmm7
	vpextrq QWORD PTR [r13+16432], xmm7, 1
	vmovq QWORD PTR [r13+16112], xmm8
	vpextrq QWORD PTR [r13+16464], xmm8, 1
	vmovq QWORD PTR [r13+16144], xmm9
	vpextrq QWORD PTR [r13+16496], xmm9, 1
	vmovq QWORD PTR [r13+16176], xmm10
	vpextrq QWORD PTR [r13+16528], xmm10, 1
	mov ebx, 87
	call vg_bench_bc_point
	vmovq QWORD PTR [r13+15864], xmm0
	vpextrq QWORD PTR [r13+16216], xmm0, 1
	vmovq QWORD PTR [r13+15896], xmm1
	vpextrq QWORD PTR [r13+16248], xmm1, 1
	vmovq QWORD PTR [r13+15928], xmm2
	vpextrq QWORD PTR [r13+16280], xmm2, 1
	vmovq QWORD PTR [r13+15960], xmm3
	vpextrq QWORD PTR [r13+16312], xmm3, 1
	vmovq QWORD PTR [r13+15992], xmm4
	vpextrq QWORD PTR [r13+16344], xmm4, 1
	vmovq QWORD PTR [r13+16024], xmm5
	vpextrq QWORD PTR [r13+16376], xmm5, 1
	vmovq QWORD PTR [r13+16056], xmm6
	vpextrq QWORD PTR [r13+16408], xmm6, 1
	vmovq QWORD PTR [r13+16088], xmm7
	vpextrq QWORD PTR [r13+16440], xmm7, 1
	vmovq QWORD PTR [r13+16120], xmm8
	vpextrq QWORD PTR [r13+16472], xmm8, 1
	vmovq QWORD PTR [r13+16152], xmm9
	vpextrq QWORD PTR [r13+16504], xmm9, 1
	vmovq QWORD PTR [r13+16184], xmm10
	vpextrq QWORD PTR [r13+16536], xmm10, 1
	lea r10, [rip + {VG_P521_ECDH_IFMA}]
	lea r11, QWORD PTR [r13]
	mov ecx, 11
20:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1056]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+2464]
	vmovdqu64 ymm20, YMMWORD PTR [r11+1760]
	vmovdqu64 ymm21, YMMWORD PTR [r11+4576]
	vmovdqu64 ymm22, YMMWORD PTR [r11+3168]
	vmovdqu64 ymm23, YMMWORD PTR [r11+5984]
	vmovdqu64 ymm24, YMMWORD PTR [r11+5280]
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
	vmovdqu64 YMMWORD PTR [r11+16544], ymm25
	vmovdqu64 YMMWORD PTR [r11+16896], ymm26
	vmovdqu64 YMMWORD PTR [r11+17248], ymm27
	vmovdqu64 YMMWORD PTR [r11+17600], ymm28
	add r11, 32
	sub rcx, 1
	jne 20b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
21:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7392]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6688]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+9504]
	vmovdqu64 ymm20, YMMWORD PTR [r11+8800]
	vmovdqu64 ymm21, YMMWORD PTR [r11+10912]
	vmovdqu64 ymm22, YMMWORD PTR [r11+10208]
	vmovdqu64 ymm23, YMMWORD PTR [r11+12320]
	vmovdqu64 ymm24, YMMWORD PTR [r11+11616]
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
	vmovdqu64 YMMWORD PTR [r11+17952], ymm25
	vmovdqu64 YMMWORD PTR [r11+18304], ymm26
	vmovdqu64 YMMWORD PTR [r11+18656], ymm27
	vmovdqu64 YMMWORD PTR [r11+19008], ymm28
	add r11, 32
	sub rcx, 1
	jne 21b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
22:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13728]
	vmovdqu64 ymm17, YMMWORD PTR [r11+13024]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+15136]
	vmovdqu64 ymm20, YMMWORD PTR [r11+14432]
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
	vmovdqu64 YMMWORD PTR [r11+19360], ymm21
	vmovdqu64 YMMWORD PTR [r11+19712], ymm22
	add r11, 32
	sub rcx, 1
	jne 22b
	lea r8, QWORD PTR [r13+16544]
	lea r9, QWORD PTR [r13+16896]
	lea rdx, QWORD PTR [r13+20064]
	call {vg_p521_mul_ca_ifma}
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
	lea r8, QWORD PTR [r13+21824]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+22176]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+22176]
	lea r9, QWORD PTR [r13+19360]
	lea rdx, QWORD PTR [r13+22528]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+19712]
	lea r9, QWORD PTR [r13+19360]
	lea rdx, QWORD PTR [r13+22880]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [r13+22880]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+19360]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+19360]
	lea r9, QWORD PTR [r13+18656]
	lea rdx, QWORD PTR [r13+19008]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+19008]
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
	lea r8, QWORD PTR [r13+17600]
	lea r9, QWORD PTR [r13+16544]
	lea rdx, QWORD PTR [r13+16896]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+20064]
	lea r9, QWORD PTR [r13+17952]
	lea rdx, QWORD PTR [r13+17600]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+20416]
	lea r9, QWORD PTR [r13+18304]
	lea rdx, QWORD PTR [r13+20064]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+20768]
	lea r9, QWORD PTR [r13+18656]
	lea rdx, QWORD PTR [r13+18304]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+21120]
	lea r9, QWORD PTR [r13+19008]
	lea rdx, QWORD PTR [r13+18656]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+21472]
	lea r9, QWORD PTR [r13+19360]
	lea rdx, QWORD PTR [r13+21120]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+21824]
	lea r9, QWORD PTR [r13+22880]
	lea rdx, QWORD PTR [r13+21472]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+22176]
	lea r9, QWORD PTR [r13+19712]
	lea rdx, QWORD PTR [r13+22880]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+22528]
	lea r9, QWORD PTR [r13+19712]
	lea rdx, QWORD PTR [r13+22176]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+22176]
	lea r9, QWORD PTR [r13+22176]
	lea rdx, QWORD PTR [r13+19712]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+19712]
	lea r9, QWORD PTR [r13+22176]
	lea rdx, QWORD PTR [r13+21824]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
23:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1408]
	vmovdqu64 ymm17, YMMWORD PTR [r11+704]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+19360], ymm19
	add r11, 32
	sub rcx, 1
	jne 23b
	lea r8, QWORD PTR [r13+17248]
	lea r9, QWORD PTR [r13+19360]
	lea rdx, QWORD PTR [r13+1408]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+1408]
	lea r9, QWORD PTR [r13+1408]
	lea rdx, QWORD PTR [r13+17248]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
24:
	vmovdqu64 ymm16, YMMWORD PTR [r11+352]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1056]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+19360], ymm18
	add r11, 32
	sub rcx, 1
	jne 24b
	lea r8, QWORD PTR [r13+19712]
	lea r9, QWORD PTR [r13+19360]
	lea rdx, QWORD PTR [r13+1056]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+352]
	lea r9, QWORD PTR [r13+19712]
	lea rdx, QWORD PTR [r13+19360]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
25:
	vmovdqu64 ymm16, YMMWORD PTR [r11+17248]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1056]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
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
	vmovdqu64 ymm16, YMMWORD PTR [r11+19360]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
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
	lea rdx, QWORD PTR [r13+19360]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+704]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+1408]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
27:
	vmovdqu64 ymm16, YMMWORD PTR [r11+19360]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1408]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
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
	lea r8, QWORD PTR [r13+16896]
	lea r9, QWORD PTR [r13+1408]
	lea rdx, QWORD PTR [r13+2816]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+2816]
	lea r9, QWORD PTR [r13+2816]
	lea rdx, QWORD PTR [r13+16896]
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
	lea r8, QWORD PTR [r13+19712]
	lea r9, QWORD PTR [r13+1408]
	lea rdx, QWORD PTR [r13+2464]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+1760]
	lea r9, QWORD PTR [r13+19712]
	lea rdx, QWORD PTR [r13+1408]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
29:
	vmovdqu64 ymm16, YMMWORD PTR [r11+16896]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2464]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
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
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+16896], ymm19
	add r11, 32
	sub rcx, 1
	jne 210b
	lea r8, QWORD PTR [r13+2816]
	lea r9, QWORD PTR [r13+16896]
	lea rdx, QWORD PTR [r13+1408]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+2112]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+2816]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
211:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1408]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2816]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+4928]
	vmovdqu64 ymm20, YMMWORD PTR [r11+4224]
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
	lea r8, QWORD PTR [r13+17600]
	lea r9, QWORD PTR [r13+2816]
	lea rdx, QWORD PTR [r13+4928]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+4928]
	lea r9, QWORD PTR [r13+4928]
	lea rdx, QWORD PTR [r13+2816]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
212:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3168]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4576]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+17600], ymm18
	add r11, 32
	sub rcx, 1
	jne 212b
	lea r8, QWORD PTR [r13+19712]
	lea r9, QWORD PTR [r13+17600]
	lea rdx, QWORD PTR [r13+4576]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+3168]
	lea r9, QWORD PTR [r13+19712]
	lea rdx, QWORD PTR [r13+17600]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
213:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2816]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4576]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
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
	vmovdqu64 ymm16, YMMWORD PTR [r11+17600]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3168]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+4576], ymm19
	add r11, 32
	sub rcx, 1
	jne 214b
	lea r8, QWORD PTR [r13+4928]
	lea r9, QWORD PTR [r13+4576]
	lea rdx, QWORD PTR [r13+17600]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+4224]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+4576]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
215:
	vmovdqu64 ymm16, YMMWORD PTR [r11+17600]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4576]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+6336]
	vmovdqu64 ymm20, YMMWORD PTR [r11+5632]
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
	vmovdqu64 YMMWORD PTR [r11+4224], ymm21
	vmovdqu64 YMMWORD PTR [r11+4576], ymm22
	add r11, 32
	sub rcx, 1
	jne 215b
	lea r8, QWORD PTR [r13+20064]
	lea r9, QWORD PTR [r13+4576]
	lea rdx, QWORD PTR [r13+6336]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+6336]
	lea r9, QWORD PTR [r13+6336]
	lea rdx, QWORD PTR [r13+4576]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
216:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5280]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5984]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+20064], ymm18
	add r11, 32
	sub rcx, 1
	jne 216b
	lea r8, QWORD PTR [r13+19712]
	lea r9, QWORD PTR [r13+20064]
	lea rdx, QWORD PTR [r13+5984]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+5280]
	lea r9, QWORD PTR [r13+19712]
	lea rdx, QWORD PTR [r13+20064]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
217:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4576]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5984]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+5280], ymm19
	add r11, 32
	sub rcx, 1
	jne 217b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
218:
	vmovdqu64 ymm16, YMMWORD PTR [r11+20064]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5280]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+5984], ymm19
	add r11, 32
	sub rcx, 1
	jne 218b
	lea r8, QWORD PTR [r13+6336]
	lea r9, QWORD PTR [r13+5984]
	lea rdx, QWORD PTR [r13+20064]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+5632]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+6336]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
219:
	vmovdqu64 ymm16, YMMWORD PTR [r11+20064]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6336]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+7744]
	vmovdqu64 ymm20, YMMWORD PTR [r11+7040]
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
	vmovdqu64 YMMWORD PTR [r11+5632], ymm21
	vmovdqu64 YMMWORD PTR [r11+6336], ymm22
	add r11, 32
	sub rcx, 1
	jne 219b
	lea r8, QWORD PTR [r13+18304]
	lea r9, QWORD PTR [r13+6336]
	lea rdx, QWORD PTR [r13+7744]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+7744]
	lea r9, QWORD PTR [r13+7744]
	lea rdx, QWORD PTR [r13+6336]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
220:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6688]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7392]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+18304], ymm18
	add r11, 32
	sub rcx, 1
	jne 220b
	lea r8, QWORD PTR [r13+19712]
	lea r9, QWORD PTR [r13+18304]
	lea rdx, QWORD PTR [r13+7392]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+6688]
	lea r9, QWORD PTR [r13+19712]
	lea rdx, QWORD PTR [r13+18304]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
221:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6336]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7392]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+6688], ymm19
	add r11, 32
	sub rcx, 1
	jne 221b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
222:
	vmovdqu64 ymm16, YMMWORD PTR [r11+18304]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6688]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+7392], ymm19
	add r11, 32
	sub rcx, 1
	jne 222b
	lea r8, QWORD PTR [r13+7744]
	lea r9, QWORD PTR [r13+7392]
	lea rdx, QWORD PTR [r13+18304]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+7040]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+7744]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
223:
	vmovdqu64 ymm16, YMMWORD PTR [r11+18304]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7744]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+9856]
	vmovdqu64 ymm20, YMMWORD PTR [r11+9152]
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
	vmovdqu64 YMMWORD PTR [r11+7040], ymm21
	vmovdqu64 YMMWORD PTR [r11+7744], ymm22
	add r11, 32
	sub rcx, 1
	jne 223b
	lea r8, QWORD PTR [r13+18656]
	lea r9, QWORD PTR [r13+7744]
	lea rdx, QWORD PTR [r13+9856]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+9856]
	lea r9, QWORD PTR [r13+9856]
	lea rdx, QWORD PTR [r13+18656]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
224:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8800]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9504]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+7744], ymm18
	add r11, 32
	sub rcx, 1
	jne 224b
	lea r8, QWORD PTR [r13+19712]
	lea r9, QWORD PTR [r13+7744]
	lea rdx, QWORD PTR [r13+9504]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+8800]
	lea r9, QWORD PTR [r13+19712]
	lea rdx, QWORD PTR [r13+7744]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
225:
	vmovdqu64 ymm16, YMMWORD PTR [r11+18656]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9504]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+8800], ymm19
	add r11, 32
	sub rcx, 1
	jne 225b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
226:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7744]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8800]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+9504], ymm19
	add r11, 32
	sub rcx, 1
	jne 226b
	lea r8, QWORD PTR [r13+9856]
	lea r9, QWORD PTR [r13+9504]
	lea rdx, QWORD PTR [r13+7744]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+9152]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+9856]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
227:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7744]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9856]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+11264]
	vmovdqu64 ymm20, YMMWORD PTR [r11+10560]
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
	vmovdqu64 YMMWORD PTR [r11+9152], ymm21
	vmovdqu64 YMMWORD PTR [r11+9856], ymm22
	add r11, 32
	sub rcx, 1
	jne 227b
	lea r8, QWORD PTR [r13+21120]
	lea r9, QWORD PTR [r13+9856]
	lea rdx, QWORD PTR [r13+11264]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+11264]
	lea r9, QWORD PTR [r13+11264]
	lea rdx, QWORD PTR [r13+21120]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
228:
	vmovdqu64 ymm16, YMMWORD PTR [r11+10208]
	vmovdqu64 ymm17, YMMWORD PTR [r11+10912]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+9856], ymm18
	add r11, 32
	sub rcx, 1
	jne 228b
	lea r8, QWORD PTR [r13+19712]
	lea r9, QWORD PTR [r13+9856]
	lea rdx, QWORD PTR [r13+10912]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+10208]
	lea r9, QWORD PTR [r13+19712]
	lea rdx, QWORD PTR [r13+9856]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
229:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21120]
	vmovdqu64 ymm17, YMMWORD PTR [r11+10912]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+10208], ymm19
	add r11, 32
	sub rcx, 1
	jne 229b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
230:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9856]
	vmovdqu64 ymm17, YMMWORD PTR [r11+10208]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+21120], ymm19
	add r11, 32
	sub rcx, 1
	jne 230b
	lea r8, QWORD PTR [r13+11264]
	lea r9, QWORD PTR [r13+21120]
	lea rdx, QWORD PTR [r13+9856]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+10560]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+11264]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
231:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9856]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11264]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+12672]
	vmovdqu64 ymm20, YMMWORD PTR [r11+11968]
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
	vmovdqu64 YMMWORD PTR [r11+10560], ymm21
	vmovdqu64 YMMWORD PTR [r11+11264], ymm22
	add r11, 32
	sub rcx, 1
	jne 231b
	lea r8, QWORD PTR [r13+21472]
	lea r9, QWORD PTR [r13+11264]
	lea rdx, QWORD PTR [r13+12672]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+12672]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+11264]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
232:
	vmovdqu64 ymm16, YMMWORD PTR [r11+11616]
	vmovdqu64 ymm17, YMMWORD PTR [r11+12320]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+21472], ymm18
	add r11, 32
	sub rcx, 1
	jne 232b
	lea r8, QWORD PTR [r13+19712]
	lea r9, QWORD PTR [r13+21472]
	lea rdx, QWORD PTR [r13+12320]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+11616]
	lea r9, QWORD PTR [r13+19712]
	lea rdx, QWORD PTR [r13+21472]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
233:
	vmovdqu64 ymm16, YMMWORD PTR [r11+11264]
	vmovdqu64 ymm17, YMMWORD PTR [r11+12320]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+11616], ymm19
	add r11, 32
	sub rcx, 1
	jne 233b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
234:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21472]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11616]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+12320], ymm19
	add r11, 32
	sub rcx, 1
	jne 234b
	lea r8, QWORD PTR [r13+12672]
	lea r9, QWORD PTR [r13+12320]
	lea rdx, QWORD PTR [r13+21472]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+11968]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+12320]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
235:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21472]
	vmovdqu64 ymm17, YMMWORD PTR [r11+12320]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+14080]
	vmovdqu64 ymm20, YMMWORD PTR [r11+13376]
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
	vmovdqu64 YMMWORD PTR [r11+11968], ymm21
	vmovdqu64 YMMWORD PTR [r11+21472], ymm22
	add r11, 32
	sub rcx, 1
	jne 235b
	lea r8, QWORD PTR [r13+22880]
	lea r9, QWORD PTR [r13+21472]
	lea rdx, QWORD PTR [r13+14080]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+14080]
	lea r9, QWORD PTR [r13+14080]
	lea rdx, QWORD PTR [r13+22880]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
236:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13024]
	vmovdqu64 ymm17, YMMWORD PTR [r11+13728]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+21472], ymm18
	add r11, 32
	sub rcx, 1
	jne 236b
	lea r8, QWORD PTR [r13+19712]
	lea r9, QWORD PTR [r13+21472]
	lea rdx, QWORD PTR [r13+13728]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+13024]
	lea r9, QWORD PTR [r13+19712]
	lea rdx, QWORD PTR [r13+21472]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
237:
	vmovdqu64 ymm16, YMMWORD PTR [r11+22880]
	vmovdqu64 ymm17, YMMWORD PTR [r11+13728]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+13024], ymm19
	add r11, 32
	sub rcx, 1
	jne 237b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
238:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21472]
	vmovdqu64 ymm17, YMMWORD PTR [r11+13024]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+13728], ymm19
	add r11, 32
	sub rcx, 1
	jne 238b
	lea r8, QWORD PTR [r13+14080]
	lea r9, QWORD PTR [r13+13728]
	lea rdx, QWORD PTR [r13+21472]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13376]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+14080]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
239:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21472]
	vmovdqu64 ymm17, YMMWORD PTR [r11+14080]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+15488]
	vmovdqu64 ymm20, YMMWORD PTR [r11+14784]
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
	vmovdqu64 YMMWORD PTR [r11+13376], ymm21
	vmovdqu64 YMMWORD PTR [r11+14080], ymm22
	add r11, 32
	sub rcx, 1
	jne 239b
	lea r8, QWORD PTR [r13+22528]
	lea r9, QWORD PTR [r13+14080]
	lea rdx, QWORD PTR [r13+15488]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+15488]
	lea r9, QWORD PTR [r13+15488]
	lea rdx, QWORD PTR [r13+22528]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
240:
	vmovdqu64 ymm16, YMMWORD PTR [r11+14432]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15136]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+14080], ymm18
	add r11, 32
	sub rcx, 1
	jne 240b
	lea r8, QWORD PTR [r13+19712]
	lea r9, QWORD PTR [r13+14080]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+14432]
	lea r9, QWORD PTR [r13+19712]
	lea rdx, QWORD PTR [r13+14080]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
241:
	vmovdqu64 ymm16, YMMWORD PTR [r11+22528]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15136]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+14432], ymm19
	add r11, 32
	sub rcx, 1
	jne 241b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
242:
	vmovdqu64 ymm16, YMMWORD PTR [r11+14080]
	vmovdqu64 ymm17, YMMWORD PTR [r11+14432]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+22528], ymm19
	add r11, 32
	sub rcx, 1
	jne 242b
	lea r8, QWORD PTR [r13+15488]
	lea r9, QWORD PTR [r13+22528]
	lea rdx, QWORD PTR [r13+14080]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+14784]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+15488]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
243:
	vmovdqu64 ymm16, YMMWORD PTR [r11+14080]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15488]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+14784], ymm19
	add r11, 32
	sub rcx, 1
	jne 243b
	lea r8, QWORD PTR [r13+8096]
	lea r9, QWORD PTR [r13+19712]
	lea rdx, QWORD PTR [r13+15488]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+8448]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+8096]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+15840]
	lea r9, QWORD PTR [r13+19712]
	lea rdx, QWORD PTR [r13+8448]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+16192]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+15840]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
244:
	vmovdqu64 ymm16, YMMWORD PTR [r11+1760]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+5280]
	vmovdqu64 ymm20, YMMWORD PTR [r11+3168]
	vmovdqu64 ymm21, YMMWORD PTR [r11+15488]
	vmovdqu64 ymm22, YMMWORD PTR [r11+6688]
	vmovdqu64 ymm23, YMMWORD PTR [r11+10208]
	vmovdqu64 ymm24, YMMWORD PTR [r11+8800]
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
	vmovdqu64 YMMWORD PTR [r11+16192], ymm25
	vmovdqu64 YMMWORD PTR [r11+21824], ymm26
	vmovdqu64 YMMWORD PTR [r11+19712], ymm27
	vmovdqu64 YMMWORD PTR [r11+14080], ymm28
	add r11, 32
	sub rcx, 1
	jne 244b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
245:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13024]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11616]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+8448]
	vmovdqu64 ymm20, YMMWORD PTR [r11+14432]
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
	vmovdqu64 YMMWORD PTR [r11+22528], ymm21
	vmovdqu64 YMMWORD PTR [r11+15136], ymm22
	add r11, 32
	sub rcx, 1
	jne 245b
	lea r8, QWORD PTR [r13+16192]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+21472]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+21472]
	lea r9, QWORD PTR [r13+19712]
	lea rdx, QWORD PTR [r13+13728]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+14080]
	lea rdx, QWORD PTR [r13+22880]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+22880]
	lea r9, QWORD PTR [r13+22528]
	lea rdx, QWORD PTR [r13+12320]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+22528]
	lea rdx, QWORD PTR [r13+12672]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+12672]
	lea r9, QWORD PTR [r13+14080]
	lea rdx, QWORD PTR [r13+22528]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+22528]
	lea r9, QWORD PTR [r13+19712]
	lea rdx, QWORD PTR [r13+14080]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+14080]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+19712]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+14080]
	lea r9, QWORD PTR [r13+16192]
	lea rdx, QWORD PTR [r13+21824]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+21472]
	lea r9, QWORD PTR [r13+22528]
	lea rdx, QWORD PTR [r13+16192]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+22528]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+22880]
	lea r9, QWORD PTR [r13+15136]
	lea rdx, QWORD PTR [r13+12672]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+12320]
	lea r9, QWORD PTR [r13+15136]
	lea rdx, QWORD PTR [r13+22880]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+22880]
	lea r9, QWORD PTR [r13+22880]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+22880]
	lea rdx, QWORD PTR [r13+13728]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
246:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2112]
	vmovdqu64 ymm17, YMMWORD PTR [r11+704]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+21472], ymm19
	add r11, 32
	sub rcx, 1
	jne 246b
	lea r8, QWORD PTR [r13+19712]
	lea r9, QWORD PTR [r13+21472]
	lea rdx, QWORD PTR [r13+2112]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+2112]
	lea r9, QWORD PTR [r13+2112]
	lea rdx, QWORD PTR [r13+21472]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
247:
	vmovdqu64 ymm16, YMMWORD PTR [r11+352]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1760]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+19712], ymm18
	add r11, 32
	sub rcx, 1
	jne 247b
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+19712]
	lea rdx, QWORD PTR [r13+1760]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+352]
	lea rdx, QWORD PTR [r13+19712]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
248:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21472]
	vmovdqu64 ymm17, YMMWORD PTR [r11+1760]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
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
	vmovdqu64 ymm16, YMMWORD PTR [r11+19712]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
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
	lea rdx, QWORD PTR [r13+19712]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+704]
	lea rdx, QWORD PTR [r13+2112]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
250:
	vmovdqu64 ymm16, YMMWORD PTR [r11+19712]
	vmovdqu64 ymm17, YMMWORD PTR [r11+2112]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+5632]
	vmovdqu64 ymm20, YMMWORD PTR [r11+4224]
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
	lea r8, QWORD PTR [r13+21824]
	lea r9, QWORD PTR [r13+2112]
	lea rdx, QWORD PTR [r13+5632]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+5632]
	lea r9, QWORD PTR [r13+5632]
	lea rdx, QWORD PTR [r13+2112]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
251:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3168]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5280]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+21824], ymm18
	add r11, 32
	sub rcx, 1
	jne 251b
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+21824]
	lea rdx, QWORD PTR [r13+5280]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+3168]
	lea rdx, QWORD PTR [r13+21824]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
252:
	vmovdqu64 ymm16, YMMWORD PTR [r11+2112]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5280]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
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
	vmovdqu64 ymm16, YMMWORD PTR [r11+21824]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3168]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+2112], ymm19
	add r11, 32
	sub rcx, 1
	jne 253b
	lea r8, QWORD PTR [r13+5632]
	lea r9, QWORD PTR [r13+2112]
	lea rdx, QWORD PTR [r13+21824]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+4224]
	lea rdx, QWORD PTR [r13+5632]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
254:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21824]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5632]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+8096]
	vmovdqu64 ymm20, YMMWORD PTR [r11+7040]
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
	vmovdqu64 YMMWORD PTR [r11+4224], ymm21
	vmovdqu64 YMMWORD PTR [r11+5632], ymm22
	add r11, 32
	sub rcx, 1
	jne 254b
	lea r8, QWORD PTR [r13+16192]
	lea r9, QWORD PTR [r13+5632]
	lea rdx, QWORD PTR [r13+8096]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+8096]
	lea r9, QWORD PTR [r13+8096]
	lea rdx, QWORD PTR [r13+5632]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
255:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6688]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15488]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+16192], ymm18
	add r11, 32
	sub rcx, 1
	jne 255b
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+16192]
	lea rdx, QWORD PTR [r13+15488]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+6688]
	lea rdx, QWORD PTR [r13+16192]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
256:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5632]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15488]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+6688], ymm19
	add r11, 32
	sub rcx, 1
	jne 256b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
257:
	vmovdqu64 ymm16, YMMWORD PTR [r11+16192]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6688]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+15488], ymm19
	add r11, 32
	sub rcx, 1
	jne 257b
	lea r8, QWORD PTR [r13+8096]
	lea r9, QWORD PTR [r13+15488]
	lea rdx, QWORD PTR [r13+16192]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+7040]
	lea rdx, QWORD PTR [r13+15488]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
258:
	vmovdqu64 ymm16, YMMWORD PTR [r11+16192]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15488]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+10560]
	vmovdqu64 ymm20, YMMWORD PTR [r11+9152]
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
	vmovdqu64 YMMWORD PTR [r11+7040], ymm21
	vmovdqu64 YMMWORD PTR [r11+16192], ymm22
	add r11, 32
	sub rcx, 1
	jne 258b
	lea r8, QWORD PTR [r13+22528]
	lea r9, QWORD PTR [r13+16192]
	lea rdx, QWORD PTR [r13+10560]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+10560]
	lea r9, QWORD PTR [r13+10560]
	lea rdx, QWORD PTR [r13+22528]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
259:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8800]
	vmovdqu64 ymm17, YMMWORD PTR [r11+10208]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+16192], ymm18
	add r11, 32
	sub rcx, 1
	jne 259b
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+16192]
	lea rdx, QWORD PTR [r13+10208]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+8800]
	lea rdx, QWORD PTR [r13+16192]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
260:
	vmovdqu64 ymm16, YMMWORD PTR [r11+22528]
	vmovdqu64 ymm17, YMMWORD PTR [r11+10208]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+8800], ymm19
	add r11, 32
	sub rcx, 1
	jne 260b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
261:
	vmovdqu64 ymm16, YMMWORD PTR [r11+16192]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8800]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+10208], ymm19
	add r11, 32
	sub rcx, 1
	jne 261b
	lea r8, QWORD PTR [r13+10560]
	lea r9, QWORD PTR [r13+10208]
	lea rdx, QWORD PTR [r13+16192]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+9152]
	lea rdx, QWORD PTR [r13+10560]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
262:
	vmovdqu64 ymm16, YMMWORD PTR [r11+16192]
	vmovdqu64 ymm17, YMMWORD PTR [r11+10560]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+13376]
	vmovdqu64 ymm20, YMMWORD PTR [r11+11968]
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
	vmovdqu64 YMMWORD PTR [r11+9152], ymm21
	vmovdqu64 YMMWORD PTR [r11+10560], ymm22
	add r11, 32
	sub rcx, 1
	jne 262b
	lea r8, QWORD PTR [r13+12672]
	lea r9, QWORD PTR [r13+10560]
	lea rdx, QWORD PTR [r13+13376]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13376]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+12672]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
263:
	vmovdqu64 ymm16, YMMWORD PTR [r11+11616]
	vmovdqu64 ymm17, YMMWORD PTR [r11+13024]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+10560], ymm18
	add r11, 32
	sub rcx, 1
	jne 263b
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+10560]
	lea rdx, QWORD PTR [r13+13024]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+11616]
	lea rdx, QWORD PTR [r13+10560]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
264:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12672]
	vmovdqu64 ymm17, YMMWORD PTR [r11+13024]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+11616], ymm19
	add r11, 32
	sub rcx, 1
	jne 264b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
265:
	vmovdqu64 ymm16, YMMWORD PTR [r11+10560]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11616]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+12672], ymm19
	add r11, 32
	sub rcx, 1
	jne 265b
	lea r8, QWORD PTR [r13+13376]
	lea r9, QWORD PTR [r13+12672]
	lea rdx, QWORD PTR [r13+10560]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+11968]
	lea rdx, QWORD PTR [r13+13376]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
266:
	vmovdqu64 ymm16, YMMWORD PTR [r11+10560]
	vmovdqu64 ymm17, YMMWORD PTR [r11+13376]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+15840]
	vmovdqu64 ymm20, YMMWORD PTR [r11+14784]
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
	vmovdqu64 YMMWORD PTR [r11+11968], ymm21
	vmovdqu64 YMMWORD PTR [r11+13376], ymm22
	add r11, 32
	sub rcx, 1
	jne 266b
	lea r8, QWORD PTR [r13+12320]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+15840]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+15840]
	lea r9, QWORD PTR [r13+15840]
	lea rdx, QWORD PTR [r13+12320]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
267:
	vmovdqu64 ymm16, YMMWORD PTR [r11+14432]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8448]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+13376], ymm18
	add r11, 32
	sub rcx, 1
	jne 267b
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+8448]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+14432]
	lea rdx, QWORD PTR [r13+13376]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
268:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12320]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8448]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+15136], ymm19
	add r11, 32
	sub rcx, 1
	jne 268b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
269:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13376]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15136]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+8448], ymm19
	add r11, 32
	sub rcx, 1
	jne 269b
	lea r8, QWORD PTR [r13+15840]
	lea r9, QWORD PTR [r13+8448]
	lea rdx, QWORD PTR [r13+13376]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+14784]
	lea rdx, QWORD PTR [r13+8448]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
270:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13376]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8448]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+14784], ymm19
	add r11, 32
	sub rcx, 1
	jne 270b
	lea r8, QWORD PTR [r13+22176]
	lea r9, QWORD PTR [r13+22880]
	lea rdx, QWORD PTR [r13+8448]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
271:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3168]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+11616]
	vmovdqu64 ymm20, YMMWORD PTR [r11+8800]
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
	vmovdqu64 YMMWORD PTR [r11+22176], ymm21
	vmovdqu64 YMMWORD PTR [r11+22880], ymm22
	add r11, 32
	sub rcx, 1
	jne 271b
	lea r8, QWORD PTR [r13+22176]
	lea r9, QWORD PTR [r13+22880]
	lea rdx, QWORD PTR [r13+13376]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+13376]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+13728]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+15840]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
272:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4224]
	vmovdqu64 ymm17, YMMWORD PTR [r11+704]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+12320], ymm19
	add r11, 32
	sub rcx, 1
	jne 272b
	lea r8, QWORD PTR [r13+12320]
	lea r9, QWORD PTR [r13+22880]
	lea rdx, QWORD PTR [r13+4224]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+4224]
	lea r9, QWORD PTR [r13+4224]
	lea rdx, QWORD PTR [r13+22880]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
273:
	vmovdqu64 ymm16, YMMWORD PTR [r11+352]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3168]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+12320], ymm18
	add r11, 32
	sub rcx, 1
	jne 273b
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+12320]
	lea rdx, QWORD PTR [r13+3168]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+352]
	lea rdx, QWORD PTR [r13+12320]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
274:
	vmovdqu64 ymm16, YMMWORD PTR [r11+22880]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3168]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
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
	vmovdqu64 ymm16, YMMWORD PTR [r11+12320]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+3168], ymm19
	add r11, 32
	sub rcx, 1
	jne 275b
	lea r8, QWORD PTR [r13+4224]
	lea r9, QWORD PTR [r13+3168]
	lea rdx, QWORD PTR [r13+12320]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+15840]
	lea r9, QWORD PTR [r13+704]
	lea rdx, QWORD PTR [r13+4224]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
276:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12320]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4224]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+11968]
	vmovdqu64 ymm20, YMMWORD PTR [r11+9152]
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
	vmovdqu64 YMMWORD PTR [r11+4224], ymm22
	add r11, 32
	sub rcx, 1
	jne 276b
	lea r8, QWORD PTR [r13+4224]
	lea r9, QWORD PTR [r13+22176]
	lea rdx, QWORD PTR [r13+11968]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+11968]
	lea r9, QWORD PTR [r13+11968]
	lea rdx, QWORD PTR [r13+22176]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
277:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8800]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11616]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+4224], ymm18
	add r11, 32
	sub rcx, 1
	jne 277b
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+4224]
	lea rdx, QWORD PTR [r13+11616]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+8800]
	lea rdx, QWORD PTR [r13+4224]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
278:
	vmovdqu64 ymm16, YMMWORD PTR [r11+22176]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11616]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+8800], ymm19
	add r11, 32
	sub rcx, 1
	jne 278b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
279:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4224]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8800]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+22176], ymm19
	add r11, 32
	sub rcx, 1
	jne 279b
	lea r8, QWORD PTR [r13+11968]
	lea r9, QWORD PTR [r13+22176]
	lea rdx, QWORD PTR [r13+4224]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+15840]
	lea r9, QWORD PTR [r13+9152]
	lea rdx, QWORD PTR [r13+11968]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
280:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4224]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11968]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+9152], ymm19
	add r11, 32
	sub rcx, 1
	jne 280b
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+6688]
	lea rdx, QWORD PTR [r13+11968]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+15840]
	lea r9, QWORD PTR [r13+7040]
	lea rdx, QWORD PTR [r13+6688]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+15136]
	lea rdx, QWORD PTR [r13+7040]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+15840]
	lea r9, QWORD PTR [r13+14784]
	lea rdx, QWORD PTR [r13+13728]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+8448]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+14784]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
281:
	vmovdqu64 ymm16, YMMWORD PTR [r11+11968]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+7040]
	vmovdqu64 ymm20, YMMWORD PTR [r11+8800]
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
	vmovdqu64 YMMWORD PTR [r11+13376], ymm21
	vmovdqu64 YMMWORD PTR [r11+8448], ymm22
	add r11, 32
	sub rcx, 1
	jne 281b
	lea r8, QWORD PTR [r13+13376]
	lea r9, QWORD PTR [r13+8448]
	lea rdx, QWORD PTR [r13+15840]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+15840]
	lea r9, QWORD PTR [r13+15840]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+15840]
	lea rdx, QWORD PTR [r13+4224]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
282:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6688]
	vmovdqu64 ymm17, YMMWORD PTR [r11+704]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+22176], ymm19
	add r11, 32
	sub rcx, 1
	jne 282b
	lea r8, QWORD PTR [r13+22176]
	lea r9, QWORD PTR [r13+8448]
	lea rdx, QWORD PTR [r13+6688]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+6688]
	lea r9, QWORD PTR [r13+6688]
	lea rdx, QWORD PTR [r13+8448]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
283:
	vmovdqu64 ymm16, YMMWORD PTR [r11+352]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11968]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+22176], ymm18
	add r11, 32
	sub rcx, 1
	jne 283b
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+22176]
	lea rdx, QWORD PTR [r13+11968]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+352]
	lea rdx, QWORD PTR [r13+22176]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
284:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8448]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11968]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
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
	vmovdqu64 ymm16, YMMWORD PTR [r11+22176]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+11968], ymm19
	add r11, 32
	sub rcx, 1
	jne 285b
	lea r8, QWORD PTR [r13+6688]
	lea r9, QWORD PTR [r13+11968]
	lea rdx, QWORD PTR [r13+22176]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+4224]
	lea r9, QWORD PTR [r13+704]
	lea rdx, QWORD PTR [r13+6688]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
286:
	vmovdqu64 ymm16, YMMWORD PTR [r11+22176]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6688]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+13728]
	vmovdqu64 ymm20, YMMWORD PTR [r11+9152]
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
	vmovdqu64 YMMWORD PTR [r11+6688], ymm22
	add r11, 32
	sub rcx, 1
	jne 286b
	lea r8, QWORD PTR [r13+6688]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+13728]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+13728]
	lea rdx, QWORD PTR [r13+13376]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
287:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8800]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7040]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+6688], ymm18
	add r11, 32
	sub rcx, 1
	jne 287b
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+6688]
	lea rdx, QWORD PTR [r13+7040]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+8800]
	lea rdx, QWORD PTR [r13+6688]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
288:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13376]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7040]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+15136], ymm19
	add r11, 32
	sub rcx, 1
	jne 288b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
289:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6688]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15136]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+13376], ymm19
	add r11, 32
	sub rcx, 1
	jne 289b
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+6688]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+4224]
	lea r9, QWORD PTR [r13+9152]
	lea rdx, QWORD PTR [r13+13728]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
290:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6688]
	vmovdqu64 ymm17, YMMWORD PTR [r11+13728]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+9152], ymm19
	add r11, 32
	sub rcx, 1
	jne 290b
	lea r8, QWORD PTR [r13+14784]
	lea r9, QWORD PTR [r13+15840]
	lea rdx, QWORD PTR [r13+13728]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
291:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15136]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+9152]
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
	vmovdqu64 YMMWORD PTR [r11+15840], ymm21
	vmovdqu64 YMMWORD PTR [r11+14784], ymm22
	add r11, 32
	sub rcx, 1
	jne 291b
	lea r8, QWORD PTR [r13+15840]
	lea r9, QWORD PTR [r13+15840]
	lea rdx, QWORD PTR [r13+6688]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+14784]
	lea r9, QWORD PTR [r13+14784]
	lea rdx, QWORD PTR [r13+4224]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
292:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15136]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15840]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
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
	vmovdqu64 YMMWORD PTR [r11+13376], ymm19
	add r11, 32
	sub rcx, 1
	jne 292b
	lea r8, QWORD PTR [r13+6688]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
293:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4224]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15136]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+13376], ymm19
	add r11, 32
	sub rcx, 1
	jne 293b
	lea r8, QWORD PTR [r13+9152]
	lea r9, QWORD PTR [r13+15840]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+6688]
	lea rdx, QWORD PTR [r13+15840]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+13376]
	lea r9, QWORD PTR [r13+14784]
	lea rdx, QWORD PTR [r13+6688]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
294:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15840]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6688]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+14784], ymm18
	add r11, 32
	sub rcx, 1
	jne 294b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
295:
	vmovdqu64 ymm16, YMMWORD PTR [r11+14784]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15840]
	vpxorq ymm18, ymm18, ymm18
	vpsllq ymm30, ymm16, 1
	vpaddq ymm18, ymm18, ymm30
	vpsllq ymm30, ymm17, 1
	vpaddq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+6688], ymm18
	add r11, 32
	sub rcx, 1
	jne 295b
	lea r8, QWORD PTR [r13+9152]
	lea r9, QWORD PTR [r13+6688]
	lea rdx, QWORD PTR [r13+15840]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+13376]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+9152]
	call {vg_p521_mul_ca_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
296:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15840]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9152]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+6688], ymm19
	add r11, 32
	sub rcx, 1
	jne 296b
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+14784]
	lea rdx, QWORD PTR [r13+15840]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+9152]
	lea r9, QWORD PTR [r13+352]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
297:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15840]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15136]
	vpxorq ymm18, ymm18, ymm18
	vpsllq ymm30, ymm16, 2
	vpaddq ymm18, ymm18, ymm30
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r11+352], ymm18
	add r11, 32
	sub rcx, 1
	jne 297b
	lea r8, QWORD PTR [r13+9152]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+15840]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+14784]
	lea r9, QWORD PTR [r13+6688]
	lea rdx, QWORD PTR [r13+9152]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [r13+15840]
	lea r9, QWORD PTR [r13+704]
	lea rdx, QWORD PTR [r13+6688]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
298:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9152]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6688]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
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
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+6688]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
299:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6688]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+13728], ymm17
	add r11, 32
	sub rcx, 1
	jne 299b
	lea r8, QWORD PTR [r13+6688]
	lea r9, QWORD PTR [r13+13728]
	lea rdx, QWORD PTR [r13+13376]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2100:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13376]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+9152], ymm17
	add r11, 32
	sub rcx, 1
	jne 2100b
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+9152]
	lea rdx, QWORD PTR [r13+13376]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+6688]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+13728]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+13376]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+6688]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+6688]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+9152]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+6688]
	lea r9, QWORD PTR [r13+352]
	lea rdx, QWORD PTR [r13+13376]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+9152]
	lea r9, QWORD PTR [r13+704]
	lea rdx, QWORD PTR [r13+6688]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2101:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13376]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6688]
	vpermq ymm18, ymm16, 57
	vpermq ymm19, ymm17, 57
	vmovdqu64 YMMWORD PTR [r11+9152], ymm18
	vmovdqu64 YMMWORD PTR [r11+704], ymm19
	add r11, 32
	sub rcx, 1
	jne 2101b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2102:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9152]
	vmovdqu64 ymm17, YMMWORD PTR [r11+13376]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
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
	vmovdqu64 YMMWORD PTR [r11+15840], ymm17
	add r11, 32
	sub rcx, 1
	jne 2103b
	lea r8, QWORD PTR [r13+352]
	lea r9, QWORD PTR [r13+15840]
	lea rdx, QWORD PTR [r13+14784]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [r13+14784]
	lea r9, QWORD PTR [r13+14784]
	lea rdx, QWORD PTR [r13+352]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+352]
	lea r9, QWORD PTR [r13+14784]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2104:
	vmovdqu64 ymm16, YMMWORD PTR [r11+704]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6688]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+4224], ymm19
	add r11, 32
	sub rcx, 1
	jne 2104b
	lea r8, QWORD PTR [r13+4224]
	lea r9, QWORD PTR [r13+15840]
	lea rdx, QWORD PTR [r13+704]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [r13+704]
	lea r9, QWORD PTR [r13+704]
	lea rdx, QWORD PTR [r13+4224]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2105:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13376]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9152]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+15840], ymm18
	add r11, 32
	sub rcx, 1
	jne 2105b
	lea r8, QWORD PTR [r13+352]
	lea r9, QWORD PTR [r13+15840]
	lea rdx, QWORD PTR [r13+9152]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+13376]
	lea r9, QWORD PTR [r13+352]
	lea rdx, QWORD PTR [r13+15840]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2106:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4224]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9152]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+13376], ymm19
	add r11, 32
	sub rcx, 1
	jne 2106b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2107:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15840]
	vmovdqu64 ymm17, YMMWORD PTR [r11+13376]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+9152], ymm19
	add r11, 32
	sub rcx, 1
	jne 2107b
	lea r8, QWORD PTR [r13+704]
	lea r9, QWORD PTR [r13+9152]
	lea rdx, QWORD PTR [r13+15840]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+6688]
	lea r9, QWORD PTR [r13+15136]
	lea rdx, QWORD PTR [r13+9152]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2108:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15840]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9152]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+13376]
	vmovdqa64 ymm20, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20, ymm20, ymm30
	vpsubq ymm20, ymm20, ymm17
	vpermq ymm21, ymm19, 78
	vmovdqu64 YMMWORD PTR [r11+6688], ymm20
	vmovdqu64 YMMWORD PTR [r11+15840], ymm21
	add r11, 32
	sub rcx, 1
	jne 2108b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2109:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6688]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15840]
	vmovdqu64 ymm18, YMMWORD PTR [r11+13376]
	vmovdqu64 ymm19, YMMWORD PTR [r11+3680]
	vpermq ymm20, ymm16, 78
	vmovdqa64 ymm21, ymm17
	vpermq ymm30, ymm19, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm18
	vmovdqu64 YMMWORD PTR [r11+9152], ymm20
	vmovdqu64 YMMWORD PTR [r11+15136], ymm21
	add r11, 32
	sub rcx, 1
	jne 2109b
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+15136]
	lea rdx, QWORD PTR [r13+704]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+704]
	lea r9, QWORD PTR [r13+15136]
	lea rdx, QWORD PTR [r13+4224]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2110:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9152]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6688]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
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
	lea rdx, QWORD PTR [r13+9152]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2111:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13376]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15840]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+7040], ymm18
	add r11, 32
	sub rcx, 1
	jne 2111b
	lea r8, QWORD PTR [r13+704]
	lea r9, QWORD PTR [r13+7040]
	lea rdx, QWORD PTR [r13+15840]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+704]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+7040]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2112:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9152]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15840]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+13376], ymm19
	add r11, 32
	sub rcx, 1
	jne 2112b
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2113:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7040]
	vmovdqu64 ymm17, YMMWORD PTR [r11+13376]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+15840], ymm19
	add r11, 32
	sub rcx, 1
	jne 2113b
	lea r8, QWORD PTR [r13+15840]
	lea r9, QWORD PTR [r13+352]
	lea rdx, QWORD PTR [r13+7040]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [r13+4224]
	lea r9, QWORD PTR [r13+6688]
	lea rdx, QWORD PTR [r13+352]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [r13]
	mov ecx, 11
2114:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7040]
	vmovdqu64 ymm17, YMMWORD PTR [r11+352]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+4224], ymm19
	add r11, 32
	sub rcx, 1
	jne 2114b
	lea r8, QWORD PTR [r13+13728]
	lea r9, QWORD PTR [r13+14784]
	lea rdx, QWORD PTR [r13+352]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+352]
	lea r9, QWORD PTR [r13+15136]
	lea rdx, QWORD PTR [r13+14784]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [r13+14784]
	lea r9, QWORD PTR [r13+14784]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+14784]
	lea r9, QWORD PTR [r13+13376]
	lea rdx, QWORD PTR [r13+352]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+15136]
	lea r9, QWORD PTR [r13+14784]
	lea rdx, QWORD PTR [r13+13376]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [r13+4224]
	lea rdx, QWORD PTR [r13+15136]
	call {vg_p521_carry_ifma}
	mov rax, QWORD PTR [r13+352]
	mov QWORD PTR [r13+0], rax
	mov rax, QWORD PTR [r13+15136]
	mov QWORD PTR [r13+8], rax
	mov rax, QWORD PTR [r13+13376]
	mov QWORD PTR [r13+16], rax
	mov QWORD PTR [r13+24], 0
	mov rax, QWORD PTR [r13+384]
	mov QWORD PTR [r13+32], rax
	mov rax, QWORD PTR [r13+15168]
	mov QWORD PTR [r13+40], rax
	mov rax, QWORD PTR [r13+13408]
	mov QWORD PTR [r13+48], rax
	mov QWORD PTR [r13+56], 0
	mov rax, QWORD PTR [r13+416]
	mov QWORD PTR [r13+64], rax
	mov rax, QWORD PTR [r13+15200]
	mov QWORD PTR [r13+72], rax
	mov rax, QWORD PTR [r13+13440]
	mov QWORD PTR [r13+80], rax
	mov QWORD PTR [r13+88], 0
	mov rax, QWORD PTR [r13+448]
	mov QWORD PTR [r13+96], rax
	mov rax, QWORD PTR [r13+15232]
	mov QWORD PTR [r13+104], rax
	mov rax, QWORD PTR [r13+13472]
	mov QWORD PTR [r13+112], rax
	mov QWORD PTR [r13+120], 0
	mov rax, QWORD PTR [r13+480]
	mov QWORD PTR [r13+128], rax
	mov rax, QWORD PTR [r13+15264]
	mov QWORD PTR [r13+136], rax
	mov rax, QWORD PTR [r13+13504]
	mov QWORD PTR [r13+144], rax
	mov QWORD PTR [r13+152], 0
	mov rax, QWORD PTR [r13+512]
	mov QWORD PTR [r13+160], rax
	mov rax, QWORD PTR [r13+15296]
	mov QWORD PTR [r13+168], rax
	mov rax, QWORD PTR [r13+13536]
	mov QWORD PTR [r13+176], rax
	mov QWORD PTR [r13+184], 0
	mov rax, QWORD PTR [r13+544]
	mov QWORD PTR [r13+192], rax
	mov rax, QWORD PTR [r13+15328]
	mov QWORD PTR [r13+200], rax
	mov rax, QWORD PTR [r13+13568]
	mov QWORD PTR [r13+208], rax
	mov QWORD PTR [r13+216], 0
	mov rax, QWORD PTR [r13+576]
	mov QWORD PTR [r13+224], rax
	mov rax, QWORD PTR [r13+15360]
	mov QWORD PTR [r13+232], rax
	mov rax, QWORD PTR [r13+13600]
	mov QWORD PTR [r13+240], rax
	mov QWORD PTR [r13+248], 0
	mov rax, QWORD PTR [r13+608]
	mov QWORD PTR [r13+256], rax
	mov rax, QWORD PTR [r13+15392]
	mov QWORD PTR [r13+264], rax
	mov rax, QWORD PTR [r13+13632]
	mov QWORD PTR [r13+272], rax
	mov QWORD PTR [r13+280], 0
	mov rax, QWORD PTR [r13+640]
	mov QWORD PTR [r13+288], rax
	mov rax, QWORD PTR [r13+15424]
	mov QWORD PTR [r13+296], rax
	mov rax, QWORD PTR [r13+13664]
	mov QWORD PTR [r13+304], rax
	mov QWORD PTR [r13+312], 0
	mov rax, QWORD PTR [r13+672]
	mov QWORD PTR [r13+320], rax
	mov rax, QWORD PTR [r13+15456]
	mov QWORD PTR [r13+328], rax
	mov rax, QWORD PTR [r13+13696]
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
