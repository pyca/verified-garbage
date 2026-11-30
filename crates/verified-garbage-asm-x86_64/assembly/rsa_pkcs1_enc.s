// The functions of `src/rsa_pkcs1_enc.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_decrypt_precomputed_sha256_shani_crt_ifma512:
	lea rsp, [rsp-200]
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_ifma512}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch_shani}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch_shani}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	lea rsp, [rsp+200]
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-3984]
	vmovdqu YMMWORD PTR [rsp+3952], ymm0
	vmovdqu YMMWORD PTR [rsp+3920], ymm0
	vmovdqu YMMWORD PTR [rsp+3888], ymm0
	vmovdqu YMMWORD PTR [rsp+3856], ymm0
	vmovdqu YMMWORD PTR [rsp+3824], ymm0
	vmovdqu YMMWORD PTR [rsp+3792], ymm0
	vmovdqu YMMWORD PTR [rsp+3760], ymm0
	vmovdqu YMMWORD PTR [rsp+3728], ymm0
	vmovdqu YMMWORD PTR [rsp+3696], ymm0
	vmovdqu YMMWORD PTR [rsp+3664], ymm0
	vmovdqu YMMWORD PTR [rsp+3632], ymm0
	vmovdqu YMMWORD PTR [rsp+3600], ymm0
	vmovdqu YMMWORD PTR [rsp+3568], ymm0
	vmovdqu YMMWORD PTR [rsp+3536], ymm0
	vmovdqu YMMWORD PTR [rsp+3504], ymm0
	vmovdqu YMMWORD PTR [rsp+3472], ymm0
	vmovdqu YMMWORD PTR [rsp+3440], ymm0
	vmovdqu YMMWORD PTR [rsp+3408], ymm0
	vmovdqu YMMWORD PTR [rsp+3376], ymm0
	vmovdqu YMMWORD PTR [rsp+3344], ymm0
	vmovdqu YMMWORD PTR [rsp+3312], ymm0
	vmovdqu YMMWORD PTR [rsp+3280], ymm0
	vmovdqu YMMWORD PTR [rsp+3248], ymm0
	vmovdqu YMMWORD PTR [rsp+3216], ymm0
	vmovdqu YMMWORD PTR [rsp+3184], ymm0
	vmovdqu YMMWORD PTR [rsp+3152], ymm0
	vmovdqu YMMWORD PTR [rsp+3120], ymm0
	vmovdqu YMMWORD PTR [rsp+3088], ymm0
	vmovdqu YMMWORD PTR [rsp+3056], ymm0
	vmovdqu YMMWORD PTR [rsp+3024], ymm0
	vmovdqu YMMWORD PTR [rsp+2992], ymm0
	vmovdqu YMMWORD PTR [rsp+2960], ymm0
	vmovdqu YMMWORD PTR [rsp+2928], ymm0
	vmovdqu YMMWORD PTR [rsp+2896], ymm0
	vmovdqu YMMWORD PTR [rsp+2864], ymm0
	vmovdqu YMMWORD PTR [rsp+2832], ymm0
	vmovdqu YMMWORD PTR [rsp+2800], ymm0
	vmovdqu YMMWORD PTR [rsp+2768], ymm0
	vmovdqu YMMWORD PTR [rsp+2736], ymm0
	vmovdqu YMMWORD PTR [rsp+2704], ymm0
	vmovdqu YMMWORD PTR [rsp+2672], ymm0
	vmovdqu YMMWORD PTR [rsp+2640], ymm0
	vmovdqu YMMWORD PTR [rsp+2608], ymm0
	vmovdqu YMMWORD PTR [rsp+2576], ymm0
	vmovdqu YMMWORD PTR [rsp+2544], ymm0
	vmovdqu YMMWORD PTR [rsp+2512], ymm0
	vmovdqu YMMWORD PTR [rsp+2480], ymm0
	vmovdqu YMMWORD PTR [rsp+2448], ymm0
	vmovdqu YMMWORD PTR [rsp+2416], ymm0
	vmovdqu YMMWORD PTR [rsp+2384], ymm0
	vmovdqu YMMWORD PTR [rsp+2352], ymm0
	vmovdqu YMMWORD PTR [rsp+2320], ymm0
	vmovdqu YMMWORD PTR [rsp+2288], ymm0
	vmovdqu YMMWORD PTR [rsp+2256], ymm0
	vmovdqu YMMWORD PTR [rsp+2224], ymm0
	vmovdqu YMMWORD PTR [rsp+2192], ymm0
	vmovdqu YMMWORD PTR [rsp+2160], ymm0
	vmovdqu YMMWORD PTR [rsp+2128], ymm0
	vmovdqu YMMWORD PTR [rsp+2096], ymm0
	vmovdqu YMMWORD PTR [rsp+2064], ymm0
	vmovdqu YMMWORD PTR [rsp+2032], ymm0
	vmovdqu YMMWORD PTR [rsp+2000], ymm0
	vmovdqu YMMWORD PTR [rsp+1968], ymm0
	vmovdqu YMMWORD PTR [rsp+1936], ymm0
	vmovdqu YMMWORD PTR [rsp+1904], ymm0
	vmovdqu YMMWORD PTR [rsp+1872], ymm0
	vmovdqu YMMWORD PTR [rsp+1840], ymm0
	vmovdqu YMMWORD PTR [rsp+1808], ymm0
	vmovdqu YMMWORD PTR [rsp+1776], ymm0
	vmovdqu YMMWORD PTR [rsp+1744], ymm0
	vmovdqu YMMWORD PTR [rsp+1712], ymm0
	vmovdqu YMMWORD PTR [rsp+1680], ymm0
	vmovdqu YMMWORD PTR [rsp+1648], ymm0
	vmovdqu YMMWORD PTR [rsp+1616], ymm0
	vmovdqu YMMWORD PTR [rsp+1584], ymm0
	vmovdqu YMMWORD PTR [rsp+1552], ymm0
	vmovdqu YMMWORD PTR [rsp+1520], ymm0
	vmovdqu YMMWORD PTR [rsp+1488], ymm0
	vmovdqu YMMWORD PTR [rsp+1456], ymm0
	vmovdqu YMMWORD PTR [rsp+1424], ymm0
	vmovdqu YMMWORD PTR [rsp+1392], ymm0
	vmovdqu YMMWORD PTR [rsp+1360], ymm0
	vmovdqu YMMWORD PTR [rsp+1328], ymm0
	vmovdqu YMMWORD PTR [rsp+1296], ymm0
	vmovdqu YMMWORD PTR [rsp+1264], ymm0
	vmovdqu YMMWORD PTR [rsp+1232], ymm0
	vmovdqu YMMWORD PTR [rsp+1200], ymm0
	vmovdqu YMMWORD PTR [rsp+1168], ymm0
	vmovdqu YMMWORD PTR [rsp+1136], ymm0
	vmovdqu YMMWORD PTR [rsp+1104], ymm0
	vmovdqu YMMWORD PTR [rsp+1072], ymm0
	vmovdqu YMMWORD PTR [rsp+1040], ymm0
	vmovdqu YMMWORD PTR [rsp+1008], ymm0
	vmovdqu YMMWORD PTR [rsp+976], ymm0
	vmovdqu YMMWORD PTR [rsp+944], ymm0
	vmovdqu YMMWORD PTR [rsp+912], ymm0
	vmovdqu YMMWORD PTR [rsp+880], ymm0
	vmovdqu YMMWORD PTR [rsp+848], ymm0
	vmovdqu YMMWORD PTR [rsp+816], ymm0
	vmovdqu YMMWORD PTR [rsp+784], ymm0
	vmovdqu YMMWORD PTR [rsp+752], ymm0
	vmovdqu YMMWORD PTR [rsp+720], ymm0
	vmovdqu YMMWORD PTR [rsp+688], ymm0
	vmovdqu YMMWORD PTR [rsp+656], ymm0
	vmovdqu YMMWORD PTR [rsp+624], ymm0
	vmovdqu YMMWORD PTR [rsp+592], ymm0
	vmovdqu YMMWORD PTR [rsp+560], ymm0
	vmovdqu YMMWORD PTR [rsp+528], ymm0
	vmovdqu YMMWORD PTR [rsp+496], ymm0
	vmovdqu YMMWORD PTR [rsp+464], ymm0
	vmovdqu YMMWORD PTR [rsp+432], ymm0
	vmovdqu YMMWORD PTR [rsp+400], ymm0
	vmovdqu YMMWORD PTR [rsp+368], ymm0
	vmovdqu YMMWORD PTR [rsp+336], ymm0
	vmovdqu YMMWORD PTR [rsp+304], ymm0
	vmovdqu YMMWORD PTR [rsp+272], ymm0
	vmovdqu YMMWORD PTR [rsp+240], ymm0
	vmovdqu YMMWORD PTR [rsp+208], ymm0
	vmovdqu YMMWORD PTR [rsp+176], ymm0
	vmovdqu YMMWORD PTR [rsp+144], ymm0
	vmovdqu YMMWORD PTR [rsp+112], ymm0
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+3984]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_shani_crt_ifma:
	lea rsp, [rsp-200]
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_ifma}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch_shani}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch_shani}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	lea rsp, [rsp+200]
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-3984]
	vmovdqu YMMWORD PTR [rsp+3952], ymm0
	vmovdqu YMMWORD PTR [rsp+3920], ymm0
	vmovdqu YMMWORD PTR [rsp+3888], ymm0
	vmovdqu YMMWORD PTR [rsp+3856], ymm0
	vmovdqu YMMWORD PTR [rsp+3824], ymm0
	vmovdqu YMMWORD PTR [rsp+3792], ymm0
	vmovdqu YMMWORD PTR [rsp+3760], ymm0
	vmovdqu YMMWORD PTR [rsp+3728], ymm0
	vmovdqu YMMWORD PTR [rsp+3696], ymm0
	vmovdqu YMMWORD PTR [rsp+3664], ymm0
	vmovdqu YMMWORD PTR [rsp+3632], ymm0
	vmovdqu YMMWORD PTR [rsp+3600], ymm0
	vmovdqu YMMWORD PTR [rsp+3568], ymm0
	vmovdqu YMMWORD PTR [rsp+3536], ymm0
	vmovdqu YMMWORD PTR [rsp+3504], ymm0
	vmovdqu YMMWORD PTR [rsp+3472], ymm0
	vmovdqu YMMWORD PTR [rsp+3440], ymm0
	vmovdqu YMMWORD PTR [rsp+3408], ymm0
	vmovdqu YMMWORD PTR [rsp+3376], ymm0
	vmovdqu YMMWORD PTR [rsp+3344], ymm0
	vmovdqu YMMWORD PTR [rsp+3312], ymm0
	vmovdqu YMMWORD PTR [rsp+3280], ymm0
	vmovdqu YMMWORD PTR [rsp+3248], ymm0
	vmovdqu YMMWORD PTR [rsp+3216], ymm0
	vmovdqu YMMWORD PTR [rsp+3184], ymm0
	vmovdqu YMMWORD PTR [rsp+3152], ymm0
	vmovdqu YMMWORD PTR [rsp+3120], ymm0
	vmovdqu YMMWORD PTR [rsp+3088], ymm0
	vmovdqu YMMWORD PTR [rsp+3056], ymm0
	vmovdqu YMMWORD PTR [rsp+3024], ymm0
	vmovdqu YMMWORD PTR [rsp+2992], ymm0
	vmovdqu YMMWORD PTR [rsp+2960], ymm0
	vmovdqu YMMWORD PTR [rsp+2928], ymm0
	vmovdqu YMMWORD PTR [rsp+2896], ymm0
	vmovdqu YMMWORD PTR [rsp+2864], ymm0
	vmovdqu YMMWORD PTR [rsp+2832], ymm0
	vmovdqu YMMWORD PTR [rsp+2800], ymm0
	vmovdqu YMMWORD PTR [rsp+2768], ymm0
	vmovdqu YMMWORD PTR [rsp+2736], ymm0
	vmovdqu YMMWORD PTR [rsp+2704], ymm0
	vmovdqu YMMWORD PTR [rsp+2672], ymm0
	vmovdqu YMMWORD PTR [rsp+2640], ymm0
	vmovdqu YMMWORD PTR [rsp+2608], ymm0
	vmovdqu YMMWORD PTR [rsp+2576], ymm0
	vmovdqu YMMWORD PTR [rsp+2544], ymm0
	vmovdqu YMMWORD PTR [rsp+2512], ymm0
	vmovdqu YMMWORD PTR [rsp+2480], ymm0
	vmovdqu YMMWORD PTR [rsp+2448], ymm0
	vmovdqu YMMWORD PTR [rsp+2416], ymm0
	vmovdqu YMMWORD PTR [rsp+2384], ymm0
	vmovdqu YMMWORD PTR [rsp+2352], ymm0
	vmovdqu YMMWORD PTR [rsp+2320], ymm0
	vmovdqu YMMWORD PTR [rsp+2288], ymm0
	vmovdqu YMMWORD PTR [rsp+2256], ymm0
	vmovdqu YMMWORD PTR [rsp+2224], ymm0
	vmovdqu YMMWORD PTR [rsp+2192], ymm0
	vmovdqu YMMWORD PTR [rsp+2160], ymm0
	vmovdqu YMMWORD PTR [rsp+2128], ymm0
	vmovdqu YMMWORD PTR [rsp+2096], ymm0
	vmovdqu YMMWORD PTR [rsp+2064], ymm0
	vmovdqu YMMWORD PTR [rsp+2032], ymm0
	vmovdqu YMMWORD PTR [rsp+2000], ymm0
	vmovdqu YMMWORD PTR [rsp+1968], ymm0
	vmovdqu YMMWORD PTR [rsp+1936], ymm0
	vmovdqu YMMWORD PTR [rsp+1904], ymm0
	vmovdqu YMMWORD PTR [rsp+1872], ymm0
	vmovdqu YMMWORD PTR [rsp+1840], ymm0
	vmovdqu YMMWORD PTR [rsp+1808], ymm0
	vmovdqu YMMWORD PTR [rsp+1776], ymm0
	vmovdqu YMMWORD PTR [rsp+1744], ymm0
	vmovdqu YMMWORD PTR [rsp+1712], ymm0
	vmovdqu YMMWORD PTR [rsp+1680], ymm0
	vmovdqu YMMWORD PTR [rsp+1648], ymm0
	vmovdqu YMMWORD PTR [rsp+1616], ymm0
	vmovdqu YMMWORD PTR [rsp+1584], ymm0
	vmovdqu YMMWORD PTR [rsp+1552], ymm0
	vmovdqu YMMWORD PTR [rsp+1520], ymm0
	vmovdqu YMMWORD PTR [rsp+1488], ymm0
	vmovdqu YMMWORD PTR [rsp+1456], ymm0
	vmovdqu YMMWORD PTR [rsp+1424], ymm0
	vmovdqu YMMWORD PTR [rsp+1392], ymm0
	vmovdqu YMMWORD PTR [rsp+1360], ymm0
	vmovdqu YMMWORD PTR [rsp+1328], ymm0
	vmovdqu YMMWORD PTR [rsp+1296], ymm0
	vmovdqu YMMWORD PTR [rsp+1264], ymm0
	vmovdqu YMMWORD PTR [rsp+1232], ymm0
	vmovdqu YMMWORD PTR [rsp+1200], ymm0
	vmovdqu YMMWORD PTR [rsp+1168], ymm0
	vmovdqu YMMWORD PTR [rsp+1136], ymm0
	vmovdqu YMMWORD PTR [rsp+1104], ymm0
	vmovdqu YMMWORD PTR [rsp+1072], ymm0
	vmovdqu YMMWORD PTR [rsp+1040], ymm0
	vmovdqu YMMWORD PTR [rsp+1008], ymm0
	vmovdqu YMMWORD PTR [rsp+976], ymm0
	vmovdqu YMMWORD PTR [rsp+944], ymm0
	vmovdqu YMMWORD PTR [rsp+912], ymm0
	vmovdqu YMMWORD PTR [rsp+880], ymm0
	vmovdqu YMMWORD PTR [rsp+848], ymm0
	vmovdqu YMMWORD PTR [rsp+816], ymm0
	vmovdqu YMMWORD PTR [rsp+784], ymm0
	vmovdqu YMMWORD PTR [rsp+752], ymm0
	vmovdqu YMMWORD PTR [rsp+720], ymm0
	vmovdqu YMMWORD PTR [rsp+688], ymm0
	vmovdqu YMMWORD PTR [rsp+656], ymm0
	vmovdqu YMMWORD PTR [rsp+624], ymm0
	vmovdqu YMMWORD PTR [rsp+592], ymm0
	vmovdqu YMMWORD PTR [rsp+560], ymm0
	vmovdqu YMMWORD PTR [rsp+528], ymm0
	vmovdqu YMMWORD PTR [rsp+496], ymm0
	vmovdqu YMMWORD PTR [rsp+464], ymm0
	vmovdqu YMMWORD PTR [rsp+432], ymm0
	vmovdqu YMMWORD PTR [rsp+400], ymm0
	vmovdqu YMMWORD PTR [rsp+368], ymm0
	vmovdqu YMMWORD PTR [rsp+336], ymm0
	vmovdqu YMMWORD PTR [rsp+304], ymm0
	vmovdqu YMMWORD PTR [rsp+272], ymm0
	vmovdqu YMMWORD PTR [rsp+240], ymm0
	vmovdqu YMMWORD PTR [rsp+208], ymm0
	vmovdqu YMMWORD PTR [rsp+176], ymm0
	vmovdqu YMMWORD PTR [rsp+144], ymm0
	vmovdqu YMMWORD PTR [rsp+112], ymm0
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+3984]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_shani_crt_adx:
	lea rsp, [rsp-200]
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_adx}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch_shani}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch_shani}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	lea rsp, [rsp+200]
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-3984]
	vmovdqu YMMWORD PTR [rsp+3952], ymm0
	vmovdqu YMMWORD PTR [rsp+3920], ymm0
	vmovdqu YMMWORD PTR [rsp+3888], ymm0
	vmovdqu YMMWORD PTR [rsp+3856], ymm0
	vmovdqu YMMWORD PTR [rsp+3824], ymm0
	vmovdqu YMMWORD PTR [rsp+3792], ymm0
	vmovdqu YMMWORD PTR [rsp+3760], ymm0
	vmovdqu YMMWORD PTR [rsp+3728], ymm0
	vmovdqu YMMWORD PTR [rsp+3696], ymm0
	vmovdqu YMMWORD PTR [rsp+3664], ymm0
	vmovdqu YMMWORD PTR [rsp+3632], ymm0
	vmovdqu YMMWORD PTR [rsp+3600], ymm0
	vmovdqu YMMWORD PTR [rsp+3568], ymm0
	vmovdqu YMMWORD PTR [rsp+3536], ymm0
	vmovdqu YMMWORD PTR [rsp+3504], ymm0
	vmovdqu YMMWORD PTR [rsp+3472], ymm0
	vmovdqu YMMWORD PTR [rsp+3440], ymm0
	vmovdqu YMMWORD PTR [rsp+3408], ymm0
	vmovdqu YMMWORD PTR [rsp+3376], ymm0
	vmovdqu YMMWORD PTR [rsp+3344], ymm0
	vmovdqu YMMWORD PTR [rsp+3312], ymm0
	vmovdqu YMMWORD PTR [rsp+3280], ymm0
	vmovdqu YMMWORD PTR [rsp+3248], ymm0
	vmovdqu YMMWORD PTR [rsp+3216], ymm0
	vmovdqu YMMWORD PTR [rsp+3184], ymm0
	vmovdqu YMMWORD PTR [rsp+3152], ymm0
	vmovdqu YMMWORD PTR [rsp+3120], ymm0
	vmovdqu YMMWORD PTR [rsp+3088], ymm0
	vmovdqu YMMWORD PTR [rsp+3056], ymm0
	vmovdqu YMMWORD PTR [rsp+3024], ymm0
	vmovdqu YMMWORD PTR [rsp+2992], ymm0
	vmovdqu YMMWORD PTR [rsp+2960], ymm0
	vmovdqu YMMWORD PTR [rsp+2928], ymm0
	vmovdqu YMMWORD PTR [rsp+2896], ymm0
	vmovdqu YMMWORD PTR [rsp+2864], ymm0
	vmovdqu YMMWORD PTR [rsp+2832], ymm0
	vmovdqu YMMWORD PTR [rsp+2800], ymm0
	vmovdqu YMMWORD PTR [rsp+2768], ymm0
	vmovdqu YMMWORD PTR [rsp+2736], ymm0
	vmovdqu YMMWORD PTR [rsp+2704], ymm0
	vmovdqu YMMWORD PTR [rsp+2672], ymm0
	vmovdqu YMMWORD PTR [rsp+2640], ymm0
	vmovdqu YMMWORD PTR [rsp+2608], ymm0
	vmovdqu YMMWORD PTR [rsp+2576], ymm0
	vmovdqu YMMWORD PTR [rsp+2544], ymm0
	vmovdqu YMMWORD PTR [rsp+2512], ymm0
	vmovdqu YMMWORD PTR [rsp+2480], ymm0
	vmovdqu YMMWORD PTR [rsp+2448], ymm0
	vmovdqu YMMWORD PTR [rsp+2416], ymm0
	vmovdqu YMMWORD PTR [rsp+2384], ymm0
	vmovdqu YMMWORD PTR [rsp+2352], ymm0
	vmovdqu YMMWORD PTR [rsp+2320], ymm0
	vmovdqu YMMWORD PTR [rsp+2288], ymm0
	vmovdqu YMMWORD PTR [rsp+2256], ymm0
	vmovdqu YMMWORD PTR [rsp+2224], ymm0
	vmovdqu YMMWORD PTR [rsp+2192], ymm0
	vmovdqu YMMWORD PTR [rsp+2160], ymm0
	vmovdqu YMMWORD PTR [rsp+2128], ymm0
	vmovdqu YMMWORD PTR [rsp+2096], ymm0
	vmovdqu YMMWORD PTR [rsp+2064], ymm0
	vmovdqu YMMWORD PTR [rsp+2032], ymm0
	vmovdqu YMMWORD PTR [rsp+2000], ymm0
	vmovdqu YMMWORD PTR [rsp+1968], ymm0
	vmovdqu YMMWORD PTR [rsp+1936], ymm0
	vmovdqu YMMWORD PTR [rsp+1904], ymm0
	vmovdqu YMMWORD PTR [rsp+1872], ymm0
	vmovdqu YMMWORD PTR [rsp+1840], ymm0
	vmovdqu YMMWORD PTR [rsp+1808], ymm0
	vmovdqu YMMWORD PTR [rsp+1776], ymm0
	vmovdqu YMMWORD PTR [rsp+1744], ymm0
	vmovdqu YMMWORD PTR [rsp+1712], ymm0
	vmovdqu YMMWORD PTR [rsp+1680], ymm0
	vmovdqu YMMWORD PTR [rsp+1648], ymm0
	vmovdqu YMMWORD PTR [rsp+1616], ymm0
	vmovdqu YMMWORD PTR [rsp+1584], ymm0
	vmovdqu YMMWORD PTR [rsp+1552], ymm0
	vmovdqu YMMWORD PTR [rsp+1520], ymm0
	vmovdqu YMMWORD PTR [rsp+1488], ymm0
	vmovdqu YMMWORD PTR [rsp+1456], ymm0
	vmovdqu YMMWORD PTR [rsp+1424], ymm0
	vmovdqu YMMWORD PTR [rsp+1392], ymm0
	vmovdqu YMMWORD PTR [rsp+1360], ymm0
	vmovdqu YMMWORD PTR [rsp+1328], ymm0
	vmovdqu YMMWORD PTR [rsp+1296], ymm0
	vmovdqu YMMWORD PTR [rsp+1264], ymm0
	vmovdqu YMMWORD PTR [rsp+1232], ymm0
	vmovdqu YMMWORD PTR [rsp+1200], ymm0
	vmovdqu YMMWORD PTR [rsp+1168], ymm0
	vmovdqu YMMWORD PTR [rsp+1136], ymm0
	vmovdqu YMMWORD PTR [rsp+1104], ymm0
	vmovdqu YMMWORD PTR [rsp+1072], ymm0
	vmovdqu YMMWORD PTR [rsp+1040], ymm0
	vmovdqu YMMWORD PTR [rsp+1008], ymm0
	vmovdqu YMMWORD PTR [rsp+976], ymm0
	vmovdqu YMMWORD PTR [rsp+944], ymm0
	vmovdqu YMMWORD PTR [rsp+912], ymm0
	vmovdqu YMMWORD PTR [rsp+880], ymm0
	vmovdqu YMMWORD PTR [rsp+848], ymm0
	vmovdqu YMMWORD PTR [rsp+816], ymm0
	vmovdqu YMMWORD PTR [rsp+784], ymm0
	vmovdqu YMMWORD PTR [rsp+752], ymm0
	vmovdqu YMMWORD PTR [rsp+720], ymm0
	vmovdqu YMMWORD PTR [rsp+688], ymm0
	vmovdqu YMMWORD PTR [rsp+656], ymm0
	vmovdqu YMMWORD PTR [rsp+624], ymm0
	vmovdqu YMMWORD PTR [rsp+592], ymm0
	vmovdqu YMMWORD PTR [rsp+560], ymm0
	vmovdqu YMMWORD PTR [rsp+528], ymm0
	vmovdqu YMMWORD PTR [rsp+496], ymm0
	vmovdqu YMMWORD PTR [rsp+464], ymm0
	vmovdqu YMMWORD PTR [rsp+432], ymm0
	vmovdqu YMMWORD PTR [rsp+400], ymm0
	vmovdqu YMMWORD PTR [rsp+368], ymm0
	vmovdqu YMMWORD PTR [rsp+336], ymm0
	vmovdqu YMMWORD PTR [rsp+304], ymm0
	vmovdqu YMMWORD PTR [rsp+272], ymm0
	vmovdqu YMMWORD PTR [rsp+240], ymm0
	vmovdqu YMMWORD PTR [rsp+208], ymm0
	vmovdqu YMMWORD PTR [rsp+176], ymm0
	vmovdqu YMMWORD PTR [rsp+144], ymm0
	vmovdqu YMMWORD PTR [rsp+112], ymm0
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+3984]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_shani:
	lea rsp, [rsp-200]
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch_shani}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch_shani}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch_shani}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	lea rsp, [rsp+200]
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-3984]
	movdqu XMMWORD PTR [rsp+3968], xmm0
	movdqu XMMWORD PTR [rsp+3952], xmm0
	movdqu XMMWORD PTR [rsp+3936], xmm0
	movdqu XMMWORD PTR [rsp+3920], xmm0
	movdqu XMMWORD PTR [rsp+3904], xmm0
	movdqu XMMWORD PTR [rsp+3888], xmm0
	movdqu XMMWORD PTR [rsp+3872], xmm0
	movdqu XMMWORD PTR [rsp+3856], xmm0
	movdqu XMMWORD PTR [rsp+3840], xmm0
	movdqu XMMWORD PTR [rsp+3824], xmm0
	movdqu XMMWORD PTR [rsp+3808], xmm0
	movdqu XMMWORD PTR [rsp+3792], xmm0
	movdqu XMMWORD PTR [rsp+3776], xmm0
	movdqu XMMWORD PTR [rsp+3760], xmm0
	movdqu XMMWORD PTR [rsp+3744], xmm0
	movdqu XMMWORD PTR [rsp+3728], xmm0
	movdqu XMMWORD PTR [rsp+3712], xmm0
	movdqu XMMWORD PTR [rsp+3696], xmm0
	movdqu XMMWORD PTR [rsp+3680], xmm0
	movdqu XMMWORD PTR [rsp+3664], xmm0
	movdqu XMMWORD PTR [rsp+3648], xmm0
	movdqu XMMWORD PTR [rsp+3632], xmm0
	movdqu XMMWORD PTR [rsp+3616], xmm0
	movdqu XMMWORD PTR [rsp+3600], xmm0
	movdqu XMMWORD PTR [rsp+3584], xmm0
	movdqu XMMWORD PTR [rsp+3568], xmm0
	movdqu XMMWORD PTR [rsp+3552], xmm0
	movdqu XMMWORD PTR [rsp+3536], xmm0
	movdqu XMMWORD PTR [rsp+3520], xmm0
	movdqu XMMWORD PTR [rsp+3504], xmm0
	movdqu XMMWORD PTR [rsp+3488], xmm0
	movdqu XMMWORD PTR [rsp+3472], xmm0
	movdqu XMMWORD PTR [rsp+3456], xmm0
	movdqu XMMWORD PTR [rsp+3440], xmm0
	movdqu XMMWORD PTR [rsp+3424], xmm0
	movdqu XMMWORD PTR [rsp+3408], xmm0
	movdqu XMMWORD PTR [rsp+3392], xmm0
	movdqu XMMWORD PTR [rsp+3376], xmm0
	movdqu XMMWORD PTR [rsp+3360], xmm0
	movdqu XMMWORD PTR [rsp+3344], xmm0
	movdqu XMMWORD PTR [rsp+3328], xmm0
	movdqu XMMWORD PTR [rsp+3312], xmm0
	movdqu XMMWORD PTR [rsp+3296], xmm0
	movdqu XMMWORD PTR [rsp+3280], xmm0
	movdqu XMMWORD PTR [rsp+3264], xmm0
	movdqu XMMWORD PTR [rsp+3248], xmm0
	movdqu XMMWORD PTR [rsp+3232], xmm0
	movdqu XMMWORD PTR [rsp+3216], xmm0
	movdqu XMMWORD PTR [rsp+3200], xmm0
	movdqu XMMWORD PTR [rsp+3184], xmm0
	movdqu XMMWORD PTR [rsp+3168], xmm0
	movdqu XMMWORD PTR [rsp+3152], xmm0
	movdqu XMMWORD PTR [rsp+3136], xmm0
	movdqu XMMWORD PTR [rsp+3120], xmm0
	movdqu XMMWORD PTR [rsp+3104], xmm0
	movdqu XMMWORD PTR [rsp+3088], xmm0
	movdqu XMMWORD PTR [rsp+3072], xmm0
	movdqu XMMWORD PTR [rsp+3056], xmm0
	movdqu XMMWORD PTR [rsp+3040], xmm0
	movdqu XMMWORD PTR [rsp+3024], xmm0
	movdqu XMMWORD PTR [rsp+3008], xmm0
	movdqu XMMWORD PTR [rsp+2992], xmm0
	movdqu XMMWORD PTR [rsp+2976], xmm0
	movdqu XMMWORD PTR [rsp+2960], xmm0
	movdqu XMMWORD PTR [rsp+2944], xmm0
	movdqu XMMWORD PTR [rsp+2928], xmm0
	movdqu XMMWORD PTR [rsp+2912], xmm0
	movdqu XMMWORD PTR [rsp+2896], xmm0
	movdqu XMMWORD PTR [rsp+2880], xmm0
	movdqu XMMWORD PTR [rsp+2864], xmm0
	movdqu XMMWORD PTR [rsp+2848], xmm0
	movdqu XMMWORD PTR [rsp+2832], xmm0
	movdqu XMMWORD PTR [rsp+2816], xmm0
	movdqu XMMWORD PTR [rsp+2800], xmm0
	movdqu XMMWORD PTR [rsp+2784], xmm0
	movdqu XMMWORD PTR [rsp+2768], xmm0
	movdqu XMMWORD PTR [rsp+2752], xmm0
	movdqu XMMWORD PTR [rsp+2736], xmm0
	movdqu XMMWORD PTR [rsp+2720], xmm0
	movdqu XMMWORD PTR [rsp+2704], xmm0
	movdqu XMMWORD PTR [rsp+2688], xmm0
	movdqu XMMWORD PTR [rsp+2672], xmm0
	movdqu XMMWORD PTR [rsp+2656], xmm0
	movdqu XMMWORD PTR [rsp+2640], xmm0
	movdqu XMMWORD PTR [rsp+2624], xmm0
	movdqu XMMWORD PTR [rsp+2608], xmm0
	movdqu XMMWORD PTR [rsp+2592], xmm0
	movdqu XMMWORD PTR [rsp+2576], xmm0
	movdqu XMMWORD PTR [rsp+2560], xmm0
	movdqu XMMWORD PTR [rsp+2544], xmm0
	movdqu XMMWORD PTR [rsp+2528], xmm0
	movdqu XMMWORD PTR [rsp+2512], xmm0
	movdqu XMMWORD PTR [rsp+2496], xmm0
	movdqu XMMWORD PTR [rsp+2480], xmm0
	movdqu XMMWORD PTR [rsp+2464], xmm0
	movdqu XMMWORD PTR [rsp+2448], xmm0
	movdqu XMMWORD PTR [rsp+2432], xmm0
	movdqu XMMWORD PTR [rsp+2416], xmm0
	movdqu XMMWORD PTR [rsp+2400], xmm0
	movdqu XMMWORD PTR [rsp+2384], xmm0
	movdqu XMMWORD PTR [rsp+2368], xmm0
	movdqu XMMWORD PTR [rsp+2352], xmm0
	movdqu XMMWORD PTR [rsp+2336], xmm0
	movdqu XMMWORD PTR [rsp+2320], xmm0
	movdqu XMMWORD PTR [rsp+2304], xmm0
	movdqu XMMWORD PTR [rsp+2288], xmm0
	movdqu XMMWORD PTR [rsp+2272], xmm0
	movdqu XMMWORD PTR [rsp+2256], xmm0
	movdqu XMMWORD PTR [rsp+2240], xmm0
	movdqu XMMWORD PTR [rsp+2224], xmm0
	movdqu XMMWORD PTR [rsp+2208], xmm0
	movdqu XMMWORD PTR [rsp+2192], xmm0
	movdqu XMMWORD PTR [rsp+2176], xmm0
	movdqu XMMWORD PTR [rsp+2160], xmm0
	movdqu XMMWORD PTR [rsp+2144], xmm0
	movdqu XMMWORD PTR [rsp+2128], xmm0
	movdqu XMMWORD PTR [rsp+2112], xmm0
	movdqu XMMWORD PTR [rsp+2096], xmm0
	movdqu XMMWORD PTR [rsp+2080], xmm0
	movdqu XMMWORD PTR [rsp+2064], xmm0
	movdqu XMMWORD PTR [rsp+2048], xmm0
	movdqu XMMWORD PTR [rsp+2032], xmm0
	movdqu XMMWORD PTR [rsp+2016], xmm0
	movdqu XMMWORD PTR [rsp+2000], xmm0
	movdqu XMMWORD PTR [rsp+1984], xmm0
	movdqu XMMWORD PTR [rsp+1968], xmm0
	movdqu XMMWORD PTR [rsp+1952], xmm0
	movdqu XMMWORD PTR [rsp+1936], xmm0
	movdqu XMMWORD PTR [rsp+1920], xmm0
	movdqu XMMWORD PTR [rsp+1904], xmm0
	movdqu XMMWORD PTR [rsp+1888], xmm0
	movdqu XMMWORD PTR [rsp+1872], xmm0
	movdqu XMMWORD PTR [rsp+1856], xmm0
	movdqu XMMWORD PTR [rsp+1840], xmm0
	movdqu XMMWORD PTR [rsp+1824], xmm0
	movdqu XMMWORD PTR [rsp+1808], xmm0
	movdqu XMMWORD PTR [rsp+1792], xmm0
	movdqu XMMWORD PTR [rsp+1776], xmm0
	movdqu XMMWORD PTR [rsp+1760], xmm0
	movdqu XMMWORD PTR [rsp+1744], xmm0
	movdqu XMMWORD PTR [rsp+1728], xmm0
	movdqu XMMWORD PTR [rsp+1712], xmm0
	movdqu XMMWORD PTR [rsp+1696], xmm0
	movdqu XMMWORD PTR [rsp+1680], xmm0
	movdqu XMMWORD PTR [rsp+1664], xmm0
	movdqu XMMWORD PTR [rsp+1648], xmm0
	movdqu XMMWORD PTR [rsp+1632], xmm0
	movdqu XMMWORD PTR [rsp+1616], xmm0
	movdqu XMMWORD PTR [rsp+1600], xmm0
	movdqu XMMWORD PTR [rsp+1584], xmm0
	movdqu XMMWORD PTR [rsp+1568], xmm0
	movdqu XMMWORD PTR [rsp+1552], xmm0
	movdqu XMMWORD PTR [rsp+1536], xmm0
	movdqu XMMWORD PTR [rsp+1520], xmm0
	movdqu XMMWORD PTR [rsp+1504], xmm0
	movdqu XMMWORD PTR [rsp+1488], xmm0
	movdqu XMMWORD PTR [rsp+1472], xmm0
	movdqu XMMWORD PTR [rsp+1456], xmm0
	movdqu XMMWORD PTR [rsp+1440], xmm0
	movdqu XMMWORD PTR [rsp+1424], xmm0
	movdqu XMMWORD PTR [rsp+1408], xmm0
	movdqu XMMWORD PTR [rsp+1392], xmm0
	movdqu XMMWORD PTR [rsp+1376], xmm0
	movdqu XMMWORD PTR [rsp+1360], xmm0
	movdqu XMMWORD PTR [rsp+1344], xmm0
	movdqu XMMWORD PTR [rsp+1328], xmm0
	movdqu XMMWORD PTR [rsp+1312], xmm0
	movdqu XMMWORD PTR [rsp+1296], xmm0
	movdqu XMMWORD PTR [rsp+1280], xmm0
	movdqu XMMWORD PTR [rsp+1264], xmm0
	movdqu XMMWORD PTR [rsp+1248], xmm0
	movdqu XMMWORD PTR [rsp+1232], xmm0
	movdqu XMMWORD PTR [rsp+1216], xmm0
	movdqu XMMWORD PTR [rsp+1200], xmm0
	movdqu XMMWORD PTR [rsp+1184], xmm0
	movdqu XMMWORD PTR [rsp+1168], xmm0
	movdqu XMMWORD PTR [rsp+1152], xmm0
	movdqu XMMWORD PTR [rsp+1136], xmm0
	movdqu XMMWORD PTR [rsp+1120], xmm0
	movdqu XMMWORD PTR [rsp+1104], xmm0
	movdqu XMMWORD PTR [rsp+1088], xmm0
	movdqu XMMWORD PTR [rsp+1072], xmm0
	movdqu XMMWORD PTR [rsp+1056], xmm0
	movdqu XMMWORD PTR [rsp+1040], xmm0
	movdqu XMMWORD PTR [rsp+1024], xmm0
	movdqu XMMWORD PTR [rsp+1008], xmm0
	movdqu XMMWORD PTR [rsp+992], xmm0
	movdqu XMMWORD PTR [rsp+976], xmm0
	movdqu XMMWORD PTR [rsp+960], xmm0
	movdqu XMMWORD PTR [rsp+944], xmm0
	movdqu XMMWORD PTR [rsp+928], xmm0
	movdqu XMMWORD PTR [rsp+912], xmm0
	movdqu XMMWORD PTR [rsp+896], xmm0
	movdqu XMMWORD PTR [rsp+880], xmm0
	movdqu XMMWORD PTR [rsp+864], xmm0
	movdqu XMMWORD PTR [rsp+848], xmm0
	movdqu XMMWORD PTR [rsp+832], xmm0
	movdqu XMMWORD PTR [rsp+816], xmm0
	movdqu XMMWORD PTR [rsp+800], xmm0
	movdqu XMMWORD PTR [rsp+784], xmm0
	movdqu XMMWORD PTR [rsp+768], xmm0
	movdqu XMMWORD PTR [rsp+752], xmm0
	movdqu XMMWORD PTR [rsp+736], xmm0
	movdqu XMMWORD PTR [rsp+720], xmm0
	movdqu XMMWORD PTR [rsp+704], xmm0
	movdqu XMMWORD PTR [rsp+688], xmm0
	movdqu XMMWORD PTR [rsp+672], xmm0
	movdqu XMMWORD PTR [rsp+656], xmm0
	movdqu XMMWORD PTR [rsp+640], xmm0
	movdqu XMMWORD PTR [rsp+624], xmm0
	movdqu XMMWORD PTR [rsp+608], xmm0
	movdqu XMMWORD PTR [rsp+592], xmm0
	movdqu XMMWORD PTR [rsp+576], xmm0
	movdqu XMMWORD PTR [rsp+560], xmm0
	movdqu XMMWORD PTR [rsp+544], xmm0
	movdqu XMMWORD PTR [rsp+528], xmm0
	movdqu XMMWORD PTR [rsp+512], xmm0
	movdqu XMMWORD PTR [rsp+496], xmm0
	movdqu XMMWORD PTR [rsp+480], xmm0
	movdqu XMMWORD PTR [rsp+464], xmm0
	movdqu XMMWORD PTR [rsp+448], xmm0
	movdqu XMMWORD PTR [rsp+432], xmm0
	movdqu XMMWORD PTR [rsp+416], xmm0
	movdqu XMMWORD PTR [rsp+400], xmm0
	movdqu XMMWORD PTR [rsp+384], xmm0
	movdqu XMMWORD PTR [rsp+368], xmm0
	movdqu XMMWORD PTR [rsp+352], xmm0
	movdqu XMMWORD PTR [rsp+336], xmm0
	movdqu XMMWORD PTR [rsp+320], xmm0
	movdqu XMMWORD PTR [rsp+304], xmm0
	movdqu XMMWORD PTR [rsp+288], xmm0
	movdqu XMMWORD PTR [rsp+272], xmm0
	movdqu XMMWORD PTR [rsp+256], xmm0
	movdqu XMMWORD PTR [rsp+240], xmm0
	movdqu XMMWORD PTR [rsp+224], xmm0
	movdqu XMMWORD PTR [rsp+208], xmm0
	movdqu XMMWORD PTR [rsp+192], xmm0
	movdqu XMMWORD PTR [rsp+176], xmm0
	movdqu XMMWORD PTR [rsp+160], xmm0
	movdqu XMMWORD PTR [rsp+144], xmm0
	movdqu XMMWORD PTR [rsp+128], xmm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+3984]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_avx2_crt_ifma512:
	lea rsp, [rsp-200]
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_ifma512}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch_avx2}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch_avx2}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch_avx2}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch_avx2}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	lea rsp, [rsp+200]
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-3984]
	vmovdqu YMMWORD PTR [rsp+3952], ymm0
	vmovdqu YMMWORD PTR [rsp+3920], ymm0
	vmovdqu YMMWORD PTR [rsp+3888], ymm0
	vmovdqu YMMWORD PTR [rsp+3856], ymm0
	vmovdqu YMMWORD PTR [rsp+3824], ymm0
	vmovdqu YMMWORD PTR [rsp+3792], ymm0
	vmovdqu YMMWORD PTR [rsp+3760], ymm0
	vmovdqu YMMWORD PTR [rsp+3728], ymm0
	vmovdqu YMMWORD PTR [rsp+3696], ymm0
	vmovdqu YMMWORD PTR [rsp+3664], ymm0
	vmovdqu YMMWORD PTR [rsp+3632], ymm0
	vmovdqu YMMWORD PTR [rsp+3600], ymm0
	vmovdqu YMMWORD PTR [rsp+3568], ymm0
	vmovdqu YMMWORD PTR [rsp+3536], ymm0
	vmovdqu YMMWORD PTR [rsp+3504], ymm0
	vmovdqu YMMWORD PTR [rsp+3472], ymm0
	vmovdqu YMMWORD PTR [rsp+3440], ymm0
	vmovdqu YMMWORD PTR [rsp+3408], ymm0
	vmovdqu YMMWORD PTR [rsp+3376], ymm0
	vmovdqu YMMWORD PTR [rsp+3344], ymm0
	vmovdqu YMMWORD PTR [rsp+3312], ymm0
	vmovdqu YMMWORD PTR [rsp+3280], ymm0
	vmovdqu YMMWORD PTR [rsp+3248], ymm0
	vmovdqu YMMWORD PTR [rsp+3216], ymm0
	vmovdqu YMMWORD PTR [rsp+3184], ymm0
	vmovdqu YMMWORD PTR [rsp+3152], ymm0
	vmovdqu YMMWORD PTR [rsp+3120], ymm0
	vmovdqu YMMWORD PTR [rsp+3088], ymm0
	vmovdqu YMMWORD PTR [rsp+3056], ymm0
	vmovdqu YMMWORD PTR [rsp+3024], ymm0
	vmovdqu YMMWORD PTR [rsp+2992], ymm0
	vmovdqu YMMWORD PTR [rsp+2960], ymm0
	vmovdqu YMMWORD PTR [rsp+2928], ymm0
	vmovdqu YMMWORD PTR [rsp+2896], ymm0
	vmovdqu YMMWORD PTR [rsp+2864], ymm0
	vmovdqu YMMWORD PTR [rsp+2832], ymm0
	vmovdqu YMMWORD PTR [rsp+2800], ymm0
	vmovdqu YMMWORD PTR [rsp+2768], ymm0
	vmovdqu YMMWORD PTR [rsp+2736], ymm0
	vmovdqu YMMWORD PTR [rsp+2704], ymm0
	vmovdqu YMMWORD PTR [rsp+2672], ymm0
	vmovdqu YMMWORD PTR [rsp+2640], ymm0
	vmovdqu YMMWORD PTR [rsp+2608], ymm0
	vmovdqu YMMWORD PTR [rsp+2576], ymm0
	vmovdqu YMMWORD PTR [rsp+2544], ymm0
	vmovdqu YMMWORD PTR [rsp+2512], ymm0
	vmovdqu YMMWORD PTR [rsp+2480], ymm0
	vmovdqu YMMWORD PTR [rsp+2448], ymm0
	vmovdqu YMMWORD PTR [rsp+2416], ymm0
	vmovdqu YMMWORD PTR [rsp+2384], ymm0
	vmovdqu YMMWORD PTR [rsp+2352], ymm0
	vmovdqu YMMWORD PTR [rsp+2320], ymm0
	vmovdqu YMMWORD PTR [rsp+2288], ymm0
	vmovdqu YMMWORD PTR [rsp+2256], ymm0
	vmovdqu YMMWORD PTR [rsp+2224], ymm0
	vmovdqu YMMWORD PTR [rsp+2192], ymm0
	vmovdqu YMMWORD PTR [rsp+2160], ymm0
	vmovdqu YMMWORD PTR [rsp+2128], ymm0
	vmovdqu YMMWORD PTR [rsp+2096], ymm0
	vmovdqu YMMWORD PTR [rsp+2064], ymm0
	vmovdqu YMMWORD PTR [rsp+2032], ymm0
	vmovdqu YMMWORD PTR [rsp+2000], ymm0
	vmovdqu YMMWORD PTR [rsp+1968], ymm0
	vmovdqu YMMWORD PTR [rsp+1936], ymm0
	vmovdqu YMMWORD PTR [rsp+1904], ymm0
	vmovdqu YMMWORD PTR [rsp+1872], ymm0
	vmovdqu YMMWORD PTR [rsp+1840], ymm0
	vmovdqu YMMWORD PTR [rsp+1808], ymm0
	vmovdqu YMMWORD PTR [rsp+1776], ymm0
	vmovdqu YMMWORD PTR [rsp+1744], ymm0
	vmovdqu YMMWORD PTR [rsp+1712], ymm0
	vmovdqu YMMWORD PTR [rsp+1680], ymm0
	vmovdqu YMMWORD PTR [rsp+1648], ymm0
	vmovdqu YMMWORD PTR [rsp+1616], ymm0
	vmovdqu YMMWORD PTR [rsp+1584], ymm0
	vmovdqu YMMWORD PTR [rsp+1552], ymm0
	vmovdqu YMMWORD PTR [rsp+1520], ymm0
	vmovdqu YMMWORD PTR [rsp+1488], ymm0
	vmovdqu YMMWORD PTR [rsp+1456], ymm0
	vmovdqu YMMWORD PTR [rsp+1424], ymm0
	vmovdqu YMMWORD PTR [rsp+1392], ymm0
	vmovdqu YMMWORD PTR [rsp+1360], ymm0
	vmovdqu YMMWORD PTR [rsp+1328], ymm0
	vmovdqu YMMWORD PTR [rsp+1296], ymm0
	vmovdqu YMMWORD PTR [rsp+1264], ymm0
	vmovdqu YMMWORD PTR [rsp+1232], ymm0
	vmovdqu YMMWORD PTR [rsp+1200], ymm0
	vmovdqu YMMWORD PTR [rsp+1168], ymm0
	vmovdqu YMMWORD PTR [rsp+1136], ymm0
	vmovdqu YMMWORD PTR [rsp+1104], ymm0
	vmovdqu YMMWORD PTR [rsp+1072], ymm0
	vmovdqu YMMWORD PTR [rsp+1040], ymm0
	vmovdqu YMMWORD PTR [rsp+1008], ymm0
	vmovdqu YMMWORD PTR [rsp+976], ymm0
	vmovdqu YMMWORD PTR [rsp+944], ymm0
	vmovdqu YMMWORD PTR [rsp+912], ymm0
	vmovdqu YMMWORD PTR [rsp+880], ymm0
	vmovdqu YMMWORD PTR [rsp+848], ymm0
	vmovdqu YMMWORD PTR [rsp+816], ymm0
	vmovdqu YMMWORD PTR [rsp+784], ymm0
	vmovdqu YMMWORD PTR [rsp+752], ymm0
	vmovdqu YMMWORD PTR [rsp+720], ymm0
	vmovdqu YMMWORD PTR [rsp+688], ymm0
	vmovdqu YMMWORD PTR [rsp+656], ymm0
	vmovdqu YMMWORD PTR [rsp+624], ymm0
	vmovdqu YMMWORD PTR [rsp+592], ymm0
	vmovdqu YMMWORD PTR [rsp+560], ymm0
	vmovdqu YMMWORD PTR [rsp+528], ymm0
	vmovdqu YMMWORD PTR [rsp+496], ymm0
	vmovdqu YMMWORD PTR [rsp+464], ymm0
	vmovdqu YMMWORD PTR [rsp+432], ymm0
	vmovdqu YMMWORD PTR [rsp+400], ymm0
	vmovdqu YMMWORD PTR [rsp+368], ymm0
	vmovdqu YMMWORD PTR [rsp+336], ymm0
	vmovdqu YMMWORD PTR [rsp+304], ymm0
	vmovdqu YMMWORD PTR [rsp+272], ymm0
	vmovdqu YMMWORD PTR [rsp+240], ymm0
	vmovdqu YMMWORD PTR [rsp+208], ymm0
	vmovdqu YMMWORD PTR [rsp+176], ymm0
	vmovdqu YMMWORD PTR [rsp+144], ymm0
	vmovdqu YMMWORD PTR [rsp+112], ymm0
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+3984]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_avx2_crt_ifma:
	lea rsp, [rsp-200]
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_ifma}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch_avx2}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch_avx2}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch_avx2}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch_avx2}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	lea rsp, [rsp+200]
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-3984]
	vmovdqu YMMWORD PTR [rsp+3952], ymm0
	vmovdqu YMMWORD PTR [rsp+3920], ymm0
	vmovdqu YMMWORD PTR [rsp+3888], ymm0
	vmovdqu YMMWORD PTR [rsp+3856], ymm0
	vmovdqu YMMWORD PTR [rsp+3824], ymm0
	vmovdqu YMMWORD PTR [rsp+3792], ymm0
	vmovdqu YMMWORD PTR [rsp+3760], ymm0
	vmovdqu YMMWORD PTR [rsp+3728], ymm0
	vmovdqu YMMWORD PTR [rsp+3696], ymm0
	vmovdqu YMMWORD PTR [rsp+3664], ymm0
	vmovdqu YMMWORD PTR [rsp+3632], ymm0
	vmovdqu YMMWORD PTR [rsp+3600], ymm0
	vmovdqu YMMWORD PTR [rsp+3568], ymm0
	vmovdqu YMMWORD PTR [rsp+3536], ymm0
	vmovdqu YMMWORD PTR [rsp+3504], ymm0
	vmovdqu YMMWORD PTR [rsp+3472], ymm0
	vmovdqu YMMWORD PTR [rsp+3440], ymm0
	vmovdqu YMMWORD PTR [rsp+3408], ymm0
	vmovdqu YMMWORD PTR [rsp+3376], ymm0
	vmovdqu YMMWORD PTR [rsp+3344], ymm0
	vmovdqu YMMWORD PTR [rsp+3312], ymm0
	vmovdqu YMMWORD PTR [rsp+3280], ymm0
	vmovdqu YMMWORD PTR [rsp+3248], ymm0
	vmovdqu YMMWORD PTR [rsp+3216], ymm0
	vmovdqu YMMWORD PTR [rsp+3184], ymm0
	vmovdqu YMMWORD PTR [rsp+3152], ymm0
	vmovdqu YMMWORD PTR [rsp+3120], ymm0
	vmovdqu YMMWORD PTR [rsp+3088], ymm0
	vmovdqu YMMWORD PTR [rsp+3056], ymm0
	vmovdqu YMMWORD PTR [rsp+3024], ymm0
	vmovdqu YMMWORD PTR [rsp+2992], ymm0
	vmovdqu YMMWORD PTR [rsp+2960], ymm0
	vmovdqu YMMWORD PTR [rsp+2928], ymm0
	vmovdqu YMMWORD PTR [rsp+2896], ymm0
	vmovdqu YMMWORD PTR [rsp+2864], ymm0
	vmovdqu YMMWORD PTR [rsp+2832], ymm0
	vmovdqu YMMWORD PTR [rsp+2800], ymm0
	vmovdqu YMMWORD PTR [rsp+2768], ymm0
	vmovdqu YMMWORD PTR [rsp+2736], ymm0
	vmovdqu YMMWORD PTR [rsp+2704], ymm0
	vmovdqu YMMWORD PTR [rsp+2672], ymm0
	vmovdqu YMMWORD PTR [rsp+2640], ymm0
	vmovdqu YMMWORD PTR [rsp+2608], ymm0
	vmovdqu YMMWORD PTR [rsp+2576], ymm0
	vmovdqu YMMWORD PTR [rsp+2544], ymm0
	vmovdqu YMMWORD PTR [rsp+2512], ymm0
	vmovdqu YMMWORD PTR [rsp+2480], ymm0
	vmovdqu YMMWORD PTR [rsp+2448], ymm0
	vmovdqu YMMWORD PTR [rsp+2416], ymm0
	vmovdqu YMMWORD PTR [rsp+2384], ymm0
	vmovdqu YMMWORD PTR [rsp+2352], ymm0
	vmovdqu YMMWORD PTR [rsp+2320], ymm0
	vmovdqu YMMWORD PTR [rsp+2288], ymm0
	vmovdqu YMMWORD PTR [rsp+2256], ymm0
	vmovdqu YMMWORD PTR [rsp+2224], ymm0
	vmovdqu YMMWORD PTR [rsp+2192], ymm0
	vmovdqu YMMWORD PTR [rsp+2160], ymm0
	vmovdqu YMMWORD PTR [rsp+2128], ymm0
	vmovdqu YMMWORD PTR [rsp+2096], ymm0
	vmovdqu YMMWORD PTR [rsp+2064], ymm0
	vmovdqu YMMWORD PTR [rsp+2032], ymm0
	vmovdqu YMMWORD PTR [rsp+2000], ymm0
	vmovdqu YMMWORD PTR [rsp+1968], ymm0
	vmovdqu YMMWORD PTR [rsp+1936], ymm0
	vmovdqu YMMWORD PTR [rsp+1904], ymm0
	vmovdqu YMMWORD PTR [rsp+1872], ymm0
	vmovdqu YMMWORD PTR [rsp+1840], ymm0
	vmovdqu YMMWORD PTR [rsp+1808], ymm0
	vmovdqu YMMWORD PTR [rsp+1776], ymm0
	vmovdqu YMMWORD PTR [rsp+1744], ymm0
	vmovdqu YMMWORD PTR [rsp+1712], ymm0
	vmovdqu YMMWORD PTR [rsp+1680], ymm0
	vmovdqu YMMWORD PTR [rsp+1648], ymm0
	vmovdqu YMMWORD PTR [rsp+1616], ymm0
	vmovdqu YMMWORD PTR [rsp+1584], ymm0
	vmovdqu YMMWORD PTR [rsp+1552], ymm0
	vmovdqu YMMWORD PTR [rsp+1520], ymm0
	vmovdqu YMMWORD PTR [rsp+1488], ymm0
	vmovdqu YMMWORD PTR [rsp+1456], ymm0
	vmovdqu YMMWORD PTR [rsp+1424], ymm0
	vmovdqu YMMWORD PTR [rsp+1392], ymm0
	vmovdqu YMMWORD PTR [rsp+1360], ymm0
	vmovdqu YMMWORD PTR [rsp+1328], ymm0
	vmovdqu YMMWORD PTR [rsp+1296], ymm0
	vmovdqu YMMWORD PTR [rsp+1264], ymm0
	vmovdqu YMMWORD PTR [rsp+1232], ymm0
	vmovdqu YMMWORD PTR [rsp+1200], ymm0
	vmovdqu YMMWORD PTR [rsp+1168], ymm0
	vmovdqu YMMWORD PTR [rsp+1136], ymm0
	vmovdqu YMMWORD PTR [rsp+1104], ymm0
	vmovdqu YMMWORD PTR [rsp+1072], ymm0
	vmovdqu YMMWORD PTR [rsp+1040], ymm0
	vmovdqu YMMWORD PTR [rsp+1008], ymm0
	vmovdqu YMMWORD PTR [rsp+976], ymm0
	vmovdqu YMMWORD PTR [rsp+944], ymm0
	vmovdqu YMMWORD PTR [rsp+912], ymm0
	vmovdqu YMMWORD PTR [rsp+880], ymm0
	vmovdqu YMMWORD PTR [rsp+848], ymm0
	vmovdqu YMMWORD PTR [rsp+816], ymm0
	vmovdqu YMMWORD PTR [rsp+784], ymm0
	vmovdqu YMMWORD PTR [rsp+752], ymm0
	vmovdqu YMMWORD PTR [rsp+720], ymm0
	vmovdqu YMMWORD PTR [rsp+688], ymm0
	vmovdqu YMMWORD PTR [rsp+656], ymm0
	vmovdqu YMMWORD PTR [rsp+624], ymm0
	vmovdqu YMMWORD PTR [rsp+592], ymm0
	vmovdqu YMMWORD PTR [rsp+560], ymm0
	vmovdqu YMMWORD PTR [rsp+528], ymm0
	vmovdqu YMMWORD PTR [rsp+496], ymm0
	vmovdqu YMMWORD PTR [rsp+464], ymm0
	vmovdqu YMMWORD PTR [rsp+432], ymm0
	vmovdqu YMMWORD PTR [rsp+400], ymm0
	vmovdqu YMMWORD PTR [rsp+368], ymm0
	vmovdqu YMMWORD PTR [rsp+336], ymm0
	vmovdqu YMMWORD PTR [rsp+304], ymm0
	vmovdqu YMMWORD PTR [rsp+272], ymm0
	vmovdqu YMMWORD PTR [rsp+240], ymm0
	vmovdqu YMMWORD PTR [rsp+208], ymm0
	vmovdqu YMMWORD PTR [rsp+176], ymm0
	vmovdqu YMMWORD PTR [rsp+144], ymm0
	vmovdqu YMMWORD PTR [rsp+112], ymm0
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+3984]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_avx2_crt_adx:
	lea rsp, [rsp-200]
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_adx}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch_avx2}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch_avx2}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch_avx2}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch_avx2}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	lea rsp, [rsp+200]
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-3984]
	vmovdqu YMMWORD PTR [rsp+3952], ymm0
	vmovdqu YMMWORD PTR [rsp+3920], ymm0
	vmovdqu YMMWORD PTR [rsp+3888], ymm0
	vmovdqu YMMWORD PTR [rsp+3856], ymm0
	vmovdqu YMMWORD PTR [rsp+3824], ymm0
	vmovdqu YMMWORD PTR [rsp+3792], ymm0
	vmovdqu YMMWORD PTR [rsp+3760], ymm0
	vmovdqu YMMWORD PTR [rsp+3728], ymm0
	vmovdqu YMMWORD PTR [rsp+3696], ymm0
	vmovdqu YMMWORD PTR [rsp+3664], ymm0
	vmovdqu YMMWORD PTR [rsp+3632], ymm0
	vmovdqu YMMWORD PTR [rsp+3600], ymm0
	vmovdqu YMMWORD PTR [rsp+3568], ymm0
	vmovdqu YMMWORD PTR [rsp+3536], ymm0
	vmovdqu YMMWORD PTR [rsp+3504], ymm0
	vmovdqu YMMWORD PTR [rsp+3472], ymm0
	vmovdqu YMMWORD PTR [rsp+3440], ymm0
	vmovdqu YMMWORD PTR [rsp+3408], ymm0
	vmovdqu YMMWORD PTR [rsp+3376], ymm0
	vmovdqu YMMWORD PTR [rsp+3344], ymm0
	vmovdqu YMMWORD PTR [rsp+3312], ymm0
	vmovdqu YMMWORD PTR [rsp+3280], ymm0
	vmovdqu YMMWORD PTR [rsp+3248], ymm0
	vmovdqu YMMWORD PTR [rsp+3216], ymm0
	vmovdqu YMMWORD PTR [rsp+3184], ymm0
	vmovdqu YMMWORD PTR [rsp+3152], ymm0
	vmovdqu YMMWORD PTR [rsp+3120], ymm0
	vmovdqu YMMWORD PTR [rsp+3088], ymm0
	vmovdqu YMMWORD PTR [rsp+3056], ymm0
	vmovdqu YMMWORD PTR [rsp+3024], ymm0
	vmovdqu YMMWORD PTR [rsp+2992], ymm0
	vmovdqu YMMWORD PTR [rsp+2960], ymm0
	vmovdqu YMMWORD PTR [rsp+2928], ymm0
	vmovdqu YMMWORD PTR [rsp+2896], ymm0
	vmovdqu YMMWORD PTR [rsp+2864], ymm0
	vmovdqu YMMWORD PTR [rsp+2832], ymm0
	vmovdqu YMMWORD PTR [rsp+2800], ymm0
	vmovdqu YMMWORD PTR [rsp+2768], ymm0
	vmovdqu YMMWORD PTR [rsp+2736], ymm0
	vmovdqu YMMWORD PTR [rsp+2704], ymm0
	vmovdqu YMMWORD PTR [rsp+2672], ymm0
	vmovdqu YMMWORD PTR [rsp+2640], ymm0
	vmovdqu YMMWORD PTR [rsp+2608], ymm0
	vmovdqu YMMWORD PTR [rsp+2576], ymm0
	vmovdqu YMMWORD PTR [rsp+2544], ymm0
	vmovdqu YMMWORD PTR [rsp+2512], ymm0
	vmovdqu YMMWORD PTR [rsp+2480], ymm0
	vmovdqu YMMWORD PTR [rsp+2448], ymm0
	vmovdqu YMMWORD PTR [rsp+2416], ymm0
	vmovdqu YMMWORD PTR [rsp+2384], ymm0
	vmovdqu YMMWORD PTR [rsp+2352], ymm0
	vmovdqu YMMWORD PTR [rsp+2320], ymm0
	vmovdqu YMMWORD PTR [rsp+2288], ymm0
	vmovdqu YMMWORD PTR [rsp+2256], ymm0
	vmovdqu YMMWORD PTR [rsp+2224], ymm0
	vmovdqu YMMWORD PTR [rsp+2192], ymm0
	vmovdqu YMMWORD PTR [rsp+2160], ymm0
	vmovdqu YMMWORD PTR [rsp+2128], ymm0
	vmovdqu YMMWORD PTR [rsp+2096], ymm0
	vmovdqu YMMWORD PTR [rsp+2064], ymm0
	vmovdqu YMMWORD PTR [rsp+2032], ymm0
	vmovdqu YMMWORD PTR [rsp+2000], ymm0
	vmovdqu YMMWORD PTR [rsp+1968], ymm0
	vmovdqu YMMWORD PTR [rsp+1936], ymm0
	vmovdqu YMMWORD PTR [rsp+1904], ymm0
	vmovdqu YMMWORD PTR [rsp+1872], ymm0
	vmovdqu YMMWORD PTR [rsp+1840], ymm0
	vmovdqu YMMWORD PTR [rsp+1808], ymm0
	vmovdqu YMMWORD PTR [rsp+1776], ymm0
	vmovdqu YMMWORD PTR [rsp+1744], ymm0
	vmovdqu YMMWORD PTR [rsp+1712], ymm0
	vmovdqu YMMWORD PTR [rsp+1680], ymm0
	vmovdqu YMMWORD PTR [rsp+1648], ymm0
	vmovdqu YMMWORD PTR [rsp+1616], ymm0
	vmovdqu YMMWORD PTR [rsp+1584], ymm0
	vmovdqu YMMWORD PTR [rsp+1552], ymm0
	vmovdqu YMMWORD PTR [rsp+1520], ymm0
	vmovdqu YMMWORD PTR [rsp+1488], ymm0
	vmovdqu YMMWORD PTR [rsp+1456], ymm0
	vmovdqu YMMWORD PTR [rsp+1424], ymm0
	vmovdqu YMMWORD PTR [rsp+1392], ymm0
	vmovdqu YMMWORD PTR [rsp+1360], ymm0
	vmovdqu YMMWORD PTR [rsp+1328], ymm0
	vmovdqu YMMWORD PTR [rsp+1296], ymm0
	vmovdqu YMMWORD PTR [rsp+1264], ymm0
	vmovdqu YMMWORD PTR [rsp+1232], ymm0
	vmovdqu YMMWORD PTR [rsp+1200], ymm0
	vmovdqu YMMWORD PTR [rsp+1168], ymm0
	vmovdqu YMMWORD PTR [rsp+1136], ymm0
	vmovdqu YMMWORD PTR [rsp+1104], ymm0
	vmovdqu YMMWORD PTR [rsp+1072], ymm0
	vmovdqu YMMWORD PTR [rsp+1040], ymm0
	vmovdqu YMMWORD PTR [rsp+1008], ymm0
	vmovdqu YMMWORD PTR [rsp+976], ymm0
	vmovdqu YMMWORD PTR [rsp+944], ymm0
	vmovdqu YMMWORD PTR [rsp+912], ymm0
	vmovdqu YMMWORD PTR [rsp+880], ymm0
	vmovdqu YMMWORD PTR [rsp+848], ymm0
	vmovdqu YMMWORD PTR [rsp+816], ymm0
	vmovdqu YMMWORD PTR [rsp+784], ymm0
	vmovdqu YMMWORD PTR [rsp+752], ymm0
	vmovdqu YMMWORD PTR [rsp+720], ymm0
	vmovdqu YMMWORD PTR [rsp+688], ymm0
	vmovdqu YMMWORD PTR [rsp+656], ymm0
	vmovdqu YMMWORD PTR [rsp+624], ymm0
	vmovdqu YMMWORD PTR [rsp+592], ymm0
	vmovdqu YMMWORD PTR [rsp+560], ymm0
	vmovdqu YMMWORD PTR [rsp+528], ymm0
	vmovdqu YMMWORD PTR [rsp+496], ymm0
	vmovdqu YMMWORD PTR [rsp+464], ymm0
	vmovdqu YMMWORD PTR [rsp+432], ymm0
	vmovdqu YMMWORD PTR [rsp+400], ymm0
	vmovdqu YMMWORD PTR [rsp+368], ymm0
	vmovdqu YMMWORD PTR [rsp+336], ymm0
	vmovdqu YMMWORD PTR [rsp+304], ymm0
	vmovdqu YMMWORD PTR [rsp+272], ymm0
	vmovdqu YMMWORD PTR [rsp+240], ymm0
	vmovdqu YMMWORD PTR [rsp+208], ymm0
	vmovdqu YMMWORD PTR [rsp+176], ymm0
	vmovdqu YMMWORD PTR [rsp+144], ymm0
	vmovdqu YMMWORD PTR [rsp+112], ymm0
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+3984]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_avx2:
	lea rsp, [rsp-200]
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch_avx2}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch_avx2}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch_avx2}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch_avx2}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	lea rsp, [rsp+200]
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-3984]
	vmovdqu YMMWORD PTR [rsp+3952], ymm0
	vmovdqu YMMWORD PTR [rsp+3920], ymm0
	vmovdqu YMMWORD PTR [rsp+3888], ymm0
	vmovdqu YMMWORD PTR [rsp+3856], ymm0
	vmovdqu YMMWORD PTR [rsp+3824], ymm0
	vmovdqu YMMWORD PTR [rsp+3792], ymm0
	vmovdqu YMMWORD PTR [rsp+3760], ymm0
	vmovdqu YMMWORD PTR [rsp+3728], ymm0
	vmovdqu YMMWORD PTR [rsp+3696], ymm0
	vmovdqu YMMWORD PTR [rsp+3664], ymm0
	vmovdqu YMMWORD PTR [rsp+3632], ymm0
	vmovdqu YMMWORD PTR [rsp+3600], ymm0
	vmovdqu YMMWORD PTR [rsp+3568], ymm0
	vmovdqu YMMWORD PTR [rsp+3536], ymm0
	vmovdqu YMMWORD PTR [rsp+3504], ymm0
	vmovdqu YMMWORD PTR [rsp+3472], ymm0
	vmovdqu YMMWORD PTR [rsp+3440], ymm0
	vmovdqu YMMWORD PTR [rsp+3408], ymm0
	vmovdqu YMMWORD PTR [rsp+3376], ymm0
	vmovdqu YMMWORD PTR [rsp+3344], ymm0
	vmovdqu YMMWORD PTR [rsp+3312], ymm0
	vmovdqu YMMWORD PTR [rsp+3280], ymm0
	vmovdqu YMMWORD PTR [rsp+3248], ymm0
	vmovdqu YMMWORD PTR [rsp+3216], ymm0
	vmovdqu YMMWORD PTR [rsp+3184], ymm0
	vmovdqu YMMWORD PTR [rsp+3152], ymm0
	vmovdqu YMMWORD PTR [rsp+3120], ymm0
	vmovdqu YMMWORD PTR [rsp+3088], ymm0
	vmovdqu YMMWORD PTR [rsp+3056], ymm0
	vmovdqu YMMWORD PTR [rsp+3024], ymm0
	vmovdqu YMMWORD PTR [rsp+2992], ymm0
	vmovdqu YMMWORD PTR [rsp+2960], ymm0
	vmovdqu YMMWORD PTR [rsp+2928], ymm0
	vmovdqu YMMWORD PTR [rsp+2896], ymm0
	vmovdqu YMMWORD PTR [rsp+2864], ymm0
	vmovdqu YMMWORD PTR [rsp+2832], ymm0
	vmovdqu YMMWORD PTR [rsp+2800], ymm0
	vmovdqu YMMWORD PTR [rsp+2768], ymm0
	vmovdqu YMMWORD PTR [rsp+2736], ymm0
	vmovdqu YMMWORD PTR [rsp+2704], ymm0
	vmovdqu YMMWORD PTR [rsp+2672], ymm0
	vmovdqu YMMWORD PTR [rsp+2640], ymm0
	vmovdqu YMMWORD PTR [rsp+2608], ymm0
	vmovdqu YMMWORD PTR [rsp+2576], ymm0
	vmovdqu YMMWORD PTR [rsp+2544], ymm0
	vmovdqu YMMWORD PTR [rsp+2512], ymm0
	vmovdqu YMMWORD PTR [rsp+2480], ymm0
	vmovdqu YMMWORD PTR [rsp+2448], ymm0
	vmovdqu YMMWORD PTR [rsp+2416], ymm0
	vmovdqu YMMWORD PTR [rsp+2384], ymm0
	vmovdqu YMMWORD PTR [rsp+2352], ymm0
	vmovdqu YMMWORD PTR [rsp+2320], ymm0
	vmovdqu YMMWORD PTR [rsp+2288], ymm0
	vmovdqu YMMWORD PTR [rsp+2256], ymm0
	vmovdqu YMMWORD PTR [rsp+2224], ymm0
	vmovdqu YMMWORD PTR [rsp+2192], ymm0
	vmovdqu YMMWORD PTR [rsp+2160], ymm0
	vmovdqu YMMWORD PTR [rsp+2128], ymm0
	vmovdqu YMMWORD PTR [rsp+2096], ymm0
	vmovdqu YMMWORD PTR [rsp+2064], ymm0
	vmovdqu YMMWORD PTR [rsp+2032], ymm0
	vmovdqu YMMWORD PTR [rsp+2000], ymm0
	vmovdqu YMMWORD PTR [rsp+1968], ymm0
	vmovdqu YMMWORD PTR [rsp+1936], ymm0
	vmovdqu YMMWORD PTR [rsp+1904], ymm0
	vmovdqu YMMWORD PTR [rsp+1872], ymm0
	vmovdqu YMMWORD PTR [rsp+1840], ymm0
	vmovdqu YMMWORD PTR [rsp+1808], ymm0
	vmovdqu YMMWORD PTR [rsp+1776], ymm0
	vmovdqu YMMWORD PTR [rsp+1744], ymm0
	vmovdqu YMMWORD PTR [rsp+1712], ymm0
	vmovdqu YMMWORD PTR [rsp+1680], ymm0
	vmovdqu YMMWORD PTR [rsp+1648], ymm0
	vmovdqu YMMWORD PTR [rsp+1616], ymm0
	vmovdqu YMMWORD PTR [rsp+1584], ymm0
	vmovdqu YMMWORD PTR [rsp+1552], ymm0
	vmovdqu YMMWORD PTR [rsp+1520], ymm0
	vmovdqu YMMWORD PTR [rsp+1488], ymm0
	vmovdqu YMMWORD PTR [rsp+1456], ymm0
	vmovdqu YMMWORD PTR [rsp+1424], ymm0
	vmovdqu YMMWORD PTR [rsp+1392], ymm0
	vmovdqu YMMWORD PTR [rsp+1360], ymm0
	vmovdqu YMMWORD PTR [rsp+1328], ymm0
	vmovdqu YMMWORD PTR [rsp+1296], ymm0
	vmovdqu YMMWORD PTR [rsp+1264], ymm0
	vmovdqu YMMWORD PTR [rsp+1232], ymm0
	vmovdqu YMMWORD PTR [rsp+1200], ymm0
	vmovdqu YMMWORD PTR [rsp+1168], ymm0
	vmovdqu YMMWORD PTR [rsp+1136], ymm0
	vmovdqu YMMWORD PTR [rsp+1104], ymm0
	vmovdqu YMMWORD PTR [rsp+1072], ymm0
	vmovdqu YMMWORD PTR [rsp+1040], ymm0
	vmovdqu YMMWORD PTR [rsp+1008], ymm0
	vmovdqu YMMWORD PTR [rsp+976], ymm0
	vmovdqu YMMWORD PTR [rsp+944], ymm0
	vmovdqu YMMWORD PTR [rsp+912], ymm0
	vmovdqu YMMWORD PTR [rsp+880], ymm0
	vmovdqu YMMWORD PTR [rsp+848], ymm0
	vmovdqu YMMWORD PTR [rsp+816], ymm0
	vmovdqu YMMWORD PTR [rsp+784], ymm0
	vmovdqu YMMWORD PTR [rsp+752], ymm0
	vmovdqu YMMWORD PTR [rsp+720], ymm0
	vmovdqu YMMWORD PTR [rsp+688], ymm0
	vmovdqu YMMWORD PTR [rsp+656], ymm0
	vmovdqu YMMWORD PTR [rsp+624], ymm0
	vmovdqu YMMWORD PTR [rsp+592], ymm0
	vmovdqu YMMWORD PTR [rsp+560], ymm0
	vmovdqu YMMWORD PTR [rsp+528], ymm0
	vmovdqu YMMWORD PTR [rsp+496], ymm0
	vmovdqu YMMWORD PTR [rsp+464], ymm0
	vmovdqu YMMWORD PTR [rsp+432], ymm0
	vmovdqu YMMWORD PTR [rsp+400], ymm0
	vmovdqu YMMWORD PTR [rsp+368], ymm0
	vmovdqu YMMWORD PTR [rsp+336], ymm0
	vmovdqu YMMWORD PTR [rsp+304], ymm0
	vmovdqu YMMWORD PTR [rsp+272], ymm0
	vmovdqu YMMWORD PTR [rsp+240], ymm0
	vmovdqu YMMWORD PTR [rsp+208], ymm0
	vmovdqu YMMWORD PTR [rsp+176], ymm0
	vmovdqu YMMWORD PTR [rsp+144], ymm0
	vmovdqu YMMWORD PTR [rsp+112], ymm0
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+3984]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_crt_ifma512:
	lea rsp, [rsp-200]
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_ifma512}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	lea rsp, [rsp+200]
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-3984]
	vmovdqu YMMWORD PTR [rsp+3952], ymm0
	vmovdqu YMMWORD PTR [rsp+3920], ymm0
	vmovdqu YMMWORD PTR [rsp+3888], ymm0
	vmovdqu YMMWORD PTR [rsp+3856], ymm0
	vmovdqu YMMWORD PTR [rsp+3824], ymm0
	vmovdqu YMMWORD PTR [rsp+3792], ymm0
	vmovdqu YMMWORD PTR [rsp+3760], ymm0
	vmovdqu YMMWORD PTR [rsp+3728], ymm0
	vmovdqu YMMWORD PTR [rsp+3696], ymm0
	vmovdqu YMMWORD PTR [rsp+3664], ymm0
	vmovdqu YMMWORD PTR [rsp+3632], ymm0
	vmovdqu YMMWORD PTR [rsp+3600], ymm0
	vmovdqu YMMWORD PTR [rsp+3568], ymm0
	vmovdqu YMMWORD PTR [rsp+3536], ymm0
	vmovdqu YMMWORD PTR [rsp+3504], ymm0
	vmovdqu YMMWORD PTR [rsp+3472], ymm0
	vmovdqu YMMWORD PTR [rsp+3440], ymm0
	vmovdqu YMMWORD PTR [rsp+3408], ymm0
	vmovdqu YMMWORD PTR [rsp+3376], ymm0
	vmovdqu YMMWORD PTR [rsp+3344], ymm0
	vmovdqu YMMWORD PTR [rsp+3312], ymm0
	vmovdqu YMMWORD PTR [rsp+3280], ymm0
	vmovdqu YMMWORD PTR [rsp+3248], ymm0
	vmovdqu YMMWORD PTR [rsp+3216], ymm0
	vmovdqu YMMWORD PTR [rsp+3184], ymm0
	vmovdqu YMMWORD PTR [rsp+3152], ymm0
	vmovdqu YMMWORD PTR [rsp+3120], ymm0
	vmovdqu YMMWORD PTR [rsp+3088], ymm0
	vmovdqu YMMWORD PTR [rsp+3056], ymm0
	vmovdqu YMMWORD PTR [rsp+3024], ymm0
	vmovdqu YMMWORD PTR [rsp+2992], ymm0
	vmovdqu YMMWORD PTR [rsp+2960], ymm0
	vmovdqu YMMWORD PTR [rsp+2928], ymm0
	vmovdqu YMMWORD PTR [rsp+2896], ymm0
	vmovdqu YMMWORD PTR [rsp+2864], ymm0
	vmovdqu YMMWORD PTR [rsp+2832], ymm0
	vmovdqu YMMWORD PTR [rsp+2800], ymm0
	vmovdqu YMMWORD PTR [rsp+2768], ymm0
	vmovdqu YMMWORD PTR [rsp+2736], ymm0
	vmovdqu YMMWORD PTR [rsp+2704], ymm0
	vmovdqu YMMWORD PTR [rsp+2672], ymm0
	vmovdqu YMMWORD PTR [rsp+2640], ymm0
	vmovdqu YMMWORD PTR [rsp+2608], ymm0
	vmovdqu YMMWORD PTR [rsp+2576], ymm0
	vmovdqu YMMWORD PTR [rsp+2544], ymm0
	vmovdqu YMMWORD PTR [rsp+2512], ymm0
	vmovdqu YMMWORD PTR [rsp+2480], ymm0
	vmovdqu YMMWORD PTR [rsp+2448], ymm0
	vmovdqu YMMWORD PTR [rsp+2416], ymm0
	vmovdqu YMMWORD PTR [rsp+2384], ymm0
	vmovdqu YMMWORD PTR [rsp+2352], ymm0
	vmovdqu YMMWORD PTR [rsp+2320], ymm0
	vmovdqu YMMWORD PTR [rsp+2288], ymm0
	vmovdqu YMMWORD PTR [rsp+2256], ymm0
	vmovdqu YMMWORD PTR [rsp+2224], ymm0
	vmovdqu YMMWORD PTR [rsp+2192], ymm0
	vmovdqu YMMWORD PTR [rsp+2160], ymm0
	vmovdqu YMMWORD PTR [rsp+2128], ymm0
	vmovdqu YMMWORD PTR [rsp+2096], ymm0
	vmovdqu YMMWORD PTR [rsp+2064], ymm0
	vmovdqu YMMWORD PTR [rsp+2032], ymm0
	vmovdqu YMMWORD PTR [rsp+2000], ymm0
	vmovdqu YMMWORD PTR [rsp+1968], ymm0
	vmovdqu YMMWORD PTR [rsp+1936], ymm0
	vmovdqu YMMWORD PTR [rsp+1904], ymm0
	vmovdqu YMMWORD PTR [rsp+1872], ymm0
	vmovdqu YMMWORD PTR [rsp+1840], ymm0
	vmovdqu YMMWORD PTR [rsp+1808], ymm0
	vmovdqu YMMWORD PTR [rsp+1776], ymm0
	vmovdqu YMMWORD PTR [rsp+1744], ymm0
	vmovdqu YMMWORD PTR [rsp+1712], ymm0
	vmovdqu YMMWORD PTR [rsp+1680], ymm0
	vmovdqu YMMWORD PTR [rsp+1648], ymm0
	vmovdqu YMMWORD PTR [rsp+1616], ymm0
	vmovdqu YMMWORD PTR [rsp+1584], ymm0
	vmovdqu YMMWORD PTR [rsp+1552], ymm0
	vmovdqu YMMWORD PTR [rsp+1520], ymm0
	vmovdqu YMMWORD PTR [rsp+1488], ymm0
	vmovdqu YMMWORD PTR [rsp+1456], ymm0
	vmovdqu YMMWORD PTR [rsp+1424], ymm0
	vmovdqu YMMWORD PTR [rsp+1392], ymm0
	vmovdqu YMMWORD PTR [rsp+1360], ymm0
	vmovdqu YMMWORD PTR [rsp+1328], ymm0
	vmovdqu YMMWORD PTR [rsp+1296], ymm0
	vmovdqu YMMWORD PTR [rsp+1264], ymm0
	vmovdqu YMMWORD PTR [rsp+1232], ymm0
	vmovdqu YMMWORD PTR [rsp+1200], ymm0
	vmovdqu YMMWORD PTR [rsp+1168], ymm0
	vmovdqu YMMWORD PTR [rsp+1136], ymm0
	vmovdqu YMMWORD PTR [rsp+1104], ymm0
	vmovdqu YMMWORD PTR [rsp+1072], ymm0
	vmovdqu YMMWORD PTR [rsp+1040], ymm0
	vmovdqu YMMWORD PTR [rsp+1008], ymm0
	vmovdqu YMMWORD PTR [rsp+976], ymm0
	vmovdqu YMMWORD PTR [rsp+944], ymm0
	vmovdqu YMMWORD PTR [rsp+912], ymm0
	vmovdqu YMMWORD PTR [rsp+880], ymm0
	vmovdqu YMMWORD PTR [rsp+848], ymm0
	vmovdqu YMMWORD PTR [rsp+816], ymm0
	vmovdqu YMMWORD PTR [rsp+784], ymm0
	vmovdqu YMMWORD PTR [rsp+752], ymm0
	vmovdqu YMMWORD PTR [rsp+720], ymm0
	vmovdqu YMMWORD PTR [rsp+688], ymm0
	vmovdqu YMMWORD PTR [rsp+656], ymm0
	vmovdqu YMMWORD PTR [rsp+624], ymm0
	vmovdqu YMMWORD PTR [rsp+592], ymm0
	vmovdqu YMMWORD PTR [rsp+560], ymm0
	vmovdqu YMMWORD PTR [rsp+528], ymm0
	vmovdqu YMMWORD PTR [rsp+496], ymm0
	vmovdqu YMMWORD PTR [rsp+464], ymm0
	vmovdqu YMMWORD PTR [rsp+432], ymm0
	vmovdqu YMMWORD PTR [rsp+400], ymm0
	vmovdqu YMMWORD PTR [rsp+368], ymm0
	vmovdqu YMMWORD PTR [rsp+336], ymm0
	vmovdqu YMMWORD PTR [rsp+304], ymm0
	vmovdqu YMMWORD PTR [rsp+272], ymm0
	vmovdqu YMMWORD PTR [rsp+240], ymm0
	vmovdqu YMMWORD PTR [rsp+208], ymm0
	vmovdqu YMMWORD PTR [rsp+176], ymm0
	vmovdqu YMMWORD PTR [rsp+144], ymm0
	vmovdqu YMMWORD PTR [rsp+112], ymm0
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+3984]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_crt_ifma:
	lea rsp, [rsp-200]
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_ifma}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	lea rsp, [rsp+200]
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-3984]
	vmovdqu YMMWORD PTR [rsp+3952], ymm0
	vmovdqu YMMWORD PTR [rsp+3920], ymm0
	vmovdqu YMMWORD PTR [rsp+3888], ymm0
	vmovdqu YMMWORD PTR [rsp+3856], ymm0
	vmovdqu YMMWORD PTR [rsp+3824], ymm0
	vmovdqu YMMWORD PTR [rsp+3792], ymm0
	vmovdqu YMMWORD PTR [rsp+3760], ymm0
	vmovdqu YMMWORD PTR [rsp+3728], ymm0
	vmovdqu YMMWORD PTR [rsp+3696], ymm0
	vmovdqu YMMWORD PTR [rsp+3664], ymm0
	vmovdqu YMMWORD PTR [rsp+3632], ymm0
	vmovdqu YMMWORD PTR [rsp+3600], ymm0
	vmovdqu YMMWORD PTR [rsp+3568], ymm0
	vmovdqu YMMWORD PTR [rsp+3536], ymm0
	vmovdqu YMMWORD PTR [rsp+3504], ymm0
	vmovdqu YMMWORD PTR [rsp+3472], ymm0
	vmovdqu YMMWORD PTR [rsp+3440], ymm0
	vmovdqu YMMWORD PTR [rsp+3408], ymm0
	vmovdqu YMMWORD PTR [rsp+3376], ymm0
	vmovdqu YMMWORD PTR [rsp+3344], ymm0
	vmovdqu YMMWORD PTR [rsp+3312], ymm0
	vmovdqu YMMWORD PTR [rsp+3280], ymm0
	vmovdqu YMMWORD PTR [rsp+3248], ymm0
	vmovdqu YMMWORD PTR [rsp+3216], ymm0
	vmovdqu YMMWORD PTR [rsp+3184], ymm0
	vmovdqu YMMWORD PTR [rsp+3152], ymm0
	vmovdqu YMMWORD PTR [rsp+3120], ymm0
	vmovdqu YMMWORD PTR [rsp+3088], ymm0
	vmovdqu YMMWORD PTR [rsp+3056], ymm0
	vmovdqu YMMWORD PTR [rsp+3024], ymm0
	vmovdqu YMMWORD PTR [rsp+2992], ymm0
	vmovdqu YMMWORD PTR [rsp+2960], ymm0
	vmovdqu YMMWORD PTR [rsp+2928], ymm0
	vmovdqu YMMWORD PTR [rsp+2896], ymm0
	vmovdqu YMMWORD PTR [rsp+2864], ymm0
	vmovdqu YMMWORD PTR [rsp+2832], ymm0
	vmovdqu YMMWORD PTR [rsp+2800], ymm0
	vmovdqu YMMWORD PTR [rsp+2768], ymm0
	vmovdqu YMMWORD PTR [rsp+2736], ymm0
	vmovdqu YMMWORD PTR [rsp+2704], ymm0
	vmovdqu YMMWORD PTR [rsp+2672], ymm0
	vmovdqu YMMWORD PTR [rsp+2640], ymm0
	vmovdqu YMMWORD PTR [rsp+2608], ymm0
	vmovdqu YMMWORD PTR [rsp+2576], ymm0
	vmovdqu YMMWORD PTR [rsp+2544], ymm0
	vmovdqu YMMWORD PTR [rsp+2512], ymm0
	vmovdqu YMMWORD PTR [rsp+2480], ymm0
	vmovdqu YMMWORD PTR [rsp+2448], ymm0
	vmovdqu YMMWORD PTR [rsp+2416], ymm0
	vmovdqu YMMWORD PTR [rsp+2384], ymm0
	vmovdqu YMMWORD PTR [rsp+2352], ymm0
	vmovdqu YMMWORD PTR [rsp+2320], ymm0
	vmovdqu YMMWORD PTR [rsp+2288], ymm0
	vmovdqu YMMWORD PTR [rsp+2256], ymm0
	vmovdqu YMMWORD PTR [rsp+2224], ymm0
	vmovdqu YMMWORD PTR [rsp+2192], ymm0
	vmovdqu YMMWORD PTR [rsp+2160], ymm0
	vmovdqu YMMWORD PTR [rsp+2128], ymm0
	vmovdqu YMMWORD PTR [rsp+2096], ymm0
	vmovdqu YMMWORD PTR [rsp+2064], ymm0
	vmovdqu YMMWORD PTR [rsp+2032], ymm0
	vmovdqu YMMWORD PTR [rsp+2000], ymm0
	vmovdqu YMMWORD PTR [rsp+1968], ymm0
	vmovdqu YMMWORD PTR [rsp+1936], ymm0
	vmovdqu YMMWORD PTR [rsp+1904], ymm0
	vmovdqu YMMWORD PTR [rsp+1872], ymm0
	vmovdqu YMMWORD PTR [rsp+1840], ymm0
	vmovdqu YMMWORD PTR [rsp+1808], ymm0
	vmovdqu YMMWORD PTR [rsp+1776], ymm0
	vmovdqu YMMWORD PTR [rsp+1744], ymm0
	vmovdqu YMMWORD PTR [rsp+1712], ymm0
	vmovdqu YMMWORD PTR [rsp+1680], ymm0
	vmovdqu YMMWORD PTR [rsp+1648], ymm0
	vmovdqu YMMWORD PTR [rsp+1616], ymm0
	vmovdqu YMMWORD PTR [rsp+1584], ymm0
	vmovdqu YMMWORD PTR [rsp+1552], ymm0
	vmovdqu YMMWORD PTR [rsp+1520], ymm0
	vmovdqu YMMWORD PTR [rsp+1488], ymm0
	vmovdqu YMMWORD PTR [rsp+1456], ymm0
	vmovdqu YMMWORD PTR [rsp+1424], ymm0
	vmovdqu YMMWORD PTR [rsp+1392], ymm0
	vmovdqu YMMWORD PTR [rsp+1360], ymm0
	vmovdqu YMMWORD PTR [rsp+1328], ymm0
	vmovdqu YMMWORD PTR [rsp+1296], ymm0
	vmovdqu YMMWORD PTR [rsp+1264], ymm0
	vmovdqu YMMWORD PTR [rsp+1232], ymm0
	vmovdqu YMMWORD PTR [rsp+1200], ymm0
	vmovdqu YMMWORD PTR [rsp+1168], ymm0
	vmovdqu YMMWORD PTR [rsp+1136], ymm0
	vmovdqu YMMWORD PTR [rsp+1104], ymm0
	vmovdqu YMMWORD PTR [rsp+1072], ymm0
	vmovdqu YMMWORD PTR [rsp+1040], ymm0
	vmovdqu YMMWORD PTR [rsp+1008], ymm0
	vmovdqu YMMWORD PTR [rsp+976], ymm0
	vmovdqu YMMWORD PTR [rsp+944], ymm0
	vmovdqu YMMWORD PTR [rsp+912], ymm0
	vmovdqu YMMWORD PTR [rsp+880], ymm0
	vmovdqu YMMWORD PTR [rsp+848], ymm0
	vmovdqu YMMWORD PTR [rsp+816], ymm0
	vmovdqu YMMWORD PTR [rsp+784], ymm0
	vmovdqu YMMWORD PTR [rsp+752], ymm0
	vmovdqu YMMWORD PTR [rsp+720], ymm0
	vmovdqu YMMWORD PTR [rsp+688], ymm0
	vmovdqu YMMWORD PTR [rsp+656], ymm0
	vmovdqu YMMWORD PTR [rsp+624], ymm0
	vmovdqu YMMWORD PTR [rsp+592], ymm0
	vmovdqu YMMWORD PTR [rsp+560], ymm0
	vmovdqu YMMWORD PTR [rsp+528], ymm0
	vmovdqu YMMWORD PTR [rsp+496], ymm0
	vmovdqu YMMWORD PTR [rsp+464], ymm0
	vmovdqu YMMWORD PTR [rsp+432], ymm0
	vmovdqu YMMWORD PTR [rsp+400], ymm0
	vmovdqu YMMWORD PTR [rsp+368], ymm0
	vmovdqu YMMWORD PTR [rsp+336], ymm0
	vmovdqu YMMWORD PTR [rsp+304], ymm0
	vmovdqu YMMWORD PTR [rsp+272], ymm0
	vmovdqu YMMWORD PTR [rsp+240], ymm0
	vmovdqu YMMWORD PTR [rsp+208], ymm0
	vmovdqu YMMWORD PTR [rsp+176], ymm0
	vmovdqu YMMWORD PTR [rsp+144], ymm0
	vmovdqu YMMWORD PTR [rsp+112], ymm0
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+3984]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_crt_adx:
	lea rsp, [rsp-200]
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed_adx}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	lea rsp, [rsp+200]
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-3984]
	vmovdqu YMMWORD PTR [rsp+3952], ymm0
	vmovdqu YMMWORD PTR [rsp+3920], ymm0
	vmovdqu YMMWORD PTR [rsp+3888], ymm0
	vmovdqu YMMWORD PTR [rsp+3856], ymm0
	vmovdqu YMMWORD PTR [rsp+3824], ymm0
	vmovdqu YMMWORD PTR [rsp+3792], ymm0
	vmovdqu YMMWORD PTR [rsp+3760], ymm0
	vmovdqu YMMWORD PTR [rsp+3728], ymm0
	vmovdqu YMMWORD PTR [rsp+3696], ymm0
	vmovdqu YMMWORD PTR [rsp+3664], ymm0
	vmovdqu YMMWORD PTR [rsp+3632], ymm0
	vmovdqu YMMWORD PTR [rsp+3600], ymm0
	vmovdqu YMMWORD PTR [rsp+3568], ymm0
	vmovdqu YMMWORD PTR [rsp+3536], ymm0
	vmovdqu YMMWORD PTR [rsp+3504], ymm0
	vmovdqu YMMWORD PTR [rsp+3472], ymm0
	vmovdqu YMMWORD PTR [rsp+3440], ymm0
	vmovdqu YMMWORD PTR [rsp+3408], ymm0
	vmovdqu YMMWORD PTR [rsp+3376], ymm0
	vmovdqu YMMWORD PTR [rsp+3344], ymm0
	vmovdqu YMMWORD PTR [rsp+3312], ymm0
	vmovdqu YMMWORD PTR [rsp+3280], ymm0
	vmovdqu YMMWORD PTR [rsp+3248], ymm0
	vmovdqu YMMWORD PTR [rsp+3216], ymm0
	vmovdqu YMMWORD PTR [rsp+3184], ymm0
	vmovdqu YMMWORD PTR [rsp+3152], ymm0
	vmovdqu YMMWORD PTR [rsp+3120], ymm0
	vmovdqu YMMWORD PTR [rsp+3088], ymm0
	vmovdqu YMMWORD PTR [rsp+3056], ymm0
	vmovdqu YMMWORD PTR [rsp+3024], ymm0
	vmovdqu YMMWORD PTR [rsp+2992], ymm0
	vmovdqu YMMWORD PTR [rsp+2960], ymm0
	vmovdqu YMMWORD PTR [rsp+2928], ymm0
	vmovdqu YMMWORD PTR [rsp+2896], ymm0
	vmovdqu YMMWORD PTR [rsp+2864], ymm0
	vmovdqu YMMWORD PTR [rsp+2832], ymm0
	vmovdqu YMMWORD PTR [rsp+2800], ymm0
	vmovdqu YMMWORD PTR [rsp+2768], ymm0
	vmovdqu YMMWORD PTR [rsp+2736], ymm0
	vmovdqu YMMWORD PTR [rsp+2704], ymm0
	vmovdqu YMMWORD PTR [rsp+2672], ymm0
	vmovdqu YMMWORD PTR [rsp+2640], ymm0
	vmovdqu YMMWORD PTR [rsp+2608], ymm0
	vmovdqu YMMWORD PTR [rsp+2576], ymm0
	vmovdqu YMMWORD PTR [rsp+2544], ymm0
	vmovdqu YMMWORD PTR [rsp+2512], ymm0
	vmovdqu YMMWORD PTR [rsp+2480], ymm0
	vmovdqu YMMWORD PTR [rsp+2448], ymm0
	vmovdqu YMMWORD PTR [rsp+2416], ymm0
	vmovdqu YMMWORD PTR [rsp+2384], ymm0
	vmovdqu YMMWORD PTR [rsp+2352], ymm0
	vmovdqu YMMWORD PTR [rsp+2320], ymm0
	vmovdqu YMMWORD PTR [rsp+2288], ymm0
	vmovdqu YMMWORD PTR [rsp+2256], ymm0
	vmovdqu YMMWORD PTR [rsp+2224], ymm0
	vmovdqu YMMWORD PTR [rsp+2192], ymm0
	vmovdqu YMMWORD PTR [rsp+2160], ymm0
	vmovdqu YMMWORD PTR [rsp+2128], ymm0
	vmovdqu YMMWORD PTR [rsp+2096], ymm0
	vmovdqu YMMWORD PTR [rsp+2064], ymm0
	vmovdqu YMMWORD PTR [rsp+2032], ymm0
	vmovdqu YMMWORD PTR [rsp+2000], ymm0
	vmovdqu YMMWORD PTR [rsp+1968], ymm0
	vmovdqu YMMWORD PTR [rsp+1936], ymm0
	vmovdqu YMMWORD PTR [rsp+1904], ymm0
	vmovdqu YMMWORD PTR [rsp+1872], ymm0
	vmovdqu YMMWORD PTR [rsp+1840], ymm0
	vmovdqu YMMWORD PTR [rsp+1808], ymm0
	vmovdqu YMMWORD PTR [rsp+1776], ymm0
	vmovdqu YMMWORD PTR [rsp+1744], ymm0
	vmovdqu YMMWORD PTR [rsp+1712], ymm0
	vmovdqu YMMWORD PTR [rsp+1680], ymm0
	vmovdqu YMMWORD PTR [rsp+1648], ymm0
	vmovdqu YMMWORD PTR [rsp+1616], ymm0
	vmovdqu YMMWORD PTR [rsp+1584], ymm0
	vmovdqu YMMWORD PTR [rsp+1552], ymm0
	vmovdqu YMMWORD PTR [rsp+1520], ymm0
	vmovdqu YMMWORD PTR [rsp+1488], ymm0
	vmovdqu YMMWORD PTR [rsp+1456], ymm0
	vmovdqu YMMWORD PTR [rsp+1424], ymm0
	vmovdqu YMMWORD PTR [rsp+1392], ymm0
	vmovdqu YMMWORD PTR [rsp+1360], ymm0
	vmovdqu YMMWORD PTR [rsp+1328], ymm0
	vmovdqu YMMWORD PTR [rsp+1296], ymm0
	vmovdqu YMMWORD PTR [rsp+1264], ymm0
	vmovdqu YMMWORD PTR [rsp+1232], ymm0
	vmovdqu YMMWORD PTR [rsp+1200], ymm0
	vmovdqu YMMWORD PTR [rsp+1168], ymm0
	vmovdqu YMMWORD PTR [rsp+1136], ymm0
	vmovdqu YMMWORD PTR [rsp+1104], ymm0
	vmovdqu YMMWORD PTR [rsp+1072], ymm0
	vmovdqu YMMWORD PTR [rsp+1040], ymm0
	vmovdqu YMMWORD PTR [rsp+1008], ymm0
	vmovdqu YMMWORD PTR [rsp+976], ymm0
	vmovdqu YMMWORD PTR [rsp+944], ymm0
	vmovdqu YMMWORD PTR [rsp+912], ymm0
	vmovdqu YMMWORD PTR [rsp+880], ymm0
	vmovdqu YMMWORD PTR [rsp+848], ymm0
	vmovdqu YMMWORD PTR [rsp+816], ymm0
	vmovdqu YMMWORD PTR [rsp+784], ymm0
	vmovdqu YMMWORD PTR [rsp+752], ymm0
	vmovdqu YMMWORD PTR [rsp+720], ymm0
	vmovdqu YMMWORD PTR [rsp+688], ymm0
	vmovdqu YMMWORD PTR [rsp+656], ymm0
	vmovdqu YMMWORD PTR [rsp+624], ymm0
	vmovdqu YMMWORD PTR [rsp+592], ymm0
	vmovdqu YMMWORD PTR [rsp+560], ymm0
	vmovdqu YMMWORD PTR [rsp+528], ymm0
	vmovdqu YMMWORD PTR [rsp+496], ymm0
	vmovdqu YMMWORD PTR [rsp+464], ymm0
	vmovdqu YMMWORD PTR [rsp+432], ymm0
	vmovdqu YMMWORD PTR [rsp+400], ymm0
	vmovdqu YMMWORD PTR [rsp+368], ymm0
	vmovdqu YMMWORD PTR [rsp+336], ymm0
	vmovdqu YMMWORD PTR [rsp+304], ymm0
	vmovdqu YMMWORD PTR [rsp+272], ymm0
	vmovdqu YMMWORD PTR [rsp+240], ymm0
	vmovdqu YMMWORD PTR [rsp+208], ymm0
	vmovdqu YMMWORD PTR [rsp+176], ymm0
	vmovdqu YMMWORD PTR [rsp+144], ymm0
	vmovdqu YMMWORD PTR [rsp+112], ymm0
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+3984]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed:
	lea rsp, [rsp-200]
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+144], rax
	lea rax, {vg_rsa_private_checked_precomputed}
	mov QWORD PTR [rsp+152], rax
	lea rax, {vg_sha256_update_scratch}
	mov QWORD PTR [rsp+160], rax
	lea rax, {vg_sha256_finalize_scratch}
	mov QWORD PTR [rsp+168], rax
	lea rax, {vg_hmac_sha256_init_scratch}
	mov QWORD PTR [rsp+176], rax
	lea rax, {vg_hmac_sha256_finalize_scratch}
	mov QWORD PTR [rsp+184], rax
	call {vg_rsa_pkcs1_decrypt_precomputed_shared}
	lea rsp, [rsp+200]
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-3984]
	movdqu XMMWORD PTR [rsp+3968], xmm0
	movdqu XMMWORD PTR [rsp+3952], xmm0
	movdqu XMMWORD PTR [rsp+3936], xmm0
	movdqu XMMWORD PTR [rsp+3920], xmm0
	movdqu XMMWORD PTR [rsp+3904], xmm0
	movdqu XMMWORD PTR [rsp+3888], xmm0
	movdqu XMMWORD PTR [rsp+3872], xmm0
	movdqu XMMWORD PTR [rsp+3856], xmm0
	movdqu XMMWORD PTR [rsp+3840], xmm0
	movdqu XMMWORD PTR [rsp+3824], xmm0
	movdqu XMMWORD PTR [rsp+3808], xmm0
	movdqu XMMWORD PTR [rsp+3792], xmm0
	movdqu XMMWORD PTR [rsp+3776], xmm0
	movdqu XMMWORD PTR [rsp+3760], xmm0
	movdqu XMMWORD PTR [rsp+3744], xmm0
	movdqu XMMWORD PTR [rsp+3728], xmm0
	movdqu XMMWORD PTR [rsp+3712], xmm0
	movdqu XMMWORD PTR [rsp+3696], xmm0
	movdqu XMMWORD PTR [rsp+3680], xmm0
	movdqu XMMWORD PTR [rsp+3664], xmm0
	movdqu XMMWORD PTR [rsp+3648], xmm0
	movdqu XMMWORD PTR [rsp+3632], xmm0
	movdqu XMMWORD PTR [rsp+3616], xmm0
	movdqu XMMWORD PTR [rsp+3600], xmm0
	movdqu XMMWORD PTR [rsp+3584], xmm0
	movdqu XMMWORD PTR [rsp+3568], xmm0
	movdqu XMMWORD PTR [rsp+3552], xmm0
	movdqu XMMWORD PTR [rsp+3536], xmm0
	movdqu XMMWORD PTR [rsp+3520], xmm0
	movdqu XMMWORD PTR [rsp+3504], xmm0
	movdqu XMMWORD PTR [rsp+3488], xmm0
	movdqu XMMWORD PTR [rsp+3472], xmm0
	movdqu XMMWORD PTR [rsp+3456], xmm0
	movdqu XMMWORD PTR [rsp+3440], xmm0
	movdqu XMMWORD PTR [rsp+3424], xmm0
	movdqu XMMWORD PTR [rsp+3408], xmm0
	movdqu XMMWORD PTR [rsp+3392], xmm0
	movdqu XMMWORD PTR [rsp+3376], xmm0
	movdqu XMMWORD PTR [rsp+3360], xmm0
	movdqu XMMWORD PTR [rsp+3344], xmm0
	movdqu XMMWORD PTR [rsp+3328], xmm0
	movdqu XMMWORD PTR [rsp+3312], xmm0
	movdqu XMMWORD PTR [rsp+3296], xmm0
	movdqu XMMWORD PTR [rsp+3280], xmm0
	movdqu XMMWORD PTR [rsp+3264], xmm0
	movdqu XMMWORD PTR [rsp+3248], xmm0
	movdqu XMMWORD PTR [rsp+3232], xmm0
	movdqu XMMWORD PTR [rsp+3216], xmm0
	movdqu XMMWORD PTR [rsp+3200], xmm0
	movdqu XMMWORD PTR [rsp+3184], xmm0
	movdqu XMMWORD PTR [rsp+3168], xmm0
	movdqu XMMWORD PTR [rsp+3152], xmm0
	movdqu XMMWORD PTR [rsp+3136], xmm0
	movdqu XMMWORD PTR [rsp+3120], xmm0
	movdqu XMMWORD PTR [rsp+3104], xmm0
	movdqu XMMWORD PTR [rsp+3088], xmm0
	movdqu XMMWORD PTR [rsp+3072], xmm0
	movdqu XMMWORD PTR [rsp+3056], xmm0
	movdqu XMMWORD PTR [rsp+3040], xmm0
	movdqu XMMWORD PTR [rsp+3024], xmm0
	movdqu XMMWORD PTR [rsp+3008], xmm0
	movdqu XMMWORD PTR [rsp+2992], xmm0
	movdqu XMMWORD PTR [rsp+2976], xmm0
	movdqu XMMWORD PTR [rsp+2960], xmm0
	movdqu XMMWORD PTR [rsp+2944], xmm0
	movdqu XMMWORD PTR [rsp+2928], xmm0
	movdqu XMMWORD PTR [rsp+2912], xmm0
	movdqu XMMWORD PTR [rsp+2896], xmm0
	movdqu XMMWORD PTR [rsp+2880], xmm0
	movdqu XMMWORD PTR [rsp+2864], xmm0
	movdqu XMMWORD PTR [rsp+2848], xmm0
	movdqu XMMWORD PTR [rsp+2832], xmm0
	movdqu XMMWORD PTR [rsp+2816], xmm0
	movdqu XMMWORD PTR [rsp+2800], xmm0
	movdqu XMMWORD PTR [rsp+2784], xmm0
	movdqu XMMWORD PTR [rsp+2768], xmm0
	movdqu XMMWORD PTR [rsp+2752], xmm0
	movdqu XMMWORD PTR [rsp+2736], xmm0
	movdqu XMMWORD PTR [rsp+2720], xmm0
	movdqu XMMWORD PTR [rsp+2704], xmm0
	movdqu XMMWORD PTR [rsp+2688], xmm0
	movdqu XMMWORD PTR [rsp+2672], xmm0
	movdqu XMMWORD PTR [rsp+2656], xmm0
	movdqu XMMWORD PTR [rsp+2640], xmm0
	movdqu XMMWORD PTR [rsp+2624], xmm0
	movdqu XMMWORD PTR [rsp+2608], xmm0
	movdqu XMMWORD PTR [rsp+2592], xmm0
	movdqu XMMWORD PTR [rsp+2576], xmm0
	movdqu XMMWORD PTR [rsp+2560], xmm0
	movdqu XMMWORD PTR [rsp+2544], xmm0
	movdqu XMMWORD PTR [rsp+2528], xmm0
	movdqu XMMWORD PTR [rsp+2512], xmm0
	movdqu XMMWORD PTR [rsp+2496], xmm0
	movdqu XMMWORD PTR [rsp+2480], xmm0
	movdqu XMMWORD PTR [rsp+2464], xmm0
	movdqu XMMWORD PTR [rsp+2448], xmm0
	movdqu XMMWORD PTR [rsp+2432], xmm0
	movdqu XMMWORD PTR [rsp+2416], xmm0
	movdqu XMMWORD PTR [rsp+2400], xmm0
	movdqu XMMWORD PTR [rsp+2384], xmm0
	movdqu XMMWORD PTR [rsp+2368], xmm0
	movdqu XMMWORD PTR [rsp+2352], xmm0
	movdqu XMMWORD PTR [rsp+2336], xmm0
	movdqu XMMWORD PTR [rsp+2320], xmm0
	movdqu XMMWORD PTR [rsp+2304], xmm0
	movdqu XMMWORD PTR [rsp+2288], xmm0
	movdqu XMMWORD PTR [rsp+2272], xmm0
	movdqu XMMWORD PTR [rsp+2256], xmm0
	movdqu XMMWORD PTR [rsp+2240], xmm0
	movdqu XMMWORD PTR [rsp+2224], xmm0
	movdqu XMMWORD PTR [rsp+2208], xmm0
	movdqu XMMWORD PTR [rsp+2192], xmm0
	movdqu XMMWORD PTR [rsp+2176], xmm0
	movdqu XMMWORD PTR [rsp+2160], xmm0
	movdqu XMMWORD PTR [rsp+2144], xmm0
	movdqu XMMWORD PTR [rsp+2128], xmm0
	movdqu XMMWORD PTR [rsp+2112], xmm0
	movdqu XMMWORD PTR [rsp+2096], xmm0
	movdqu XMMWORD PTR [rsp+2080], xmm0
	movdqu XMMWORD PTR [rsp+2064], xmm0
	movdqu XMMWORD PTR [rsp+2048], xmm0
	movdqu XMMWORD PTR [rsp+2032], xmm0
	movdqu XMMWORD PTR [rsp+2016], xmm0
	movdqu XMMWORD PTR [rsp+2000], xmm0
	movdqu XMMWORD PTR [rsp+1984], xmm0
	movdqu XMMWORD PTR [rsp+1968], xmm0
	movdqu XMMWORD PTR [rsp+1952], xmm0
	movdqu XMMWORD PTR [rsp+1936], xmm0
	movdqu XMMWORD PTR [rsp+1920], xmm0
	movdqu XMMWORD PTR [rsp+1904], xmm0
	movdqu XMMWORD PTR [rsp+1888], xmm0
	movdqu XMMWORD PTR [rsp+1872], xmm0
	movdqu XMMWORD PTR [rsp+1856], xmm0
	movdqu XMMWORD PTR [rsp+1840], xmm0
	movdqu XMMWORD PTR [rsp+1824], xmm0
	movdqu XMMWORD PTR [rsp+1808], xmm0
	movdqu XMMWORD PTR [rsp+1792], xmm0
	movdqu XMMWORD PTR [rsp+1776], xmm0
	movdqu XMMWORD PTR [rsp+1760], xmm0
	movdqu XMMWORD PTR [rsp+1744], xmm0
	movdqu XMMWORD PTR [rsp+1728], xmm0
	movdqu XMMWORD PTR [rsp+1712], xmm0
	movdqu XMMWORD PTR [rsp+1696], xmm0
	movdqu XMMWORD PTR [rsp+1680], xmm0
	movdqu XMMWORD PTR [rsp+1664], xmm0
	movdqu XMMWORD PTR [rsp+1648], xmm0
	movdqu XMMWORD PTR [rsp+1632], xmm0
	movdqu XMMWORD PTR [rsp+1616], xmm0
	movdqu XMMWORD PTR [rsp+1600], xmm0
	movdqu XMMWORD PTR [rsp+1584], xmm0
	movdqu XMMWORD PTR [rsp+1568], xmm0
	movdqu XMMWORD PTR [rsp+1552], xmm0
	movdqu XMMWORD PTR [rsp+1536], xmm0
	movdqu XMMWORD PTR [rsp+1520], xmm0
	movdqu XMMWORD PTR [rsp+1504], xmm0
	movdqu XMMWORD PTR [rsp+1488], xmm0
	movdqu XMMWORD PTR [rsp+1472], xmm0
	movdqu XMMWORD PTR [rsp+1456], xmm0
	movdqu XMMWORD PTR [rsp+1440], xmm0
	movdqu XMMWORD PTR [rsp+1424], xmm0
	movdqu XMMWORD PTR [rsp+1408], xmm0
	movdqu XMMWORD PTR [rsp+1392], xmm0
	movdqu XMMWORD PTR [rsp+1376], xmm0
	movdqu XMMWORD PTR [rsp+1360], xmm0
	movdqu XMMWORD PTR [rsp+1344], xmm0
	movdqu XMMWORD PTR [rsp+1328], xmm0
	movdqu XMMWORD PTR [rsp+1312], xmm0
	movdqu XMMWORD PTR [rsp+1296], xmm0
	movdqu XMMWORD PTR [rsp+1280], xmm0
	movdqu XMMWORD PTR [rsp+1264], xmm0
	movdqu XMMWORD PTR [rsp+1248], xmm0
	movdqu XMMWORD PTR [rsp+1232], xmm0
	movdqu XMMWORD PTR [rsp+1216], xmm0
	movdqu XMMWORD PTR [rsp+1200], xmm0
	movdqu XMMWORD PTR [rsp+1184], xmm0
	movdqu XMMWORD PTR [rsp+1168], xmm0
	movdqu XMMWORD PTR [rsp+1152], xmm0
	movdqu XMMWORD PTR [rsp+1136], xmm0
	movdqu XMMWORD PTR [rsp+1120], xmm0
	movdqu XMMWORD PTR [rsp+1104], xmm0
	movdqu XMMWORD PTR [rsp+1088], xmm0
	movdqu XMMWORD PTR [rsp+1072], xmm0
	movdqu XMMWORD PTR [rsp+1056], xmm0
	movdqu XMMWORD PTR [rsp+1040], xmm0
	movdqu XMMWORD PTR [rsp+1024], xmm0
	movdqu XMMWORD PTR [rsp+1008], xmm0
	movdqu XMMWORD PTR [rsp+992], xmm0
	movdqu XMMWORD PTR [rsp+976], xmm0
	movdqu XMMWORD PTR [rsp+960], xmm0
	movdqu XMMWORD PTR [rsp+944], xmm0
	movdqu XMMWORD PTR [rsp+928], xmm0
	movdqu XMMWORD PTR [rsp+912], xmm0
	movdqu XMMWORD PTR [rsp+896], xmm0
	movdqu XMMWORD PTR [rsp+880], xmm0
	movdqu XMMWORD PTR [rsp+864], xmm0
	movdqu XMMWORD PTR [rsp+848], xmm0
	movdqu XMMWORD PTR [rsp+832], xmm0
	movdqu XMMWORD PTR [rsp+816], xmm0
	movdqu XMMWORD PTR [rsp+800], xmm0
	movdqu XMMWORD PTR [rsp+784], xmm0
	movdqu XMMWORD PTR [rsp+768], xmm0
	movdqu XMMWORD PTR [rsp+752], xmm0
	movdqu XMMWORD PTR [rsp+736], xmm0
	movdqu XMMWORD PTR [rsp+720], xmm0
	movdqu XMMWORD PTR [rsp+704], xmm0
	movdqu XMMWORD PTR [rsp+688], xmm0
	movdqu XMMWORD PTR [rsp+672], xmm0
	movdqu XMMWORD PTR [rsp+656], xmm0
	movdqu XMMWORD PTR [rsp+640], xmm0
	movdqu XMMWORD PTR [rsp+624], xmm0
	movdqu XMMWORD PTR [rsp+608], xmm0
	movdqu XMMWORD PTR [rsp+592], xmm0
	movdqu XMMWORD PTR [rsp+576], xmm0
	movdqu XMMWORD PTR [rsp+560], xmm0
	movdqu XMMWORD PTR [rsp+544], xmm0
	movdqu XMMWORD PTR [rsp+528], xmm0
	movdqu XMMWORD PTR [rsp+512], xmm0
	movdqu XMMWORD PTR [rsp+496], xmm0
	movdqu XMMWORD PTR [rsp+480], xmm0
	movdqu XMMWORD PTR [rsp+464], xmm0
	movdqu XMMWORD PTR [rsp+448], xmm0
	movdqu XMMWORD PTR [rsp+432], xmm0
	movdqu XMMWORD PTR [rsp+416], xmm0
	movdqu XMMWORD PTR [rsp+400], xmm0
	movdqu XMMWORD PTR [rsp+384], xmm0
	movdqu XMMWORD PTR [rsp+368], xmm0
	movdqu XMMWORD PTR [rsp+352], xmm0
	movdqu XMMWORD PTR [rsp+336], xmm0
	movdqu XMMWORD PTR [rsp+320], xmm0
	movdqu XMMWORD PTR [rsp+304], xmm0
	movdqu XMMWORD PTR [rsp+288], xmm0
	movdqu XMMWORD PTR [rsp+272], xmm0
	movdqu XMMWORD PTR [rsp+256], xmm0
	movdqu XMMWORD PTR [rsp+240], xmm0
	movdqu XMMWORD PTR [rsp+224], xmm0
	movdqu XMMWORD PTR [rsp+208], xmm0
	movdqu XMMWORD PTR [rsp+192], xmm0
	movdqu XMMWORD PTR [rsp+176], xmm0
	movdqu XMMWORD PTR [rsp+160], xmm0
	movdqu XMMWORD PTR [rsp+144], xmm0
	movdqu XMMWORD PTR [rsp+128], xmm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+3984]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_pkcs1_encrypt_random_ifma:
	lea rsp, [rsp-1160]
	mov rax, r8
	sub rax, QWORD PTR [rsp+1184]
	sub rax, 3
	mov rsi, QWORD PTR [rsp+1192]
	mov r11, QWORD PTR [rsp+1200]
	mov QWORD PTR [rsp+64], rdi
	mov QWORD PTR [rsp+72], rdx
	mov QWORD PTR [rsp+80], rcx
	mov QWORD PTR [rsp+88], r8
	mov QWORD PTR [rsp+96], r9
	mov QWORD PTR [rsp+104], rax
	mov rdi, rsp
	add rdi, 128
	xor ecx, ecx
	xor edx, edx
	test r11, r11
	jne 20f
	jmp 21f
20:
22:
	movzx eax, BYTE PTR [rsi+rcx*1]
	add rcx, 1
	test rax, rax
	jne 23f
	jmp 24f
23:
	mov BYTE PTR [rdi+rdx*1], al
	add rdx, 1
24:
	cmp rdx, QWORD PTR [rsp+104]
	je 25f
	mov rax, r11
	sub rax, rcx
	jmp 26f
25:
	xor eax, eax
	test rax, rax
26:
	jne 22b
21:
	cmp rdx, QWORD PTR [rsp+104]
	je 27f
	mov rdi, QWORD PTR [rsp+64]
	mov r10, QWORD PTR [rsp+88]
	xor eax, eax
29:
	mov BYTE PTR [rdi], al
	add rdi, 1
	sub r10, 1
	jne 29b
	mov rdi, rsp
	add rdi, 128
	xor r10d, r10d
	mov rcx, rdx
	test rdx, rdx
	jne 210f
	jmp 211f
210:
212:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 212b
211:
	mov r10, QWORD PTR [rsp+104]
	add r10, 128
	mov r8, QWORD PTR [rsp+72]
	cmp r11, r10
	jae 213f
	xor eax, eax
	mov QWORD PTR [r8], rax
	mov r9, QWORD PTR [rsp+104]
	add r9, r11
	sub r9, rdx
	cmp r10, r9
	cmovb r9, r10
	mov QWORD PTR [r8+8], r9
	jmp 214f
213:
	mov QWORD PTR [r8], r11
	xor eax, eax
	mov QWORD PTR [r8+8], rax
	mov eax, 3
214:
	jmp 28f
27:
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rax], rcx
	xor r10d, r10d
	mov QWORD PTR [rax+8], r10
	mov rax, QWORD PTR [rsp+1176]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+1184]
	mov QWORD PTR [rsp+8], rax
	mov QWORD PTR [rsp+16], rdi
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+1208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+1216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+1224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+1232]
	mov QWORD PTR [rsp+56], rax
	mov rdi, QWORD PTR [rsp+64]
	mov rsi, QWORD PTR [rsp+88]
	mov rdx, QWORD PTR [rsp+80]
	mov rcx, QWORD PTR [rsp+88]
	mov r8, QWORD PTR [rsp+96]
	mov r9, QWORD PTR [rsp+1168]
	call {vg_rsa_pkcs1_encrypt_precomputed_ifma}
	mov r11d, 2
	sub r11d, eax
	mov rdi, rsp
	add rdi, 128
	mov rcx, QWORD PTR [rsp+104]
	xor r10d, r10d
	xor eax, eax
215:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 215b
	mov eax, r11d
28:
	lea rsp, [rsp+1160]
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm31, zmm31, zmm31
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-2288]
	vmovdqu YMMWORD PTR [rsp+2256], ymm0
	vmovdqu YMMWORD PTR [rsp+2224], ymm0
	vmovdqu YMMWORD PTR [rsp+2192], ymm0
	vmovdqu YMMWORD PTR [rsp+2160], ymm0
	vmovdqu YMMWORD PTR [rsp+2128], ymm0
	vmovdqu YMMWORD PTR [rsp+2096], ymm0
	vmovdqu YMMWORD PTR [rsp+2064], ymm0
	vmovdqu YMMWORD PTR [rsp+2032], ymm0
	vmovdqu YMMWORD PTR [rsp+2000], ymm0
	vmovdqu YMMWORD PTR [rsp+1968], ymm0
	vmovdqu YMMWORD PTR [rsp+1936], ymm0
	vmovdqu YMMWORD PTR [rsp+1904], ymm0
	vmovdqu YMMWORD PTR [rsp+1872], ymm0
	vmovdqu YMMWORD PTR [rsp+1840], ymm0
	vmovdqu YMMWORD PTR [rsp+1808], ymm0
	vmovdqu YMMWORD PTR [rsp+1776], ymm0
	vmovdqu YMMWORD PTR [rsp+1744], ymm0
	vmovdqu YMMWORD PTR [rsp+1712], ymm0
	vmovdqu YMMWORD PTR [rsp+1680], ymm0
	vmovdqu YMMWORD PTR [rsp+1648], ymm0
	vmovdqu YMMWORD PTR [rsp+1616], ymm0
	vmovdqu YMMWORD PTR [rsp+1584], ymm0
	vmovdqu YMMWORD PTR [rsp+1552], ymm0
	vmovdqu YMMWORD PTR [rsp+1520], ymm0
	vmovdqu YMMWORD PTR [rsp+1488], ymm0
	vmovdqu YMMWORD PTR [rsp+1456], ymm0
	vmovdqu YMMWORD PTR [rsp+1424], ymm0
	vmovdqu YMMWORD PTR [rsp+1392], ymm0
	vmovdqu YMMWORD PTR [rsp+1360], ymm0
	vmovdqu YMMWORD PTR [rsp+1328], ymm0
	vmovdqu YMMWORD PTR [rsp+1296], ymm0
	vmovdqu YMMWORD PTR [rsp+1264], ymm0
	vmovdqu YMMWORD PTR [rsp+1232], ymm0
	vmovdqu YMMWORD PTR [rsp+1200], ymm0
	vmovdqu YMMWORD PTR [rsp+1168], ymm0
	vmovdqu YMMWORD PTR [rsp+1136], ymm0
	vmovdqu YMMWORD PTR [rsp+1104], ymm0
	vmovdqu YMMWORD PTR [rsp+1072], ymm0
	vmovdqu YMMWORD PTR [rsp+1040], ymm0
	vmovdqu YMMWORD PTR [rsp+1008], ymm0
	vmovdqu YMMWORD PTR [rsp+976], ymm0
	vmovdqu YMMWORD PTR [rsp+944], ymm0
	vmovdqu YMMWORD PTR [rsp+912], ymm0
	vmovdqu YMMWORD PTR [rsp+880], ymm0
	vmovdqu YMMWORD PTR [rsp+848], ymm0
	vmovdqu YMMWORD PTR [rsp+816], ymm0
	vmovdqu YMMWORD PTR [rsp+784], ymm0
	vmovdqu YMMWORD PTR [rsp+752], ymm0
	vmovdqu YMMWORD PTR [rsp+720], ymm0
	vmovdqu YMMWORD PTR [rsp+688], ymm0
	vmovdqu YMMWORD PTR [rsp+656], ymm0
	vmovdqu YMMWORD PTR [rsp+624], ymm0
	vmovdqu YMMWORD PTR [rsp+592], ymm0
	vmovdqu YMMWORD PTR [rsp+560], ymm0
	vmovdqu YMMWORD PTR [rsp+528], ymm0
	vmovdqu YMMWORD PTR [rsp+496], ymm0
	vmovdqu YMMWORD PTR [rsp+464], ymm0
	vmovdqu YMMWORD PTR [rsp+432], ymm0
	vmovdqu YMMWORD PTR [rsp+400], ymm0
	vmovdqu YMMWORD PTR [rsp+368], ymm0
	vmovdqu YMMWORD PTR [rsp+336], ymm0
	vmovdqu YMMWORD PTR [rsp+304], ymm0
	vmovdqu YMMWORD PTR [rsp+272], ymm0
	vmovdqu YMMWORD PTR [rsp+240], ymm0
	vmovdqu YMMWORD PTR [rsp+208], ymm0
	vmovdqu YMMWORD PTR [rsp+176], ymm0
	vmovdqu YMMWORD PTR [rsp+144], ymm0
	vmovdqu YMMWORD PTR [rsp+112], ymm0
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+2288]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_pkcs1_encrypt_random_adx:
	lea rsp, [rsp-1160]
	mov rax, r8
	sub rax, QWORD PTR [rsp+1184]
	sub rax, 3
	mov rsi, QWORD PTR [rsp+1192]
	mov r11, QWORD PTR [rsp+1200]
	mov QWORD PTR [rsp+64], rdi
	mov QWORD PTR [rsp+72], rdx
	mov QWORD PTR [rsp+80], rcx
	mov QWORD PTR [rsp+88], r8
	mov QWORD PTR [rsp+96], r9
	mov QWORD PTR [rsp+104], rax
	mov rdi, rsp
	add rdi, 128
	xor ecx, ecx
	xor edx, edx
	test r11, r11
	jne 20f
	jmp 21f
20:
22:
	movzx eax, BYTE PTR [rsi+rcx*1]
	add rcx, 1
	test rax, rax
	jne 23f
	jmp 24f
23:
	mov BYTE PTR [rdi+rdx*1], al
	add rdx, 1
24:
	cmp rdx, QWORD PTR [rsp+104]
	je 25f
	mov rax, r11
	sub rax, rcx
	jmp 26f
25:
	xor eax, eax
	test rax, rax
26:
	jne 22b
21:
	cmp rdx, QWORD PTR [rsp+104]
	je 27f
	mov rdi, QWORD PTR [rsp+64]
	mov r10, QWORD PTR [rsp+88]
	xor eax, eax
29:
	mov BYTE PTR [rdi], al
	add rdi, 1
	sub r10, 1
	jne 29b
	mov rdi, rsp
	add rdi, 128
	xor r10d, r10d
	mov rcx, rdx
	test rdx, rdx
	jne 210f
	jmp 211f
210:
212:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 212b
211:
	mov r10, QWORD PTR [rsp+104]
	add r10, 128
	mov r8, QWORD PTR [rsp+72]
	cmp r11, r10
	jae 213f
	xor eax, eax
	mov QWORD PTR [r8], rax
	mov r9, QWORD PTR [rsp+104]
	add r9, r11
	sub r9, rdx
	cmp r10, r9
	cmovb r9, r10
	mov QWORD PTR [r8+8], r9
	jmp 214f
213:
	mov QWORD PTR [r8], r11
	xor eax, eax
	mov QWORD PTR [r8+8], rax
	mov eax, 3
214:
	jmp 28f
27:
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rax], rcx
	xor r10d, r10d
	mov QWORD PTR [rax+8], r10
	mov rax, QWORD PTR [rsp+1176]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+1184]
	mov QWORD PTR [rsp+8], rax
	mov QWORD PTR [rsp+16], rdi
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+1208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+1216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+1224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+1232]
	mov QWORD PTR [rsp+56], rax
	mov rdi, QWORD PTR [rsp+64]
	mov rsi, QWORD PTR [rsp+88]
	mov rdx, QWORD PTR [rsp+80]
	mov rcx, QWORD PTR [rsp+88]
	mov r8, QWORD PTR [rsp+96]
	mov r9, QWORD PTR [rsp+1168]
	call {vg_rsa_pkcs1_encrypt_precomputed_adx}
	mov r11d, 2
	sub r11d, eax
	mov rdi, rsp
	add rdi, 128
	mov rcx, QWORD PTR [rsp+104]
	xor r10d, r10d
	xor eax, eax
215:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 215b
	mov eax, r11d
28:
	lea rsp, [rsp+1160]
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-2288]
	movdqu XMMWORD PTR [rsp+2272], xmm0
	movdqu XMMWORD PTR [rsp+2256], xmm0
	movdqu XMMWORD PTR [rsp+2240], xmm0
	movdqu XMMWORD PTR [rsp+2224], xmm0
	movdqu XMMWORD PTR [rsp+2208], xmm0
	movdqu XMMWORD PTR [rsp+2192], xmm0
	movdqu XMMWORD PTR [rsp+2176], xmm0
	movdqu XMMWORD PTR [rsp+2160], xmm0
	movdqu XMMWORD PTR [rsp+2144], xmm0
	movdqu XMMWORD PTR [rsp+2128], xmm0
	movdqu XMMWORD PTR [rsp+2112], xmm0
	movdqu XMMWORD PTR [rsp+2096], xmm0
	movdqu XMMWORD PTR [rsp+2080], xmm0
	movdqu XMMWORD PTR [rsp+2064], xmm0
	movdqu XMMWORD PTR [rsp+2048], xmm0
	movdqu XMMWORD PTR [rsp+2032], xmm0
	movdqu XMMWORD PTR [rsp+2016], xmm0
	movdqu XMMWORD PTR [rsp+2000], xmm0
	movdqu XMMWORD PTR [rsp+1984], xmm0
	movdqu XMMWORD PTR [rsp+1968], xmm0
	movdqu XMMWORD PTR [rsp+1952], xmm0
	movdqu XMMWORD PTR [rsp+1936], xmm0
	movdqu XMMWORD PTR [rsp+1920], xmm0
	movdqu XMMWORD PTR [rsp+1904], xmm0
	movdqu XMMWORD PTR [rsp+1888], xmm0
	movdqu XMMWORD PTR [rsp+1872], xmm0
	movdqu XMMWORD PTR [rsp+1856], xmm0
	movdqu XMMWORD PTR [rsp+1840], xmm0
	movdqu XMMWORD PTR [rsp+1824], xmm0
	movdqu XMMWORD PTR [rsp+1808], xmm0
	movdqu XMMWORD PTR [rsp+1792], xmm0
	movdqu XMMWORD PTR [rsp+1776], xmm0
	movdqu XMMWORD PTR [rsp+1760], xmm0
	movdqu XMMWORD PTR [rsp+1744], xmm0
	movdqu XMMWORD PTR [rsp+1728], xmm0
	movdqu XMMWORD PTR [rsp+1712], xmm0
	movdqu XMMWORD PTR [rsp+1696], xmm0
	movdqu XMMWORD PTR [rsp+1680], xmm0
	movdqu XMMWORD PTR [rsp+1664], xmm0
	movdqu XMMWORD PTR [rsp+1648], xmm0
	movdqu XMMWORD PTR [rsp+1632], xmm0
	movdqu XMMWORD PTR [rsp+1616], xmm0
	movdqu XMMWORD PTR [rsp+1600], xmm0
	movdqu XMMWORD PTR [rsp+1584], xmm0
	movdqu XMMWORD PTR [rsp+1568], xmm0
	movdqu XMMWORD PTR [rsp+1552], xmm0
	movdqu XMMWORD PTR [rsp+1536], xmm0
	movdqu XMMWORD PTR [rsp+1520], xmm0
	movdqu XMMWORD PTR [rsp+1504], xmm0
	movdqu XMMWORD PTR [rsp+1488], xmm0
	movdqu XMMWORD PTR [rsp+1472], xmm0
	movdqu XMMWORD PTR [rsp+1456], xmm0
	movdqu XMMWORD PTR [rsp+1440], xmm0
	movdqu XMMWORD PTR [rsp+1424], xmm0
	movdqu XMMWORD PTR [rsp+1408], xmm0
	movdqu XMMWORD PTR [rsp+1392], xmm0
	movdqu XMMWORD PTR [rsp+1376], xmm0
	movdqu XMMWORD PTR [rsp+1360], xmm0
	movdqu XMMWORD PTR [rsp+1344], xmm0
	movdqu XMMWORD PTR [rsp+1328], xmm0
	movdqu XMMWORD PTR [rsp+1312], xmm0
	movdqu XMMWORD PTR [rsp+1296], xmm0
	movdqu XMMWORD PTR [rsp+1280], xmm0
	movdqu XMMWORD PTR [rsp+1264], xmm0
	movdqu XMMWORD PTR [rsp+1248], xmm0
	movdqu XMMWORD PTR [rsp+1232], xmm0
	movdqu XMMWORD PTR [rsp+1216], xmm0
	movdqu XMMWORD PTR [rsp+1200], xmm0
	movdqu XMMWORD PTR [rsp+1184], xmm0
	movdqu XMMWORD PTR [rsp+1168], xmm0
	movdqu XMMWORD PTR [rsp+1152], xmm0
	movdqu XMMWORD PTR [rsp+1136], xmm0
	movdqu XMMWORD PTR [rsp+1120], xmm0
	movdqu XMMWORD PTR [rsp+1104], xmm0
	movdqu XMMWORD PTR [rsp+1088], xmm0
	movdqu XMMWORD PTR [rsp+1072], xmm0
	movdqu XMMWORD PTR [rsp+1056], xmm0
	movdqu XMMWORD PTR [rsp+1040], xmm0
	movdqu XMMWORD PTR [rsp+1024], xmm0
	movdqu XMMWORD PTR [rsp+1008], xmm0
	movdqu XMMWORD PTR [rsp+992], xmm0
	movdqu XMMWORD PTR [rsp+976], xmm0
	movdqu XMMWORD PTR [rsp+960], xmm0
	movdqu XMMWORD PTR [rsp+944], xmm0
	movdqu XMMWORD PTR [rsp+928], xmm0
	movdqu XMMWORD PTR [rsp+912], xmm0
	movdqu XMMWORD PTR [rsp+896], xmm0
	movdqu XMMWORD PTR [rsp+880], xmm0
	movdqu XMMWORD PTR [rsp+864], xmm0
	movdqu XMMWORD PTR [rsp+848], xmm0
	movdqu XMMWORD PTR [rsp+832], xmm0
	movdqu XMMWORD PTR [rsp+816], xmm0
	movdqu XMMWORD PTR [rsp+800], xmm0
	movdqu XMMWORD PTR [rsp+784], xmm0
	movdqu XMMWORD PTR [rsp+768], xmm0
	movdqu XMMWORD PTR [rsp+752], xmm0
	movdqu XMMWORD PTR [rsp+736], xmm0
	movdqu XMMWORD PTR [rsp+720], xmm0
	movdqu XMMWORD PTR [rsp+704], xmm0
	movdqu XMMWORD PTR [rsp+688], xmm0
	movdqu XMMWORD PTR [rsp+672], xmm0
	movdqu XMMWORD PTR [rsp+656], xmm0
	movdqu XMMWORD PTR [rsp+640], xmm0
	movdqu XMMWORD PTR [rsp+624], xmm0
	movdqu XMMWORD PTR [rsp+608], xmm0
	movdqu XMMWORD PTR [rsp+592], xmm0
	movdqu XMMWORD PTR [rsp+576], xmm0
	movdqu XMMWORD PTR [rsp+560], xmm0
	movdqu XMMWORD PTR [rsp+544], xmm0
	movdqu XMMWORD PTR [rsp+528], xmm0
	movdqu XMMWORD PTR [rsp+512], xmm0
	movdqu XMMWORD PTR [rsp+496], xmm0
	movdqu XMMWORD PTR [rsp+480], xmm0
	movdqu XMMWORD PTR [rsp+464], xmm0
	movdqu XMMWORD PTR [rsp+448], xmm0
	movdqu XMMWORD PTR [rsp+432], xmm0
	movdqu XMMWORD PTR [rsp+416], xmm0
	movdqu XMMWORD PTR [rsp+400], xmm0
	movdqu XMMWORD PTR [rsp+384], xmm0
	movdqu XMMWORD PTR [rsp+368], xmm0
	movdqu XMMWORD PTR [rsp+352], xmm0
	movdqu XMMWORD PTR [rsp+336], xmm0
	movdqu XMMWORD PTR [rsp+320], xmm0
	movdqu XMMWORD PTR [rsp+304], xmm0
	movdqu XMMWORD PTR [rsp+288], xmm0
	movdqu XMMWORD PTR [rsp+272], xmm0
	movdqu XMMWORD PTR [rsp+256], xmm0
	movdqu XMMWORD PTR [rsp+240], xmm0
	movdqu XMMWORD PTR [rsp+224], xmm0
	movdqu XMMWORD PTR [rsp+208], xmm0
	movdqu XMMWORD PTR [rsp+192], xmm0
	movdqu XMMWORD PTR [rsp+176], xmm0
	movdqu XMMWORD PTR [rsp+160], xmm0
	movdqu XMMWORD PTR [rsp+144], xmm0
	movdqu XMMWORD PTR [rsp+128], xmm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+2288]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_rsa_pkcs1_encrypt_random:
	lea rsp, [rsp-1160]
	mov rax, r8
	sub rax, QWORD PTR [rsp+1184]
	sub rax, 3
	mov rsi, QWORD PTR [rsp+1192]
	mov r11, QWORD PTR [rsp+1200]
	mov QWORD PTR [rsp+64], rdi
	mov QWORD PTR [rsp+72], rdx
	mov QWORD PTR [rsp+80], rcx
	mov QWORD PTR [rsp+88], r8
	mov QWORD PTR [rsp+96], r9
	mov QWORD PTR [rsp+104], rax
	mov rdi, rsp
	add rdi, 128
	xor ecx, ecx
	xor edx, edx
	test r11, r11
	jne 20f
	jmp 21f
20:
22:
	movzx eax, BYTE PTR [rsi+rcx*1]
	add rcx, 1
	test rax, rax
	jne 23f
	jmp 24f
23:
	mov BYTE PTR [rdi+rdx*1], al
	add rdx, 1
24:
	cmp rdx, QWORD PTR [rsp+104]
	je 25f
	mov rax, r11
	sub rax, rcx
	jmp 26f
25:
	xor eax, eax
	test rax, rax
26:
	jne 22b
21:
	cmp rdx, QWORD PTR [rsp+104]
	je 27f
	mov rdi, QWORD PTR [rsp+64]
	mov r10, QWORD PTR [rsp+88]
	xor eax, eax
29:
	mov BYTE PTR [rdi], al
	add rdi, 1
	sub r10, 1
	jne 29b
	mov rdi, rsp
	add rdi, 128
	xor r10d, r10d
	mov rcx, rdx
	test rdx, rdx
	jne 210f
	jmp 211f
210:
212:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 212b
211:
	mov r10, QWORD PTR [rsp+104]
	add r10, 128
	mov r8, QWORD PTR [rsp+72]
	cmp r11, r10
	jae 213f
	xor eax, eax
	mov QWORD PTR [r8], rax
	mov r9, QWORD PTR [rsp+104]
	add r9, r11
	sub r9, rdx
	cmp r10, r9
	cmovb r9, r10
	mov QWORD PTR [r8+8], r9
	jmp 214f
213:
	mov QWORD PTR [r8], r11
	xor eax, eax
	mov QWORD PTR [r8+8], rax
	mov eax, 3
214:
	jmp 28f
27:
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rax], rcx
	xor r10d, r10d
	mov QWORD PTR [rax+8], r10
	mov rax, QWORD PTR [rsp+1176]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+1184]
	mov QWORD PTR [rsp+8], rax
	mov QWORD PTR [rsp+16], rdi
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+1208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+1216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+1224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+1232]
	mov QWORD PTR [rsp+56], rax
	mov rdi, QWORD PTR [rsp+64]
	mov rsi, QWORD PTR [rsp+88]
	mov rdx, QWORD PTR [rsp+80]
	mov rcx, QWORD PTR [rsp+88]
	mov r8, QWORD PTR [rsp+96]
	mov r9, QWORD PTR [rsp+1168]
	call {vg_rsa_pkcs1_encrypt_precomputed}
	mov r11d, 2
	sub r11d, eax
	mov rdi, rsp
	add rdi, 128
	mov rcx, QWORD PTR [rsp+104]
	xor r10d, r10d
	xor eax, eax
215:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 215b
	mov eax, r11d
28:
	lea rsp, [rsp+1160]
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp-2288]
	movdqu XMMWORD PTR [rsp+2272], xmm0
	movdqu XMMWORD PTR [rsp+2256], xmm0
	movdqu XMMWORD PTR [rsp+2240], xmm0
	movdqu XMMWORD PTR [rsp+2224], xmm0
	movdqu XMMWORD PTR [rsp+2208], xmm0
	movdqu XMMWORD PTR [rsp+2192], xmm0
	movdqu XMMWORD PTR [rsp+2176], xmm0
	movdqu XMMWORD PTR [rsp+2160], xmm0
	movdqu XMMWORD PTR [rsp+2144], xmm0
	movdqu XMMWORD PTR [rsp+2128], xmm0
	movdqu XMMWORD PTR [rsp+2112], xmm0
	movdqu XMMWORD PTR [rsp+2096], xmm0
	movdqu XMMWORD PTR [rsp+2080], xmm0
	movdqu XMMWORD PTR [rsp+2064], xmm0
	movdqu XMMWORD PTR [rsp+2048], xmm0
	movdqu XMMWORD PTR [rsp+2032], xmm0
	movdqu XMMWORD PTR [rsp+2016], xmm0
	movdqu XMMWORD PTR [rsp+2000], xmm0
	movdqu XMMWORD PTR [rsp+1984], xmm0
	movdqu XMMWORD PTR [rsp+1968], xmm0
	movdqu XMMWORD PTR [rsp+1952], xmm0
	movdqu XMMWORD PTR [rsp+1936], xmm0
	movdqu XMMWORD PTR [rsp+1920], xmm0
	movdqu XMMWORD PTR [rsp+1904], xmm0
	movdqu XMMWORD PTR [rsp+1888], xmm0
	movdqu XMMWORD PTR [rsp+1872], xmm0
	movdqu XMMWORD PTR [rsp+1856], xmm0
	movdqu XMMWORD PTR [rsp+1840], xmm0
	movdqu XMMWORD PTR [rsp+1824], xmm0
	movdqu XMMWORD PTR [rsp+1808], xmm0
	movdqu XMMWORD PTR [rsp+1792], xmm0
	movdqu XMMWORD PTR [rsp+1776], xmm0
	movdqu XMMWORD PTR [rsp+1760], xmm0
	movdqu XMMWORD PTR [rsp+1744], xmm0
	movdqu XMMWORD PTR [rsp+1728], xmm0
	movdqu XMMWORD PTR [rsp+1712], xmm0
	movdqu XMMWORD PTR [rsp+1696], xmm0
	movdqu XMMWORD PTR [rsp+1680], xmm0
	movdqu XMMWORD PTR [rsp+1664], xmm0
	movdqu XMMWORD PTR [rsp+1648], xmm0
	movdqu XMMWORD PTR [rsp+1632], xmm0
	movdqu XMMWORD PTR [rsp+1616], xmm0
	movdqu XMMWORD PTR [rsp+1600], xmm0
	movdqu XMMWORD PTR [rsp+1584], xmm0
	movdqu XMMWORD PTR [rsp+1568], xmm0
	movdqu XMMWORD PTR [rsp+1552], xmm0
	movdqu XMMWORD PTR [rsp+1536], xmm0
	movdqu XMMWORD PTR [rsp+1520], xmm0
	movdqu XMMWORD PTR [rsp+1504], xmm0
	movdqu XMMWORD PTR [rsp+1488], xmm0
	movdqu XMMWORD PTR [rsp+1472], xmm0
	movdqu XMMWORD PTR [rsp+1456], xmm0
	movdqu XMMWORD PTR [rsp+1440], xmm0
	movdqu XMMWORD PTR [rsp+1424], xmm0
	movdqu XMMWORD PTR [rsp+1408], xmm0
	movdqu XMMWORD PTR [rsp+1392], xmm0
	movdqu XMMWORD PTR [rsp+1376], xmm0
	movdqu XMMWORD PTR [rsp+1360], xmm0
	movdqu XMMWORD PTR [rsp+1344], xmm0
	movdqu XMMWORD PTR [rsp+1328], xmm0
	movdqu XMMWORD PTR [rsp+1312], xmm0
	movdqu XMMWORD PTR [rsp+1296], xmm0
	movdqu XMMWORD PTR [rsp+1280], xmm0
	movdqu XMMWORD PTR [rsp+1264], xmm0
	movdqu XMMWORD PTR [rsp+1248], xmm0
	movdqu XMMWORD PTR [rsp+1232], xmm0
	movdqu XMMWORD PTR [rsp+1216], xmm0
	movdqu XMMWORD PTR [rsp+1200], xmm0
	movdqu XMMWORD PTR [rsp+1184], xmm0
	movdqu XMMWORD PTR [rsp+1168], xmm0
	movdqu XMMWORD PTR [rsp+1152], xmm0
	movdqu XMMWORD PTR [rsp+1136], xmm0
	movdqu XMMWORD PTR [rsp+1120], xmm0
	movdqu XMMWORD PTR [rsp+1104], xmm0
	movdqu XMMWORD PTR [rsp+1088], xmm0
	movdqu XMMWORD PTR [rsp+1072], xmm0
	movdqu XMMWORD PTR [rsp+1056], xmm0
	movdqu XMMWORD PTR [rsp+1040], xmm0
	movdqu XMMWORD PTR [rsp+1024], xmm0
	movdqu XMMWORD PTR [rsp+1008], xmm0
	movdqu XMMWORD PTR [rsp+992], xmm0
	movdqu XMMWORD PTR [rsp+976], xmm0
	movdqu XMMWORD PTR [rsp+960], xmm0
	movdqu XMMWORD PTR [rsp+944], xmm0
	movdqu XMMWORD PTR [rsp+928], xmm0
	movdqu XMMWORD PTR [rsp+912], xmm0
	movdqu XMMWORD PTR [rsp+896], xmm0
	movdqu XMMWORD PTR [rsp+880], xmm0
	movdqu XMMWORD PTR [rsp+864], xmm0
	movdqu XMMWORD PTR [rsp+848], xmm0
	movdqu XMMWORD PTR [rsp+832], xmm0
	movdqu XMMWORD PTR [rsp+816], xmm0
	movdqu XMMWORD PTR [rsp+800], xmm0
	movdqu XMMWORD PTR [rsp+784], xmm0
	movdqu XMMWORD PTR [rsp+768], xmm0
	movdqu XMMWORD PTR [rsp+752], xmm0
	movdqu XMMWORD PTR [rsp+736], xmm0
	movdqu XMMWORD PTR [rsp+720], xmm0
	movdqu XMMWORD PTR [rsp+704], xmm0
	movdqu XMMWORD PTR [rsp+688], xmm0
	movdqu XMMWORD PTR [rsp+672], xmm0
	movdqu XMMWORD PTR [rsp+656], xmm0
	movdqu XMMWORD PTR [rsp+640], xmm0
	movdqu XMMWORD PTR [rsp+624], xmm0
	movdqu XMMWORD PTR [rsp+608], xmm0
	movdqu XMMWORD PTR [rsp+592], xmm0
	movdqu XMMWORD PTR [rsp+576], xmm0
	movdqu XMMWORD PTR [rsp+560], xmm0
	movdqu XMMWORD PTR [rsp+544], xmm0
	movdqu XMMWORD PTR [rsp+528], xmm0
	movdqu XMMWORD PTR [rsp+512], xmm0
	movdqu XMMWORD PTR [rsp+496], xmm0
	movdqu XMMWORD PTR [rsp+480], xmm0
	movdqu XMMWORD PTR [rsp+464], xmm0
	movdqu XMMWORD PTR [rsp+448], xmm0
	movdqu XMMWORD PTR [rsp+432], xmm0
	movdqu XMMWORD PTR [rsp+416], xmm0
	movdqu XMMWORD PTR [rsp+400], xmm0
	movdqu XMMWORD PTR [rsp+384], xmm0
	movdqu XMMWORD PTR [rsp+368], xmm0
	movdqu XMMWORD PTR [rsp+352], xmm0
	movdqu XMMWORD PTR [rsp+336], xmm0
	movdqu XMMWORD PTR [rsp+320], xmm0
	movdqu XMMWORD PTR [rsp+304], xmm0
	movdqu XMMWORD PTR [rsp+288], xmm0
	movdqu XMMWORD PTR [rsp+272], xmm0
	movdqu XMMWORD PTR [rsp+256], xmm0
	movdqu XMMWORD PTR [rsp+240], xmm0
	movdqu XMMWORD PTR [rsp+224], xmm0
	movdqu XMMWORD PTR [rsp+208], xmm0
	movdqu XMMWORD PTR [rsp+192], xmm0
	movdqu XMMWORD PTR [rsp+176], xmm0
	movdqu XMMWORD PTR [rsp+160], xmm0
	movdqu XMMWORD PTR [rsp+144], xmm0
	movdqu XMMWORD PTR [rsp+128], xmm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	lea rsp, [rsp+2288]
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6
