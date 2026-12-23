// The functions of `src/internal/vg_p384_mul_base_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_base_ifma:
	mov QWORD PTR [rdi+1456], rbx
	mov QWORD PTR [rdi+1464], rbp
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
	movabs rax, 4611756387171549184
	mov QWORD PTR [rdi+1760], rax
	mov QWORD PTR [rdi+1768], rax
	mov QWORD PTR [rdi+1776], rax
	mov QWORD PTR [rdi+1784], rax
	movabs rax, 4611686018427371520
	mov QWORD PTR [rdi+1792], rax
	mov QWORD PTR [rdi+1800], rax
	mov QWORD PTR [rdi+1808], rax
	mov QWORD PTR [rdi+1816], rax
	movabs rax, 4611615649683177472
	mov QWORD PTR [rdi+1824], rax
	mov QWORD PTR [rdi+1832], rax
	mov QWORD PTR [rdi+1840], rax
	mov QWORD PTR [rdi+1848], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+1856], rax
	mov QWORD PTR [rdi+1864], rax
	mov QWORD PTR [rdi+1872], rax
	mov QWORD PTR [rdi+1880], rax
	xor eax, eax
	mov QWORD PTR [rdi+1888], rax
	mov QWORD PTR [rdi+1896], rax
	mov rax, -1
	mov QWORD PTR [rdi+1904], rax
	xor eax, eax
	mov QWORD PTR [rdi+1912], rax
	mov QWORD PTR [rdi+1920], rax
	mov QWORD PTR [rdi+1928], rax
	mov rax, -1
	mov QWORD PTR [rdi+1936], rax
	mov QWORD PTR [rdi+1944], rax
	xor eax, eax
	mov QWORD PTR [rdi+1952], rax
	mov QWORD PTR [rdi+1960], rax
	movabs rax, -9187342138168278912
	mov QWORD PTR [rdi+1968], rax
	movabs rax, -9187333307715518336
	mov QWORD PTR [rdi+1976], rax
	movabs rax, -9187342138168278912
	mov QWORD PTR [rdi+1984], rax
	movabs rax, -9187333307715518336
	mov QWORD PTR [rdi+1992], rax
	mov r10, rdi
	add r10, 1760
	lea r9, {VG_P384_COMB8}
	mov r11, rdi
	add r11, 1696
	add rdi, 2240
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 0
	mov rbx, r11
	add rbx, 0
	mov rcx, rdi
	add rcx, 0
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 4096
	mov rbx, r11
	add rbx, 6
	mov rcx, rdi
	add rcx, 256
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	mov rbx, rdi
	add rbx, 0
	mov rdx, rdi
	add rdx, 256
	mov r8, rdi
	add r8, 512
	mov eax, 8
20:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 20b
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 8192
	mov rbx, r11
	add rbx, 12
	mov rcx, rdi
	add rcx, 768
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 12288
	mov rbx, r11
	add rbx, 18
	mov rcx, rdi
	add rcx, 1024
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	mov rbx, rdi
	add rbx, 768
	mov rdx, rdi
	add rdx, 1024
	mov r8, rdi
	add r8, 1280
	mov eax, 8
21:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 21b
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 16384
	mov rbx, r11
	add rbx, 24
	mov rcx, rdi
	add rcx, 1536
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 20480
	mov rbx, r11
	add rbx, 30
	mov rcx, rdi
	add rcx, 1792
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	mov rbx, rdi
	add rbx, 1536
	mov rdx, rdi
	add rdx, 1792
	mov r8, rdi
	add r8, 2048
	mov eax, 8
22:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 22b
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 24576
	mov rbx, r11
	add rbx, 36
	mov rcx, rdi
	add rcx, 2304
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 28672
	mov rbx, r11
	add rbx, 42
	mov rcx, rdi
	add rcx, 2560
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	mov rbx, rdi
	add rbx, 2304
	mov rdx, rdi
	add rdx, 2560
	mov r8, rdi
	add r8, 2816
	mov eax, 8
23:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 23b
	mov rbx, rdi
	add rbx, 2304
	mov rdx, rdi
	add rdx, 2560
	mov r8, rdi
	add r8, 3072
	mov eax, 8
24:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 24b
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 2304
	mov r8, rdi
	add r8, 2304
	mov eax, 8
25:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 25b
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 24576
	mov rbx, r11
	add rbx, 36
	mov rcx, rdi
	add rcx, 2560
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm18, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm19, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm20, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm21, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm22, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm23, ZMMWORD PTR [r8+704]
	vmovdqu64 zmm24, ZMMWORD PTR [r8+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r8+832]
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm18, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm19, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm20, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm21, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3072]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3136]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3200]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3264]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm22, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3328]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3392]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3520]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm23, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3584]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3648]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3712]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3776]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm24, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3840]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3904]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3968]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+4032]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm25, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 28672
	mov rbx, r11
	add rbx, 42
	mov rcx, rdi
	add rcx, 3328
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm18, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm19, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm20, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm21, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm22, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm23, ZMMWORD PTR [r8+704]
	vmovdqu64 zmm24, ZMMWORD PTR [r8+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r8+832]
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm18, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm19, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm20, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm21, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3072]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3136]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3200]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3264]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm22, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3328]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3392]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3520]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm23, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3584]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3648]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3712]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3776]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm24, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3840]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3904]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3968]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+4032]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm25, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 3328
	mov r8, rdi
	add r8, 3584
	mov eax, 8
26:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 26b
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 2560
	mov r8, rdi
	add r8, 2560
	mov eax, 8
27:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 27b
	mov rbx, rdi
	add rbx, 1536
	mov rdx, rdi
	add rdx, 1792
	mov r8, rdi
	add r8, 3328
	mov eax, 8
28:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 28b
	mov rbx, rdi
	add rbx, 1280
	mov rdx, rdi
	add rdx, 512
	mov rcx, rdi
	add rcx, 3328
	mov r8, rdi
	add r8, 3072
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 1280
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 2048
	mov rdx, rdi
	add rdx, 3328
	mov rcx, rdi
	add rcx, 3072
	mov r8, rdi
	add r8, 3328
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 3072
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 2816
	mov rdx, rdi
	add rdx, 3328
	mov rcx, rdi
	add rcx, 3584
	mov r8, rdi
	add r8, 3328
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 3584
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 3328
	mov rcx, rdi
	add rcx, 3584
	mov r8, rdi
	add r8, 3584
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 2816
	mov rdx, rdi
	add rdx, 2048
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 2816
	mov rdx, rdi
	add rdx, 3328
	mov rcx, rdi
	add rcx, 2304
	mov r8, rdi
	add r8, 2816
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 2304
	mov rdx, rdi
	add rdx, 3840
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 3840
	mov rdx, rdi
	add rdx, 2048
	mov r8, rdi
	add r8, 2048
	mov eax, 8
29:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 29b
	mov rbx, rdi
	add rbx, 3840
	mov rdx, rdi
	add rdx, 2048
	mov r8, rdi
	add r8, 3840
	mov eax, 8
210:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 210b
	mov rbx, rdi
	add rbx, 3584
	mov rdx, rdi
	add rdx, 3840
	mov rcx, rdi
	add rcx, 2560
	mov r8, rdi
	add r8, 2304
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 3840
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 3840
	mov rdx, rdi
	add rdx, 2560
	mov r8, rdi
	add r8, 2560
	mov eax, 8
211:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 211b
	mov rbx, rdi
	add rbx, 1792
	mov rdx, rdi
	add rdx, 1536
	mov r8, rdi
	add r8, 1536
	mov eax, 8
212:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 212b
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 16384
	mov rbx, r11
	add rbx, 24
	mov rcx, rdi
	add rcx, 1792
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm18, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm19, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm20, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm21, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm22, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm23, ZMMWORD PTR [r8+704]
	vmovdqu64 zmm24, ZMMWORD PTR [r8+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r8+832]
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm18, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm19, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm20, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm21, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3072]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3136]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3200]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3264]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm22, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3328]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3392]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3520]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm23, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3584]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3648]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3712]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3776]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm24, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3840]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3904]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3968]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+4032]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm25, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 20480
	mov rbx, r11
	add rbx, 30
	mov rcx, rdi
	add rcx, 3840
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm18, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm19, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm20, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm21, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm22, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm23, ZMMWORD PTR [r8+704]
	vmovdqu64 zmm24, ZMMWORD PTR [r8+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r8+832]
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm18, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm19, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm20, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm21, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3072]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3136]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3200]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3264]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm22, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3328]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3392]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3520]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm23, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3584]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3648]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3712]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3776]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm24, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3840]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3904]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3968]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+4032]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm25, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	mov rbx, rdi
	add rbx, 1792
	mov rdx, rdi
	add rdx, 3840
	mov r8, rdi
	add r8, 3584
	mov eax, 8
213:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 213b
	mov rbx, rdi
	add rbx, 1536
	mov rdx, rdi
	add rdx, 2816
	mov rcx, rdi
	add rcx, 3584
	mov r8, rdi
	add r8, 3072
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 3072
	mov rdx, rdi
	add rdx, 3584
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 3840
	mov rdx, rdi
	add rdx, 1792
	mov r8, rdi
	add r8, 1792
	mov eax, 8
214:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 214b
	mov rbx, rdi
	add rbx, 3584
	mov rdx, rdi
	add rdx, 3584
	mov rcx, rdi
	add rcx, 1792
	mov r8, rdi
	add r8, 2304
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 1792
	mov rdx, rdi
	add rdx, 3840
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 3072
	mov rdx, rdi
	add rdx, 1792
	mov r8, rdi
	add r8, 1792
	mov eax, 8
215:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 215b
	mov rbx, rdi
	add rbx, 3072
	mov rdx, rdi
	add rdx, 1792
	mov r8, rdi
	add r8, 3072
	mov eax, 8
216:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 216b
	mov rbx, rdi
	add rbx, 3584
	mov rdx, rdi
	add rdx, 3072
	mov rcx, rdi
	add rcx, 1280
	mov r8, rdi
	add r8, 512
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 512
	mov rdx, rdi
	add rdx, 3072
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 3840
	mov rdx, rdi
	add rdx, 512
	mov r8, rdi
	add r8, 512
	mov eax, 8
217:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 217b
	mov rbx, rdi
	add rbx, 768
	mov rdx, rdi
	add rdx, 1024
	mov r8, rdi
	add r8, 3840
	mov eax, 8
218:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 218b
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 768
	mov r8, rdi
	add r8, 768
	mov eax, 8
219:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 219b
	mov rbx, rdi
	add rbx, 3840
	mov rdx, rdi
	add rdx, 1280
	mov rcx, rdi
	add rcx, 768
	mov r8, rdi
	add r8, 2816
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 768
	mov rdx, rdi
	add rdx, 1280
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 8192
	mov rbx, r11
	add rbx, 12
	mov rcx, rdi
	add rcx, 3840
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm18, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm19, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm20, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm21, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm22, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm23, ZMMWORD PTR [r8+704]
	vmovdqu64 zmm24, ZMMWORD PTR [r8+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r8+832]
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm18, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm19, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm20, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm21, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3072]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3136]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3200]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3264]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm22, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3328]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3392]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3520]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm23, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3584]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3648]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3712]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3776]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm24, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3840]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3904]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3968]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+4032]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm25, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 12288
	mov rbx, r11
	add rbx, 18
	mov rcx, rdi
	add rcx, 1024
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm18, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm19, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm20, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm21, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm22, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm23, ZMMWORD PTR [r8+704]
	vmovdqu64 zmm24, ZMMWORD PTR [r8+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r8+832]
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm18, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm19, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm20, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm21, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3072]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3136]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3200]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3264]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm22, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3328]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3392]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3520]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm23, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3584]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3648]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3712]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3776]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm24, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3840]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3904]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3968]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+4032]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm25, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	mov rbx, rdi
	add rbx, 3840
	mov rdx, rdi
	add rdx, 1024
	mov r8, rdi
	add r8, 3584
	mov eax, 8
220:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 220b
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 3840
	mov r8, rdi
	add r8, 3840
	mov eax, 8
221:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 221b
	mov rbx, rdi
	add rbx, 3584
	mov rdx, rdi
	add rdx, 3072
	mov rcx, rdi
	add rcx, 3840
	mov r8, rdi
	add r8, 2304
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 3840
	mov rdx, rdi
	add rdx, 3072
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 256
	mov rdx, rdi
	add rdx, 0
	mov r8, rdi
	add r8, 0
	mov eax, 8
222:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 222b
	mov rbx, rdi
	add rbx, 3840
	mov rdx, rdi
	add rdx, 3840
	mov rcx, rdi
	add rcx, 0
	mov r8, rdi
	add r8, 2816
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 2816
	mov rdx, rdi
	add rdx, 0
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 1280
	mov rdx, rdi
	add rdx, 2816
	mov r8, rdi
	add r8, 2816
	mov eax, 8
223:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 223b
	mov rbx, rdi
	add rbx, 1280
	mov rdx, rdi
	add rdx, 2816
	mov r8, rdi
	add r8, 1280
	mov eax, 8
224:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 224b
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 0
	mov rbx, r11
	add rbx, 0
	mov rcx, rdi
	add rcx, 256
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm18, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm19, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm20, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm21, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm22, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm23, ZMMWORD PTR [r8+704]
	vmovdqu64 zmm24, ZMMWORD PTR [r8+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r8+832]
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm18, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm19, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm20, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm21, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3072]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3136]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3200]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3264]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm22, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3328]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3392]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3520]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm23, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3584]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3648]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3712]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3776]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm24, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3840]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3904]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3968]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+4032]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm25, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 4096
	mov rbx, r11
	add rbx, 6
	mov rcx, rdi
	add rcx, 3584
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm18, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm19, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm20, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm21, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm22, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm23, ZMMWORD PTR [r8+704]
	vmovdqu64 zmm24, ZMMWORD PTR [r8+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r8+832]
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm18, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm19, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+32], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm20, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+64], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm21, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+96], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3072]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3136]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3200]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3264]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm22, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+128], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3328]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3392]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3520]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm23, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+160], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3584]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3648]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3712]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3776]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm24, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+192], zmm0, 1
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3840]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3904]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3968]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+4032]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm25, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vextracti64x4 YMMWORD PTR [rcx+224], zmm0, 1
	mov rbx, rdi
	add rbx, 256
	mov rdx, rdi
	add rdx, 3584
	mov r8, rdi
	add r8, 1024
	mov eax, 8
225:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 225b
	mov rbx, rdi
	add rbx, 3840
	mov rdx, rdi
	add rdx, 1280
	mov rcx, rdi
	add rcx, 1024
	mov r8, rdi
	add r8, 768
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 768
	mov rdx, rdi
	add rdx, 1024
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 3072
	mov rdx, rdi
	add rdx, 768
	mov r8, rdi
	add r8, 768
	mov eax, 8
226:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 226b
	mov rbx, rdi
	add rbx, 3584
	mov rdx, rdi
	add rdx, 256
	mov r8, rdi
	add r8, 256
	mov eax, 8
227:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 227b
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 1024
	mov rcx, rdi
	add rcx, 256
	mov r8, rdi
	add r8, 2304
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 2304
	mov rdx, rdi
	add rdx, 256
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 0
	mov rdx, rdi
	add rdx, 2304
	mov r8, rdi
	add r8, 2304
	mov eax, 8
228:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 228b
	mov rbx, rdi
	add rbx, 0
	mov rdx, rdi
	add rdx, 2304
	mov r8, rdi
	add r8, 0
	mov eax, 8
229:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 229b
	mov rbx, rdi
	add rbx, 2304
	mov rdx, rdi
	add rdx, 2816
	mov r8, rdi
	add r8, 3584
	mov eax, 8
230:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 230b
	mov rbx, rdi
	add rbx, 1792
	mov rdx, rdi
	add rdx, 2048
	mov r8, rdi
	add r8, 3072
	mov eax, 8
231:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 231b
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 0
	mov rcx, rdi
	add rcx, 3072
	mov r8, rdi
	add r8, 3584
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 3072
	mov rdx, rdi
	add rdx, 0
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 256
	mov rdx, rdi
	add rdx, 3072
	mov r8, rdi
	add r8, 3072
	mov eax, 8
232:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 232b
	mov rbx, rdi
	add rbx, 0
	mov r8, rdi
	add r8, 256
	mov eax, 8
233:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpsllq ymm17, ymm16, 1
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 233b
	mov rbx, rdi
	add rbx, 1792
	mov rdx, rdi
	add rdx, 2048
	mov r8, rdi
	add r8, 1024
	mov eax, 8
234:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 234b
	mov rbx, rdi
	add rbx, 2048
	mov rdx, rdi
	add rdx, 1792
	mov r8, rdi
	add r8, 1792
	mov eax, 8
235:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 235b
	mov rbx, rdi
	add rbx, 512
	mov rdx, rdi
	add rdx, 2560
	mov r8, rdi
	add r8, 2048
	mov eax, 8
236:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 236b
	mov rbx, rdi
	add rbx, 256
	mov rdx, rdi
	add rdx, 256
	mov rcx, rdi
	add rcx, 2048
	mov r8, rdi
	add r8, 3584
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 3584
	mov rdx, rdi
	add rdx, 2048
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 3584
	mov rdx, rdi
	add rdx, 0
	mov rcx, rdi
	add rcx, 1792
	mov r8, rdi
	add r8, 3584
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 1792
	mov rdx, rdi
	add rdx, 256
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 512
	mov r8, rdi
	add r8, 512
	mov eax, 8
237:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 237b
	mov rbx, rdi
	add rbx, 2048
	mov rdx, rdi
	add rdx, 2048
	mov rcx, rdi
	add rcx, 512
	mov r8, rdi
	add r8, 1792
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 512
	mov rdx, rdi
	add rdx, 2560
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 256
	mov rdx, rdi
	add rdx, 512
	mov r8, rdi
	add r8, 512
	mov eax, 8
238:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 238b
	mov rbx, rdi
	add rbx, 256
	mov rdx, rdi
	add rdx, 512
	mov r8, rdi
	add r8, 256
	mov eax, 8
239:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 239b
	mov rbx, rdi
	add rbx, 2816
	mov rdx, rdi
	add rdx, 2304
	mov r8, rdi
	add r8, 2304
	mov eax, 8
240:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 240b
	mov rbx, rdi
	add rbx, 2048
	mov rdx, rdi
	add rdx, 256
	mov rcx, rdi
	add rcx, 2304
	mov r8, rdi
	add r8, 3584
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 3584
	mov rdx, rdi
	add rdx, 2304
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 3584
	mov r8, rdi
	add r8, 3584
	mov eax, 8
241:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 241b
	mov rbx, rdi
	add rbx, 3072
	mov rdx, rdi
	add rdx, 768
	mov r8, rdi
	add r8, 2560
	mov eax, 8
242:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 242b
	mov rbx, rdi
	add rbx, 768
	mov rdx, rdi
	add rdx, 3072
	mov r8, rdi
	add r8, 3072
	mov eax, 8
243:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 243b
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 1024
	mov rcx, rdi
	add rcx, 3072
	mov r8, rdi
	add r8, 1792
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 1792
	mov rdx, rdi
	add rdx, 3072
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 0
	mov rbx, r11
	add rbx, 0
	mov rcx, rdi
	add rcx, 1024
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm0
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 4096
	mov rbx, r11
	add rbx, 6
	mov rcx, rdi
	add rcx, 2560
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm0
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 2560
	mov r8, rdi
	add r8, 768
	mov eax, 8
244:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 244b
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 8192
	mov rbx, r11
	add rbx, 12
	mov rcx, rdi
	add rcx, 256
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm0
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 12288
	mov rbx, r11
	add rbx, 18
	mov rcx, rdi
	add rcx, 2048
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm0
	mov rbx, rdi
	add rbx, 256
	mov rdx, rdi
	add rdx, 2048
	mov r8, rdi
	add r8, 2816
	mov eax, 8
245:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 245b
	mov rbx, rdi
	add rbx, 1792
	mov rdx, rdi
	add rdx, 1792
	mov rcx, rdi
	add rcx, 2816
	mov r8, rdi
	add r8, 768
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 2816
	mov rdx, rdi
	add rdx, 1280
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 2304
	mov rdx, rdi
	add rdx, 2816
	mov r8, rdi
	add r8, 2816
	mov eax, 8
246:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 246b
	mov rbx, rdi
	add rbx, 2304
	mov rdx, rdi
	add rdx, 2816
	mov r8, rdi
	add r8, 2304
	mov eax, 8
247:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 247b
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 16384
	mov rbx, r11
	add rbx, 24
	mov rcx, rdi
	add rcx, 3840
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm0
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 20480
	mov rbx, r11
	add rbx, 30
	mov rcx, rdi
	add rcx, 1536
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm0
	mov rbx, rdi
	add rbx, 3840
	mov rdx, rdi
	add rdx, 1536
	mov r8, rdi
	add r8, 4096
	mov eax, 8
248:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 248b
	mov rbx, rdi
	add rbx, 1792
	mov rdx, rdi
	add rdx, 2304
	mov rcx, rdi
	add rcx, 4096
	mov r8, rdi
	add r8, 1280
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 2304
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 3072
	mov rdx, rdi
	add rdx, 4096
	mov r8, rdi
	add r8, 4096
	mov eax, 8
249:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 249b
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 24576
	mov rbx, r11
	add rbx, 36
	mov rcx, rdi
	add rcx, 3072
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm0
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 28672
	mov rbx, r11
	add rbx, 42
	mov rcx, rdi
	add rcx, 1792
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm0
	mov rbx, rdi
	add rbx, 3072
	mov rdx, rdi
	add rdx, 1792
	mov r8, rdi
	add r8, 4352
	mov eax, 8
250:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 250b
	mov rbx, rdi
	add rbx, 3072
	mov rdx, rdi
	add rdx, 1792
	mov r8, rdi
	add r8, 4608
	mov eax, 8
251:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 251b
	mov rbx, rdi
	add rbx, 1792
	mov rdx, rdi
	add rdx, 3072
	mov r8, rdi
	add r8, 3072
	mov eax, 8
252:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 252b
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 24576
	mov rbx, r11
	add rbx, 36
	mov rcx, rdi
	add rcx, 1792
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm18, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm19, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm20, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm21, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm22, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm23, ZMMWORD PTR [r8+704]
	vmovdqu64 zmm24, ZMMWORD PTR [r8+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r8+832]
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm18, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm19, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm20, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm21, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3072]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3136]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3200]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3264]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm22, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3328]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3392]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3520]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm23, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3584]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3648]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3712]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3776]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm24, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3840]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3904]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3968]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+4032]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm25, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm0
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 28672
	mov rbx, r11
	add rbx, 42
	mov rcx, rdi
	add rcx, 4864
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm18, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm19, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm20, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm21, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm22, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm23, ZMMWORD PTR [r8+704]
	vmovdqu64 zmm24, ZMMWORD PTR [r8+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r8+832]
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm18, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm19, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm20, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm21, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3072]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3136]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3200]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3264]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm22, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3328]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3392]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3520]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm23, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3584]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3648]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3712]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3776]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm24, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3840]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3904]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3968]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+4032]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm25, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm0
	mov rbx, rdi
	add rbx, 1792
	mov rdx, rdi
	add rdx, 4864
	mov r8, rdi
	add r8, 5120
	mov eax, 8
253:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 253b
	mov rbx, rdi
	add rbx, 4352
	mov rdx, rdi
	add rdx, 2304
	mov rcx, rdi
	add rcx, 5120
	mov r8, rdi
	add r8, 2304
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 2304
	mov rdx, rdi
	add rdx, 5120
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 2304
	mov rdx, rdi
	add rdx, 2304
	mov rcx, rdi
	add rcx, 5120
	mov r8, rdi
	add r8, 5120
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 4352
	mov rdx, rdi
	add rdx, 5376
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 4352
	mov rdx, rdi
	add rdx, 2304
	mov rcx, rdi
	add rcx, 3072
	mov r8, rdi
	add r8, 4352
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 3072
	mov rdx, rdi
	add rdx, 5632
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 5632
	mov rdx, rdi
	add rdx, 5376
	mov r8, rdi
	add r8, 5376
	mov eax, 8
254:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 254b
	mov rbx, rdi
	add rbx, 5632
	mov rdx, rdi
	add rdx, 5376
	mov r8, rdi
	add r8, 5632
	mov eax, 8
255:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 255b
	mov rbx, rdi
	add rbx, 4864
	mov rdx, rdi
	add rdx, 1792
	mov r8, rdi
	add r8, 1792
	mov eax, 8
256:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 256b
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 5632
	mov rcx, rdi
	add rcx, 1792
	mov r8, rdi
	add r8, 3072
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 1792
	mov rdx, rdi
	add rdx, 5632
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 5632
	mov rdx, rdi
	add rdx, 1792
	mov r8, rdi
	add r8, 1792
	mov eax, 8
257:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 257b
	mov rbx, rdi
	add rbx, 3840
	mov rdx, rdi
	add rdx, 1536
	mov r8, rdi
	add r8, 5632
	mov eax, 8
258:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 258b
	mov rbx, rdi
	add rbx, 4608
	mov rdx, rdi
	add rdx, 1280
	mov rcx, rdi
	add rcx, 5632
	mov r8, rdi
	add r8, 4608
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 4608
	mov rdx, rdi
	add rdx, 5632
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 1536
	mov rdx, rdi
	add rdx, 3840
	mov r8, rdi
	add r8, 3840
	mov eax, 8
259:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 259b
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 16384
	mov rbx, r11
	add rbx, 24
	mov rcx, rdi
	add rcx, 1536
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm18, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm19, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm20, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm21, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm22, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm23, ZMMWORD PTR [r8+704]
	vmovdqu64 zmm24, ZMMWORD PTR [r8+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r8+832]
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm18, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm19, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm20, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm21, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3072]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3136]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3200]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3264]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm22, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3328]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3392]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3520]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm23, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3584]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3648]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3712]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3776]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm24, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3840]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3904]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3968]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+4032]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm25, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm0
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 20480
	mov rbx, r11
	add rbx, 30
	mov rcx, rdi
	add rcx, 1280
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm18, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm19, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm20, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm21, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm22, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm23, ZMMWORD PTR [r8+704]
	vmovdqu64 zmm24, ZMMWORD PTR [r8+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r8+832]
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm18, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm19, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm20, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm21, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3072]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3136]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3200]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3264]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm22, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3328]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3392]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3520]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm23, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3584]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3648]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3712]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3776]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm24, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3840]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3904]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3968]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+4032]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm25, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm0
	mov rbx, rdi
	add rbx, 1536
	mov rdx, rdi
	add rdx, 1280
	mov r8, rdi
	add r8, 5120
	mov eax, 8
260:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 260b
	mov rbx, rdi
	add rbx, 3840
	mov rdx, rdi
	add rdx, 4352
	mov rcx, rdi
	add rcx, 5120
	mov r8, rdi
	add r8, 4608
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 4608
	mov rdx, rdi
	add rdx, 5120
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 1280
	mov rdx, rdi
	add rdx, 1536
	mov r8, rdi
	add r8, 1536
	mov eax, 8
261:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 261b
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 5120
	mov rcx, rdi
	add rcx, 1536
	mov r8, rdi
	add r8, 3072
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 1536
	mov rdx, rdi
	add rdx, 1280
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 4608
	mov rdx, rdi
	add rdx, 1536
	mov r8, rdi
	add r8, 1536
	mov eax, 8
262:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 262b
	mov rbx, rdi
	add rbx, 4608
	mov rdx, rdi
	add rdx, 1536
	mov r8, rdi
	add r8, 4608
	mov eax, 8
263:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 263b
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 4608
	mov rcx, rdi
	add rcx, 5632
	mov r8, rdi
	add r8, 768
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 768
	mov rdx, rdi
	add rdx, 4608
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 1280
	mov rdx, rdi
	add rdx, 768
	mov r8, rdi
	add r8, 768
	mov eax, 8
264:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 264b
	mov rbx, rdi
	add rbx, 256
	mov rdx, rdi
	add rdx, 2048
	mov r8, rdi
	add r8, 1280
	mov eax, 8
265:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 265b
	mov rbx, rdi
	add rbx, 2048
	mov rdx, rdi
	add rdx, 256
	mov r8, rdi
	add r8, 256
	mov eax, 8
266:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 266b
	mov rbx, rdi
	add rbx, 1280
	mov rdx, rdi
	add rdx, 5632
	mov rcx, rdi
	add rcx, 256
	mov r8, rdi
	add r8, 4352
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 256
	mov rdx, rdi
	add rdx, 5632
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 8192
	mov rbx, r11
	add rbx, 12
	mov rcx, rdi
	add rcx, 1280
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm18, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm19, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm20, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm21, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm22, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm23, ZMMWORD PTR [r8+704]
	vmovdqu64 zmm24, ZMMWORD PTR [r8+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r8+832]
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm18, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm19, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm20, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm21, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3072]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3136]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3200]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3264]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm22, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3328]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3392]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3520]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm23, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3584]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3648]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3712]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3776]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm24, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3840]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3904]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3968]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+4032]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm25, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm0
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 12288
	mov rbx, r11
	add rbx, 18
	mov rcx, rdi
	add rcx, 2048
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm18, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm19, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm20, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm21, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm22, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm23, ZMMWORD PTR [r8+704]
	vmovdqu64 zmm24, ZMMWORD PTR [r8+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r8+832]
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm18, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm19, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm20, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm21, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3072]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3136]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3200]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3264]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm22, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3328]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3392]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3520]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm23, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3584]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3648]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3712]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3776]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm24, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3840]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3904]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3968]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+4032]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm25, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm0
	mov rbx, rdi
	add rbx, 1280
	mov rdx, rdi
	add rdx, 2048
	mov r8, rdi
	add r8, 5120
	mov eax, 8
267:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 267b
	mov rbx, rdi
	add rbx, 2048
	mov rdx, rdi
	add rdx, 1280
	mov r8, rdi
	add r8, 1280
	mov eax, 8
268:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 268b
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 4608
	mov rcx, rdi
	add rcx, 1280
	mov r8, rdi
	add r8, 3072
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 1280
	mov rdx, rdi
	add rdx, 4608
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 1024
	mov r8, rdi
	add r8, 1024
	mov eax, 8
269:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 269b
	mov rbx, rdi
	add rbx, 1280
	mov rdx, rdi
	add rdx, 1280
	mov rcx, rdi
	add rcx, 1024
	mov r8, rdi
	add r8, 4352
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 4352
	mov rdx, rdi
	add rdx, 1024
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 5632
	mov rdx, rdi
	add rdx, 4352
	mov r8, rdi
	add r8, 4352
	mov eax, 8
270:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 270b
	mov rbx, rdi
	add rbx, 5632
	mov rdx, rdi
	add rdx, 4352
	mov r8, rdi
	add r8, 5632
	mov eax, 8
271:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 271b
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 0
	mov rbx, r11
	add rbx, 0
	mov rcx, rdi
	add rcx, 2560
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm18, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm19, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm20, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm21, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm22, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm23, ZMMWORD PTR [r8+704]
	vmovdqu64 zmm24, ZMMWORD PTR [r8+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r8+832]
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm18, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm19, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm20, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm21, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3072]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3136]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3200]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3264]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm22, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3328]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3392]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3520]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm23, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3584]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3648]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3712]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3776]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm24, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3840]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3904]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3968]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+4032]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm25, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm0
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 4096
	mov rbx, r11
	add rbx, 6
	mov rcx, rdi
	add rcx, 5120
	vmovq xmm5, QWORD PTR [rbx]
	vpbroadcastq zmm5, xmm5
	vmovdqu64 zmm6, ZMMWORD PTR [r8]
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 23
	vpsraq zmm7, zmm7, 63
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 31
	vpsraq zmm16, zmm16, 63
	vmovdqu64 zmm17, ZMMWORD PTR [r8+320]
	vpternlogq zmm17, zmm7, zmm17, 195
	vmovdqu64 zmm9, ZMMWORD PTR [r8+128]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 7
	vpsrlq zmm13, zmm11, 14
	vpsrlq zmm14, zmm11, 21
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vmovdqu64 zmm4, ZMMWORD PTR [r8+192]
	vpternlogq zmm4, zmm12, zmm13, 224
	vmovdqu64 zmm15, ZMMWORD PTR [r8+256]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm18, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm19, ZMMWORD PTR [r8+448]
	vmovdqu64 zmm20, ZMMWORD PTR [r8+512]
	vmovdqu64 zmm21, ZMMWORD PTR [r8+576]
	vmovdqu64 zmm22, ZMMWORD PTR [r8+640]
	vmovdqu64 zmm23, ZMMWORD PTR [r8+704]
	vmovdqu64 zmm24, ZMMWORD PTR [r8+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r8+832]
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm18, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm19, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm20, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm21, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3072]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3136]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3200]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3264]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm22, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3328]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3392]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3520]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm23, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3584]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3648]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3712]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3776]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm24, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm0
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+3840]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+3904]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+3968]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+4032]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpsubq zmm1, zmm25, zmm0
	vpternlogq zmm0, zmm1, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm0
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 5120
	mov r8, rdi
	add r8, 2048
	mov eax, 8
272:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 272b
	mov rbx, rdi
	add rbx, 1280
	mov rdx, rdi
	add rdx, 5632
	mov rcx, rdi
	add rcx, 2048
	mov r8, rdi
	add r8, 256
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 256
	mov rdx, rdi
	add rdx, 2048
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 4608
	mov rdx, rdi
	add rdx, 256
	mov r8, rdi
	add r8, 256
	mov eax, 8
273:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 273b
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 2560
	mov r8, rdi
	add r8, 2560
	mov eax, 8
274:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 274b
	mov rbx, rdi
	add rbx, 2048
	mov rdx, rdi
	add rdx, 2048
	mov rcx, rdi
	add rcx, 2560
	mov r8, rdi
	add r8, 3072
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 3072
	mov rdx, rdi
	add rdx, 2560
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 3072
	mov r8, rdi
	add r8, 3072
	mov eax, 8
275:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 275b
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 3072
	mov r8, rdi
	add r8, 1024
	mov eax, 8
276:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 276b
	mov rbx, rdi
	add rbx, 3072
	mov rdx, rdi
	add rdx, 4352
	mov r8, rdi
	add r8, 5120
	mov eax, 8
277:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 277b
	mov rbx, rdi
	add rbx, 1536
	mov rdx, rdi
	add rdx, 5376
	mov r8, rdi
	add r8, 4608
	mov eax, 8
278:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 278b
	mov rbx, rdi
	add rbx, 2048
	mov rdx, rdi
	add rdx, 1024
	mov rcx, rdi
	add rcx, 5120
	mov r8, rdi
	add r8, 4608
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 4608
	mov rdx, rdi
	add rdx, 5120
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 4608
	mov r8, rdi
	add r8, 4608
	mov eax, 8
279:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 279b
	mov rbx, rdi
	add rbx, 2816
	mov rdx, rdi
	add rdx, 512
	mov r8, rdi
	add r8, 2560
	mov eax, 8
280:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 280b
	mov rbx, rdi
	add rbx, 512
	mov rdx, rdi
	add rdx, 2816
	mov r8, rdi
	add r8, 1024
	mov eax, 8
281:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 281b
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 3584
	mov r8, rdi
	add r8, 2048
	mov eax, 8
282:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 282b
	mov rbx, rdi
	add rbx, 3584
	mov rdx, rdi
	add rdx, 4096
	mov r8, rdi
	add r8, 4096
	mov eax, 8
283:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 283b
	mov rbx, rdi
	add rbx, 0
	mov r8, rdi
	add r8, 0
	mov eax, 8
284:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpsllq ymm17, ymm16, 1
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 284b
	mov rbx, rdi
	add rbx, 2304
	mov rdx, rdi
	add rdx, 5120
	mov rcx, rdi
	add rcx, 3328
	mov r8, rdi
	add r8, 0
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 0
	mov rdx, rdi
	add rdx, 3328
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 0
	mov rcx, rdi
	add rcx, 2048
	mov r8, rdi
	add r8, 0
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 0
	mov rdx, rdi
	add rdx, 2048
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 0
	mov r8, rdi
	add r8, 2560
	mov eax, 8
285:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpsllq ymm17, ymm16, 1
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 285b
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 2560
	mov rcx, rdi
	add rcx, 2048
	mov r8, rdi
	add r8, 2048
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 5120
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 0
	mov rcx, rdi
	add rcx, 1024
	mov r8, rdi
	add r8, 2560
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 1024
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 5120
	mov r8, rdi
	add r8, 5120
	mov eax, 8
286:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 286b
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 5120
	mov r8, rdi
	add r8, 1024
	mov eax, 8
287:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 287b
	mov rbx, rdi
	add rbx, 2048
	mov rdx, rdi
	add rdx, 1024
	mov rcx, rdi
	add rcx, 4096
	mov r8, rdi
	add r8, 2560
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 4096
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 2560
	mov r8, rdi
	add r8, 2560
	mov eax, 8
288:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 288b
	mov rbx, rdi
	add rbx, 2816
	mov rdx, rdi
	add rdx, 512
	mov r8, rdi
	add r8, 512
	mov eax, 8
289:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 289b
	mov rbx, rdi
	add rbx, 3072
	mov rdx, rdi
	add rdx, 4352
	mov r8, rdi
	add r8, 2816
	mov eax, 8
290:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 290b
	mov rbx, rdi
	add rbx, 1536
	mov rdx, rdi
	add rdx, 5376
	mov r8, rdi
	add r8, 4096
	mov eax, 8
291:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 291b
	mov rbx, rdi
	add rbx, 1536
	mov rdx, rdi
	add rdx, 5376
	mov r8, rdi
	add r8, 1024
	mov eax, 8
292:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 292b
	mov rbx, rdi
	add rbx, 5376
	mov rdx, rdi
	add rdx, 1536
	mov r8, rdi
	add r8, 1536
	mov eax, 8
293:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 293b
	mov rbx, rdi
	add rbx, 768
	mov rdx, rdi
	add rdx, 1792
	mov r8, rdi
	add r8, 5376
	mov eax, 8
294:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 294b
	mov rbx, rdi
	add rbx, 1792
	mov rdx, rdi
	add rdx, 768
	mov r8, rdi
	add r8, 768
	mov eax, 8
295:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 295b
	mov rbx, rdi
	add rbx, 4352
	mov rdx, rdi
	add rdx, 3072
	mov r8, rdi
	add r8, 3072
	mov eax, 8
296:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 296b
	mov rbx, rdi
	add rbx, 4608
	mov rdx, rdi
	add rdx, 256
	mov r8, rdi
	add r8, 4352
	mov eax, 8
297:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 297b
	mov rbx, rdi
	add rbx, 256
	mov rdx, rdi
	add rdx, 4608
	mov r8, rdi
	add r8, 4608
	mov eax, 8
298:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 298b
	mov rbx, rdi
	add rbx, 512
	mov rdx, rdi
	add rdx, 3328
	mov rcx, rdi
	add rcx, 3328
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 2816
	mov rdx, rdi
	add rdx, 3328
	mov rcx, rdi
	add rcx, 1024
	mov r8, rdi
	add r8, 3328
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 1024
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 3328
	mov rcx, rdi
	add rcx, 5376
	mov r8, rdi
	add r8, 3328
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 5376
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 3328
	mov r8, rdi
	add r8, 4096
	mov eax, 8
299:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpsllq ymm17, ymm16, 1
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 299b
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 4096
	mov rcx, rdi
	add rcx, 5376
	mov r8, rdi
	add r8, 5376
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 2816
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 3328
	mov rcx, rdi
	add rcx, 1536
	mov r8, rdi
	add r8, 4096
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 1536
	mov rdx, rdi
	add rdx, 512
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 512
	mov rdx, rdi
	add rdx, 2816
	mov r8, rdi
	add r8, 2816
	mov eax, 8
2100:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2100b
	mov rbx, rdi
	add rbx, 512
	mov rdx, rdi
	add rdx, 2816
	mov r8, rdi
	add r8, 512
	mov eax, 8
2101:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2101b
	mov rbx, rdi
	add rbx, 5376
	mov rdx, rdi
	add rdx, 512
	mov rcx, rdi
	add rcx, 768
	mov r8, rdi
	add r8, 1536
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 768
	mov rdx, rdi
	add rdx, 512
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 512
	mov rdx, rdi
	add rdx, 768
	mov r8, rdi
	add r8, 768
	mov eax, 8
2102:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2102b
	mov rbx, rdi
	add rbx, 3072
	mov rdx, rdi
	add rdx, 4096
	mov rcx, rdi
	add rcx, 4352
	mov r8, rdi
	add r8, 1024
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 4352
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 4352
	mov rdx, rdi
	add rdx, 4352
	mov rcx, rdi
	add rcx, 4608
	mov r8, rdi
	add r8, 1536
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 1536
	mov rdx, rdi
	add rdx, 4608
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 1536
	mov r8, rdi
	add r8, 1536
	mov eax, 8
2103:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2103b
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 1536
	mov r8, rdi
	add r8, 1024
	mov eax, 8
2104:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2104b
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 1536
	mov r8, rdi
	add r8, 4096
	mov eax, 8
2105:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2105b
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 2816
	mov r8, rdi
	add r8, 3072
	mov eax, 8
2106:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2106b
	mov rbx, rdi
	add rbx, 4352
	mov rdx, rdi
	add rdx, 1024
	mov rcx, rdi
	add rcx, 3072
	mov r8, rdi
	add r8, 4096
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 3072
	mov rdx, rdi
	add rdx, 1024
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 4608
	mov rdx, rdi
	add rdx, 3072
	mov r8, rdi
	add r8, 3072
	mov eax, 8
2107:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2107b
	mov rbx, rdi
	add rbx, 1024
	mov r8, rdi
	add r8, 4608
	mov eax, 8
2108:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpsllq ymm17, ymm16, 1
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2108b
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 2816
	mov r8, rdi
	add r8, 4352
	mov eax, 8
2109:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2109b
	mov rbx, rdi
	add rbx, 2816
	mov rdx, rdi
	add rdx, 5120
	mov r8, rdi
	add r8, 2816
	mov eax, 8
2110:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2110b
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 768
	mov r8, rdi
	add r8, 512
	mov eax, 8
2111:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2111b
	mov rbx, rdi
	add rbx, 4608
	mov rdx, rdi
	add rdx, 4608
	mov rcx, rdi
	add rcx, 512
	mov r8, rdi
	add r8, 4096
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 512
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 1024
	mov rcx, rdi
	add rcx, 2816
	mov r8, rdi
	add r8, 4096
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 2816
	mov rdx, rdi
	add rdx, 4608
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 768
	mov rdx, rdi
	add rdx, 2560
	mov r8, rdi
	add r8, 768
	mov eax, 8
2112:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2112b
	mov rbx, rdi
	add rbx, 512
	mov rdx, rdi
	add rdx, 512
	mov rcx, rdi
	add rcx, 768
	mov r8, rdi
	add r8, 2816
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 768
	mov rdx, rdi
	add rdx, 5376
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 4608
	mov rdx, rdi
	add rdx, 768
	mov r8, rdi
	add r8, 768
	mov eax, 8
2113:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2113b
	mov rbx, rdi
	add rbx, 4608
	mov rdx, rdi
	add rdx, 768
	mov r8, rdi
	add r8, 4608
	mov eax, 8
2114:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2114b
	mov rbx, rdi
	add rbx, 1536
	mov rdx, rdi
	add rdx, 5120
	mov r8, rdi
	add r8, 5120
	mov eax, 8
2115:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2115b
	mov rbx, rdi
	add rbx, 512
	mov rdx, rdi
	add rdx, 4608
	mov rcx, rdi
	add rcx, 5120
	mov r8, rdi
	add r8, 4096
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 5120
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 5376
	mov rdx, rdi
	add rdx, 4096
	mov r8, rdi
	add r8, 4096
	mov eax, 8
2116:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2116b
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 3072
	mov r8, rdi
	add r8, 5376
	mov eax, 8
2117:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2117b
	mov rbx, rdi
	add rbx, 3072
	mov rdx, rdi
	add rdx, 2560
	mov r8, rdi
	add r8, 2560
	mov eax, 8
2118:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2118b
	mov rbx, rdi
	add rbx, 5376
	mov rdx, rdi
	add rdx, 4352
	mov rcx, rdi
	add rcx, 2560
	mov r8, rdi
	add r8, 2816
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 2816
	mov rdx, rdi
	add rdx, 2560
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 3328
	mov r8, rdi
	add r8, 3328
	mov eax, 8
2119:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpsllq ymm17, ymm16, 1
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2119b
	mov rbx, rdi
	add rbx, 2816
	mov rdx, rdi
	add rdx, 2816
	mov rcx, rdi
	add rcx, 2304
	mov r8, rdi
	add r8, 3328
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 2304
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 3328
	mov r8, rdi
	add r8, 3328
	mov eax, 8
2120:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2120b
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 3328
	mov r8, rdi
	add r8, 5120
	mov eax, 8
2121:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2121b
	mov rbx, rdi
	add rbx, 1024
	mov r8, rdi
	add r8, 1024
	mov eax, 8
2122:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpsllq ymm17, ymm16, 1
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2122b
	mov rbx, rdi
	add rbx, 2816
	mov rdx, rdi
	add rdx, 5120
	mov rcx, rdi
	add rcx, 2304
	mov r8, rdi
	add r8, 1024
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 2304
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 1024
	mov r8, rdi
	add r8, 1024
	mov eax, 8
2123:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2123b
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 768
	mov r8, rdi
	add r8, 2560
	mov eax, 8
2124:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2124b
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 768
	mov r8, rdi
	add r8, 5120
	mov eax, 8
2125:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2125b
	mov rbx, rdi
	add rbx, 768
	mov rdx, rdi
	add rdx, 3328
	mov r8, rdi
	add r8, 3328
	mov eax, 8
2126:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2126b
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 4096
	mov r8, rdi
	add r8, 768
	mov eax, 8
2127:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2127b
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 1024
	mov r8, rdi
	add r8, 1024
	mov eax, 8
2128:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2128b
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 2304
	mov rcx, rdi
	add rcx, 2304
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 2304
	mov r8, rdi
	add r8, 2560
	mov eax, 8
2129:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2129b
	mov rbx, rdi
	add rbx, 2304
	mov r8, rdi
	add r8, 4096
	mov eax, 8
2130:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2130b
	mov rbx, rdi
	add rbx, 2304
	mov rdx, rdi
	add rdx, 2560
	mov rcx, rdi
	add rcx, 2560
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 2560
	mov r8, rdi
	add r8, 2560
	mov eax, 8
2131:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2131b
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 2560
	mov rcx, rdi
	add rcx, 2560
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 2304
	mov rdx, rdi
	add rdx, 2560
	mov rcx, rdi
	add rcx, 5120
	mov r8, rdi
	add r8, 2560
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 2304
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 2304
	mov r8, rdi
	add r8, 4096
	mov eax, 8
2132:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpsllq ymm17, ymm16, 1
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2132b
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 4096
	mov rcx, rdi
	add rcx, 768
	mov r8, rdi
	add r8, 2560
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 768
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 2304
	mov rcx, rdi
	add rcx, 3328
	mov r8, rdi
	add r8, 2560
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 3328
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 768
	mov rdx, rdi
	add rdx, 768
	mov rcx, rdi
	add rcx, 1024
	mov r8, rdi
	add r8, 2560
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 1024
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 2560
	mov r8, rdi
	add r8, 2560
	mov eax, 8
2133:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm17
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2133b
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 2560
	mov r8, rdi
	add r8, 3328
	mov eax, 8
2134:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2134b
	mov rbx, rdi
	add rbx, 5120
	mov r8, rdi
	add r8, 2304
	mov eax, 8
2135:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpsllq ymm17, ymm16, 1
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2135b
	mov rbx, rdi
	add rbx, 768
	mov rdx, rdi
	add rdx, 3328
	mov rcx, rdi
	add rcx, 2304
	mov r8, rdi
	add r8, 2304
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 2304
	mov rdx, rdi
	add rdx, 3328
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 2304
	mov r8, rdi
	add r8, 2304
	mov eax, 8
2136:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2136b
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 2560
	mov rcx, rdi
	add rcx, 2304
	mov r8, rdi
	add r8, 1024
	mov eax, 8
2137:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm17, 231
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpermq ymm20, ymm18, 236
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpxorq ymm20, ymm20, ymm20
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm16, ymm21, 216
	vpsubq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2137b
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 2560
	mov rcx, rdi
	add rcx, 2304
	mov r8, rdi
	add r8, 768
	mov eax, 8
2138:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpxorq ymm19, ymm19, ymm19
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm16, ymm20, 216
	vpermq ymm20, ymm18, 236
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm17, 231
	vmovdqu64 ymm22, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpaddq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2138b
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 5120
	mov rcx, rdi
	add rcx, 1024
	mov r8, rdi
	add r8, 768
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	vinserti64x4 zmm0, zmm0, YMMWORD PTR [rcx], 1
	vinserti64x4 zmm1, zmm1, YMMWORD PTR [rcx+32], 1
	vinserti64x4 zmm2, zmm2, YMMWORD PTR [rcx+64], 1
	vinserti64x4 zmm3, zmm3, YMMWORD PTR [rcx+96], 1
	vinserti64x4 zmm4, zmm4, YMMWORD PTR [rcx+128], 1
	vinserti64x4 zmm5, zmm5, YMMWORD PTR [rcx+160], 1
	vinserti64x4 zmm6, zmm6, YMMWORD PTR [rcx+192], 1
	vinserti64x4 zmm7, zmm7, YMMWORD PTR [rcx+224], 1
	vinserti64x4 zmm8, zmm8, YMMWORD PTR [r8], 1
	vinserti64x4 zmm9, zmm9, YMMWORD PTR [r8+32], 1
	vinserti64x4 zmm10, zmm10, YMMWORD PTR [r8+64], 1
	vinserti64x4 zmm11, zmm11, YMMWORD PTR [r8+96], 1
	vinserti64x4 zmm12, zmm12, YMMWORD PTR [r8+128], 1
	vinserti64x4 zmm13, zmm13, YMMWORD PTR [r8+160], 1
	vinserti64x4 zmm14, zmm14, YMMWORD PTR [r8+192], 1
	vinserti64x4 zmm15, zmm15, YMMWORD PTR [r8+224], 1
	call {vg_p384_mul8_ifma}
	mov rbx, rdi
	add rbx, 768
	mov rdx, rdi
	add rdx, 1024
	vextracti64x4 YMMWORD PTR [rdx], zmm0, 1
	vextracti64x4 YMMWORD PTR [rdx+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [rdx+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [rdx+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [rdx+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [rdx+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [rdx+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [rdx+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rbx], ymm0
	vmovdqu64 YMMWORD PTR [rbx+32], ymm1
	vmovdqu64 YMMWORD PTR [rbx+64], ymm2
	vmovdqu64 YMMWORD PTR [rbx+96], ymm3
	vmovdqu64 YMMWORD PTR [rbx+128], ymm4
	vmovdqu64 YMMWORD PTR [rbx+160], ymm5
	vmovdqu64 YMMWORD PTR [rbx+192], ymm6
	vmovdqu64 YMMWORD PTR [rbx+224], ymm7
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 2560
	mov rcx, rdi
	add rcx, 2304
	mov r8, rdi
	add r8, 5120
	mov eax, 8
2139:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpxorq ymm19, ymm19, ymm19
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm16, ymm20, 216
	vmovdqa64 ymm20, ymm19
	vpsllq ymm21, ymm19, 1
	vpaddq ymm20, ymm20, ymm21
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm21, ymm18, 244
	vmovdqu64 ymm22, YMMWORD PTR [r10+128]
	vpternlogq ymm19, ymm21, ymm22, 216
	vpermq ymm21, ymm17, 164
	vmovdqu64 ymm22, YMMWORD PTR [r10+152]
	vpternlogq ymm19, ymm21, ymm22, 216
	vpaddq ymm20, ymm20, ymm19
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm21, ymm17, 236
	vmovdqu64 ymm22, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm21, ymm22, 216
	vpsubq ymm20, ymm20, ymm19
	vmovdqu64 YMMWORD PTR [r8], ymm20
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2139b
	mov rbx, rdi
	add rbx, 1024
	mov r8, rdi
	add r8, 4096
	mov eax, 8
2140:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpxorq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [r10+144]
	vpternlogq ymm17, ymm16, ymm18, 216
	vmovdqa64 ymm18, ymm17
	vpsllq ymm19, ymm17, 1
	vpaddq ymm18, ymm18, ymm19
	vpxorq ymm17, ymm17, ymm17
	vpermq ymm19, ymm16, 84
	vmovdqu64 ymm20, YMMWORD PTR [r10+160]
	vpternlogq ymm17, ymm19, ymm20, 216
	vmovdqu64 ymm20, YMMWORD PTR [r10+136]
	vpternlogq ymm17, ymm19, ymm20, 216
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2140b
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 4096
	mov rcx, rdi
	add rcx, 4096
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 4096
	mov r8, rdi
	add r8, 5120
	mov eax, 8
2141:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpxorq ymm18, ymm18, ymm18
	vmovdqu64 ymm19, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm16, ymm19, 216
	vmovdqa64 ymm19, ymm18
	vpsllq ymm20, ymm18, 1
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm18, ymm18, ymm18
	vmovdqu64 ymm20, YMMWORD PTR [r10+136]
	vpternlogq ymm18, ymm16, ymm20, 216
	vpermq ymm20, ymm17, 132
	vmovdqu64 ymm21, YMMWORD PTR [r10+160]
	vpternlogq ymm18, ymm20, ymm21, 216
	vpaddq ymm19, ymm19, ymm18
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm20, ymm17, 212
	vmovdqu64 ymm21, YMMWORD PTR [r10+128]
	vpternlogq ymm18, ymm20, ymm21, 216
	vpsllq ymm20, ymm18, 1
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm18, ymm17, 244
	vmovdqu64 ymm21, YMMWORD PTR [r10+128]
	vpternlogq ymm20, ymm18, ymm21, 216
	vpsubq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2141b
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 1024
	mov rcx, rdi
	add rcx, 2304
	mov r8, rdi
	add r8, 2816
	mov eax, 8
2142:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm16, 229
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm20, ymm21, 216
	vmovdqa64 ymm20, ymm19
	vpsllq ymm21, ymm19, 1
	vpaddq ymm20, ymm20, ymm21
	vpermq ymm19, ymm16, 196
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm17, ymm21, 216
	vpermq ymm21, ymm18, 164
	vmovdqu64 ymm22, YMMWORD PTR [r10+152]
	vpternlogq ymm19, ymm21, ymm22, 216
	vpaddq ymm20, ymm20, ymm19
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm21, ymm16, 212
	vmovdqu64 ymm22, YMMWORD PTR [r10+128]
	vpternlogq ymm19, ymm21, ymm22, 216
	vpsllq ymm21, ymm19, 1
	vpaddq ymm20, ymm20, ymm21
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm19, ymm16, 244
	vmovdqu64 ymm22, YMMWORD PTR [r10+128]
	vpternlogq ymm21, ymm19, ymm22, 216
	vpsubq ymm20, ymm20, ymm21
	vmovdqu64 YMMWORD PTR [r8], ymm20
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2142b
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 2816
	mov rcx, rdi
	add rcx, 2816
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 2816
	mov rdx, rdi
	add rdx, 1024
	mov rcx, rdi
	add rcx, 4096
	mov r8, rdi
	add r8, 5120
	mov eax, 8
2143:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpermq ymm19, ymm16, 231
	vmovdqu64 ymm20, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm17, ymm20, 216
	vpermq ymm20, ymm18, 196
	vmovdqu64 ymm21, YMMWORD PTR [r10+160]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm16, 229
	vmovdqu64 ymm22, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm16, ymm21, 216
	vpermq ymm21, ymm18, 20
	vmovdqu64 ymm22, YMMWORD PTR [r10+160]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpsllq ymm21, ymm20, 1
	vpaddq ymm19, ymm19, ymm21
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm20, ymm18, 100
	vmovdqu64 ymm22, YMMWORD PTR [r10+152]
	vpternlogq ymm21, ymm20, ymm22, 216
	vpsllq ymm20, ymm21, 2
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm18, 244
	vmovdqu64 ymm22, YMMWORD PTR [r10+128]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpsubq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2143b
	mov rbx, rdi
	add rbx, 2816
	mov r8, rdi
	add r8, 4352
	mov eax, 8
2144:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpxorq ymm17, ymm17, ymm17
	vpermq ymm18, ymm16, 231
	vmovdqu64 ymm19, YMMWORD PTR [r10+144]
	vpternlogq ymm17, ymm18, ymm19, 216
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm19, ymm16, 229
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm19, ymm20, 216
	vpaddq ymm17, ymm17, ymm18
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm19, ymm16, 212
	vmovdqu64 ymm20, YMMWORD PTR [r10+128]
	vpternlogq ymm18, ymm19, ymm20, 216
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm19, ymm20, 216
	vpsllq ymm19, ymm18, 1
	vpaddq ymm17, ymm17, ymm19
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm18, ymm16, 132
	vmovdqu64 ymm20, YMMWORD PTR [r10+160]
	vpternlogq ymm19, ymm18, ymm20, 216
	vpsllq ymm18, ymm19, 2
	vpaddq ymm17, ymm17, ymm18
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2144b
	mov rbx, rdi
	add rbx, 2816
	mov rdx, rdi
	add rdx, 4096
	mov r8, rdi
	add r8, 5376
	mov eax, 8
2145:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm19, ymm16, 229
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm19, ymm20, 216
	vpsllq ymm19, ymm18, 1
	vpxorq ymm18, ymm18, ymm18
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm16, ymm20, 216
	vpsllq ymm20, ymm18, 2
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm18, ymm17, 236
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm20, ymm18, ymm21, 216
	vpaddq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2145b
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 4352
	mov rcx, rdi
	add rcx, 4352
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 4352
	mov r8, rdi
	add r8, 5120
	mov eax, 8
2146:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpermq ymm17, ymm16, 128
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm19, ymm16, 255
	vmovdqu64 ymm20, YMMWORD PTR [r10+168]
	vpternlogq ymm18, ymm19, ymm20, 216
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm19, ymm20, 216
	vpsubq ymm17, ymm17, ymm18
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2146b
	mov rbx, rdi
	add rbx, 2816
	mov rdx, rdi
	add rdx, 4352
	mov rcx, rdi
	add rcx, 4096
	mov r8, rdi
	add r8, 4096
	mov eax, 8
2147:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm16, 231
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpermq ymm20, ymm17, 224
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm20, ymm21, 216
	vmovdqu64 ymm20, YMMWORD PTR [r10+128]
	vpternlogq ymm19, ymm18, ymm20, 216
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm16, 229
	vmovdqu64 ymm22, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm16, ymm21, 216
	vpsllq ymm21, ymm20, 1
	vpaddq ymm19, ymm19, ymm21
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm20, ymm16, 164
	vmovdqu64 ymm22, YMMWORD PTR [r10+152]
	vpternlogq ymm21, ymm20, ymm22, 216
	vpsllq ymm20, ymm21, 2
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm17, 236
	vmovdqu64 ymm22, YMMWORD PTR [r10+136]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpsubq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2147b
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 4096
	mov rcx, rdi
	add rcx, 4096
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 5376
	mov rdx, rdi
	add rdx, 4096
	mov rcx, rdi
	add rcx, 1024
	mov r8, rdi
	add r8, 1024
	mov eax, 8
2148:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vmovdqa64 ymm19, ymm16
	vmovdqu64 ymm20, YMMWORD PTR [r10+128]
	vpternlogq ymm19, ymm17, ymm20, 216
	vpermq ymm20, ymm18, 100
	vmovdqu64 ymm21, YMMWORD PTR [r10+152]
	vpternlogq ymm19, ymm20, ymm21, 216
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2148b
	mov rbx, rdi
	add rbx, 4096
	mov r8, rdi
	add r8, 5376
	mov eax, 8
2149:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpermq ymm17, ymm16, 87
	vpxorq ymm18, ymm18, ymm18
	vmovdqu64 ymm19, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm16, ymm19, 216
	vpaddq ymm17, ymm17, ymm18
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2149b
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 2304
	mov rcx, rdi
	add rcx, 3328
	mov r8, rdi
	add r8, 5120
	mov eax, 8
2150:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm16, 224
	vmovdqu64 ymm21, YMMWORD PTR [r10+176]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpsllq ymm20, ymm19, 1
	vpermq ymm19, ymm16, 239
	vmovdqu64 ymm21, YMMWORD PTR [r10+128]
	vpternlogq ymm19, ymm17, ymm21, 216
	vpermq ymm21, ymm18, 36
	vmovdqu64 ymm22, YMMWORD PTR [r10+152]
	vpternlogq ymm19, ymm21, ymm22, 216
	vpaddq ymm20, ymm20, ymm19
	vmovdqu64 YMMWORD PTR [r8], ymm20
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2150b
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 5376
	mov rcx, rdi
	add rcx, 5376
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 5376
	mov rcx, rdi
	add rcx, 4352
	mov r8, rdi
	add r8, 4352
	mov eax, 8
2151:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vmovdqa64 ymm19, ymm17
	vpermq ymm20, ymm18, 232
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm16, 229
	vmovdqu64 ymm22, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpsubq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2151b
	mov rbx, rdi
	add rbx, 4352
	mov rdx, rdi
	add rdx, 5120
	mov rcx, rdi
	add rcx, 5120
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 5376
	mov rcx, rdi
	add rcx, 2560
	mov r8, rdi
	add r8, 4352
	mov eax, 8
2152:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpermq ymm19, ymm16, 233
	vpermq ymm20, ymm18, 100
	vmovdqu64 ymm21, YMMWORD PTR [r10+152]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm17, 229
	vmovdqu64 ymm22, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpermq ymm21, ymm16, 192
	vmovdqu64 ymm22, YMMWORD PTR [r10+168]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm16, 231
	vmovdqu64 ymm22, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpsubq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2152b
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 5376
	mov r8, rdi
	add r8, 4096
	mov eax, 8
2153:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpermq ymm18, ymm16, 235
	vmovdqu64 ymm19, YMMWORD PTR [r10+160]
	vpternlogq ymm18, ymm17, ymm19, 216
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm16, 225
	vmovdqu64 ymm21, YMMWORD PTR [r10+176]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpaddq ymm18, ymm18, ymm19
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm17, 229
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpaddq ymm18, ymm18, ymm19
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2153b
	mov rbx, rdi
	add rbx, 4352
	mov rdx, rdi
	add rdx, 4096
	mov rcx, rdi
	add rcx, 4096
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 5120
	mov rcx, rdi
	add rcx, 5376
	mov r8, rdi
	add r8, 5120
	mov eax, 8
2154:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpxorq ymm19, ymm19, ymm19
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm16, ymm20, 216
	vmovdqa64 ymm20, ymm19
	vpsllq ymm21, ymm19, 1
	vpaddq ymm20, ymm20, ymm21
	vpxorq ymm19, ymm19, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [r10+160]
	vpternlogq ymm19, ymm16, ymm21, 216
	vpaddq ymm20, ymm20, ymm19
	vpxorq ymm19, ymm19, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm17, ymm21, 216
	vpsubq ymm20, ymm20, ymm19
	vpxorq ymm19, ymm19, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm18, ymm21, 216
	vpsubq ymm20, ymm20, ymm19
	vmovdqu64 YMMWORD PTR [r8], ymm20
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2154b
	mov rbx, rdi
	add rbx, 4096
	mov r8, rdi
	add r8, 4352
	mov eax, 8
2155:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpxorq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [r10+144]
	vpternlogq ymm17, ymm16, ymm18, 216
	vmovdqa64 ymm18, ymm17
	vpsllq ymm19, ymm17, 1
	vpaddq ymm18, ymm18, ymm19
	vpxorq ymm17, ymm17, ymm17
	vpermq ymm19, ymm16, 84
	vmovdqu64 ymm20, YMMWORD PTR [r10+160]
	vpternlogq ymm17, ymm19, ymm20, 216
	vmovdqu64 ymm20, YMMWORD PTR [r10+136]
	vpternlogq ymm17, ymm19, ymm20, 216
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2155b
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 4352
	mov rcx, rdi
	add rcx, 4352
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 4352
	mov r8, rdi
	add r8, 5120
	mov eax, 8
2156:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpxorq ymm18, ymm18, ymm18
	vmovdqu64 ymm19, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm16, ymm19, 216
	vmovdqa64 ymm19, ymm18
	vpsllq ymm20, ymm18, 1
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm18, ymm18, ymm18
	vmovdqu64 ymm20, YMMWORD PTR [r10+136]
	vpternlogq ymm18, ymm16, ymm20, 216
	vpermq ymm20, ymm17, 132
	vmovdqu64 ymm21, YMMWORD PTR [r10+160]
	vpternlogq ymm18, ymm20, ymm21, 216
	vpaddq ymm19, ymm19, ymm18
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm20, ymm17, 212
	vmovdqu64 ymm21, YMMWORD PTR [r10+128]
	vpternlogq ymm18, ymm20, ymm21, 216
	vpsllq ymm20, ymm18, 1
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm18, ymm17, 244
	vmovdqu64 ymm21, YMMWORD PTR [r10+128]
	vpternlogq ymm20, ymm18, ymm21, 216
	vpsubq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2156b
	mov rbx, rdi
	add rbx, 4352
	mov rdx, rdi
	add rdx, 4096
	mov rcx, rdi
	add rcx, 2304
	mov r8, rdi
	add r8, 1024
	mov eax, 8
2157:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm16, 229
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm20, ymm21, 216
	vmovdqa64 ymm20, ymm19
	vpsllq ymm21, ymm19, 1
	vpaddq ymm20, ymm20, ymm21
	vpermq ymm19, ymm16, 196
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm17, ymm21, 216
	vpermq ymm21, ymm18, 100
	vmovdqu64 ymm22, YMMWORD PTR [r10+152]
	vpternlogq ymm19, ymm21, ymm22, 216
	vpaddq ymm20, ymm20, ymm19
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm21, ymm16, 212
	vmovdqu64 ymm22, YMMWORD PTR [r10+128]
	vpternlogq ymm19, ymm21, ymm22, 216
	vpsllq ymm21, ymm19, 1
	vpaddq ymm20, ymm20, ymm21
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm19, ymm16, 244
	vmovdqu64 ymm22, YMMWORD PTR [r10+128]
	vpternlogq ymm21, ymm19, ymm22, 216
	vpsubq ymm20, ymm20, ymm21
	vmovdqu64 YMMWORD PTR [r8], ymm20
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2157b
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 1024
	mov rcx, rdi
	add rcx, 1024
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 4096
	mov rcx, rdi
	add rcx, 4352
	mov r8, rdi
	add r8, 4096
	mov eax, 8
2158:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpermq ymm19, ymm16, 231
	vmovdqu64 ymm20, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm17, ymm20, 216
	vpermq ymm20, ymm18, 196
	vmovdqu64 ymm21, YMMWORD PTR [r10+160]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm16, 229
	vmovdqu64 ymm22, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm16, ymm21, 216
	vpermq ymm21, ymm18, 20
	vmovdqu64 ymm22, YMMWORD PTR [r10+160]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpsllq ymm21, ymm20, 1
	vpaddq ymm19, ymm19, ymm21
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm20, ymm18, 100
	vmovdqu64 ymm22, YMMWORD PTR [r10+152]
	vpternlogq ymm21, ymm20, ymm22, 216
	vpsllq ymm20, ymm21, 2
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm18, 244
	vmovdqu64 ymm22, YMMWORD PTR [r10+128]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpsubq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2158b
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 5376
	mov r8, rdi
	add r8, 5376
	mov eax, 8
2159:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm19, ymm16, 231
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm19, ymm20, 216
	vpermq ymm19, ymm17, 236
	vmovdqu64 ymm20, YMMWORD PTR [r10+136]
	vpternlogq ymm18, ymm19, ymm20, 216
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm16, 229
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpaddq ymm18, ymm18, ymm19
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm16, 212
	vmovdqu64 ymm21, YMMWORD PTR [r10+128]
	vpternlogq ymm19, ymm20, ymm21, 216
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpsllq ymm20, ymm19, 1
	vpaddq ymm18, ymm18, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm19, ymm16, 132
	vmovdqu64 ymm21, YMMWORD PTR [r10+160]
	vpternlogq ymm20, ymm19, ymm21, 216
	vpsllq ymm19, ymm20, 2
	vpaddq ymm18, ymm18, ymm19
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2159b
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 4352
	mov r8, rdi
	add r8, 5120
	mov eax, 8
2160:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm19, ymm16, 229
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm19, ymm20, 216
	vpsllq ymm19, ymm18, 1
	vpxorq ymm18, ymm18, ymm18
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm16, ymm20, 216
	vpsllq ymm20, ymm18, 2
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm18, ymm17, 236
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm20, ymm18, ymm21, 216
	vpaddq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2160b
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 5376
	mov rcx, rdi
	add rcx, 5376
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 5376
	mov r8, rdi
	add r8, 4096
	mov eax, 8
2161:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpermq ymm17, ymm16, 128
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm19, ymm16, 255
	vmovdqu64 ymm20, YMMWORD PTR [r10+168]
	vpternlogq ymm18, ymm19, ymm20, 216
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm19, ymm20, 216
	vpsubq ymm17, ymm17, ymm18
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2161b
	mov rbx, rdi
	add rbx, 1024
	mov rdx, rdi
	add rdx, 5376
	mov rcx, rdi
	add rcx, 4352
	mov r8, rdi
	add r8, 4352
	mov eax, 8
2162:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm16, 231
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpermq ymm20, ymm17, 224
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm20, ymm21, 216
	vmovdqu64 ymm20, YMMWORD PTR [r10+128]
	vpternlogq ymm19, ymm18, ymm20, 216
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm16, 229
	vmovdqu64 ymm22, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm16, ymm21, 216
	vpsllq ymm21, ymm20, 1
	vpaddq ymm19, ymm19, ymm21
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm20, ymm16, 164
	vmovdqu64 ymm22, YMMWORD PTR [r10+152]
	vpternlogq ymm21, ymm20, ymm22, 216
	vpsllq ymm20, ymm21, 2
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm17, 236
	vmovdqu64 ymm22, YMMWORD PTR [r10+136]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpsubq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2162b
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 4352
	mov rcx, rdi
	add rcx, 4352
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 4352
	mov rcx, rdi
	add rcx, 5376
	mov r8, rdi
	add r8, 5120
	mov eax, 8
2163:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vmovdqa64 ymm19, ymm16
	vmovdqu64 ymm20, YMMWORD PTR [r10+128]
	vpternlogq ymm19, ymm17, ymm20, 216
	vpermq ymm20, ymm18, 100
	vmovdqu64 ymm21, YMMWORD PTR [r10+152]
	vpternlogq ymm19, ymm20, ymm21, 216
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2163b
	mov rbx, rdi
	add rbx, 4352
	mov r8, rdi
	add r8, 4096
	mov eax, 8
2164:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpermq ymm17, ymm16, 87
	vpxorq ymm18, ymm18, ymm18
	vmovdqu64 ymm19, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm16, ymm19, 216
	vpaddq ymm17, ymm17, ymm18
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2164b
	mov rbx, rdi
	add rbx, 4352
	mov rdx, rdi
	add rdx, 2304
	mov rcx, rdi
	add rcx, 3328
	mov r8, rdi
	add r8, 3328
	mov eax, 8
2165:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm16, 224
	vmovdqu64 ymm21, YMMWORD PTR [r10+176]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpsllq ymm20, ymm19, 1
	vpermq ymm19, ymm16, 239
	vpermq ymm21, ymm17, 212
	vmovdqu64 ymm22, YMMWORD PTR [r10+128]
	vpternlogq ymm19, ymm21, ymm22, 216
	vpermq ymm21, ymm18, 36
	vmovdqu64 ymm22, YMMWORD PTR [r10+152]
	vpternlogq ymm19, ymm21, ymm22, 216
	vpaddq ymm20, ymm20, ymm19
	vmovdqu64 YMMWORD PTR [r8], ymm20
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2165b
	mov rbx, rdi
	add rbx, 5120
	mov rdx, rdi
	add rdx, 4096
	mov rcx, rdi
	add rcx, 4096
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 4352
	mov rdx, rdi
	add rdx, 4096
	mov rcx, rdi
	add rcx, 5376
	mov r8, rdi
	add r8, 5376
	mov eax, 8
2166:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vmovdqa64 ymm19, ymm17
	vpermq ymm20, ymm18, 232
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm16, 229
	vmovdqu64 ymm22, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpsubq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2166b
	mov rbx, rdi
	add rbx, 5376
	mov rdx, rdi
	add rdx, 3328
	mov rcx, rdi
	add rcx, 3328
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 4096
	mov rcx, rdi
	add rcx, 2560
	mov r8, rdi
	add r8, 2560
	mov eax, 8
2167:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpermq ymm19, ymm16, 233
	vpermq ymm20, ymm18, 36
	vmovdqu64 ymm21, YMMWORD PTR [r10+152]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm17, 229
	vmovdqu64 ymm22, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpermq ymm21, ymm16, 192
	vmovdqu64 ymm22, YMMWORD PTR [r10+168]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm16, 231
	vmovdqu64 ymm22, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpsubq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2167b
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 4096
	mov r8, rdi
	add r8, 5376
	mov eax, 8
2168:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpermq ymm18, ymm16, 235
	vmovdqu64 ymm19, YMMWORD PTR [r10+160]
	vpternlogq ymm18, ymm17, ymm19, 216
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm16, 225
	vmovdqu64 ymm21, YMMWORD PTR [r10+176]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpaddq ymm18, ymm18, ymm19
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm17, 229
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpaddq ymm18, ymm18, ymm19
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2168b
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 5376
	mov rcx, rdi
	add rcx, 5376
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 5376
	mov rdx, rdi
	add rdx, 3328
	mov rcx, rdi
	add rcx, 4096
	mov r8, rdi
	add r8, 4096
	mov eax, 8
2169:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpxorq ymm19, ymm19, ymm19
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm16, ymm20, 216
	vmovdqa64 ymm20, ymm19
	vpsllq ymm21, ymm19, 1
	vpaddq ymm20, ymm20, ymm21
	vpxorq ymm19, ymm19, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [r10+160]
	vpternlogq ymm19, ymm16, ymm21, 216
	vpaddq ymm20, ymm20, ymm19
	vpxorq ymm19, ymm19, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm17, ymm21, 216
	vpsubq ymm20, ymm20, ymm19
	vpxorq ymm19, ymm19, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm18, ymm21, 216
	vpsubq ymm20, ymm20, ymm19
	vmovdqu64 YMMWORD PTR [r8], ymm20
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2169b
	mov rbx, rdi
	add rbx, 5376
	mov r8, rdi
	add r8, 2560
	mov eax, 8
2170:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpxorq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [r10+144]
	vpternlogq ymm17, ymm16, ymm18, 216
	vmovdqa64 ymm18, ymm17
	vpsllq ymm19, ymm17, 1
	vpaddq ymm18, ymm18, ymm19
	vpxorq ymm17, ymm17, ymm17
	vpermq ymm19, ymm16, 84
	vmovdqu64 ymm20, YMMWORD PTR [r10+160]
	vpternlogq ymm17, ymm19, ymm20, 216
	vmovdqu64 ymm20, YMMWORD PTR [r10+136]
	vpternlogq ymm17, ymm19, ymm20, 216
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2170b
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 2560
	mov rcx, rdi
	add rcx, 2560
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 5376
	mov rdx, rdi
	add rdx, 2560
	mov r8, rdi
	add r8, 4096
	mov eax, 8
2171:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpxorq ymm18, ymm18, ymm18
	vmovdqu64 ymm19, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm16, ymm19, 216
	vmovdqa64 ymm19, ymm18
	vpsllq ymm20, ymm18, 1
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm18, ymm18, ymm18
	vmovdqu64 ymm20, YMMWORD PTR [r10+136]
	vpternlogq ymm18, ymm16, ymm20, 216
	vpermq ymm20, ymm17, 132
	vmovdqu64 ymm21, YMMWORD PTR [r10+160]
	vpternlogq ymm18, ymm20, ymm21, 216
	vpaddq ymm19, ymm19, ymm18
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm20, ymm17, 212
	vmovdqu64 ymm21, YMMWORD PTR [r10+128]
	vpternlogq ymm18, ymm20, ymm21, 216
	vpsllq ymm20, ymm18, 1
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm18, ymm17, 244
	vmovdqu64 ymm21, YMMWORD PTR [r10+128]
	vpternlogq ymm20, ymm18, ymm21, 216
	vpsubq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2171b
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 5376
	mov rcx, rdi
	add rcx, 2304
	mov r8, rdi
	add r8, 4352
	mov eax, 8
2172:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm16, 229
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm20, ymm21, 216
	vmovdqa64 ymm20, ymm19
	vpsllq ymm21, ymm19, 1
	vpaddq ymm20, ymm20, ymm21
	vpermq ymm19, ymm16, 196
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm17, ymm21, 216
	vpermq ymm21, ymm18, 36
	vmovdqu64 ymm22, YMMWORD PTR [r10+152]
	vpternlogq ymm19, ymm21, ymm22, 216
	vpaddq ymm20, ymm20, ymm19
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm21, ymm16, 212
	vmovdqu64 ymm22, YMMWORD PTR [r10+128]
	vpternlogq ymm19, ymm21, ymm22, 216
	vpsllq ymm21, ymm19, 1
	vpaddq ymm20, ymm20, ymm21
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm19, ymm16, 244
	vmovdqu64 ymm22, YMMWORD PTR [r10+128]
	vpternlogq ymm21, ymm19, ymm22, 216
	vpsubq ymm20, ymm20, ymm21
	vmovdqu64 YMMWORD PTR [r8], ymm20
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2172b
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 4352
	mov rcx, rdi
	add rcx, 4352
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 4352
	mov rdx, rdi
	add rdx, 5376
	mov rcx, rdi
	add rcx, 2560
	mov r8, rdi
	add r8, 5376
	mov eax, 8
2173:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpermq ymm19, ymm16, 231
	vmovdqu64 ymm20, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm17, ymm20, 216
	vpermq ymm20, ymm18, 196
	vmovdqu64 ymm21, YMMWORD PTR [r10+160]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm16, 229
	vmovdqu64 ymm22, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm16, ymm21, 216
	vpermq ymm21, ymm18, 20
	vmovdqu64 ymm22, YMMWORD PTR [r10+160]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpsllq ymm21, ymm20, 1
	vpaddq ymm19, ymm19, ymm21
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm20, ymm18, 100
	vmovdqu64 ymm22, YMMWORD PTR [r10+152]
	vpternlogq ymm21, ymm20, ymm22, 216
	vpsllq ymm20, ymm21, 2
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm18, 244
	vmovdqu64 ymm22, YMMWORD PTR [r10+128]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpsubq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2173b
	mov rbx, rdi
	add rbx, 4352
	mov rdx, rdi
	add rdx, 3328
	mov r8, rdi
	add r8, 3328
	mov eax, 8
2174:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm19, ymm16, 231
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm19, ymm20, 216
	vpermq ymm19, ymm17, 236
	vmovdqu64 ymm20, YMMWORD PTR [r10+136]
	vpternlogq ymm18, ymm19, ymm20, 216
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm16, 229
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpaddq ymm18, ymm18, ymm19
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm16, 212
	vmovdqu64 ymm21, YMMWORD PTR [r10+128]
	vpternlogq ymm19, ymm20, ymm21, 216
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpsllq ymm20, ymm19, 1
	vpaddq ymm18, ymm18, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm19, ymm16, 132
	vmovdqu64 ymm21, YMMWORD PTR [r10+160]
	vpternlogq ymm20, ymm19, ymm21, 216
	vpsllq ymm19, ymm20, 2
	vpaddq ymm18, ymm18, ymm19
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2174b
	mov rbx, rdi
	add rbx, 4352
	mov rdx, rdi
	add rdx, 2560
	mov r8, rdi
	add r8, 4096
	mov eax, 8
2175:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm19, ymm16, 229
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm19, ymm20, 216
	vpsllq ymm19, ymm18, 1
	vpxorq ymm18, ymm18, ymm18
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm16, ymm20, 216
	vpsllq ymm20, ymm18, 2
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm18, ymm17, 236
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm20, ymm18, ymm21, 216
	vpaddq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2175b
	mov rbx, rdi
	add rbx, 5376
	mov rdx, rdi
	add rdx, 3328
	mov rcx, rdi
	add rcx, 3328
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 3328
	mov r8, rdi
	add r8, 5376
	mov eax, 8
2176:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpermq ymm17, ymm16, 128
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm19, ymm16, 255
	vmovdqu64 ymm20, YMMWORD PTR [r10+168]
	vpternlogq ymm18, ymm19, ymm20, 216
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm19, ymm20, 216
	vpsubq ymm17, ymm17, ymm18
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2176b
	mov rbx, rdi
	add rbx, 4352
	mov rdx, rdi
	add rdx, 3328
	mov rcx, rdi
	add rcx, 2560
	mov r8, rdi
	add r8, 2560
	mov eax, 8
2177:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm16, 231
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpermq ymm20, ymm17, 224
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm20, ymm21, 216
	vmovdqu64 ymm20, YMMWORD PTR [r10+128]
	vpternlogq ymm19, ymm18, ymm20, 216
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm16, 229
	vmovdqu64 ymm22, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm16, ymm21, 216
	vpsllq ymm21, ymm20, 1
	vpaddq ymm19, ymm19, ymm21
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm20, ymm16, 164
	vmovdqu64 ymm22, YMMWORD PTR [r10+152]
	vpternlogq ymm21, ymm20, ymm22, 216
	vpsllq ymm20, ymm21, 2
	vpaddq ymm19, ymm19, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm17, 236
	vmovdqu64 ymm22, YMMWORD PTR [r10+136]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpsubq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2177b
	mov rbx, rdi
	add rbx, 5376
	mov rdx, rdi
	add rdx, 2560
	mov rcx, rdi
	add rcx, 2560
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 2560
	mov rcx, rdi
	add rcx, 3328
	mov r8, rdi
	add r8, 4096
	mov eax, 8
2178:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vmovdqa64 ymm19, ymm16
	vmovdqu64 ymm20, YMMWORD PTR [r10+128]
	vpternlogq ymm19, ymm17, ymm20, 216
	vpermq ymm20, ymm18, 100
	vmovdqu64 ymm21, YMMWORD PTR [r10+152]
	vpternlogq ymm19, ymm20, ymm21, 216
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2178b
	mov rbx, rdi
	add rbx, 2560
	mov r8, rdi
	add r8, 5376
	mov eax, 8
2179:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpermq ymm17, ymm16, 87
	vpxorq ymm18, ymm18, ymm18
	vmovdqu64 ymm19, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm16, ymm19, 216
	vpaddq ymm17, ymm17, ymm18
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 2179b
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 2304
	mov rcx, rdi
	add rcx, 768
	mov r8, rdi
	add r8, 768
	mov eax, 8
2180:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm16, 224
	vmovdqu64 ymm21, YMMWORD PTR [r10+176]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpsllq ymm20, ymm19, 1
	vpermq ymm19, ymm16, 239
	vpermq ymm21, ymm17, 196
	vmovdqu64 ymm22, YMMWORD PTR [r10+128]
	vpternlogq ymm19, ymm21, ymm22, 216
	vpermq ymm21, ymm18, 36
	vmovdqu64 ymm22, YMMWORD PTR [r10+152]
	vpternlogq ymm19, ymm21, ymm22, 216
	vpaddq ymm20, ymm20, ymm19
	vmovdqu64 YMMWORD PTR [r8], ymm20
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2180b
	mov rbx, rdi
	add rbx, 4096
	mov rdx, rdi
	add rdx, 5376
	mov rcx, rdi
	add rcx, 5376
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 2560
	mov rdx, rdi
	add rdx, 5376
	mov rcx, rdi
	add rcx, 3328
	mov r8, rdi
	add r8, 3328
	mov eax, 8
2181:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpermq ymm19, ymm17, 164
	vpermq ymm20, ymm18, 232
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm16, 229
	vmovdqu64 ymm22, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpsubq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 2181b
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 768
	mov rcx, rdi
	add rcx, 768
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rbx, rdi
	add rbx, 768
	mov rdx, rdi
	add rdx, 5376
	mov r8, rdi
	add r8, 3328
	mov eax, 8
2182:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm19, ymm16, 233
	vmovdqu64 ymm20, YMMWORD PTR [r10+176]
	vpternlogq ymm18, ymm19, ymm20, 216
	vpermq ymm19, ymm17, 244
	vmovdqu64 ymm20, YMMWORD PTR [r10+128]
	vpternlogq ymm18, ymm19, ymm20, 216
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm17, 229
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpermq ymm20, ymm16, 224
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm20, ymm21, 216
	vpaddq ymm18, ymm18, ymm19
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2182b
	mov rbx, rdi
	add rbx, 768
	mov rdx, rdi
	add rdx, 5376
	mov r8, rdi
	add r8, 5376
	mov eax, 8
2183:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm19, ymm16, 247
	vmovdqu64 ymm20, YMMWORD PTR [r10+128]
	vpternlogq ymm18, ymm19, ymm20, 216
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm19, ymm20, 216
	vpsllq ymm19, ymm18, 2
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm20, ymm17, 236
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm18, ymm20, ymm21, 216
	vpaddq ymm19, ymm19, ymm18
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 2183b
	mov rbx, rdi
	add rbx, 3328
	mov rdx, rdi
	add rdx, 5376
	mov rcx, rdi
	add rcx, 5376
	vmovdqu64 ymm0, YMMWORD PTR [rbx]
	vmovdqu64 ymm1, YMMWORD PTR [rbx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rbx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rbx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rbx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rbx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rbx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rbx+224]
	vmovdqu64 ymm8, YMMWORD PTR [rdx]
	vmovdqu64 ymm9, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm10, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm11, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm12, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm13, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm14, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm15, YMMWORD PTR [rdx+224]
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rdx, rdi
	add rdx, 5376
	vmovdqu64 ymm0, YMMWORD PTR [rdx]
	vmovdqu64 ymm1, YMMWORD PTR [rdx+32]
	vmovdqu64 ymm2, YMMWORD PTR [rdx+64]
	vmovdqu64 ymm3, YMMWORD PTR [rdx+96]
	vmovdqu64 ymm4, YMMWORD PTR [rdx+128]
	vmovdqu64 ymm5, YMMWORD PTR [rdx+160]
	vmovdqu64 ymm6, YMMWORD PTR [rdx+192]
	vmovdqu64 ymm7, YMMWORD PTR [rdx+224]
	sub rdi, 2240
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
	mov r10, rdi
	add r10, 3296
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
	mov r12, rsi
	mov esi, 736
	mov edx, 736
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 784
	mov edx, 784
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 832
	mov edx, 832
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov rbx, QWORD PTR [rdi+1456]
	mov rbp, QWORD PTR [rdi+1464]
	mov r12, QWORD PTR [rdi+1472]
	mov r13, QWORD PTR [rdi+1480]
	mov r14, QWORD PTR [rdi+1488]
	mov r15, QWORD PTR [rdi+1496]
	ret
	.p2align 6
