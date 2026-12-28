.intel_syntax noprefix
.text
.p2align 6
.globl m_vg_p384_mul_base_ifma

m_vg_p384_mul_base_ifma:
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
	xor eax, eax
	mov QWORD PTR [rdi+2000], rax
	mov eax, 62
	mov QWORD PTR [rdi+2008], rax
	mov eax, 63
	mov QWORD PTR [rdi+2016], rax
	mov eax, 61
	mov QWORD PTR [rdi+2024], rax
	mov eax, 69905
	mov QWORD PTR [rdi+2032], rax
	mov eax, 4369
	mov QWORD PTR [rdi+2040], rax
	movabs rax, 128849018910
	mov QWORD PTR [rdi+2048], rax
	movabs rax, 4294967296
	mov QWORD PTR [rdi+2056], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+2064], rax
	movabs rax, 281483566645246
	mov QWORD PTR [rdi+2072], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+2080], rax
	movabs rax, 562941363486717
	mov QWORD PTR [rdi+2088], rax
	movabs rax, 562949953421310
	mov QWORD PTR [rdi+2096], rax
	mov QWORD PTR [rdi+2104], rax
	mov QWORD PTR [rdi+2112], rax
	mov QWORD PTR [rdi+2120], rax
	mov QWORD PTR [rdi+2128], rax
	mov r10, rdi
	add r10, 1760
	lea r9, [rip+VG_P384_HCOMB64]
	mov r11, rdi
	add r11, 1696
	add rdi, 2240
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 0
	mov rbx, r11
	add rbx, 0
	mov rcx, rdi
	add rcx, 0
	call m_vg_p384_sel_x1_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 3072
	mov rbx, r11
	add rbx, 3
	mov rcx, rdi
	add rcx, 256
	call m_vg_p384_sel_x1_ifma
	lea rbx, QWORD PTR [rdi]
	lea rdx, QWORD PTR [rdi+256]
	lea r8, QWORD PTR [rdi+512]
	call m_vg_p384_lin_sub_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 6144
	mov rbx, r11
	add rbx, 6
	mov rcx, rdi
	add rcx, 768
	call m_vg_p384_sel_x1_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 9216
	mov rbx, r11
	add rbx, 9
	mov rcx, rdi
	add rcx, 1024
	call m_vg_p384_sel_x1_ifma
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+1280]
	call m_vg_p384_lin_sub_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 12288
	mov rbx, r11
	add rbx, 12
	mov rcx, rdi
	add rcx, 1536
	call m_vg_p384_sel_x1_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 15360
	mov rbx, r11
	add rbx, 15
	mov rcx, rdi
	add rcx, 1792
	call m_vg_p384_sel_x1_ifma
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+2048]
	call m_vg_p384_lin_sub_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 18432
	mov rbx, r11
	add rbx, 18
	mov rcx, rdi
	add rcx, 2304
	call m_vg_p384_sel_x1_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 21504
	mov rbx, r11
	add rbx, 21
	mov rcx, rdi
	add rcx, 2560
	call m_vg_p384_sel_x1_ifma
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2816]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+3072]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+2304]
	call m_vg_p384_lin_add_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 18432
	mov rbx, r11
	add rbx, 18
	mov rcx, rdi
	add rcx, 2560
	call m_vg_p384_sel_y1_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 21504
	mov rbx, r11
	add rbx, 21
	mov rcx, rdi
	add rcx, 3328
	call m_vg_p384_sel_y1_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+3584]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2560]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+3328]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+512]
	lea rcx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+3072]
	lea rax, QWORD PTR [rdi+3328]
	lea r12, QWORD PTR [rdi+1280]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+3328]
	lea rax, QWORD PTR [rdi+3328]
	lea r12, QWORD PTR [rdi+3072]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+3584]
	lea r8, QWORD PTR [rdi+3328]
	lea rax, QWORD PTR [rdi+3328]
	lea r12, QWORD PTR [rdi+3584]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+3584]
	lea r8, QWORD PTR [rdi+3584]
	lea rax, QWORD PTR [rdi+2816]
	lea r12, QWORD PTR [rdi+2048]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+2816]
	lea rax, QWORD PTR [rdi+2304]
	lea r12, QWORD PTR [rdi+3840]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+2048]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+3840]
	call m_vg_p384_lin_dsub_ifma
	lea rbx, QWORD PTR [rdi+3584]
	lea rdx, QWORD PTR [rdi+3840]
	lea rcx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2304]
	lea rax, QWORD PTR [rdi+2560]
	lea r12, QWORD PTR [rdi+3840]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2560]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+1536]
	call m_vg_p384_lin_add_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 12288
	mov rbx, r11
	add rbx, 12
	mov rcx, rdi
	add rcx, 1792
	call m_vg_p384_sel_y1_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 15360
	mov rbx, r11
	add rbx, 15
	mov rcx, rdi
	add rcx, 3840
	call m_vg_p384_sel_y1_ifma
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+3840]
	lea r8, QWORD PTR [rdi+3584]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+2816]
	lea rcx, QWORD PTR [rdi+3584]
	lea r8, QWORD PTR [rdi+3072]
	lea rax, QWORD PTR [rdi+3072]
	lea r12, QWORD PTR [rdi+3584]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+1792]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+3584]
	lea rdx, QWORD PTR [rdi+3584]
	lea rcx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+2304]
	lea rax, QWORD PTR [rdi+1792]
	lea r12, QWORD PTR [rdi+3840]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+1792]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+3072]
	call m_vg_p384_lin_dsub_ifma
	lea rbx, QWORD PTR [rdi+3584]
	lea rdx, QWORD PTR [rdi+3072]
	lea rcx, QWORD PTR [rdi+1280]
	lea r8, QWORD PTR [rdi+512]
	lea rax, QWORD PTR [rdi+512]
	lea r12, QWORD PTR [rdi+3072]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+512]
	lea r8, QWORD PTR [rdi+512]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+3840]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+768]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+1280]
	lea rcx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+2816]
	lea rax, QWORD PTR [rdi+768]
	lea r12, QWORD PTR [rdi+1280]
	call m_vg_p384_pair8_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 6144
	mov rbx, r11
	add rbx, 6
	mov rcx, rdi
	add rcx, 3840
	call m_vg_p384_sel_y1_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 9216
	mov rbx, r11
	add rbx, 9
	mov rcx, rdi
	add rcx, 1024
	call m_vg_p384_sel_y1_ifma
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+3584]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+3840]
	lea r8, QWORD PTR [rdi+3840]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+3584]
	lea rdx, QWORD PTR [rdi+3072]
	lea rcx, QWORD PTR [rdi+3840]
	lea r8, QWORD PTR [rdi+2304]
	lea rax, QWORD PTR [rdi+3840]
	lea r12, QWORD PTR [rdi+3072]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi]
	lea r8, QWORD PTR [rdi]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+3840]
	lea rcx, QWORD PTR [rdi]
	lea r8, QWORD PTR [rdi+2816]
	lea rax, QWORD PTR [rdi+2816]
	lea r12, QWORD PTR [rdi]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+2816]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+1280]
	call m_vg_p384_lin_dsub_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 0
	mov rbx, r11
	add rbx, 0
	mov rcx, rdi
	add rcx, 256
	call m_vg_p384_sel_y1_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 3072
	mov rbx, r11
	add rbx, 3
	mov rcx, rdi
	add rcx, 3584
	call m_vg_p384_sel_y1_ifma
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi+3584]
	lea r8, QWORD PTR [rdi+1024]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+1280]
	lea rcx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+768]
	lea rax, QWORD PTR [rdi+768]
	lea r12, QWORD PTR [rdi+1024]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+768]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+3584]
	lea rdx, QWORD PTR [rdi+256]
	lea r8, QWORD PTR [rdi+256]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+1024]
	lea rcx, QWORD PTR [rdi+256]
	lea r8, QWORD PTR [rdi+2304]
	lea rax, QWORD PTR [rdi+2304]
	lea r12, QWORD PTR [rdi+256]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi]
	lea rdx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+2304]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi]
	lea rdx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi]
	call m_vg_p384_lin_dsub_ifma
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+3584]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+3072]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi]
	lea rcx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+3584]
	lea rax, QWORD PTR [rdi+3072]
	lea r12, QWORD PTR [rdi]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+3072]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi]
	lea r8, QWORD PTR [rdi+256]
	call m_vg_p384_lin_dbl_ifma
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+1024]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+1792]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+512]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2048]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi+256]
	lea rcx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+3584]
	lea rax, QWORD PTR [rdi+3584]
	lea r12, QWORD PTR [rdi+2048]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+3584]
	lea rdx, QWORD PTR [rdi]
	lea rcx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+3584]
	lea rax, QWORD PTR [rdi+1792]
	lea r12, QWORD PTR [rdi+256]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+512]
	lea r8, QWORD PTR [rdi+512]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+2048]
	lea rcx, QWORD PTR [rdi+512]
	lea r8, QWORD PTR [rdi+1792]
	lea rax, QWORD PTR [rdi+512]
	lea r12, QWORD PTR [rdi+2560]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi+512]
	lea r8, QWORD PTR [rdi+512]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi+512]
	lea r8, QWORD PTR [rdi+256]
	call m_vg_p384_lin_dsub_ifma
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+2304]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+256]
	lea rcx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+3584]
	lea rax, QWORD PTR [rdi+3584]
	lea r12, QWORD PTR [rdi+2304]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+3584]
	lea r8, QWORD PTR [rdi+3584]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+2560]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+3072]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+1024]
	lea rcx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+1792]
	lea rax, QWORD PTR [rdi+1792]
	lea r12, QWORD PTR [rdi+3072]
	call m_vg_p384_pair8_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 0
	mov rbx, r11
	add rbx, 0
	mov rcx, rdi
	add rcx, 1024
	call m_vg_p384_sel_x0_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 3072
	mov rbx, r11
	add rbx, 3
	mov rcx, rdi
	add rcx, 2560
	call m_vg_p384_sel_x0_ifma
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+768]
	call m_vg_p384_lin_sub_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 6144
	mov rbx, r11
	add rbx, 6
	mov rcx, rdi
	add rcx, 256
	call m_vg_p384_sel_x0_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 9216
	mov rbx, r11
	add rbx, 9
	mov rcx, rdi
	add rcx, 2048
	call m_vg_p384_sel_x0_ifma
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+2816]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+1792]
	lea rcx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+768]
	lea rax, QWORD PTR [rdi+2816]
	lea r12, QWORD PTR [rdi+1280]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+2816]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+2304]
	call m_vg_p384_lin_dsub_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 12288
	mov rbx, r11
	add rbx, 12
	mov rcx, rdi
	add rcx, 3840
	call m_vg_p384_sel_x0_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 15360
	mov rbx, r11
	add rbx, 15
	mov rcx, rdi
	add rcx, 1536
	call m_vg_p384_sel_x0_ifma
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+4096]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+2304]
	lea rcx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+1280]
	lea rax, QWORD PTR [rdi+4096]
	lea r12, QWORD PTR [rdi+2304]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+4096]
	call m_vg_p384_lin_add_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 18432
	mov rbx, r11
	add rbx, 18
	mov rcx, rdi
	add rcx, 3072
	call m_vg_p384_sel_x0_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 21504
	mov rbx, r11
	add rbx, 21
	mov rcx, rdi
	add rcx, 1792
	call m_vg_p384_sel_x0_ifma
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+4352]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+4608]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+3072]
	call m_vg_p384_lin_add_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 18432
	mov rbx, r11
	add rbx, 18
	mov rcx, rdi
	add rcx, 1792
	call m_vg_p384_sel_y0_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 21504
	mov rbx, r11
	add rbx, 21
	mov rcx, rdi
	add rcx, 4864
	call m_vg_p384_sel_y0_ifma
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+4864]
	lea r8, QWORD PTR [rdi+5120]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+2304]
	lea rcx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+2304]
	lea rax, QWORD PTR [rdi+2304]
	lea r12, QWORD PTR [rdi+5120]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2304]
	lea rcx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+5120]
	lea rax, QWORD PTR [rdi+4352]
	lea r12, QWORD PTR [rdi+5376]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+2304]
	lea rcx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+4352]
	lea rax, QWORD PTR [rdi+3072]
	lea r12, QWORD PTR [rdi+5632]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+5632]
	lea rdx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+5376]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+5632]
	lea rdx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+5632]
	call m_vg_p384_lin_dsub_ifma
	lea rbx, QWORD PTR [rdi+4864]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+1792]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+5632]
	lea rcx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+3072]
	lea rax, QWORD PTR [rdi+1792]
	lea r12, QWORD PTR [rdi+5632]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+5632]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+1792]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+5632]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+1280]
	lea rcx, QWORD PTR [rdi+5632]
	lea r8, QWORD PTR [rdi+4608]
	lea rax, QWORD PTR [rdi+4608]
	lea r12, QWORD PTR [rdi+5632]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+3840]
	lea r8, QWORD PTR [rdi+3840]
	call m_vg_p384_lin_add_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 12288
	mov rbx, r11
	add rbx, 12
	mov rcx, rdi
	add rcx, 1536
	call m_vg_p384_sel_y0_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 15360
	mov rbx, r11
	add rbx, 15
	mov rcx, rdi
	add rcx, 1280
	call m_vg_p384_sel_y0_ifma
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+1280]
	lea r8, QWORD PTR [rdi+5120]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+4352]
	lea rcx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+4608]
	lea rax, QWORD PTR [rdi+4608]
	lea r12, QWORD PTR [rdi+5120]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+1536]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+5120]
	lea rcx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+3072]
	lea rax, QWORD PTR [rdi+1536]
	lea r12, QWORD PTR [rdi+1280]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+1536]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+4608]
	call m_vg_p384_lin_dsub_ifma
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+4608]
	lea rcx, QWORD PTR [rdi+5632]
	lea r8, QWORD PTR [rdi+768]
	lea rax, QWORD PTR [rdi+768]
	lea r12, QWORD PTR [rdi+4608]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+768]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+1280]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+256]
	lea r8, QWORD PTR [rdi+256]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+5632]
	lea rcx, QWORD PTR [rdi+256]
	lea r8, QWORD PTR [rdi+4352]
	lea rax, QWORD PTR [rdi+256]
	lea r12, QWORD PTR [rdi+5632]
	call m_vg_p384_pair8_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 6144
	mov rbx, r11
	add rbx, 6
	mov rcx, rdi
	add rcx, 1280
	call m_vg_p384_sel_y0_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 9216
	mov rbx, r11
	add rbx, 9
	mov rcx, rdi
	add rcx, 2048
	call m_vg_p384_sel_y0_ifma
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+5120]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+1280]
	lea r8, QWORD PTR [rdi+1280]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+4608]
	lea rcx, QWORD PTR [rdi+1280]
	lea r8, QWORD PTR [rdi+3072]
	lea rax, QWORD PTR [rdi+1280]
	lea r12, QWORD PTR [rdi+4608]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+1024]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+1280]
	lea rcx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+4352]
	lea rax, QWORD PTR [rdi+4352]
	lea r12, QWORD PTR [rdi+1024]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+5632]
	lea rdx, QWORD PTR [rdi+4352]
	lea r8, QWORD PTR [rdi+4352]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+5632]
	lea rdx, QWORD PTR [rdi+4352]
	lea r8, QWORD PTR [rdi+5632]
	call m_vg_p384_lin_dsub_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 0
	mov rbx, r11
	add rbx, 0
	mov rcx, rdi
	add rcx, 2560
	call m_vg_p384_sel_y0_ifma
	mov r8, r11
	add r8, 304
	mov rdx, r9
	add rdx, 3072
	mov rbx, r11
	add rbx, 3
	mov rcx, rdi
	add rcx, 5120
	call m_vg_p384_sel_y0_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+2048]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+5632]
	lea rcx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+256]
	lea rax, QWORD PTR [rdi+256]
	lea r12, QWORD PTR [rdi+2048]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+256]
	lea r8, QWORD PTR [rdi+256]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2560]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+2048]
	lea rcx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+3072]
	lea rax, QWORD PTR [rdi+3072]
	lea r12, QWORD PTR [rdi+2560]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+3072]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+1024]
	call m_vg_p384_lin_dsub_ifma
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+4352]
	lea r8, QWORD PTR [rdi+5120]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+4608]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+1024]
	lea rcx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+4608]
	lea rax, QWORD PTR [rdi+4608]
	lea r12, QWORD PTR [rdi+5120]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+4608]
	lea r8, QWORD PTR [rdi+4608]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+512]
	lea r8, QWORD PTR [rdi+2560]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+512]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+1024]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+3584]
	lea r8, QWORD PTR [rdi+2048]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+3584]
	lea rdx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+4096]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi]
	lea r8, QWORD PTR [rdi]
	call m_vg_p384_lin_dbl_ifma
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+5120]
	lea rcx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi]
	lea rax, QWORD PTR [rdi]
	lea r12, QWORD PTR [rdi+3328]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi]
	lea rcx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi]
	lea rax, QWORD PTR [rdi]
	lea r12, QWORD PTR [rdi+2048]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi]
	lea r8, QWORD PTR [rdi+2560]
	call m_vg_p384_lin_dbl_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+2560]
	lea rcx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+2048]
	lea rax, QWORD PTR [rdi+2560]
	lea r12, QWORD PTR [rdi+5120]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi]
	lea rcx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+2560]
	lea rax, QWORD PTR [rdi+2560]
	lea r12, QWORD PTR [rdi+1024]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+5120]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+1024]
	call m_vg_p384_lin_dsub_ifma
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+1024]
	lea rcx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+2560]
	lea rax, QWORD PTR [rdi+2560]
	lea r12, QWORD PTR [rdi+4096]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2560]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+512]
	lea r8, QWORD PTR [rdi+512]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+4352]
	lea r8, QWORD PTR [rdi+2816]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+4096]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+1024]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+1536]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+5376]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+768]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+3072]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+256]
	lea r8, QWORD PTR [rdi+4352]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi+4608]
	lea r8, QWORD PTR [rdi+4608]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+512]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+3328]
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
	call m_vg_p384_mul4_ifma
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+3328]
	lea rax, QWORD PTR [rdi+3328]
	lea r12, QWORD PTR [rdi+1024]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+3328]
	lea rax, QWORD PTR [rdi+3328]
	lea r12, QWORD PTR [rdi+5376]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+4096]
	call m_vg_p384_lin_dbl_ifma
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+4096]
	lea rcx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+5376]
	lea rax, QWORD PTR [rdi+4096]
	lea r12, QWORD PTR [rdi+2816]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+4096]
	lea rax, QWORD PTR [rdi+1536]
	lea r12, QWORD PTR [rdi+512]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+512]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+2816]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+512]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+512]
	call m_vg_p384_lin_dsub_ifma
	lea rbx, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+512]
	lea rcx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+1536]
	lea rax, QWORD PTR [rdi+768]
	lea r12, QWORD PTR [rdi+512]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+512]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+768]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+4096]
	lea rcx, QWORD PTR [rdi+4352]
	lea r8, QWORD PTR [rdi+1024]
	lea rax, QWORD PTR [rdi+1024]
	lea r12, QWORD PTR [rdi+4352]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+4352]
	lea rcx, QWORD PTR [rdi+4608]
	lea r8, QWORD PTR [rdi+1536]
	lea rax, QWORD PTR [rdi+1536]
	lea r12, QWORD PTR [rdi+4608]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+1536]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+1024]
	call m_vg_p384_lin_dsub_ifma
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+4096]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+3072]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+1024]
	lea rcx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+4096]
	lea rax, QWORD PTR [rdi+3072]
	lea r12, QWORD PTR [rdi+1024]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+3072]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+4608]
	call m_vg_p384_lin_dbl_ifma
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+4352]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+2816]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+512]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+4608]
	lea rcx, QWORD PTR [rdi+512]
	lea r8, QWORD PTR [rdi+4096]
	lea rax, QWORD PTR [rdi+4096]
	lea r12, QWORD PTR [rdi+512]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+1024]
	lea rcx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+4096]
	lea rax, QWORD PTR [rdi+2816]
	lea r12, QWORD PTR [rdi+4608]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+768]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+512]
	lea rdx, QWORD PTR [rdi+512]
	lea rcx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+2816]
	lea rax, QWORD PTR [rdi+768]
	lea r12, QWORD PTR [rdi+5376]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+768]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+4608]
	call m_vg_p384_lin_dsub_ifma
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+5120]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+512]
	lea rdx, QWORD PTR [rdi+4608]
	lea rcx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+4096]
	lea rax, QWORD PTR [rdi+4096]
	lea r12, QWORD PTR [rdi+5120]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+4096]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+5376]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2560]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+4352]
	lea rcx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2816]
	lea rax, QWORD PTR [rdi+2816]
	lea r12, QWORD PTR [rdi+2560]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+3328]
	call m_vg_p384_lin_dbl_ifma
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+2816]
	lea rcx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+3328]
	lea rax, QWORD PTR [rdi+3328]
	lea r12, QWORD PTR [rdi+2304]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+3328]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+5120]
	call m_vg_p384_lin_dsub_ifma
	lea rbx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+1024]
	call m_vg_p384_lin_dbl_ifma
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+5120]
	lea rcx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+1024]
	lea rax, QWORD PTR [rdi+1024]
	lea r12, QWORD PTR [rdi+2304]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+1024]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+2560]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+5120]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+3328]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+768]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+1024]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+2304]
	lea rcx, QWORD PTR [rdi+2304]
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
	call m_vg_p384_mul4_ifma
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+2560]
	mov eax, 8
20:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 20b
	lea rbx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+4096]
	mov eax, 8
21:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 21b
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2560]
	lea rcx, QWORD PTR [rdi+2560]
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
	call m_vg_p384_mul4_ifma
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2560]
	mov eax, 8
22:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 22b
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+2560]
	lea rcx, QWORD PTR [rdi+2560]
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
	call m_vg_p384_mul4_ifma
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2560]
	lea rcx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+2560]
	lea rax, QWORD PTR [rdi+5120]
	lea r12, QWORD PTR [rdi+2304]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+4096]
	call m_vg_p384_lin_dbl_ifma
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+4096]
	lea rcx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+2560]
	lea rax, QWORD PTR [rdi+2560]
	lea r12, QWORD PTR [rdi+768]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+2304]
	lea rcx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+2560]
	lea rax, QWORD PTR [rdi+2560]
	lea r12, QWORD PTR [rdi+3328]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+768]
	lea rcx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+2560]
	lea rax, QWORD PTR [rdi+2560]
	lea r12, QWORD PTR [rdi+1024]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2560]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+3328]
	call m_vg_p384_lin_dsub_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2304]
	mov eax, 8
23:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 23b
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+4096]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+2816]
	mov eax, 8
24:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 24b
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+2816]
	lea rax, QWORD PTR [rdi+4096]
	lea r12, QWORD PTR [rdi+3328]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+4096]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+1024]
	mov eax, 8
25:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 25b
	lea rbx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+768]
	call m_vg_p384_lin_dbl_ifma
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2560]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+2304]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+768]
	lea rcx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+2816]
	lea rax, QWORD PTR [rdi+2816]
	lea r12, QWORD PTR [rdi+2304]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2816]
	lea rax, QWORD PTR [rdi+2816]
	lea r12, QWORD PTR [rdi+2560]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+4096]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2304]
	lea rcx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+2816]
	lea rax, QWORD PTR [rdi+2816]
	lea r12, QWORD PTR [rdi+4096]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+2816]
	call m_vg_p384_lin_sub_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+2560]
	call m_vg_p384_lin_dsub_ifma
	lea rbx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+3328]
	call m_vg_p384_lin_dbl_ifma
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2560]
	lea rcx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+3328]
	lea rax, QWORD PTR [rdi+3328]
	lea r12, QWORD PTR [rdi+5120]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+3328]
	call m_vg_p384_lin_add_ifma
	lea rbx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+4096]
	call m_vg_p384_lin_dbl_ifma
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+4096]
	lea rcx, QWORD PTR [rdi+4096]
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
	call m_vg_p384_mul4_ifma
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+2816]
	lea rcx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+2560]
	mov eax, 8
26:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm20, ymm17, 229
	vmovdqu64 ymm21, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm20, ymm21, 216
	vmovdqu64 ymm20, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm18, ymm20, 216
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
	jne 26b
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+2816]
	lea rcx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+2304]
	mov eax, 8
27:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqu64 ymm18, YMMWORD PTR [rcx]
	vpxorq ymm19, ymm19, ymm19
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm19, ymm16, ymm20, 216
	vmovdqu64 ymm20, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm18, ymm20, 216
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm21, ymm17, 229
	vmovdqu64 ymm22, YMMWORD PTR [r10+144]
	vpternlogq ymm20, ymm21, ymm22, 216
	vpaddq ymm19, ymm19, ymm20
	vmovdqu64 YMMWORD PTR [r8], ymm19
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 27b
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+5120]
	lea rcx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2304]
	lea rax, QWORD PTR [rdi+2304]
	lea r12, QWORD PTR [rdi+2560]
	call m_vg_p384_pair8_ifma
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+2816]
	lea rcx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+2816]
	mov eax, 8
28:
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
	vpermq ymm21, ymm18, 212
	vmovdqu64 ymm22, YMMWORD PTR [r10+128]
	vpternlogq ymm19, ymm21, ymm22, 216
	vpermq ymm21, ymm17, 36
	vmovdqu64 ymm22, YMMWORD PTR [r10+152]
	vpternlogq ymm19, ymm21, ymm22, 216
	vpaddq ymm20, ymm20, ymm19
	vpxorq ymm19, ymm19, ymm19
	vmovdqu64 ymm21, YMMWORD PTR [r10+136]
	vpternlogq ymm19, ymm17, ymm21, 216
	vpsubq ymm20, ymm20, ymm19
	vmovdqu64 YMMWORD PTR [r8], ymm20
	add r8, 32
	add rbx, 32
	add rdx, 32
	add rcx, 32
	sub rax, 1
	jne 28b
	lea rbx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+5120]
	mov eax, 8
29:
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
	jne 29b
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+5120]
	lea rcx, QWORD PTR [rdi+5120]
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
	call m_vg_p384_mul4_ifma
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+2816]
	mov eax, 8
210:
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
	jne 210b
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+2560]
	lea rcx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+1024]
	mov eax, 8
211:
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
	jne 211b
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+1024]
	lea rcx, QWORD PTR [rdi+1024]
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
	call m_vg_p384_mul4_ifma
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+2560]
	lea rcx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+2560]
	mov eax, 8
212:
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
	jne 212b
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+4096]
	mov eax, 8
213:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm19, ymm16, 231
	vmovdqu64 ymm20, YMMWORD PTR [r10+144]
	vpternlogq ymm18, ymm19, ymm20, 216
	vpermq ymm19, ymm17, 224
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
	jne 213b
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+2816]
	mov eax, 8
214:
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
	jne 214b
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+4096]
	lea rcx, QWORD PTR [rdi+4096]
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
	call m_vg_p384_mul4_ifma
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+2560]
	mov eax, 8
215:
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
	jne 215b
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+4096]
	lea rcx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+5120]
	mov eax, 8
216:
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
	jne 216b
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+5120]
	lea rcx, QWORD PTR [rdi+5120]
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
	call m_vg_p384_mul4_ifma
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+5120]
	lea rcx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+2816]
	mov eax, 8
217:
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
	jne 217b
	lea rbx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+2560]
	mov eax, 8
218:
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
	jne 218b
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+2304]
	mov eax, 8
219:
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
	jne 219b
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+2560]
	lea rcx, QWORD PTR [rdi+2560]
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
	call m_vg_p384_mul4_ifma
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+2560]
	lea rcx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+4096]
	mov eax, 8
220:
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
	jne 220b
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+2304]
	lea rcx, QWORD PTR [rdi+2304]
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
	call m_vg_p384_mul4_ifma
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+4096]
	mov eax, 8
221:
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
	jne 221b
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2560]
	mov eax, 8
222:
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
	jne 222b
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+2560]
	lea rcx, QWORD PTR [rdi+2560]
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
	call m_vg_p384_mul4_ifma
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	mov rdx, rdi
	add rdx, 2560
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
	mov esi, 736
	mov edx, 736
	mov ecx, 880
	call m_vg_p384_mul_mod_p_adx
	mov esi, 784
	mov edx, 784
	mov ecx, 880
	call m_vg_p384_mul_mod_p_adx
	mov esi, 832
	mov edx, 832
	mov ecx, 880
	call m_vg_p384_mul_mod_p_adx
	mov rbx, QWORD PTR [rdi+1456]
	mov r12, QWORD PTR [rdi+1472]
	mov r13, QWORD PTR [rdi+1480]
	mov r14, QWORD PTR [rdi+1488]
	mov r15, QWORD PTR [rdi+1496]
	ret

.p2align 6
.globl m_vg_p384_mul_mod_p_adx

m_vg_p384_mul_mod_p_adx:
	mov esi, esi
	mov edx, edx
	mov ecx, ecx
	movq xmm0, rbx
	movq xmm1, r12
	movq xmm2, r13
	movq xmm3, r14
	movq xmm4, r15
	movq xmm5, rsi
	mov rbx, rdx
	add rbx, rdi
	add rcx, rdi
	cmp rbx, rcx
	je 20f
	mov r14, QWORD PTR [rcx]
	mov r15, QWORD PTR [rcx+8]
	mov r8, QWORD PTR [rcx+16]
	mov r9, QWORD PTR [rcx+24]
	mov r10, QWORD PTR [rcx+32]
	mov r11, QWORD PTR [rcx+40]
	mov QWORD PTR [rdi+4048], r14
	mov QWORD PTR [rdi+4056], r15
	mov QWORD PTR [rdi+4064], r8
	mov QWORD PTR [rdi+4072], r9
	mov QWORD PTR [rdi+4080], r10
	mov QWORD PTR [rdi+4088], r11
	mov rdx, QWORD PTR [rbx]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rdi+4048]
	mulx r10, rax, QWORD PTR [rdi+4056]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rdi+4064]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rdi+4072]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rdi+4080]
	adcx r12, rax
	mulx r14, rax, QWORD PTR [rdi+4088]
	adcx r13, rax
	adcx r14, rsi
	xor r15d, r15d
	movabs rdx, 4294967297
	imul rdx, r8
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r8, rcx
	xor esi, esi
	add rax, r8
	adc rcx, rdx
	adc rsi, rsi
	sub r9, rax
	sbb r10, rcx
	sbb r11, rsi
	sbb r12, 0
	sbb r13, 0
	sbb rdx, 0
	add r14, rdx
	adc r15, 0
	xor r8d, r8d
	mov rdx, QWORD PTR [rbx+8]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+4048]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+4056]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+4064]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+4072]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+4080]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+4088]
	adox r14, rax
	adcx r15, rcx
	adox r15, rsi
	adcx r8, rsi
	adox r8, rsi
	movabs rdx, 4294967297
	imul rdx, r9
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r9, rcx
	xor esi, esi
	add rax, r9
	adc rcx, rdx
	adc rsi, rsi
	sub r10, rax
	sbb r11, rcx
	sbb r12, rsi
	sbb r13, 0
	sbb r14, 0
	sbb rdx, 0
	add r15, rdx
	adc r8, 0
	xor r9d, r9d
	mov rdx, QWORD PTR [rbx+16]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+4048]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rdi+4056]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+4064]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+4072]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+4080]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+4088]
	adox r15, rax
	adcx r8, rcx
	adox r8, rsi
	adcx r9, rsi
	adox r9, rsi
	movabs rdx, 4294967297
	imul rdx, r10
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r10, rcx
	xor esi, esi
	add rax, r10
	adc rcx, rdx
	adc rsi, rsi
	sub r11, rax
	sbb r12, rcx
	sbb r13, rsi
	sbb r14, 0
	sbb r15, 0
	sbb rdx, 0
	add r8, rdx
	adc r9, 0
	xor r10d, r10d
	mov rdx, QWORD PTR [rbx+24]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+4048]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rdi+4056]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+4064]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+4072]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+4080]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+4088]
	adox r8, rax
	adcx r9, rcx
	adox r9, rsi
	adcx r10, rsi
	adox r10, rsi
	movabs rdx, 4294967297
	imul rdx, r11
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r11, rcx
	xor esi, esi
	add rax, r11
	adc rcx, rdx
	adc rsi, rsi
	sub r12, rax
	sbb r13, rcx
	sbb r14, rsi
	sbb r15, 0
	sbb r8, 0
	sbb rdx, 0
	add r9, rdx
	adc r10, 0
	xor r11d, r11d
	mov rdx, QWORD PTR [rbx+32]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+4048]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rdi+4056]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+4064]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+4072]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+4080]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+4088]
	adox r9, rax
	adcx r10, rcx
	adox r10, rsi
	adcx r11, rsi
	adox r11, rsi
	movabs rdx, 4294967297
	imul rdx, r12
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r12, rcx
	xor esi, esi
	add rax, r12
	adc rcx, rdx
	adc rsi, rsi
	sub r13, rax
	sbb r14, rcx
	sbb r15, rsi
	sbb r8, 0
	sbb r9, 0
	sbb rdx, 0
	add r10, rdx
	adc r11, 0
	xor r12d, r12d
	mov rdx, QWORD PTR [rbx+40]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rdi+4048]
	adox r13, rax
	adcx r14, rcx
	mulx rcx, rax, QWORD PTR [rdi+4056]
	adox r14, rax
	adcx r15, rcx
	mulx rcx, rax, QWORD PTR [rdi+4064]
	adox r15, rax
	adcx r8, rcx
	mulx rcx, rax, QWORD PTR [rdi+4072]
	adox r8, rax
	adcx r9, rcx
	mulx rcx, rax, QWORD PTR [rdi+4080]
	adox r9, rax
	adcx r10, rcx
	mulx rcx, rax, QWORD PTR [rdi+4088]
	adox r10, rax
	adcx r11, rcx
	adox r11, rsi
	adcx r12, rsi
	adox r12, rsi
	movabs rdx, 4294967297
	imul rdx, r13
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r13, rcx
	xor esi, esi
	add rax, r13
	adc rcx, rdx
	adc rsi, rsi
	sub r14, rax
	sbb r15, rcx
	sbb r8, rsi
	sbb r9, 0
	sbb r10, 0
	sbb rdx, 0
	add r11, rdx
	adc r12, 0
	xor r13d, r13d
	mov rax, -1
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rsi, rax
	shl rsi, 1
	sub r14, rcx
	sbb r15, rdx
	sbb r8, rsi
	sbb r9, rax
	sbb r10, rax
	sbb r11, rax
	sbb r12, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rsi, rax
	shl rsi, 1
	add r14, rcx
	adc r15, rdx
	adc r8, rsi
	adc r9, rax
	adc r10, rax
	adc r11, rax
	movq rbx, xmm5
	add rbx, rdi
	mov QWORD PTR [rbx], r14
	mov QWORD PTR [rbx+8], r15
	mov QWORD PTR [rbx+16], r8
	mov QWORD PTR [rbx+24], r9
	mov QWORD PTR [rbx+32], r10
	mov QWORD PTR [rbx+40], r11
	jmp 21f
20:
	add rsi, rdi
	mov r13, QWORD PTR [rbx]
	mov r14, QWORD PTR [rbx+8]
	mov r15, QWORD PTR [rbx+16]
	mov r10, QWORD PTR [rbx+24]
	mov r11, QWORD PTR [rbx+32]
	mov r12, QWORD PTR [rbx+40]
	mov QWORD PTR [rsi], r13
	mov QWORD PTR [rsi+8], r14
	mov QWORD PTR [rsi+16], r15
	mov QWORD PTR [rsi+24], r10
	mov QWORD PTR [rsi+32], r11
	mov QWORD PTR [rsi+40], r12
	mov rbx, rsi
	mov rdx, QWORD PTR [rbx]
	xor esi, esi
	mulx r9, r8, QWORD PTR [rbx+8]
	mulx r10, rax, QWORD PTR [rbx+16]
	adcx r9, rax
	mulx r11, rax, QWORD PTR [rbx+24]
	adcx r10, rax
	mulx r12, rax, QWORD PTR [rbx+32]
	adcx r11, rax
	mulx r13, rax, QWORD PTR [rbx+40]
	adcx r12, rax
	adcx r13, rsi
	mov QWORD PTR [rdi+4056], r8
	mov QWORD PTR [rdi+4064], r9
	mov rdx, QWORD PTR [rbx+8]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rbx+16]
	adox r10, rax
	adcx r11, rcx
	mulx rcx, rax, QWORD PTR [rbx+24]
	adox r11, rax
	adcx r12, rcx
	mulx rcx, rax, QWORD PTR [rbx+32]
	adox r12, rax
	adcx r13, rcx
	mulx r14, rax, QWORD PTR [rbx+40]
	adox r13, rax
	adcx r14, rsi
	adox r14, rsi
	mov rdx, QWORD PTR [rbx+16]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rbx+24]
	adox r12, rax
	adcx r13, rcx
	mulx rcx, rax, QWORD PTR [rbx+32]
	adox r13, rax
	adcx r14, rcx
	mulx r15, rax, QWORD PTR [rbx+40]
	adox r14, rax
	adcx r15, rsi
	adox r15, rsi
	mov rdx, QWORD PTR [rbx+24]
	xor esi, esi
	mulx rcx, rax, QWORD PTR [rbx+32]
	adox r14, rax
	adcx r15, rcx
	mulx r8, rax, QWORD PTR [rbx+40]
	adox r15, rax
	adcx r8, rsi
	adox r8, rsi
	mov rdx, QWORD PTR [rbx+32]
	xor esi, esi
	mulx r9, rax, QWORD PTR [rbx+40]
	adox r8, rax
	adcx r9, rsi
	adox r9, rsi
	xor esi, esi
	mov rdx, QWORD PTR [rbx]
	mulx rcx, rax, rdx
	adcx rsi, rsi
	adox rsi, rax
	mov QWORD PTR [rdi+4048], rsi
	mov rdx, QWORD PTR [rdi+4056]
	adcx rdx, rdx
	adox rdx, rcx
	mov QWORD PTR [rdi+4056], rdx
	mov rdx, QWORD PTR [rbx+8]
	mulx rcx, rax, rdx
	mov rdx, QWORD PTR [rdi+4064]
	adcx rdx, rdx
	adox rdx, rax
	mov QWORD PTR [rdi+4064], rdx
	adcx r10, r10
	adox r10, rcx
	mov rdx, QWORD PTR [rbx+16]
	mulx rcx, rax, rdx
	adcx r11, r11
	adox r11, rax
	adcx r12, r12
	adox r12, rcx
	mov rdx, QWORD PTR [rbx+24]
	mulx rcx, rax, rdx
	adcx r13, r13
	adox r13, rax
	adcx r14, r14
	adox r14, rcx
	mov rdx, QWORD PTR [rbx+32]
	mulx rcx, rax, rdx
	adcx r15, r15
	adox r15, rax
	adcx r8, r8
	adox r8, rcx
	mov rdx, QWORD PTR [rbx+40]
	mulx rcx, rax, rdx
	adcx r9, r9
	adox r9, rax
	mov edx, 0
	adcx rcx, rdx
	adox rcx, rdx
	mov QWORD PTR [rbx], r13
	mov QWORD PTR [rbx+8], r14
	mov QWORD PTR [rbx+16], r15
	mov QWORD PTR [rbx+24], r8
	mov QWORD PTR [rbx+32], r9
	mov QWORD PTR [rbx+40], rcx
	mov r13, QWORD PTR [rdi+4048]
	mov r14, QWORD PTR [rdi+4056]
	mov r15, QWORD PTR [rdi+4064]
	movabs rdx, 4294967297
	imul rdx, r13
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r13, rcx
	xor esi, esi
	add rax, r13
	adc rcx, rdx
	adc rsi, rsi
	sub r14, rax
	sbb r15, rcx
	sbb r10, rsi
	sbb r11, 0
	sbb r12, 0
	mov r13, rdx
	sbb r13, 0
	movabs rdx, 4294967297
	imul rdx, r14
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r14, rcx
	xor esi, esi
	add rax, r14
	adc rcx, rdx
	adc rsi, rsi
	sub r15, rax
	sbb r10, rcx
	sbb r11, rsi
	sbb r12, 0
	sbb r13, 0
	mov r14, rdx
	sbb r14, 0
	movabs rdx, 4294967297
	imul rdx, r15
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r15, rcx
	xor esi, esi
	add rax, r15
	adc rcx, rdx
	adc rsi, rsi
	sub r10, rax
	sbb r11, rcx
	sbb r12, rsi
	sbb r13, 0
	sbb r14, 0
	mov r15, rdx
	sbb r15, 0
	movabs rdx, 4294967297
	imul rdx, r10
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r10, rcx
	xor esi, esi
	add rax, r10
	adc rcx, rdx
	adc rsi, rsi
	sub r11, rax
	sbb r12, rcx
	sbb r13, rsi
	sbb r14, 0
	sbb r15, 0
	mov r10, rdx
	sbb r10, 0
	movabs rdx, 4294967297
	imul rdx, r11
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r11, rcx
	xor esi, esi
	add rax, r11
	adc rcx, rdx
	adc rsi, rsi
	sub r12, rax
	sbb r13, rcx
	sbb r14, rsi
	sbb r15, 0
	sbb r10, 0
	mov r11, rdx
	sbb r11, 0
	movabs rdx, 4294967297
	imul rdx, r12
	movabs rax, -4294967295
	mulx rax, rcx, rax
	mov ecx, -1
	mulx rcx, r12, rcx
	xor esi, esi
	add rax, r12
	adc rcx, rdx
	adc rsi, rsi
	sub r13, rax
	sbb r14, rcx
	sbb r15, rsi
	sbb r10, 0
	sbb r11, 0
	mov r12, rdx
	sbb r12, 0
	xor r8d, r8d
	add r13, QWORD PTR [rbx]
	adc r14, QWORD PTR [rbx+8]
	adc r15, QWORD PTR [rbx+16]
	adc r10, QWORD PTR [rbx+24]
	adc r11, QWORD PTR [rbx+32]
	adc r12, QWORD PTR [rbx+40]
	adc r8, 0
	mov rax, -1
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rsi, rax
	shl rsi, 1
	sub r13, rcx
	sbb r14, rdx
	sbb r15, rsi
	sbb r10, rax
	sbb r11, rax
	sbb r12, rax
	sbb r8, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rsi, rax
	shl rsi, 1
	add r13, rcx
	adc r14, rdx
	adc r15, rsi
	adc r10, rax
	adc r11, rax
	adc r12, rax
	mov QWORD PTR [rbx], r13
	mov QWORD PTR [rbx+8], r14
	mov QWORD PTR [rbx+16], r15
	mov QWORD PTR [rbx+24], r10
	mov QWORD PTR [rbx+32], r11
	mov QWORD PTR [rbx+40], r12
21:
	movq rbx, xmm0
	movq r12, xmm1
	movq r13, xmm2
	movq r14, xmm3
	movq r15, xmm4
	ret

.p2align 6
.globl m_vg_p384_mul4_ifma

m_vg_p384_mul4_ifma:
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
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpaddq ymm31, ymm8, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpaddq ymm30, ymm9, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10+64]
	vpaddq ymm29, ymm10, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [r10+32]
	vpaddq ymm28, ymm11, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [r10+32]
	vpaddq ymm27, ymm12, ymm27
	vmovdqu64 ymm26, YMMWORD PTR [r10+32]
	vpaddq ymm26, ymm13, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+32]
	vpaddq ymm25, ymm14, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10+32]
	vpaddq ymm24, ymm15, ymm24
	vpsrlq ymm23, ymm24, 48
	vpsllq ymm22, ymm23, 32
	vmovdqu64 ymm21, YMMWORD PTR [r10+96]
	vpandq ymm21, ymm24, ymm21
	vpsubq ymm31, ymm31, ymm22
	vpaddq ymm31, ymm31, ymm23
	vpaddq ymm29, ymm29, ymm22
	vpaddq ymm29, ymm29, ymm23
	vmovdqu64 ymm8, YMMWORD PTR [r10+96]
	vpandq ymm8, ymm31, ymm8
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
	vpaddq ymm9, ymm24, ymm31
	vpaddq ymm10, ymm23, ymm30
	vpaddq ymm11, ymm22, ymm29
	vpaddq ymm12, ymm20, ymm28
	vpaddq ymm13, ymm19, ymm27
	vpaddq ymm14, ymm18, ymm26
	vpaddq ymm15, ymm21, ymm25
	vpxorq ymm31, ymm31, ymm31
	vpmadd52luq ymm31, ymm7, ymm9
	vpxorq ymm30, ymm30, ymm30
	vpmadd52huq ymm30, ymm7, ymm9
	vpxorq ymm29, ymm29, ymm29
	vpmadd52luq ymm29, ymm7, ymm10
	vpxorq ymm28, ymm28, ymm28
	vpmadd52huq ymm28, ymm7, ymm10
	vpxorq ymm27, ymm27, ymm27
	vpmadd52luq ymm27, ymm7, ymm11
	vpxorq ymm26, ymm26, ymm26
	vpmadd52huq ymm26, ymm7, ymm11
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm7, ymm12
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm7, ymm12
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm7, ymm13
	vpxorq ymm22, ymm22, ymm22
	vpmadd52huq ymm22, ymm7, ymm13
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm7, ymm14
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm7, ymm14
	vpxorq ymm19, ymm19, ymm19
	vpmadd52luq ymm19, ymm7, ymm15
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm7, ymm15
	vpxorq ymm17, ymm17, ymm17
	vpmadd52huq ymm17, ymm7, ymm8
	vpmadd52luq ymm31, ymm6, ymm10
	vpmadd52huq ymm30, ymm6, ymm10
	vpmadd52luq ymm29, ymm6, ymm11
	vpmadd52huq ymm28, ymm6, ymm11
	vpmadd52luq ymm27, ymm6, ymm12
	vpmadd52huq ymm26, ymm6, ymm12
	vpmadd52luq ymm25, ymm6, ymm13
	vpmadd52huq ymm24, ymm6, ymm13
	vpmadd52luq ymm23, ymm6, ymm14
	vpmadd52huq ymm22, ymm6, ymm14
	vpmadd52luq ymm21, ymm6, ymm15
	vpmadd52huq ymm20, ymm6, ymm15
	vpmadd52huq ymm17, ymm6, ymm9
	vpmadd52luq ymm31, ymm5, ymm11
	vpmadd52huq ymm30, ymm5, ymm11
	vpmadd52luq ymm29, ymm5, ymm12
	vpmadd52huq ymm28, ymm5, ymm12
	vpmadd52luq ymm27, ymm5, ymm13
	vpmadd52huq ymm26, ymm5, ymm13
	vpmadd52luq ymm25, ymm5, ymm14
	vpmadd52huq ymm24, ymm5, ymm14
	vpmadd52luq ymm23, ymm5, ymm15
	vpmadd52huq ymm22, ymm5, ymm15
	vpmadd52huq ymm17, ymm5, ymm10
	vpmadd52luq ymm31, ymm4, ymm12
	vpmadd52huq ymm30, ymm4, ymm12
	vpmadd52luq ymm29, ymm4, ymm13
	vpmadd52huq ymm28, ymm4, ymm13
	vpmadd52luq ymm27, ymm4, ymm14
	vpmadd52huq ymm26, ymm4, ymm14
	vpmadd52luq ymm25, ymm4, ymm15
	vpmadd52huq ymm24, ymm4, ymm15
	vpmadd52huq ymm17, ymm4, ymm11
	vpmadd52luq ymm31, ymm3, ymm13
	vpmadd52huq ymm30, ymm3, ymm13
	vpmadd52luq ymm29, ymm3, ymm14
	vpmadd52huq ymm28, ymm3, ymm14
	vpmadd52luq ymm27, ymm3, ymm15
	vpmadd52huq ymm26, ymm3, ymm15
	vpmadd52huq ymm17, ymm3, ymm12
	vpmadd52luq ymm31, ymm2, ymm14
	vpmadd52huq ymm30, ymm2, ymm14
	vpmadd52luq ymm29, ymm2, ymm15
	vpmadd52huq ymm28, ymm2, ymm15
	vpmadd52huq ymm17, ymm2, ymm13
	vpmadd52luq ymm31, ymm1, ymm15
	vpmadd52huq ymm30, ymm1, ymm15
	vpmadd52huq ymm17, ymm1, ymm14
	vpmadd52huq ymm17, ymm0, ymm15
	vpsllq ymm17, ymm17, 4
	vpaddq ymm31, ymm31, ymm17
	vpsllq ymm30, ymm30, 4
	vpaddq ymm30, ymm29, ymm30
	vpsllq ymm29, ymm28, 4
	vpaddq ymm29, ymm27, ymm29
	vpsllq ymm28, ymm26, 4
	vpaddq ymm28, ymm25, ymm28
	vpsllq ymm27, ymm24, 4
	vpaddq ymm27, ymm23, ymm27
	vpsllq ymm26, ymm22, 4
	vpaddq ymm26, ymm21, ymm26
	vpsllq ymm25, ymm20, 4
	vpaddq ymm25, ymm19, ymm25
	vpsllq ymm24, ymm18, 4
	vmovdqu64 ymm23, YMMWORD PTR [r10+208]
	vpshufb ymm23, ymm25, ymm23
	vpsrlq ymm22, ymm26, 16
	vpaddq ymm23, ymm23, ymm22
	vmovdqu64 ymm22, YMMWORD PTR [r10+208]
	vpshufb ymm22, ymm24, ymm22
	vpsrlq ymm21, ymm25, 16
	vpaddq ymm22, ymm22, ymm21
	vpsrlq ymm21, ymm24, 16
	vpaddq ymm20, ymm25, ymm23
	vpsubq ymm20, ymm20, ymm21
	vpaddq ymm31, ymm31, ymm20
	vpaddq ymm20, ymm24, ymm22
	vpaddq ymm30, ymm30, ymm20
	vpaddq ymm29, ymm29, ymm21
	vmovdqu64 ymm21, YMMWORD PTR [r10+208]
	vpshufb ymm21, ymm31, ymm21
	vpsubq ymm20, ymm31, ymm21
	vpaddq ymm21, ymm31, ymm21
	vmovdqu64 ymm19, YMMWORD PTR [r10+208]
	vpshufb ymm19, ymm30, ymm19
	vpsraq ymm31, ymm31, 16
	vpaddq ymm31, ymm19, ymm31
	vpsubq ymm19, ymm30, ymm31
	vpaddq ymm31, ymm30, ymm31
	vmovdqu64 ymm18, YMMWORD PTR [r10+208]
	vpshufb ymm18, ymm29, ymm18
	vpsrlq ymm30, ymm30, 16
	vpaddq ymm30, ymm18, ymm30
	vpsubq ymm18, ymm29, ymm30
	vpaddq ymm30, ymm29, ymm30
	vpaddq ymm21, ymm18, ymm21
	vmovdqu64 ymm18, YMMWORD PTR [r10+208]
	vpshufb ymm18, ymm28, ymm18
	vpsrlq ymm29, ymm29, 16
	vpaddq ymm29, ymm18, ymm29
	vpsubq ymm18, ymm28, ymm29
	vpaddq ymm29, ymm28, ymm29
	vpaddq ymm31, ymm18, ymm31
	vmovdqu64 ymm18, YMMWORD PTR [r10+208]
	vpshufb ymm18, ymm27, ymm18
	vpsrlq ymm28, ymm28, 16
	vpaddq ymm28, ymm18, ymm28
	vpsubq ymm18, ymm27, ymm28
	vpaddq ymm28, ymm27, ymm28
	vpaddq ymm30, ymm18, ymm30
	vmovdqu64 ymm18, YMMWORD PTR [r10+208]
	vpshufb ymm18, ymm26, ymm18
	vpsrlq ymm27, ymm27, 16
	vpaddq ymm27, ymm18, ymm27
	vpsubq ymm18, ymm26, ymm27
	vpaddq ymm27, ymm26, ymm27
	vpaddq ymm29, ymm18, ymm29
	vpsubq ymm26, ymm25, ymm23
	vpaddq ymm28, ymm26, ymm28
	vpsubq ymm26, ymm24, ymm22
	vpaddq ymm27, ymm26, ymm27
	vpxorq ymm26, ymm26, ymm26
	vpmadd52luq ymm26, ymm4, ymm8
	vpxorq ymm25, ymm25, ymm25
	vpmadd52huq ymm25, ymm4, ymm8
	vpxorq ymm24, ymm24, ymm24
	vpmadd52luq ymm24, ymm5, ymm8
	vpxorq ymm23, ymm23, ymm23
	vpmadd52huq ymm23, ymm5, ymm8
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm6, ymm8
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm6, ymm8
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm7, ymm8
	vpmadd52luq ymm26, ymm3, ymm9
	vpmadd52huq ymm25, ymm3, ymm9
	vpmadd52luq ymm24, ymm4, ymm9
	vpmadd52huq ymm23, ymm4, ymm9
	vpmadd52luq ymm22, ymm5, ymm9
	vpmadd52huq ymm18, ymm5, ymm9
	vpmadd52luq ymm17, ymm6, ymm9
	vpmadd52luq ymm26, ymm2, ymm10
	vpmadd52huq ymm25, ymm2, ymm10
	vpmadd52luq ymm24, ymm3, ymm10
	vpmadd52huq ymm23, ymm3, ymm10
	vpmadd52luq ymm22, ymm4, ymm10
	vpmadd52huq ymm18, ymm4, ymm10
	vpmadd52luq ymm17, ymm5, ymm10
	vpmadd52luq ymm26, ymm1, ymm11
	vpmadd52huq ymm25, ymm1, ymm11
	vpmadd52luq ymm24, ymm2, ymm11
	vpmadd52huq ymm23, ymm2, ymm11
	vpmadd52luq ymm22, ymm3, ymm11
	vpmadd52huq ymm18, ymm3, ymm11
	vpmadd52luq ymm17, ymm4, ymm11
	vpmadd52luq ymm26, ymm0, ymm12
	vpmadd52huq ymm25, ymm0, ymm12
	vpmadd52luq ymm24, ymm1, ymm12
	vpmadd52huq ymm23, ymm1, ymm12
	vpmadd52luq ymm22, ymm2, ymm12
	vpmadd52huq ymm18, ymm2, ymm12
	vpmadd52luq ymm17, ymm3, ymm12
	vpmadd52luq ymm24, ymm0, ymm13
	vpmadd52huq ymm23, ymm0, ymm13
	vpmadd52luq ymm22, ymm1, ymm13
	vpmadd52huq ymm18, ymm1, ymm13
	vpmadd52luq ymm17, ymm2, ymm13
	vpmadd52luq ymm22, ymm0, ymm14
	vpmadd52huq ymm18, ymm0, ymm14
	vpmadd52luq ymm17, ymm1, ymm14
	vpmadd52luq ymm17, ymm0, ymm15
	vpsllq ymm25, ymm25, 4
	vpaddq ymm25, ymm24, ymm25
	vpaddq ymm5, ymm25, ymm29
	vpsllq ymm29, ymm23, 4
	vpaddq ymm29, ymm22, ymm29
	vpaddq ymm6, ymm29, ymm28
	vpsllq ymm29, ymm18, 4
	vpaddq ymm29, ymm17, ymm29
	vpaddq ymm7, ymm29, ymm27
	vpxorq ymm29, ymm29, ymm29
	vpmadd52luq ymm29, ymm0, ymm8
	vpxorq ymm28, ymm28, ymm28
	vpmadd52huq ymm28, ymm0, ymm8
	vpxorq ymm27, ymm27, ymm27
	vpmadd52luq ymm27, ymm1, ymm8
	vpxorq ymm25, ymm25, ymm25
	vpmadd52huq ymm25, ymm1, ymm8
	vpxorq ymm24, ymm24, ymm24
	vpmadd52luq ymm24, ymm2, ymm8
	vpxorq ymm23, ymm23, ymm23
	vpmadd52huq ymm23, ymm2, ymm8
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm3, ymm8
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm3, ymm8
	vpmadd52luq ymm27, ymm0, ymm9
	vpmadd52huq ymm25, ymm0, ymm9
	vpmadd52luq ymm24, ymm1, ymm9
	vpmadd52huq ymm23, ymm1, ymm9
	vpmadd52luq ymm22, ymm2, ymm9
	vpmadd52huq ymm18, ymm2, ymm9
	vpmadd52luq ymm24, ymm0, ymm10
	vpmadd52huq ymm23, ymm0, ymm10
	vpmadd52luq ymm22, ymm1, ymm10
	vpmadd52huq ymm18, ymm1, ymm10
	vpmadd52luq ymm22, ymm0, ymm11
	vpmadd52huq ymm18, ymm0, ymm11
	vpaddq ymm0, ymm29, ymm20
	vpsllq ymm29, ymm28, 4
	vpaddq ymm29, ymm27, ymm29
	vpaddq ymm1, ymm29, ymm19
	vpsllq ymm29, ymm25, 4
	vpaddq ymm29, ymm24, ymm29
	vpaddq ymm2, ymm29, ymm21
	vpsllq ymm29, ymm23, 4
	vpaddq ymm29, ymm22, ymm29
	vpaddq ymm3, ymm29, ymm31
	vpsllq ymm31, ymm18, 4
	vpaddq ymm31, ymm26, ymm31
	vpaddq ymm4, ymm31, ymm30
	ret

.p2align 6
.globl m_vg_p384_pair8_ifma

m_vg_p384_pair8_ifma:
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
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10]
	vpaddq zmm31, zmm0, zmm31
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+32]
	vpaddq zmm30, zmm1, zmm30
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+64]
	vpaddq zmm29, zmm2, zmm29
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+32]
	vpaddq zmm28, zmm3, zmm28
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+32]
	vpaddq zmm27, zmm4, zmm27
	vbroadcasti64x4 zmm26, YMMWORD PTR [r10+32]
	vpaddq zmm26, zmm5, zmm26
	vbroadcasti64x4 zmm25, YMMWORD PTR [r10+32]
	vpaddq zmm25, zmm6, zmm25
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10+32]
	vpaddq zmm24, zmm7, zmm24
	vpsrlq zmm23, zmm24, 48
	vpsllq zmm22, zmm23, 32
	vbroadcasti64x4 zmm21, YMMWORD PTR [r10+96]
	vpandq zmm21, zmm24, zmm21
	vpsubq zmm31, zmm31, zmm22
	vpaddq zmm31, zmm31, zmm23
	vpaddq zmm29, zmm29, zmm22
	vpaddq zmm29, zmm29, zmm23
	vbroadcasti64x4 zmm0, YMMWORD PTR [r10+96]
	vpandq zmm0, zmm31, zmm0
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10+96]
	vpandq zmm24, zmm30, zmm24
	vbroadcasti64x4 zmm23, YMMWORD PTR [r10+96]
	vpandq zmm23, zmm29, zmm23
	vbroadcasti64x4 zmm22, YMMWORD PTR [r10+96]
	vpandq zmm22, zmm28, zmm22
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+96]
	vpandq zmm20, zmm27, zmm20
	vbroadcasti64x4 zmm19, YMMWORD PTR [r10+96]
	vpandq zmm19, zmm26, zmm19
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+96]
	vpandq zmm18, zmm25, zmm18
	vpsrlq zmm31, zmm31, 48
	vpsrlq zmm30, zmm30, 48
	vpsrlq zmm29, zmm29, 48
	vpsrlq zmm28, zmm28, 48
	vpsrlq zmm27, zmm27, 48
	vpsrlq zmm26, zmm26, 48
	vpsrlq zmm25, zmm25, 48
	vpaddq zmm1, zmm24, zmm31
	vpaddq zmm2, zmm23, zmm30
	vpaddq zmm3, zmm22, zmm29
	vpaddq zmm4, zmm20, zmm28
	vpaddq zmm5, zmm19, zmm27
	vpaddq zmm6, zmm18, zmm26
	vpaddq zmm7, zmm21, zmm25
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10]
	vpaddq zmm31, zmm8, zmm31
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+32]
	vpaddq zmm30, zmm9, zmm30
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+64]
	vpaddq zmm29, zmm10, zmm29
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+32]
	vpaddq zmm28, zmm11, zmm28
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+32]
	vpaddq zmm27, zmm12, zmm27
	vbroadcasti64x4 zmm26, YMMWORD PTR [r10+32]
	vpaddq zmm26, zmm13, zmm26
	vbroadcasti64x4 zmm25, YMMWORD PTR [r10+32]
	vpaddq zmm25, zmm14, zmm25
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10+32]
	vpaddq zmm24, zmm15, zmm24
	vpsrlq zmm23, zmm24, 48
	vpsllq zmm22, zmm23, 32
	vbroadcasti64x4 zmm21, YMMWORD PTR [r10+96]
	vpandq zmm21, zmm24, zmm21
	vpsubq zmm31, zmm31, zmm22
	vpaddq zmm31, zmm31, zmm23
	vpaddq zmm29, zmm29, zmm22
	vpaddq zmm29, zmm29, zmm23
	vbroadcasti64x4 zmm8, YMMWORD PTR [r10+96]
	vpandq zmm8, zmm31, zmm8
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10+96]
	vpandq zmm24, zmm30, zmm24
	vbroadcasti64x4 zmm23, YMMWORD PTR [r10+96]
	vpandq zmm23, zmm29, zmm23
	vbroadcasti64x4 zmm22, YMMWORD PTR [r10+96]
	vpandq zmm22, zmm28, zmm22
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+96]
	vpandq zmm20, zmm27, zmm20
	vbroadcasti64x4 zmm19, YMMWORD PTR [r10+96]
	vpandq zmm19, zmm26, zmm19
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+96]
	vpandq zmm18, zmm25, zmm18
	vpsrlq zmm31, zmm31, 48
	vpsrlq zmm30, zmm30, 48
	vpsrlq zmm29, zmm29, 48
	vpsrlq zmm28, zmm28, 48
	vpsrlq zmm27, zmm27, 48
	vpsrlq zmm26, zmm26, 48
	vpsrlq zmm25, zmm25, 48
	vpaddq zmm9, zmm24, zmm31
	vpaddq zmm10, zmm23, zmm30
	vpaddq zmm11, zmm22, zmm29
	vpaddq zmm12, zmm20, zmm28
	vpaddq zmm13, zmm19, zmm27
	vpaddq zmm14, zmm18, zmm26
	vpaddq zmm15, zmm21, zmm25
	vpxorq zmm31, zmm31, zmm31
	vpmadd52luq zmm31, zmm7, zmm9
	vpxorq zmm30, zmm30, zmm30
	vpmadd52huq zmm30, zmm7, zmm9
	vpxorq zmm29, zmm29, zmm29
	vpmadd52luq zmm29, zmm7, zmm10
	vpxorq zmm28, zmm28, zmm28
	vpmadd52huq zmm28, zmm7, zmm10
	vpxorq zmm27, zmm27, zmm27
	vpmadd52luq zmm27, zmm7, zmm11
	vpxorq zmm26, zmm26, zmm26
	vpmadd52huq zmm26, zmm7, zmm11
	vpxorq zmm25, zmm25, zmm25
	vpmadd52luq zmm25, zmm7, zmm12
	vpxorq zmm24, zmm24, zmm24
	vpmadd52huq zmm24, zmm7, zmm12
	vpxorq zmm23, zmm23, zmm23
	vpmadd52luq zmm23, zmm7, zmm13
	vpxorq zmm22, zmm22, zmm22
	vpmadd52huq zmm22, zmm7, zmm13
	vpxorq zmm21, zmm21, zmm21
	vpmadd52luq zmm21, zmm7, zmm14
	vpxorq zmm20, zmm20, zmm20
	vpmadd52huq zmm20, zmm7, zmm14
	vpxorq zmm19, zmm19, zmm19
	vpmadd52luq zmm19, zmm7, zmm15
	vpxorq zmm18, zmm18, zmm18
	vpmadd52huq zmm18, zmm7, zmm15
	vpxorq zmm17, zmm17, zmm17
	vpmadd52huq zmm17, zmm7, zmm8
	vpmadd52luq zmm31, zmm6, zmm10
	vpmadd52huq zmm30, zmm6, zmm10
	vpmadd52luq zmm29, zmm6, zmm11
	vpmadd52huq zmm28, zmm6, zmm11
	vpmadd52luq zmm27, zmm6, zmm12
	vpmadd52huq zmm26, zmm6, zmm12
	vpmadd52luq zmm25, zmm6, zmm13
	vpmadd52huq zmm24, zmm6, zmm13
	vpmadd52luq zmm23, zmm6, zmm14
	vpmadd52huq zmm22, zmm6, zmm14
	vpmadd52luq zmm21, zmm6, zmm15
	vpmadd52huq zmm20, zmm6, zmm15
	vpmadd52huq zmm17, zmm6, zmm9
	vpmadd52luq zmm31, zmm5, zmm11
	vpmadd52huq zmm30, zmm5, zmm11
	vpmadd52luq zmm29, zmm5, zmm12
	vpmadd52huq zmm28, zmm5, zmm12
	vpmadd52luq zmm27, zmm5, zmm13
	vpmadd52huq zmm26, zmm5, zmm13
	vpmadd52luq zmm25, zmm5, zmm14
	vpmadd52huq zmm24, zmm5, zmm14
	vpmadd52luq zmm23, zmm5, zmm15
	vpmadd52huq zmm22, zmm5, zmm15
	vpmadd52huq zmm17, zmm5, zmm10
	vpmadd52luq zmm31, zmm4, zmm12
	vpmadd52huq zmm30, zmm4, zmm12
	vpmadd52luq zmm29, zmm4, zmm13
	vpmadd52huq zmm28, zmm4, zmm13
	vpmadd52luq zmm27, zmm4, zmm14
	vpmadd52huq zmm26, zmm4, zmm14
	vpmadd52luq zmm25, zmm4, zmm15
	vpmadd52huq zmm24, zmm4, zmm15
	vpmadd52huq zmm17, zmm4, zmm11
	vpmadd52luq zmm31, zmm3, zmm13
	vpmadd52huq zmm30, zmm3, zmm13
	vpmadd52luq zmm29, zmm3, zmm14
	vpmadd52huq zmm28, zmm3, zmm14
	vpmadd52luq zmm27, zmm3, zmm15
	vpmadd52huq zmm26, zmm3, zmm15
	vpmadd52huq zmm17, zmm3, zmm12
	vpmadd52luq zmm31, zmm2, zmm14
	vpmadd52huq zmm30, zmm2, zmm14
	vpmadd52luq zmm29, zmm2, zmm15
	vpmadd52huq zmm28, zmm2, zmm15
	vpmadd52huq zmm17, zmm2, zmm13
	vpmadd52luq zmm31, zmm1, zmm15
	vpmadd52huq zmm30, zmm1, zmm15
	vpmadd52huq zmm17, zmm1, zmm14
	vpmadd52huq zmm17, zmm0, zmm15
	vpsllq zmm17, zmm17, 4
	vpaddq zmm31, zmm31, zmm17
	vpsllq zmm30, zmm30, 4
	vpaddq zmm30, zmm29, zmm30
	vpsllq zmm29, zmm28, 4
	vpaddq zmm29, zmm27, zmm29
	vpsllq zmm28, zmm26, 4
	vpaddq zmm28, zmm25, zmm28
	vpsllq zmm27, zmm24, 4
	vpaddq zmm27, zmm23, zmm27
	vpsllq zmm26, zmm22, 4
	vpaddq zmm26, zmm21, zmm26
	vpsllq zmm25, zmm20, 4
	vpaddq zmm25, zmm19, zmm25
	vpsllq zmm24, zmm18, 4
	vbroadcasti64x4 zmm23, YMMWORD PTR [r10+208]
	vpshufb zmm23, zmm25, zmm23
	vpsrlq zmm22, zmm26, 16
	vpaddq zmm23, zmm23, zmm22
	vbroadcasti64x4 zmm22, YMMWORD PTR [r10+208]
	vpshufb zmm22, zmm24, zmm22
	vpsrlq zmm21, zmm25, 16
	vpaddq zmm22, zmm22, zmm21
	vpsrlq zmm21, zmm24, 16
	vpaddq zmm20, zmm25, zmm23
	vpsubq zmm20, zmm20, zmm21
	vpaddq zmm31, zmm31, zmm20
	vpaddq zmm20, zmm24, zmm22
	vpaddq zmm30, zmm30, zmm20
	vpaddq zmm29, zmm29, zmm21
	vbroadcasti64x4 zmm21, YMMWORD PTR [r10+208]
	vpshufb zmm21, zmm31, zmm21
	vpsubq zmm20, zmm31, zmm21
	vpaddq zmm21, zmm31, zmm21
	vbroadcasti64x4 zmm19, YMMWORD PTR [r10+208]
	vpshufb zmm19, zmm30, zmm19
	vpsraq zmm31, zmm31, 16
	vpaddq zmm31, zmm19, zmm31
	vpsubq zmm19, zmm30, zmm31
	vpaddq zmm31, zmm30, zmm31
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+208]
	vpshufb zmm18, zmm29, zmm18
	vpsrlq zmm30, zmm30, 16
	vpaddq zmm30, zmm18, zmm30
	vpsubq zmm18, zmm29, zmm30
	vpaddq zmm30, zmm29, zmm30
	vpaddq zmm21, zmm18, zmm21
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+208]
	vpshufb zmm18, zmm28, zmm18
	vpsrlq zmm29, zmm29, 16
	vpaddq zmm29, zmm18, zmm29
	vpsubq zmm18, zmm28, zmm29
	vpaddq zmm29, zmm28, zmm29
	vpaddq zmm31, zmm18, zmm31
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+208]
	vpshufb zmm18, zmm27, zmm18
	vpsrlq zmm28, zmm28, 16
	vpaddq zmm28, zmm18, zmm28
	vpsubq zmm18, zmm27, zmm28
	vpaddq zmm28, zmm27, zmm28
	vpaddq zmm30, zmm18, zmm30
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+208]
	vpshufb zmm18, zmm26, zmm18
	vpsrlq zmm27, zmm27, 16
	vpaddq zmm27, zmm18, zmm27
	vpsubq zmm18, zmm26, zmm27
	vpaddq zmm27, zmm26, zmm27
	vpaddq zmm29, zmm18, zmm29
	vpsubq zmm26, zmm25, zmm23
	vpaddq zmm28, zmm26, zmm28
	vpsubq zmm26, zmm24, zmm22
	vpaddq zmm27, zmm26, zmm27
	vpxorq zmm26, zmm26, zmm26
	vpmadd52luq zmm26, zmm4, zmm8
	vpxorq zmm25, zmm25, zmm25
	vpmadd52huq zmm25, zmm4, zmm8
	vpxorq zmm24, zmm24, zmm24
	vpmadd52luq zmm24, zmm5, zmm8
	vpxorq zmm23, zmm23, zmm23
	vpmadd52huq zmm23, zmm5, zmm8
	vpxorq zmm22, zmm22, zmm22
	vpmadd52luq zmm22, zmm6, zmm8
	vpxorq zmm18, zmm18, zmm18
	vpmadd52huq zmm18, zmm6, zmm8
	vpxorq zmm17, zmm17, zmm17
	vpmadd52luq zmm17, zmm7, zmm8
	vpmadd52luq zmm26, zmm3, zmm9
	vpmadd52huq zmm25, zmm3, zmm9
	vpmadd52luq zmm24, zmm4, zmm9
	vpmadd52huq zmm23, zmm4, zmm9
	vpmadd52luq zmm22, zmm5, zmm9
	vpmadd52huq zmm18, zmm5, zmm9
	vpmadd52luq zmm17, zmm6, zmm9
	vpmadd52luq zmm26, zmm2, zmm10
	vpmadd52huq zmm25, zmm2, zmm10
	vpmadd52luq zmm24, zmm3, zmm10
	vpmadd52huq zmm23, zmm3, zmm10
	vpmadd52luq zmm22, zmm4, zmm10
	vpmadd52huq zmm18, zmm4, zmm10
	vpmadd52luq zmm17, zmm5, zmm10
	vpmadd52luq zmm26, zmm1, zmm11
	vpmadd52huq zmm25, zmm1, zmm11
	vpmadd52luq zmm24, zmm2, zmm11
	vpmadd52huq zmm23, zmm2, zmm11
	vpmadd52luq zmm22, zmm3, zmm11
	vpmadd52huq zmm18, zmm3, zmm11
	vpmadd52luq zmm17, zmm4, zmm11
	vpmadd52luq zmm26, zmm0, zmm12
	vpmadd52huq zmm25, zmm0, zmm12
	vpmadd52luq zmm24, zmm1, zmm12
	vpmadd52huq zmm23, zmm1, zmm12
	vpmadd52luq zmm22, zmm2, zmm12
	vpmadd52huq zmm18, zmm2, zmm12
	vpmadd52luq zmm17, zmm3, zmm12
	vpmadd52luq zmm24, zmm0, zmm13
	vpmadd52huq zmm23, zmm0, zmm13
	vpmadd52luq zmm22, zmm1, zmm13
	vpmadd52huq zmm18, zmm1, zmm13
	vpmadd52luq zmm17, zmm2, zmm13
	vpmadd52luq zmm22, zmm0, zmm14
	vpmadd52huq zmm18, zmm0, zmm14
	vpmadd52luq zmm17, zmm1, zmm14
	vpmadd52luq zmm17, zmm0, zmm15
	vpsllq zmm25, zmm25, 4
	vpaddq zmm25, zmm24, zmm25
	vpaddq zmm5, zmm25, zmm29
	vpsllq zmm29, zmm23, 4
	vpaddq zmm29, zmm22, zmm29
	vpaddq zmm6, zmm29, zmm28
	vpsllq zmm29, zmm18, 4
	vpaddq zmm29, zmm17, zmm29
	vpaddq zmm7, zmm29, zmm27
	vpxorq zmm29, zmm29, zmm29
	vpmadd52luq zmm29, zmm0, zmm8
	vpxorq zmm28, zmm28, zmm28
	vpmadd52huq zmm28, zmm0, zmm8
	vpxorq zmm27, zmm27, zmm27
	vpmadd52luq zmm27, zmm1, zmm8
	vpxorq zmm25, zmm25, zmm25
	vpmadd52huq zmm25, zmm1, zmm8
	vpxorq zmm24, zmm24, zmm24
	vpmadd52luq zmm24, zmm2, zmm8
	vpxorq zmm23, zmm23, zmm23
	vpmadd52huq zmm23, zmm2, zmm8
	vpxorq zmm22, zmm22, zmm22
	vpmadd52luq zmm22, zmm3, zmm8
	vpxorq zmm18, zmm18, zmm18
	vpmadd52huq zmm18, zmm3, zmm8
	vpmadd52luq zmm27, zmm0, zmm9
	vpmadd52huq zmm25, zmm0, zmm9
	vpmadd52luq zmm24, zmm1, zmm9
	vpmadd52huq zmm23, zmm1, zmm9
	vpmadd52luq zmm22, zmm2, zmm9
	vpmadd52huq zmm18, zmm2, zmm9
	vpmadd52luq zmm24, zmm0, zmm10
	vpmadd52huq zmm23, zmm0, zmm10
	vpmadd52luq zmm22, zmm1, zmm10
	vpmadd52huq zmm18, zmm1, zmm10
	vpmadd52luq zmm22, zmm0, zmm11
	vpmadd52huq zmm18, zmm0, zmm11
	vpaddq zmm0, zmm29, zmm20
	vpsllq zmm29, zmm28, 4
	vpaddq zmm29, zmm27, zmm29
	vpaddq zmm1, zmm29, zmm19
	vpsllq zmm29, zmm25, 4
	vpaddq zmm29, zmm24, zmm29
	vpaddq zmm2, zmm29, zmm21
	vpsllq zmm29, zmm23, 4
	vpaddq zmm29, zmm22, zmm29
	vpaddq zmm3, zmm29, zmm31
	vpsllq zmm31, zmm18, 4
	vpaddq zmm31, zmm26, zmm31
	vpaddq zmm4, zmm31, zmm30
	vextracti64x4 YMMWORD PTR [r12], zmm0, 1
	vextracti64x4 YMMWORD PTR [r12+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [r12+64], zmm2, 1
	vextracti64x4 YMMWORD PTR [r12+96], zmm3, 1
	vextracti64x4 YMMWORD PTR [r12+128], zmm4, 1
	vextracti64x4 YMMWORD PTR [r12+160], zmm5, 1
	vextracti64x4 YMMWORD PTR [r12+192], zmm6, 1
	vextracti64x4 YMMWORD PTR [r12+224], zmm7, 1
	vmovdqu64 YMMWORD PTR [rax], ymm0
	vmovdqu64 YMMWORD PTR [rax+32], ymm1
	vmovdqu64 YMMWORD PTR [rax+64], ymm2
	vmovdqu64 YMMWORD PTR [rax+96], ymm3
	vmovdqu64 YMMWORD PTR [rax+128], ymm4
	vmovdqu64 YMMWORD PTR [rax+160], ymm5
	vmovdqu64 YMMWORD PTR [rax+192], ymm6
	vmovdqu64 YMMWORD PTR [rax+224], ymm7
	ret

.p2align 6
.globl m_vg_p384_lin_dbl_ifma

m_vg_p384_lin_dbl_ifma:
	mov eax, 8
20:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vpsllq ymm17, ymm16, 1
	vmovdqu64 YMMWORD PTR [r8], ymm17
	add r8, 32
	add rbx, 32
	sub rax, 1
	jne 20b
	ret

.p2align 6
.globl m_vg_p384_lin_add_ifma

m_vg_p384_lin_add_ifma:
	mov eax, 8
20:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vmovdqa64 ymm18, ymm16
	vpaddq ymm18, ymm18, ymm17
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 20b
	ret

.p2align 6
.globl m_vg_p384_lin_dsub_ifma

m_vg_p384_lin_dsub_ifma:
	mov eax, 8
20:
	vmovdqu64 ymm16, YMMWORD PTR [rbx]
	vmovdqu64 ymm17, YMMWORD PTR [rdx]
	vpsllq ymm18, ymm17, 1
	vpsubq ymm18, ymm18, ymm16
	vmovdqu64 YMMWORD PTR [r8], ymm18
	add r8, 32
	add rbx, 32
	add rdx, 32
	sub rax, 1
	jne 20b
	ret

.p2align 6
.globl m_vg_p384_lin_sub_ifma

m_vg_p384_lin_sub_ifma:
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
	ret

.p2align 6
.globl m_vg_p384_sel_y0_ifma

m_vg_p384_sel_y0_ifma:
	mov eax, 12
	kmovw k1, eax
	mov eax, 10
	kmovw k2, eax
	vpbroadcastq ymm5, QWORD PTR [rbx]
	vpbroadcastq ymm7, QWORD PTR [rbx+24]
	vpblendmq zmm5 {k1}, zmm5, zmm7
	vpbroadcastq ymm6, QWORD PTR [r8]
	vpbroadcastq ymm8, QWORD PTR [r8+8]
	vpblendmq zmm6 {k2}, zmm6, zmm8
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 43
	vpsraq zmm7, zmm7, 63
	vpbroadcastq ymm8, QWORD PTR [r8+32]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 47
	vpsraq zmm16, zmm16, 63
	vpternlogq zmm17, zmm7, zmm7, 51
	vpbroadcastq ymm9, QWORD PTR [r8+40]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 3
	vpsrlq zmm13, zmm11, 6
	vpsrlq zmm14, zmm11, 9
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vpbroadcastq ymm4, QWORD PTR [r8+48]
	vpternlogq zmm4, zmm12, zmm13, 224
	vpbroadcastq ymm15, QWORD PTR [r8+56]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+26112]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+26176]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+26240]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+26304]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm20 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+26368]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+26432]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+26496]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+26560]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm21 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+26624]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+26688]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+26752]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+26816]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm22 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+26880]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+26944]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+27008]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+27072]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm23 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+27136]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+27200]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+27264]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+27328]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm24 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+27392]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+27456]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+27520]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+27584]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm25 {k1}, zmm0, zmm5
	vpbroadcastq ymm15, QWORD PTR [r8+64]
	vpandq zmm26, zmm20, zmm15
	vpbroadcastq ymm27, QWORD PTR [r8+72]
	vpsubq zmm27, zmm27, zmm26
	vpternlogq zmm26, zmm27, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm26
	vpsrlq zmm26, zmm20, 48
	vpsllq zmm27, zmm21, 16
	vpternlogq zmm26, zmm27, zmm15, 248
	vpbroadcastq ymm27, QWORD PTR [r8+80]
	vpsubq zmm27, zmm27, zmm26
	vpternlogq zmm26, zmm27, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm26
	vpsrlq zmm26, zmm21, 32
	vpsllq zmm27, zmm22, 32
	vpternlogq zmm26, zmm27, zmm15, 248
	vpbroadcastq ymm27, QWORD PTR [r8+88]
	vpsubq zmm27, zmm27, zmm26
	vpternlogq zmm26, zmm27, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm26
	vpsrlq zmm26, zmm22, 16
	vpbroadcastq ymm27, QWORD PTR [r8+96]
	vpsubq zmm27, zmm27, zmm26
	vpternlogq zmm26, zmm27, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm26
	vpandq zmm26, zmm23, zmm15
	vpbroadcastq ymm27, QWORD PTR [r8+104]
	vpsubq zmm27, zmm27, zmm26
	vpternlogq zmm26, zmm27, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm26
	vpsrlq zmm26, zmm23, 48
	vpsllq zmm27, zmm24, 16
	vpternlogq zmm26, zmm27, zmm15, 248
	vpbroadcastq ymm27, QWORD PTR [r8+112]
	vpsubq zmm27, zmm27, zmm26
	vpternlogq zmm26, zmm27, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm26
	vpsrlq zmm26, zmm24, 32
	vpsllq zmm27, zmm25, 32
	vpternlogq zmm26, zmm27, zmm15, 248
	vpbroadcastq ymm27, QWORD PTR [r8+120]
	vpsubq zmm27, zmm27, zmm26
	vpternlogq zmm26, zmm27, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm26
	vpsrlq zmm26, zmm25, 16
	vpbroadcastq ymm27, QWORD PTR [r8+128]
	vpsubq zmm27, zmm27, zmm26
	vpternlogq zmm26, zmm27, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm26
	ret

.p2align 6
.globl m_vg_p384_sel_x0_ifma

m_vg_p384_sel_x0_ifma:
	mov eax, 12
	kmovw k1, eax
	mov eax, 10
	kmovw k2, eax
	vpbroadcastq ymm5, QWORD PTR [rbx]
	vpbroadcastq ymm7, QWORD PTR [rbx+24]
	vpblendmq zmm5 {k1}, zmm5, zmm7
	vpbroadcastq ymm6, QWORD PTR [r8]
	vpbroadcastq ymm8, QWORD PTR [r8+8]
	vpblendmq zmm6 {k2}, zmm6, zmm8
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 43
	vpsraq zmm7, zmm7, 63
	vpbroadcastq ymm8, QWORD PTR [r8+32]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 47
	vpsraq zmm16, zmm16, 63
	vpternlogq zmm17, zmm7, zmm7, 51
	vpbroadcastq ymm9, QWORD PTR [r8+40]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 3
	vpsrlq zmm13, zmm11, 6
	vpsrlq zmm14, zmm11, 9
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vpbroadcastq ymm4, QWORD PTR [r8+48]
	vpternlogq zmm4, zmm12, zmm13, 224
	vpbroadcastq ymm15, QWORD PTR [r8+56]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+24576]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+24640]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+24704]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+24768]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm20 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+24832]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+24896]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+24960]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+25024]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm21 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+25088]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+25152]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+25216]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+25280]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm22 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+25344]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+25408]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+25472]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+25536]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm23 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+25600]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+25664]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+25728]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+25792]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm24 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+25856]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+25920]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+25984]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+26048]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm25 {k1}, zmm0, zmm5
	vpbroadcastq ymm15, QWORD PTR [r8+64]
	vpandq zmm26, zmm20, zmm15
	vmovdqu64 YMMWORD PTR [rcx], ymm26
	vpsrlq zmm26, zmm20, 48
	vpsllq zmm27, zmm21, 16
	vpternlogq zmm26, zmm27, zmm15, 248
	vmovdqu64 YMMWORD PTR [rcx+32], ymm26
	vpsrlq zmm26, zmm21, 32
	vpsllq zmm27, zmm22, 32
	vpternlogq zmm26, zmm27, zmm15, 248
	vmovdqu64 YMMWORD PTR [rcx+64], ymm26
	vpsrlq zmm26, zmm22, 16
	vmovdqu64 YMMWORD PTR [rcx+96], ymm26
	vpandq zmm26, zmm23, zmm15
	vmovdqu64 YMMWORD PTR [rcx+128], ymm26
	vpsrlq zmm26, zmm23, 48
	vpsllq zmm27, zmm24, 16
	vpternlogq zmm26, zmm27, zmm15, 248
	vmovdqu64 YMMWORD PTR [rcx+160], ymm26
	vpsrlq zmm26, zmm24, 32
	vpsllq zmm27, zmm25, 32
	vpternlogq zmm26, zmm27, zmm15, 248
	vmovdqu64 YMMWORD PTR [rcx+192], ymm26
	vpsrlq zmm26, zmm25, 16
	vmovdqu64 YMMWORD PTR [rcx+224], ymm26
	ret

.p2align 6
.globl m_vg_p384_sel_y1_ifma

m_vg_p384_sel_y1_ifma:
	mov eax, 12
	kmovw k1, eax
	mov eax, 10
	kmovw k2, eax
	vpbroadcastq ymm5, QWORD PTR [rbx]
	vpbroadcastq ymm7, QWORD PTR [rbx+24]
	vpblendmq zmm5 {k1}, zmm5, zmm7
	vpbroadcastq ymm6, QWORD PTR [r8+16]
	vpbroadcastq ymm8, QWORD PTR [r8+24]
	vpblendmq zmm6 {k2}, zmm6, zmm8
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 43
	vpsraq zmm7, zmm7, 63
	vpbroadcastq ymm8, QWORD PTR [r8+32]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 47
	vpsraq zmm16, zmm16, 63
	vmovdqa64 zmm17, zmm7
	vpbroadcastq ymm9, QWORD PTR [r8+40]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 3
	vpsrlq zmm13, zmm11, 6
	vpsrlq zmm14, zmm11, 9
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vpbroadcastq ymm4, QWORD PTR [r8+48]
	vpternlogq zmm4, zmm12, zmm13, 224
	vpbroadcastq ymm15, QWORD PTR [r8+56]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+26112]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+26176]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+26240]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+26304]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm20 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+26368]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+26432]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+26496]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+26560]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm21 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+26624]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+26688]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+26752]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+26816]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm22 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+26880]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+26944]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+27008]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+27072]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm23 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+27136]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+27200]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+27264]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+27328]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm24 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+27392]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+27456]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+27520]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+27584]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm25 {k1}, zmm0, zmm5
	vpbroadcastq ymm15, QWORD PTR [r8+64]
	vpandq zmm26, zmm20, zmm15
	vpbroadcastq ymm27, QWORD PTR [r8+72]
	vpsubq zmm27, zmm27, zmm26
	vpternlogq zmm26, zmm27, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx], ymm26
	vpsrlq zmm26, zmm20, 48
	vpsllq zmm27, zmm21, 16
	vpternlogq zmm26, zmm27, zmm15, 248
	vpbroadcastq ymm27, QWORD PTR [r8+80]
	vpsubq zmm27, zmm27, zmm26
	vpternlogq zmm26, zmm27, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+32], ymm26
	vpsrlq zmm26, zmm21, 32
	vpsllq zmm27, zmm22, 32
	vpternlogq zmm26, zmm27, zmm15, 248
	vpbroadcastq ymm27, QWORD PTR [r8+88]
	vpsubq zmm27, zmm27, zmm26
	vpternlogq zmm26, zmm27, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+64], ymm26
	vpsrlq zmm26, zmm22, 16
	vpbroadcastq ymm27, QWORD PTR [r8+96]
	vpsubq zmm27, zmm27, zmm26
	vpternlogq zmm26, zmm27, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+96], ymm26
	vpandq zmm26, zmm23, zmm15
	vpbroadcastq ymm27, QWORD PTR [r8+104]
	vpsubq zmm27, zmm27, zmm26
	vpternlogq zmm26, zmm27, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+128], ymm26
	vpsrlq zmm26, zmm23, 48
	vpsllq zmm27, zmm24, 16
	vpternlogq zmm26, zmm27, zmm15, 248
	vpbroadcastq ymm27, QWORD PTR [r8+112]
	vpsubq zmm27, zmm27, zmm26
	vpternlogq zmm26, zmm27, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+160], ymm26
	vpsrlq zmm26, zmm24, 32
	vpsllq zmm27, zmm25, 32
	vpternlogq zmm26, zmm27, zmm15, 248
	vpbroadcastq ymm27, QWORD PTR [r8+120]
	vpsubq zmm27, zmm27, zmm26
	vpternlogq zmm26, zmm27, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+192], ymm26
	vpsrlq zmm26, zmm25, 16
	vpbroadcastq ymm27, QWORD PTR [r8+128]
	vpsubq zmm27, zmm27, zmm26
	vpternlogq zmm26, zmm27, zmm17, 216
	vmovdqu64 YMMWORD PTR [rcx+224], ymm26
	ret

.p2align 6
.globl m_vg_p384_sel_x1_ifma

m_vg_p384_sel_x1_ifma:
	mov eax, 12
	kmovw k1, eax
	mov eax, 10
	kmovw k2, eax
	vpbroadcastq ymm5, QWORD PTR [rbx]
	vpbroadcastq ymm7, QWORD PTR [rbx+24]
	vpblendmq zmm5 {k1}, zmm5, zmm7
	vpbroadcastq ymm6, QWORD PTR [r8+16]
	vpbroadcastq ymm8, QWORD PTR [r8+24]
	vpblendmq zmm6 {k2}, zmm6, zmm8
	vprolvq zmm5, zmm5, zmm6
	vpsllq zmm7, zmm5, 43
	vpsraq zmm7, zmm7, 63
	vpbroadcastq ymm8, QWORD PTR [r8+32]
	vpternlogq zmm5, zmm7, zmm8, 210
	vpsllq zmm16, zmm5, 47
	vpsraq zmm16, zmm16, 63
	vmovdqa64 zmm17, zmm7
	vpbroadcastq ymm9, QWORD PTR [r8+40]
	vpandq zmm11, zmm5, zmm9
	vpsrlq zmm12, zmm11, 3
	vpsrlq zmm13, zmm11, 6
	vpsrlq zmm14, zmm11, 9
	vpternlogq zmm11, zmm12, zmm13, 254
	vporq zmm11, zmm11, zmm14
	vpsllq zmm12, zmm11, 1
	vpsllq zmm13, zmm11, 33
	vpbroadcastq ymm4, QWORD PTR [r8+48]
	vpternlogq zmm4, zmm12, zmm13, 224
	vpbroadcastq ymm15, QWORD PTR [r8+56]
	vporq zmm4, zmm4, zmm15
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+24576]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+24640]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+24704]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+24768]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm20 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+24832]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+24896]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+24960]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+25024]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm21 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+25088]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+25152]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+25216]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+25280]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm22 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+25344]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+25408]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+25472]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+25536]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm23 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+25600]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+25664]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+25728]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+25792]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm24 {k1}, zmm0, zmm5
	vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+25856]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+25920]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+25984]
	vmovdqu64 zmm8, ZMMWORD PTR [rdx+26048]
	vpermt2d zmm0, zmm4, zmm1
	vpermt2d zmm2, zmm4, zmm3
	vpternlogq zmm0, zmm2, zmm16, 216
	vpermt2d zmm5, zmm4, zmm6
	vpermt2d zmm7, zmm4, zmm8
	vpternlogq zmm5, zmm7, zmm16, 216
	vpblendmq zmm25 {k1}, zmm0, zmm5
	vpbroadcastq ymm15, QWORD PTR [r8+64]
	vpandq zmm26, zmm20, zmm15
	vmovdqu64 YMMWORD PTR [rcx], ymm26
	vpsrlq zmm26, zmm20, 48
	vpsllq zmm27, zmm21, 16
	vpternlogq zmm26, zmm27, zmm15, 248
	vmovdqu64 YMMWORD PTR [rcx+32], ymm26
	vpsrlq zmm26, zmm21, 32
	vpsllq zmm27, zmm22, 32
	vpternlogq zmm26, zmm27, zmm15, 248
	vmovdqu64 YMMWORD PTR [rcx+64], ymm26
	vpsrlq zmm26, zmm22, 16
	vmovdqu64 YMMWORD PTR [rcx+96], ymm26
	vpandq zmm26, zmm23, zmm15
	vmovdqu64 YMMWORD PTR [rcx+128], ymm26
	vpsrlq zmm26, zmm23, 48
	vpsllq zmm27, zmm24, 16
	vpternlogq zmm26, zmm27, zmm15, 248
	vmovdqu64 YMMWORD PTR [rcx+160], ymm26
	vpsrlq zmm26, zmm24, 32
	vpsllq zmm27, zmm25, 32
	vpternlogq zmm26, zmm27, zmm15, 248
	vmovdqu64 YMMWORD PTR [rcx+192], ymm26
	vpsrlq zmm26, zmm25, 16
	vmovdqu64 YMMWORD PTR [rcx+224], ymm26
	ret

.section .note.GNU-stack,"",@progbits
