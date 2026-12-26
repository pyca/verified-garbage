// The functions of `src/internal/vg_p384_mul_base_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_base_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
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
	call {vg_p384_sel_x1_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 4096
	mov rbx, r11
	add rbx, 6
	mov rcx, rdi
	add rcx, 256
	call {vg_p384_sel_x1_ifma}
	lea rbx, QWORD PTR [rdi]
	lea rdx, QWORD PTR [rdi+256]
	lea r8, QWORD PTR [rdi+512]
	call {vg_p384_lin_sub_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 8192
	mov rbx, r11
	add rbx, 12
	mov rcx, rdi
	add rcx, 768
	call {vg_p384_sel_x1_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 12288
	mov rbx, r11
	add rbx, 18
	mov rcx, rdi
	add rcx, 1024
	call {vg_p384_sel_x1_ifma}
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+1280]
	call {vg_p384_lin_sub_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 16384
	mov rbx, r11
	add rbx, 24
	mov rcx, rdi
	add rcx, 1536
	call {vg_p384_sel_x1_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 20480
	mov rbx, r11
	add rbx, 30
	mov rcx, rdi
	add rcx, 1792
	call {vg_p384_sel_x1_ifma}
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+2048]
	call {vg_p384_lin_sub_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 24576
	mov rbx, r11
	add rbx, 36
	mov rcx, rdi
	add rcx, 2304
	call {vg_p384_sel_x1_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 28672
	mov rbx, r11
	add rbx, 42
	mov rcx, rdi
	add rcx, 2560
	call {vg_p384_sel_x1_ifma}
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2816]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+3072]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+2304]
	call {vg_p384_lin_add_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 24576
	mov rbx, r11
	add rbx, 36
	mov rcx, rdi
	add rcx, 2560
	call {vg_p384_sel_y1_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 28672
	mov rbx, r11
	add rbx, 42
	mov rcx, rdi
	add rcx, 3328
	call {vg_p384_sel_y1_ifma}
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+3584]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2560]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+3328]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+512]
	lea rcx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+3072]
	lea rax, QWORD PTR [rdi+3328]
	lea r12, QWORD PTR [rdi+1280]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+3328]
	lea rax, QWORD PTR [rdi+3328]
	lea r12, QWORD PTR [rdi+3072]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+3584]
	lea r8, QWORD PTR [rdi+3328]
	lea rax, QWORD PTR [rdi+3328]
	lea r12, QWORD PTR [rdi+3584]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+3584]
	lea r8, QWORD PTR [rdi+3584]
	lea rax, QWORD PTR [rdi+2816]
	lea r12, QWORD PTR [rdi+2048]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+2816]
	lea rax, QWORD PTR [rdi+2304]
	lea r12, QWORD PTR [rdi+3840]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+2048]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+3840]
	call {vg_p384_lin_dsub_ifma}
	lea rbx, QWORD PTR [rdi+3584]
	lea rdx, QWORD PTR [rdi+3840]
	lea rcx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2304]
	lea rax, QWORD PTR [rdi+2560]
	lea r12, QWORD PTR [rdi+3840]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2560]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+1536]
	call {vg_p384_lin_add_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 16384
	mov rbx, r11
	add rbx, 24
	mov rcx, rdi
	add rcx, 1792
	call {vg_p384_sel_y1_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 20480
	mov rbx, r11
	add rbx, 30
	mov rcx, rdi
	add rcx, 3840
	call {vg_p384_sel_y1_ifma}
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+3840]
	lea r8, QWORD PTR [rdi+3584]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+2816]
	lea rcx, QWORD PTR [rdi+3584]
	lea r8, QWORD PTR [rdi+3072]
	lea rax, QWORD PTR [rdi+3072]
	lea r12, QWORD PTR [rdi+3584]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+1792]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+3584]
	lea rdx, QWORD PTR [rdi+3584]
	lea rcx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+2304]
	lea rax, QWORD PTR [rdi+1792]
	lea r12, QWORD PTR [rdi+3840]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+1792]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+3072]
	call {vg_p384_lin_dsub_ifma}
	lea rbx, QWORD PTR [rdi+3584]
	lea rdx, QWORD PTR [rdi+3072]
	lea rcx, QWORD PTR [rdi+1280]
	lea r8, QWORD PTR [rdi+512]
	lea rax, QWORD PTR [rdi+512]
	lea r12, QWORD PTR [rdi+3072]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+512]
	lea r8, QWORD PTR [rdi+512]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+3840]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+768]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+1280]
	lea rcx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+2816]
	lea rax, QWORD PTR [rdi+768]
	lea r12, QWORD PTR [rdi+1280]
	call {vg_p384_pair8_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 8192
	mov rbx, r11
	add rbx, 12
	mov rcx, rdi
	add rcx, 3840
	call {vg_p384_sel_y1_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 12288
	mov rbx, r11
	add rbx, 18
	mov rcx, rdi
	add rcx, 1024
	call {vg_p384_sel_y1_ifma}
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+3584]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+3840]
	lea r8, QWORD PTR [rdi+3840]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+3584]
	lea rdx, QWORD PTR [rdi+3072]
	lea rcx, QWORD PTR [rdi+3840]
	lea r8, QWORD PTR [rdi+2304]
	lea rax, QWORD PTR [rdi+3840]
	lea r12, QWORD PTR [rdi+3072]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi]
	lea r8, QWORD PTR [rdi]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+3840]
	lea rcx, QWORD PTR [rdi]
	lea r8, QWORD PTR [rdi+2816]
	lea rax, QWORD PTR [rdi+2816]
	lea r12, QWORD PTR [rdi]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+2816]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+1280]
	call {vg_p384_lin_dsub_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 0
	mov rbx, r11
	add rbx, 0
	mov rcx, rdi
	add rcx, 256
	call {vg_p384_sel_y1_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 4096
	mov rbx, r11
	add rbx, 6
	mov rcx, rdi
	add rcx, 3584
	call {vg_p384_sel_y1_ifma}
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi+3584]
	lea r8, QWORD PTR [rdi+1024]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+1280]
	lea rcx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+768]
	lea rax, QWORD PTR [rdi+768]
	lea r12, QWORD PTR [rdi+1024]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+768]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+3584]
	lea rdx, QWORD PTR [rdi+256]
	lea r8, QWORD PTR [rdi+256]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+1024]
	lea rcx, QWORD PTR [rdi+256]
	lea r8, QWORD PTR [rdi+2304]
	lea rax, QWORD PTR [rdi+2304]
	lea r12, QWORD PTR [rdi+256]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi]
	lea rdx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+2304]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi]
	lea rdx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi]
	call {vg_p384_lin_dsub_ifma}
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+3584]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+3072]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi]
	lea rcx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+3584]
	lea rax, QWORD PTR [rdi+3072]
	lea r12, QWORD PTR [rdi]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+3072]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi]
	lea r8, QWORD PTR [rdi+256]
	call {vg_p384_lin_dbl_ifma}
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+1024]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+1792]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+512]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2048]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi+256]
	lea rcx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+3584]
	lea rax, QWORD PTR [rdi+3584]
	lea r12, QWORD PTR [rdi+2048]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+3584]
	lea rdx, QWORD PTR [rdi]
	lea rcx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+3584]
	lea rax, QWORD PTR [rdi+1792]
	lea r12, QWORD PTR [rdi+256]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+512]
	lea r8, QWORD PTR [rdi+512]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+2048]
	lea rcx, QWORD PTR [rdi+512]
	lea r8, QWORD PTR [rdi+1792]
	lea rax, QWORD PTR [rdi+512]
	lea r12, QWORD PTR [rdi+2560]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi+512]
	lea r8, QWORD PTR [rdi+512]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi+512]
	lea r8, QWORD PTR [rdi+256]
	call {vg_p384_lin_dsub_ifma}
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+2304]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+256]
	lea rcx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+3584]
	lea rax, QWORD PTR [rdi+3584]
	lea r12, QWORD PTR [rdi+2304]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+3584]
	lea r8, QWORD PTR [rdi+3584]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+2560]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+3072]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+1024]
	lea rcx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+1792]
	lea rax, QWORD PTR [rdi+1792]
	lea r12, QWORD PTR [rdi+3072]
	call {vg_p384_pair8_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 0
	mov rbx, r11
	add rbx, 0
	mov rcx, rdi
	add rcx, 1024
	call {vg_p384_sel_x0_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 4096
	mov rbx, r11
	add rbx, 6
	mov rcx, rdi
	add rcx, 2560
	call {vg_p384_sel_x0_ifma}
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+768]
	call {vg_p384_lin_sub_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 8192
	mov rbx, r11
	add rbx, 12
	mov rcx, rdi
	add rcx, 256
	call {vg_p384_sel_x0_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 12288
	mov rbx, r11
	add rbx, 18
	mov rcx, rdi
	add rcx, 2048
	call {vg_p384_sel_x0_ifma}
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+2816]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+1792]
	lea rcx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+768]
	lea rax, QWORD PTR [rdi+2816]
	lea r12, QWORD PTR [rdi+1280]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+2816]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+2304]
	call {vg_p384_lin_dsub_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 16384
	mov rbx, r11
	add rbx, 24
	mov rcx, rdi
	add rcx, 3840
	call {vg_p384_sel_x0_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 20480
	mov rbx, r11
	add rbx, 30
	mov rcx, rdi
	add rcx, 1536
	call {vg_p384_sel_x0_ifma}
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+4096]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+2304]
	lea rcx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+1280]
	lea rax, QWORD PTR [rdi+4096]
	lea r12, QWORD PTR [rdi+2304]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+4096]
	call {vg_p384_lin_add_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 24576
	mov rbx, r11
	add rbx, 36
	mov rcx, rdi
	add rcx, 3072
	call {vg_p384_sel_x0_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 28672
	mov rbx, r11
	add rbx, 42
	mov rcx, rdi
	add rcx, 1792
	call {vg_p384_sel_x0_ifma}
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+4352]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+4608]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+3072]
	call {vg_p384_lin_add_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 24576
	mov rbx, r11
	add rbx, 36
	mov rcx, rdi
	add rcx, 1792
	call {vg_p384_sel_y0_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 28672
	mov rbx, r11
	add rbx, 42
	mov rcx, rdi
	add rcx, 4864
	call {vg_p384_sel_y0_ifma}
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+4864]
	lea r8, QWORD PTR [rdi+5120]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+2304]
	lea rcx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+2304]
	lea rax, QWORD PTR [rdi+2304]
	lea r12, QWORD PTR [rdi+5120]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+2304]
	lea rcx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+5120]
	lea rax, QWORD PTR [rdi+4352]
	lea r12, QWORD PTR [rdi+5376]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+2304]
	lea rcx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+4352]
	lea rax, QWORD PTR [rdi+3072]
	lea r12, QWORD PTR [rdi+5632]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+5632]
	lea rdx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+5376]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+5632]
	lea rdx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+5632]
	call {vg_p384_lin_dsub_ifma}
	lea rbx, QWORD PTR [rdi+4864]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+1792]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+5632]
	lea rcx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+3072]
	lea rax, QWORD PTR [rdi+1792]
	lea r12, QWORD PTR [rdi+5632]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+5632]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+1792]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+5632]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+1280]
	lea rcx, QWORD PTR [rdi+5632]
	lea r8, QWORD PTR [rdi+4608]
	lea rax, QWORD PTR [rdi+4608]
	lea r12, QWORD PTR [rdi+5632]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+3840]
	lea r8, QWORD PTR [rdi+3840]
	call {vg_p384_lin_add_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 16384
	mov rbx, r11
	add rbx, 24
	mov rcx, rdi
	add rcx, 1536
	call {vg_p384_sel_y0_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 20480
	mov rbx, r11
	add rbx, 30
	mov rcx, rdi
	add rcx, 1280
	call {vg_p384_sel_y0_ifma}
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+1280]
	lea r8, QWORD PTR [rdi+5120]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+3840]
	lea rdx, QWORD PTR [rdi+4352]
	lea rcx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+4608]
	lea rax, QWORD PTR [rdi+4608]
	lea r12, QWORD PTR [rdi+5120]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+1536]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+5120]
	lea rcx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+3072]
	lea rax, QWORD PTR [rdi+1536]
	lea r12, QWORD PTR [rdi+1280]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+1536]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+4608]
	call {vg_p384_lin_dsub_ifma}
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+4608]
	lea rcx, QWORD PTR [rdi+5632]
	lea r8, QWORD PTR [rdi+768]
	lea rax, QWORD PTR [rdi+768]
	lea r12, QWORD PTR [rdi+4608]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+768]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+1280]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+256]
	lea r8, QWORD PTR [rdi+256]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+5632]
	lea rcx, QWORD PTR [rdi+256]
	lea r8, QWORD PTR [rdi+4352]
	lea rax, QWORD PTR [rdi+256]
	lea r12, QWORD PTR [rdi+5632]
	call {vg_p384_pair8_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 8192
	mov rbx, r11
	add rbx, 12
	mov rcx, rdi
	add rcx, 1280
	call {vg_p384_sel_y0_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 12288
	mov rbx, r11
	add rbx, 18
	mov rcx, rdi
	add rcx, 2048
	call {vg_p384_sel_y0_ifma}
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+5120]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+1280]
	lea r8, QWORD PTR [rdi+1280]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+4608]
	lea rcx, QWORD PTR [rdi+1280]
	lea r8, QWORD PTR [rdi+3072]
	lea rax, QWORD PTR [rdi+1280]
	lea r12, QWORD PTR [rdi+4608]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+1024]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+1280]
	lea rcx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+4352]
	lea rax, QWORD PTR [rdi+4352]
	lea r12, QWORD PTR [rdi+1024]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+5632]
	lea rdx, QWORD PTR [rdi+4352]
	lea r8, QWORD PTR [rdi+4352]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+5632]
	lea rdx, QWORD PTR [rdi+4352]
	lea r8, QWORD PTR [rdi+5632]
	call {vg_p384_lin_dsub_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 0
	mov rbx, r11
	add rbx, 0
	mov rcx, rdi
	add rcx, 2560
	call {vg_p384_sel_y0_ifma}
	mov r8, r9
	add r8, 32768
	mov rdx, r9
	add rdx, 4096
	mov rbx, r11
	add rbx, 6
	mov rcx, rdi
	add rcx, 5120
	call {vg_p384_sel_y0_ifma}
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+2048]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1280]
	lea rdx, QWORD PTR [rdi+5632]
	lea rcx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+256]
	lea rax, QWORD PTR [rdi+256]
	lea r12, QWORD PTR [rdi+2048]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+256]
	lea r8, QWORD PTR [rdi+256]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2560]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+2048]
	lea rcx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+3072]
	lea rax, QWORD PTR [rdi+3072]
	lea r12, QWORD PTR [rdi+2560]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+3072]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+1024]
	call {vg_p384_lin_dsub_ifma}
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+4352]
	lea r8, QWORD PTR [rdi+5120]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+4608]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+1024]
	lea rcx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+4608]
	lea rax, QWORD PTR [rdi+4608]
	lea r12, QWORD PTR [rdi+5120]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+4608]
	lea r8, QWORD PTR [rdi+4608]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+512]
	lea r8, QWORD PTR [rdi+2560]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+512]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+1024]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+3584]
	lea r8, QWORD PTR [rdi+2048]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+3584]
	lea rdx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+4096]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi]
	lea r8, QWORD PTR [rdi]
	call {vg_p384_lin_dbl_ifma}
	lea rbx, QWORD PTR [rdi+2304]
	lea rdx, QWORD PTR [rdi+5120]
	lea rcx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi]
	lea rax, QWORD PTR [rdi]
	lea r12, QWORD PTR [rdi+3328]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi]
	lea rcx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi]
	lea rax, QWORD PTR [rdi]
	lea r12, QWORD PTR [rdi+2048]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi]
	lea r8, QWORD PTR [rdi+2560]
	call {vg_p384_lin_dbl_ifma}
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+2560]
	lea rcx, QWORD PTR [rdi+2048]
	lea r8, QWORD PTR [rdi+2048]
	lea rax, QWORD PTR [rdi+2560]
	lea r12, QWORD PTR [rdi+5120]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi]
	lea rcx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+2560]
	lea rax, QWORD PTR [rdi+2560]
	lea r12, QWORD PTR [rdi+1024]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+5120]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+1024]
	call {vg_p384_lin_dsub_ifma}
	lea rbx, QWORD PTR [rdi+2048]
	lea rdx, QWORD PTR [rdi+1024]
	lea rcx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+2560]
	lea rax, QWORD PTR [rdi+2560]
	lea r12, QWORD PTR [rdi+4096]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2560]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+512]
	lea r8, QWORD PTR [rdi+512]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+4352]
	lea r8, QWORD PTR [rdi+2816]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+4096]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+1024]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+1536]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+1792]
	lea r8, QWORD PTR [rdi+5376]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1792]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+768]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+3072]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+256]
	lea r8, QWORD PTR [rdi+4352]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+256]
	lea rdx, QWORD PTR [rdi+4608]
	lea r8, QWORD PTR [rdi+4608]
	call {vg_p384_lin_add_ifma}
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
	call {vg_p384_mul4_ifma}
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
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+3328]
	lea rax, QWORD PTR [rdi+3328]
	lea r12, QWORD PTR [rdi+5376]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+4096]
	call {vg_p384_lin_dbl_ifma}
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+4096]
	lea rcx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+5376]
	lea rax, QWORD PTR [rdi+4096]
	lea r12, QWORD PTR [rdi+2816]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+4096]
	lea rax, QWORD PTR [rdi+1536]
	lea r12, QWORD PTR [rdi+512]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+512]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+2816]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+512]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+512]
	call {vg_p384_lin_dsub_ifma}
	lea rbx, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+512]
	lea rcx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+1536]
	lea rax, QWORD PTR [rdi+768]
	lea r12, QWORD PTR [rdi+512]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+512]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+768]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+4096]
	lea rcx, QWORD PTR [rdi+4352]
	lea r8, QWORD PTR [rdi+1024]
	lea rax, QWORD PTR [rdi+1024]
	lea r12, QWORD PTR [rdi+4352]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+4352]
	lea rcx, QWORD PTR [rdi+4608]
	lea r8, QWORD PTR [rdi+1536]
	lea rax, QWORD PTR [rdi+1536]
	lea r12, QWORD PTR [rdi+4608]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+1536]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+1024]
	call {vg_p384_lin_dsub_ifma}
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+1536]
	lea r8, QWORD PTR [rdi+4096]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+3072]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+1024]
	lea rcx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+4096]
	lea rax, QWORD PTR [rdi+3072]
	lea r12, QWORD PTR [rdi+1024]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+3072]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+4608]
	call {vg_p384_lin_dbl_ifma}
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+4352]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+2816]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+512]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+4608]
	lea rcx, QWORD PTR [rdi+512]
	lea r8, QWORD PTR [rdi+4096]
	lea rax, QWORD PTR [rdi+4096]
	lea r12, QWORD PTR [rdi+512]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+1024]
	lea rcx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+4096]
	lea rax, QWORD PTR [rdi+2816]
	lea r12, QWORD PTR [rdi+4608]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+768]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+512]
	lea rdx, QWORD PTR [rdi+512]
	lea rcx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+2816]
	lea rax, QWORD PTR [rdi+768]
	lea r12, QWORD PTR [rdi+5376]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+768]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+4608]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+4608]
	call {vg_p384_lin_dsub_ifma}
	lea rbx, QWORD PTR [rdi+1536]
	lea rdx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+5120]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+512]
	lea rdx, QWORD PTR [rdi+4608]
	lea rcx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+4096]
	lea rax, QWORD PTR [rdi+4096]
	lea r12, QWORD PTR [rdi+5120]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+4096]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+3072]
	lea r8, QWORD PTR [rdi+5376]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+3072]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2560]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+4352]
	lea rcx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2816]
	lea rax, QWORD PTR [rdi+2816]
	lea r12, QWORD PTR [rdi+2560]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+3328]
	call {vg_p384_lin_dbl_ifma}
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+2816]
	lea rcx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+3328]
	lea rax, QWORD PTR [rdi+3328]
	lea r12, QWORD PTR [rdi+2304]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+3328]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+5120]
	call {vg_p384_lin_dsub_ifma}
	lea rbx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+1024]
	call {vg_p384_lin_dbl_ifma}
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+5120]
	lea rcx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+1024]
	lea rax, QWORD PTR [rdi+1024]
	lea r12, QWORD PTR [rdi+2304]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+1024]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+2560]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+5120]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+3328]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+768]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+1024]
	call {vg_p384_lin_add_ifma}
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
	call {vg_p384_mul4_ifma}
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
	call {vg_p384_mul4_ifma}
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
	call {vg_p384_mul4_ifma}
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
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+4096]
	call {vg_p384_lin_dbl_ifma}
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+4096]
	lea rcx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+2560]
	lea rax, QWORD PTR [rdi+2560]
	lea r12, QWORD PTR [rdi+768]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+2304]
	lea rcx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+2560]
	lea rax, QWORD PTR [rdi+2560]
	lea r12, QWORD PTR [rdi+3328]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+768]
	lea rcx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+2560]
	lea rax, QWORD PTR [rdi+2560]
	lea r12, QWORD PTR [rdi+1024]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2560]
	call {vg_p384_lin_sub_ifma}
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+3328]
	call {vg_p384_lin_dsub_ifma}
	lea rbx, QWORD PTR [rdi+5120]
	lea r8, QWORD PTR [rdi+2304]
	call {vg_p384_lin_dbl_ifma}
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+2304]
	lea rax, QWORD PTR [rdi+2304]
	lea r12, QWORD PTR [rdi+3328]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+2304]
	call {vg_p384_lin_add_ifma}
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+2560]
	lea rcx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+1024]
	mov eax, 8
23:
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
	jne 23b
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+2560]
	lea rcx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+768]
	mov eax, 8
24:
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
	jne 24b
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+5120]
	lea rcx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+768]
	lea rax, QWORD PTR [rdi+768]
	lea r12, QWORD PTR [rdi+1024]
	call {vg_p384_pair8_ifma}
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+2560]
	lea rcx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+5120]
	mov eax, 8
25:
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
	jne 25b
	lea rbx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+4096]
	mov eax, 8
26:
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
	jne 26b
	lea rbx, QWORD PTR [rdi+5120]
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
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+5120]
	mov eax, 8
27:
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
	jne 27b
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+1024]
	lea rcx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+2816]
	mov eax, 8
28:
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
	jne 28b
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+2816]
	lea rcx, QWORD PTR [rdi+2816]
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
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+1024]
	lea rcx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+5120]
	mov eax, 8
29:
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
	jne 29b
	lea rbx, QWORD PTR [rdi+2816]
	lea r8, QWORD PTR [rdi+4352]
	mov eax, 8
210:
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
	jne 210b
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+5376]
	mov eax, 8
211:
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
	jne 211b
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+4352]
	lea rcx, QWORD PTR [rdi+4352]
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
	lea rbx, QWORD PTR [rdi+4352]
	lea r8, QWORD PTR [rdi+5120]
	mov eax, 8
212:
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
	jne 212b
	lea rbx, QWORD PTR [rdi+2816]
	lea rdx, QWORD PTR [rdi+4352]
	lea rcx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+4096]
	mov eax, 8
213:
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
	jne 213b
	lea rbx, QWORD PTR [rdi+5120]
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
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+4096]
	lea rcx, QWORD PTR [rdi+1024]
	lea r8, QWORD PTR [rdi+1024]
	mov eax, 8
214:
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
	jne 214b
	lea rbx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+5376]
	mov eax, 8
215:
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
	jne 215b
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+2304]
	lea rcx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+5120]
	mov eax, 8
216:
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
	jne 216b
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+5376]
	lea rcx, QWORD PTR [rdi+5376]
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
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+5376]
	lea rcx, QWORD PTR [rdi+4352]
	lea r8, QWORD PTR [rdi+4352]
	mov eax, 8
217:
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
	jne 217b
	lea rbx, QWORD PTR [rdi+4352]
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
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+5376]
	lea rcx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+4352]
	mov eax, 8
218:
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
	jne 218b
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+4096]
	mov eax, 8
219:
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
	jne 219b
	lea rbx, QWORD PTR [rdi+4352]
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
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+5120]
	lea rcx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+5120]
	mov eax, 8
220:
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
	jne 220b
	lea rbx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+4352]
	mov eax, 8
221:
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
	jne 221b
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+4352]
	lea rcx, QWORD PTR [rdi+4352]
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
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+4352]
	lea r8, QWORD PTR [rdi+5120]
	mov eax, 8
222:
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
	jne 222b
	lea rbx, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+4096]
	lea rcx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+1024]
	mov eax, 8
223:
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
	jne 223b
	lea rbx, QWORD PTR [rdi+5120]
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
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+4096]
	lea rcx, QWORD PTR [rdi+4352]
	lea r8, QWORD PTR [rdi+4096]
	mov eax, 8
224:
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
	jne 224b
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+5376]
	mov eax, 8
225:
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
	jne 225b
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+4352]
	lea r8, QWORD PTR [rdi+5120]
	mov eax, 8
226:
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
	jne 226b
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+5376]
	lea rcx, QWORD PTR [rdi+5376]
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
	lea rbx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+4096]
	mov eax, 8
227:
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
	jne 227b
	lea rbx, QWORD PTR [rdi+1024]
	lea rdx, QWORD PTR [rdi+5376]
	lea rcx, QWORD PTR [rdi+4352]
	lea r8, QWORD PTR [rdi+4352]
	mov eax, 8
228:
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
	jne 228b
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+4352]
	lea rcx, QWORD PTR [rdi+4352]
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
	lea rbx, QWORD PTR [rdi+5120]
	lea rdx, QWORD PTR [rdi+4352]
	lea rcx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+5120]
	mov eax, 8
229:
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
	jne 229b
	lea rbx, QWORD PTR [rdi+4352]
	lea r8, QWORD PTR [rdi+4096]
	mov eax, 8
230:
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
	jne 230b
	lea rbx, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+2304]
	lea rcx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+3328]
	mov eax, 8
231:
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
	jne 231b
	lea rbx, QWORD PTR [rdi+5120]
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
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+4096]
	lea rcx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+5376]
	mov eax, 8
232:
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
	jne 232b
	lea rbx, QWORD PTR [rdi+5376]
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
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+4096]
	lea rcx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2560]
	mov eax, 8
233:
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
	jne 233b
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+5376]
	mov eax, 8
234:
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
	jne 234b
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+5376]
	lea rcx, QWORD PTR [rdi+5376]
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
	lea rbx, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+4096]
	lea r8, QWORD PTR [rdi+4096]
	mov eax, 8
235:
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
	jne 235b
	lea rbx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+2560]
	mov eax, 8
236:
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
	jne 236b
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
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+5376]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+4096]
	mov eax, 8
237:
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
	jne 237b
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+5376]
	lea rcx, QWORD PTR [rdi+2304]
	lea r8, QWORD PTR [rdi+4352]
	mov eax, 8
238:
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
	jne 238b
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+4352]
	lea rcx, QWORD PTR [rdi+4352]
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
	lea rbx, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+5376]
	lea rcx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+5376]
	mov eax, 8
239:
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
	jne 239b
	lea rbx, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+3328]
	mov eax, 8
240:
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
	jne 240b
	lea rbx, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+4096]
	mov eax, 8
241:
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
	jne 241b
	lea rbx, QWORD PTR [rdi+5376]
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
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+5376]
	mov eax, 8
242:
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
	jne 242b
	lea rbx, QWORD PTR [rdi+4352]
	lea rdx, QWORD PTR [rdi+3328]
	lea rcx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+2560]
	mov eax, 8
243:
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
	jne 243b
	lea rbx, QWORD PTR [rdi+5376]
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
	call {vg_p384_mul4_ifma}
	vmovdqu64 YMMWORD PTR [rcx], ymm0
	vmovdqu64 YMMWORD PTR [rcx+32], ymm1
	vmovdqu64 YMMWORD PTR [rcx+64], ymm2
	vmovdqu64 YMMWORD PTR [rcx+96], ymm3
	vmovdqu64 YMMWORD PTR [rcx+128], ymm4
	vmovdqu64 YMMWORD PTR [rcx+160], ymm5
	vmovdqu64 YMMWORD PTR [rcx+192], ymm6
	vmovdqu64 YMMWORD PTR [rcx+224], ymm7
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+2560]
	lea rcx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+4096]
	mov eax, 8
244:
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
	jne 244b
	lea rbx, QWORD PTR [rdi+2560]
	lea r8, QWORD PTR [rdi+5376]
	mov eax, 8
245:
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
	jne 245b
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+2304]
	lea rcx, QWORD PTR [rdi+768]
	lea r8, QWORD PTR [rdi+768]
	mov eax, 8
246:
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
	jne 246b
	lea rbx, QWORD PTR [rdi+4096]
	lea rdx, QWORD PTR [rdi+5376]
	lea rcx, QWORD PTR [rdi+5376]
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
	lea rbx, QWORD PTR [rdi+2560]
	lea rdx, QWORD PTR [rdi+5376]
	lea rcx, QWORD PTR [rdi+3328]
	lea r8, QWORD PTR [rdi+3328]
	mov eax, 8
247:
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
	jne 247b
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+768]
	lea rcx, QWORD PTR [rdi+768]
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
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+3328]
	mov eax, 8
248:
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
	jne 248b
	lea rbx, QWORD PTR [rdi+768]
	lea rdx, QWORD PTR [rdi+5376]
	lea r8, QWORD PTR [rdi+5376]
	mov eax, 8
249:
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
	jne 249b
	lea rbx, QWORD PTR [rdi+3328]
	lea rdx, QWORD PTR [rdi+5376]
	lea rcx, QWORD PTR [rdi+5376]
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
	mov r12, QWORD PTR [rdi+1472]
	mov r13, QWORD PTR [rdi+1480]
	mov r14, QWORD PTR [rdi+1488]
	mov r15, QWORD PTR [rdi+1496]
	ret
	.cfi_endproc
	.p2align 6
