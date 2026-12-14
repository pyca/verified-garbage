// The functions of `src/internal/vg_p384_check_point_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_check_point_adx:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov rdx, QWORD PTR [rdi+1648]
	sub rdx, QWORD PTR [rdi+64]
	mov rdx, QWORD PTR [rdi+1656]
	sbb rdx, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+1664]
	sbb rdx, QWORD PTR [rdi+80]
	mov rdx, QWORD PTR [rdi+1672]
	sbb rdx, QWORD PTR [rdi+88]
	mov rdx, QWORD PTR [rdi+1680]
	sbb rdx, QWORD PTR [rdi+96]
	mov rdx, QWORD PTR [rdi+1688]
	sbb rdx, QWORD PTR [rdi+104]
	sbb rax, rax
	mov rdx, rax
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+1792]
	sub rdx, QWORD PTR [rdi+64]
	mov rdx, QWORD PTR [rdi+1800]
	sbb rdx, QWORD PTR [rdi+72]
	mov rdx, QWORD PTR [rdi+1808]
	sbb rdx, QWORD PTR [rdi+80]
	mov rdx, QWORD PTR [rdi+1816]
	sbb rdx, QWORD PTR [rdi+88]
	mov rdx, QWORD PTR [rdi+1824]
	sbb rdx, QWORD PTR [rdi+96]
	mov rdx, QWORD PTR [rdi+1832]
	sbb rdx, QWORD PTR [rdi+104]
	sbb rax, rax
	mov rdx, rax
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov r12, rsi
	mov esi, 1696
	mov edx, 1648
	mov ecx, 1936
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1744
	mov edx, 1792
	mov ecx, 1936
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1840
	mov edx, 1744
	mov ecx, 1744
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2032
	mov edx, 1696
	mov ecx, 1696
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2080
	mov edx, 2032
	mov ecx, 1696
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2032
	mov edx, 352
	mov ecx, 1696
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+2080]
	mov r9, QWORD PTR [rdi+2088]
	mov r10, QWORD PTR [rdi+2096]
	mov r11, QWORD PTR [rdi+2104]
	mov r12, QWORD PTR [rdi+2112]
	mov r13, QWORD PTR [rdi+2120]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+2032]
	adc r9, QWORD PTR [rdi+2040]
	adc r10, QWORD PTR [rdi+2048]
	adc r11, QWORD PTR [rdi+2056]
	adc r12, QWORD PTR [rdi+2064]
	adc r13, QWORD PTR [rdi+2072]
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1888], r8
	mov QWORD PTR [rdi+1896], r9
	mov QWORD PTR [rdi+1904], r10
	mov QWORD PTR [rdi+1912], r11
	mov QWORD PTR [rdi+1920], r12
	mov QWORD PTR [rdi+1928], r13
	mov r8, QWORD PTR [rdi+1888]
	mov r9, QWORD PTR [rdi+1896]
	mov r10, QWORD PTR [rdi+1904]
	mov r11, QWORD PTR [rdi+1912]
	mov r12, QWORD PTR [rdi+1920]
	mov r13, QWORD PTR [rdi+1928]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1984]
	adc r9, QWORD PTR [rdi+1992]
	adc r10, QWORD PTR [rdi+2000]
	adc r11, QWORD PTR [rdi+2008]
	adc r12, QWORD PTR [rdi+2016]
	adc r13, QWORD PTR [rdi+2024]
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+2080], r8
	mov QWORD PTR [rdi+2088], r9
	mov QWORD PTR [rdi+2096], r10
	mov QWORD PTR [rdi+2104], r11
	mov QWORD PTR [rdi+2112], r12
	mov QWORD PTR [rdi+2120], r13
	mov r8, QWORD PTR [rdi+1840]
	mov r9, QWORD PTR [rdi+1848]
	mov r10, QWORD PTR [rdi+1856]
	mov r11, QWORD PTR [rdi+1864]
	mov r12, QWORD PTR [rdi+1872]
	mov r13, QWORD PTR [rdi+1880]
	sub r8, QWORD PTR [rdi+2080]
	sbb r9, QWORD PTR [rdi+2088]
	sbb r10, QWORD PTR [rdi+2096]
	sbb r11, QWORD PTR [rdi+2104]
	sbb r12, QWORD PTR [rdi+2112]
	sbb r13, QWORD PTR [rdi+2120]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+2032], r8
	mov QWORD PTR [rdi+2040], r9
	mov QWORD PTR [rdi+2048], r10
	mov QWORD PTR [rdi+2056], r11
	mov QWORD PTR [rdi+2064], r12
	mov QWORD PTR [rdi+2072], r13
	mov rdx, QWORD PTR [rdi+2032]
	or rdx, QWORD PTR [rdi+2040]
	or rdx, QWORD PTR [rdi+2048]
	or rdx, QWORD PTR [rdi+2056]
	or rdx, QWORD PTR [rdi+2064]
	or rdx, QWORD PTR [rdi+2072]
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rcx, QWORD PTR [rdi+2176]
	mov rax, QWORD PTR [rdi+448]
	mov rdx, QWORD PTR [rdi+1696]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1888], rax
	mov rax, QWORD PTR [rdi+456]
	mov rdx, QWORD PTR [rdi+1704]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1896], rax
	mov rax, QWORD PTR [rdi+464]
	mov rdx, QWORD PTR [rdi+1712]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1904], rax
	mov rax, QWORD PTR [rdi+472]
	mov rdx, QWORD PTR [rdi+1720]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1912], rax
	mov rax, QWORD PTR [rdi+480]
	mov rdx, QWORD PTR [rdi+1728]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1920], rax
	mov rax, QWORD PTR [rdi+488]
	mov rdx, QWORD PTR [rdi+1736]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1928], rax
	mov rax, QWORD PTR [rdi+496]
	mov rdx, QWORD PTR [rdi+1744]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2128], rax
	mov rax, QWORD PTR [rdi+504]
	mov rdx, QWORD PTR [rdi+1752]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2136], rax
	mov rax, QWORD PTR [rdi+512]
	mov rdx, QWORD PTR [rdi+1760]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2144], rax
	mov rax, QWORD PTR [rdi+520]
	mov rdx, QWORD PTR [rdi+1768]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2152], rax
	mov rax, QWORD PTR [rdi+528]
	mov rdx, QWORD PTR [rdi+1776]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2160], rax
	mov rax, QWORD PTR [rdi+536]
	mov rdx, QWORD PTR [rdi+1784]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+2168], rax
	ret
	.cfi_endproc
	.p2align 6
