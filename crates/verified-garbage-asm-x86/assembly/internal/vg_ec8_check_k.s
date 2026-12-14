// The functions of `src/internal/vg_ec8_check_k.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec8_check_k:
	mov edx, DWORD PTR [edi+2048]
	sub edx, DWORD PTR [edi+128]
	mov edx, DWORD PTR [edi+2052]
	sbb edx, DWORD PTR [edi+132]
	mov edx, DWORD PTR [edi+2056]
	sbb edx, DWORD PTR [edi+136]
	mov edx, DWORD PTR [edi+2060]
	sbb edx, DWORD PTR [edi+140]
	mov edx, DWORD PTR [edi+2064]
	sbb edx, DWORD PTR [edi+144]
	mov edx, DWORD PTR [edi+2068]
	sbb edx, DWORD PTR [edi+148]
	mov edx, DWORD PTR [edi+2072]
	sbb edx, DWORD PTR [edi+152]
	mov edx, DWORD PTR [edi+2076]
	sbb edx, DWORD PTR [edi+156]
	mov edx, DWORD PTR [edi+2080]
	sbb edx, DWORD PTR [edi+160]
	mov edx, DWORD PTR [edi+2084]
	sbb edx, DWORD PTR [edi+164]
	mov edx, DWORD PTR [edi+2088]
	sbb edx, DWORD PTR [edi+168]
	mov edx, DWORD PTR [edi+2092]
	sbb edx, DWORD PTR [edi+172]
	mov edx, DWORD PTR [edi+2096]
	sbb edx, DWORD PTR [edi+176]
	mov edx, DWORD PTR [edi+2100]
	sbb edx, DWORD PTR [edi+180]
	mov edx, DWORD PTR [edi+2104]
	sbb edx, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+2108]
	sbb edx, DWORD PTR [edi+188]
	sbb eax, eax
	mov ebx, eax
	mov edx, DWORD PTR [edi+2048]
	or edx, DWORD PTR [edi+2052]
	or edx, DWORD PTR [edi+2056]
	or edx, DWORD PTR [edi+2060]
	or edx, DWORD PTR [edi+2064]
	or edx, DWORD PTR [edi+2068]
	or edx, DWORD PTR [edi+2072]
	or edx, DWORD PTR [edi+2076]
	or edx, DWORD PTR [edi+2080]
	or edx, DWORD PTR [edi+2084]
	or edx, DWORD PTR [edi+2088]
	or edx, DWORD PTR [edi+2092]
	or edx, DWORD PTR [edi+2096]
	or edx, DWORD PTR [edi+2100]
	or edx, DWORD PTR [edi+2104]
	or edx, DWORD PTR [edi+2108]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+2880]
	and eax, edx
	mov DWORD PTR [edi+2880], eax
	ret
	.p2align 6
