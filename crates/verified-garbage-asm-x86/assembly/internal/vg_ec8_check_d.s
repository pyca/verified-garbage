// The functions of `src/internal/vg_ec8_check_d.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec8_check_d:
	mov edx, DWORD PTR [edi+2112]
	sub edx, DWORD PTR [edi+128]
	mov edx, DWORD PTR [edi+2116]
	sbb edx, DWORD PTR [edi+132]
	mov edx, DWORD PTR [edi+2120]
	sbb edx, DWORD PTR [edi+136]
	mov edx, DWORD PTR [edi+2124]
	sbb edx, DWORD PTR [edi+140]
	mov edx, DWORD PTR [edi+2128]
	sbb edx, DWORD PTR [edi+144]
	mov edx, DWORD PTR [edi+2132]
	sbb edx, DWORD PTR [edi+148]
	mov edx, DWORD PTR [edi+2136]
	sbb edx, DWORD PTR [edi+152]
	mov edx, DWORD PTR [edi+2140]
	sbb edx, DWORD PTR [edi+156]
	mov edx, DWORD PTR [edi+2144]
	sbb edx, DWORD PTR [edi+160]
	mov edx, DWORD PTR [edi+2148]
	sbb edx, DWORD PTR [edi+164]
	mov edx, DWORD PTR [edi+2152]
	sbb edx, DWORD PTR [edi+168]
	mov edx, DWORD PTR [edi+2156]
	sbb edx, DWORD PTR [edi+172]
	mov edx, DWORD PTR [edi+2160]
	sbb edx, DWORD PTR [edi+176]
	mov edx, DWORD PTR [edi+2164]
	sbb edx, DWORD PTR [edi+180]
	mov edx, DWORD PTR [edi+2168]
	sbb edx, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+2172]
	sbb edx, DWORD PTR [edi+188]
	sbb eax, eax
	mov ebx, eax
	mov edx, DWORD PTR [edi+2112]
	or edx, DWORD PTR [edi+2116]
	or edx, DWORD PTR [edi+2120]
	or edx, DWORD PTR [edi+2124]
	or edx, DWORD PTR [edi+2128]
	or edx, DWORD PTR [edi+2132]
	or edx, DWORD PTR [edi+2136]
	or edx, DWORD PTR [edi+2140]
	or edx, DWORD PTR [edi+2144]
	or edx, DWORD PTR [edi+2148]
	or edx, DWORD PTR [edi+2152]
	or edx, DWORD PTR [edi+2156]
	or edx, DWORD PTR [edi+2160]
	or edx, DWORD PTR [edi+2164]
	or edx, DWORD PTR [edi+2168]
	or edx, DWORD PTR [edi+2172]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+2880]
	and eax, edx
	mov DWORD PTR [edi+2880], eax
	ret
	.p2align 6
