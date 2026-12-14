// The functions of `src/internal/vg_ec8_check_pt.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec8_check_pt:
	mov edx, DWORD PTR [edi+1984]
	sub edx, DWORD PTR [edi+128]
	mov edx, DWORD PTR [edi+1988]
	sbb edx, DWORD PTR [edi+132]
	mov edx, DWORD PTR [edi+1992]
	sbb edx, DWORD PTR [edi+136]
	mov edx, DWORD PTR [edi+1996]
	sbb edx, DWORD PTR [edi+140]
	mov edx, DWORD PTR [edi+2000]
	sbb edx, DWORD PTR [edi+144]
	mov edx, DWORD PTR [edi+2004]
	sbb edx, DWORD PTR [edi+148]
	mov edx, DWORD PTR [edi+2008]
	sbb edx, DWORD PTR [edi+152]
	mov edx, DWORD PTR [edi+2012]
	sbb edx, DWORD PTR [edi+156]
	mov edx, DWORD PTR [edi+2016]
	sbb edx, DWORD PTR [edi+160]
	mov edx, DWORD PTR [edi+2020]
	sbb edx, DWORD PTR [edi+164]
	mov edx, DWORD PTR [edi+2024]
	sbb edx, DWORD PTR [edi+168]
	mov edx, DWORD PTR [edi+2028]
	sbb edx, DWORD PTR [edi+172]
	mov edx, DWORD PTR [edi+2032]
	sbb edx, DWORD PTR [edi+176]
	mov edx, DWORD PTR [edi+2036]
	sbb edx, DWORD PTR [edi+180]
	mov edx, DWORD PTR [edi+2040]
	sbb edx, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+2044]
	sbb edx, DWORD PTR [edi+188]
	sbb eax, eax
	mov ebx, eax
	mov edx, DWORD PTR [edi+1984]
	or edx, DWORD PTR [edi+1988]
	or edx, DWORD PTR [edi+1992]
	or edx, DWORD PTR [edi+1996]
	or edx, DWORD PTR [edi+2000]
	or edx, DWORD PTR [edi+2004]
	or edx, DWORD PTR [edi+2008]
	or edx, DWORD PTR [edi+2012]
	or edx, DWORD PTR [edi+2016]
	or edx, DWORD PTR [edi+2020]
	or edx, DWORD PTR [edi+2024]
	or edx, DWORD PTR [edi+2028]
	or edx, DWORD PTR [edi+2032]
	or edx, DWORD PTR [edi+2036]
	or edx, DWORD PTR [edi+2040]
	or edx, DWORD PTR [edi+2044]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+2880]
	and eax, edx
	mov DWORD PTR [edi+2880], eax
	ret
	.p2align 6
