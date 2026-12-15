// The functions of `src/internal/vg_ec3_check_k.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec3_check_k:
	mov edx, DWORD PTR [edi+808]
	sub edx, DWORD PTR [edi+88]
	mov edx, DWORD PTR [edi+812]
	sbb edx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [edi+816]
	sbb edx, DWORD PTR [edi+96]
	mov edx, DWORD PTR [edi+820]
	sbb edx, DWORD PTR [edi+100]
	mov edx, DWORD PTR [edi+824]
	sbb edx, DWORD PTR [edi+104]
	mov edx, DWORD PTR [edi+828]
	sbb edx, DWORD PTR [edi+108]
	sbb eax, eax
	mov ebx, eax
	mov edx, DWORD PTR [edi+808]
	or edx, DWORD PTR [edi+812]
	or edx, DWORD PTR [edi+816]
	or edx, DWORD PTR [edi+820]
	or edx, DWORD PTR [edi+824]
	or edx, DWORD PTR [edi+828]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+1120]
	and eax, edx
	mov DWORD PTR [edi+1120], eax
	ret
	.p2align 6
