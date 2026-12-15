// The functions of `src/internal/vg_ec3_check_pt.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec3_check_pt:
	mov edx, DWORD PTR [edi+784]
	sub edx, DWORD PTR [edi+88]
	mov edx, DWORD PTR [edi+788]
	sbb edx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [edi+792]
	sbb edx, DWORD PTR [edi+96]
	mov edx, DWORD PTR [edi+796]
	sbb edx, DWORD PTR [edi+100]
	mov edx, DWORD PTR [edi+800]
	sbb edx, DWORD PTR [edi+104]
	mov edx, DWORD PTR [edi+804]
	sbb edx, DWORD PTR [edi+108]
	sbb eax, eax
	mov ebx, eax
	mov edx, DWORD PTR [edi+784]
	or edx, DWORD PTR [edi+788]
	or edx, DWORD PTR [edi+792]
	or edx, DWORD PTR [edi+796]
	or edx, DWORD PTR [edi+800]
	or edx, DWORD PTR [edi+804]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+1120]
	and eax, edx
	mov DWORD PTR [edi+1120], eax
	ret
	.p2align 6
