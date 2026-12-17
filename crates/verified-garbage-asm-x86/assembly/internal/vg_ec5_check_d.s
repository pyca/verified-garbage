// The functions of `src/internal/vg_ec5_check_d.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec5_check_d:
	mov edx, DWORD PTR [edi+1344]
	sub edx, DWORD PTR [edi+104]
	mov edx, DWORD PTR [edi+1348]
	sbb edx, DWORD PTR [edi+108]
	mov edx, DWORD PTR [edi+1352]
	sbb edx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [edi+1356]
	sbb edx, DWORD PTR [edi+116]
	mov edx, DWORD PTR [edi+1360]
	sbb edx, DWORD PTR [edi+120]
	mov edx, DWORD PTR [edi+1364]
	sbb edx, DWORD PTR [edi+124]
	mov edx, DWORD PTR [edi+1368]
	sbb edx, DWORD PTR [edi+128]
	mov edx, DWORD PTR [edi+1372]
	sbb edx, DWORD PTR [edi+132]
	mov edx, DWORD PTR [edi+1376]
	sbb edx, DWORD PTR [edi+136]
	mov edx, DWORD PTR [edi+1380]
	sbb edx, DWORD PTR [edi+140]
	sbb eax, eax
	mov ebx, eax
	mov edx, DWORD PTR [edi+1344]
	or edx, DWORD PTR [edi+1348]
	or edx, DWORD PTR [edi+1352]
	or edx, DWORD PTR [edi+1356]
	or edx, DWORD PTR [edi+1360]
	or edx, DWORD PTR [edi+1364]
	or edx, DWORD PTR [edi+1368]
	or edx, DWORD PTR [edi+1372]
	or edx, DWORD PTR [edi+1376]
	or edx, DWORD PTR [edi+1380]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+1824]
	and eax, edx
	mov DWORD PTR [edi+1824], eax
	ret
	.p2align 6
