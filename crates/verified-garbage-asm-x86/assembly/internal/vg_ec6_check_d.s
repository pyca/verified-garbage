// The functions of `src/internal/vg_ec6_check_d.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec6_check_d:
	mov edx, DWORD PTR [edi+1600]
	sub edx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [edi+1604]
	sbb edx, DWORD PTR [edi+116]
	mov edx, DWORD PTR [edi+1608]
	sbb edx, DWORD PTR [edi+120]
	mov edx, DWORD PTR [edi+1612]
	sbb edx, DWORD PTR [edi+124]
	mov edx, DWORD PTR [edi+1616]
	sbb edx, DWORD PTR [edi+128]
	mov edx, DWORD PTR [edi+1620]
	sbb edx, DWORD PTR [edi+132]
	mov edx, DWORD PTR [edi+1624]
	sbb edx, DWORD PTR [edi+136]
	mov edx, DWORD PTR [edi+1628]
	sbb edx, DWORD PTR [edi+140]
	mov edx, DWORD PTR [edi+1632]
	sbb edx, DWORD PTR [edi+144]
	mov edx, DWORD PTR [edi+1636]
	sbb edx, DWORD PTR [edi+148]
	mov edx, DWORD PTR [edi+1640]
	sbb edx, DWORD PTR [edi+152]
	mov edx, DWORD PTR [edi+1644]
	sbb edx, DWORD PTR [edi+156]
	sbb eax, eax
	mov ebx, eax
	mov edx, DWORD PTR [edi+1600]
	or edx, DWORD PTR [edi+1604]
	or edx, DWORD PTR [edi+1608]
	or edx, DWORD PTR [edi+1612]
	or edx, DWORD PTR [edi+1616]
	or edx, DWORD PTR [edi+1620]
	or edx, DWORD PTR [edi+1624]
	or edx, DWORD PTR [edi+1628]
	or edx, DWORD PTR [edi+1632]
	or edx, DWORD PTR [edi+1636]
	or edx, DWORD PTR [edi+1640]
	or edx, DWORD PTR [edi+1644]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+2176]
	and eax, edx
	mov DWORD PTR [edi+2176], eax
	ret
	.p2align 6
