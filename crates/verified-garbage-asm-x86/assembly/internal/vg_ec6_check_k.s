// The functions of `src/internal/vg_ec6_check_k.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec6_check_k:
	mov edx, DWORD PTR [edi+1552]
	sub edx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [edi+1556]
	sbb edx, DWORD PTR [edi+116]
	mov edx, DWORD PTR [edi+1560]
	sbb edx, DWORD PTR [edi+120]
	mov edx, DWORD PTR [edi+1564]
	sbb edx, DWORD PTR [edi+124]
	mov edx, DWORD PTR [edi+1568]
	sbb edx, DWORD PTR [edi+128]
	mov edx, DWORD PTR [edi+1572]
	sbb edx, DWORD PTR [edi+132]
	mov edx, DWORD PTR [edi+1576]
	sbb edx, DWORD PTR [edi+136]
	mov edx, DWORD PTR [edi+1580]
	sbb edx, DWORD PTR [edi+140]
	mov edx, DWORD PTR [edi+1584]
	sbb edx, DWORD PTR [edi+144]
	mov edx, DWORD PTR [edi+1588]
	sbb edx, DWORD PTR [edi+148]
	mov edx, DWORD PTR [edi+1592]
	sbb edx, DWORD PTR [edi+152]
	mov edx, DWORD PTR [edi+1596]
	sbb edx, DWORD PTR [edi+156]
	sbb eax, eax
	mov ebx, eax
	mov edx, DWORD PTR [edi+1552]
	or edx, DWORD PTR [edi+1556]
	or edx, DWORD PTR [edi+1560]
	or edx, DWORD PTR [edi+1564]
	or edx, DWORD PTR [edi+1568]
	or edx, DWORD PTR [edi+1572]
	or edx, DWORD PTR [edi+1576]
	or edx, DWORD PTR [edi+1580]
	or edx, DWORD PTR [edi+1584]
	or edx, DWORD PTR [edi+1588]
	or edx, DWORD PTR [edi+1592]
	or edx, DWORD PTR [edi+1596]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+2176]
	and eax, edx
	mov DWORD PTR [edi+2176], eax
	ret
	.p2align 6
