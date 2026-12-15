// The functions of `src/internal/vg_ec6_check_pt.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec6_check_pt:
	mov edx, DWORD PTR [edi+1504]
	sub edx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [edi+1508]
	sbb edx, DWORD PTR [edi+116]
	mov edx, DWORD PTR [edi+1512]
	sbb edx, DWORD PTR [edi+120]
	mov edx, DWORD PTR [edi+1516]
	sbb edx, DWORD PTR [edi+124]
	mov edx, DWORD PTR [edi+1520]
	sbb edx, DWORD PTR [edi+128]
	mov edx, DWORD PTR [edi+1524]
	sbb edx, DWORD PTR [edi+132]
	mov edx, DWORD PTR [edi+1528]
	sbb edx, DWORD PTR [edi+136]
	mov edx, DWORD PTR [edi+1532]
	sbb edx, DWORD PTR [edi+140]
	mov edx, DWORD PTR [edi+1536]
	sbb edx, DWORD PTR [edi+144]
	mov edx, DWORD PTR [edi+1540]
	sbb edx, DWORD PTR [edi+148]
	mov edx, DWORD PTR [edi+1544]
	sbb edx, DWORD PTR [edi+152]
	mov edx, DWORD PTR [edi+1548]
	sbb edx, DWORD PTR [edi+156]
	sbb eax, eax
	mov ebx, eax
	mov edx, DWORD PTR [edi+1504]
	or edx, DWORD PTR [edi+1508]
	or edx, DWORD PTR [edi+1512]
	or edx, DWORD PTR [edi+1516]
	or edx, DWORD PTR [edi+1520]
	or edx, DWORD PTR [edi+1524]
	or edx, DWORD PTR [edi+1528]
	or edx, DWORD PTR [edi+1532]
	or edx, DWORD PTR [edi+1536]
	or edx, DWORD PTR [edi+1540]
	or edx, DWORD PTR [edi+1544]
	or edx, DWORD PTR [edi+1548]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+2176]
	and eax, edx
	mov DWORD PTR [edi+2176], eax
	ret
	.p2align 6
