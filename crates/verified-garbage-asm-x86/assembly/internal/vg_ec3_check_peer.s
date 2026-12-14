// The functions of `src/internal/vg_ec3_check_peer.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec3_check_peer:
	mov edx, DWORD PTR [edi+856]
	sub edx, DWORD PTR [edi+64]
	mov edx, DWORD PTR [edi+860]
	sbb edx, DWORD PTR [edi+68]
	mov edx, DWORD PTR [edi+864]
	sbb edx, DWORD PTR [edi+72]
	mov edx, DWORD PTR [edi+868]
	sbb edx, DWORD PTR [edi+76]
	mov edx, DWORD PTR [edi+872]
	sbb edx, DWORD PTR [edi+80]
	mov edx, DWORD PTR [edi+876]
	sbb edx, DWORD PTR [edi+84]
	sbb eax, eax
	mov edx, eax
	mov eax, DWORD PTR [edi+1120]
	and eax, edx
	mov DWORD PTR [edi+1120], eax
	mov edx, DWORD PTR [edi+928]
	sub edx, DWORD PTR [edi+64]
	mov edx, DWORD PTR [edi+932]
	sbb edx, DWORD PTR [edi+68]
	mov edx, DWORD PTR [edi+936]
	sbb edx, DWORD PTR [edi+72]
	mov edx, DWORD PTR [edi+940]
	sbb edx, DWORD PTR [edi+76]
	mov edx, DWORD PTR [edi+944]
	sbb edx, DWORD PTR [edi+80]
	mov edx, DWORD PTR [edi+948]
	sbb edx, DWORD PTR [edi+84]
	sbb eax, eax
	mov edx, eax
	mov eax, DWORD PTR [edi+1120]
	and eax, edx
	mov DWORD PTR [edi+1120], eax
	ret
	.p2align 6
