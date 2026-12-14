// The functions of `src/internal/vg_ec5_check_peer.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec5_check_peer:
	mov edx, DWORD PTR [edi+1384]
	sub edx, DWORD PTR [edi+64]
	mov edx, DWORD PTR [edi+1388]
	sbb edx, DWORD PTR [edi+68]
	mov edx, DWORD PTR [edi+1392]
	sbb edx, DWORD PTR [edi+72]
	mov edx, DWORD PTR [edi+1396]
	sbb edx, DWORD PTR [edi+76]
	mov edx, DWORD PTR [edi+1400]
	sbb edx, DWORD PTR [edi+80]
	mov edx, DWORD PTR [edi+1404]
	sbb edx, DWORD PTR [edi+84]
	mov edx, DWORD PTR [edi+1408]
	sbb edx, DWORD PTR [edi+88]
	mov edx, DWORD PTR [edi+1412]
	sbb edx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [edi+1416]
	sbb edx, DWORD PTR [edi+96]
	mov edx, DWORD PTR [edi+1420]
	sbb edx, DWORD PTR [edi+100]
	sbb eax, eax
	mov edx, eax
	mov eax, DWORD PTR [edi+1824]
	and eax, edx
	mov DWORD PTR [edi+1824], eax
	mov edx, DWORD PTR [edi+1504]
	sub edx, DWORD PTR [edi+64]
	mov edx, DWORD PTR [edi+1508]
	sbb edx, DWORD PTR [edi+68]
	mov edx, DWORD PTR [edi+1512]
	sbb edx, DWORD PTR [edi+72]
	mov edx, DWORD PTR [edi+1516]
	sbb edx, DWORD PTR [edi+76]
	mov edx, DWORD PTR [edi+1520]
	sbb edx, DWORD PTR [edi+80]
	mov edx, DWORD PTR [edi+1524]
	sbb edx, DWORD PTR [edi+84]
	mov edx, DWORD PTR [edi+1528]
	sbb edx, DWORD PTR [edi+88]
	mov edx, DWORD PTR [edi+1532]
	sbb edx, DWORD PTR [edi+92]
	mov edx, DWORD PTR [edi+1536]
	sbb edx, DWORD PTR [edi+96]
	mov edx, DWORD PTR [edi+1540]
	sbb edx, DWORD PTR [edi+100]
	sbb eax, eax
	mov edx, eax
	mov eax, DWORD PTR [edi+1824]
	and eax, edx
	mov DWORD PTR [edi+1824], eax
	ret
	.p2align 6
