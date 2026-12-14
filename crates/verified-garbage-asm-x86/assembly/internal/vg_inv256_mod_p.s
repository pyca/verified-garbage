// The functions of `src/internal/vg_inv256_mod_p.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv256_mod_p:
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+1504], eax
	mov eax, DWORD PTR [edi+68]
	mov DWORD PTR [edi+1508], eax
	mov eax, DWORD PTR [edi+72]
	mov DWORD PTR [edi+1512], eax
	mov eax, DWORD PTR [edi+76]
	mov DWORD PTR [edi+1516], eax
	mov eax, DWORD PTR [edi+80]
	mov DWORD PTR [edi+1520], eax
	mov eax, DWORD PTR [edi+84]
	mov DWORD PTR [edi+1524], eax
	mov eax, DWORD PTR [edi+88]
	mov DWORD PTR [edi+1528], eax
	mov eax, DWORD PTR [edi+92]
	mov DWORD PTR [edi+1532], eax
	mov eax, DWORD PTR [edi+576]
	mov DWORD PTR [edi+1536], eax
	mov eax, DWORD PTR [edi+580]
	mov DWORD PTR [edi+1540], eax
	mov eax, DWORD PTR [edi+584]
	mov DWORD PTR [edi+1544], eax
	mov eax, DWORD PTR [edi+588]
	mov DWORD PTR [edi+1548], eax
	mov eax, DWORD PTR [edi+592]
	mov DWORD PTR [edi+1552], eax
	mov eax, DWORD PTR [edi+596]
	mov DWORD PTR [edi+1556], eax
	mov eax, DWORD PTR [edi+600]
	mov DWORD PTR [edi+1560], eax
	mov eax, DWORD PTR [edi+604]
	mov DWORD PTR [edi+1564], eax
	call {vg_inv256}
	ret
	.p2align 6
