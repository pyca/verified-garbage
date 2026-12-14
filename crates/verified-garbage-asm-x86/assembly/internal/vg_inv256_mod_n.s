// The functions of `src/internal/vg_inv256_mod_n.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv256_mod_n:
	mov eax, DWORD PTR [edi+96]
	mov DWORD PTR [edi+1504], eax
	mov eax, DWORD PTR [edi+100]
	mov DWORD PTR [edi+1508], eax
	mov eax, DWORD PTR [edi+104]
	mov DWORD PTR [edi+1512], eax
	mov eax, DWORD PTR [edi+108]
	mov DWORD PTR [edi+1516], eax
	mov eax, DWORD PTR [edi+112]
	mov DWORD PTR [edi+1520], eax
	mov eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+1524], eax
	mov eax, DWORD PTR [edi+120]
	mov DWORD PTR [edi+1528], eax
	mov eax, DWORD PTR [edi+124]
	mov DWORD PTR [edi+1532], eax
	mov eax, DWORD PTR [edi+1248]
	mov DWORD PTR [edi+1536], eax
	mov eax, DWORD PTR [edi+1252]
	mov DWORD PTR [edi+1540], eax
	mov eax, DWORD PTR [edi+1256]
	mov DWORD PTR [edi+1544], eax
	mov eax, DWORD PTR [edi+1260]
	mov DWORD PTR [edi+1548], eax
	mov eax, DWORD PTR [edi+1264]
	mov DWORD PTR [edi+1552], eax
	mov eax, DWORD PTR [edi+1268]
	mov DWORD PTR [edi+1556], eax
	mov eax, DWORD PTR [edi+1272]
	mov DWORD PTR [edi+1560], eax
	mov eax, DWORD PTR [edi+1276]
	mov DWORD PTR [edi+1564], eax
	call {vg_inv256}
	ret
	.p2align 6
