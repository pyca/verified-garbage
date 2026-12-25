// The functions of `src/internal/vg_inv384_mod_p.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv384_mod_p:
	mov eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+68]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+72]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+76]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+80]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+84]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+88]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+92]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+96]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+100]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+104]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+108]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+832]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+836]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+840]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+844]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+848]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+852]
	mov DWORD PTR [edi+2292], eax
	mov eax, DWORD PTR [edi+856]
	mov DWORD PTR [edi+2296], eax
	mov eax, DWORD PTR [edi+860]
	mov DWORD PTR [edi+2300], eax
	mov eax, DWORD PTR [edi+864]
	mov DWORD PTR [edi+2304], eax
	mov eax, DWORD PTR [edi+868]
	mov DWORD PTR [edi+2308], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+2312], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+2316], eax
	call {vg_inv384}
	ret
	.p2align 6
