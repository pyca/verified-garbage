// The functions of `src/internal/vg_inv384_mod_n.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv384_mod_n:
	mov eax, DWORD PTR [edi+112]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+120]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+124]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+132]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+136]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+140]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+144]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+148]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+152]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+156]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+1840]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+1844]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+1848]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+1852]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+1856]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+1860]
	mov DWORD PTR [edi+2292], eax
	mov eax, DWORD PTR [edi+1864]
	mov DWORD PTR [edi+2296], eax
	mov eax, DWORD PTR [edi+1868]
	mov DWORD PTR [edi+2300], eax
	mov eax, DWORD PTR [edi+1872]
	mov DWORD PTR [edi+2304], eax
	mov eax, DWORD PTR [edi+1876]
	mov DWORD PTR [edi+2308], eax
	mov eax, DWORD PTR [edi+1880]
	mov DWORD PTR [edi+2312], eax
	mov eax, DWORD PTR [edi+1884]
	mov DWORD PTR [edi+2316], eax
	call {vg_inv384}
	ret
	.p2align 6
