// The functions of `src/internal/vg_ec9_check_pt.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec9_check_pt:
	mov edx, DWORD PTR [edi+2224]
	sub edx, DWORD PTR [edi+136]
	mov edx, DWORD PTR [edi+2228]
	sbb edx, DWORD PTR [edi+140]
	mov edx, DWORD PTR [edi+2232]
	sbb edx, DWORD PTR [edi+144]
	mov edx, DWORD PTR [edi+2236]
	sbb edx, DWORD PTR [edi+148]
	mov edx, DWORD PTR [edi+2240]
	sbb edx, DWORD PTR [edi+152]
	mov edx, DWORD PTR [edi+2244]
	sbb edx, DWORD PTR [edi+156]
	mov edx, DWORD PTR [edi+2248]
	sbb edx, DWORD PTR [edi+160]
	mov edx, DWORD PTR [edi+2252]
	sbb edx, DWORD PTR [edi+164]
	mov edx, DWORD PTR [edi+2256]
	sbb edx, DWORD PTR [edi+168]
	mov edx, DWORD PTR [edi+2260]
	sbb edx, DWORD PTR [edi+172]
	mov edx, DWORD PTR [edi+2264]
	sbb edx, DWORD PTR [edi+176]
	mov edx, DWORD PTR [edi+2268]
	sbb edx, DWORD PTR [edi+180]
	mov edx, DWORD PTR [edi+2272]
	sbb edx, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+2276]
	sbb edx, DWORD PTR [edi+188]
	mov edx, DWORD PTR [edi+2280]
	sbb edx, DWORD PTR [edi+192]
	mov edx, DWORD PTR [edi+2284]
	sbb edx, DWORD PTR [edi+196]
	mov edx, DWORD PTR [edi+2288]
	sbb edx, DWORD PTR [edi+200]
	mov edx, DWORD PTR [edi+2292]
	sbb edx, DWORD PTR [edi+204]
	sbb eax, eax
	mov ebx, eax
	mov edx, DWORD PTR [edi+2224]
	or edx, DWORD PTR [edi+2228]
	or edx, DWORD PTR [edi+2232]
	or edx, DWORD PTR [edi+2236]
	or edx, DWORD PTR [edi+2240]
	or edx, DWORD PTR [edi+2244]
	or edx, DWORD PTR [edi+2248]
	or edx, DWORD PTR [edi+2252]
	or edx, DWORD PTR [edi+2256]
	or edx, DWORD PTR [edi+2260]
	or edx, DWORD PTR [edi+2264]
	or edx, DWORD PTR [edi+2268]
	or edx, DWORD PTR [edi+2272]
	or edx, DWORD PTR [edi+2276]
	or edx, DWORD PTR [edi+2280]
	or edx, DWORD PTR [edi+2284]
	or edx, DWORD PTR [edi+2288]
	or edx, DWORD PTR [edi+2292]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+3232]
	and eax, edx
	mov DWORD PTR [edi+3232], eax
	ret
	.p2align 6
