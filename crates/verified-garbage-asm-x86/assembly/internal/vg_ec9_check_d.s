// The functions of `src/internal/vg_ec9_check_d.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec9_check_d:
	mov edx, DWORD PTR [edi+2368]
	sub edx, DWORD PTR [edi+136]
	mov edx, DWORD PTR [edi+2372]
	sbb edx, DWORD PTR [edi+140]
	mov edx, DWORD PTR [edi+2376]
	sbb edx, DWORD PTR [edi+144]
	mov edx, DWORD PTR [edi+2380]
	sbb edx, DWORD PTR [edi+148]
	mov edx, DWORD PTR [edi+2384]
	sbb edx, DWORD PTR [edi+152]
	mov edx, DWORD PTR [edi+2388]
	sbb edx, DWORD PTR [edi+156]
	mov edx, DWORD PTR [edi+2392]
	sbb edx, DWORD PTR [edi+160]
	mov edx, DWORD PTR [edi+2396]
	sbb edx, DWORD PTR [edi+164]
	mov edx, DWORD PTR [edi+2400]
	sbb edx, DWORD PTR [edi+168]
	mov edx, DWORD PTR [edi+2404]
	sbb edx, DWORD PTR [edi+172]
	mov edx, DWORD PTR [edi+2408]
	sbb edx, DWORD PTR [edi+176]
	mov edx, DWORD PTR [edi+2412]
	sbb edx, DWORD PTR [edi+180]
	mov edx, DWORD PTR [edi+2416]
	sbb edx, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+2420]
	sbb edx, DWORD PTR [edi+188]
	mov edx, DWORD PTR [edi+2424]
	sbb edx, DWORD PTR [edi+192]
	mov edx, DWORD PTR [edi+2428]
	sbb edx, DWORD PTR [edi+196]
	mov edx, DWORD PTR [edi+2432]
	sbb edx, DWORD PTR [edi+200]
	mov edx, DWORD PTR [edi+2436]
	sbb edx, DWORD PTR [edi+204]
	sbb eax, eax
	mov ebx, eax
	mov edx, DWORD PTR [edi+2368]
	or edx, DWORD PTR [edi+2372]
	or edx, DWORD PTR [edi+2376]
	or edx, DWORD PTR [edi+2380]
	or edx, DWORD PTR [edi+2384]
	or edx, DWORD PTR [edi+2388]
	or edx, DWORD PTR [edi+2392]
	or edx, DWORD PTR [edi+2396]
	or edx, DWORD PTR [edi+2400]
	or edx, DWORD PTR [edi+2404]
	or edx, DWORD PTR [edi+2408]
	or edx, DWORD PTR [edi+2412]
	or edx, DWORD PTR [edi+2416]
	or edx, DWORD PTR [edi+2420]
	or edx, DWORD PTR [edi+2424]
	or edx, DWORD PTR [edi+2428]
	or edx, DWORD PTR [edi+2432]
	or edx, DWORD PTR [edi+2436]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+3232]
	and eax, edx
	mov DWORD PTR [edi+3232], eax
	ret
	.p2align 6
