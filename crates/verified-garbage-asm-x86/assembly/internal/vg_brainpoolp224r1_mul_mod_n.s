// The functions of `src/internal/vg_brainpoolp224r1_mul_mod_n.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_mul_mod_n:
	mov eax, DWORD PTR [esp+4]
	mov ecx, -1515744353
	mov DWORD PTR [eax+3956], ecx
	mov ecx, 1843313827
	mov DWORD PTR [eax+3960], ecx
	mov ecx, -787039157
	mov DWORD PTR [eax+3964], ecx
	mov ecx, 1976630168
	mov DWORD PTR [eax+3968], ecx
	mov ecx, 706228261
	mov DWORD PTR [eax+3972], ecx
	mov ecx, 641951366
	mov DWORD PTR [eax+3976], ecx
	mov ecx, -675203926
	mov DWORD PTR [eax+3980], ecx
	mov ecx, 1828403105
	mov DWORD PTR [eax+3988], ecx
	call {vg_brainpoolp224r1_mul_mod}
	ret
	.p2align 6
