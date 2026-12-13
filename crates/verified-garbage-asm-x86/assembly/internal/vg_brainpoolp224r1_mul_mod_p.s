// The functions of `src/internal/vg_brainpoolp224r1_mul_mod_p.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_mul_mod_p:
	mov eax, DWORD PTR [esp+4]
	mov ecx, 2127085823
	mov DWORD PTR [eax+3956], ecx
	mov ecx, -1747285515
	mov DWORD PTR [eax+3960], ecx
	mov ecx, -1331755177
	mov DWORD PTR [eax+3964], ecx
	mov ecx, 1976686471
	mov DWORD PTR [eax+3968], ecx
	mov ecx, 706228261
	mov DWORD PTR [eax+3972], ecx
	mov ecx, 641951366
	mov DWORD PTR [eax+3976], ecx
	mov ecx, -675203926
	mov DWORD PTR [eax+3980], ecx
	mov ecx, -515260159
	mov DWORD PTR [eax+3988], ecx
	call {vg_brainpoolp224r1_mul_mod}
	ret
	.p2align 6
