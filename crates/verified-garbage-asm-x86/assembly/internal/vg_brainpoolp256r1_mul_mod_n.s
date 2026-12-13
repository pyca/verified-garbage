// The functions of `src/internal/vg_brainpoolp256r1_mul_mod_n.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_mul_mod_n:
	mov eax, DWORD PTR [esp+4]
	mov ecx, -1756866905
	mov DWORD PTR [eax+3956], ecx
	mov ecx, -1877078398
	mov DWORD PTR [eax+3960], ecx
	mov ecx, -1251891465
	mov DWORD PTR [eax+3964], ecx
	mov ecx, -1942390109
	mov DWORD PTR [eax+3968], ecx
	mov ecx, -1652322959
	mov DWORD PTR [eax+3972], ecx
	mov ecx, 1046874768
	mov DWORD PTR [eax+3976], ecx
	mov ecx, -1578194500
	mov DWORD PTR [eax+3980], ecx
	mov ecx, -1443145765
	mov DWORD PTR [eax+3984], ecx
	mov ecx, -877392151
	mov DWORD PTR [eax+3988], ecx
	call {vg_brainpoolp256r1_mul_mod}
	ret
	.p2align 6
