// The functions of `src/internal/vg_brainpoolp320r1_mul_mod_n.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_mul_mod_n:
	mov eax, DWORD PTR [esp+4]
	mov ecx, 1153798929
	mov DWORD PTR [eax+3916], ecx
	mov ecx, -2037295781
	mov DWORD PTR [eax+3920], ecx
	mov ecx, -293185303
	mov DWORD PTR [eax+3924], ecx
	mov ecx, 759705287
	mov DWORD PTR [eax+3928], ecx
	mov ecx, -1232137565
	mov DWORD PTR [eax+3932], ecx
	mov ecx, -108015707
	mov DWORD PTR [eax+3936], ecx
	mov ecx, -771628955
	mov DWORD PTR [eax+3940], ecx
	mov ecx, -516130722
	mov DWORD PTR [eax+3944], ecx
	mov ecx, 918310839
	mov DWORD PTR [eax+3948], ecx
	mov ecx, -748796128
	mov DWORD PTR [eax+3952], ecx
	mov ecx, -60669425
	mov DWORD PTR [eax+3956], ecx
	call {vg_brainpoolp320r1_mul_mod}
	ret
	.p2align 6
