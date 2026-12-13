// The functions of `src/internal/vg_brainpoolp512r1_mul_mod_n.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_mul_mod_n:
	mov eax, DWORD PTR [esp+4]
	mov ecx, -1666645911
	mov DWORD PTR [eax+3796], ecx
	mov ecx, -1249405310
	mov DWORD PTR [eax+3800], ecx
	mov ecx, 140368605
	mov DWORD PTR [eax+3804], ecx
	mov ecx, 498193281
	mov DWORD PTR [eax+3808], ecx
	mov ecx, 2141982791
	mov DWORD PTR [eax+3812], ecx
	mov ecx, 1099325721
	mov DWORD PTR [eax+3816], ecx
	mov ecx, 1286153753
	mov DWORD PTR [eax+3820], ecx
	mov ecx, 1430150209
	mov DWORD PTR [eax+3824], ecx
	mov ecx, 1882392688
	mov DWORD PTR [eax+3828], ecx
	mov ecx, -698114870
	mov DWORD PTR [eax+3832], ecx
	mov ecx, -1278619122
	mov DWORD PTR [eax+3836], ecx
	mov ecx, -886010445
	mov DWORD PTR [eax+3840], ecx
	mov ecx, 868875271
	mov DWORD PTR [eax+3844], ecx
	mov ecx, 1070917294
	mov DWORD PTR [eax+3848], ecx
	mov ecx, -605436789
	mov DWORD PTR [eax+3852], ecx
	mov ecx, -1428316744
	mov DWORD PTR [eax+3856], ecx
	mov ecx, 253456423
	mov DWORD PTR [eax+3860], ecx
	call {vg_brainpoolp512r1_mul_mod}
	ret
	.p2align 6
