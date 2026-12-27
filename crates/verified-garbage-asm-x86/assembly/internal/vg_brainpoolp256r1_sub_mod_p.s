// The functions of `src/internal/vg_brainpoolp256r1_sub_mod_p.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_sub_mod_p:
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [eax+3952], ebx
	mov ebx, eax
	mov ecx, DWORD PTR [esp+12]
	add ecx, ebx
	mov edx, DWORD PTR [esp+16]
	add edx, ebx
	mov eax, DWORD PTR [ecx]
	sub eax, DWORD PTR [edx]
	mov DWORD PTR [ebx+3840], eax
	mov eax, DWORD PTR [ecx+4]
	sbb eax, DWORD PTR [edx+4]
	mov DWORD PTR [ebx+3844], eax
	mov eax, DWORD PTR [ecx+8]
	sbb eax, DWORD PTR [edx+8]
	mov DWORD PTR [ebx+3848], eax
	mov eax, DWORD PTR [ecx+12]
	sbb eax, DWORD PTR [edx+12]
	mov DWORD PTR [ebx+3852], eax
	mov eax, DWORD PTR [ecx+16]
	sbb eax, DWORD PTR [edx+16]
	mov DWORD PTR [ebx+3856], eax
	mov eax, DWORD PTR [ecx+20]
	sbb eax, DWORD PTR [edx+20]
	mov DWORD PTR [ebx+3860], eax
	mov eax, DWORD PTR [ecx+24]
	sbb eax, DWORD PTR [edx+24]
	mov DWORD PTR [ebx+3864], eax
	mov eax, DWORD PTR [ecx+28]
	sbb eax, DWORD PTR [edx+28]
	mov DWORD PTR [ebx+3868], eax
	sbb eax, eax
	mov edx, 527324023
	and edx, eax
	mov DWORD PTR [ebx+3908], edx
	mov edx, 538134557
	and edx, eax
	mov DWORD PTR [ebx+3912], edx
	mov edx, -718921688
	and edx, eax
	mov DWORD PTR [ebx+3916], edx
	mov edx, 1849423395
	and edx, eax
	mov DWORD PTR [ebx+3920], edx
	mov edx, -1652322958
	and edx, eax
	mov DWORD PTR [ebx+3924], edx
	mov edx, 1046874768
	and edx, eax
	mov DWORD PTR [ebx+3928], edx
	mov edx, -1578194500
	and edx, eax
	mov DWORD PTR [ebx+3932], edx
	mov edx, -1443145765
	and edx, eax
	mov DWORD PTR [ebx+3936], edx
	mov ecx, DWORD PTR [esp+8]
	add ecx, ebx
	mov edx, DWORD PTR [ebx+3840]
	add edx, DWORD PTR [ebx+3908]
	mov DWORD PTR [ecx], edx
	mov edx, DWORD PTR [ebx+3844]
	adc edx, DWORD PTR [ebx+3912]
	mov DWORD PTR [ecx+4], edx
	mov edx, DWORD PTR [ebx+3848]
	adc edx, DWORD PTR [ebx+3916]
	mov DWORD PTR [ecx+8], edx
	mov edx, DWORD PTR [ebx+3852]
	adc edx, DWORD PTR [ebx+3920]
	mov DWORD PTR [ecx+12], edx
	mov edx, DWORD PTR [ebx+3856]
	adc edx, DWORD PTR [ebx+3924]
	mov DWORD PTR [ecx+16], edx
	mov edx, DWORD PTR [ebx+3860]
	adc edx, DWORD PTR [ebx+3928]
	mov DWORD PTR [ecx+20], edx
	mov edx, DWORD PTR [ebx+3864]
	adc edx, DWORD PTR [ebx+3932]
	mov DWORD PTR [ecx+24], edx
	mov edx, DWORD PTR [ebx+3868]
	adc edx, DWORD PTR [ebx+3936]
	mov DWORD PTR [ecx+28], edx
	mov ebx, DWORD PTR [ebx+3952]
	ret
	.p2align 6
