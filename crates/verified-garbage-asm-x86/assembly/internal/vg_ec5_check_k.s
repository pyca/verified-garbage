// The functions of `src/internal/vg_ec5_check_k.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec5_check_k:
	mov edx, DWORD PTR [edi+1304]
	sub edx, DWORD PTR [edi+104]
	mov edx, DWORD PTR [edi+1308]
	sbb edx, DWORD PTR [edi+108]
	mov edx, DWORD PTR [edi+1312]
	sbb edx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [edi+1316]
	sbb edx, DWORD PTR [edi+116]
	mov edx, DWORD PTR [edi+1320]
	sbb edx, DWORD PTR [edi+120]
	mov edx, DWORD PTR [edi+1324]
	sbb edx, DWORD PTR [edi+124]
	mov edx, DWORD PTR [edi+1328]
	sbb edx, DWORD PTR [edi+128]
	mov edx, DWORD PTR [edi+1332]
	sbb edx, DWORD PTR [edi+132]
	mov edx, DWORD PTR [edi+1336]
	sbb edx, DWORD PTR [edi+136]
	mov edx, DWORD PTR [edi+1340]
	sbb edx, DWORD PTR [edi+140]
	sbb eax, eax
	mov ebx, eax
	mov edx, DWORD PTR [edi+1304]
	or edx, DWORD PTR [edi+1308]
	or edx, DWORD PTR [edi+1312]
	or edx, DWORD PTR [edi+1316]
	or edx, DWORD PTR [edi+1320]
	or edx, DWORD PTR [edi+1324]
	or edx, DWORD PTR [edi+1328]
	or edx, DWORD PTR [edi+1332]
	or edx, DWORD PTR [edi+1336]
	or edx, DWORD PTR [edi+1340]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+1824]
	and eax, edx
	mov DWORD PTR [edi+1824], eax
	ret
	.p2align 6
