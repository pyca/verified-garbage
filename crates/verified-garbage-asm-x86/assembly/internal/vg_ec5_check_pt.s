// The functions of `src/internal/vg_ec5_check_pt.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec5_check_pt:
	mov edx, DWORD PTR [edi+1264]
	sub edx, DWORD PTR [edi+104]
	mov edx, DWORD PTR [edi+1268]
	sbb edx, DWORD PTR [edi+108]
	mov edx, DWORD PTR [edi+1272]
	sbb edx, DWORD PTR [edi+112]
	mov edx, DWORD PTR [edi+1276]
	sbb edx, DWORD PTR [edi+116]
	mov edx, DWORD PTR [edi+1280]
	sbb edx, DWORD PTR [edi+120]
	mov edx, DWORD PTR [edi+1284]
	sbb edx, DWORD PTR [edi+124]
	mov edx, DWORD PTR [edi+1288]
	sbb edx, DWORD PTR [edi+128]
	mov edx, DWORD PTR [edi+1292]
	sbb edx, DWORD PTR [edi+132]
	mov edx, DWORD PTR [edi+1296]
	sbb edx, DWORD PTR [edi+136]
	mov edx, DWORD PTR [edi+1300]
	sbb edx, DWORD PTR [edi+140]
	sbb eax, eax
	mov ebx, eax
	mov edx, DWORD PTR [edi+1264]
	or edx, DWORD PTR [edi+1268]
	or edx, DWORD PTR [edi+1272]
	or edx, DWORD PTR [edi+1276]
	or edx, DWORD PTR [edi+1280]
	or edx, DWORD PTR [edi+1284]
	or edx, DWORD PTR [edi+1288]
	or edx, DWORD PTR [edi+1292]
	or edx, DWORD PTR [edi+1296]
	or edx, DWORD PTR [edi+1300]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+1824]
	and eax, edx
	mov DWORD PTR [edi+1824], eax
	ret
	.p2align 6
