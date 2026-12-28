// The functions of `src/internal/vg_triple_des_pass.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_pass:
20:
	mov eax, DWORD PTR [edi+324]
	mov ecx, DWORD PTR [eax]
	mov DWORD PTR [edi+316], ecx
	mov ecx, DWORD PTR [eax+4]
	mov DWORD PTR [edi+320], ecx
	add eax, DWORD PTR [edi+348]
	mov DWORD PTR [edi+324], eax
	mov eax, DWORD PTR [edi+320]
	shr eax, 11
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+184]
	mov DWORD PTR [edi], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 12
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+216]
	mov DWORD PTR [edi+4], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 13
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+248]
	mov DWORD PTR [edi+8], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 14
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+280]
	mov DWORD PTR [edi+12], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 15
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+312]
	mov DWORD PTR [edi+16], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 16
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+64]
	mov DWORD PTR [edi+20], ecx
	mov eax, DWORD PTR [edi+4]
	xor eax, -1
	and eax, DWORD PTR [edi+20]
	mov ebx, DWORD PTR [edi+8]
	xor ebx, eax
	mov ecx, DWORD PTR [edi+12]
	or ecx, DWORD PTR [edi]
	mov edx, DWORD PTR [edi+20]
	xor edx, DWORD PTR [edi+12]
	mov esi, ecx
	and esi, edx
	mov DWORD PTR [edi+24], ecx
	mov ecx, DWORD PTR [edi+8]
	xor ecx, esi
	mov DWORD PTR [edi+28], eax
	mov eax, ebx
	xor eax, -1
	and eax, ecx
	mov DWORD PTR [edi+32], edx
	mov edx, DWORD PTR [edi+4]
	xor edx, DWORD PTR [edi]
	mov DWORD PTR [edi+36], ecx
	mov ecx, DWORD PTR [edi+12]
	xor ecx, edx
	xor ecx, -1
	and ecx, ebx
	or esi, DWORD PTR [edi]
	xor ecx, esi
	mov esi, eax
	xor esi, -1
	and esi, ecx
	mov DWORD PTR [edi+40], esi
	mov esi, DWORD PTR [edi+20]
	or esi, DWORD PTR [edi]
	mov DWORD PTR [edi], eax
	mov eax, ecx
	or eax, esi
	mov DWORD PTR [edi+44], ecx
	mov ecx, DWORD PTR [edi+36]
	xor ecx, -1
	and ecx, DWORD PTR [edi+4]
	mov DWORD PTR [edi+36], ebx
	mov ebx, eax
	xor ebx, ecx
	xor esi, -1
	and esi, DWORD PTR [edi+8]
	xor esi, ecx
	mov DWORD PTR [edi+8], ecx
	mov ecx, DWORD PTR [edi+32]
	xor ecx, -1
	and ecx, edx
	or esi, ecx
	mov ecx, DWORD PTR [edi+28]
	xor ecx, -1
	and ecx, DWORD PTR [edi+12]
	mov DWORD PTR [edi+28], esi
	mov esi, DWORD PTR [edi+36]
	xor esi, eax
	xor ecx, -1
	and ecx, esi
	mov esi, ecx
	xor esi, -1
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [edi+24]
	and eax, DWORD PTR [edi+44]
	xor esi, eax
	or ebx, DWORD PTR [edi+16]
	xor ebx, DWORD PTR [edi+16]
	xor ebx, esi
	xor ecx, edx
	or ecx, DWORD PTR [edi+8]
	xor ecx, DWORD PTR [edi+24]
	xor ecx, DWORD PTR [edi+20]
	xor esi, ecx
	mov eax, DWORD PTR [edi]
	or eax, DWORD PTR [edi+16]
	xor eax, esi
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [edi+24]
	xor eax, DWORD PTR [edi+12]
	or eax, DWORD PTR [edi+28]
	xor eax, ecx
	or edx, esi
	xor edx, eax
	mov esi, DWORD PTR [edi+40]
	or esi, DWORD PTR [edi+16]
	xor esi, edx
	mov edx, DWORD PTR [edi+4]
	or edx, DWORD PTR [edi+36]
	xor eax, -1
	and eax, edx
	and ecx, DWORD PTR [edi+40]
	xor eax, ecx
	or eax, DWORD PTR [edi+16]
	xor eax, DWORD PTR [edi+28]
	mov ecx, esi
	mov edx, DWORD PTR [edi]
	xor eax, DWORD PTR [edi+92]
	mov DWORD PTR [edi+92], eax
	xor ebx, DWORD PTR [edi+100]
	mov DWORD PTR [edi+100], ebx
	xor ecx, DWORD PTR [edi+292]
	mov DWORD PTR [edi+292], ecx
	xor edx, DWORD PTR [edi+300]
	mov DWORD PTR [edi+300], edx
	mov eax, DWORD PTR [edi+320]
	shr eax, 5
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+304]
	mov DWORD PTR [edi], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 6
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+88]
	mov DWORD PTR [edi+4], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 7
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+120]
	mov DWORD PTR [edi+8], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 8
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+152]
	mov DWORD PTR [edi+12], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 9
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+184]
	mov DWORD PTR [edi+16], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 10
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+216]
	mov DWORD PTR [edi+20], ecx
	mov eax, DWORD PTR [edi+16]
	xor eax, DWORD PTR [edi+4]
	mov ebx, DWORD PTR [edi]
	xor ebx, -1
	and ebx, DWORD PTR [edi+20]
	xor ebx, -1
	and ebx, DWORD PTR [edi+4]
	mov ecx, DWORD PTR [edi+16]
	or ecx, ebx
	mov edx, DWORD PTR [edi]
	xor edx, -1
	and edx, eax
	mov esi, DWORD PTR [edi+20]
	and esi, eax
	xor esi, DWORD PTR [edi+4]
	mov DWORD PTR [edi+4], eax
	mov eax, edx
	xor eax, -1
	and eax, esi
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [edi+12]
	and eax, DWORD PTR [edi]
	xor ebx, edx
	and ebx, ecx
	mov edx, eax
	xor edx, -1
	and edx, ebx
	mov DWORD PTR [edi+28], ecx
	mov ecx, DWORD PTR [edi+12]
	and ecx, ebx
	mov DWORD PTR [edi+32], ebx
	mov ebx, DWORD PTR [edi+20]
	xor ebx, -1
	xor ebx, ecx
	mov DWORD PTR [edi+20], ecx
	mov ecx, DWORD PTR [edi]
	xor ecx, DWORD PTR [edi+4]
	mov DWORD PTR [edi], esi
	mov esi, eax
	xor esi, -1
	and esi, ecx
	mov DWORD PTR [edi+36], eax
	mov eax, ebx
	xor eax, esi
	xor edx, -1
	and edx, DWORD PTR [edi+8]
	xor edx, eax
	xor esi, -1
	and esi, DWORD PTR [edi+16]
	mov DWORD PTR [edi+16], edx
	mov edx, DWORD PTR [edi]
	xor edx, esi
	or ebx, edx
	xor ebx, edx
	mov DWORD PTR [edi], edx
	mov edx, DWORD PTR [edi+12]
	xor edx, ecx
	xor ebx, edx
	mov DWORD PTR [edi+12], ecx
	mov ecx, DWORD PTR [edi+8]
	xor ecx, -1
	and ecx, DWORD PTR [edi+28]
	xor ecx, ebx
	xor esi, DWORD PTR [edi+20]
	or edx, esi
	mov esi, DWORD PTR [edi+28]
	xor esi, eax
	mov DWORD PTR [edi+28], ecx
	mov ecx, DWORD PTR [edi+36]
	or ecx, esi
	mov DWORD PTR [edi+36], esi
	mov esi, edx
	xor esi, ecx
	xor eax, DWORD PTR [edi+32]
	xor ebx, eax
	and ecx, ebx
	and edx, DWORD PTR [edi+4]
	xor ecx, edx
	mov edx, ecx
	or edx, DWORD PTR [edi+8]
	xor edx, esi
	or ecx, DWORD PTR [edi]
	xor ecx, DWORD PTR [edi]
	mov esi, DWORD PTR [edi+12]
	or esi, DWORD PTR [edi+36]
	xor ecx, esi
	mov esi, DWORD PTR [edi+24]
	or esi, DWORD PTR [edi+8]
	xor esi, ecx
	mov eax, esi
	mov ebx, edx
	mov ecx, DWORD PTR [edi+16]
	mov edx, DWORD PTR [edi+28]
	xor eax, DWORD PTR [edi+260]
	mov DWORD PTR [edi+260], eax
	xor ebx, DWORD PTR [edi+276]
	mov DWORD PTR [edi+276], ebx
	xor ecx, DWORD PTR [edi+188]
	mov DWORD PTR [edi+188], ecx
	xor edx, DWORD PTR [edi+172]
	mov DWORD PTR [edi+172], edx
	mov eax, DWORD PTR [edi+316]
	shr eax, 31
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+176]
	mov DWORD PTR [edi], ecx
	mov eax, DWORD PTR [edi+316]
	add eax, eax
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+208]
	mov DWORD PTR [edi+4], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 1
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+240]
	mov DWORD PTR [edi+8], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 2
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+272]
	mov DWORD PTR [edi+12], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 3
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+304]
	mov DWORD PTR [edi+16], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 4
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+88]
	mov DWORD PTR [edi+20], ecx
	mov eax, DWORD PTR [edi+16]
	xor eax, -1
	and eax, DWORD PTR [edi+20]
	mov ebx, DWORD PTR [edi+12]
	xor ebx, DWORD PTR [edi]
	mov ecx, eax
	or ecx, ebx
	mov edx, DWORD PTR [edi+8]
	xor edx, DWORD PTR [edi]
	mov esi, DWORD PTR [edi+20]
	xor esi, -1
	and esi, edx
	mov DWORD PTR [edi+24], eax
	mov eax, ecx
	xor eax, esi
	mov DWORD PTR [edi+28], esi
	mov esi, DWORD PTR [edi+16]
	xor esi, ebx
	mov DWORD PTR [edi+32], edx
	mov edx, DWORD PTR [edi]
	xor edx, -1
	and edx, esi
	xor ecx, edx
	mov edx, ecx
	xor edx, -1
	and edx, eax
	mov DWORD PTR [edi+36], edx
	mov edx, DWORD PTR [edi]
	and edx, eax
	or edx, DWORD PTR [edi+8]
	and edx, DWORD PTR [edi+20]
	xor edx, esi
	mov DWORD PTR [edi+40], esi
	mov esi, DWORD PTR [edi+4]
	xor esi, -1
	and esi, eax
	xor esi, edx
	and ebx, DWORD PTR [edi+32]
	mov DWORD PTR [edi+32], esi
	mov esi, DWORD PTR [edi+20]
	xor esi, DWORD PTR [edi+8]
	mov DWORD PTR [edi+44], eax
	mov eax, ecx
	xor eax, esi
	or eax, DWORD PTR [edi+12]
	xor ebx, -1
	and ebx, eax
	or esi, DWORD PTR [edi+28]
	mov eax, esi
	xor eax, -1
	and eax, edx
	mov DWORD PTR [edi+28], edx
	mov edx, DWORD PTR [edi+8]
	and edx, DWORD PTR [edi]
	mov DWORD PTR [edi], esi
	mov esi, DWORD PTR [edi+16]
	xor esi, -1
	and esi, edx
	xor eax, esi
	and ecx, eax
	or edx, DWORD PTR [edi+40]
	xor ecx, -1
	and ecx, edx
	xor ecx, DWORD PTR [edi+20]
	and ebx, DWORD PTR [edi+4]
	xor ebx, ecx
	mov edx, DWORD PTR [edi+44]
	xor edx, -1
	mov esi, DWORD PTR [edi+16]
	or esi, edx
	or esi, DWORD PTR [edi+12]
	xor esi, DWORD PTR [edi+40]
	mov DWORD PTR [edi+40], ebx
	mov ebx, DWORD PTR [edi]
	xor ebx, esi
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [edi+36]
	xor eax, -1
	and eax, DWORD PTR [edi+4]
	xor eax, ebx
	and edx, DWORD PTR [edi+8]
	xor edx, DWORD PTR [edi+28]
	or esi, edx
	xor ecx, DWORD PTR [edi+24]
	xor esi, ecx
	mov ecx, DWORD PTR [edi]
	or ecx, DWORD PTR [edi+4]
	xor ecx, esi
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [edi+32]
	mov ebx, ecx
	mov ecx, DWORD PTR [edi+40]
	mov edx, DWORD PTR [edi+4]
	xor eax, DWORD PTR [edi+148]
	mov DWORD PTR [edi+148], eax
	xor ebx, DWORD PTR [edi+124]
	mov DWORD PTR [edi+124], ebx
	xor ecx, DWORD PTR [edi+76]
	mov DWORD PTR [edi+76], ecx
	xor edx, DWORD PTR [edi+68]
	mov DWORD PTR [edi+68], edx
	mov eax, DWORD PTR [edi+316]
	shr eax, 25
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+296]
	mov DWORD PTR [edi], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 26
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+80]
	mov DWORD PTR [edi+4], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 27
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+112]
	mov DWORD PTR [edi+8], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 28
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+144]
	mov DWORD PTR [edi+12], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 29
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+176]
	mov DWORD PTR [edi+16], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 30
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+208]
	mov DWORD PTR [edi+20], ecx
	mov eax, DWORD PTR [edi+20]
	xor eax, DWORD PTR [edi+12]
	mov ebx, DWORD PTR [edi+12]
	xor ebx, DWORD PTR [edi+4]
	mov ecx, DWORD PTR [edi+16]
	or ecx, DWORD PTR [edi+8]
	xor ecx, DWORD PTR [edi+4]
	xor ecx, -1
	and ecx, ebx
	mov edx, DWORD PTR [edi+16]
	xor edx, -1
	and edx, ebx
	mov esi, DWORD PTR [edi+8]
	xor esi, edx
	mov DWORD PTR [edi+12], edx
	mov edx, eax
	or edx, esi
	or edx, ecx
	xor edx, ecx
	mov DWORD PTR [edi+20], ecx
	mov ecx, DWORD PTR [edi+16]
	xor ecx, edx
	and esi, ecx
	or ebx, esi
	xor ebx, esi
	xor eax, ecx
	xor ebx, -1
	and ebx, eax
	xor ebx, DWORD PTR [edi+20]
	mov DWORD PTR [edi+20], ecx
	mov ecx, DWORD PTR [edi+16]
	xor ecx, DWORD PTR [edi+8]
	mov DWORD PTR [edi+8], esi
	mov esi, DWORD PTR [edi+4]
	or esi, DWORD PTR [edi+12]
	xor eax, esi
	mov esi, ecx
	xor esi, -1
	and esi, eax
	xor edx, esi
	mov esi, ebx
	xor esi, -1
	and esi, DWORD PTR [edi]
	xor esi, edx
	xor edx, -1
	mov DWORD PTR [edi+12], esi
	mov esi, DWORD PTR [edi]
	xor esi, -1
	and esi, ebx
	xor esi, edx
	xor ebx, edx
	xor ecx, -1
	and ecx, ebx
	or ecx, DWORD PTR [edi+8]
	xor eax, ecx
	mov ecx, DWORD PTR [edi+20]
	or ecx, DWORD PTR [edi]
	xor ecx, eax
	mov ebx, DWORD PTR [edi]
	and ebx, DWORD PTR [edi+20]
	xor ebx, eax
	mov eax, ebx
	mov ebx, ecx
	mov ecx, esi
	mov edx, DWORD PTR [edi+12]
	xor eax, DWORD PTR [edi+308]
	mov DWORD PTR [edi+308], eax
	xor ebx, DWORD PTR [edi+268]
	mov DWORD PTR [edi+268], ebx
	xor ecx, DWORD PTR [edi+196]
	mov DWORD PTR [edi+196], ecx
	xor edx, DWORD PTR [edi+252]
	mov DWORD PTR [edi+252], edx
	mov eax, DWORD PTR [edi+316]
	shr eax, 19
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+168]
	mov DWORD PTR [edi], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 20
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+200]
	mov DWORD PTR [edi+4], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 21
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+232]
	mov DWORD PTR [edi+8], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 22
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+264]
	mov DWORD PTR [edi+12], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 23
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+296]
	mov DWORD PTR [edi+16], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 24
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+80]
	mov DWORD PTR [edi+20], ecx
	mov eax, DWORD PTR [edi+20]
	or eax, DWORD PTR [edi+12]
	mov ebx, DWORD PTR [edi]
	xor ebx, -1
	and ebx, eax
	mov ecx, DWORD PTR [edi+20]
	xor ecx, ebx
	mov edx, DWORD PTR [edi+12]
	xor edx, ecx
	mov esi, DWORD PTR [edi+8]
	or esi, edx
	or ebx, DWORD PTR [edi+8]
	xor ebx, DWORD PTR [edi+8]
	xor ebx, DWORD PTR [edi+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [edi+4]
	and eax, ebx
	or edx, DWORD PTR [edi+20]
	xor eax, edx
	xor eax, DWORD PTR [edi+8]
	mov DWORD PTR [edi+24], esi
	mov esi, DWORD PTR [edi]
	xor esi, eax
	mov DWORD PTR [edi], eax
	mov eax, ecx
	or eax, esi
	mov DWORD PTR [edi+28], esi
	mov esi, DWORD PTR [edi+4]
	and esi, eax
	mov DWORD PTR [edi+32], ebx
	mov ebx, ecx
	xor ebx, esi
	mov DWORD PTR [edi+36], ecx
	mov ecx, DWORD PTR [edi+8]
	and ecx, edx
	xor ebx, ecx
	or eax, DWORD PTR [edi+20]
	xor eax, DWORD PTR [edi+20]
	mov ecx, DWORD PTR [edi+32]
	xor ecx, eax
	mov DWORD PTR [edi+40], edx
	mov edx, DWORD PTR [edi+4]
	xor edx, DWORD PTR [edi+24]
	xor ecx, -1
	and ecx, edx
	xor ecx, -1
	or ecx, DWORD PTR [edi+16]
	xor ecx, DWORD PTR [edi+16]
	xor ecx, DWORD PTR [edi]
	mov DWORD PTR [edi], ecx
	mov ecx, esi
	xor ecx, -1
	and ecx, DWORD PTR [edi+32]
	xor eax, edx
	or eax, ebx
	xor ecx, -1
	and ecx, eax
	mov eax, ecx
	xor eax, -1
	and eax, DWORD PTR [edi+24]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [edi+28]
	and eax, ecx
	xor edx, eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+40]
	or eax, edx
	xor esi, eax
	and esi, DWORD PTR [edi+16]
	xor esi, ebx
	mov ebx, DWORD PTR [edi+20]
	xor ebx, DWORD PTR [edi+12]
	xor ecx, ebx
	mov ebx, DWORD PTR [edi+8]
	and ebx, edx
	xor ecx, ebx
	mov ebx, DWORD PTR [edi+4]
	or ebx, DWORD PTR [edi+16]
	xor ebx, ecx
	mov eax, DWORD PTR [edi+24]
	xor eax, DWORD PTR [edi+32]
	xor ecx, -1
	and ecx, eax
	xor edx, DWORD PTR [edi+36]
	xor ecx, edx
	mov edx, DWORD PTR [edi+24]
	and edx, DWORD PTR [edi+16]
	xor edx, ecx
	mov eax, esi
	mov DWORD PTR [edi+16], ebx
	mov ebx, DWORD PTR [edi]
	mov ecx, edx
	mov edx, DWORD PTR [edi+16]
	xor eax, DWORD PTR [edi+244]
	mov DWORD PTR [edi+244], eax
	xor ebx, DWORD PTR [edi+284]
	mov DWORD PTR [edi+284], ebx
	xor ecx, DWORD PTR [edi+140]
	mov DWORD PTR [edi+140], ecx
	xor edx, DWORD PTR [edi+84]
	mov DWORD PTR [edi+84], edx
	mov eax, DWORD PTR [edi+316]
	shr eax, 13
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+288]
	mov DWORD PTR [edi], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 14
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+72]
	mov DWORD PTR [edi+4], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 15
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+104]
	mov DWORD PTR [edi+8], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 16
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+136]
	mov DWORD PTR [edi+12], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 17
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+168]
	mov DWORD PTR [edi+16], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 18
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+200]
	mov DWORD PTR [edi+20], ecx
	mov eax, DWORD PTR [edi+16]
	xor eax, DWORD PTR [edi+4]
	mov ebx, DWORD PTR [edi+16]
	or ebx, DWORD PTR [edi]
	and ebx, DWORD PTR [edi+20]
	xor eax, ebx
	mov ecx, DWORD PTR [edi]
	xor ecx, eax
	mov edx, ecx
	xor edx, -1
	and edx, DWORD PTR [edi+4]
	and ecx, DWORD PTR [edi+20]
	mov esi, DWORD PTR [edi+16]
	xor esi, ecx
	mov DWORD PTR [edi+24], ecx
	mov ecx, DWORD PTR [edi+20]
	xor ecx, DWORD PTR [edi+12]
	mov DWORD PTR [edi+28], ebx
	mov ebx, esi
	or ebx, ecx
	mov DWORD PTR [edi+32], ecx
	mov ecx, eax
	xor ecx, ebx
	mov DWORD PTR [edi+36], eax
	mov eax, DWORD PTR [edi+12]
	and eax, ecx
	mov DWORD PTR [edi+40], ebx
	mov ebx, DWORD PTR [edi]
	xor ebx, -1
	and ebx, eax
	or esi, edx
	mov DWORD PTR [edi+44], edx
	mov edx, ebx
	xor edx, esi
	mov DWORD PTR [edi+48], ebx
	mov ebx, edx
	and ebx, DWORD PTR [edi+8]
	xor ebx, ecx
	mov DWORD PTR [edi+52], ebx
	mov ebx, DWORD PTR [edi+16]
	xor ebx, DWORD PTR [edi+40]
	mov DWORD PTR [edi+40], esi
	mov esi, ebx
	xor esi, -1
	and esi, DWORD PTR [edi]
	xor esi, DWORD PTR [edi+12]
	mov DWORD PTR [edi+12], ebx
	mov ebx, eax
	xor ebx, -1
	and ebx, DWORD PTR [edi+4]
	or ebx, esi
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+16]
	or eax, DWORD PTR [edi+32]
	xor edx, eax
	mov DWORD PTR [edi+32], eax
	mov eax, DWORD PTR [edi+28]
	or eax, ebx
	xor edx, eax
	or ecx, DWORD PTR [edi+20]
	and ecx, DWORD PTR [edi+40]
	xor ecx, esi
	mov eax, DWORD PTR [edi+48]
	xor eax, -1
	and eax, ecx
	mov DWORD PTR [edi+48], ebx
	mov ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+8]
	xor ebx, eax
	xor ecx, DWORD PTR [edi+36]
	xor ecx, -1
	and ecx, DWORD PTR [edi+4]
	mov eax, DWORD PTR [edi+32]
	xor eax, -1
	xor eax, DWORD PTR [edi+12]
	xor ecx, eax
	or ecx, DWORD PTR [edi+8]
	xor ecx, DWORD PTR [edi+8]
	xor ecx, edx
	mov edx, DWORD PTR [edi]
	xor edx, DWORD PTR [edi+24]
	xor esi, DWORD PTR [edi+20]
	and edx, esi
	xor eax, DWORD PTR [edi+56]
	xor edx, eax
	mov eax, DWORD PTR [edi+8]
	xor eax, -1
	and eax, DWORD PTR [edi+48]
	xor eax, edx
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [edi+52]
	mov edx, DWORD PTR [edi+8]
	xor eax, DWORD PTR [edi+228]
	mov DWORD PTR [edi+228], eax
	xor ebx, DWORD PTR [edi+236]
	mov DWORD PTR [edi+236], ebx
	xor ecx, DWORD PTR [edi+156]
	mov DWORD PTR [edi+156], ecx
	xor edx, DWORD PTR [edi+212]
	mov DWORD PTR [edi+212], edx
	mov eax, DWORD PTR [edi+316]
	shr eax, 7
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+160]
	mov DWORD PTR [edi], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 8
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+192]
	mov DWORD PTR [edi+4], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 9
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+224]
	mov DWORD PTR [edi+8], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 10
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+256]
	mov DWORD PTR [edi+12], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 11
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+288]
	mov DWORD PTR [edi+16], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 12
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+72]
	mov DWORD PTR [edi+20], ecx
	mov eax, DWORD PTR [edi+8]
	xor eax, DWORD PTR [edi+4]
	mov ebx, DWORD PTR [edi+12]
	xor ebx, eax
	mov ecx, DWORD PTR [edi]
	and ecx, ebx
	mov edx, DWORD PTR [edi+8]
	and edx, eax
	mov esi, DWORD PTR [edi+16]
	xor esi, edx
	mov DWORD PTR [edi+24], ebx
	mov ebx, ecx
	and ebx, esi
	mov DWORD PTR [edi+28], ecx
	mov ecx, DWORD PTR [edi]
	and ecx, edx
	mov DWORD PTR [edi+32], edx
	mov edx, DWORD PTR [edi+12]
	xor edx, ecx
	mov DWORD PTR [edi+36], ecx
	mov ecx, esi
	or ecx, edx
	xor eax, DWORD PTR [edi]
	mov DWORD PTR [edi+40], edx
	mov edx, ecx
	xor edx, eax
	mov DWORD PTR [edi+44], ecx
	mov ecx, ebx
	xor ecx, -1
	and ecx, DWORD PTR [edi+20]
	xor ecx, edx
	mov edx, DWORD PTR [edi+24]
	xor edx, -1
	and edx, DWORD PTR [edi+4]
	mov DWORD PTR [edi+24], ecx
	mov ecx, esi
	or ecx, edx
	mov DWORD PTR [edi+48], ebx
	mov ebx, DWORD PTR [edi+28]
	xor ebx, DWORD PTR [edi+40]
	xor ecx, ebx
	xor eax, DWORD PTR [edi+28]
	mov DWORD PTR [edi+28], ecx
	mov ecx, eax
	xor ecx, -1
	and ecx, DWORD PTR [edi+8]
	mov DWORD PTR [edi+8], edx
	mov edx, ecx
	xor edx, -1
	and edx, esi
	xor ebx, DWORD PTR [edi+4]
	xor edx, ebx
	or eax, DWORD PTR [edi+36]
	xor eax, DWORD PTR [edi+36]
	or ecx, eax
	mov ebx, DWORD PTR [edi+16]
	xor ebx, DWORD PTR [edi+44]
	and ebx, edx
	xor ebx, ecx
	mov DWORD PTR [edi+44], ecx
	mov ecx, ebx
	and ecx, DWORD PTR [edi+20]
	xor ecx, edx
	or esi, DWORD PTR [edi+12]
	xor esi, DWORD PTR [edi+12]
	or eax, esi
	or edx, DWORD PTR [edi+32]
	and eax, edx
	xor ebx, eax
	mov edx, DWORD PTR [edi+8]
	xor edx, DWORD PTR [edi+44]
	and edx, DWORD PTR [edi]
	or edx, DWORD PTR [edi+48]
	xor eax, edx
	mov esi, DWORD PTR [edi+20]
	xor esi, -1
	and esi, eax
	xor esi, DWORD PTR [edi+28]
	and edx, DWORD PTR [edi+16]
	mov DWORD PTR [edi+16], esi
	mov esi, DWORD PTR [edi+28]
	xor esi, -1
	xor edx, esi
	xor eax, edx
	or ebx, DWORD PTR [edi+20]
	xor ebx, eax
	mov eax, DWORD PTR [edi+24]
	mov DWORD PTR [edi+20], ebx
	mov ebx, ecx
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+16]
	xor eax, DWORD PTR [edi+116]
	mov DWORD PTR [edi+116], eax
	xor ebx, DWORD PTR [edi+132]
	mov DWORD PTR [edi+132], ebx
	xor ecx, DWORD PTR [edi+204]
	mov DWORD PTR [edi+204], ecx
	xor edx, DWORD PTR [edi+60]
	mov DWORD PTR [edi+60], edx
	mov eax, DWORD PTR [edi+316]
	shr eax, 1
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+312]
	mov DWORD PTR [edi], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 2
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+64]
	mov DWORD PTR [edi+4], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 3
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+96]
	mov DWORD PTR [edi+8], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 4
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+128]
	mov DWORD PTR [edi+12], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 5
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+160]
	mov DWORD PTR [edi+16], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 6
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+192]
	mov DWORD PTR [edi+20], ecx
	mov eax, DWORD PTR [edi+16]
	xor eax, -1
	and eax, DWORD PTR [edi+12]
	mov ebx, DWORD PTR [edi+12]
	xor ebx, -1
	and ebx, DWORD PTR [edi+4]
	xor ebx, DWORD PTR [edi+8]
	mov ecx, DWORD PTR [edi+20]
	and ecx, ebx
	mov edx, eax
	xor edx, -1
	and edx, ecx
	mov esi, ebx
	xor esi, -1
	and esi, DWORD PTR [edi+16]
	mov DWORD PTR [edi+24], edx
	mov edx, DWORD PTR [edi+20]
	or edx, esi
	mov DWORD PTR [edi+28], esi
	mov esi, DWORD PTR [edi+12]
	xor esi, -1
	and esi, DWORD PTR [edi+16]
	xor esi, DWORD PTR [edi+4]
	mov DWORD PTR [edi+32], eax
	mov eax, edx
	and eax, esi
	or ecx, eax
	xor ebx, -1
	xor eax, ebx
	xor edx, -1
	and edx, DWORD PTR [edi+12]
	xor eax, edx
	mov edx, DWORD PTR [edi+32]
	xor edx, eax
	mov ebx, DWORD PTR [edi+24]
	or ebx, DWORD PTR [edi]
	xor ebx, edx
	xor edx, DWORD PTR [edi+20]
	mov DWORD PTR [edi+32], ebx
	mov ebx, DWORD PTR [edi+4]
	and ebx, edx
	xor eax, DWORD PTR [edi+16]
	xor ebx, eax
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [edi+28]
	xor eax, ebx
	xor ebx, ecx
	or ebx, DWORD PTR [edi+16]
	xor edx, DWORD PTR [edi+4]
	xor ebx, edx
	and ecx, DWORD PTR [edi]
	xor ecx, ebx
	xor esi, eax
	mov edx, DWORD PTR [edi+8]
	or edx, DWORD PTR [edi+12]
	xor edx, esi
	mov DWORD PTR [edi+12], ecx
	mov ecx, DWORD PTR [edi+20]
	xor ecx, edx
	and ecx, DWORD PTR [edi]
	xor ecx, eax
	or esi, DWORD PTR [edi+8]
	xor esi, DWORD PTR [edi+8]
	and ebx, esi
	xor edx, DWORD PTR [edi+24]
	xor ebx, edx
	or ebx, DWORD PTR [edi]
	xor ebx, eax
	mov eax, ecx
	mov DWORD PTR [edi], ebx
	mov ebx, DWORD PTR [edi+12]
	mov ecx, DWORD PTR [edi+32]
	mov edx, DWORD PTR [edi]
	xor eax, DWORD PTR [edi+164]
	mov DWORD PTR [edi+164], eax
	xor ebx, DWORD PTR [edi+108]
	mov DWORD PTR [edi+108], ebx
	xor ecx, DWORD PTR [edi+220]
	mov DWORD PTR [edi+220], ecx
	xor edx, DWORD PTR [edi+180]
	mov DWORD PTR [edi+180], edx
	mov eax, DWORD PTR [edi+324]
	mov ecx, DWORD PTR [eax]
	mov DWORD PTR [edi+316], ecx
	mov ecx, DWORD PTR [eax+4]
	mov DWORD PTR [edi+320], ecx
	add eax, DWORD PTR [edi+348]
	mov DWORD PTR [edi+324], eax
	mov eax, DWORD PTR [edi+320]
	shr eax, 11
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+180]
	mov DWORD PTR [edi], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 12
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+212]
	mov DWORD PTR [edi+4], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 13
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+244]
	mov DWORD PTR [edi+8], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 14
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+276]
	mov DWORD PTR [edi+12], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 15
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+308]
	mov DWORD PTR [edi+16], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 16
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+60]
	mov DWORD PTR [edi+20], ecx
	mov eax, DWORD PTR [edi+4]
	xor eax, -1
	and eax, DWORD PTR [edi+20]
	mov ebx, DWORD PTR [edi+8]
	xor ebx, eax
	mov ecx, DWORD PTR [edi+12]
	or ecx, DWORD PTR [edi]
	mov edx, DWORD PTR [edi+20]
	xor edx, DWORD PTR [edi+12]
	mov esi, ecx
	and esi, edx
	mov DWORD PTR [edi+24], ecx
	mov ecx, DWORD PTR [edi+8]
	xor ecx, esi
	mov DWORD PTR [edi+28], eax
	mov eax, ebx
	xor eax, -1
	and eax, ecx
	mov DWORD PTR [edi+32], edx
	mov edx, DWORD PTR [edi+4]
	xor edx, DWORD PTR [edi]
	mov DWORD PTR [edi+36], ecx
	mov ecx, DWORD PTR [edi+12]
	xor ecx, edx
	xor ecx, -1
	and ecx, ebx
	or esi, DWORD PTR [edi]
	xor ecx, esi
	mov esi, eax
	xor esi, -1
	and esi, ecx
	mov DWORD PTR [edi+40], esi
	mov esi, DWORD PTR [edi+20]
	or esi, DWORD PTR [edi]
	mov DWORD PTR [edi], eax
	mov eax, ecx
	or eax, esi
	mov DWORD PTR [edi+44], ecx
	mov ecx, DWORD PTR [edi+36]
	xor ecx, -1
	and ecx, DWORD PTR [edi+4]
	mov DWORD PTR [edi+36], ebx
	mov ebx, eax
	xor ebx, ecx
	xor esi, -1
	and esi, DWORD PTR [edi+8]
	xor esi, ecx
	mov DWORD PTR [edi+8], ecx
	mov ecx, DWORD PTR [edi+32]
	xor ecx, -1
	and ecx, edx
	or esi, ecx
	mov ecx, DWORD PTR [edi+28]
	xor ecx, -1
	and ecx, DWORD PTR [edi+12]
	mov DWORD PTR [edi+28], esi
	mov esi, DWORD PTR [edi+36]
	xor esi, eax
	xor ecx, -1
	and ecx, esi
	mov esi, ecx
	xor esi, -1
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [edi+24]
	and eax, DWORD PTR [edi+44]
	xor esi, eax
	or ebx, DWORD PTR [edi+16]
	xor ebx, DWORD PTR [edi+16]
	xor ebx, esi
	xor ecx, edx
	or ecx, DWORD PTR [edi+8]
	xor ecx, DWORD PTR [edi+24]
	xor ecx, DWORD PTR [edi+20]
	xor esi, ecx
	mov eax, DWORD PTR [edi]
	or eax, DWORD PTR [edi+16]
	xor eax, esi
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [edi+24]
	xor eax, DWORD PTR [edi+12]
	or eax, DWORD PTR [edi+28]
	xor eax, ecx
	or edx, esi
	xor edx, eax
	mov esi, DWORD PTR [edi+40]
	or esi, DWORD PTR [edi+16]
	xor esi, edx
	mov edx, DWORD PTR [edi+4]
	or edx, DWORD PTR [edi+36]
	xor eax, -1
	and eax, edx
	and ecx, DWORD PTR [edi+40]
	xor eax, ecx
	or eax, DWORD PTR [edi+16]
	xor eax, DWORD PTR [edi+28]
	mov ecx, esi
	mov edx, DWORD PTR [edi]
	xor eax, DWORD PTR [edi+96]
	mov DWORD PTR [edi+96], eax
	xor ebx, DWORD PTR [edi+104]
	mov DWORD PTR [edi+104], ebx
	xor ecx, DWORD PTR [edi+296]
	mov DWORD PTR [edi+296], ecx
	xor edx, DWORD PTR [edi+304]
	mov DWORD PTR [edi+304], edx
	mov eax, DWORD PTR [edi+320]
	shr eax, 5
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+300]
	mov DWORD PTR [edi], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 6
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+84]
	mov DWORD PTR [edi+4], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 7
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+116]
	mov DWORD PTR [edi+8], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 8
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+148]
	mov DWORD PTR [edi+12], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 9
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+180]
	mov DWORD PTR [edi+16], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 10
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+212]
	mov DWORD PTR [edi+20], ecx
	mov eax, DWORD PTR [edi+16]
	xor eax, DWORD PTR [edi+4]
	mov ebx, DWORD PTR [edi]
	xor ebx, -1
	and ebx, DWORD PTR [edi+20]
	xor ebx, -1
	and ebx, DWORD PTR [edi+4]
	mov ecx, DWORD PTR [edi+16]
	or ecx, ebx
	mov edx, DWORD PTR [edi]
	xor edx, -1
	and edx, eax
	mov esi, DWORD PTR [edi+20]
	and esi, eax
	xor esi, DWORD PTR [edi+4]
	mov DWORD PTR [edi+4], eax
	mov eax, edx
	xor eax, -1
	and eax, esi
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [edi+12]
	and eax, DWORD PTR [edi]
	xor ebx, edx
	and ebx, ecx
	mov edx, eax
	xor edx, -1
	and edx, ebx
	mov DWORD PTR [edi+28], ecx
	mov ecx, DWORD PTR [edi+12]
	and ecx, ebx
	mov DWORD PTR [edi+32], ebx
	mov ebx, DWORD PTR [edi+20]
	xor ebx, -1
	xor ebx, ecx
	mov DWORD PTR [edi+20], ecx
	mov ecx, DWORD PTR [edi]
	xor ecx, DWORD PTR [edi+4]
	mov DWORD PTR [edi], esi
	mov esi, eax
	xor esi, -1
	and esi, ecx
	mov DWORD PTR [edi+36], eax
	mov eax, ebx
	xor eax, esi
	xor edx, -1
	and edx, DWORD PTR [edi+8]
	xor edx, eax
	xor esi, -1
	and esi, DWORD PTR [edi+16]
	mov DWORD PTR [edi+16], edx
	mov edx, DWORD PTR [edi]
	xor edx, esi
	or ebx, edx
	xor ebx, edx
	mov DWORD PTR [edi], edx
	mov edx, DWORD PTR [edi+12]
	xor edx, ecx
	xor ebx, edx
	mov DWORD PTR [edi+12], ecx
	mov ecx, DWORD PTR [edi+8]
	xor ecx, -1
	and ecx, DWORD PTR [edi+28]
	xor ecx, ebx
	xor esi, DWORD PTR [edi+20]
	or edx, esi
	mov esi, DWORD PTR [edi+28]
	xor esi, eax
	mov DWORD PTR [edi+28], ecx
	mov ecx, DWORD PTR [edi+36]
	or ecx, esi
	mov DWORD PTR [edi+36], esi
	mov esi, edx
	xor esi, ecx
	xor eax, DWORD PTR [edi+32]
	xor ebx, eax
	and ecx, ebx
	and edx, DWORD PTR [edi+4]
	xor ecx, edx
	mov edx, ecx
	or edx, DWORD PTR [edi+8]
	xor edx, esi
	or ecx, DWORD PTR [edi]
	xor ecx, DWORD PTR [edi]
	mov esi, DWORD PTR [edi+12]
	or esi, DWORD PTR [edi+36]
	xor ecx, esi
	mov esi, DWORD PTR [edi+24]
	or esi, DWORD PTR [edi+8]
	xor esi, ecx
	mov eax, esi
	mov ebx, edx
	mov ecx, DWORD PTR [edi+16]
	mov edx, DWORD PTR [edi+28]
	xor eax, DWORD PTR [edi+264]
	mov DWORD PTR [edi+264], eax
	xor ebx, DWORD PTR [edi+280]
	mov DWORD PTR [edi+280], ebx
	xor ecx, DWORD PTR [edi+192]
	mov DWORD PTR [edi+192], ecx
	xor edx, DWORD PTR [edi+176]
	mov DWORD PTR [edi+176], edx
	mov eax, DWORD PTR [edi+316]
	shr eax, 31
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+172]
	mov DWORD PTR [edi], ecx
	mov eax, DWORD PTR [edi+316]
	add eax, eax
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+204]
	mov DWORD PTR [edi+4], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 1
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+236]
	mov DWORD PTR [edi+8], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 2
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+268]
	mov DWORD PTR [edi+12], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 3
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+300]
	mov DWORD PTR [edi+16], ecx
	mov eax, DWORD PTR [edi+320]
	shr eax, 4
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+84]
	mov DWORD PTR [edi+20], ecx
	mov eax, DWORD PTR [edi+16]
	xor eax, -1
	and eax, DWORD PTR [edi+20]
	mov ebx, DWORD PTR [edi+12]
	xor ebx, DWORD PTR [edi]
	mov ecx, eax
	or ecx, ebx
	mov edx, DWORD PTR [edi+8]
	xor edx, DWORD PTR [edi]
	mov esi, DWORD PTR [edi+20]
	xor esi, -1
	and esi, edx
	mov DWORD PTR [edi+24], eax
	mov eax, ecx
	xor eax, esi
	mov DWORD PTR [edi+28], esi
	mov esi, DWORD PTR [edi+16]
	xor esi, ebx
	mov DWORD PTR [edi+32], edx
	mov edx, DWORD PTR [edi]
	xor edx, -1
	and edx, esi
	xor ecx, edx
	mov edx, ecx
	xor edx, -1
	and edx, eax
	mov DWORD PTR [edi+36], edx
	mov edx, DWORD PTR [edi]
	and edx, eax
	or edx, DWORD PTR [edi+8]
	and edx, DWORD PTR [edi+20]
	xor edx, esi
	mov DWORD PTR [edi+40], esi
	mov esi, DWORD PTR [edi+4]
	xor esi, -1
	and esi, eax
	xor esi, edx
	and ebx, DWORD PTR [edi+32]
	mov DWORD PTR [edi+32], esi
	mov esi, DWORD PTR [edi+20]
	xor esi, DWORD PTR [edi+8]
	mov DWORD PTR [edi+44], eax
	mov eax, ecx
	xor eax, esi
	or eax, DWORD PTR [edi+12]
	xor ebx, -1
	and ebx, eax
	or esi, DWORD PTR [edi+28]
	mov eax, esi
	xor eax, -1
	and eax, edx
	mov DWORD PTR [edi+28], edx
	mov edx, DWORD PTR [edi+8]
	and edx, DWORD PTR [edi]
	mov DWORD PTR [edi], esi
	mov esi, DWORD PTR [edi+16]
	xor esi, -1
	and esi, edx
	xor eax, esi
	and ecx, eax
	or edx, DWORD PTR [edi+40]
	xor ecx, -1
	and ecx, edx
	xor ecx, DWORD PTR [edi+20]
	and ebx, DWORD PTR [edi+4]
	xor ebx, ecx
	mov edx, DWORD PTR [edi+44]
	xor edx, -1
	mov esi, DWORD PTR [edi+16]
	or esi, edx
	or esi, DWORD PTR [edi+12]
	xor esi, DWORD PTR [edi+40]
	mov DWORD PTR [edi+40], ebx
	mov ebx, DWORD PTR [edi]
	xor ebx, esi
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [edi+36]
	xor eax, -1
	and eax, DWORD PTR [edi+4]
	xor eax, ebx
	and edx, DWORD PTR [edi+8]
	xor edx, DWORD PTR [edi+28]
	or esi, edx
	xor ecx, DWORD PTR [edi+24]
	xor esi, ecx
	mov ecx, DWORD PTR [edi]
	or ecx, DWORD PTR [edi+4]
	xor ecx, esi
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [edi+32]
	mov ebx, ecx
	mov ecx, DWORD PTR [edi+40]
	mov edx, DWORD PTR [edi+4]
	xor eax, DWORD PTR [edi+152]
	mov DWORD PTR [edi+152], eax
	xor ebx, DWORD PTR [edi+128]
	mov DWORD PTR [edi+128], ebx
	xor ecx, DWORD PTR [edi+80]
	mov DWORD PTR [edi+80], ecx
	xor edx, DWORD PTR [edi+72]
	mov DWORD PTR [edi+72], edx
	mov eax, DWORD PTR [edi+316]
	shr eax, 25
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+292]
	mov DWORD PTR [edi], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 26
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+76]
	mov DWORD PTR [edi+4], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 27
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+108]
	mov DWORD PTR [edi+8], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 28
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+140]
	mov DWORD PTR [edi+12], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 29
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+172]
	mov DWORD PTR [edi+16], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 30
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+204]
	mov DWORD PTR [edi+20], ecx
	mov eax, DWORD PTR [edi+20]
	xor eax, DWORD PTR [edi+12]
	mov ebx, DWORD PTR [edi+12]
	xor ebx, DWORD PTR [edi+4]
	mov ecx, DWORD PTR [edi+16]
	or ecx, DWORD PTR [edi+8]
	xor ecx, DWORD PTR [edi+4]
	xor ecx, -1
	and ecx, ebx
	mov edx, DWORD PTR [edi+16]
	xor edx, -1
	and edx, ebx
	mov esi, DWORD PTR [edi+8]
	xor esi, edx
	mov DWORD PTR [edi+12], edx
	mov edx, eax
	or edx, esi
	or edx, ecx
	xor edx, ecx
	mov DWORD PTR [edi+20], ecx
	mov ecx, DWORD PTR [edi+16]
	xor ecx, edx
	and esi, ecx
	or ebx, esi
	xor ebx, esi
	xor eax, ecx
	xor ebx, -1
	and ebx, eax
	xor ebx, DWORD PTR [edi+20]
	mov DWORD PTR [edi+20], ecx
	mov ecx, DWORD PTR [edi+16]
	xor ecx, DWORD PTR [edi+8]
	mov DWORD PTR [edi+8], esi
	mov esi, DWORD PTR [edi+4]
	or esi, DWORD PTR [edi+12]
	xor eax, esi
	mov esi, ecx
	xor esi, -1
	and esi, eax
	xor edx, esi
	mov esi, ebx
	xor esi, -1
	and esi, DWORD PTR [edi]
	xor esi, edx
	xor edx, -1
	mov DWORD PTR [edi+12], esi
	mov esi, DWORD PTR [edi]
	xor esi, -1
	and esi, ebx
	xor esi, edx
	xor ebx, edx
	xor ecx, -1
	and ecx, ebx
	or ecx, DWORD PTR [edi+8]
	xor eax, ecx
	mov ecx, DWORD PTR [edi+20]
	or ecx, DWORD PTR [edi]
	xor ecx, eax
	mov ebx, DWORD PTR [edi]
	and ebx, DWORD PTR [edi+20]
	xor ebx, eax
	mov eax, ebx
	mov ebx, ecx
	mov ecx, esi
	mov edx, DWORD PTR [edi+12]
	xor eax, DWORD PTR [edi+312]
	mov DWORD PTR [edi+312], eax
	xor ebx, DWORD PTR [edi+272]
	mov DWORD PTR [edi+272], ebx
	xor ecx, DWORD PTR [edi+200]
	mov DWORD PTR [edi+200], ecx
	xor edx, DWORD PTR [edi+256]
	mov DWORD PTR [edi+256], edx
	mov eax, DWORD PTR [edi+316]
	shr eax, 19
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+164]
	mov DWORD PTR [edi], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 20
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+196]
	mov DWORD PTR [edi+4], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 21
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+228]
	mov DWORD PTR [edi+8], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 22
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+260]
	mov DWORD PTR [edi+12], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 23
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+292]
	mov DWORD PTR [edi+16], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 24
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+76]
	mov DWORD PTR [edi+20], ecx
	mov eax, DWORD PTR [edi+20]
	or eax, DWORD PTR [edi+12]
	mov ebx, DWORD PTR [edi]
	xor ebx, -1
	and ebx, eax
	mov ecx, DWORD PTR [edi+20]
	xor ecx, ebx
	mov edx, DWORD PTR [edi+12]
	xor edx, ecx
	mov esi, DWORD PTR [edi+8]
	or esi, edx
	or ebx, DWORD PTR [edi+8]
	xor ebx, DWORD PTR [edi+8]
	xor ebx, DWORD PTR [edi+12]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [edi+4]
	and eax, ebx
	or edx, DWORD PTR [edi+20]
	xor eax, edx
	xor eax, DWORD PTR [edi+8]
	mov DWORD PTR [edi+24], esi
	mov esi, DWORD PTR [edi]
	xor esi, eax
	mov DWORD PTR [edi], eax
	mov eax, ecx
	or eax, esi
	mov DWORD PTR [edi+28], esi
	mov esi, DWORD PTR [edi+4]
	and esi, eax
	mov DWORD PTR [edi+32], ebx
	mov ebx, ecx
	xor ebx, esi
	mov DWORD PTR [edi+36], ecx
	mov ecx, DWORD PTR [edi+8]
	and ecx, edx
	xor ebx, ecx
	or eax, DWORD PTR [edi+20]
	xor eax, DWORD PTR [edi+20]
	mov ecx, DWORD PTR [edi+32]
	xor ecx, eax
	mov DWORD PTR [edi+40], edx
	mov edx, DWORD PTR [edi+4]
	xor edx, DWORD PTR [edi+24]
	xor ecx, -1
	and ecx, edx
	xor ecx, -1
	or ecx, DWORD PTR [edi+16]
	xor ecx, DWORD PTR [edi+16]
	xor ecx, DWORD PTR [edi]
	mov DWORD PTR [edi], ecx
	mov ecx, esi
	xor ecx, -1
	and ecx, DWORD PTR [edi+32]
	xor eax, edx
	or eax, ebx
	xor ecx, -1
	and ecx, eax
	mov eax, ecx
	xor eax, -1
	and eax, DWORD PTR [edi+24]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [edi+28]
	and eax, ecx
	xor edx, eax
	mov eax, DWORD PTR [edi+32]
	and eax, DWORD PTR [edi+40]
	or eax, edx
	xor esi, eax
	and esi, DWORD PTR [edi+16]
	xor esi, ebx
	mov ebx, DWORD PTR [edi+20]
	xor ebx, DWORD PTR [edi+12]
	xor ecx, ebx
	mov ebx, DWORD PTR [edi+8]
	and ebx, edx
	xor ecx, ebx
	mov ebx, DWORD PTR [edi+4]
	or ebx, DWORD PTR [edi+16]
	xor ebx, ecx
	mov eax, DWORD PTR [edi+24]
	xor eax, DWORD PTR [edi+32]
	xor ecx, -1
	and ecx, eax
	xor edx, DWORD PTR [edi+36]
	xor ecx, edx
	mov edx, DWORD PTR [edi+24]
	and edx, DWORD PTR [edi+16]
	xor edx, ecx
	mov eax, esi
	mov DWORD PTR [edi+16], ebx
	mov ebx, DWORD PTR [edi]
	mov ecx, edx
	mov edx, DWORD PTR [edi+16]
	xor eax, DWORD PTR [edi+248]
	mov DWORD PTR [edi+248], eax
	xor ebx, DWORD PTR [edi+288]
	mov DWORD PTR [edi+288], ebx
	xor ecx, DWORD PTR [edi+144]
	mov DWORD PTR [edi+144], ecx
	xor edx, DWORD PTR [edi+88]
	mov DWORD PTR [edi+88], edx
	mov eax, DWORD PTR [edi+316]
	shr eax, 13
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+284]
	mov DWORD PTR [edi], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 14
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+68]
	mov DWORD PTR [edi+4], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 15
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+100]
	mov DWORD PTR [edi+8], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 16
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+132]
	mov DWORD PTR [edi+12], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 17
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+164]
	mov DWORD PTR [edi+16], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 18
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+196]
	mov DWORD PTR [edi+20], ecx
	mov eax, DWORD PTR [edi+16]
	xor eax, DWORD PTR [edi+4]
	mov ebx, DWORD PTR [edi+16]
	or ebx, DWORD PTR [edi]
	and ebx, DWORD PTR [edi+20]
	xor eax, ebx
	mov ecx, DWORD PTR [edi]
	xor ecx, eax
	mov edx, ecx
	xor edx, -1
	and edx, DWORD PTR [edi+4]
	and ecx, DWORD PTR [edi+20]
	mov esi, DWORD PTR [edi+16]
	xor esi, ecx
	mov DWORD PTR [edi+24], ecx
	mov ecx, DWORD PTR [edi+20]
	xor ecx, DWORD PTR [edi+12]
	mov DWORD PTR [edi+28], ebx
	mov ebx, esi
	or ebx, ecx
	mov DWORD PTR [edi+32], ecx
	mov ecx, eax
	xor ecx, ebx
	mov DWORD PTR [edi+36], eax
	mov eax, DWORD PTR [edi+12]
	and eax, ecx
	mov DWORD PTR [edi+40], ebx
	mov ebx, DWORD PTR [edi]
	xor ebx, -1
	and ebx, eax
	or esi, edx
	mov DWORD PTR [edi+44], edx
	mov edx, ebx
	xor edx, esi
	mov DWORD PTR [edi+48], ebx
	mov ebx, edx
	and ebx, DWORD PTR [edi+8]
	xor ebx, ecx
	mov DWORD PTR [edi+52], ebx
	mov ebx, DWORD PTR [edi+16]
	xor ebx, DWORD PTR [edi+40]
	mov DWORD PTR [edi+40], esi
	mov esi, ebx
	xor esi, -1
	and esi, DWORD PTR [edi]
	xor esi, DWORD PTR [edi+12]
	mov DWORD PTR [edi+12], ebx
	mov ebx, eax
	xor ebx, -1
	and ebx, DWORD PTR [edi+4]
	or ebx, esi
	mov DWORD PTR [edi+56], eax
	mov eax, DWORD PTR [edi+16]
	or eax, DWORD PTR [edi+32]
	xor edx, eax
	mov DWORD PTR [edi+32], eax
	mov eax, DWORD PTR [edi+28]
	or eax, ebx
	xor edx, eax
	or ecx, DWORD PTR [edi+20]
	and ecx, DWORD PTR [edi+40]
	xor ecx, esi
	mov eax, DWORD PTR [edi+48]
	xor eax, -1
	and eax, ecx
	mov DWORD PTR [edi+48], ebx
	mov ebx, DWORD PTR [edi+44]
	or ebx, DWORD PTR [edi+8]
	xor ebx, eax
	xor ecx, DWORD PTR [edi+36]
	xor ecx, -1
	and ecx, DWORD PTR [edi+4]
	mov eax, DWORD PTR [edi+32]
	xor eax, -1
	xor eax, DWORD PTR [edi+12]
	xor ecx, eax
	or ecx, DWORD PTR [edi+8]
	xor ecx, DWORD PTR [edi+8]
	xor ecx, edx
	mov edx, DWORD PTR [edi]
	xor edx, DWORD PTR [edi+24]
	xor esi, DWORD PTR [edi+20]
	and edx, esi
	xor eax, DWORD PTR [edi+56]
	xor edx, eax
	mov eax, DWORD PTR [edi+8]
	xor eax, -1
	and eax, DWORD PTR [edi+48]
	xor eax, edx
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [edi+52]
	mov edx, DWORD PTR [edi+8]
	xor eax, DWORD PTR [edi+232]
	mov DWORD PTR [edi+232], eax
	xor ebx, DWORD PTR [edi+240]
	mov DWORD PTR [edi+240], ebx
	xor ecx, DWORD PTR [edi+160]
	mov DWORD PTR [edi+160], ecx
	xor edx, DWORD PTR [edi+216]
	mov DWORD PTR [edi+216], edx
	mov eax, DWORD PTR [edi+316]
	shr eax, 7
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+156]
	mov DWORD PTR [edi], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 8
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+188]
	mov DWORD PTR [edi+4], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 9
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+220]
	mov DWORD PTR [edi+8], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 10
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+252]
	mov DWORD PTR [edi+12], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 11
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+284]
	mov DWORD PTR [edi+16], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 12
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+68]
	mov DWORD PTR [edi+20], ecx
	mov eax, DWORD PTR [edi+8]
	xor eax, DWORD PTR [edi+4]
	mov ebx, DWORD PTR [edi+12]
	xor ebx, eax
	mov ecx, DWORD PTR [edi]
	and ecx, ebx
	mov edx, DWORD PTR [edi+8]
	and edx, eax
	mov esi, DWORD PTR [edi+16]
	xor esi, edx
	mov DWORD PTR [edi+24], ebx
	mov ebx, ecx
	and ebx, esi
	mov DWORD PTR [edi+28], ecx
	mov ecx, DWORD PTR [edi]
	and ecx, edx
	mov DWORD PTR [edi+32], edx
	mov edx, DWORD PTR [edi+12]
	xor edx, ecx
	mov DWORD PTR [edi+36], ecx
	mov ecx, esi
	or ecx, edx
	xor eax, DWORD PTR [edi]
	mov DWORD PTR [edi+40], edx
	mov edx, ecx
	xor edx, eax
	mov DWORD PTR [edi+44], ecx
	mov ecx, ebx
	xor ecx, -1
	and ecx, DWORD PTR [edi+20]
	xor ecx, edx
	mov edx, DWORD PTR [edi+24]
	xor edx, -1
	and edx, DWORD PTR [edi+4]
	mov DWORD PTR [edi+24], ecx
	mov ecx, esi
	or ecx, edx
	mov DWORD PTR [edi+48], ebx
	mov ebx, DWORD PTR [edi+28]
	xor ebx, DWORD PTR [edi+40]
	xor ecx, ebx
	xor eax, DWORD PTR [edi+28]
	mov DWORD PTR [edi+28], ecx
	mov ecx, eax
	xor ecx, -1
	and ecx, DWORD PTR [edi+8]
	mov DWORD PTR [edi+8], edx
	mov edx, ecx
	xor edx, -1
	and edx, esi
	xor ebx, DWORD PTR [edi+4]
	xor edx, ebx
	or eax, DWORD PTR [edi+36]
	xor eax, DWORD PTR [edi+36]
	or ecx, eax
	mov ebx, DWORD PTR [edi+16]
	xor ebx, DWORD PTR [edi+44]
	and ebx, edx
	xor ebx, ecx
	mov DWORD PTR [edi+44], ecx
	mov ecx, ebx
	and ecx, DWORD PTR [edi+20]
	xor ecx, edx
	or esi, DWORD PTR [edi+12]
	xor esi, DWORD PTR [edi+12]
	or eax, esi
	or edx, DWORD PTR [edi+32]
	and eax, edx
	xor ebx, eax
	mov edx, DWORD PTR [edi+8]
	xor edx, DWORD PTR [edi+44]
	and edx, DWORD PTR [edi]
	or edx, DWORD PTR [edi+48]
	xor eax, edx
	mov esi, DWORD PTR [edi+20]
	xor esi, -1
	and esi, eax
	xor esi, DWORD PTR [edi+28]
	and edx, DWORD PTR [edi+16]
	mov DWORD PTR [edi+16], esi
	mov esi, DWORD PTR [edi+28]
	xor esi, -1
	xor edx, esi
	xor eax, edx
	or ebx, DWORD PTR [edi+20]
	xor ebx, eax
	mov eax, DWORD PTR [edi+24]
	mov DWORD PTR [edi+20], ebx
	mov ebx, ecx
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+16]
	xor eax, DWORD PTR [edi+120]
	mov DWORD PTR [edi+120], eax
	xor ebx, DWORD PTR [edi+136]
	mov DWORD PTR [edi+136], ebx
	xor ecx, DWORD PTR [edi+208]
	mov DWORD PTR [edi+208], ecx
	xor edx, DWORD PTR [edi+64]
	mov DWORD PTR [edi+64], edx
	mov eax, DWORD PTR [edi+316]
	shr eax, 1
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+308]
	mov DWORD PTR [edi], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 2
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+60]
	mov DWORD PTR [edi+4], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 3
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+92]
	mov DWORD PTR [edi+8], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 4
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+124]
	mov DWORD PTR [edi+12], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 5
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+156]
	mov DWORD PTR [edi+16], ecx
	mov eax, DWORD PTR [edi+316]
	shr eax, 6
	sbb ecx, ecx
	xor ecx, DWORD PTR [edi+188]
	mov DWORD PTR [edi+20], ecx
	mov eax, DWORD PTR [edi+16]
	xor eax, -1
	and eax, DWORD PTR [edi+12]
	mov ebx, DWORD PTR [edi+12]
	xor ebx, -1
	and ebx, DWORD PTR [edi+4]
	xor ebx, DWORD PTR [edi+8]
	mov ecx, DWORD PTR [edi+20]
	and ecx, ebx
	mov edx, eax
	xor edx, -1
	and edx, ecx
	mov esi, ebx
	xor esi, -1
	and esi, DWORD PTR [edi+16]
	mov DWORD PTR [edi+24], edx
	mov edx, DWORD PTR [edi+20]
	or edx, esi
	mov DWORD PTR [edi+28], esi
	mov esi, DWORD PTR [edi+12]
	xor esi, -1
	and esi, DWORD PTR [edi+16]
	xor esi, DWORD PTR [edi+4]
	mov DWORD PTR [edi+32], eax
	mov eax, edx
	and eax, esi
	or ecx, eax
	xor ebx, -1
	xor eax, ebx
	xor edx, -1
	and edx, DWORD PTR [edi+12]
	xor eax, edx
	mov edx, DWORD PTR [edi+32]
	xor edx, eax
	mov ebx, DWORD PTR [edi+24]
	or ebx, DWORD PTR [edi]
	xor ebx, edx
	xor edx, DWORD PTR [edi+20]
	mov DWORD PTR [edi+32], ebx
	mov ebx, DWORD PTR [edi+4]
	and ebx, edx
	xor eax, DWORD PTR [edi+16]
	xor ebx, eax
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [edi+28]
	xor eax, ebx
	xor ebx, ecx
	or ebx, DWORD PTR [edi+16]
	xor edx, DWORD PTR [edi+4]
	xor ebx, edx
	and ecx, DWORD PTR [edi]
	xor ecx, ebx
	xor esi, eax
	mov edx, DWORD PTR [edi+8]
	or edx, DWORD PTR [edi+12]
	xor edx, esi
	mov DWORD PTR [edi+12], ecx
	mov ecx, DWORD PTR [edi+20]
	xor ecx, edx
	and ecx, DWORD PTR [edi]
	xor ecx, eax
	or esi, DWORD PTR [edi+8]
	xor esi, DWORD PTR [edi+8]
	and ebx, esi
	xor edx, DWORD PTR [edi+24]
	xor ebx, edx
	or ebx, DWORD PTR [edi]
	xor ebx, eax
	mov eax, ecx
	mov DWORD PTR [edi], ebx
	mov ebx, DWORD PTR [edi+12]
	mov ecx, DWORD PTR [edi+32]
	mov edx, DWORD PTR [edi]
	xor eax, DWORD PTR [edi+168]
	mov DWORD PTR [edi+168], eax
	xor ebx, DWORD PTR [edi+112]
	mov DWORD PTR [edi+112], ebx
	xor ecx, DWORD PTR [edi+224]
	mov DWORD PTR [edi+224], ecx
	xor edx, DWORD PTR [edi+184]
	mov DWORD PTR [edi+184], edx
	mov eax, DWORD PTR [edi+328]
	sub eax, 1
	mov DWORD PTR [edi+328], eax
	jne 20b
	mov eax, DWORD PTR [edi+60]
	mov ecx, DWORD PTR [edi+64]
	mov DWORD PTR [edi+60], ecx
	mov DWORD PTR [edi+64], eax
	mov eax, DWORD PTR [edi+92]
	mov ecx, DWORD PTR [edi+96]
	mov DWORD PTR [edi+92], ecx
	mov DWORD PTR [edi+96], eax
	mov eax, DWORD PTR [edi+124]
	mov ecx, DWORD PTR [edi+128]
	mov DWORD PTR [edi+124], ecx
	mov DWORD PTR [edi+128], eax
	mov eax, DWORD PTR [edi+156]
	mov ecx, DWORD PTR [edi+160]
	mov DWORD PTR [edi+156], ecx
	mov DWORD PTR [edi+160], eax
	mov eax, DWORD PTR [edi+188]
	mov ecx, DWORD PTR [edi+192]
	mov DWORD PTR [edi+188], ecx
	mov DWORD PTR [edi+192], eax
	mov eax, DWORD PTR [edi+220]
	mov ecx, DWORD PTR [edi+224]
	mov DWORD PTR [edi+220], ecx
	mov DWORD PTR [edi+224], eax
	mov eax, DWORD PTR [edi+252]
	mov ecx, DWORD PTR [edi+256]
	mov DWORD PTR [edi+252], ecx
	mov DWORD PTR [edi+256], eax
	mov eax, DWORD PTR [edi+284]
	mov ecx, DWORD PTR [edi+288]
	mov DWORD PTR [edi+284], ecx
	mov DWORD PTR [edi+288], eax
	mov eax, DWORD PTR [edi+68]
	mov ecx, DWORD PTR [edi+72]
	mov DWORD PTR [edi+68], ecx
	mov DWORD PTR [edi+72], eax
	mov eax, DWORD PTR [edi+100]
	mov ecx, DWORD PTR [edi+104]
	mov DWORD PTR [edi+100], ecx
	mov DWORD PTR [edi+104], eax
	mov eax, DWORD PTR [edi+132]
	mov ecx, DWORD PTR [edi+136]
	mov DWORD PTR [edi+132], ecx
	mov DWORD PTR [edi+136], eax
	mov eax, DWORD PTR [edi+164]
	mov ecx, DWORD PTR [edi+168]
	mov DWORD PTR [edi+164], ecx
	mov DWORD PTR [edi+168], eax
	mov eax, DWORD PTR [edi+196]
	mov ecx, DWORD PTR [edi+200]
	mov DWORD PTR [edi+196], ecx
	mov DWORD PTR [edi+200], eax
	mov eax, DWORD PTR [edi+228]
	mov ecx, DWORD PTR [edi+232]
	mov DWORD PTR [edi+228], ecx
	mov DWORD PTR [edi+232], eax
	mov eax, DWORD PTR [edi+260]
	mov ecx, DWORD PTR [edi+264]
	mov DWORD PTR [edi+260], ecx
	mov DWORD PTR [edi+264], eax
	mov eax, DWORD PTR [edi+292]
	mov ecx, DWORD PTR [edi+296]
	mov DWORD PTR [edi+292], ecx
	mov DWORD PTR [edi+296], eax
	mov eax, DWORD PTR [edi+76]
	mov ecx, DWORD PTR [edi+80]
	mov DWORD PTR [edi+76], ecx
	mov DWORD PTR [edi+80], eax
	mov eax, DWORD PTR [edi+108]
	mov ecx, DWORD PTR [edi+112]
	mov DWORD PTR [edi+108], ecx
	mov DWORD PTR [edi+112], eax
	mov eax, DWORD PTR [edi+140]
	mov ecx, DWORD PTR [edi+144]
	mov DWORD PTR [edi+140], ecx
	mov DWORD PTR [edi+144], eax
	mov eax, DWORD PTR [edi+172]
	mov ecx, DWORD PTR [edi+176]
	mov DWORD PTR [edi+172], ecx
	mov DWORD PTR [edi+176], eax
	mov eax, DWORD PTR [edi+204]
	mov ecx, DWORD PTR [edi+208]
	mov DWORD PTR [edi+204], ecx
	mov DWORD PTR [edi+208], eax
	mov eax, DWORD PTR [edi+236]
	mov ecx, DWORD PTR [edi+240]
	mov DWORD PTR [edi+236], ecx
	mov DWORD PTR [edi+240], eax
	mov eax, DWORD PTR [edi+268]
	mov ecx, DWORD PTR [edi+272]
	mov DWORD PTR [edi+268], ecx
	mov DWORD PTR [edi+272], eax
	mov eax, DWORD PTR [edi+300]
	mov ecx, DWORD PTR [edi+304]
	mov DWORD PTR [edi+300], ecx
	mov DWORD PTR [edi+304], eax
	mov eax, DWORD PTR [edi+84]
	mov ecx, DWORD PTR [edi+88]
	mov DWORD PTR [edi+84], ecx
	mov DWORD PTR [edi+88], eax
	mov eax, DWORD PTR [edi+116]
	mov ecx, DWORD PTR [edi+120]
	mov DWORD PTR [edi+116], ecx
	mov DWORD PTR [edi+120], eax
	mov eax, DWORD PTR [edi+148]
	mov ecx, DWORD PTR [edi+152]
	mov DWORD PTR [edi+148], ecx
	mov DWORD PTR [edi+152], eax
	mov eax, DWORD PTR [edi+180]
	mov ecx, DWORD PTR [edi+184]
	mov DWORD PTR [edi+180], ecx
	mov DWORD PTR [edi+184], eax
	mov eax, DWORD PTR [edi+212]
	mov ecx, DWORD PTR [edi+216]
	mov DWORD PTR [edi+212], ecx
	mov DWORD PTR [edi+216], eax
	mov eax, DWORD PTR [edi+244]
	mov ecx, DWORD PTR [edi+248]
	mov DWORD PTR [edi+244], ecx
	mov DWORD PTR [edi+248], eax
	mov eax, DWORD PTR [edi+276]
	mov ecx, DWORD PTR [edi+280]
	mov DWORD PTR [edi+276], ecx
	mov DWORD PTR [edi+280], eax
	mov eax, DWORD PTR [edi+308]
	mov ecx, DWORD PTR [edi+312]
	mov DWORD PTR [edi+308], ecx
	mov DWORD PTR [edi+312], eax
	mov ebx, DWORD PTR [edi+336]
	mov esi, DWORD PTR [edi+340]
	ret
	.p2align 6
