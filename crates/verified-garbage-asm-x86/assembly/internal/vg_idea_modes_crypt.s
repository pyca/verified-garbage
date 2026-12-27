// The functions of `src/internal/vg_idea_modes_crypt.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_idea_modes_crypt:
	mov esi, edi
	mov eax, edi
	add eax, 132
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+112]
	mov ebx, DWORD PTR [eax]
	bswap ebx
	mov ecx, ebx
	shr ebx, 16
	and ecx, 65535
	mov edi, DWORD PTR [eax+4]
	bswap edi
	mov edx, edi
	shr edi, 16
	and edx, 65535
	mov eax, edx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+6]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	add ecx, DWORD PTR [esi+2]
	and ecx, 65535
	add edi, DWORD PTR [esi+4]
	and edi, 65535
	mov DWORD PTR [esi+108], edx
	xor ecx, edx
	mov eax, ebx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov ebx, edx
	mov eax, ebx
	xor eax, edi
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+8]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov DWORD PTR [esi+104], edx
	mov eax, ecx
	add eax, edx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+10]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov eax, DWORD PTR [esi+104]
	add eax, edx
	and eax, 65535
	xor ebx, edx
	xor edi, edx
	mov edx, DWORD PTR [esi+108]
	xor edx, eax
	xor ecx, edx
	mov eax, edx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+18]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	add edi, DWORD PTR [esi+14]
	and edi, 65535
	add ecx, DWORD PTR [esi+16]
	and ecx, 65535
	mov DWORD PTR [esi+108], edx
	xor edi, edx
	mov eax, ebx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+12]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov ebx, edx
	mov eax, ebx
	xor eax, ecx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+20]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov DWORD PTR [esi+104], edx
	mov eax, edi
	add eax, edx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+22]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov eax, DWORD PTR [esi+104]
	add eax, edx
	and eax, 65535
	xor ebx, edx
	xor ecx, edx
	mov edx, DWORD PTR [esi+108]
	xor edx, eax
	xor edi, edx
	mov eax, edx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+30]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	add ecx, DWORD PTR [esi+26]
	and ecx, 65535
	add edi, DWORD PTR [esi+28]
	and edi, 65535
	mov DWORD PTR [esi+108], edx
	xor ecx, edx
	mov eax, ebx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+24]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov ebx, edx
	mov eax, ebx
	xor eax, edi
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+32]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov DWORD PTR [esi+104], edx
	mov eax, ecx
	add eax, edx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+34]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov eax, DWORD PTR [esi+104]
	add eax, edx
	and eax, 65535
	xor ebx, edx
	xor edi, edx
	mov edx, DWORD PTR [esi+108]
	xor edx, eax
	xor ecx, edx
	mov eax, edx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+42]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	add edi, DWORD PTR [esi+38]
	and edi, 65535
	add ecx, DWORD PTR [esi+40]
	and ecx, 65535
	mov DWORD PTR [esi+108], edx
	xor edi, edx
	mov eax, ebx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+36]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov ebx, edx
	mov eax, ebx
	xor eax, ecx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+44]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov DWORD PTR [esi+104], edx
	mov eax, edi
	add eax, edx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+46]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov eax, DWORD PTR [esi+104]
	add eax, edx
	and eax, 65535
	xor ebx, edx
	xor ecx, edx
	mov edx, DWORD PTR [esi+108]
	xor edx, eax
	xor edi, edx
	mov eax, edx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+54]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	add ecx, DWORD PTR [esi+50]
	and ecx, 65535
	add edi, DWORD PTR [esi+52]
	and edi, 65535
	mov DWORD PTR [esi+108], edx
	xor ecx, edx
	mov eax, ebx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+48]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov ebx, edx
	mov eax, ebx
	xor eax, edi
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+56]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov DWORD PTR [esi+104], edx
	mov eax, ecx
	add eax, edx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+58]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov eax, DWORD PTR [esi+104]
	add eax, edx
	and eax, 65535
	xor ebx, edx
	xor edi, edx
	mov edx, DWORD PTR [esi+108]
	xor edx, eax
	xor ecx, edx
	mov eax, edx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+66]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	add edi, DWORD PTR [esi+62]
	and edi, 65535
	add ecx, DWORD PTR [esi+64]
	and ecx, 65535
	mov DWORD PTR [esi+108], edx
	xor edi, edx
	mov eax, ebx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+60]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov ebx, edx
	mov eax, ebx
	xor eax, ecx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+68]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov DWORD PTR [esi+104], edx
	mov eax, edi
	add eax, edx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+70]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov eax, DWORD PTR [esi+104]
	add eax, edx
	and eax, 65535
	xor ebx, edx
	xor ecx, edx
	mov edx, DWORD PTR [esi+108]
	xor edx, eax
	xor edi, edx
	mov eax, edx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+78]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	add ecx, DWORD PTR [esi+74]
	and ecx, 65535
	add edi, DWORD PTR [esi+76]
	and edi, 65535
	mov DWORD PTR [esi+108], edx
	xor ecx, edx
	mov eax, ebx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+72]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov ebx, edx
	mov eax, ebx
	xor eax, edi
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+80]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov DWORD PTR [esi+104], edx
	mov eax, ecx
	add eax, edx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+82]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov eax, DWORD PTR [esi+104]
	add eax, edx
	and eax, 65535
	xor ebx, edx
	xor edi, edx
	mov edx, DWORD PTR [esi+108]
	xor edx, eax
	xor ecx, edx
	mov eax, edx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+90]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	add edi, DWORD PTR [esi+86]
	and edi, 65535
	add ecx, DWORD PTR [esi+88]
	and ecx, 65535
	mov DWORD PTR [esi+108], edx
	xor edi, edx
	mov eax, ebx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+84]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov ebx, edx
	mov eax, ebx
	xor eax, ecx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+92]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov DWORD PTR [esi+104], edx
	mov eax, edi
	add eax, edx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+94]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov eax, DWORD PTR [esi+104]
	add eax, edx
	and eax, 65535
	xor ebx, edx
	xor ecx, edx
	mov edx, DWORD PTR [esi+108]
	xor edx, eax
	xor edi, edx
	mov eax, edx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+102]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov DWORD PTR [esi+108], edx
	mov eax, ebx
	sub eax, 1
	and eax, 65535
	add eax, 1
	mov edx, DWORD PTR [esi+96]
	sub edx, 1
	and edx, 65535
	add edx, 1
	mul edx
	sub eax, 1
	mov edx, eax
	and edx, 65535
	add edx, 1
	shr eax, 16
	sub edx, eax
	mov eax, edx
	shr eax, 31
	add edx, eax
	and edx, 65535
	mov ebx, edx
	add edi, DWORD PTR [esi+98]
	and edi, 65535
	add ecx, DWORD PTR [esi+100]
	and ecx, 65535
	ror ebx, 16
	or ebx, edi
	bswap ebx
	ror ecx, 16
	or ecx, DWORD PTR [esi+108]
	bswap ecx
	mov DWORD PTR [esi+132], ebx
	mov DWORD PTR [esi+136], ecx
	mov edi, esi
	ret
	.p2align 6
