// The functions of `src/internal/vg_sm4_sbox.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_sbox:
	mov DWORD PTR [edi+124], esi
	mov eax, DWORD PTR [edi+16]
	xor eax, DWORD PTR [edi+8]
	mov ebx, DWORD PTR [edi+12]
	xor ebx, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	xor ecx, ebx
	mov edx, DWORD PTR [edi+28]
	xor edx, eax
	mov esi, DWORD PTR [edi+20]
	xor esi, ecx
	mov DWORD PTR [edi+32], ecx
	mov ecx, DWORD PTR [edi+24]
	xor ecx, DWORD PTR [edi+8]
	mov DWORD PTR [edi+36], ecx
	mov ecx, DWORD PTR [edi+28]
	xor ecx, DWORD PTR [edi+16]
	mov DWORD PTR [edi+40], esi
	mov esi, DWORD PTR [edi+20]
	xor esi, edx
	mov DWORD PTR [edi+44], edx
	mov edx, DWORD PTR [edi+24]
	xor edx, esi
	mov DWORD PTR [edi+48], edx
	mov edx, DWORD PTR [edi+28]
	xor edx, DWORD PTR [edi+12]
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+24]
	xor edx, ecx
	mov DWORD PTR [edi+56], ecx
	mov ecx, DWORD PTR [edi+20]
	xor ecx, eax
	xor esi, DWORD PTR [edi+4]
	xor esi, -1
	mov DWORD PTR [edi+60], esi
	mov esi, ebx
	xor esi, DWORD PTR [edi+44]
	mov DWORD PTR [edi+64], ebx
	mov ebx, DWORD PTR [edi]
	xor ebx, edx
	xor edx, DWORD PTR [edi+40]
	mov DWORD PTR [edi+68], edx
	mov edx, DWORD PTR [edi+4]
	xor edx, DWORD PTR [edi+36]
	xor esi, DWORD PTR [edi+24]
	mov DWORD PTR [edi+72], edx
	mov edx, DWORD PTR [edi]
	xor edx, DWORD PTR [edi+44]
	xor edx, -1
	mov DWORD PTR [edi+76], edx
	mov edx, DWORD PTR [edi+4]
	xor edx, DWORD PTR [edi+52]
	mov DWORD PTR [edi+80], edx
	mov edx, DWORD PTR [edi+12]
	xor edx, ecx
	xor edx, -1
	mov DWORD PTR [edi+84], esi
	mov esi, DWORD PTR [edi+32]
	xor esi, DWORD PTR [edi+56]
	mov DWORD PTR [edi+56], esi
	mov esi, eax
	xor esi, DWORD PTR [edi+40]
	mov DWORD PTR [edi+88], esi
	mov esi, DWORD PTR [edi+40]
	xor esi, DWORD PTR [edi+36]
	mov DWORD PTR [edi+92], esi
	mov esi, DWORD PTR [edi+28]
	xor esi, DWORD PTR [edi+8]
	xor esi, -1
	xor ebx, DWORD PTR [edi+4]
	xor ebx, -1
	xor ecx, DWORD PTR [edi+64]
	mov DWORD PTR [edi+64], ebx
	mov ebx, DWORD PTR [edi+20]
	xor ebx, DWORD PTR [edi+52]
	xor ebx, -1
	mov DWORD PTR [edi+52], esi
	mov esi, DWORD PTR [edi+4]
	xor esi, DWORD PTR [edi+48]
	xor eax, DWORD PTR [edi+32]
	xor eax, -1
	mov DWORD PTR [edi+96], eax
	mov eax, DWORD PTR [edi+28]
	xor eax, DWORD PTR [edi+32]
	xor eax, -1
	mov DWORD PTR [edi+32], eax
	mov eax, esi
	and eax, DWORD PTR [edi+60]
	mov DWORD PTR [edi+100], esi
	mov esi, DWORD PTR [edi+40]
	and esi, edx
	xor esi, eax
	mov DWORD PTR [edi+104], edx
	mov edx, DWORD PTR [edi+84]
	and edx, DWORD PTR [edi+80]
	xor edx, eax
	mov eax, DWORD PTR [edi+4]
	and eax, ecx
	mov DWORD PTR [edi+108], ecx
	mov ecx, DWORD PTR [edi+36]
	and ecx, ebx
	xor ecx, eax
	mov DWORD PTR [edi+112], ebx
	mov ebx, DWORD PTR [edi+72]
	and ebx, DWORD PTR [edi+76]
	xor ebx, eax
	mov eax, DWORD PTR [edi+56]
	and eax, DWORD PTR [edi+96]
	mov DWORD PTR [edi+116], ebx
	mov ebx, DWORD PTR [edi+48]
	and ebx, DWORD PTR [edi+32]
	xor ebx, eax
	mov DWORD PTR [edi+120], ecx
	mov ecx, DWORD PTR [edi+92]
	and ecx, DWORD PTR [edi+44]
	xor ecx, eax
	xor esi, ebx
	xor edx, ecx
	xor ebx, DWORD PTR [edi+120]
	xor ecx, DWORD PTR [edi+116]
	xor esi, DWORD PTR [edi+52]
	xor edx, DWORD PTR [edi+68]
	xor ebx, DWORD PTR [edi+88]
	xor ecx, DWORD PTR [edi+64]
	mov eax, esi
	xor eax, edx
	and esi, ebx
	mov DWORD PTR [edi+64], ebx
	mov ebx, ecx
	xor ebx, esi
	mov DWORD PTR [edi+88], esi
	mov esi, eax
	and esi, ebx
	xor esi, edx
	mov DWORD PTR [edi+68], eax
	mov eax, DWORD PTR [edi+64]
	xor eax, ecx
	xor edx, DWORD PTR [edi+88]
	and edx, eax
	xor edx, ecx
	mov eax, DWORD PTR [edi+64]
	xor eax, edx
	mov DWORD PTR [edi+64], esi
	mov esi, ebx
	xor esi, edx
	and ecx, esi
	xor eax, ecx
	xor ebx, ecx
	and ebx, DWORD PTR [edi+64]
	xor ebx, DWORD PTR [edi+68]
	mov ecx, ebx
	xor ecx, eax
	mov esi, DWORD PTR [edi+64]
	xor esi, edx
	mov DWORD PTR [edi+68], esi
	mov esi, DWORD PTR [edi+64]
	xor esi, ebx
	mov DWORD PTR [edi+88], ebx
	mov ebx, edx
	xor ebx, eax
	mov DWORD PTR [edi+52], esi
	mov esi, DWORD PTR [edi+68]
	xor esi, ecx
	mov DWORD PTR [edi+116], ecx
	mov ecx, ebx
	and ecx, DWORD PTR [edi+60]
	mov DWORD PTR [edi+60], ecx
	mov ecx, eax
	and ecx, DWORD PTR [edi+104]
	mov DWORD PTR [edi+104], ecx
	mov ecx, edx
	and ecx, DWORD PTR [edi+80]
	mov DWORD PTR [edi+80], ecx
	mov ecx, DWORD PTR [edi+52]
	and ecx, DWORD PTR [edi+108]
	mov DWORD PTR [edi+108], ecx
	mov ecx, DWORD PTR [edi+88]
	and ecx, DWORD PTR [edi+112]
	mov DWORD PTR [edi+112], ecx
	mov ecx, DWORD PTR [edi+64]
	and ecx, DWORD PTR [edi+76]
	mov DWORD PTR [edi+76], ecx
	mov ecx, DWORD PTR [edi+68]
	and ecx, DWORD PTR [edi+96]
	mov DWORD PTR [edi+96], ecx
	mov ecx, esi
	and ecx, DWORD PTR [edi+32]
	mov DWORD PTR [edi+32], ecx
	mov ecx, DWORD PTR [edi+116]
	and ecx, DWORD PTR [edi+44]
	and ebx, DWORD PTR [edi+100]
	and eax, DWORD PTR [edi+40]
	and edx, DWORD PTR [edi+84]
	mov DWORD PTR [edi+84], edx
	mov edx, DWORD PTR [edi+52]
	and edx, DWORD PTR [edi+4]
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+88]
	and edx, DWORD PTR [edi+36]
	mov DWORD PTR [edi+36], ecx
	mov ecx, DWORD PTR [edi+64]
	and ecx, DWORD PTR [edi+72]
	mov DWORD PTR [edi+72], ecx
	mov ecx, DWORD PTR [edi+68]
	and ecx, DWORD PTR [edi+56]
	and esi, DWORD PTR [edi+48]
	mov DWORD PTR [edi+48], esi
	mov esi, DWORD PTR [edi+116]
	and esi, DWORD PTR [edi+92]
	xor ebx, ecx
	mov DWORD PTR [edi+92], ecx
	mov ecx, DWORD PTR [edi+96]
	xor ecx, eax
	mov DWORD PTR [edi+96], eax
	mov eax, DWORD PTR [edi+60]
	xor eax, DWORD PTR [edi+76]
	mov DWORD PTR [edi+76], eax
	mov eax, edx
	xor eax, ecx
	xor eax, DWORD PTR [edi+72]
	mov DWORD PTR [edi+72], ecx
	mov ecx, DWORD PTR [edi+104]
	xor ecx, DWORD PTR [edi+36]
	mov DWORD PTR [edi+36], edx
	mov edx, DWORD PTR [edi+32]
	xor edx, eax
	xor esi, ebx
	mov DWORD PTR [edi+116], eax
	mov eax, DWORD PTR [edi+112]
	xor eax, DWORD PTR [edi+76]
	mov DWORD PTR [edi+56], ebx
	mov ebx, edx
	xor ebx, esi
	mov DWORD PTR [edi+68], ebx
	mov ebx, DWORD PTR [edi+84]
	xor ebx, eax
	mov DWORD PTR [edi+64], edx
	mov edx, DWORD PTR [edi+48]
	xor edx, ecx
	xor edx, DWORD PTR [edi+56]
	mov DWORD PTR [edi+56], ebx
	mov ebx, DWORD PTR [edi+108]
	xor ebx, DWORD PTR [edi+76]
	xor ebx, edx
	xor esi, DWORD PTR [edi+84]
	mov DWORD PTR [edi+84], esi
	mov esi, DWORD PTR [edi+36]
	xor esi, DWORD PTR [edi+48]
	mov DWORD PTR [edi+48], edx
	mov edx, DWORD PTR [edi+52]
	xor edx, DWORD PTR [edi+92]
	xor eax, DWORD PTR [edi+72]
	xor ecx, DWORD PTR [edi+56]
	xor ecx, DWORD PTR [edi+116]
	xor ecx, -1
	xor ebx, DWORD PTR [edi+96]
	mov DWORD PTR [edi+96], ecx
	mov ecx, DWORD PTR [edi+80]
	xor ecx, DWORD PTR [edi+64]
	xor ebx, DWORD PTR [edi+32]
	xor ebx, -1
	xor esi, edx
	xor esi, -1
	mov edx, DWORD PTR [edi+60]
	xor edx, DWORD PTR [edi+104]
	mov DWORD PTR [edi+104], esi
	mov esi, DWORD PTR [edi+108]
	xor esi, DWORD PTR [edi+68]
	xor edx, DWORD PTR [edi+68]
	xor ecx, DWORD PTR [edi+56]
	xor ecx, -1
	xor esi, DWORD PTR [edi+112]
	xor eax, DWORD PTR [edi+48]
	xor eax, -1
	mov DWORD PTR [edi+24], ecx
	mov DWORD PTR [edi+20], edx
	mov DWORD PTR [edi+16], eax
	mov DWORD PTR [edi+8], esi
	mov DWORD PTR [edi], ebx
	mov eax, DWORD PTR [edi+104]
	mov DWORD PTR [edi+28], eax
	mov eax, DWORD PTR [edi+84]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [edi+96]
	mov DWORD PTR [edi+4], eax
	mov esi, DWORD PTR [edi+124]
	ret
	.p2align 6
