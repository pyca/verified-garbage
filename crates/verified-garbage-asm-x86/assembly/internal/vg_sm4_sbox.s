// The functions of `src/internal/vg_sm4_sbox.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_sbox:
	mov eax, DWORD PTR [edi+16]
	xor eax, DWORD PTR [edi+8]
	mov ebx, DWORD PTR [edi+12]
	xor ebx, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	xor ecx, ebx
	mov edx, DWORD PTR [edi+28]
	xor edx, eax
	mov ebp, DWORD PTR [edi+20]
	xor ebp, ecx
	mov DWORD PTR [edi+32], ecx
	mov ecx, DWORD PTR [edi+24]
	xor ecx, DWORD PTR [edi+8]
	mov DWORD PTR [edi+36], ecx
	mov ecx, DWORD PTR [edi+28]
	xor ecx, DWORD PTR [edi+16]
	mov DWORD PTR [edi+40], ebp
	mov ebp, DWORD PTR [edi+20]
	xor ebp, edx
	mov DWORD PTR [edi+44], edx
	mov edx, DWORD PTR [edi+24]
	xor edx, ebp
	mov DWORD PTR [edi+48], edx
	mov edx, DWORD PTR [edi+28]
	xor edx, DWORD PTR [edi+12]
	mov DWORD PTR [edi+52], edx
	mov edx, DWORD PTR [edi+24]
	xor edx, ecx
	mov DWORD PTR [edi+56], ecx
	mov ecx, DWORD PTR [edi+20]
	xor ecx, eax
	xor ebp, DWORD PTR [edi+4]
	xor ebp, -1
	mov DWORD PTR [edi+60], ebp
	mov ebp, ebx
	xor ebp, DWORD PTR [edi+44]
	mov DWORD PTR [edi+64], ebx
	mov ebx, DWORD PTR [edi]
	xor ebx, edx
	xor edx, DWORD PTR [edi+40]
	mov DWORD PTR [edi+68], edx
	mov edx, DWORD PTR [edi+4]
	xor edx, DWORD PTR [edi+36]
	xor ebp, DWORD PTR [edi+24]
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
	mov DWORD PTR [edi+84], ebp
	mov ebp, DWORD PTR [edi+32]
	xor ebp, DWORD PTR [edi+56]
	mov DWORD PTR [edi+56], ebp
	mov ebp, eax
	xor ebp, DWORD PTR [edi+40]
	mov DWORD PTR [edi+88], ebp
	mov ebp, DWORD PTR [edi+40]
	xor ebp, DWORD PTR [edi+36]
	mov DWORD PTR [edi+92], ebp
	mov ebp, DWORD PTR [edi+28]
	xor ebp, DWORD PTR [edi+8]
	xor ebp, -1
	xor ebx, DWORD PTR [edi+4]
	xor ebx, -1
	xor ecx, DWORD PTR [edi+64]
	mov DWORD PTR [edi+64], ebx
	mov ebx, DWORD PTR [edi+20]
	xor ebx, DWORD PTR [edi+52]
	xor ebx, -1
	mov DWORD PTR [edi+52], ebp
	mov ebp, DWORD PTR [edi+4]
	xor ebp, DWORD PTR [edi+48]
	xor eax, DWORD PTR [edi+32]
	xor eax, -1
	mov DWORD PTR [edi+96], eax
	mov eax, DWORD PTR [edi+28]
	xor eax, DWORD PTR [edi+32]
	xor eax, -1
	mov DWORD PTR [edi+32], eax
	mov eax, ebp
	and eax, DWORD PTR [edi+60]
	mov DWORD PTR [edi+100], ebp
	mov ebp, DWORD PTR [edi+40]
	and ebp, edx
	xor ebp, eax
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
	xor ebp, ebx
	xor edx, ecx
	xor ebx, DWORD PTR [edi+120]
	xor ecx, DWORD PTR [edi+116]
	xor ebp, DWORD PTR [edi+52]
	xor edx, DWORD PTR [edi+68]
	xor ebx, DWORD PTR [edi+88]
	xor ecx, DWORD PTR [edi+64]
	mov eax, ebp
	xor eax, edx
	and ebp, ebx
	mov DWORD PTR [edi+64], ebx
	mov ebx, ecx
	xor ebx, ebp
	mov DWORD PTR [edi+88], ebp
	mov ebp, eax
	and ebp, ebx
	xor ebp, edx
	mov DWORD PTR [edi+68], eax
	mov eax, DWORD PTR [edi+64]
	xor eax, ecx
	xor edx, DWORD PTR [edi+88]
	and edx, eax
	xor edx, ecx
	mov eax, DWORD PTR [edi+64]
	xor eax, edx
	mov DWORD PTR [edi+64], ebp
	mov ebp, ebx
	xor ebp, edx
	and ecx, ebp
	xor eax, ecx
	xor ebx, ecx
	and ebx, DWORD PTR [edi+64]
	xor ebx, DWORD PTR [edi+68]
	mov ecx, ebx
	xor ecx, eax
	mov ebp, DWORD PTR [edi+64]
	xor ebp, edx
	mov DWORD PTR [edi+68], ebp
	mov ebp, DWORD PTR [edi+64]
	xor ebp, ebx
	mov DWORD PTR [edi+88], ebx
	mov ebx, edx
	xor ebx, eax
	mov DWORD PTR [edi+52], ebp
	mov ebp, DWORD PTR [edi+68]
	xor ebp, ecx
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
	mov ecx, ebp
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
	and ebp, DWORD PTR [edi+48]
	mov DWORD PTR [edi+48], ebp
	mov ebp, DWORD PTR [edi+116]
	and ebp, DWORD PTR [edi+92]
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
	xor ebp, ebx
	mov DWORD PTR [edi+116], eax
	mov eax, DWORD PTR [edi+112]
	xor eax, DWORD PTR [edi+76]
	mov DWORD PTR [edi+56], ebx
	mov ebx, edx
	xor ebx, ebp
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
	xor ebp, DWORD PTR [edi+84]
	mov DWORD PTR [edi+84], ebp
	mov ebp, DWORD PTR [edi+36]
	xor ebp, DWORD PTR [edi+48]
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
	xor ebp, edx
	xor ebp, -1
	mov edx, DWORD PTR [edi+60]
	xor edx, DWORD PTR [edi+104]
	mov DWORD PTR [edi+104], ebp
	mov ebp, DWORD PTR [edi+108]
	xor ebp, DWORD PTR [edi+68]
	xor edx, DWORD PTR [edi+68]
	xor ecx, DWORD PTR [edi+56]
	xor ecx, -1
	xor ebp, DWORD PTR [edi+112]
	xor eax, DWORD PTR [edi+48]
	xor eax, -1
	mov DWORD PTR [edi+24], ecx
	mov DWORD PTR [edi+20], edx
	mov DWORD PTR [edi+16], eax
	mov DWORD PTR [edi+8], ebp
	mov DWORD PTR [edi], ebx
	mov eax, DWORD PTR [edi+104]
	mov DWORD PTR [edi+28], eax
	mov eax, DWORD PTR [edi+84]
	mov DWORD PTR [edi+12], eax
	mov eax, DWORD PTR [edi+96]
	mov DWORD PTR [edi+4], eax
	ret
	.p2align 6
