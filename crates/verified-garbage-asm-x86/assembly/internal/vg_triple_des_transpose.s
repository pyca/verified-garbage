// The functions of `src/internal/vg_triple_des_transpose.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_transpose:
	mov eax, DWORD PTR [edi+60]
	mov ecx, DWORD PTR [edi+124]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+60], eax
	mov DWORD PTR [edi+124], ecx
	mov eax, DWORD PTR [edi+64]
	mov ecx, DWORD PTR [edi+128]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+64], eax
	mov DWORD PTR [edi+128], ecx
	mov eax, DWORD PTR [edi+68]
	mov ecx, DWORD PTR [edi+132]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+68], eax
	mov DWORD PTR [edi+132], ecx
	mov eax, DWORD PTR [edi+72]
	mov ecx, DWORD PTR [edi+136]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+72], eax
	mov DWORD PTR [edi+136], ecx
	mov eax, DWORD PTR [edi+76]
	mov ecx, DWORD PTR [edi+140]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+76], eax
	mov DWORD PTR [edi+140], ecx
	mov eax, DWORD PTR [edi+80]
	mov ecx, DWORD PTR [edi+144]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+80], eax
	mov DWORD PTR [edi+144], ecx
	mov eax, DWORD PTR [edi+84]
	mov ecx, DWORD PTR [edi+148]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+84], eax
	mov DWORD PTR [edi+148], ecx
	mov eax, DWORD PTR [edi+88]
	mov ecx, DWORD PTR [edi+152]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+88], eax
	mov DWORD PTR [edi+152], ecx
	mov eax, DWORD PTR [edi+92]
	mov ecx, DWORD PTR [edi+156]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+92], eax
	mov DWORD PTR [edi+156], ecx
	mov eax, DWORD PTR [edi+96]
	mov ecx, DWORD PTR [edi+160]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+96], eax
	mov DWORD PTR [edi+160], ecx
	mov eax, DWORD PTR [edi+100]
	mov ecx, DWORD PTR [edi+164]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+100], eax
	mov DWORD PTR [edi+164], ecx
	mov eax, DWORD PTR [edi+104]
	mov ecx, DWORD PTR [edi+168]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+104], eax
	mov DWORD PTR [edi+168], ecx
	mov eax, DWORD PTR [edi+108]
	mov ecx, DWORD PTR [edi+172]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+108], eax
	mov DWORD PTR [edi+172], ecx
	mov eax, DWORD PTR [edi+112]
	mov ecx, DWORD PTR [edi+176]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+112], eax
	mov DWORD PTR [edi+176], ecx
	mov eax, DWORD PTR [edi+116]
	mov ecx, DWORD PTR [edi+180]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+116], eax
	mov DWORD PTR [edi+180], ecx
	mov eax, DWORD PTR [edi+120]
	mov ecx, DWORD PTR [edi+184]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+120], eax
	mov DWORD PTR [edi+184], ecx
	mov eax, DWORD PTR [edi+60]
	mov ecx, DWORD PTR [edi+92]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+60], eax
	mov DWORD PTR [edi+92], ecx
	mov eax, DWORD PTR [edi+64]
	mov ecx, DWORD PTR [edi+96]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+64], eax
	mov DWORD PTR [edi+96], ecx
	mov eax, DWORD PTR [edi+68]
	mov ecx, DWORD PTR [edi+100]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+68], eax
	mov DWORD PTR [edi+100], ecx
	mov eax, DWORD PTR [edi+72]
	mov ecx, DWORD PTR [edi+104]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+72], eax
	mov DWORD PTR [edi+104], ecx
	mov eax, DWORD PTR [edi+76]
	mov ecx, DWORD PTR [edi+108]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+76], eax
	mov DWORD PTR [edi+108], ecx
	mov eax, DWORD PTR [edi+80]
	mov ecx, DWORD PTR [edi+112]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+80], eax
	mov DWORD PTR [edi+112], ecx
	mov eax, DWORD PTR [edi+84]
	mov ecx, DWORD PTR [edi+116]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+84], eax
	mov DWORD PTR [edi+116], ecx
	mov eax, DWORD PTR [edi+88]
	mov ecx, DWORD PTR [edi+120]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+88], eax
	mov DWORD PTR [edi+120], ecx
	mov eax, DWORD PTR [edi+124]
	mov ecx, DWORD PTR [edi+156]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+124], eax
	mov DWORD PTR [edi+156], ecx
	mov eax, DWORD PTR [edi+128]
	mov ecx, DWORD PTR [edi+160]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+128], eax
	mov DWORD PTR [edi+160], ecx
	mov eax, DWORD PTR [edi+132]
	mov ecx, DWORD PTR [edi+164]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+132], eax
	mov DWORD PTR [edi+164], ecx
	mov eax, DWORD PTR [edi+136]
	mov ecx, DWORD PTR [edi+168]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+136], eax
	mov DWORD PTR [edi+168], ecx
	mov eax, DWORD PTR [edi+140]
	mov ecx, DWORD PTR [edi+172]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+140], eax
	mov DWORD PTR [edi+172], ecx
	mov eax, DWORD PTR [edi+144]
	mov ecx, DWORD PTR [edi+176]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+144], eax
	mov DWORD PTR [edi+176], ecx
	mov eax, DWORD PTR [edi+148]
	mov ecx, DWORD PTR [edi+180]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+148], eax
	mov DWORD PTR [edi+180], ecx
	mov eax, DWORD PTR [edi+152]
	mov ecx, DWORD PTR [edi+184]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+152], eax
	mov DWORD PTR [edi+184], ecx
	mov eax, DWORD PTR [edi+60]
	mov ecx, DWORD PTR [edi+76]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+60], eax
	mov DWORD PTR [edi+76], ecx
	mov eax, DWORD PTR [edi+64]
	mov ecx, DWORD PTR [edi+80]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+64], eax
	mov DWORD PTR [edi+80], ecx
	mov eax, DWORD PTR [edi+68]
	mov ecx, DWORD PTR [edi+84]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+68], eax
	mov DWORD PTR [edi+84], ecx
	mov eax, DWORD PTR [edi+72]
	mov ecx, DWORD PTR [edi+88]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+72], eax
	mov DWORD PTR [edi+88], ecx
	mov eax, DWORD PTR [edi+92]
	mov ecx, DWORD PTR [edi+108]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+92], eax
	mov DWORD PTR [edi+108], ecx
	mov eax, DWORD PTR [edi+96]
	mov ecx, DWORD PTR [edi+112]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+96], eax
	mov DWORD PTR [edi+112], ecx
	mov eax, DWORD PTR [edi+100]
	mov ecx, DWORD PTR [edi+116]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+100], eax
	mov DWORD PTR [edi+116], ecx
	mov eax, DWORD PTR [edi+104]
	mov ecx, DWORD PTR [edi+120]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+104], eax
	mov DWORD PTR [edi+120], ecx
	mov eax, DWORD PTR [edi+124]
	mov ecx, DWORD PTR [edi+140]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+124], eax
	mov DWORD PTR [edi+140], ecx
	mov eax, DWORD PTR [edi+128]
	mov ecx, DWORD PTR [edi+144]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+128], eax
	mov DWORD PTR [edi+144], ecx
	mov eax, DWORD PTR [edi+132]
	mov ecx, DWORD PTR [edi+148]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+132], eax
	mov DWORD PTR [edi+148], ecx
	mov eax, DWORD PTR [edi+136]
	mov ecx, DWORD PTR [edi+152]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+136], eax
	mov DWORD PTR [edi+152], ecx
	mov eax, DWORD PTR [edi+156]
	mov ecx, DWORD PTR [edi+172]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+156], eax
	mov DWORD PTR [edi+172], ecx
	mov eax, DWORD PTR [edi+160]
	mov ecx, DWORD PTR [edi+176]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+160], eax
	mov DWORD PTR [edi+176], ecx
	mov eax, DWORD PTR [edi+164]
	mov ecx, DWORD PTR [edi+180]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+164], eax
	mov DWORD PTR [edi+180], ecx
	mov eax, DWORD PTR [edi+168]
	mov ecx, DWORD PTR [edi+184]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+168], eax
	mov DWORD PTR [edi+184], ecx
	mov eax, DWORD PTR [edi+60]
	mov ecx, DWORD PTR [edi+68]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+60], eax
	mov DWORD PTR [edi+68], ecx
	mov eax, DWORD PTR [edi+64]
	mov ecx, DWORD PTR [edi+72]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+64], eax
	mov DWORD PTR [edi+72], ecx
	mov eax, DWORD PTR [edi+76]
	mov ecx, DWORD PTR [edi+84]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+76], eax
	mov DWORD PTR [edi+84], ecx
	mov eax, DWORD PTR [edi+80]
	mov ecx, DWORD PTR [edi+88]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+80], eax
	mov DWORD PTR [edi+88], ecx
	mov eax, DWORD PTR [edi+92]
	mov ecx, DWORD PTR [edi+100]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+92], eax
	mov DWORD PTR [edi+100], ecx
	mov eax, DWORD PTR [edi+96]
	mov ecx, DWORD PTR [edi+104]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+96], eax
	mov DWORD PTR [edi+104], ecx
	mov eax, DWORD PTR [edi+108]
	mov ecx, DWORD PTR [edi+116]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+108], eax
	mov DWORD PTR [edi+116], ecx
	mov eax, DWORD PTR [edi+112]
	mov ecx, DWORD PTR [edi+120]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+112], eax
	mov DWORD PTR [edi+120], ecx
	mov eax, DWORD PTR [edi+124]
	mov ecx, DWORD PTR [edi+132]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+124], eax
	mov DWORD PTR [edi+132], ecx
	mov eax, DWORD PTR [edi+128]
	mov ecx, DWORD PTR [edi+136]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+128], eax
	mov DWORD PTR [edi+136], ecx
	mov eax, DWORD PTR [edi+140]
	mov ecx, DWORD PTR [edi+148]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+140], eax
	mov DWORD PTR [edi+148], ecx
	mov eax, DWORD PTR [edi+144]
	mov ecx, DWORD PTR [edi+152]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+144], eax
	mov DWORD PTR [edi+152], ecx
	mov eax, DWORD PTR [edi+156]
	mov ecx, DWORD PTR [edi+164]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+156], eax
	mov DWORD PTR [edi+164], ecx
	mov eax, DWORD PTR [edi+160]
	mov ecx, DWORD PTR [edi+168]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+160], eax
	mov DWORD PTR [edi+168], ecx
	mov eax, DWORD PTR [edi+172]
	mov ecx, DWORD PTR [edi+180]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+172], eax
	mov DWORD PTR [edi+180], ecx
	mov eax, DWORD PTR [edi+176]
	mov ecx, DWORD PTR [edi+184]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+176], eax
	mov DWORD PTR [edi+184], ecx
	mov eax, DWORD PTR [edi+60]
	mov ecx, DWORD PTR [edi+64]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+60], eax
	mov DWORD PTR [edi+64], ecx
	mov eax, DWORD PTR [edi+68]
	mov ecx, DWORD PTR [edi+72]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+68], eax
	mov DWORD PTR [edi+72], ecx
	mov eax, DWORD PTR [edi+76]
	mov ecx, DWORD PTR [edi+80]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+76], eax
	mov DWORD PTR [edi+80], ecx
	mov eax, DWORD PTR [edi+84]
	mov ecx, DWORD PTR [edi+88]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+84], eax
	mov DWORD PTR [edi+88], ecx
	mov eax, DWORD PTR [edi+92]
	mov ecx, DWORD PTR [edi+96]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+92], eax
	mov DWORD PTR [edi+96], ecx
	mov eax, DWORD PTR [edi+100]
	mov ecx, DWORD PTR [edi+104]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+100], eax
	mov DWORD PTR [edi+104], ecx
	mov eax, DWORD PTR [edi+108]
	mov ecx, DWORD PTR [edi+112]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+108], eax
	mov DWORD PTR [edi+112], ecx
	mov eax, DWORD PTR [edi+116]
	mov ecx, DWORD PTR [edi+120]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+116], eax
	mov DWORD PTR [edi+120], ecx
	mov eax, DWORD PTR [edi+124]
	mov ecx, DWORD PTR [edi+128]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+124], eax
	mov DWORD PTR [edi+128], ecx
	mov eax, DWORD PTR [edi+132]
	mov ecx, DWORD PTR [edi+136]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+132], eax
	mov DWORD PTR [edi+136], ecx
	mov eax, DWORD PTR [edi+140]
	mov ecx, DWORD PTR [edi+144]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+140], eax
	mov DWORD PTR [edi+144], ecx
	mov eax, DWORD PTR [edi+148]
	mov ecx, DWORD PTR [edi+152]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+148], eax
	mov DWORD PTR [edi+152], ecx
	mov eax, DWORD PTR [edi+156]
	mov ecx, DWORD PTR [edi+160]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+156], eax
	mov DWORD PTR [edi+160], ecx
	mov eax, DWORD PTR [edi+164]
	mov ecx, DWORD PTR [edi+168]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+164], eax
	mov DWORD PTR [edi+168], ecx
	mov eax, DWORD PTR [edi+172]
	mov ecx, DWORD PTR [edi+176]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+172], eax
	mov DWORD PTR [edi+176], ecx
	mov eax, DWORD PTR [edi+180]
	mov ecx, DWORD PTR [edi+184]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+180], eax
	mov DWORD PTR [edi+184], ecx
	mov eax, DWORD PTR [edi+188]
	mov ecx, DWORD PTR [edi+252]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+188], eax
	mov DWORD PTR [edi+252], ecx
	mov eax, DWORD PTR [edi+192]
	mov ecx, DWORD PTR [edi+256]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+192], eax
	mov DWORD PTR [edi+256], ecx
	mov eax, DWORD PTR [edi+196]
	mov ecx, DWORD PTR [edi+260]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+196], eax
	mov DWORD PTR [edi+260], ecx
	mov eax, DWORD PTR [edi+200]
	mov ecx, DWORD PTR [edi+264]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+200], eax
	mov DWORD PTR [edi+264], ecx
	mov eax, DWORD PTR [edi+204]
	mov ecx, DWORD PTR [edi+268]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+204], eax
	mov DWORD PTR [edi+268], ecx
	mov eax, DWORD PTR [edi+208]
	mov ecx, DWORD PTR [edi+272]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+208], eax
	mov DWORD PTR [edi+272], ecx
	mov eax, DWORD PTR [edi+212]
	mov ecx, DWORD PTR [edi+276]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+212], eax
	mov DWORD PTR [edi+276], ecx
	mov eax, DWORD PTR [edi+216]
	mov ecx, DWORD PTR [edi+280]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+216], eax
	mov DWORD PTR [edi+280], ecx
	mov eax, DWORD PTR [edi+220]
	mov ecx, DWORD PTR [edi+284]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+220], eax
	mov DWORD PTR [edi+284], ecx
	mov eax, DWORD PTR [edi+224]
	mov ecx, DWORD PTR [edi+288]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+224], eax
	mov DWORD PTR [edi+288], ecx
	mov eax, DWORD PTR [edi+228]
	mov ecx, DWORD PTR [edi+292]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+228], eax
	mov DWORD PTR [edi+292], ecx
	mov eax, DWORD PTR [edi+232]
	mov ecx, DWORD PTR [edi+296]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+232], eax
	mov DWORD PTR [edi+296], ecx
	mov eax, DWORD PTR [edi+236]
	mov ecx, DWORD PTR [edi+300]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+236], eax
	mov DWORD PTR [edi+300], ecx
	mov eax, DWORD PTR [edi+240]
	mov ecx, DWORD PTR [edi+304]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+240], eax
	mov DWORD PTR [edi+304], ecx
	mov eax, DWORD PTR [edi+244]
	mov ecx, DWORD PTR [edi+308]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+244], eax
	mov DWORD PTR [edi+308], ecx
	mov eax, DWORD PTR [edi+248]
	mov ecx, DWORD PTR [edi+312]
	mov edx, eax
	shr edx, 16
	xor edx, ecx
	and edx, 65535
	xor ecx, edx
	ror edx, 16
	xor eax, edx
	mov DWORD PTR [edi+248], eax
	mov DWORD PTR [edi+312], ecx
	mov eax, DWORD PTR [edi+188]
	mov ecx, DWORD PTR [edi+220]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+188], eax
	mov DWORD PTR [edi+220], ecx
	mov eax, DWORD PTR [edi+192]
	mov ecx, DWORD PTR [edi+224]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+192], eax
	mov DWORD PTR [edi+224], ecx
	mov eax, DWORD PTR [edi+196]
	mov ecx, DWORD PTR [edi+228]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+196], eax
	mov DWORD PTR [edi+228], ecx
	mov eax, DWORD PTR [edi+200]
	mov ecx, DWORD PTR [edi+232]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+200], eax
	mov DWORD PTR [edi+232], ecx
	mov eax, DWORD PTR [edi+204]
	mov ecx, DWORD PTR [edi+236]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+204], eax
	mov DWORD PTR [edi+236], ecx
	mov eax, DWORD PTR [edi+208]
	mov ecx, DWORD PTR [edi+240]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+208], eax
	mov DWORD PTR [edi+240], ecx
	mov eax, DWORD PTR [edi+212]
	mov ecx, DWORD PTR [edi+244]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+212], eax
	mov DWORD PTR [edi+244], ecx
	mov eax, DWORD PTR [edi+216]
	mov ecx, DWORD PTR [edi+248]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+216], eax
	mov DWORD PTR [edi+248], ecx
	mov eax, DWORD PTR [edi+252]
	mov ecx, DWORD PTR [edi+284]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+252], eax
	mov DWORD PTR [edi+284], ecx
	mov eax, DWORD PTR [edi+256]
	mov ecx, DWORD PTR [edi+288]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+256], eax
	mov DWORD PTR [edi+288], ecx
	mov eax, DWORD PTR [edi+260]
	mov ecx, DWORD PTR [edi+292]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+260], eax
	mov DWORD PTR [edi+292], ecx
	mov eax, DWORD PTR [edi+264]
	mov ecx, DWORD PTR [edi+296]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+264], eax
	mov DWORD PTR [edi+296], ecx
	mov eax, DWORD PTR [edi+268]
	mov ecx, DWORD PTR [edi+300]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+268], eax
	mov DWORD PTR [edi+300], ecx
	mov eax, DWORD PTR [edi+272]
	mov ecx, DWORD PTR [edi+304]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+272], eax
	mov DWORD PTR [edi+304], ecx
	mov eax, DWORD PTR [edi+276]
	mov ecx, DWORD PTR [edi+308]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+276], eax
	mov DWORD PTR [edi+308], ecx
	mov eax, DWORD PTR [edi+280]
	mov ecx, DWORD PTR [edi+312]
	mov edx, eax
	shr edx, 8
	xor edx, ecx
	and edx, 16711935
	xor ecx, edx
	ror edx, 24
	xor eax, edx
	mov DWORD PTR [edi+280], eax
	mov DWORD PTR [edi+312], ecx
	mov eax, DWORD PTR [edi+188]
	mov ecx, DWORD PTR [edi+204]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+188], eax
	mov DWORD PTR [edi+204], ecx
	mov eax, DWORD PTR [edi+192]
	mov ecx, DWORD PTR [edi+208]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+192], eax
	mov DWORD PTR [edi+208], ecx
	mov eax, DWORD PTR [edi+196]
	mov ecx, DWORD PTR [edi+212]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+196], eax
	mov DWORD PTR [edi+212], ecx
	mov eax, DWORD PTR [edi+200]
	mov ecx, DWORD PTR [edi+216]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+200], eax
	mov DWORD PTR [edi+216], ecx
	mov eax, DWORD PTR [edi+220]
	mov ecx, DWORD PTR [edi+236]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+220], eax
	mov DWORD PTR [edi+236], ecx
	mov eax, DWORD PTR [edi+224]
	mov ecx, DWORD PTR [edi+240]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+224], eax
	mov DWORD PTR [edi+240], ecx
	mov eax, DWORD PTR [edi+228]
	mov ecx, DWORD PTR [edi+244]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+228], eax
	mov DWORD PTR [edi+244], ecx
	mov eax, DWORD PTR [edi+232]
	mov ecx, DWORD PTR [edi+248]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+232], eax
	mov DWORD PTR [edi+248], ecx
	mov eax, DWORD PTR [edi+252]
	mov ecx, DWORD PTR [edi+268]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+252], eax
	mov DWORD PTR [edi+268], ecx
	mov eax, DWORD PTR [edi+256]
	mov ecx, DWORD PTR [edi+272]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+256], eax
	mov DWORD PTR [edi+272], ecx
	mov eax, DWORD PTR [edi+260]
	mov ecx, DWORD PTR [edi+276]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+260], eax
	mov DWORD PTR [edi+276], ecx
	mov eax, DWORD PTR [edi+264]
	mov ecx, DWORD PTR [edi+280]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+264], eax
	mov DWORD PTR [edi+280], ecx
	mov eax, DWORD PTR [edi+284]
	mov ecx, DWORD PTR [edi+300]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+284], eax
	mov DWORD PTR [edi+300], ecx
	mov eax, DWORD PTR [edi+288]
	mov ecx, DWORD PTR [edi+304]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+288], eax
	mov DWORD PTR [edi+304], ecx
	mov eax, DWORD PTR [edi+292]
	mov ecx, DWORD PTR [edi+308]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+292], eax
	mov DWORD PTR [edi+308], ecx
	mov eax, DWORD PTR [edi+296]
	mov ecx, DWORD PTR [edi+312]
	mov edx, eax
	shr edx, 4
	xor edx, ecx
	and edx, 252645135
	xor ecx, edx
	ror edx, 28
	xor eax, edx
	mov DWORD PTR [edi+296], eax
	mov DWORD PTR [edi+312], ecx
	mov eax, DWORD PTR [edi+188]
	mov ecx, DWORD PTR [edi+196]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+188], eax
	mov DWORD PTR [edi+196], ecx
	mov eax, DWORD PTR [edi+192]
	mov ecx, DWORD PTR [edi+200]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+192], eax
	mov DWORD PTR [edi+200], ecx
	mov eax, DWORD PTR [edi+204]
	mov ecx, DWORD PTR [edi+212]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+204], eax
	mov DWORD PTR [edi+212], ecx
	mov eax, DWORD PTR [edi+208]
	mov ecx, DWORD PTR [edi+216]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+208], eax
	mov DWORD PTR [edi+216], ecx
	mov eax, DWORD PTR [edi+220]
	mov ecx, DWORD PTR [edi+228]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+220], eax
	mov DWORD PTR [edi+228], ecx
	mov eax, DWORD PTR [edi+224]
	mov ecx, DWORD PTR [edi+232]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+224], eax
	mov DWORD PTR [edi+232], ecx
	mov eax, DWORD PTR [edi+236]
	mov ecx, DWORD PTR [edi+244]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+236], eax
	mov DWORD PTR [edi+244], ecx
	mov eax, DWORD PTR [edi+240]
	mov ecx, DWORD PTR [edi+248]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+240], eax
	mov DWORD PTR [edi+248], ecx
	mov eax, DWORD PTR [edi+252]
	mov ecx, DWORD PTR [edi+260]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+252], eax
	mov DWORD PTR [edi+260], ecx
	mov eax, DWORD PTR [edi+256]
	mov ecx, DWORD PTR [edi+264]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+256], eax
	mov DWORD PTR [edi+264], ecx
	mov eax, DWORD PTR [edi+268]
	mov ecx, DWORD PTR [edi+276]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+268], eax
	mov DWORD PTR [edi+276], ecx
	mov eax, DWORD PTR [edi+272]
	mov ecx, DWORD PTR [edi+280]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+272], eax
	mov DWORD PTR [edi+280], ecx
	mov eax, DWORD PTR [edi+284]
	mov ecx, DWORD PTR [edi+292]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+284], eax
	mov DWORD PTR [edi+292], ecx
	mov eax, DWORD PTR [edi+288]
	mov ecx, DWORD PTR [edi+296]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+288], eax
	mov DWORD PTR [edi+296], ecx
	mov eax, DWORD PTR [edi+300]
	mov ecx, DWORD PTR [edi+308]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+300], eax
	mov DWORD PTR [edi+308], ecx
	mov eax, DWORD PTR [edi+304]
	mov ecx, DWORD PTR [edi+312]
	mov edx, eax
	shr edx, 2
	xor edx, ecx
	and edx, 858993459
	xor ecx, edx
	ror edx, 30
	xor eax, edx
	mov DWORD PTR [edi+304], eax
	mov DWORD PTR [edi+312], ecx
	mov eax, DWORD PTR [edi+188]
	mov ecx, DWORD PTR [edi+192]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+188], eax
	mov DWORD PTR [edi+192], ecx
	mov eax, DWORD PTR [edi+196]
	mov ecx, DWORD PTR [edi+200]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+196], eax
	mov DWORD PTR [edi+200], ecx
	mov eax, DWORD PTR [edi+204]
	mov ecx, DWORD PTR [edi+208]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+204], eax
	mov DWORD PTR [edi+208], ecx
	mov eax, DWORD PTR [edi+212]
	mov ecx, DWORD PTR [edi+216]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+212], eax
	mov DWORD PTR [edi+216], ecx
	mov eax, DWORD PTR [edi+220]
	mov ecx, DWORD PTR [edi+224]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+220], eax
	mov DWORD PTR [edi+224], ecx
	mov eax, DWORD PTR [edi+228]
	mov ecx, DWORD PTR [edi+232]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+228], eax
	mov DWORD PTR [edi+232], ecx
	mov eax, DWORD PTR [edi+236]
	mov ecx, DWORD PTR [edi+240]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+236], eax
	mov DWORD PTR [edi+240], ecx
	mov eax, DWORD PTR [edi+244]
	mov ecx, DWORD PTR [edi+248]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+244], eax
	mov DWORD PTR [edi+248], ecx
	mov eax, DWORD PTR [edi+252]
	mov ecx, DWORD PTR [edi+256]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+252], eax
	mov DWORD PTR [edi+256], ecx
	mov eax, DWORD PTR [edi+260]
	mov ecx, DWORD PTR [edi+264]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+260], eax
	mov DWORD PTR [edi+264], ecx
	mov eax, DWORD PTR [edi+268]
	mov ecx, DWORD PTR [edi+272]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+268], eax
	mov DWORD PTR [edi+272], ecx
	mov eax, DWORD PTR [edi+276]
	mov ecx, DWORD PTR [edi+280]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+276], eax
	mov DWORD PTR [edi+280], ecx
	mov eax, DWORD PTR [edi+284]
	mov ecx, DWORD PTR [edi+288]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+284], eax
	mov DWORD PTR [edi+288], ecx
	mov eax, DWORD PTR [edi+292]
	mov ecx, DWORD PTR [edi+296]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+292], eax
	mov DWORD PTR [edi+296], ecx
	mov eax, DWORD PTR [edi+300]
	mov ecx, DWORD PTR [edi+304]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+300], eax
	mov DWORD PTR [edi+304], ecx
	mov eax, DWORD PTR [edi+308]
	mov ecx, DWORD PTR [edi+312]
	mov edx, eax
	shr edx, 1
	xor edx, ecx
	and edx, 1431655765
	xor ecx, edx
	ror edx, 31
	xor eax, edx
	mov DWORD PTR [edi+308], eax
	mov DWORD PTR [edi+312], ecx
	ret
	.p2align 6
