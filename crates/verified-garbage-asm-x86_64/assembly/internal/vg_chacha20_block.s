// The functions of `src/internal/vg_chacha20_block.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_block:
	mov QWORD PTR [rsi+144], rbx
	mov QWORD PTR [rsi+160], r12
	mov QWORD PTR [rsi+168], r13
	mov QWORD PTR [rsi+176], r14
	mov QWORD PTR [rsi+184], r15
	mov eax, DWORD PTR [rdi]
	mov DWORD PTR [rsi+64], eax
	mov eax, DWORD PTR [rdi+4]
	mov DWORD PTR [rsi+68], eax
	mov eax, DWORD PTR [rdi+8]
	mov DWORD PTR [rsi+72], eax
	mov eax, DWORD PTR [rdi+12]
	mov DWORD PTR [rsi+76], eax
	mov eax, DWORD PTR [rdi+16]
	mov DWORD PTR [rsi+80], eax
	mov eax, DWORD PTR [rdi+20]
	mov DWORD PTR [rsi+84], eax
	mov eax, DWORD PTR [rdi+24]
	mov DWORD PTR [rsi+88], eax
	mov eax, DWORD PTR [rdi+28]
	mov DWORD PTR [rsi+92], eax
	mov eax, DWORD PTR [rdi+32]
	mov DWORD PTR [rsi+96], eax
	mov eax, DWORD PTR [rdi+36]
	mov DWORD PTR [rsi+100], eax
	mov DWORD PTR [rsi+132], eax
	mov eax, DWORD PTR [rdi+40]
	mov DWORD PTR [rsi+104], eax
	mov DWORD PTR [rsi+136], eax
	mov eax, DWORD PTR [rdi+44]
	mov DWORD PTR [rsi+108], eax
	mov DWORD PTR [rsi+140], eax
	mov eax, DWORD PTR [rdi+48]
	mov DWORD PTR [rsi+112], eax
	mov eax, DWORD PTR [rdi+52]
	mov DWORD PTR [rsi+116], eax
	mov eax, DWORD PTR [rdi+56]
	mov DWORD PTR [rsi+120], eax
	mov eax, DWORD PTR [rdi+60]
	mov DWORD PTR [rsi+124], eax
	mov eax, DWORD PTR [rsi+64]
	mov ebx, DWORD PTR [rsi+68]
	mov ecx, DWORD PTR [rsi+72]
	mov edx, DWORD PTR [rsi+76]
	mov edi, DWORD PTR [rsi+80]
	mov r15d, DWORD PTR [rsi+84]
	mov r8d, DWORD PTR [rsi+88]
	mov r9d, DWORD PTR [rsi+92]
	mov r14d, DWORD PTR [rsi+96]
	mov r10d, DWORD PTR [rsi+112]
	mov r11d, DWORD PTR [rsi+116]
	mov r12d, DWORD PTR [rsi+120]
	mov r13d, DWORD PTR [rsi+124]
	add eax, edi
	xor r10d, eax
	ror r10d, 16
	add r14d, r10d
	xor edi, r14d
	ror edi, 20
	add eax, edi
	xor r10d, eax
	ror r10d, 24
	add r14d, r10d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 16
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 20
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 24
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+136]
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 16
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 20
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 24
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add edx, r9d
	xor r13d, edx
	ror r13d, 16
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 20
	add edx, r9d
	xor r13d, edx
	ror r13d, 24
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+136]
	add eax, r15d
	xor r13d, eax
	ror r13d, 16
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 20
	add eax, r15d
	xor r13d, eax
	ror r13d, 24
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 16
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 20
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 24
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+128]
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 16
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 20
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 24
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add edx, edi
	xor r12d, edx
	ror r12d, 16
	add r14d, r12d
	xor edi, r14d
	ror edi, 20
	add edx, edi
	xor r12d, edx
	ror r12d, 24
	add r14d, r12d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+128]
	add eax, edi
	xor r10d, eax
	ror r10d, 16
	add r14d, r10d
	xor edi, r14d
	ror edi, 20
	add eax, edi
	xor r10d, eax
	ror r10d, 24
	add r14d, r10d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 16
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 20
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 24
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+136]
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 16
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 20
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 24
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add edx, r9d
	xor r13d, edx
	ror r13d, 16
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 20
	add edx, r9d
	xor r13d, edx
	ror r13d, 24
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+136]
	add eax, r15d
	xor r13d, eax
	ror r13d, 16
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 20
	add eax, r15d
	xor r13d, eax
	ror r13d, 24
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 16
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 20
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 24
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+128]
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 16
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 20
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 24
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add edx, edi
	xor r12d, edx
	ror r12d, 16
	add r14d, r12d
	xor edi, r14d
	ror edi, 20
	add edx, edi
	xor r12d, edx
	ror r12d, 24
	add r14d, r12d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+128]
	add eax, edi
	xor r10d, eax
	ror r10d, 16
	add r14d, r10d
	xor edi, r14d
	ror edi, 20
	add eax, edi
	xor r10d, eax
	ror r10d, 24
	add r14d, r10d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 16
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 20
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 24
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+136]
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 16
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 20
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 24
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add edx, r9d
	xor r13d, edx
	ror r13d, 16
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 20
	add edx, r9d
	xor r13d, edx
	ror r13d, 24
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+136]
	add eax, r15d
	xor r13d, eax
	ror r13d, 16
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 20
	add eax, r15d
	xor r13d, eax
	ror r13d, 24
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 16
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 20
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 24
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+128]
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 16
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 20
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 24
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add edx, edi
	xor r12d, edx
	ror r12d, 16
	add r14d, r12d
	xor edi, r14d
	ror edi, 20
	add edx, edi
	xor r12d, edx
	ror r12d, 24
	add r14d, r12d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+128]
	add eax, edi
	xor r10d, eax
	ror r10d, 16
	add r14d, r10d
	xor edi, r14d
	ror edi, 20
	add eax, edi
	xor r10d, eax
	ror r10d, 24
	add r14d, r10d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 16
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 20
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 24
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+136]
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 16
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 20
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 24
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add edx, r9d
	xor r13d, edx
	ror r13d, 16
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 20
	add edx, r9d
	xor r13d, edx
	ror r13d, 24
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+136]
	add eax, r15d
	xor r13d, eax
	ror r13d, 16
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 20
	add eax, r15d
	xor r13d, eax
	ror r13d, 24
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 16
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 20
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 24
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+128]
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 16
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 20
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 24
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add edx, edi
	xor r12d, edx
	ror r12d, 16
	add r14d, r12d
	xor edi, r14d
	ror edi, 20
	add edx, edi
	xor r12d, edx
	ror r12d, 24
	add r14d, r12d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+128]
	add eax, edi
	xor r10d, eax
	ror r10d, 16
	add r14d, r10d
	xor edi, r14d
	ror edi, 20
	add eax, edi
	xor r10d, eax
	ror r10d, 24
	add r14d, r10d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 16
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 20
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 24
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+136]
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 16
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 20
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 24
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add edx, r9d
	xor r13d, edx
	ror r13d, 16
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 20
	add edx, r9d
	xor r13d, edx
	ror r13d, 24
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+136]
	add eax, r15d
	xor r13d, eax
	ror r13d, 16
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 20
	add eax, r15d
	xor r13d, eax
	ror r13d, 24
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 16
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 20
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 24
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+128]
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 16
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 20
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 24
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add edx, edi
	xor r12d, edx
	ror r12d, 16
	add r14d, r12d
	xor edi, r14d
	ror edi, 20
	add edx, edi
	xor r12d, edx
	ror r12d, 24
	add r14d, r12d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+128]
	add eax, edi
	xor r10d, eax
	ror r10d, 16
	add r14d, r10d
	xor edi, r14d
	ror edi, 20
	add eax, edi
	xor r10d, eax
	ror r10d, 24
	add r14d, r10d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 16
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 20
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 24
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+136]
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 16
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 20
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 24
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add edx, r9d
	xor r13d, edx
	ror r13d, 16
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 20
	add edx, r9d
	xor r13d, edx
	ror r13d, 24
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+136]
	add eax, r15d
	xor r13d, eax
	ror r13d, 16
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 20
	add eax, r15d
	xor r13d, eax
	ror r13d, 24
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 16
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 20
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 24
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+128]
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 16
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 20
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 24
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add edx, edi
	xor r12d, edx
	ror r12d, 16
	add r14d, r12d
	xor edi, r14d
	ror edi, 20
	add edx, edi
	xor r12d, edx
	ror r12d, 24
	add r14d, r12d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+128]
	add eax, edi
	xor r10d, eax
	ror r10d, 16
	add r14d, r10d
	xor edi, r14d
	ror edi, 20
	add eax, edi
	xor r10d, eax
	ror r10d, 24
	add r14d, r10d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 16
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 20
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 24
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+136]
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 16
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 20
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 24
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add edx, r9d
	xor r13d, edx
	ror r13d, 16
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 20
	add edx, r9d
	xor r13d, edx
	ror r13d, 24
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+136]
	add eax, r15d
	xor r13d, eax
	ror r13d, 16
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 20
	add eax, r15d
	xor r13d, eax
	ror r13d, 24
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 16
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 20
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 24
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+128]
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 16
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 20
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 24
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add edx, edi
	xor r12d, edx
	ror r12d, 16
	add r14d, r12d
	xor edi, r14d
	ror edi, 20
	add edx, edi
	xor r12d, edx
	ror r12d, 24
	add r14d, r12d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+128]
	add eax, edi
	xor r10d, eax
	ror r10d, 16
	add r14d, r10d
	xor edi, r14d
	ror edi, 20
	add eax, edi
	xor r10d, eax
	ror r10d, 24
	add r14d, r10d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 16
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 20
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 24
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+136]
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 16
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 20
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 24
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add edx, r9d
	xor r13d, edx
	ror r13d, 16
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 20
	add edx, r9d
	xor r13d, edx
	ror r13d, 24
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+136]
	add eax, r15d
	xor r13d, eax
	ror r13d, 16
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 20
	add eax, r15d
	xor r13d, eax
	ror r13d, 24
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 16
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 20
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 24
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+128]
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 16
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 20
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 24
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add edx, edi
	xor r12d, edx
	ror r12d, 16
	add r14d, r12d
	xor edi, r14d
	ror edi, 20
	add edx, edi
	xor r12d, edx
	ror r12d, 24
	add r14d, r12d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+128]
	add eax, edi
	xor r10d, eax
	ror r10d, 16
	add r14d, r10d
	xor edi, r14d
	ror edi, 20
	add eax, edi
	xor r10d, eax
	ror r10d, 24
	add r14d, r10d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 16
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 20
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 24
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+136]
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 16
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 20
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 24
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add edx, r9d
	xor r13d, edx
	ror r13d, 16
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 20
	add edx, r9d
	xor r13d, edx
	ror r13d, 24
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+136]
	add eax, r15d
	xor r13d, eax
	ror r13d, 16
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 20
	add eax, r15d
	xor r13d, eax
	ror r13d, 24
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 16
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 20
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 24
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+128]
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 16
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 20
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 24
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add edx, edi
	xor r12d, edx
	ror r12d, 16
	add r14d, r12d
	xor edi, r14d
	ror edi, 20
	add edx, edi
	xor r12d, edx
	ror r12d, 24
	add r14d, r12d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+128]
	add eax, edi
	xor r10d, eax
	ror r10d, 16
	add r14d, r10d
	xor edi, r14d
	ror edi, 20
	add eax, edi
	xor r10d, eax
	ror r10d, 24
	add r14d, r10d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 16
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 20
	add ebx, r15d
	xor r11d, ebx
	ror r11d, 24
	add r14d, r11d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+136]
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 16
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 20
	add ecx, r8d
	xor r12d, ecx
	ror r12d, 24
	add r14d, r12d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add edx, r9d
	xor r13d, edx
	ror r13d, 16
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 20
	add edx, r9d
	xor r13d, edx
	ror r13d, 24
	add r14d, r13d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+136]
	add eax, r15d
	xor r13d, eax
	ror r13d, 16
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 20
	add eax, r15d
	xor r13d, eax
	ror r13d, 24
	add r14d, r13d
	xor r15d, r14d
	ror r15d, 25
	mov DWORD PTR [rsi+136], r14d
	mov r14d, DWORD PTR [rsi+140]
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 16
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 20
	add ebx, r8d
	xor r10d, ebx
	ror r10d, 24
	add r14d, r10d
	xor r8d, r14d
	ror r8d, 25
	mov DWORD PTR [rsi+140], r14d
	mov r14d, DWORD PTR [rsi+128]
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 16
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 20
	add ecx, r9d
	xor r11d, ecx
	ror r11d, 24
	add r14d, r11d
	xor r9d, r14d
	ror r9d, 25
	mov DWORD PTR [rsi+128], r14d
	mov r14d, DWORD PTR [rsi+132]
	add edx, edi
	xor r12d, edx
	ror r12d, 16
	add r14d, r12d
	xor edi, r14d
	ror edi, 20
	add edx, edi
	xor r12d, edx
	ror r12d, 24
	add r14d, r12d
	xor edi, r14d
	ror edi, 25
	mov DWORD PTR [rsi+132], r14d
	mov r14d, DWORD PTR [rsi+128]
	mov DWORD PTR [rsi], eax
	mov DWORD PTR [rsi+4], ebx
	mov DWORD PTR [rsi+8], ecx
	mov DWORD PTR [rsi+12], edx
	mov DWORD PTR [rsi+16], edi
	mov DWORD PTR [rsi+20], r15d
	mov DWORD PTR [rsi+24], r8d
	mov DWORD PTR [rsi+28], r9d
	mov DWORD PTR [rsi+32], r14d
	mov eax, DWORD PTR [rsi+132]
	mov DWORD PTR [rsi+36], eax
	mov eax, DWORD PTR [rsi+136]
	mov DWORD PTR [rsi+40], eax
	mov eax, DWORD PTR [rsi+140]
	mov DWORD PTR [rsi+44], eax
	mov DWORD PTR [rsi+48], r10d
	mov DWORD PTR [rsi+52], r11d
	mov DWORD PTR [rsi+56], r12d
	mov DWORD PTR [rsi+60], r13d
	mov eax, DWORD PTR [rsi]
	add eax, DWORD PTR [rsi+64]
	mov DWORD PTR [rsi], eax
	mov eax, DWORD PTR [rsi+4]
	add eax, DWORD PTR [rsi+68]
	mov DWORD PTR [rsi+4], eax
	mov eax, DWORD PTR [rsi+8]
	add eax, DWORD PTR [rsi+72]
	mov DWORD PTR [rsi+8], eax
	mov eax, DWORD PTR [rsi+12]
	add eax, DWORD PTR [rsi+76]
	mov DWORD PTR [rsi+12], eax
	mov eax, DWORD PTR [rsi+16]
	add eax, DWORD PTR [rsi+80]
	mov DWORD PTR [rsi+16], eax
	mov eax, DWORD PTR [rsi+20]
	add eax, DWORD PTR [rsi+84]
	mov DWORD PTR [rsi+20], eax
	mov eax, DWORD PTR [rsi+24]
	add eax, DWORD PTR [rsi+88]
	mov DWORD PTR [rsi+24], eax
	mov eax, DWORD PTR [rsi+28]
	add eax, DWORD PTR [rsi+92]
	mov DWORD PTR [rsi+28], eax
	mov eax, DWORD PTR [rsi+32]
	add eax, DWORD PTR [rsi+96]
	mov DWORD PTR [rsi+32], eax
	mov eax, DWORD PTR [rsi+36]
	add eax, DWORD PTR [rsi+100]
	mov DWORD PTR [rsi+36], eax
	mov eax, DWORD PTR [rsi+40]
	add eax, DWORD PTR [rsi+104]
	mov DWORD PTR [rsi+40], eax
	mov eax, DWORD PTR [rsi+44]
	add eax, DWORD PTR [rsi+108]
	mov DWORD PTR [rsi+44], eax
	mov eax, DWORD PTR [rsi+48]
	add eax, DWORD PTR [rsi+112]
	mov DWORD PTR [rsi+48], eax
	mov eax, DWORD PTR [rsi+52]
	add eax, DWORD PTR [rsi+116]
	mov DWORD PTR [rsi+52], eax
	mov eax, DWORD PTR [rsi+56]
	add eax, DWORD PTR [rsi+120]
	mov DWORD PTR [rsi+56], eax
	mov eax, DWORD PTR [rsi+60]
	add eax, DWORD PTR [rsi+124]
	mov DWORD PTR [rsi+60], eax
	mov rbx, QWORD PTR [rsi+144]
	mov r12, QWORD PTR [rsi+160]
	mov r13, QWORD PTR [rsi+168]
	mov r14, QWORD PTR [rsi+176]
	mov r15, QWORD PTR [rsi+184]
	ret
	.p2align 6
