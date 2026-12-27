// The functions of `src/internal/vg_dsa_pow_3_5.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_pow_3_5:
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [eax+8], ebx
	mov DWORD PTR [eax+12], esi
	mov DWORD PTR [eax+16], ebp
	mov DWORD PTR [eax+20], edi
	mov edi, eax
	mov ebx, DWORD PTR [edi+64]
	mov ecx, ebx
	mov eax, ebx
	mul ecx
	mov edx, 2
	sub edx, eax
	mov eax, ecx
	mul edx
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov edx, 2
	sub edx, eax
	mov eax, ecx
	mul edx
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov edx, 2
	sub edx, eax
	mov eax, ecx
	mul edx
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov edx, 2
	sub edx, eax
	mov eax, ecx
	mul edx
	mov ecx, eax
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi], eax
	mov eax, 0
	mov edx, edi
	sub edx, 24
20:
	mov DWORD PTR [edx+256], eax
	add edx, 4
	cmp edx, edi
	jne 20b
	mov eax, 1
	mov DWORD PTR [edi+232], eax
	mov eax, DWORD PTR [edi+84]
	shr eax, 31
	cmp eax, 1
	je 21f
	mov eax, 0
	mov edx, edi
	sub edx, 24
23:
	mov DWORD PTR [edx+312], eax
	add edx, 4
	cmp edx, edi
	jne 23b
	mov eax, 1
	mov DWORD PTR [edi+288], eax
	mov esi, 195
24:
	mov ecx, 0
	mov edx, edi
	sub edx, 24
25:
	mov eax, DWORD PTR [edx+312]
	add ecx, ecx
	adc eax, DWORD PTR [edx+312]
	mov DWORD PTR [edx+200], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 25b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+200], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
26:
	mov eax, DWORD PTR [edx+200]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+88]
	mov DWORD PTR [edx+144], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 26b
	mov eax, DWORD PTR [edi+200]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 24
27:
	mov eax, DWORD PTR [edx+144]
	xor eax, DWORD PTR [edx+200]
	and eax, ecx
	xor eax, DWORD PTR [edx+200]
	mov DWORD PTR [edx+312], eax
	add edx, 4
	cmp edx, edi
	jne 27b
	sub esi, 1
	cmp esi, 0
	jne 24b
	jmp 22f
21:
	mov eax, 0
	mov edx, edi
	sub edx, 24
28:
	mov DWORD PTR [edx+312], eax
	add edx, 4
	cmp edx, edi
	jne 28b
	mov eax, -2147483648
	mov DWORD PTR [edi+308], eax
	mov esi, 4
29:
	mov ecx, 0
	mov edx, edi
	sub edx, 24
210:
	mov eax, DWORD PTR [edx+312]
	add ecx, ecx
	adc eax, DWORD PTR [edx+312]
	mov DWORD PTR [edx+200], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 210b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+200], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 24
211:
	mov eax, DWORD PTR [edx+200]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+88]
	mov DWORD PTR [edx+144], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 211b
	mov eax, DWORD PTR [edi+200]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 24
212:
	mov eax, DWORD PTR [edx+144]
	xor eax, DWORD PTR [edx+200]
	and eax, ecx
	xor eax, DWORD PTR [edx+200]
	mov DWORD PTR [edx+312], eax
	add edx, 4
	cmp edx, edi
	jne 212b
	sub esi, 1
	cmp esi, 0
	jne 29b
22:
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 71
	mov DWORD PTR [esp+4], eax
	mov eax, 3
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 120
	mov DWORD PTR [esp+20], eax
	mov eax, 288
	mov DWORD PTR [esp+24], eax
	mov eax, 288
	mov DWORD PTR [esp+28], eax
	mov eax, 288
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 71
	mov DWORD PTR [esp+4], eax
	mov eax, 3
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 120
	mov DWORD PTR [esp+20], eax
	mov eax, 288
	mov DWORD PTR [esp+24], eax
	mov eax, 288
	mov DWORD PTR [esp+28], eax
	mov eax, 288
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 71
	mov DWORD PTR [esp+4], eax
	mov eax, 3
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 120
	mov DWORD PTR [esp+20], eax
	mov eax, 288
	mov DWORD PTR [esp+24], eax
	mov eax, 288
	mov DWORD PTR [esp+28], eax
	mov eax, 288
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 71
	mov DWORD PTR [esp+4], eax
	mov eax, 3
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 120
	mov DWORD PTR [esp+20], eax
	mov eax, 288
	mov DWORD PTR [esp+24], eax
	mov eax, 288
	mov DWORD PTR [esp+28], eax
	mov eax, 288
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 71
	mov DWORD PTR [esp+4], eax
	mov eax, 3
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 120
	mov DWORD PTR [esp+20], eax
	mov eax, 288
	mov DWORD PTR [esp+24], eax
	mov eax, 288
	mov DWORD PTR [esp+28], eax
	mov eax, 288
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 71
	mov DWORD PTR [esp+4], eax
	mov eax, 3
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 120
	mov DWORD PTR [esp+20], eax
	mov eax, 288
	mov DWORD PTR [esp+24], eax
	mov eax, 288
	mov DWORD PTR [esp+28], eax
	mov eax, 288
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 0
	mov edx, edi
	sub edx, 24
213:
	mov DWORD PTR [edx+480], eax
	add edx, 4
	cmp edx, edi
	jne 213b
	mov eax, 1
	mov DWORD PTR [edi+456], eax
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 71
	mov DWORD PTR [esp+4], eax
	mov eax, 3
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 120
	mov DWORD PTR [esp+20], eax
	mov eax, 400
	mov DWORD PTR [esp+24], eax
	mov eax, 288
	mov DWORD PTR [esp+28], eax
	mov eax, 456
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 71
	mov DWORD PTR [esp+4], eax
	mov eax, 3
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 120
	mov DWORD PTR [esp+20], eax
	mov eax, 344
	mov DWORD PTR [esp+24], eax
	mov eax, 344
	mov DWORD PTR [esp+28], eax
	mov eax, 288
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov esi, 160
214:
	mov ecx, DWORD PTR [edi+512]
	and ecx, 1
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+4], eax
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 71
	mov DWORD PTR [esp+4], eax
	mov eax, 3
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 120
	mov DWORD PTR [esp+20], eax
	mov eax, 456
	mov DWORD PTR [esp+24], eax
	mov eax, 400
	mov DWORD PTR [esp+28], eax
	mov eax, 344
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, DWORD PTR [edi+4]
	mov edx, edi
	sub edx, 24
215:
	mov eax, DWORD PTR [edx+480]
	xor eax, DWORD PTR [edx+424]
	and eax, ecx
	xor eax, DWORD PTR [edx+424]
	mov DWORD PTR [edx+424], eax
	add edx, 4
	cmp edx, edi
	jne 215b
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 71
	mov DWORD PTR [esp+4], eax
	mov eax, 3
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 120
	mov DWORD PTR [esp+20], eax
	mov eax, 344
	mov DWORD PTR [esp+24], eax
	mov eax, 344
	mov DWORD PTR [esp+28], eax
	mov eax, 344
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov edx, edi
	sub edx, 16
216:
	mov eax, DWORD PTR [edx+528]
	shr eax, 1
	mov DWORD PTR [edx+528], eax
	mov eax, DWORD PTR [edx+532]
	and eax, 1
	ror eax, 1
	add eax, DWORD PTR [edx+528]
	mov DWORD PTR [edx+528], eax
	add edx, 4
	cmp edx, edi
	jne 216b
	mov eax, 0
	and eax, 1
	ror eax, 1
	mov edx, DWORD PTR [edi+528]
	shr edx, 1
	add edx, eax
	mov DWORD PTR [edi+528], edx
	sub esi, 1
	cmp esi, 0
	jne 214b
	mov eax, 0
	mov edx, edi
	sub edx, 24
217:
	mov DWORD PTR [edx+480], eax
	add edx, 4
	cmp edx, edi
	jne 217b
	mov eax, 1
	mov DWORD PTR [edi+456], eax
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 71
	mov DWORD PTR [esp+4], eax
	mov eax, 3
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 120
	mov DWORD PTR [esp+20], eax
	mov eax, 400
	mov DWORD PTR [esp+24], eax
	mov eax, 400
	mov DWORD PTR [esp+28], eax
	mov eax, 456
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ebx, DWORD PTR [edi+8]
	mov esi, DWORD PTR [edi+12]
	mov ebp, DWORD PTR [edi+16]
	mov edi, DWORD PTR [edi+20]
	ret
	.p2align 6
