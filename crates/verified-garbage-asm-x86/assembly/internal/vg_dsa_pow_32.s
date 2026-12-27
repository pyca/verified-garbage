// The functions of `src/internal/vg_dsa_pow_32.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_pow_32:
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
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, ebx
	mul ecx
	mov ebp, 2
	sub ebp, eax
	mov eax, ecx
	mul ebp
	mov ecx, eax
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi], eax
	mov eax, 0
	mov edx, edi
	sub edx, 256
20:
	mov DWORD PTR [edx+1880], eax
	add edx, 4
	cmp edx, edi
	jne 20b
	mov eax, 1
	mov DWORD PTR [edi+1624], eax
	mov eax, DWORD PTR [edi+316]
	shr eax, 31
	cmp eax, 1
	je 21f
	mov eax, 0
	mov edx, edi
	sub edx, 256
23:
	mov DWORD PTR [edx+2400], eax
	add edx, 4
	cmp edx, edi
	jne 23b
	mov eax, 1
	mov DWORD PTR [edi+2144], eax
	mov esi, 2080
24:
	mov ecx, 0
	mov edx, edi
	sub edx, 256
25:
	mov eax, DWORD PTR [edx+2400]
	add ecx, ecx
	adc eax, DWORD PTR [edx+2400]
	mov DWORD PTR [edx+1360], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 25b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+1360], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
26:
	mov eax, DWORD PTR [edx+1360]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+320]
	mov DWORD PTR [edx+840], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 26b
	mov eax, DWORD PTR [edi+1360]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 256
27:
	mov eax, DWORD PTR [edx+840]
	xor eax, DWORD PTR [edx+1360]
	and eax, ecx
	xor eax, DWORD PTR [edx+1360]
	mov DWORD PTR [edx+2400], eax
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
	sub edx, 256
28:
	mov DWORD PTR [edx+2400], eax
	add edx, 4
	cmp edx, edi
	jne 28b
	mov eax, -2147483648
	mov DWORD PTR [edi+2396], eax
	mov esi, 33
29:
	mov ecx, 0
	mov edx, edi
	sub edx, 256
210:
	mov eax, DWORD PTR [edx+2400]
	add ecx, ecx
	adc eax, DWORD PTR [edx+2400]
	mov DWORD PTR [edx+1360], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 210b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+1360], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
211:
	mov eax, DWORD PTR [edx+1360]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+320]
	mov DWORD PTR [edx+840], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 211b
	mov eax, DWORD PTR [edi+1360]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 256
212:
	mov eax, DWORD PTR [edx+840]
	xor eax, DWORD PTR [edx+1360]
	and eax, ecx
	xor eax, DWORD PTR [edx+1360]
	mov DWORD PTR [edx+2400], eax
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
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov edx, edi
	sub edx, 256
213:
	mov eax, DWORD PTR [edx+2920]
	xor eax, DWORD PTR [edx+2920]
	and eax, ecx
	xor eax, DWORD PTR [edx+2920]
	mov DWORD PTR [edx+3960], eax
	add edx, 4
	cmp edx, edi
	jne 213b
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2664
	mov DWORD PTR [esp+24], eax
	mov eax, 2664
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3704
	mov DWORD PTR [esp+24], eax
	mov eax, 3704
	mov DWORD PTR [esp+28], eax
	mov eax, 2144
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, 0
	mov edx, edi
	sub edx, 256
214:
	mov DWORD PTR [edx+3440], eax
	add edx, 4
	cmp edx, edi
	jne 214b
	mov eax, 1
	mov DWORD PTR [edi+3184], eax
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3184
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 3184
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov edx, edi
	sub edx, 256
215:
	mov eax, DWORD PTR [edx+3440]
	xor eax, DWORD PTR [edx+3440]
	and eax, ecx
	xor eax, DWORD PTR [edx+3440]
	mov DWORD PTR [edx+1880], eax
	add edx, 4
	cmp edx, edi
	jne 215b
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 2144
	mov DWORD PTR [esp+24], eax
	mov eax, 2664
	mov DWORD PTR [esp+28], eax
	mov eax, 3704
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov edx, edi
	sub edx, 256
216:
	mov eax, DWORD PTR [edx+2400]
	xor eax, DWORD PTR [edx+2400]
	and eax, ecx
	xor eax, DWORD PTR [edx+2400]
	mov DWORD PTR [edx+2136], eax
	add edx, 4
	cmp edx, edi
	jne 216b
	mov ecx, 0
	mov edx, edi
	sub edx, 256
217:
	mov eax, DWORD PTR [edx+3960]
	xor eax, DWORD PTR [edx+3960]
	and eax, ecx
	xor eax, DWORD PTR [edx+3960]
	mov DWORD PTR [edx+2400], eax
	add edx, 4
	cmp edx, edi
	jne 217b
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3704
	mov DWORD PTR [esp+24], eax
	mov eax, 2144
	mov DWORD PTR [esp+28], eax
	mov eax, 2664
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov edx, edi
	sub edx, 256
218:
	mov eax, DWORD PTR [edx+3960]
	xor eax, DWORD PTR [edx+3960]
	and eax, ecx
	xor eax, DWORD PTR [edx+3960]
	mov DWORD PTR [edx+2400], eax
	add edx, 4
	cmp edx, edi
	jne 218b
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3704
	mov DWORD PTR [esp+24], eax
	mov eax, 3704
	mov DWORD PTR [esp+28], eax
	mov eax, 2664
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov edx, edi
	sub edx, 256
219:
	mov eax, DWORD PTR [edx+3960]
	xor eax, DWORD PTR [edx+3960]
	and eax, ecx
	xor eax, DWORD PTR [edx+3960]
	mov DWORD PTR [edx+2136], eax
	add edx, 4
	cmp edx, edi
	jne 219b
	mov esi, DWORD PTR [esp+8]
	add esi, esi
	add esi, esi
220:
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3184
	mov DWORD PTR [esp+24], eax
	mov eax, 3184
	mov DWORD PTR [esp+28], eax
	mov eax, 3184
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3184
	mov DWORD PTR [esp+24], eax
	mov eax, 3184
	mov DWORD PTR [esp+28], eax
	mov eax, 3184
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, DWORD PTR [esp+8]
	add eax, edi
	mov eax, DWORD PTR [eax+4220]
	shr eax, 30
	mov DWORD PTR [edi+4], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 256
221:
	mov eax, DWORD PTR [edx+1880]
	xor eax, DWORD PTR [edx+1880]
	and eax, ecx
	xor eax, DWORD PTR [edx+1880]
	mov DWORD PTR [edx+3960], eax
	add edx, 4
	cmp edx, edi
	jne 221b
	mov eax, DWORD PTR [edi+4]
	xor eax, 1
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov edx, edi
	sub edx, 256
222:
	mov eax, DWORD PTR [edx+2920]
	xor eax, DWORD PTR [edx+3960]
	and eax, ecx
	xor eax, DWORD PTR [edx+3960]
	mov DWORD PTR [edx+3960], eax
	add edx, 4
	cmp edx, edi
	jne 222b
	mov eax, DWORD PTR [edi+4]
	xor eax, 2
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov edx, edi
	sub edx, 256
223:
	mov eax, DWORD PTR [edx+2400]
	xor eax, DWORD PTR [edx+3960]
	and eax, ecx
	xor eax, DWORD PTR [edx+3960]
	mov DWORD PTR [edx+3960], eax
	add edx, 4
	cmp edx, edi
	jne 223b
	mov eax, DWORD PTR [edi+4]
	xor eax, 3
	sub eax, 1
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov edx, edi
	sub edx, 256
224:
	mov eax, DWORD PTR [edx+2136]
	xor eax, DWORD PTR [edx+3960]
	and eax, ecx
	xor eax, DWORD PTR [edx+3960]
	mov DWORD PTR [edx+3960], eax
	add edx, 4
	cmp edx, edi
	jne 224b
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3184
	mov DWORD PTR [esp+24], eax
	mov eax, 3184
	mov DWORD PTR [esp+28], eax
	mov eax, 3704
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov ebp, edi
	mov edx, edi
	add edx, DWORD PTR [esp+8]
225:
	mov eax, DWORD PTR [ebp+4224]
	mov ebx, eax
	shr ebx, 31
	add eax, eax
	add eax, ecx
	mov DWORD PTR [ebp+4224], eax
	mov ecx, ebx
	add ebp, 4
	cmp ebp, edx
	jne 225b
	mov ecx, 0
	mov ebp, edi
	mov edx, edi
	add edx, DWORD PTR [esp+8]
226:
	mov eax, DWORD PTR [ebp+4224]
	mov ebx, eax
	shr ebx, 31
	add eax, eax
	add eax, ecx
	mov DWORD PTR [ebp+4224], eax
	mov ecx, ebx
	add ebp, 4
	cmp ebp, edx
	jne 226b
	sub esi, 1
	cmp esi, 0
	jne 220b
	mov eax, 0
	mov edx, edi
	sub edx, 256
227:
	mov DWORD PTR [edx+3960], eax
	add edx, 4
	cmp edx, edi
	jne 227b
	mov eax, 1
	mov DWORD PTR [edi+3704], eax
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 593
	mov DWORD PTR [esp+4], eax
	mov eax, 32
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 584
	mov DWORD PTR [esp+20], eax
	mov eax, 3184
	mov DWORD PTR [esp+24], eax
	mov eax, 3184
	mov DWORD PTR [esp+28], eax
	mov eax, 3704
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ebx, DWORD PTR [edi+8]
	mov esi, DWORD PTR [edi+12]
	mov ebp, DWORD PTR [edi+16]
	mov edi, DWORD PTR [edi+20]
	ret
	.p2align 6
