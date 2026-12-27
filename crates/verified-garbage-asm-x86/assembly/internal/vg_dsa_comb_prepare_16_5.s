// The functions of `src/internal/vg_dsa_comb_prepare_16_5.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_comb_prepare_16_5:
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
	sub edx, 128
20:
	mov DWORD PTR [edx+984], eax
	add edx, 4
	cmp edx, edi
	jne 20b
	mov eax, 1
	mov DWORD PTR [edi+856], eax
	mov eax, DWORD PTR [edi+188]
	shr eax, 31
	cmp eax, 1
	je 21f
	mov eax, 0
	mov edx, edi
	sub edx, 128
23:
	mov DWORD PTR [edx+1248], eax
	add edx, 4
	cmp edx, edi
	jne 23b
	mov eax, 1
	mov DWORD PTR [edi+1120], eax
	mov esi, 1040
24:
	mov ecx, 0
	mov edx, edi
	sub edx, 128
25:
	mov eax, DWORD PTR [edx+1248]
	add ecx, ecx
	adc eax, DWORD PTR [edx+1248]
	mov DWORD PTR [edx+720], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 25b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+720], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 128
26:
	mov eax, DWORD PTR [edx+720]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+192]
	mov DWORD PTR [edx+456], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 26b
	mov eax, DWORD PTR [edi+720]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 128
27:
	mov eax, DWORD PTR [edx+456]
	xor eax, DWORD PTR [edx+720]
	and eax, ecx
	xor eax, DWORD PTR [edx+720]
	mov DWORD PTR [edx+1248], eax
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
	sub edx, 128
28:
	mov DWORD PTR [edx+1248], eax
	add edx, 4
	cmp edx, edi
	jne 28b
	mov eax, -2147483648
	mov DWORD PTR [edi+1244], eax
	mov esi, 17
29:
	mov ecx, 0
	mov edx, edi
	sub edx, 128
210:
	mov eax, DWORD PTR [edx+1248]
	add ecx, ecx
	adc eax, DWORD PTR [edx+1248]
	mov DWORD PTR [edx+720], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 210b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+720], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 128
211:
	mov eax, DWORD PTR [edx+720]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+192]
	mov DWORD PTR [edx+456], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 211b
	mov eax, DWORD PTR [edi+720]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 128
212:
	mov eax, DWORD PTR [edx+456]
	xor eax, DWORD PTR [edx+720]
	and eax, ecx
	xor eax, DWORD PTR [edx+720]
	mov DWORD PTR [edx+1248], eax
	add edx, 4
	cmp edx, edi
	jne 212b
	sub esi, 1
	cmp esi, 0
	jne 29b
22:
	mov esi, 6
213:
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1120
	mov DWORD PTR [esp+24], eax
	mov eax, 1120
	mov DWORD PTR [esp+28], eax
	mov eax, 1120
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	sub esi, 1
	cmp esi, 0
	jne 213b
	mov ecx, 0
	mov edx, edi
	sub edx, 128
214:
	mov eax, DWORD PTR [edx+192]
	xor eax, DWORD PTR [edx+192]
	and eax, ecx
	xor eax, DWORD PTR [edx+192]
	mov DWORD PTR [edx+9344], eax
	add edx, 4
	cmp edx, edi
	jne 214b
	mov ecx, 0
	mov edx, edi
	sub edx, 128
215:
	mov eax, DWORD PTR [edx+1248]
	xor eax, DWORD PTR [edx+1248]
	and eax, ecx
	xor eax, DWORD PTR [edx+1248]
	mov DWORD PTR [edx+9472], eax
	add edx, 4
	cmp edx, edi
	jne 215b
	mov eax, 0
	mov edx, edi
	sub edx, 128
216:
	mov DWORD PTR [edx+2040], eax
	add edx, 4
	cmp edx, edi
	jne 216b
	mov eax, 1
	mov DWORD PTR [edi+1912], eax
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1648
	mov DWORD PTR [esp+24], eax
	mov eax, 1120
	mov DWORD PTR [esp+28], eax
	mov eax, 1912
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1384
	mov DWORD PTR [esp+24], eax
	mov eax, 1384
	mov DWORD PTR [esp+28], eax
	mov eax, 1120
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov edx, edi
	sub edx, 128
217:
	mov eax, DWORD PTR [edx+1776]
	xor eax, DWORD PTR [edx+1776]
	and eax, ecx
	xor eax, DWORD PTR [edx+1776]
	mov DWORD PTR [edx+9600], eax
	add edx, 4
	cmp edx, edi
	jne 217b
	mov ecx, 0
	mov edx, edi
	sub edx, 128
218:
	mov eax, DWORD PTR [edx+1512]
	xor eax, DWORD PTR [edx+1512]
	and eax, ecx
	xor eax, DWORD PTR [edx+1512]
	mov DWORD PTR [edx+9728], eax
	add edx, 4
	cmp edx, edi
	jne 218b
	mov eax, 1
	mov DWORD PTR [edi+28], eax
219:
	mov esi, 32
220:
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1384
	mov DWORD PTR [esp+24], eax
	mov eax, 1384
	mov DWORD PTR [esp+28], eax
	mov eax, 1384
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	sub esi, 1
	cmp esi, 0
	jne 220b
	mov esi, DWORD PTR [edi+28]
	add esi, esi
	mov DWORD PTR [edi+28], esi
	mov eax, esi
	mov edx, 128
	mul edx
	add eax, edi
	add eax, 9472
	mov ecx, eax
	mov edx, edi
	mov ebx, 32
221:
	mov eax, DWORD PTR [edx+1384]
	mov DWORD PTR [ecx], eax
	add ecx, 4
	add edx, 4
	sub ebx, 1
	jne 221b
	cmp esi, 16
	jne 219b
	mov esi, 1
222:
	mov eax, 0
	sub eax, esi
	and eax, esi
	mov DWORD PTR [edi+28], eax
	mov edx, esi
	sub edx, eax
	mov DWORD PTR [edi+4], edx
	mov eax, DWORD PTR [edi+4]
	mov edx, 128
	mul edx
	add eax, edi
	add eax, 9472
	mov ecx, eax
	mov edx, edi
	mov ebx, 32
223:
	mov eax, DWORD PTR [ecx]
	mov DWORD PTR [edx+1648], eax
	add ecx, 4
	add edx, 4
	sub ebx, 1
	jne 223b
	mov eax, DWORD PTR [edi+28]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [edi+4]
	mov edx, 128
	mul edx
	add eax, edi
	add eax, 9472
	mov ecx, eax
	mov edx, edi
	mov ebx, 32
224:
	mov eax, DWORD PTR [ecx]
	mov DWORD PTR [edx+1384], eax
	add ecx, 4
	add edx, 4
	sub ebx, 1
	jne 224b
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1912
	mov DWORD PTR [esp+24], eax
	mov eax, 1648
	mov DWORD PTR [esp+28], eax
	mov eax, 1384
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, esi
	mov edx, 128
	mul edx
	add eax, edi
	add eax, 9472
	mov ecx, eax
	mov edx, edi
	mov ebx, 32
225:
	mov eax, DWORD PTR [edx+1912]
	mov DWORD PTR [ecx], eax
	add ecx, 4
	add edx, 4
	sub ebx, 1
	jne 225b
	add esi, 1
	cmp esi, 32
	jne 222b
	mov ecx, 0
	mov edx, edi
	sub edx, 128
226:
	mov eax, DWORD PTR [edx+9600]
	xor eax, DWORD PTR [edx+9600]
	and eax, ecx
	xor eax, DWORD PTR [edx+9600]
	mov DWORD PTR [edx+1776], eax
	add edx, 4
	cmp edx, edi
	jne 226b
	mov esi, 32
227:
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1648
	mov DWORD PTR [esp+24], eax
	mov eax, 1648
	mov DWORD PTR [esp+28], eax
	mov eax, 1648
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ebx, 0
	mov eax, DWORD PTR [edi+2176]
	shr eax, 31
	and eax, 1
	or ebx, eax
	mov eax, DWORD PTR [edi+2180]
	shr eax, 31
	and eax, 1
	add eax, eax
	or ebx, eax
	mov eax, DWORD PTR [edi+2184]
	shr eax, 31
	and eax, 1
	add eax, eax
	add eax, eax
	or ebx, eax
	mov eax, DWORD PTR [edi+2188]
	shr eax, 31
	and eax, 1
	add eax, eax
	add eax, eax
	add eax, eax
	or ebx, eax
	mov eax, DWORD PTR [edi+2192]
	shr eax, 31
	and eax, 1
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	or ebx, eax
	mov DWORD PTR [edi+4], ebx
	mov ecx, 0
	mov edx, edi
	sub edx, 20
228:
	mov eax, DWORD PTR [edx+2196]
	mov ebx, eax
	shr ebx, 31
	add eax, eax
	add eax, ecx
	mov DWORD PTR [edx+2196], eax
	mov ecx, ebx
	add edx, 4
	cmp edx, edi
	jne 228b
	mov eax, DWORD PTR [edi+4]
	mov edx, 128
	mul edx
	add eax, edi
	add eax, 9472
	mov ecx, eax
	mov edx, edi
	mov ebx, 32
229:
	mov eax, DWORD PTR [ecx]
	mov DWORD PTR [edx+1912], eax
	add ecx, 4
	add edx, 4
	sub ebx, 1
	jne 229b
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1648
	mov DWORD PTR [esp+24], eax
	mov eax, 1648
	mov DWORD PTR [esp+28], eax
	mov eax, 1912
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	sub esi, 1
	cmp esi, 0
	jne 227b
	mov eax, 0
	mov edx, edi
	sub edx, 128
230:
	mov DWORD PTR [edx+2040], eax
	add edx, 4
	cmp edx, edi
	jne 230b
	mov eax, 1
	mov DWORD PTR [edi+1912], eax
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 305
	mov DWORD PTR [esp+4], eax
	mov eax, 16
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 328
	mov DWORD PTR [esp+20], eax
	mov eax, 1648
	mov DWORD PTR [esp+24], eax
	mov eax, 1648
	mov DWORD PTR [esp+28], eax
	mov eax, 1912
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ebx, DWORD PTR [edi+8]
	mov esi, DWORD PTR [edi+12]
	mov ebp, DWORD PTR [edi+16]
	mov edi, DWORD PTR [edi+20]
	ret
	.p2align 6
