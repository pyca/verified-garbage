// The functions of `src/internal/vg_dsa_comb_prepare_48_8.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_comb_prepare_48_8:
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
	sub edx, 384
20:
	mov DWORD PTR [edx+2776], eax
	add edx, 4
	cmp edx, edi
	jne 20b
	mov eax, 1
	mov DWORD PTR [edi+2392], eax
	mov eax, DWORD PTR [edi+444]
	shr eax, 31
	cmp eax, 1
	je 21f
	mov eax, 0
	mov edx, edi
	sub edx, 384
23:
	mov DWORD PTR [edx+3552], eax
	add edx, 4
	cmp edx, edi
	jne 23b
	mov eax, 1
	mov DWORD PTR [edi+3168], eax
	mov esi, 3120
24:
	mov ecx, 0
	mov edx, edi
	sub edx, 384
25:
	mov eax, DWORD PTR [edx+3552]
	add ecx, ecx
	adc eax, DWORD PTR [edx+3552]
	mov DWORD PTR [edx+2000], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 25b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+2000], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 384
26:
	mov eax, DWORD PTR [edx+2000]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+448]
	mov DWORD PTR [edx+1224], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 26b
	mov eax, DWORD PTR [edi+2000]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 384
27:
	mov eax, DWORD PTR [edx+1224]
	xor eax, DWORD PTR [edx+2000]
	and eax, ecx
	xor eax, DWORD PTR [edx+2000]
	mov DWORD PTR [edx+3552], eax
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
	sub edx, 384
28:
	mov DWORD PTR [edx+3552], eax
	add edx, 4
	cmp edx, edi
	jne 28b
	mov eax, -2147483648
	mov DWORD PTR [edi+3548], eax
	mov esi, 49
29:
	mov ecx, 0
	mov edx, edi
	sub edx, 384
210:
	mov eax, DWORD PTR [edx+3552]
	add ecx, ecx
	adc eax, DWORD PTR [edx+3552]
	mov DWORD PTR [edx+2000], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 210b
	mov eax, 0
	sub eax, ecx
	mov DWORD PTR [edi+2000], eax
	mov ecx, 0
	mov edx, edi
	sub edx, 384
211:
	mov eax, DWORD PTR [edx+2000]
	add ecx, ecx
	sbb eax, DWORD PTR [edx+448]
	mov DWORD PTR [edx+1224], eax
	sbb ecx, ecx
	add edx, 4
	cmp edx, edi
	jne 211b
	mov eax, DWORD PTR [edi+2000]
	add ecx, ecx
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, eax
	mov edx, edi
	sub edx, 384
212:
	mov eax, DWORD PTR [edx+1224]
	xor eax, DWORD PTR [edx+2000]
	and eax, ecx
	xor eax, DWORD PTR [edx+2000]
	mov DWORD PTR [edx+3552], eax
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
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 3168
	mov DWORD PTR [esp+24], eax
	mov eax, 3168
	mov DWORD PTR [esp+28], eax
	mov eax, 3168
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	sub esi, 1
	cmp esi, 0
	jne 213b
	mov ecx, 0
	mov edx, edi
	sub edx, 384
214:
	mov eax, DWORD PTR [edx+448]
	xor eax, DWORD PTR [edx+448]
	and eax, ecx
	xor eax, DWORD PTR [edx+448]
	mov DWORD PTR [edx+16768], eax
	add edx, 4
	cmp edx, edi
	jne 214b
	mov ecx, 0
	mov edx, edi
	sub edx, 384
215:
	mov eax, DWORD PTR [edx+3552]
	xor eax, DWORD PTR [edx+3552]
	and eax, ecx
	xor eax, DWORD PTR [edx+3552]
	mov DWORD PTR [edx+17152], eax
	add edx, 4
	cmp edx, edi
	jne 215b
	mov eax, 0
	mov edx, edi
	sub edx, 384
216:
	mov DWORD PTR [edx+5880], eax
	add edx, 4
	cmp edx, edi
	jne 216b
	mov eax, 1
	mov DWORD PTR [edi+5496], eax
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 4720
	mov DWORD PTR [esp+24], eax
	mov eax, 3168
	mov DWORD PTR [esp+28], eax
	mov eax, 5496
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 3944
	mov DWORD PTR [esp+24], eax
	mov eax, 3944
	mov DWORD PTR [esp+28], eax
	mov eax, 3168
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ecx, 0
	mov edx, edi
	sub edx, 384
217:
	mov eax, DWORD PTR [edx+5104]
	xor eax, DWORD PTR [edx+5104]
	and eax, ecx
	xor eax, DWORD PTR [edx+5104]
	mov DWORD PTR [edx+17536], eax
	add edx, 4
	cmp edx, edi
	jne 217b
	mov ecx, 0
	mov edx, edi
	sub edx, 384
218:
	mov eax, DWORD PTR [edx+4328]
	xor eax, DWORD PTR [edx+4328]
	and eax, ecx
	xor eax, DWORD PTR [edx+4328]
	mov DWORD PTR [edx+17920], eax
	add edx, 4
	cmp edx, edi
	jne 218b
	mov eax, 1
	mov DWORD PTR [edi+28], eax
219:
	mov esi, 52
220:
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 3944
	mov DWORD PTR [esp+24], eax
	mov eax, 3944
	mov DWORD PTR [esp+28], eax
	mov eax, 3944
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
	mov edx, 384
	mul edx
	add eax, edi
	add eax, 17152
	mov ecx, eax
	mov ebp, edi
	mov ebx, 96
221:
	mov eax, DWORD PTR [ebp+3944]
	mov DWORD PTR [ecx], eax
	add ecx, 4
	add ebp, 4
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
	mov edx, 384
	mul edx
	add eax, edi
	add eax, 17152
	mov ecx, eax
	mov ebp, edi
	mov ebx, 96
223:
	mov eax, DWORD PTR [ecx]
	mov DWORD PTR [ebp+4720], eax
	add ecx, 4
	add ebp, 4
	sub ebx, 1
	jne 223b
	mov eax, DWORD PTR [edi+28]
	mov DWORD PTR [edi+4], eax
	mov eax, DWORD PTR [edi+4]
	mov edx, 384
	mul edx
	add eax, edi
	add eax, 17152
	mov ecx, eax
	mov ebp, edi
	mov ebx, 96
224:
	mov eax, DWORD PTR [ecx]
	mov DWORD PTR [ebp+3944], eax
	add ecx, 4
	add ebp, 4
	sub ebx, 1
	jne 224b
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 5496
	mov DWORD PTR [esp+24], eax
	mov eax, 4720
	mov DWORD PTR [esp+28], eax
	mov eax, 3944
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov eax, esi
	mov edx, 384
	mul edx
	add eax, edi
	add eax, 17152
	mov ecx, eax
	mov ebp, edi
	mov ebx, 96
225:
	mov eax, DWORD PTR [ebp+5496]
	mov DWORD PTR [ecx], eax
	add ecx, 4
	add ebp, 4
	sub ebx, 1
	jne 225b
	add esi, 1
	cmp esi, 32
	jne 222b
	mov ecx, 0
	mov edx, edi
	sub edx, 384
226:
	mov eax, DWORD PTR [edx+17536]
	xor eax, DWORD PTR [edx+17536]
	and eax, ecx
	xor eax, DWORD PTR [edx+17536]
	mov DWORD PTR [edx+5104], eax
	add edx, 4
	cmp edx, edi
	jne 226b
	mov eax, 0
	mov edx, edi
	sub edx, 4
227:
	mov DWORD PTR [edx+6308], eax
	add edx, 4
	cmp edx, edi
	jne 227b
	mov esi, 52
228:
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 4720
	mov DWORD PTR [esp+24], eax
	mov eax, 4720
	mov DWORD PTR [esp+28], eax
	mov eax, 4720
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ebx, 0
	mov eax, DWORD PTR [edi+6276]
	shr eax, 19
	and eax, 1
	or ebx, eax
	mov eax, DWORD PTR [edi+6284]
	shr eax, 7
	and eax, 1
	add eax, eax
	or ebx, eax
	mov eax, DWORD PTR [edi+6288]
	shr eax, 27
	and eax, 1
	add eax, eax
	add eax, eax
	or ebx, eax
	mov eax, DWORD PTR [edi+6296]
	shr eax, 15
	and eax, 1
	add eax, eax
	add eax, eax
	add eax, eax
	or ebx, eax
	mov eax, DWORD PTR [edi+6304]
	shr eax, 3
	and eax, 1
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	or ebx, eax
	mov DWORD PTR [edi+4], ebx
	mov ecx, 0
	mov edx, edi
	sub edx, 36
229:
	mov eax, DWORD PTR [edx+6308]
	mov ebx, eax
	shr ebx, 31
	add eax, eax
	add eax, ecx
	mov DWORD PTR [edx+6308], eax
	mov ecx, ebx
	add edx, 4
	cmp edx, edi
	jne 229b
	mov eax, DWORD PTR [edi+4]
	mov edx, 384
	mul edx
	add eax, edi
	add eax, 17152
	mov ecx, eax
	mov ebp, edi
	mov ebx, 96
230:
	mov eax, DWORD PTR [ecx]
	mov DWORD PTR [ebp+5496], eax
	add ecx, 4
	add ebp, 4
	sub ebx, 1
	jne 230b
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 4720
	mov DWORD PTR [esp+24], eax
	mov eax, 4720
	mov DWORD PTR [esp+28], eax
	mov eax, 5496
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	sub esi, 1
	cmp esi, 0
	jne 228b
	mov eax, 0
	mov edx, edi
	sub edx, 384
231:
	mov DWORD PTR [edx+5880], eax
	add edx, 4
	cmp edx, edi
	jne 231b
	mov eax, 1
	mov DWORD PTR [edi+5496], eax
	lea esp, [esp-36]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], edi
	mov eax, 881
	mov DWORD PTR [esp+4], eax
	mov eax, 48
	mov DWORD PTR [esp+8], eax
	mov eax, 64
	mov DWORD PTR [esp+12], eax
	mov eax, 0
	mov DWORD PTR [esp+16], eax
	mov eax, 840
	mov DWORD PTR [esp+20], eax
	mov eax, 4720
	mov DWORD PTR [esp+24], eax
	mov eax, 4720
	mov DWORD PTR [esp+28], eax
	mov eax, 5496
	mov DWORD PTR [esp+32], eax
	call {vg_rsa_mont_mul_at}
	lea esp, [esp+36]
	mov ebx, DWORD PTR [edi+8]
	mov esi, DWORD PTR [edi+12]
	mov ebp, DWORD PTR [edi+16]
	mov edi, DWORD PTR [edi+20]
	ret
	.p2align 6
