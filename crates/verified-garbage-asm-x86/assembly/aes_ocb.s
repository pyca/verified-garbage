// The functions of `src/aes_ocb.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_ocb_init_aesni:
	push ebp
	mov ebp, esp
	lea esp, [esp-28]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+12], eax
	lea esp, [esp-2580]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2584]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2588]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2592]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [esi+188]
	mov edx, DWORD PTR [esi+176]
	add esi, 512
	push esi
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edx, DWORD PTR [esi+176]
	mov eax, 0
	mov DWORD PTR [edx+240], eax
	mov DWORD PTR [edx+244], eax
	mov DWORD PTR [edx+248], eax
	mov DWORD PTR [edx+252], eax
	mov eax, edx
	mov ecx, DWORD PTR [esi+188]
	shr ecx, 2
	add ecx, 6
	add edx, 240
	mov ebx, 1
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2580]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2604]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2560], xmm0
	movdqu XMMWORD PTR [esp+2576], xmm0
	mov DWORD PTR [esp+2592], ecx
	mov DWORD PTR [esp+2596], ecx
	mov DWORD PTR [esp+2600], ecx
	mov ecx, esp
	add ecx, 2560
20:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 20b
	mov ecx, 0
	lea esp, [esp+2604]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_aes_ocb_seal_aesni:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+40], eax
	lea esp, [esp-2608]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+40], eax
	mov eax, esp
	add eax, 48
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+180], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+196], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+200], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+204], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+208], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esi+212], eax
	call {vg_aes_ocb_start_aesni}
	mov ebx, DWORD PTR [esi+204]
	shr ebx, 4
	mov DWORD PTR [esi+280], ebx
	test ebx, ebx
	je 20f
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+288], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+292], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+296], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+300], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 2
	jb 21f
	mov eax, DWORD PTR [esi+288]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+288]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+292]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+304], eax
	mov eax, DWORD PTR [esi+292]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+296]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+308], eax
	mov eax, DWORD PTR [esi+296]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+300]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+312], eax
	mov eax, DWORD PTR [esi+300]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+316], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 4
	jb 22f
	mov eax, DWORD PTR [esi+304]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+304]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+308]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+320], eax
	mov eax, DWORD PTR [esi+308]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+312]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+324], eax
	mov eax, DWORD PTR [esi+312]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+316]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+328], eax
	mov eax, DWORD PTR [esi+316]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+332], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 8
	jb 23f
	mov eax, DWORD PTR [esi+320]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+320]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+324]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+336], eax
	mov eax, DWORD PTR [esi+324]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+328]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+340], eax
	mov eax, DWORD PTR [esi+328]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+332]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+344], eax
	mov eax, DWORD PTR [esi+332]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+348], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	jb 24f
	mov eax, DWORD PTR [esi+336]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+336]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+340]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+352], eax
	mov eax, DWORD PTR [esi+340]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+344]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+356], eax
	mov eax, DWORD PTR [esi+344]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+348]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+360], eax
	mov eax, DWORD PTR [esi+348]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+364], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 32
	jb 25f
	mov eax, DWORD PTR [esi+352]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+352]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+356]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+368], eax
	mov eax, DWORD PTR [esi+356]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+360]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+372], eax
	mov eax, DWORD PTR [esi+360]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+364]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+376], eax
	mov eax, DWORD PTR [esi+364]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+380], eax
25:
24:
23:
22:
21:
	mov eax, DWORD PTR [esi+200]
	mov DWORD PTR [esi+216], eax
	mov ebx, DWORD PTR [esi+280]
	mov edi, 1
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	cmp ebx, 6
	jb 26f
27:
	mov eax, edi
	test eax, 63
	je 28f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 210f
211:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 211b
210:
	jmp 29f
28:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 212f
	jmp 213f
212:
214:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 214b
213:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
29:
	movdqu xmm6, XMMWORD PTR [edx]
	pxor xmm0, xmm6
	movdqu XMMWORD PTR [esi+768], xmm0
	add edi, 1
	mov eax, edi
	test eax, 63
	je 215f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 217f
218:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 218b
217:
	jmp 216f
215:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 219f
	jmp 220f
219:
221:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 221b
220:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
216:
	movdqu xmm6, XMMWORD PTR [edx]
	pxor xmm0, xmm6
	movdqu XMMWORD PTR [esi+784], xmm0
	add edi, 1
	mov eax, edi
	test eax, 63
	je 222f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 224f
225:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 225b
224:
	jmp 223f
222:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 226f
	jmp 227f
226:
228:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 228b
227:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
223:
	movdqu xmm6, XMMWORD PTR [edx]
	pxor xmm0, xmm6
	movdqu XMMWORD PTR [esi+800], xmm0
	add edi, 1
	mov eax, edi
	test eax, 63
	je 229f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 231f
232:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 232b
231:
	jmp 230f
229:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 233f
	jmp 234f
233:
235:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 235b
234:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
230:
	movdqu xmm6, XMMWORD PTR [edx]
	pxor xmm0, xmm6
	movdqu XMMWORD PTR [esi+816], xmm0
	add edi, 1
	mov eax, edi
	test eax, 63
	je 236f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 238f
239:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 239b
238:
	jmp 237f
236:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 240f
	jmp 241f
240:
242:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 242b
241:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
237:
	movdqu xmm6, XMMWORD PTR [edx]
	pxor xmm0, xmm6
	movdqu XMMWORD PTR [esi+832], xmm0
	add edi, 1
	mov eax, edi
	test eax, 63
	je 243f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 245f
246:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 246b
245:
	jmp 244f
243:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 247f
	jmp 248f
247:
249:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 249b
248:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
244:
	movdqu xmm6, XMMWORD PTR [edx]
	pxor xmm0, xmm6
	movdqu XMMWORD PTR [esi+848], xmm0
	add edi, 1
	mov edx, DWORD PTR [esi+216]
	movdqu xmm0, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	movdqu xmm6, XMMWORD PTR [esi+768]
	pxor xmm0, xmm6
	movdqu xmm2, XMMWORD PTR [edx+16]
	pxor xmm1, xmm2
	movdqu xmm6, XMMWORD PTR [esi+784]
	pxor xmm2, xmm6
	movdqu xmm3, XMMWORD PTR [edx+32]
	pxor xmm1, xmm3
	movdqu xmm6, XMMWORD PTR [esi+800]
	pxor xmm3, xmm6
	movdqu xmm4, XMMWORD PTR [edx+48]
	pxor xmm1, xmm4
	movdqu xmm6, XMMWORD PTR [esi+816]
	pxor xmm4, xmm6
	movdqu xmm5, XMMWORD PTR [edx+64]
	pxor xmm1, xmm5
	movdqu xmm6, XMMWORD PTR [esi+832]
	pxor xmm5, xmm6
	movdqu xmm7, XMMWORD PTR [edx+80]
	pxor xmm1, xmm7
	movdqu xmm6, XMMWORD PTR [esi+848]
	pxor xmm7, xmm6
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 512
	movdqu xmm6, XMMWORD PTR [eax]
	pxor xmm0, xmm6
	pxor xmm2, xmm6
	pxor xmm3, xmm6
	pxor xmm4, xmm6
	pxor xmm5, xmm6
	pxor xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [eax+16]
	aesenc xmm0, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	aesenc xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [eax+32]
	aesenc xmm0, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	aesenc xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [eax+48]
	aesenc xmm0, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	aesenc xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [eax+64]
	aesenc xmm0, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	aesenc xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [eax+80]
	aesenc xmm0, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	aesenc xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [eax+96]
	aesenc xmm0, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	aesenc xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [eax+112]
	aesenc xmm0, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	aesenc xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [eax+128]
	aesenc xmm0, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	aesenc xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [eax+144]
	aesenc xmm0, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	aesenc xmm7, xmm6
	cmp ecx, 10
	je 250f
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenc xmm0, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	aesenc xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [eax+176]
	aesenc xmm0, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	aesenc xmm7, xmm6
	cmp ecx, 12
	je 252f
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenc xmm0, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	aesenc xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [eax+208]
	aesenc xmm0, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	aesenc xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [eax+224]
	aesenclast xmm0, xmm6
	aesenclast xmm2, xmm6
	aesenclast xmm3, xmm6
	aesenclast xmm4, xmm6
	aesenclast xmm5, xmm6
	aesenclast xmm7, xmm6
	jmp 253f
252:
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenclast xmm0, xmm6
	aesenclast xmm2, xmm6
	aesenclast xmm3, xmm6
	aesenclast xmm4, xmm6
	aesenclast xmm5, xmm6
	aesenclast xmm7, xmm6
253:
	jmp 251f
250:
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenclast xmm0, xmm6
	aesenclast xmm2, xmm6
	aesenclast xmm3, xmm6
	aesenclast xmm4, xmm6
	aesenclast xmm5, xmm6
	aesenclast xmm7, xmm6
251:
	mov edx, DWORD PTR [esi+216]
	movdqu xmm6, XMMWORD PTR [esi+768]
	pxor xmm0, xmm6
	movdqu XMMWORD PTR [edx], xmm0
	movdqu xmm6, XMMWORD PTR [esi+784]
	pxor xmm2, xmm6
	movdqu XMMWORD PTR [edx+16], xmm2
	movdqu xmm6, XMMWORD PTR [esi+800]
	pxor xmm3, xmm6
	movdqu XMMWORD PTR [edx+32], xmm3
	movdqu xmm6, XMMWORD PTR [esi+816]
	pxor xmm4, xmm6
	movdqu XMMWORD PTR [edx+48], xmm4
	movdqu xmm6, XMMWORD PTR [esi+832]
	pxor xmm5, xmm6
	movdqu XMMWORD PTR [edx+64], xmm5
	movdqu xmm6, XMMWORD PTR [esi+848]
	pxor xmm7, xmm6
	movdqu XMMWORD PTR [edx+80], xmm7
	movdqu xmm0, XMMWORD PTR [esi+848]
	add edx, 96
	mov DWORD PTR [esi+216], edx
	sub ebx, 6
	cmp ebx, 6
	jae 27b
26:
	test ebx, ebx
	je 254f
255:
	mov eax, edi
	test eax, 63
	je 256f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 258f
259:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 259b
258:
	jmp 257f
256:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 260f
	jmp 261f
260:
262:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 262b
261:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
257:
	movdqu xmm6, XMMWORD PTR [edx]
	pxor xmm0, xmm6
	movdqu XMMWORD PTR [esi+768], xmm0
	add edi, 1
	mov edx, DWORD PTR [esi+216]
	movdqu xmm0, XMMWORD PTR [edx]
	pxor xmm1, xmm0
	movdqu xmm6, XMMWORD PTR [esi+768]
	pxor xmm0, xmm6
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 512
	movdqu xmm6, XMMWORD PTR [eax]
	pxor xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+16]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+32]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+48]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+64]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+80]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+96]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+112]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+128]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+144]
	aesenc xmm0, xmm6
	cmp ecx, 10
	je 263f
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+176]
	aesenc xmm0, xmm6
	cmp ecx, 12
	je 265f
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+208]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+224]
	aesenclast xmm0, xmm6
	jmp 266f
265:
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenclast xmm0, xmm6
266:
	jmp 264f
263:
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenclast xmm0, xmm6
264:
	mov edx, DWORD PTR [esi+216]
	movdqu xmm6, XMMWORD PTR [esi+768]
	pxor xmm0, xmm6
	movdqu XMMWORD PTR [edx], xmm0
	movdqu xmm0, XMMWORD PTR [esi+768]
	add edx, 16
	mov DWORD PTR [esi+216], edx
	sub ebx, 1
	jne 255b
254:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
20:
	mov eax, DWORD PTR [esi+204]
	mov ecx, eax
	and ecx, 15
	mov DWORD PTR [esi+276], ecx
	sub eax, ecx
	add eax, DWORD PTR [esi+200]
	mov DWORD PTR [esi+216], eax
	test ecx, ecx
	je 267f
	mov ebx, DWORD PTR [esi+176]
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [ebx+240]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [ebx+244]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [ebx+248]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [ebx+252]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [esi+124], eax
	mov edx, esi
	add edx, 112
	mov ebx, 1
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov eax, 0
	mov DWORD PTR [esi+144], eax
	mov DWORD PTR [esi+148], eax
	mov DWORD PTR [esi+152], eax
	mov DWORD PTR [esi+156], eax
	mov edi, DWORD PTR [esi+216]
	mov edx, esi
	add edx, 144
	mov ecx, DWORD PTR [esi+276]
268:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 268b
	mov eax, 128
	mov BYTE PTR [edx], al
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [esi+144]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [esi+148]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [esi+40]
	xor eax, DWORD PTR [esi+152]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [esi+156]
	mov DWORD PTR [esi+44], eax
	mov edi, DWORD PTR [esi+216]
	mov edx, esi
	add edx, 112
	mov ecx, DWORD PTR [esi+276]
269:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 269b
267:
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [esi+124], eax
	mov eax, DWORD PTR [esi+112]
	xor eax, DWORD PTR [esi+16]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+116]
	xor eax, DWORD PTR [esi+20]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+120]
	xor eax, DWORD PTR [esi+24]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+124]
	xor eax, DWORD PTR [esi+28]
	mov DWORD PTR [esi+124], eax
	mov eax, DWORD PTR [esi+112]
	xor eax, DWORD PTR [esi+64]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+116]
	xor eax, DWORD PTR [esi+68]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+120]
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+124]
	xor eax, DWORD PTR [esi+76]
	mov DWORD PTR [esi+124], eax
	mov edx, esi
	add edx, 112
	mov ebx, 1
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov eax, DWORD PTR [esi+112]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+116]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+120]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+124]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+48]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [esi+52]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [esi+56]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+12], eax
	mov edi, esi
	mov edx, DWORD PTR [esi+208]
	mov ecx, DWORD PTR [esi+212]
270:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 270b
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2608]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2636]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2624], ecx
	mov DWORD PTR [esp+2628], ecx
	mov DWORD PTR [esp+2632], ecx
	mov ecx, esp
	add ecx, 2624
271:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 271b
	mov ecx, 0
	lea esp, [esp+2636]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_ocb_open_aesni:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+40], eax
	lea esp, [esp-2608]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+40], eax
	mov eax, esp
	add eax, 48
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+180], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+196], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+200], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+204], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+208], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esi+212], eax
	call {vg_aes_ocb_start_aesni}
	mov ebx, DWORD PTR [esi+204]
	shr ebx, 4
	mov DWORD PTR [esi+280], ebx
	test ebx, ebx
	je 20f
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+288], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+292], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+296], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+300], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 2
	jb 21f
	mov eax, DWORD PTR [esi+288]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+288]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+292]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+304], eax
	mov eax, DWORD PTR [esi+292]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+296]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+308], eax
	mov eax, DWORD PTR [esi+296]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+300]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+312], eax
	mov eax, DWORD PTR [esi+300]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+316], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 4
	jb 22f
	mov eax, DWORD PTR [esi+304]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+304]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+308]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+320], eax
	mov eax, DWORD PTR [esi+308]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+312]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+324], eax
	mov eax, DWORD PTR [esi+312]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+316]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+328], eax
	mov eax, DWORD PTR [esi+316]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+332], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 8
	jb 23f
	mov eax, DWORD PTR [esi+320]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+320]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+324]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+336], eax
	mov eax, DWORD PTR [esi+324]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+328]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+340], eax
	mov eax, DWORD PTR [esi+328]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+332]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+344], eax
	mov eax, DWORD PTR [esi+332]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+348], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	jb 24f
	mov eax, DWORD PTR [esi+336]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+336]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+340]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+352], eax
	mov eax, DWORD PTR [esi+340]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+344]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+356], eax
	mov eax, DWORD PTR [esi+344]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+348]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+360], eax
	mov eax, DWORD PTR [esi+348]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+364], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 32
	jb 25f
	mov eax, DWORD PTR [esi+352]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+352]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+356]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+368], eax
	mov eax, DWORD PTR [esi+356]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+360]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+372], eax
	mov eax, DWORD PTR [esi+360]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+364]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+376], eax
	mov eax, DWORD PTR [esi+364]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+380], eax
25:
24:
23:
22:
21:
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 512
	movdqu xmm6, XMMWORD PTR [eax+16]
	aesimc xmm6, xmm6
	movdqu XMMWORD PTR [edx+16], xmm6
	movdqu xmm6, XMMWORD PTR [eax+32]
	aesimc xmm6, xmm6
	movdqu XMMWORD PTR [edx+32], xmm6
	movdqu xmm6, XMMWORD PTR [eax+48]
	aesimc xmm6, xmm6
	movdqu XMMWORD PTR [edx+48], xmm6
	movdqu xmm6, XMMWORD PTR [eax+64]
	aesimc xmm6, xmm6
	movdqu XMMWORD PTR [edx+64], xmm6
	movdqu xmm6, XMMWORD PTR [eax+80]
	aesimc xmm6, xmm6
	movdqu XMMWORD PTR [edx+80], xmm6
	movdqu xmm6, XMMWORD PTR [eax+96]
	aesimc xmm6, xmm6
	movdqu XMMWORD PTR [edx+96], xmm6
	movdqu xmm6, XMMWORD PTR [eax+112]
	aesimc xmm6, xmm6
	movdqu XMMWORD PTR [edx+112], xmm6
	movdqu xmm6, XMMWORD PTR [eax+128]
	aesimc xmm6, xmm6
	movdqu XMMWORD PTR [edx+128], xmm6
	movdqu xmm6, XMMWORD PTR [eax+144]
	aesimc xmm6, xmm6
	movdqu XMMWORD PTR [edx+144], xmm6
	cmp ecx, 10
	je 26f
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesimc xmm6, xmm6
	movdqu XMMWORD PTR [edx+160], xmm6
	movdqu xmm6, XMMWORD PTR [eax+176]
	aesimc xmm6, xmm6
	movdqu XMMWORD PTR [edx+176], xmm6
	cmp ecx, 12
	je 28f
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesimc xmm6, xmm6
	movdqu XMMWORD PTR [edx+192], xmm6
	movdqu xmm6, XMMWORD PTR [eax+208]
	aesimc xmm6, xmm6
	movdqu XMMWORD PTR [edx+208], xmm6
	movdqu xmm6, XMMWORD PTR [eax+224]
	movdqu XMMWORD PTR [edx+224], xmm6
	jmp 29f
28:
	movdqu xmm6, XMMWORD PTR [eax+192]
	movdqu XMMWORD PTR [edx+224], xmm6
29:
	jmp 27f
26:
	movdqu xmm6, XMMWORD PTR [eax+160]
	movdqu XMMWORD PTR [edx+224], xmm6
27:
	mov eax, DWORD PTR [esi+200]
	mov DWORD PTR [esi+216], eax
	mov ebx, DWORD PTR [esi+280]
	mov edi, 1
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	cmp ebx, 6
	jb 210f
211:
	mov eax, edi
	test eax, 63
	je 212f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 214f
215:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 215b
214:
	jmp 213f
212:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 216f
	jmp 217f
216:
218:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 218b
217:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
213:
	movdqu xmm6, XMMWORD PTR [edx]
	pxor xmm0, xmm6
	movdqu XMMWORD PTR [esi+768], xmm0
	add edi, 1
	mov eax, edi
	test eax, 63
	je 219f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 221f
222:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 222b
221:
	jmp 220f
219:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 223f
	jmp 224f
223:
225:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 225b
224:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
220:
	movdqu xmm6, XMMWORD PTR [edx]
	pxor xmm0, xmm6
	movdqu XMMWORD PTR [esi+784], xmm0
	add edi, 1
	mov eax, edi
	test eax, 63
	je 226f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 228f
229:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 229b
228:
	jmp 227f
226:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 230f
	jmp 231f
230:
232:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 232b
231:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
227:
	movdqu xmm6, XMMWORD PTR [edx]
	pxor xmm0, xmm6
	movdqu XMMWORD PTR [esi+800], xmm0
	add edi, 1
	mov eax, edi
	test eax, 63
	je 233f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 235f
236:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 236b
235:
	jmp 234f
233:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 237f
	jmp 238f
237:
239:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 239b
238:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
234:
	movdqu xmm6, XMMWORD PTR [edx]
	pxor xmm0, xmm6
	movdqu XMMWORD PTR [esi+816], xmm0
	add edi, 1
	mov eax, edi
	test eax, 63
	je 240f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 242f
243:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 243b
242:
	jmp 241f
240:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 244f
	jmp 245f
244:
246:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 246b
245:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
241:
	movdqu xmm6, XMMWORD PTR [edx]
	pxor xmm0, xmm6
	movdqu XMMWORD PTR [esi+832], xmm0
	add edi, 1
	mov eax, edi
	test eax, 63
	je 247f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 249f
250:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 250b
249:
	jmp 248f
247:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 251f
	jmp 252f
251:
253:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 253b
252:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
248:
	movdqu xmm6, XMMWORD PTR [edx]
	pxor xmm0, xmm6
	movdqu XMMWORD PTR [esi+848], xmm0
	add edi, 1
	mov edx, DWORD PTR [esi+216]
	movdqu xmm0, XMMWORD PTR [edx]
	movdqu xmm6, XMMWORD PTR [esi+768]
	pxor xmm0, xmm6
	movdqu xmm2, XMMWORD PTR [edx+16]
	movdqu xmm6, XMMWORD PTR [esi+784]
	pxor xmm2, xmm6
	movdqu xmm3, XMMWORD PTR [edx+32]
	movdqu xmm6, XMMWORD PTR [esi+800]
	pxor xmm3, xmm6
	movdqu xmm4, XMMWORD PTR [edx+48]
	movdqu xmm6, XMMWORD PTR [esi+816]
	pxor xmm4, xmm6
	movdqu xmm5, XMMWORD PTR [edx+64]
	movdqu xmm6, XMMWORD PTR [esi+832]
	pxor xmm5, xmm6
	movdqu xmm7, XMMWORD PTR [edx+80]
	movdqu xmm6, XMMWORD PTR [esi+848]
	pxor xmm7, xmm6
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 512
	movdqu xmm6, XMMWORD PTR [edx+224]
	pxor xmm0, xmm6
	pxor xmm2, xmm6
	pxor xmm3, xmm6
	pxor xmm4, xmm6
	pxor xmm5, xmm6
	pxor xmm7, xmm6
	cmp ecx, 10
	je 254f
	cmp ecx, 12
	je 255f
	movdqu xmm6, XMMWORD PTR [edx+208]
	aesdec xmm0, xmm6
	aesdec xmm2, xmm6
	aesdec xmm3, xmm6
	aesdec xmm4, xmm6
	aesdec xmm5, xmm6
	aesdec xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [edx+192]
	aesdec xmm0, xmm6
	aesdec xmm2, xmm6
	aesdec xmm3, xmm6
	aesdec xmm4, xmm6
	aesdec xmm5, xmm6
	aesdec xmm7, xmm6
255:
	movdqu xmm6, XMMWORD PTR [edx+176]
	aesdec xmm0, xmm6
	aesdec xmm2, xmm6
	aesdec xmm3, xmm6
	aesdec xmm4, xmm6
	aesdec xmm5, xmm6
	aesdec xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [edx+160]
	aesdec xmm0, xmm6
	aesdec xmm2, xmm6
	aesdec xmm3, xmm6
	aesdec xmm4, xmm6
	aesdec xmm5, xmm6
	aesdec xmm7, xmm6
254:
	movdqu xmm6, XMMWORD PTR [edx+144]
	aesdec xmm0, xmm6
	aesdec xmm2, xmm6
	aesdec xmm3, xmm6
	aesdec xmm4, xmm6
	aesdec xmm5, xmm6
	aesdec xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [edx+128]
	aesdec xmm0, xmm6
	aesdec xmm2, xmm6
	aesdec xmm3, xmm6
	aesdec xmm4, xmm6
	aesdec xmm5, xmm6
	aesdec xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [edx+112]
	aesdec xmm0, xmm6
	aesdec xmm2, xmm6
	aesdec xmm3, xmm6
	aesdec xmm4, xmm6
	aesdec xmm5, xmm6
	aesdec xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [edx+96]
	aesdec xmm0, xmm6
	aesdec xmm2, xmm6
	aesdec xmm3, xmm6
	aesdec xmm4, xmm6
	aesdec xmm5, xmm6
	aesdec xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [edx+80]
	aesdec xmm0, xmm6
	aesdec xmm2, xmm6
	aesdec xmm3, xmm6
	aesdec xmm4, xmm6
	aesdec xmm5, xmm6
	aesdec xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [edx+64]
	aesdec xmm0, xmm6
	aesdec xmm2, xmm6
	aesdec xmm3, xmm6
	aesdec xmm4, xmm6
	aesdec xmm5, xmm6
	aesdec xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [edx+48]
	aesdec xmm0, xmm6
	aesdec xmm2, xmm6
	aesdec xmm3, xmm6
	aesdec xmm4, xmm6
	aesdec xmm5, xmm6
	aesdec xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [edx+32]
	aesdec xmm0, xmm6
	aesdec xmm2, xmm6
	aesdec xmm3, xmm6
	aesdec xmm4, xmm6
	aesdec xmm5, xmm6
	aesdec xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [edx+16]
	aesdec xmm0, xmm6
	aesdec xmm2, xmm6
	aesdec xmm3, xmm6
	aesdec xmm4, xmm6
	aesdec xmm5, xmm6
	aesdec xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [eax]
	aesdeclast xmm0, xmm6
	aesdeclast xmm2, xmm6
	aesdeclast xmm3, xmm6
	aesdeclast xmm4, xmm6
	aesdeclast xmm5, xmm6
	aesdeclast xmm7, xmm6
	mov edx, DWORD PTR [esi+216]
	movdqu xmm6, XMMWORD PTR [esi+768]
	pxor xmm0, xmm6
	pxor xmm1, xmm0
	movdqu XMMWORD PTR [edx], xmm0
	movdqu xmm6, XMMWORD PTR [esi+784]
	pxor xmm2, xmm6
	pxor xmm1, xmm2
	movdqu XMMWORD PTR [edx+16], xmm2
	movdqu xmm6, XMMWORD PTR [esi+800]
	pxor xmm3, xmm6
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [edx+32], xmm3
	movdqu xmm6, XMMWORD PTR [esi+816]
	pxor xmm4, xmm6
	pxor xmm1, xmm4
	movdqu XMMWORD PTR [edx+48], xmm4
	movdqu xmm6, XMMWORD PTR [esi+832]
	pxor xmm5, xmm6
	pxor xmm1, xmm5
	movdqu XMMWORD PTR [edx+64], xmm5
	movdqu xmm6, XMMWORD PTR [esi+848]
	pxor xmm7, xmm6
	pxor xmm1, xmm7
	movdqu XMMWORD PTR [edx+80], xmm7
	movdqu xmm0, XMMWORD PTR [esi+848]
	add edx, 96
	mov DWORD PTR [esi+216], edx
	sub ebx, 6
	cmp ebx, 6
	jae 211b
210:
	test ebx, ebx
	je 256f
257:
	mov eax, edi
	test eax, 63
	je 258f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 260f
261:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 261b
260:
	jmp 259f
258:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 262f
	jmp 263f
262:
264:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 264b
263:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
259:
	movdqu xmm6, XMMWORD PTR [edx]
	pxor xmm0, xmm6
	movdqu XMMWORD PTR [esi+768], xmm0
	add edi, 1
	mov edx, DWORD PTR [esi+216]
	movdqu xmm0, XMMWORD PTR [edx]
	movdqu xmm6, XMMWORD PTR [esi+768]
	pxor xmm0, xmm6
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 512
	movdqu xmm6, XMMWORD PTR [edx+224]
	pxor xmm0, xmm6
	cmp ecx, 10
	je 265f
	cmp ecx, 12
	je 266f
	movdqu xmm6, XMMWORD PTR [edx+208]
	aesdec xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [edx+192]
	aesdec xmm0, xmm6
266:
	movdqu xmm6, XMMWORD PTR [edx+176]
	aesdec xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [edx+160]
	aesdec xmm0, xmm6
265:
	movdqu xmm6, XMMWORD PTR [edx+144]
	aesdec xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [edx+128]
	aesdec xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [edx+112]
	aesdec xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [edx+96]
	aesdec xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [edx+80]
	aesdec xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [edx+64]
	aesdec xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [edx+48]
	aesdec xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [edx+32]
	aesdec xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [edx+16]
	aesdec xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax]
	aesdeclast xmm0, xmm6
	mov edx, DWORD PTR [esi+216]
	movdqu xmm6, XMMWORD PTR [esi+768]
	pxor xmm0, xmm6
	pxor xmm1, xmm0
	movdqu XMMWORD PTR [edx], xmm0
	movdqu xmm0, XMMWORD PTR [esi+768]
	add edx, 16
	mov DWORD PTR [esi+216], edx
	sub ebx, 1
	jne 257b
256:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
20:
	mov eax, DWORD PTR [esi+204]
	mov ecx, eax
	and ecx, 15
	mov DWORD PTR [esi+276], ecx
	sub eax, ecx
	add eax, DWORD PTR [esi+200]
	mov DWORD PTR [esi+216], eax
	test ecx, ecx
	je 267f
	mov ebx, DWORD PTR [esi+176]
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [ebx+240]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [ebx+244]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [ebx+248]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [ebx+252]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [esi+124], eax
	mov edx, esi
	add edx, 112
	mov ebx, 1
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov edx, esi
	add edx, 112
	mov ecx, DWORD PTR [esi+276]
268:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 268b
	mov eax, 0
	mov DWORD PTR [esi+144], eax
	mov DWORD PTR [esi+148], eax
	mov DWORD PTR [esi+152], eax
	mov DWORD PTR [esi+156], eax
	mov edi, DWORD PTR [esi+216]
	mov edx, esi
	add edx, 144
	mov ecx, DWORD PTR [esi+276]
269:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 269b
	mov eax, 128
	mov BYTE PTR [edx], al
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [esi+144]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [esi+148]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [esi+40]
	xor eax, DWORD PTR [esi+152]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [esi+156]
	mov DWORD PTR [esi+44], eax
267:
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [esi+124], eax
	mov eax, DWORD PTR [esi+112]
	xor eax, DWORD PTR [esi+16]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+116]
	xor eax, DWORD PTR [esi+20]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+120]
	xor eax, DWORD PTR [esi+24]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+124]
	xor eax, DWORD PTR [esi+28]
	mov DWORD PTR [esi+124], eax
	mov eax, DWORD PTR [esi+112]
	xor eax, DWORD PTR [esi+64]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+116]
	xor eax, DWORD PTR [esi+68]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+120]
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+124]
	xor eax, DWORD PTR [esi+76]
	mov DWORD PTR [esi+124], eax
	mov edx, esi
	add edx, 112
	mov ebx, 1
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov eax, DWORD PTR [esi+112]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esi+116]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esi+120]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esi+124]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esi+144]
	xor eax, DWORD PTR [esi+48]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esi+148]
	xor eax, DWORD PTR [esi+52]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esi+152]
	xor eax, DWORD PTR [esi+56]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esi+156]
	xor eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+156], eax
	mov edi, DWORD PTR [esi+208]
	mov edx, esi
	mov ecx, DWORD PTR [esi+212]
270:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 270b
	mov edx, 0
	mov edi, esi
	mov ecx, DWORD PTR [esi+212]
271:
	movzx eax, BYTE PTR [edi]
	movzx ebx, BYTE PTR [edi+144]
	xor eax, ebx
	or edx, eax
	add edi, 1
	sub ecx, 1
	jne 271b
	sub edx, 1
	shr edx, 31
	mov DWORD PTR [esi+284], edx
	mov edi, DWORD PTR [esi+200]
	mov ecx, DWORD PTR [esi+204]
	mov edx, 0
	sub edx, DWORD PTR [esi+284]
	movd xmm0, edx
	pshufd xmm0, xmm0, 0
	mov eax, ecx
	shr eax, 4
	and ecx, 15
	test eax, eax
	je 272f
273:
	movdqu xmm1, XMMWORD PTR [edi]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [edi], xmm1
	add edi, 16
	sub eax, 1
	jne 273b
272:
	test ecx, ecx
	je 274f
275:
	movzx eax, BYTE PTR [edi]
	and eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	sub ecx, 1
	jne 275b
274:
	mov eax, DWORD PTR [esi+284]
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2608]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2636]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2624], ecx
	mov DWORD PTR [esp+2628], ecx
	mov DWORD PTR [esp+2632], ecx
	mov ecx, esp
	add ecx, 2624
276:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 276b
	mov ecx, 0
	lea esp, [esp+2636]
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_ocb_init_ssse3:
	push ebp
	mov ebp, esp
	lea esp, [esp-28]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+12], eax
	lea esp, [esp-2580]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2584]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2588]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2592]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [esi+188]
	mov edx, DWORD PTR [esi+176]
	add esi, 512
	push esi
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edx, DWORD PTR [esi+176]
	mov eax, 0
	mov DWORD PTR [edx+240], eax
	mov DWORD PTR [edx+244], eax
	mov DWORD PTR [edx+248], eax
	mov DWORD PTR [edx+252], eax
	mov eax, edx
	mov ecx, DWORD PTR [esi+188]
	shr ecx, 2
	add ecx, 6
	add edx, 240
	mov ebx, 1
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2580]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2604]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2560], xmm0
	movdqu XMMWORD PTR [esp+2576], xmm0
	mov DWORD PTR [esp+2592], ecx
	mov DWORD PTR [esp+2596], ecx
	mov DWORD PTR [esp+2600], ecx
	mov ecx, esp
	add ecx, 2560
20:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 20b
	mov ecx, 0
	lea esp, [esp+2604]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_aes_ocb_seal_ssse3:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+40], eax
	lea esp, [esp-2608]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+40], eax
	mov eax, esp
	add eax, 48
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+180], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+196], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+200], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+204], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+208], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esi+212], eax
	call {vg_aes_ocb_start_ssse3}
	mov ebx, DWORD PTR [esi+204]
	shr ebx, 4
	mov DWORD PTR [esi+280], ebx
	test ebx, ebx
	je 20f
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+288], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+292], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+296], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+300], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 2
	jb 21f
	mov eax, DWORD PTR [esi+288]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+288]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+292]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+304], eax
	mov eax, DWORD PTR [esi+292]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+296]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+308], eax
	mov eax, DWORD PTR [esi+296]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+300]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+312], eax
	mov eax, DWORD PTR [esi+300]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+316], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 4
	jb 22f
	mov eax, DWORD PTR [esi+304]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+304]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+308]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+320], eax
	mov eax, DWORD PTR [esi+308]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+312]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+324], eax
	mov eax, DWORD PTR [esi+312]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+316]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+328], eax
	mov eax, DWORD PTR [esi+316]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+332], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 8
	jb 23f
	mov eax, DWORD PTR [esi+320]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+320]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+324]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+336], eax
	mov eax, DWORD PTR [esi+324]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+328]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+340], eax
	mov eax, DWORD PTR [esi+328]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+332]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+344], eax
	mov eax, DWORD PTR [esi+332]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+348], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	jb 24f
	mov eax, DWORD PTR [esi+336]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+336]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+340]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+352], eax
	mov eax, DWORD PTR [esi+340]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+344]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+356], eax
	mov eax, DWORD PTR [esi+344]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+348]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+360], eax
	mov eax, DWORD PTR [esi+348]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+364], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 32
	jb 25f
	mov eax, DWORD PTR [esi+352]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+352]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+356]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+368], eax
	mov eax, DWORD PTR [esi+356]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+360]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+372], eax
	mov eax, DWORD PTR [esi+360]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+364]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+376], eax
	mov eax, DWORD PTR [esi+364]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+380], eax
25:
24:
23:
22:
21:
	mov eax, DWORD PTR [esi+200]
	mov DWORD PTR [esi+216], eax
	mov ebx, DWORD PTR [esi+280]
	mov edi, 1
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	cmp ebx, 4
	jb 26f
27:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [esi+288]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm1, xmm3
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	movdqu xmm2, XMMWORD PTR [esi+304]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm1, xmm3
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	movdqu xmm2, XMMWORD PTR [esi+288]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm1, xmm3
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	mov eax, edi
	test eax, 63
	je 28f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 210f
211:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 211b
210:
	jmp 29f
28:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 212f
	jmp 213f
212:
214:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 214b
213:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
29:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [edx]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm1, xmm3
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	sub ebx, 4
	cmp ebx, 4
	jae 27b
26:
	test ebx, ebx
	je 215f
216:
	mov eax, edi
	test eax, 63
	je 217f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 219f
220:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 220b
219:
	jmp 218f
217:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 221f
	jmp 222f
221:
223:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 223b
222:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
218:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [edx]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm1, xmm3
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	sub ebx, 1
	jne 216b
215:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov edx, DWORD PTR [esi+200]
	mov ebx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov eax, DWORD PTR [esi+224]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+228]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+232]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+236]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+200]
	mov DWORD PTR [esi+216], eax
	mov ebx, DWORD PTR [esi+280]
	mov edi, 1
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	cmp ebx, 4
	jb 224f
225:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [esi+288]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	movdqu xmm2, XMMWORD PTR [esi+304]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	movdqu xmm2, XMMWORD PTR [esi+288]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	mov eax, edi
	test eax, 63
	je 226f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 228f
229:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 229b
228:
	jmp 227f
226:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 230f
	jmp 231f
230:
232:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 232b
231:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
227:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [edx]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	sub ebx, 4
	cmp ebx, 4
	jae 225b
224:
	test ebx, ebx
	je 233f
234:
	mov eax, edi
	test eax, 63
	je 235f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 237f
238:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 238b
237:
	jmp 236f
235:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 239f
	jmp 240f
239:
241:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 241b
240:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
236:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [edx]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	sub ebx, 1
	jne 234b
233:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
20:
	mov eax, DWORD PTR [esi+204]
	mov ecx, eax
	and ecx, 15
	mov DWORD PTR [esi+276], ecx
	sub eax, ecx
	add eax, DWORD PTR [esi+200]
	mov DWORD PTR [esi+216], eax
	test ecx, ecx
	je 242f
	mov ebx, DWORD PTR [esi+176]
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [ebx+240]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [ebx+244]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [ebx+248]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [ebx+252]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [esi+124], eax
	mov edx, esi
	add edx, 112
	mov ebx, 1
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov eax, 0
	mov DWORD PTR [esi+144], eax
	mov DWORD PTR [esi+148], eax
	mov DWORD PTR [esi+152], eax
	mov DWORD PTR [esi+156], eax
	mov edi, DWORD PTR [esi+216]
	mov edx, esi
	add edx, 144
	mov ecx, DWORD PTR [esi+276]
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
	mov eax, 128
	mov BYTE PTR [edx], al
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [esi+144]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [esi+148]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [esi+40]
	xor eax, DWORD PTR [esi+152]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [esi+156]
	mov DWORD PTR [esi+44], eax
	mov edi, DWORD PTR [esi+216]
	mov edx, esi
	add edx, 112
	mov ecx, DWORD PTR [esi+276]
244:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 244b
242:
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [esi+124], eax
	mov eax, DWORD PTR [esi+112]
	xor eax, DWORD PTR [esi+16]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+116]
	xor eax, DWORD PTR [esi+20]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+120]
	xor eax, DWORD PTR [esi+24]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+124]
	xor eax, DWORD PTR [esi+28]
	mov DWORD PTR [esi+124], eax
	mov eax, DWORD PTR [esi+112]
	xor eax, DWORD PTR [esi+64]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+116]
	xor eax, DWORD PTR [esi+68]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+120]
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+124]
	xor eax, DWORD PTR [esi+76]
	mov DWORD PTR [esi+124], eax
	mov edx, esi
	add edx, 112
	mov ebx, 1
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov eax, DWORD PTR [esi+112]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+116]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+120]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+124]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+48]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [esi+52]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [esi+56]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+12], eax
	mov edi, esi
	mov edx, DWORD PTR [esi+208]
	mov ecx, DWORD PTR [esi+212]
245:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 245b
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2608]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2636]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2624], ecx
	mov DWORD PTR [esp+2628], ecx
	mov DWORD PTR [esp+2632], ecx
	mov ecx, esp
	add ecx, 2624
246:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 246b
	mov ecx, 0
	lea esp, [esp+2636]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_ocb_open_ssse3:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+40], eax
	lea esp, [esp-2608]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+40], eax
	mov eax, esp
	add eax, 48
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+180], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+196], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+200], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+204], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+208], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esi+212], eax
	call {vg_aes_ocb_start_ssse3}
	mov ebx, DWORD PTR [esi+204]
	shr ebx, 4
	mov DWORD PTR [esi+280], ebx
	test ebx, ebx
	je 20f
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+288], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+292], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+296], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+300], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 2
	jb 21f
	mov eax, DWORD PTR [esi+288]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+288]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+292]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+304], eax
	mov eax, DWORD PTR [esi+292]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+296]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+308], eax
	mov eax, DWORD PTR [esi+296]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+300]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+312], eax
	mov eax, DWORD PTR [esi+300]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+316], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 4
	jb 22f
	mov eax, DWORD PTR [esi+304]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+304]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+308]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+320], eax
	mov eax, DWORD PTR [esi+308]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+312]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+324], eax
	mov eax, DWORD PTR [esi+312]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+316]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+328], eax
	mov eax, DWORD PTR [esi+316]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+332], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 8
	jb 23f
	mov eax, DWORD PTR [esi+320]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+320]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+324]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+336], eax
	mov eax, DWORD PTR [esi+324]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+328]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+340], eax
	mov eax, DWORD PTR [esi+328]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+332]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+344], eax
	mov eax, DWORD PTR [esi+332]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+348], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	jb 24f
	mov eax, DWORD PTR [esi+336]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+336]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+340]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+352], eax
	mov eax, DWORD PTR [esi+340]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+344]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+356], eax
	mov eax, DWORD PTR [esi+344]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+348]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+360], eax
	mov eax, DWORD PTR [esi+348]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+364], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 32
	jb 25f
	mov eax, DWORD PTR [esi+352]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+352]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+356]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+368], eax
	mov eax, DWORD PTR [esi+356]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+360]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+372], eax
	mov eax, DWORD PTR [esi+360]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+364]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+376], eax
	mov eax, DWORD PTR [esi+364]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+380], eax
25:
24:
23:
22:
21:
	mov eax, DWORD PTR [esi+200]
	mov DWORD PTR [esi+216], eax
	mov ebx, DWORD PTR [esi+280]
	mov edi, 1
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	cmp ebx, 4
	jb 26f
27:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [esi+288]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	movdqu xmm2, XMMWORD PTR [esi+304]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	movdqu xmm2, XMMWORD PTR [esi+288]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	mov eax, edi
	test eax, 63
	je 28f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 210f
211:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 211b
210:
	jmp 29f
28:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 212f
	jmp 213f
212:
214:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 214b
213:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
29:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [edx]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	sub ebx, 4
	cmp ebx, 4
	jae 27b
26:
	test ebx, ebx
	je 215f
216:
	mov eax, edi
	test eax, 63
	je 217f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 219f
220:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 220b
219:
	jmp 218f
217:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 221f
	jmp 222f
221:
223:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 223b
222:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
218:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [edx]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	sub ebx, 1
	jne 216b
215:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov edx, DWORD PTR [esi+200]
	mov ebx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_decrypt_blocks_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov eax, DWORD PTR [esi+224]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+228]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+232]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+236]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+200]
	mov DWORD PTR [esi+216], eax
	mov ebx, DWORD PTR [esi+280]
	mov edi, 1
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	cmp ebx, 4
	jb 224f
225:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [esi+288]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	movdqu xmm2, XMMWORD PTR [esi+304]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	movdqu xmm2, XMMWORD PTR [esi+288]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	mov eax, edi
	test eax, 63
	je 226f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 228f
229:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 229b
228:
	jmp 227f
226:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 230f
	jmp 231f
230:
232:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 232b
231:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
227:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [edx]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	sub ebx, 4
	cmp ebx, 4
	jae 225b
224:
	test ebx, ebx
	je 233f
234:
	mov eax, edi
	test eax, 63
	je 235f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 237f
238:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 238b
237:
	jmp 236f
235:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 239f
	jmp 240f
239:
241:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 241b
240:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
236:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [edx]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	sub ebx, 1
	jne 234b
233:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
20:
	mov eax, DWORD PTR [esi+204]
	mov ecx, eax
	and ecx, 15
	mov DWORD PTR [esi+276], ecx
	sub eax, ecx
	add eax, DWORD PTR [esi+200]
	mov DWORD PTR [esi+216], eax
	test ecx, ecx
	je 242f
	mov ebx, DWORD PTR [esi+176]
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [ebx+240]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [ebx+244]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [ebx+248]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [ebx+252]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [esi+124], eax
	mov edx, esi
	add edx, 112
	mov ebx, 1
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov edx, esi
	add edx, 112
	mov ecx, DWORD PTR [esi+276]
243:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
	mov eax, 0
	mov DWORD PTR [esi+144], eax
	mov DWORD PTR [esi+148], eax
	mov DWORD PTR [esi+152], eax
	mov DWORD PTR [esi+156], eax
	mov edi, DWORD PTR [esi+216]
	mov edx, esi
	add edx, 144
	mov ecx, DWORD PTR [esi+276]
244:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 244b
	mov eax, 128
	mov BYTE PTR [edx], al
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [esi+144]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [esi+148]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [esi+40]
	xor eax, DWORD PTR [esi+152]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [esi+156]
	mov DWORD PTR [esi+44], eax
242:
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [esi+124], eax
	mov eax, DWORD PTR [esi+112]
	xor eax, DWORD PTR [esi+16]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+116]
	xor eax, DWORD PTR [esi+20]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+120]
	xor eax, DWORD PTR [esi+24]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+124]
	xor eax, DWORD PTR [esi+28]
	mov DWORD PTR [esi+124], eax
	mov eax, DWORD PTR [esi+112]
	xor eax, DWORD PTR [esi+64]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+116]
	xor eax, DWORD PTR [esi+68]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+120]
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+124]
	xor eax, DWORD PTR [esi+76]
	mov DWORD PTR [esi+124], eax
	mov edx, esi
	add edx, 112
	mov ebx, 1
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov eax, DWORD PTR [esi+112]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esi+116]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esi+120]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esi+124]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esi+144]
	xor eax, DWORD PTR [esi+48]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esi+148]
	xor eax, DWORD PTR [esi+52]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esi+152]
	xor eax, DWORD PTR [esi+56]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esi+156]
	xor eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+156], eax
	mov edi, DWORD PTR [esi+208]
	mov edx, esi
	mov ecx, DWORD PTR [esi+212]
245:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 245b
	mov edx, 0
	mov edi, esi
	mov ecx, DWORD PTR [esi+212]
246:
	movzx eax, BYTE PTR [edi]
	movzx ebx, BYTE PTR [edi+144]
	xor eax, ebx
	or edx, eax
	add edi, 1
	sub ecx, 1
	jne 246b
	sub edx, 1
	shr edx, 31
	mov DWORD PTR [esi+284], edx
	mov edi, DWORD PTR [esi+200]
	mov ecx, DWORD PTR [esi+204]
	mov edx, 0
	sub edx, DWORD PTR [esi+284]
	movd xmm0, edx
	pshufd xmm0, xmm0, 0
	mov eax, ecx
	shr eax, 4
	and ecx, 15
	test eax, eax
	je 247f
248:
	movdqu xmm1, XMMWORD PTR [edi]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [edi], xmm1
	add edi, 16
	sub eax, 1
	jne 248b
247:
	test ecx, ecx
	je 249f
250:
	movzx eax, BYTE PTR [edi]
	and eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	sub ecx, 1
	jne 250b
249:
	mov eax, DWORD PTR [esi+284]
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2608]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2636]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2624], ecx
	mov DWORD PTR [esp+2628], ecx
	mov DWORD PTR [esp+2632], ecx
	mov ecx, esp
	add ecx, 2624
251:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 251b
	mov ecx, 0
	lea esp, [esp+2636]
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_ocb_init:
	push ebp
	mov ebp, esp
	lea esp, [esp-28]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+12], eax
	lea esp, [esp-2580]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2584]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2588]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2592]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [esi+188]
	mov edx, DWORD PTR [esi+176]
	add esi, 512
	push esi
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edx, DWORD PTR [esi+176]
	mov eax, 0
	mov DWORD PTR [edx+240], eax
	mov DWORD PTR [edx+244], eax
	mov DWORD PTR [edx+248], eax
	mov DWORD PTR [edx+252], eax
	mov eax, edx
	mov ecx, DWORD PTR [esi+188]
	shr ecx, 2
	add ecx, 6
	add edx, 240
	mov ebx, 1
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2580]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2604]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2560], xmm0
	movdqu XMMWORD PTR [esp+2576], xmm0
	mov DWORD PTR [esp+2592], ecx
	mov DWORD PTR [esp+2596], ecx
	mov DWORD PTR [esp+2600], ecx
	mov ecx, esp
	add ecx, 2560
20:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 20b
	mov ecx, 0
	lea esp, [esp+2604]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_aes_ocb_seal:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+40], eax
	lea esp, [esp-2608]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+40], eax
	mov eax, esp
	add eax, 48
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+180], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+196], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+200], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+204], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+208], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esi+212], eax
	call {vg_aes_ocb_start}
	mov ebx, DWORD PTR [esi+204]
	shr ebx, 4
	mov DWORD PTR [esi+280], ebx
	test ebx, ebx
	je 20f
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+288], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+292], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+296], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+300], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 2
	jb 21f
	mov eax, DWORD PTR [esi+288]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+288]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+292]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+304], eax
	mov eax, DWORD PTR [esi+292]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+296]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+308], eax
	mov eax, DWORD PTR [esi+296]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+300]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+312], eax
	mov eax, DWORD PTR [esi+300]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+316], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 4
	jb 22f
	mov eax, DWORD PTR [esi+304]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+304]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+308]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+320], eax
	mov eax, DWORD PTR [esi+308]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+312]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+324], eax
	mov eax, DWORD PTR [esi+312]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+316]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+328], eax
	mov eax, DWORD PTR [esi+316]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+332], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 8
	jb 23f
	mov eax, DWORD PTR [esi+320]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+320]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+324]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+336], eax
	mov eax, DWORD PTR [esi+324]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+328]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+340], eax
	mov eax, DWORD PTR [esi+328]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+332]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+344], eax
	mov eax, DWORD PTR [esi+332]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+348], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	jb 24f
	mov eax, DWORD PTR [esi+336]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+336]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+340]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+352], eax
	mov eax, DWORD PTR [esi+340]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+344]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+356], eax
	mov eax, DWORD PTR [esi+344]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+348]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+360], eax
	mov eax, DWORD PTR [esi+348]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+364], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 32
	jb 25f
	mov eax, DWORD PTR [esi+352]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+352]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+356]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+368], eax
	mov eax, DWORD PTR [esi+356]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+360]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+372], eax
	mov eax, DWORD PTR [esi+360]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+364]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+376], eax
	mov eax, DWORD PTR [esi+364]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+380], eax
25:
24:
23:
22:
21:
	mov eax, DWORD PTR [esi+200]
	mov DWORD PTR [esi+216], eax
	mov ebx, DWORD PTR [esi+280]
	mov edi, 1
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	cmp ebx, 4
	jb 26f
27:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [esi+288]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm1, xmm3
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	movdqu xmm2, XMMWORD PTR [esi+304]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm1, xmm3
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	movdqu xmm2, XMMWORD PTR [esi+288]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm1, xmm3
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	mov eax, edi
	test eax, 63
	je 28f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 210f
211:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 211b
210:
	jmp 29f
28:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 212f
	jmp 213f
212:
214:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 214b
213:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
29:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [edx]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm1, xmm3
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	sub ebx, 4
	cmp ebx, 4
	jae 27b
26:
	test ebx, ebx
	je 215f
216:
	mov eax, edi
	test eax, 63
	je 217f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 219f
220:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 220b
219:
	jmp 218f
217:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 221f
	jmp 222f
221:
223:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 223b
222:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
218:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [edx]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm1, xmm3
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	sub ebx, 1
	jne 216b
215:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov edx, DWORD PTR [esi+200]
	mov ebx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov eax, DWORD PTR [esi+224]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+228]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+232]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+236]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+200]
	mov DWORD PTR [esi+216], eax
	mov ebx, DWORD PTR [esi+280]
	mov edi, 1
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	cmp ebx, 4
	jb 224f
225:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [esi+288]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	movdqu xmm2, XMMWORD PTR [esi+304]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	movdqu xmm2, XMMWORD PTR [esi+288]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	mov eax, edi
	test eax, 63
	je 226f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 228f
229:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 229b
228:
	jmp 227f
226:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 230f
	jmp 231f
230:
232:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 232b
231:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
227:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [edx]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	sub ebx, 4
	cmp ebx, 4
	jae 225b
224:
	test ebx, ebx
	je 233f
234:
	mov eax, edi
	test eax, 63
	je 235f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 237f
238:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 238b
237:
	jmp 236f
235:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 239f
	jmp 240f
239:
241:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 241b
240:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
236:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [edx]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	sub ebx, 1
	jne 234b
233:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
20:
	mov eax, DWORD PTR [esi+204]
	mov ecx, eax
	and ecx, 15
	mov DWORD PTR [esi+276], ecx
	sub eax, ecx
	add eax, DWORD PTR [esi+200]
	mov DWORD PTR [esi+216], eax
	test ecx, ecx
	je 242f
	mov ebx, DWORD PTR [esi+176]
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [ebx+240]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [ebx+244]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [ebx+248]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [ebx+252]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [esi+124], eax
	mov edx, esi
	add edx, 112
	mov ebx, 1
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov eax, 0
	mov DWORD PTR [esi+144], eax
	mov DWORD PTR [esi+148], eax
	mov DWORD PTR [esi+152], eax
	mov DWORD PTR [esi+156], eax
	mov edi, DWORD PTR [esi+216]
	mov edx, esi
	add edx, 144
	mov ecx, DWORD PTR [esi+276]
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
	mov eax, 128
	mov BYTE PTR [edx], al
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [esi+144]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [esi+148]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [esi+40]
	xor eax, DWORD PTR [esi+152]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [esi+156]
	mov DWORD PTR [esi+44], eax
	mov edi, DWORD PTR [esi+216]
	mov edx, esi
	add edx, 112
	mov ecx, DWORD PTR [esi+276]
244:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 244b
242:
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [esi+124], eax
	mov eax, DWORD PTR [esi+112]
	xor eax, DWORD PTR [esi+16]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+116]
	xor eax, DWORD PTR [esi+20]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+120]
	xor eax, DWORD PTR [esi+24]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+124]
	xor eax, DWORD PTR [esi+28]
	mov DWORD PTR [esi+124], eax
	mov eax, DWORD PTR [esi+112]
	xor eax, DWORD PTR [esi+64]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+116]
	xor eax, DWORD PTR [esi+68]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+120]
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+124]
	xor eax, DWORD PTR [esi+76]
	mov DWORD PTR [esi+124], eax
	mov edx, esi
	add edx, 112
	mov ebx, 1
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov eax, DWORD PTR [esi+112]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+116]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+120]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+124]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+48]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [esi+52]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [esi+56]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+12], eax
	mov edi, esi
	mov edx, DWORD PTR [esi+208]
	mov ecx, DWORD PTR [esi+212]
245:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 245b
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2608]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2636]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2624], ecx
	mov DWORD PTR [esp+2628], ecx
	mov DWORD PTR [esp+2632], ecx
	mov ecx, esp
	add ecx, 2624
246:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 246b
	mov ecx, 0
	lea esp, [esp+2636]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_ocb_open:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+40], eax
	lea esp, [esp-2608]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+40], eax
	mov eax, esp
	add eax, 48
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+180], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+196], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+200], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+204], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+208], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esi+212], eax
	call {vg_aes_ocb_start}
	mov ebx, DWORD PTR [esi+204]
	shr ebx, 4
	mov DWORD PTR [esi+280], ebx
	test ebx, ebx
	je 20f
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+288], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+292], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+296], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+300], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 2
	jb 21f
	mov eax, DWORD PTR [esi+288]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+288]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+292]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+304], eax
	mov eax, DWORD PTR [esi+292]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+296]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+308], eax
	mov eax, DWORD PTR [esi+296]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+300]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+312], eax
	mov eax, DWORD PTR [esi+300]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+316], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 4
	jb 22f
	mov eax, DWORD PTR [esi+304]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+304]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+308]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+320], eax
	mov eax, DWORD PTR [esi+308]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+312]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+324], eax
	mov eax, DWORD PTR [esi+312]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+316]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+328], eax
	mov eax, DWORD PTR [esi+316]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+332], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 8
	jb 23f
	mov eax, DWORD PTR [esi+320]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+320]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+324]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+336], eax
	mov eax, DWORD PTR [esi+324]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+328]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+340], eax
	mov eax, DWORD PTR [esi+328]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+332]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+344], eax
	mov eax, DWORD PTR [esi+332]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+348], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	jb 24f
	mov eax, DWORD PTR [esi+336]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+336]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+340]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+352], eax
	mov eax, DWORD PTR [esi+340]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+344]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+356], eax
	mov eax, DWORD PTR [esi+344]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+348]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+360], eax
	mov eax, DWORD PTR [esi+348]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+364], eax
	mov eax, DWORD PTR [esi+280]
	cmp eax, 32
	jb 25f
	mov eax, DWORD PTR [esi+352]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+352]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+356]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+368], eax
	mov eax, DWORD PTR [esi+356]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+360]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+372], eax
	mov eax, DWORD PTR [esi+360]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+364]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+376], eax
	mov eax, DWORD PTR [esi+364]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+380], eax
25:
24:
23:
22:
21:
	mov eax, DWORD PTR [esi+200]
	mov DWORD PTR [esi+216], eax
	mov ebx, DWORD PTR [esi+280]
	mov edi, 1
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	cmp ebx, 4
	jb 26f
27:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [esi+288]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	movdqu xmm2, XMMWORD PTR [esi+304]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	movdqu xmm2, XMMWORD PTR [esi+288]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	mov eax, edi
	test eax, 63
	je 28f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 210f
211:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 211b
210:
	jmp 29f
28:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 212f
	jmp 213f
212:
214:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 214b
213:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
29:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [edx]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	sub ebx, 4
	cmp ebx, 4
	jae 27b
26:
	test ebx, ebx
	je 215f
216:
	mov eax, edi
	test eax, 63
	je 217f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 219f
220:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 220b
219:
	jmp 218f
217:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 221f
	jmp 222f
221:
223:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 223b
222:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
218:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [edx]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	sub ebx, 1
	jne 216b
215:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov edx, DWORD PTR [esi+200]
	mov ebx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_decrypt_blocks}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov eax, DWORD PTR [esi+224]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+228]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+232]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+236]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+200]
	mov DWORD PTR [esi+216], eax
	mov ebx, DWORD PTR [esi+280]
	mov edi, 1
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	cmp ebx, 4
	jb 224f
225:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [esi+288]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	movdqu xmm2, XMMWORD PTR [esi+304]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	movdqu xmm2, XMMWORD PTR [esi+288]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	mov eax, edi
	test eax, 63
	je 226f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 228f
229:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 229b
228:
	jmp 227f
226:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 230f
	jmp 231f
230:
232:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 232b
231:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
227:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [edx]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	sub ebx, 4
	cmp ebx, 4
	jae 225b
224:
	test ebx, ebx
	je 233f
234:
	mov eax, edi
	test eax, 63
	je 235f
	mov edx, esi
	add edx, 288
	test eax, 1
	jne 237f
238:
	add edx, 16
	shr eax, 1
	test eax, 1
	je 238b
237:
	jmp 236f
235:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [esi+108], eax
	mov eax, edi
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 239f
	jmp 240f
239:
241:
	mov eax, DWORD PTR [esi+96]
	bswap eax
	shr eax, 31
	mov edx, 0
	sub edx, eax
	and edx, 135
	mov eax, DWORD PTR [esi+96]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+100]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+104]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	bswap eax
	add eax, eax
	mov ecx, DWORD PTR [esi+108]
	bswap ecx
	shr ecx, 31
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	bswap eax
	add eax, eax
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+220]
	shr eax, 1
	mov DWORD PTR [esi+220], eax
	test eax, 1
	je 241b
240:
	movdqu xmm0, XMMWORD PTR [esi+16]
	movdqu xmm1, XMMWORD PTR [esi+32]
	mov edx, esi
	add edx, 96
236:
	mov ecx, DWORD PTR [esi+216]
	movdqu xmm2, XMMWORD PTR [edx]
	pxor xmm0, xmm2
	movdqu xmm3, XMMWORD PTR [ecx]
	pxor xmm3, xmm0
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [ecx], xmm3
	add ecx, 16
	mov DWORD PTR [esi+216], ecx
	add edi, 1
	sub ebx, 1
	jne 234b
233:
	movdqu XMMWORD PTR [esi+16], xmm0
	movdqu XMMWORD PTR [esi+32], xmm1
20:
	mov eax, DWORD PTR [esi+204]
	mov ecx, eax
	and ecx, 15
	mov DWORD PTR [esi+276], ecx
	sub eax, ecx
	add eax, DWORD PTR [esi+200]
	mov DWORD PTR [esi+216], eax
	test ecx, ecx
	je 242f
	mov ebx, DWORD PTR [esi+176]
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [ebx+240]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [ebx+244]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [ebx+248]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [ebx+252]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [esi+124], eax
	mov edx, esi
	add edx, 112
	mov ebx, 1
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov edx, esi
	add edx, 112
	mov ecx, DWORD PTR [esi+276]
243:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
	mov eax, 0
	mov DWORD PTR [esi+144], eax
	mov DWORD PTR [esi+148], eax
	mov DWORD PTR [esi+152], eax
	mov DWORD PTR [esi+156], eax
	mov edi, DWORD PTR [esi+216]
	mov edx, esi
	add edx, 144
	mov ecx, DWORD PTR [esi+276]
244:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 244b
	mov eax, 128
	mov BYTE PTR [edx], al
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [esi+144]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [esi+148]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [esi+40]
	xor eax, DWORD PTR [esi+152]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [esi+156]
	mov DWORD PTR [esi+44], eax
242:
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [esi+124], eax
	mov eax, DWORD PTR [esi+112]
	xor eax, DWORD PTR [esi+16]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+116]
	xor eax, DWORD PTR [esi+20]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+120]
	xor eax, DWORD PTR [esi+24]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+124]
	xor eax, DWORD PTR [esi+28]
	mov DWORD PTR [esi+124], eax
	mov eax, DWORD PTR [esi+112]
	xor eax, DWORD PTR [esi+64]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+116]
	xor eax, DWORD PTR [esi+68]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+120]
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+124]
	xor eax, DWORD PTR [esi+76]
	mov DWORD PTR [esi+124], eax
	mov edx, esi
	add edx, 112
	mov ebx, 1
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	add esi, 512
	push esi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov eax, DWORD PTR [esi+112]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esi+116]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esi+120]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esi+124]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esi+144]
	xor eax, DWORD PTR [esi+48]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esi+148]
	xor eax, DWORD PTR [esi+52]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esi+152]
	xor eax, DWORD PTR [esi+56]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esi+156]
	xor eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+156], eax
	mov edi, DWORD PTR [esi+208]
	mov edx, esi
	mov ecx, DWORD PTR [esi+212]
245:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 245b
	mov edx, 0
	mov edi, esi
	mov ecx, DWORD PTR [esi+212]
246:
	movzx eax, BYTE PTR [edi]
	movzx ebx, BYTE PTR [edi+144]
	xor eax, ebx
	or edx, eax
	add edi, 1
	sub ecx, 1
	jne 246b
	sub edx, 1
	shr edx, 31
	mov DWORD PTR [esi+284], edx
	mov edi, DWORD PTR [esi+200]
	mov ecx, DWORD PTR [esi+204]
	mov edx, 0
	sub edx, DWORD PTR [esi+284]
	movd xmm0, edx
	pshufd xmm0, xmm0, 0
	mov eax, ecx
	shr eax, 4
	and ecx, 15
	test eax, eax
	je 247f
248:
	movdqu xmm1, XMMWORD PTR [edi]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [edi], xmm1
	add edi, 16
	sub eax, 1
	jne 248b
247:
	test ecx, ecx
	je 249f
250:
	movzx eax, BYTE PTR [edi]
	and eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	sub ecx, 1
	jne 250b
249:
	mov eax, DWORD PTR [esi+284]
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2608]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2636]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2624], ecx
	mov DWORD PTR [esp+2628], ecx
	mov DWORD PTR [esp+2632], ecx
	mov ecx, esp
	add ecx, 2624
251:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 251b
	mov ecx, 0
	lea esp, [esp+2636]
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6
