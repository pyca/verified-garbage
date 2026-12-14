// The functions of `src/internal/vg_rsa_public_precomputed_checked_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_public_precomputed_checked_ifma:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	xor r11d, r11d
	xor r10d, r10d
20:
	ror r11, 56
	movzx eax, BYTE PTR [r8+r10*1]
	add r11, rax
	mov rax, r11
	shr rax, 33
	cmp rax, 1
	sbb rax, rax
	and r11, rax
	xor rax, -1
	shr rax, 30
	or r11, rax
	add r10, 1
	cmp r10, r9
	jne 20b
	mov rax, r11
	shr rax, 33
	mov r10, r11
	and r10, 1
	xor r10, 1
	or rax, r10
	cmp r11, 3
	sbb r10, r10
	or rax, r10
	test rax, rax
	jne 21f
	mov r11, QWORD PTR [rsp+24]
	mov QWORD PTR [r11], rbx
	mov QWORD PTR [r11+8], rbp
	mov QWORD PTR [r11+16], r12
	mov QWORD PTR [r11+24], r13
	mov QWORD PTR [r11+32], r14
	mov QWORD PTR [r11+40], r15
	mov QWORD PTR [r11+128], rdi
	mov QWORD PTR [r11+136], rdx
	mov QWORD PTR [r11+144], rsi
	mov QWORD PTR [r11+152], r8
	mov QWORD PTR [r11+160], r9
	mov rax, QWORD PTR [rsp+8]
	mov QWORD PTR [r11+168], rax
	mov rdi, r11
	mov rcx, QWORD PTR [rdi+144]
	mov r12, rcx
	add r12, 7
	shr r12, 3
	mov QWORD PTR [rdi+48], r12
	mov rax, r12
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov rdx, rdi
	add rdx, 256
	mov QWORD PTR [rdi+64], rdx
	add rdx, rax
	mov QWORD PTR [rdi+72], rdx
	add rdx, rax
	mov QWORD PTR [rdi+80], rdx
	add rdx, rax
	mov QWORD PTR [rdi+88], rdx
	add rdx, rax
	mov QWORD PTR [rdi+96], rdx
	add rdx, rax
	mov QWORD PTR [rdi+104], rdx
	add rdx, rax
	mov QWORD PTR [rdi+112], rdx
	add rdx, rax
	mov QWORD PTR [rdi+120], rdx
	add rdx, rax
	mov rsi, QWORD PTR [rdi+136]
	mov rbx, QWORD PTR [rdi+64]
	xor r14d, r14d
23:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 23b
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	add rsi, rax
	mov rbx, QWORD PTR [rdi+96]
	xor r14d, r14d
24:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 24b
	mov r10, QWORD PTR [rdi+64]
	xor ebp, ebp
	mov rax, r12
	and rax, 7
	cmp rax, 0
	je 25f
	xor r14d, r14d
27:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 27b
	jmp 26f
25:
	xor r14d, r14d
28:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov rax, QWORD PTR [rbx+r14*8+8]
	sbb rax, QWORD PTR [r10+r14*8+8]
	mov rax, QWORD PTR [rbx+r14*8+16]
	sbb rax, QWORD PTR [r10+r14*8+16]
	mov rax, QWORD PTR [rbx+r14*8+24]
	sbb rax, QWORD PTR [r10+r14*8+24]
	mov rax, QWORD PTR [rbx+r14*8+32]
	sbb rax, QWORD PTR [r10+r14*8+32]
	mov rax, QWORD PTR [rbx+r14*8+40]
	sbb rax, QWORD PTR [r10+r14*8+40]
	mov rax, QWORD PTR [rbx+r14*8+48]
	sbb rax, QWORD PTR [r10+r14*8+48]
	mov rax, QWORD PTR [rbx+r14*8+56]
	sbb rax, QWORD PTR [r10+r14*8+56]
	sbb rbp, rbp
	add r14, 8
	cmp r14, r12
	jne 28b
26:
	mov rax, QWORD PTR [r10]
	and rax, 1
	and rax, rbp
	mov rdx, QWORD PTR [r10+r12*8-8]
	cmp rdx, 1
	sbb rdx, rdx
	add rdx, 1
	and rax, rdx
	test rax, rax
	je 29f
	mov rsi, QWORD PTR [rdi+168]
	mov rcx, QWORD PTR [rdi+144]
	mov rbx, QWORD PTR [rdi+72]
	mov rax, rcx
	and rax, 7
	cmp rax, 0
	je 211f
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
213:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 214f
	jmp 215f
214:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
215:
	test rdx, rdx
	jne 213b
	jmp 212f
211:
	mov r14, rsi
	add r14, rcx
	xor edx, edx
216:
	sub r14, 8
	mov rax, QWORD PTR [r14]
	bswap rax
	mov QWORD PTR [rbx+rdx*1], rax
	add rdx, 8
	cmp rdx, rcx
	jne 216b
212:
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+64]
	xor ebp, ebp
	mov rax, r12
	and rax, 7
	cmp rax, 0
	je 217f
	xor r14d, r14d
219:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 219b
	jmp 218f
217:
	xor r14d, r14d
220:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov rax, QWORD PTR [rbx+r14*8+8]
	sbb rax, QWORD PTR [r10+r14*8+8]
	mov rax, QWORD PTR [rbx+r14*8+16]
	sbb rax, QWORD PTR [r10+r14*8+16]
	mov rax, QWORD PTR [rbx+r14*8+24]
	sbb rax, QWORD PTR [r10+r14*8+24]
	mov rax, QWORD PTR [rbx+r14*8+32]
	sbb rax, QWORD PTR [r10+r14*8+32]
	mov rax, QWORD PTR [rbx+r14*8+40]
	sbb rax, QWORD PTR [r10+r14*8+40]
	mov rax, QWORD PTR [rbx+r14*8+48]
	sbb rax, QWORD PTR [r10+r14*8+48]
	mov rax, QWORD PTR [rbx+r14*8+56]
	sbb rax, QWORD PTR [r10+r14*8+56]
	sbb rbp, rbp
	add r14, 8
	cmp r14, r12
	jne 220b
218:
	mov QWORD PTR [rdi+176], rbp
	mov rbx, QWORD PTR [r10]
	mov rcx, rbx
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	xor r15d, r15d
	sub r15, rcx
	mov QWORD PTR [rdi+56], r15
	mov edx, 1
	xor ecx, ecx
	mov r8, QWORD PTR [rdi+120]
	xor eax, eax
	xor r14d, r14d
221:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 221b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov r8, QWORD PTR [rdi+152]
	mov r9, QWORD PTR [rdi+160]
	xor r11d, r11d
	xor r10d, r10d
222:
	ror r11, 56
	movzx eax, BYTE PTR [r8+r10*1]
	add r11, rax
	mov rax, r11
	shr rax, 33
	cmp rax, 1
	sbb rax, rax
	and r11, rax
	xor rax, -1
	shr rax, 30
	or r11, rax
	add r10, 1
	cmp r10, r9
	jne 222b
	mov rax, r11
	shr rax, 33
	mov r10, r11
	and r10, 1
	xor r10, 1
	or rax, r10
	cmp r11, 3
	sbb r10, r10
	or rax, r10
	test rax, rax
	cmp r11, 65537
	je 223f
	xor eax, eax
	cmp rax, 1
	jmp 224f
223:
	mov rax, QWORD PTR [rdi+48]
	cmp rax, 32
	je 225f
	mov rax, QWORD PTR [rdi+48]
	cmp rax, 48
	je 227f
	mov rax, QWORD PTR [rdi+48]
	cmp rax, 64
	jmp 228f
227:
	cmp r11, r11
228:
	jmp 226f
225:
	cmp r11, r11
226:
224:
	je 229f
	mov edx, 5
	mov ecx, 1
	mov r8d, 4
	call {vg_rsa_mont_mul_adx}
	mov r8, QWORD PTR [rdi+152]
	mov r9, QWORD PTR [rdi+160]
	xor r11d, r11d
	xor r10d, r10d
231:
	ror r11, 56
	movzx eax, BYTE PTR [r8+r10*1]
	add r11, rax
	mov rax, r11
	shr rax, 33
	cmp rax, 1
	sbb rax, rax
	and r11, rax
	xor rax, -1
	shr rax, 30
	or r11, rax
	add r10, 1
	cmp r10, r9
	jne 231b
	mov rax, r11
	shr rax, 33
	mov r10, r11
	and r10, 1
	xor r10, 1
	or rax, r10
	cmp r11, 3
	sbb r10, r10
	or rax, r10
	test rax, rax
	cmp r11, 65537
	je 232f
	xor eax, eax
	mov QWORD PTR [rdi+184], rax
	mov QWORD PTR [rdi+216], rax
234:
	mov rax, QWORD PTR [rdi+152]
	mov rcx, QWORD PTR [rdi+184]
	movzx eax, BYTE PTR [rax+rcx*1]
	add rcx, 1
	sub rcx, QWORD PTR [rdi+160]
	cmp rcx, 1
	sbb rcx, rcx
	sub rcx, 1
	and rax, rcx
	mov QWORD PTR [rdi+200], rax
	mov eax, 8
	mov QWORD PTR [rdi+192], rax
235:
	mov rax, QWORD PTR [rdi+216]
	test rax, rax
	jne 236f
	jmp 237f
236:
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
237:
	mov rax, QWORD PTR [rdi+200]
	shr rax, 7
	and rax, 1
	jne 238f
	jmp 239f
238:
	mov rax, QWORD PTR [rdi+216]
	test rax, rax
	jne 240f
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+104]
	mov rbx, QWORD PTR [rdi+112]
	xor r14d, r14d
242:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 242b
	mov eax, 1
	mov QWORD PTR [rdi+216], rax
	jmp 241f
240:
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call {vg_rsa_mont_mul_adx}
241:
239:
	mov rax, QWORD PTR [rdi+200]
	add rax, rax
	mov QWORD PTR [rdi+200], rax
	mov rax, QWORD PTR [rdi+192]
	sub rax, 1
	mov QWORD PTR [rdi+192], rax
	jne 235b
	mov rax, QWORD PTR [rdi+184]
	add rax, 1
	mov QWORD PTR [rdi+184], rax
	cmp rax, QWORD PTR [rdi+160]
	jne 234b
	jmp 233f
232:
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+104]
	mov rbx, QWORD PTR [rdi+112]
	xor r14d, r14d
243:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 243b
	mov eax, 1
	mov QWORD PTR [rdi+216], rax
	mov eax, 16
	mov QWORD PTR [rdi+184], rax
244:
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov rax, QWORD PTR [rdi+184]
	sub rax, 1
	mov QWORD PTR [rdi+184], rax
	jne 244b
233:
	mov edx, 6
	mov ecx, 1
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	jmp 230f
229:
	mov rax, QWORD PTR [rdi+48]
	cmp rax, 32
	je 245f
	mov rax, QWORD PTR [rdi+48]
	cmp rax, 48
	je 247f
	mov rbx, rdi
	add rbx, 1312
	movabs r12, 4503599627370495
	mov rsi, rdi
	add rsi, 256
	mov r11, rbx
	add r11, 0
	call {vg_ifma_to52_4096}
	mov rax, QWORD PTR [rdi+56]
	and rax, r12
	mov QWORD PTR [rbx+640], rax
	mov QWORD PTR [rbx+648], rax
	mov QWORD PTR [rbx+656], rax
	mov QWORD PTR [rbx+664], rax
	mov rsi, rdi
	add rsi, 2368
	mov r11, rbx
	add r11, 1584
	call {vg_ifma_to52_4096}
	xor r13d, r13d
249:
	cmp r13, 1
	je 250f
	cmp r13, 2
	je 252f
	cmp r13, 19
	je 254f
	mov r8, rbx
	add r8, 1584
	mov r9, rbx
	add r9, 1584
	mov r11, rbx
	add r11, 1584
	jmp 255f
254:
	mov r8, rbx
	add r8, 1584
	mov r9, rbx
	add r9, 2224
	mov r11, rbx
	add r11, 1584
255:
	jmp 253f
252:
	mov rsi, rdi
	add rsi, 784
	mov r11, rbx
	add r11, 2224
	call {vg_ifma_to52_4096}
	mov r8, rbx
	add r8, 2224
	mov r9, rbx
	add r9, 1584
	mov r11, rbx
	add r11, 1584
253:
	jmp 251f
250:
	mov r11, rbx
	xor eax, eax
	mov QWORD PTR [r11+2224], rax
	mov QWORD PTR [r11+2256], rax
	mov QWORD PTR [r11+2288], rax
	mov QWORD PTR [r11+2320], rax
	mov QWORD PTR [r11+2352], rax
	mov QWORD PTR [r11+2384], rax
	mov QWORD PTR [r11+2416], rax
	mov QWORD PTR [r11+2448], rax
	mov QWORD PTR [r11+2480], rax
	mov QWORD PTR [r11+2512], rax
	mov QWORD PTR [r11+2544], rax
	mov QWORD PTR [r11+2576], rax
	mov QWORD PTR [r11+2608], rax
	mov QWORD PTR [r11+2640], rax
	mov QWORD PTR [r11+2672], rax
	mov QWORD PTR [r11+2704], rax
	mov QWORD PTR [r11+2736], rax
	mov QWORD PTR [r11+2768], rax
	mov QWORD PTR [r11+2800], rax
	mov QWORD PTR [r11+2832], rax
	mov QWORD PTR [r11+2232], rax
	mov QWORD PTR [r11+2264], rax
	mov QWORD PTR [r11+2296], rax
	mov QWORD PTR [r11+2328], rax
	mov QWORD PTR [r11+2360], rax
	mov QWORD PTR [r11+2392], rax
	mov QWORD PTR [r11+2424], rax
	mov QWORD PTR [r11+2456], rax
	mov QWORD PTR [r11+2488], rax
	mov QWORD PTR [r11+2520], rax
	mov QWORD PTR [r11+2552], rax
	mov QWORD PTR [r11+2584], rax
	mov QWORD PTR [r11+2616], rax
	mov QWORD PTR [r11+2648], rax
	mov QWORD PTR [r11+2680], rax
	mov QWORD PTR [r11+2712], rax
	mov QWORD PTR [r11+2744], rax
	mov QWORD PTR [r11+2776], rax
	mov QWORD PTR [r11+2808], rax
	mov QWORD PTR [r11+2840], rax
	mov QWORD PTR [r11+2240], rax
	mov QWORD PTR [r11+2272], rax
	mov QWORD PTR [r11+2304], rax
	mov QWORD PTR [r11+2336], rax
	mov QWORD PTR [r11+2368], rax
	mov QWORD PTR [r11+2400], rax
	mov QWORD PTR [r11+2432], rax
	mov QWORD PTR [r11+2464], rax
	mov QWORD PTR [r11+2496], rax
	mov QWORD PTR [r11+2528], rax
	mov QWORD PTR [r11+2560], rax
	mov QWORD PTR [r11+2592], rax
	mov QWORD PTR [r11+2624], rax
	mov QWORD PTR [r11+2656], rax
	mov QWORD PTR [r11+2688], rax
	mov QWORD PTR [r11+2720], rax
	mov QWORD PTR [r11+2752], rax
	mov QWORD PTR [r11+2784], rax
	mov QWORD PTR [r11+2816], rax
	mov QWORD PTR [r11+2848], rax
	mov QWORD PTR [r11+2248], rax
	mov QWORD PTR [r11+2280], rax
	mov QWORD PTR [r11+2312], rax
	mov QWORD PTR [r11+2344], rax
	mov QWORD PTR [r11+2376], rax
	mov QWORD PTR [r11+2408], rax
	mov QWORD PTR [r11+2440], rax
	mov QWORD PTR [r11+2472], rax
	mov QWORD PTR [r11+2504], rax
	mov QWORD PTR [r11+2536], rax
	mov QWORD PTR [r11+2568], rax
	mov QWORD PTR [r11+2600], rax
	mov QWORD PTR [r11+2632], rax
	mov QWORD PTR [r11+2664], rax
	mov QWORD PTR [r11+2696], rax
	mov QWORD PTR [r11+2728], rax
	mov QWORD PTR [r11+2760], rax
	mov QWORD PTR [r11+2792], rax
	mov QWORD PTR [r11+2824], rax
	mov QWORD PTR [r11+2856], rax
	movabs rax, 281474976710656
	mov QWORD PTR [r11+2352], rax
	mov r8, rbx
	add r8, 1584
	mov r9, rbx
	add r9, 2224
	mov r11, rbx
	add r11, 1584
251:
	call {vg_ifma_mont_mul_4096}
	add r13, 1
	cmp r13, 20
	jne 249b
	vzeroupper
	mov r11, rbx
	add r11, 1584
	mov r8, rbx
	xor eax, eax
	mov rcx, QWORD PTR [r11]
	or rax, rcx
	mov rcx, QWORD PTR [r11+32]
	ror rcx, 12
	movabs rbp, -4503599627370496
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+32]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+64]
	ror rcx, 24
	movabs rbp, -1099511627776
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+8], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+64]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+96]
	ror rcx, 36
	mov rbp, -268435456
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+16], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+96]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+128]
	ror rcx, 48
	mov rbp, -65536
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+24], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+128]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+160]
	ror rcx, 60
	mov rbp, -16
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+192]
	ror rcx, 8
	movabs rbp, -72057594037927936
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+32], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+192]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+224]
	ror rcx, 20
	movabs rbp, -17592186044416
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+40], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+224]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+256]
	ror rcx, 32
	movabs rbp, -4294967296
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+48], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+256]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+288]
	ror rcx, 44
	mov rbp, -1048576
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+56], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+288]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+320]
	ror rcx, 56
	mov rbp, -256
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+352]
	ror rcx, 4
	movabs rbp, -1152921504606846976
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+64], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+352]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+384]
	ror rcx, 16
	movabs rbp, -281474976710656
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+72], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+384]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+416]
	ror rcx, 28
	movabs rbp, -68719476736
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+80], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+416]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+448]
	ror rcx, 40
	mov rbp, -16777216
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+88], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+448]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+480]
	ror rcx, 52
	mov rbp, -4096
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+96], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+512]
	or rax, rcx
	mov rcx, QWORD PTR [r11+544]
	ror rcx, 12
	movabs rbp, -4503599627370496
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+104], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+544]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+576]
	ror rcx, 24
	movabs rbp, -1099511627776
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+112], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+576]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+608]
	ror rcx, 36
	mov rbp, -268435456
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+120], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+608]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+8]
	ror rcx, 48
	mov rbp, -65536
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+128], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+8]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+40]
	ror rcx, 60
	mov rbp, -16
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+72]
	ror rcx, 8
	movabs rbp, -72057594037927936
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+136], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+72]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+104]
	ror rcx, 20
	movabs rbp, -17592186044416
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+144], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+104]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+136]
	ror rcx, 32
	movabs rbp, -4294967296
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+152], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+136]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+168]
	ror rcx, 44
	mov rbp, -1048576
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+160], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+168]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+200]
	ror rcx, 56
	mov rbp, -256
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+232]
	ror rcx, 4
	movabs rbp, -1152921504606846976
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+168], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+232]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+264]
	ror rcx, 16
	movabs rbp, -281474976710656
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+176], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+264]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+296]
	ror rcx, 28
	movabs rbp, -68719476736
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+184], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+296]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+328]
	ror rcx, 40
	mov rbp, -16777216
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+192], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+328]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+360]
	ror rcx, 52
	mov rbp, -4096
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+200], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+392]
	or rax, rcx
	mov rcx, QWORD PTR [r11+424]
	ror rcx, 12
	movabs rbp, -4503599627370496
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+208], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+424]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+456]
	ror rcx, 24
	movabs rbp, -1099511627776
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+216], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+456]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+488]
	ror rcx, 36
	mov rbp, -268435456
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+224], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+488]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+520]
	ror rcx, 48
	mov rbp, -65536
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+232], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+520]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+552]
	ror rcx, 60
	mov rbp, -16
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+584]
	ror rcx, 8
	movabs rbp, -72057594037927936
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+240], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+584]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+616]
	ror rcx, 20
	movabs rbp, -17592186044416
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+248], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+616]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+16]
	ror rcx, 32
	movabs rbp, -4294967296
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+256], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+16]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+48]
	ror rcx, 44
	mov rbp, -1048576
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+264], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+48]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+80]
	ror rcx, 56
	mov rbp, -256
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+112]
	ror rcx, 4
	movabs rbp, -1152921504606846976
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+272], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+112]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+144]
	ror rcx, 16
	movabs rbp, -281474976710656
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+280], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+144]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+176]
	ror rcx, 28
	movabs rbp, -68719476736
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+288], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+176]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+208]
	ror rcx, 40
	mov rbp, -16777216
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+296], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+208]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+240]
	ror rcx, 52
	mov rbp, -4096
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+304], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+272]
	or rax, rcx
	mov rcx, QWORD PTR [r11+304]
	ror rcx, 12
	movabs rbp, -4503599627370496
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+312], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+304]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+336]
	ror rcx, 24
	movabs rbp, -1099511627776
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+320], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+336]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+368]
	ror rcx, 36
	mov rbp, -268435456
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+328], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+368]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+400]
	ror rcx, 48
	mov rbp, -65536
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+336], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+400]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+432]
	ror rcx, 60
	mov rbp, -16
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+464]
	ror rcx, 8
	movabs rbp, -72057594037927936
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+344], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+464]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+496]
	ror rcx, 20
	movabs rbp, -17592186044416
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+352], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+496]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+528]
	ror rcx, 32
	movabs rbp, -4294967296
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+360], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+528]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+560]
	ror rcx, 44
	mov rbp, -1048576
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+368], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+560]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+592]
	ror rcx, 56
	mov rbp, -256
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+624]
	ror rcx, 4
	movabs rbp, -1152921504606846976
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+376], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+624]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+24]
	ror rcx, 16
	movabs rbp, -281474976710656
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+384], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+24]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+56]
	ror rcx, 28
	movabs rbp, -68719476736
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+392], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+56]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+88]
	ror rcx, 40
	mov rbp, -16777216
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+400], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+88]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+120]
	ror rcx, 52
	mov rbp, -4096
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+408], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+152]
	or rax, rcx
	mov rcx, QWORD PTR [r11+184]
	ror rcx, 12
	movabs rbp, -4503599627370496
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+416], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+184]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+216]
	ror rcx, 24
	movabs rbp, -1099511627776
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+424], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+216]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+248]
	ror rcx, 36
	mov rbp, -268435456
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+432], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+248]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+280]
	ror rcx, 48
	mov rbp, -65536
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+440], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+280]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+312]
	ror rcx, 60
	mov rbp, -16
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+344]
	ror rcx, 8
	movabs rbp, -72057594037927936
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+448], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+344]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+376]
	ror rcx, 20
	movabs rbp, -17592186044416
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+456], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+376]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+408]
	ror rcx, 32
	movabs rbp, -4294967296
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+464], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+408]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+440]
	ror rcx, 44
	mov rbp, -1048576
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+472], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+440]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+472]
	ror rcx, 56
	mov rbp, -256
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+504]
	ror rcx, 4
	movabs rbp, -1152921504606846976
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+480], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+504]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+536]
	ror rcx, 16
	movabs rbp, -281474976710656
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+488], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+536]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+568]
	ror rcx, 28
	movabs rbp, -68719476736
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+496], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+568]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+600]
	ror rcx, 40
	mov rbp, -16777216
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+504], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+600]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+632]
	ror rcx, 52
	mov rbp, -4096
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+512], rax
	mov rbx, rdi
	add rbx, 3424
	mov r10, rdi
	add r10, 256
	mov r12d, 64
	mov rsi, rdi
	add rsi, 1840
	xor ebp, ebp
	xor r14d, r14d
256:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 256b
	mov rax, QWORD PTR [r8+r12*8]
	add rbp, rbp
	sbb rax, 0
	sbb rbp, rbp
	xor r14d, r14d
257:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 257b
	jmp 248f
247:
	mov rbx, rdi
	add rbx, 1056
	movabs r12, 4503599627370495
	mov rsi, rdi
	add rsi, 256
	mov r11, rbx
	add r11, 0
	call {vg_ifma_to52_3072}
	mov rax, QWORD PTR [rdi+56]
	and rax, r12
	mov QWORD PTR [rbx+480], rax
	mov QWORD PTR [rbx+488], rax
	mov QWORD PTR [rbx+496], rax
	mov QWORD PTR [rbx+504], rax
	mov rsi, rdi
	add rsi, 1856
	mov r11, rbx
	add r11, 1200
	call {vg_ifma_to52_3072}
	xor r13d, r13d
258:
	cmp r13, 1
	je 259f
	cmp r13, 2
	je 261f
	cmp r13, 19
	je 263f
	mov r8, rbx
	add r8, 1200
	mov r9, rbx
	add r9, 1200
	mov r11, rbx
	add r11, 1200
	jmp 264f
263:
	mov r8, rbx
	add r8, 1200
	mov r9, rbx
	add r9, 1680
	mov r11, rbx
	add r11, 1200
264:
	jmp 262f
261:
	mov rsi, rdi
	add rsi, 656
	mov r11, rbx
	add r11, 1680
	call {vg_ifma_to52_3072}
	mov r8, rbx
	add r8, 1680
	mov r9, rbx
	add r9, 1200
	mov r11, rbx
	add r11, 1200
262:
	jmp 260f
259:
	mov r11, rbx
	xor eax, eax
	mov QWORD PTR [r11+1680], rax
	mov QWORD PTR [r11+1712], rax
	mov QWORD PTR [r11+1744], rax
	mov QWORD PTR [r11+1776], rax
	mov QWORD PTR [r11+1808], rax
	mov QWORD PTR [r11+1840], rax
	mov QWORD PTR [r11+1872], rax
	mov QWORD PTR [r11+1904], rax
	mov QWORD PTR [r11+1936], rax
	mov QWORD PTR [r11+1968], rax
	mov QWORD PTR [r11+2000], rax
	mov QWORD PTR [r11+2032], rax
	mov QWORD PTR [r11+2064], rax
	mov QWORD PTR [r11+2096], rax
	mov QWORD PTR [r11+2128], rax
	mov QWORD PTR [r11+1688], rax
	mov QWORD PTR [r11+1720], rax
	mov QWORD PTR [r11+1752], rax
	mov QWORD PTR [r11+1784], rax
	mov QWORD PTR [r11+1816], rax
	mov QWORD PTR [r11+1848], rax
	mov QWORD PTR [r11+1880], rax
	mov QWORD PTR [r11+1912], rax
	mov QWORD PTR [r11+1944], rax
	mov QWORD PTR [r11+1976], rax
	mov QWORD PTR [r11+2008], rax
	mov QWORD PTR [r11+2040], rax
	mov QWORD PTR [r11+2072], rax
	mov QWORD PTR [r11+2104], rax
	mov QWORD PTR [r11+2136], rax
	mov QWORD PTR [r11+1696], rax
	mov QWORD PTR [r11+1728], rax
	mov QWORD PTR [r11+1760], rax
	mov QWORD PTR [r11+1792], rax
	mov QWORD PTR [r11+1824], rax
	mov QWORD PTR [r11+1856], rax
	mov QWORD PTR [r11+1888], rax
	mov QWORD PTR [r11+1920], rax
	mov QWORD PTR [r11+1952], rax
	mov QWORD PTR [r11+1984], rax
	mov QWORD PTR [r11+2016], rax
	mov QWORD PTR [r11+2048], rax
	mov QWORD PTR [r11+2080], rax
	mov QWORD PTR [r11+2112], rax
	mov QWORD PTR [r11+2144], rax
	mov QWORD PTR [r11+1704], rax
	mov QWORD PTR [r11+1736], rax
	mov QWORD PTR [r11+1768], rax
	mov QWORD PTR [r11+1800], rax
	mov QWORD PTR [r11+1832], rax
	mov QWORD PTR [r11+1864], rax
	mov QWORD PTR [r11+1896], rax
	mov QWORD PTR [r11+1928], rax
	mov QWORD PTR [r11+1960], rax
	mov QWORD PTR [r11+1992], rax
	mov QWORD PTR [r11+2024], rax
	mov QWORD PTR [r11+2056], rax
	mov QWORD PTR [r11+2088], rax
	mov QWORD PTR [r11+2120], rax
	mov QWORD PTR [r11+2152], rax
	movabs rax, 68719476736
	mov QWORD PTR [r11+1776], rax
	mov r8, rbx
	add r8, 1200
	mov r9, rbx
	add r9, 1680
	mov r11, rbx
	add r11, 1200
260:
	call {vg_ifma_mont_mul_3072}
	add r13, 1
	cmp r13, 20
	jne 258b
	vzeroupper
	mov r11, rbx
	add r11, 1200
	mov r8, rbx
	xor eax, eax
	mov rcx, QWORD PTR [r11]
	or rax, rcx
	mov rcx, QWORD PTR [r11+32]
	ror rcx, 12
	movabs rbp, -4503599627370496
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+32]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+64]
	ror rcx, 24
	movabs rbp, -1099511627776
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+8], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+64]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+96]
	ror rcx, 36
	mov rbp, -268435456
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+16], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+96]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+128]
	ror rcx, 48
	mov rbp, -65536
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+24], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+128]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+160]
	ror rcx, 60
	mov rbp, -16
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+192]
	ror rcx, 8
	movabs rbp, -72057594037927936
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+32], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+192]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+224]
	ror rcx, 20
	movabs rbp, -17592186044416
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+40], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+224]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+256]
	ror rcx, 32
	movabs rbp, -4294967296
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+48], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+256]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+288]
	ror rcx, 44
	mov rbp, -1048576
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+56], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+288]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+320]
	ror rcx, 56
	mov rbp, -256
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+352]
	ror rcx, 4
	movabs rbp, -1152921504606846976
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+64], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+352]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+384]
	ror rcx, 16
	movabs rbp, -281474976710656
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+72], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+384]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+416]
	ror rcx, 28
	movabs rbp, -68719476736
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+80], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+416]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+448]
	ror rcx, 40
	mov rbp, -16777216
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+88], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+448]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+8]
	ror rcx, 52
	mov rbp, -4096
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+96], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+40]
	or rax, rcx
	mov rcx, QWORD PTR [r11+72]
	ror rcx, 12
	movabs rbp, -4503599627370496
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+104], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+72]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+104]
	ror rcx, 24
	movabs rbp, -1099511627776
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+112], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+104]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+136]
	ror rcx, 36
	mov rbp, -268435456
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+120], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+136]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+168]
	ror rcx, 48
	mov rbp, -65536
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+128], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+168]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+200]
	ror rcx, 60
	mov rbp, -16
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+232]
	ror rcx, 8
	movabs rbp, -72057594037927936
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+136], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+232]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+264]
	ror rcx, 20
	movabs rbp, -17592186044416
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+144], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+264]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+296]
	ror rcx, 32
	movabs rbp, -4294967296
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+152], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+296]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+328]
	ror rcx, 44
	mov rbp, -1048576
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+160], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+328]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+360]
	ror rcx, 56
	mov rbp, -256
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+392]
	ror rcx, 4
	movabs rbp, -1152921504606846976
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+168], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+392]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+424]
	ror rcx, 16
	movabs rbp, -281474976710656
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+176], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+424]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+456]
	ror rcx, 28
	movabs rbp, -68719476736
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+184], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+456]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+16]
	ror rcx, 40
	mov rbp, -16777216
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+192], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+16]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+48]
	ror rcx, 52
	mov rbp, -4096
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+200], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+80]
	or rax, rcx
	mov rcx, QWORD PTR [r11+112]
	ror rcx, 12
	movabs rbp, -4503599627370496
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+208], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+112]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+144]
	ror rcx, 24
	movabs rbp, -1099511627776
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+216], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+144]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+176]
	ror rcx, 36
	mov rbp, -268435456
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+224], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+176]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+208]
	ror rcx, 48
	mov rbp, -65536
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+232], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+208]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+240]
	ror rcx, 60
	mov rbp, -16
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+272]
	ror rcx, 8
	movabs rbp, -72057594037927936
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+240], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+272]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+304]
	ror rcx, 20
	movabs rbp, -17592186044416
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+248], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+304]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+336]
	ror rcx, 32
	movabs rbp, -4294967296
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+256], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+336]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+368]
	ror rcx, 44
	mov rbp, -1048576
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+264], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+368]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+400]
	ror rcx, 56
	mov rbp, -256
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+432]
	ror rcx, 4
	movabs rbp, -1152921504606846976
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+272], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+432]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+464]
	ror rcx, 16
	movabs rbp, -281474976710656
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+280], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+464]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+24]
	ror rcx, 28
	movabs rbp, -68719476736
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+288], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+24]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+56]
	ror rcx, 40
	mov rbp, -16777216
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+296], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+56]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+88]
	ror rcx, 52
	mov rbp, -4096
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+304], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+120]
	or rax, rcx
	mov rcx, QWORD PTR [r11+152]
	ror rcx, 12
	movabs rbp, -4503599627370496
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+312], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+152]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+184]
	ror rcx, 24
	movabs rbp, -1099511627776
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+320], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+184]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+216]
	ror rcx, 36
	mov rbp, -268435456
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+328], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+216]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+248]
	ror rcx, 48
	mov rbp, -65536
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+336], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+248]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+280]
	ror rcx, 60
	mov rbp, -16
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+312]
	ror rcx, 8
	movabs rbp, -72057594037927936
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+344], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+312]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+344]
	ror rcx, 20
	movabs rbp, -17592186044416
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+352], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+344]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+376]
	ror rcx, 32
	movabs rbp, -4294967296
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+360], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+376]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+408]
	ror rcx, 44
	mov rbp, -1048576
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+368], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+408]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+440]
	ror rcx, 56
	mov rbp, -256
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+472]
	ror rcx, 4
	movabs rbp, -1152921504606846976
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+376], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+472]
	shr rcx, 4
	or rax, rcx
	mov QWORD PTR [r8+384], rax
	mov rbx, rdi
	add rbx, 2656
	mov r10, rdi
	add r10, 256
	mov r12d, 48
	mov rsi, rdi
	add rsi, 1456
	xor ebp, ebp
	xor r14d, r14d
265:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 265b
	mov rax, QWORD PTR [r8+r12*8]
	add rbp, rbp
	sbb rax, 0
	sbb rbp, rbp
	xor r14d, r14d
266:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 266b
248:
	jmp 246f
245:
	mov rbx, rdi
	add rbx, 800
	movabs r12, 4503599627370495
	mov rsi, rdi
	add rsi, 256
	mov r11, rbx
	add r11, 0
	call {vg_ifma_to52_2048}
	mov rax, QWORD PTR [rdi+56]
	and rax, r12
	mov QWORD PTR [rbx+320], rax
	mov QWORD PTR [rbx+328], rax
	mov QWORD PTR [rbx+336], rax
	mov QWORD PTR [rbx+344], rax
	mov rsi, rdi
	add rsi, 1344
	mov r11, rbx
	add r11, 816
	call {vg_ifma_to52_2048}
	xor r13d, r13d
267:
	cmp r13, 1
	je 268f
	cmp r13, 2
	je 270f
	cmp r13, 19
	je 272f
	mov r8, rbx
	add r8, 816
	mov r9, rbx
	add r9, 816
	mov r11, rbx
	add r11, 816
	jmp 273f
272:
	mov r8, rbx
	add r8, 816
	mov r9, rbx
	add r9, 1136
	mov r11, rbx
	add r11, 816
273:
	jmp 271f
270:
	mov rsi, rdi
	add rsi, 528
	mov r11, rbx
	add r11, 1136
	call {vg_ifma_to52_2048}
	mov r8, rbx
	add r8, 1136
	mov r9, rbx
	add r9, 816
	mov r11, rbx
	add r11, 816
271:
	jmp 269f
268:
	mov r11, rbx
	xor eax, eax
	mov QWORD PTR [r11+1136], rax
	mov QWORD PTR [r11+1168], rax
	mov QWORD PTR [r11+1200], rax
	mov QWORD PTR [r11+1232], rax
	mov QWORD PTR [r11+1264], rax
	mov QWORD PTR [r11+1296], rax
	mov QWORD PTR [r11+1328], rax
	mov QWORD PTR [r11+1360], rax
	mov QWORD PTR [r11+1392], rax
	mov QWORD PTR [r11+1424], rax
	mov QWORD PTR [r11+1144], rax
	mov QWORD PTR [r11+1176], rax
	mov QWORD PTR [r11+1208], rax
	mov QWORD PTR [r11+1240], rax
	mov QWORD PTR [r11+1272], rax
	mov QWORD PTR [r11+1304], rax
	mov QWORD PTR [r11+1336], rax
	mov QWORD PTR [r11+1368], rax
	mov QWORD PTR [r11+1400], rax
	mov QWORD PTR [r11+1432], rax
	mov QWORD PTR [r11+1152], rax
	mov QWORD PTR [r11+1184], rax
	mov QWORD PTR [r11+1216], rax
	mov QWORD PTR [r11+1248], rax
	mov QWORD PTR [r11+1280], rax
	mov QWORD PTR [r11+1312], rax
	mov QWORD PTR [r11+1344], rax
	mov QWORD PTR [r11+1376], rax
	mov QWORD PTR [r11+1408], rax
	mov QWORD PTR [r11+1440], rax
	mov QWORD PTR [r11+1160], rax
	mov QWORD PTR [r11+1192], rax
	mov QWORD PTR [r11+1224], rax
	mov QWORD PTR [r11+1256], rax
	mov QWORD PTR [r11+1288], rax
	mov QWORD PTR [r11+1320], rax
	mov QWORD PTR [r11+1352], rax
	mov QWORD PTR [r11+1384], rax
	mov QWORD PTR [r11+1416], rax
	mov QWORD PTR [r11+1448], rax
	mov rax, 16777216
	mov QWORD PTR [r11+1200], rax
	mov r8, rbx
	add r8, 816
	mov r9, rbx
	add r9, 1136
	mov r11, rbx
	add r11, 816
269:
	call {vg_ifma_mont_mul_2048}
	add r13, 1
	cmp r13, 20
	jne 267b
	vzeroupper
	mov r11, rbx
	add r11, 816
	mov r8, rbx
	xor eax, eax
	mov rcx, QWORD PTR [r11]
	or rax, rcx
	mov rcx, QWORD PTR [r11+32]
	ror rcx, 12
	movabs rbp, -4503599627370496
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+32]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+64]
	ror rcx, 24
	movabs rbp, -1099511627776
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+8], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+64]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+96]
	ror rcx, 36
	mov rbp, -268435456
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+16], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+96]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+128]
	ror rcx, 48
	mov rbp, -65536
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+24], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+128]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+160]
	ror rcx, 60
	mov rbp, -16
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+192]
	ror rcx, 8
	movabs rbp, -72057594037927936
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+32], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+192]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+224]
	ror rcx, 20
	movabs rbp, -17592186044416
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+40], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+224]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+256]
	ror rcx, 32
	movabs rbp, -4294967296
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+48], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+256]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+288]
	ror rcx, 44
	mov rbp, -1048576
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+56], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+288]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+8]
	ror rcx, 56
	mov rbp, -256
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+40]
	ror rcx, 4
	movabs rbp, -1152921504606846976
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+64], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+40]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+72]
	ror rcx, 16
	movabs rbp, -281474976710656
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+72], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+72]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+104]
	ror rcx, 28
	movabs rbp, -68719476736
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+80], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+104]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+136]
	ror rcx, 40
	mov rbp, -16777216
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+88], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+136]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+168]
	ror rcx, 52
	mov rbp, -4096
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+96], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+200]
	or rax, rcx
	mov rcx, QWORD PTR [r11+232]
	ror rcx, 12
	movabs rbp, -4503599627370496
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+104], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+232]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+264]
	ror rcx, 24
	movabs rbp, -1099511627776
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+112], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+264]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+296]
	ror rcx, 36
	mov rbp, -268435456
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+120], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+296]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+16]
	ror rcx, 48
	mov rbp, -65536
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+128], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+16]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+48]
	ror rcx, 60
	mov rbp, -16
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+80]
	ror rcx, 8
	movabs rbp, -72057594037927936
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+136], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+80]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+112]
	ror rcx, 20
	movabs rbp, -17592186044416
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+144], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+112]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+144]
	ror rcx, 32
	movabs rbp, -4294967296
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+152], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+144]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+176]
	ror rcx, 44
	mov rbp, -1048576
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+160], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+176]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+208]
	ror rcx, 56
	mov rbp, -256
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+240]
	ror rcx, 4
	movabs rbp, -1152921504606846976
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+168], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+240]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+272]
	ror rcx, 16
	movabs rbp, -281474976710656
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+176], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+272]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+304]
	ror rcx, 28
	movabs rbp, -68719476736
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+184], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+304]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+24]
	ror rcx, 40
	mov rbp, -16777216
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+192], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+24]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+56]
	ror rcx, 52
	mov rbp, -4096
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+200], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+88]
	or rax, rcx
	mov rcx, QWORD PTR [r11+120]
	ror rcx, 12
	movabs rbp, -4503599627370496
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+208], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+120]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+152]
	ror rcx, 24
	movabs rbp, -1099511627776
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+216], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+152]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+184]
	ror rcx, 36
	mov rbp, -268435456
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+224], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+184]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+216]
	ror rcx, 48
	mov rbp, -65536
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+232], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+216]
	shr rcx, 48
	or rax, rcx
	mov rcx, QWORD PTR [r11+248]
	ror rcx, 60
	mov rbp, -16
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+280]
	ror rcx, 8
	movabs rbp, -72057594037927936
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+240], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+280]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+312]
	ror rcx, 20
	movabs rbp, -17592186044416
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+248], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+312]
	shr rcx, 20
	or rax, rcx
	mov QWORD PTR [r8+256], rax
	mov rbx, rdi
	add rbx, 1888
	mov r10, rdi
	add r10, 256
	mov r12d, 32
	mov rsi, rdi
	add rsi, 1072
	xor ebp, ebp
	xor r14d, r14d
274:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 274b
	mov rax, QWORD PTR [r8+r12*8]
	add rbp, rbp
	sbb rax, 0
	sbb rbp, rbp
	xor r14d, r14d
275:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 275b
246:
230:
	mov rbx, QWORD PTR [rdi+112]
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+144]
	mov r15, QWORD PTR [rdi+176]
	mov rax, rcx
	and rax, 7
	cmp rax, 0
	je 276f
	xor edx, edx
	mov r14, rsi
	add r14, rcx
278:
	mov rbp, rdx
	and rbp, 7
	je 279f
	jmp 280f
279:
	mov rbp, rdx
	shr rbp, 3
	mov rax, QWORD PTR [rbx+rbp*8]
	and rax, r15
280:
	sub r14, 1
	mov BYTE PTR [r14], al
	shr rax, 8
	add rdx, 1
	cmp rdx, rcx
	jne 278b
	jmp 277f
276:
	mov r14, rsi
	add r14, rcx
	xor edx, edx
281:
	mov rax, QWORD PTR [rbx+rdx*1]
	and rax, r15
	bswap rax
	sub r14, 8
	mov QWORD PTR [r14], rax
	add rdx, 8
	cmp rdx, rcx
	jne 281b
277:
	mov rax, QWORD PTR [rdi+176]
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	jmp 210f
29:
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+144]
	xor eax, eax
282:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 282b
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
210:
	jmp 22f
21:
	xor eax, eax
	mov r10, rdi
	mov r11, rsi
283:
	mov BYTE PTR [r10], al
	add r10, 1
	sub r11, 1
	jne 283b
22:
	ret
	.cfi_endproc
	.p2align 6
