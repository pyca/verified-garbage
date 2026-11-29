// The functions of `src/internal/vg_ffdh_generate_key_cached_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_generate_key_cached_adx:
	mov rax, QWORD PTR [rsp+32]
	mov r10, QWORD PTR [rsp+8]
	mov r11, QWORD PTR [rsp+16]
	mov QWORD PTR [rax], rbx
	mov QWORD PTR [rax+8], rbp
	mov QWORD PTR [rax+16], r12
	mov QWORD PTR [rax+24], r13
	mov QWORD PTR [rax+32], r14
	mov QWORD PTR [rax+40], r15
	mov QWORD PTR [rax+160], rdi
	mov QWORD PTR [rax+152], rdx
	mov QWORD PTR [rax+128], r8
	mov QWORD PTR [rax+136], r9
	mov QWORD PTR [rax+144], r10
	mov QWORD PTR [rax+200], r11
	mov rdi, rax
	mov rdx, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+144]
	mov rax, rdx
	add rax, rcx
	mov QWORD PTR [rdi+216], rax
	add rax, rcx
	mov QWORD PTR [rdi+224], rax
	movzx eax, BYTE PTR [rdx]
	cmp rax, 1
	sbb rbp, rbp
	movzx eax, BYTE PTR [rdx+rcx*1-1]
	and rax, 1
	cmp rax, 1
	sbb rsi, rsi
	or rbp, rsi
	mov rsi, rcx
	sub rsi, 64
	ror rsi, 56
	movzx eax, BYTE PTR [rdx]
	add rsi, rax
	cmp rsi, 128
	sbb rsi, rsi
	or rbp, rsi
	test rbp, rbp
	jne 20f
	mov rsi, QWORD PTR [rdi+152]
	mov rcx, QWORD PTR [rdi+144]
	xor eax, eax
22:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 22b
	mov rax, QWORD PTR [rsp+48]
	mov rsi, QWORD PTR [rax]
	mov rdx, QWORD PTR [rax+8]
	mov QWORD PTR [rdi+192], rdx
	shl rdx, 3
	sub rdx, rsi
	mov rcx, rdx
	mov eax, 255
	shr rax, cl
	mov QWORD PTR [rdi+248], rax
	mov r10, QWORD PTR [rdi+200]
	mov r11, QWORD PTR [rdi+160]
	mov r9, QWORD PTR [rdi+248]
	mov r8, QWORD PTR [rdi+144]
	sub r8, QWORD PTR [rdi+192]
	xor ecx, ecx
	mov r14, QWORD PTR [rdi+144]
23:
	movzx eax, BYTE PTR [r10]
	cmp rcx, r8
	mov edx, 255
	mov ebx, 0
	cmovb rdx, rbx
	cmove rdx, r9
	and rax, rdx
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	add rcx, 1
	sub r14, 1
	jne 23b
	mov rax, QWORD PTR [rdi+160]
	add rax, r8
	mov QWORD PTR [rdi+160], rax
	mov rax, QWORD PTR [rdi+192]
	mov QWORD PTR [rdi+168], rax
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
	mov rdx, rdi
	mov rax, QWORD PTR [rdx+120]
	mov rdx, QWORD PTR [rdx+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+232], rax
	mov r12, QWORD PTR [rdi+144]
	add r12, 7
	shr r12, 3
	cmp r12, 2
	jb 24f
	jmp 25f
24:
	mov r12d, 2
25:
	mov rsi, rdi
	mov rdi, rax
	mov QWORD PTR [rdi+128], rsi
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
	mov rdi, rsi
	mov rdi, QWORD PTR [rdi+232]
	mov r8, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
26:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 26b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+128]
	mov rcx, QWORD PTR [rax+144]
	mov rbx, QWORD PTR [rdi+64]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
27:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 28f
	jmp 29f
28:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
29:
	test rdx, rdx
	jne 27b
	mov rbx, QWORD PTR [rdi+64]
	mov rbx, QWORD PTR [rbx]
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
	mov r12, QWORD PTR [rdi+48]
	mov edx, 1
	xor ecx, ecx
	mov r8, QWORD PTR [rdi+120]
	xor eax, eax
	xor r14d, r14d
210:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 210b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov r8, QWORD PTR [rdi+104]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
211:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 211b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+160]
	mov rcx, QWORD PTR [rax+168]
	mov rbx, QWORD PTR [rdi+104]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
212:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 213f
	jmp 214f
213:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
214:
	test rdx, rdx
	jne 212b
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+104]
	mov r10, QWORD PTR [rdi+120]
	xor ebp, ebp
	xor r14d, r14d
215:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 215b
	mov rax, rbp
	and rax, 1
	xor rax, 1
	mov QWORD PTR [rdi+240], rax
	mov rdi, QWORD PTR [rdi+128]
	mov rax, QWORD PTR [rdi+136]
	sub rax, QWORD PTR [rdi+144]
	sub rax, QWORD PTR [rdi+144]
	je 216f
	mov rdi, QWORD PTR [rdi+232]
	mov r8, QWORD PTR [rdi+112]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
218:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 218b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+224]
	mov rcx, QWORD PTR [rax+144]
	mov rbx, QWORD PTR [rdi+112]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
219:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 220f
	jmp 221f
220:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
221:
	test rdx, rdx
	jne 219b
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+104]
	mov r10, QWORD PTR [rdi+112]
	xor ebp, ebp
	xor r14d, r14d
222:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 222b
	mov rax, rbp
	and rax, 1
	jmp 217f
216:
	mov rdi, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+104]
	mov rbx, QWORD PTR [rdi+88]
	xor r14d, r14d
223:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 223b
	mov rbx, QWORD PTR [rdi+88]
	mov rax, QWORD PTR [rbx]
	or rax, 1
	mov QWORD PTR [rbx], rax
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+88]
	mov r10, QWORD PTR [rdi+64]
	xor ebp, ebp
	xor r14d, r14d
224:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 224b
	mov rax, rbp
	and rax, 1
217:
	and rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+240], rax
	test rax, rax
	je 225f
	mov r12, QWORD PTR [rdi+48]
	mov r10, QWORD PTR [rdi+64]
	mov rax, QWORD PTR [r10+r12*8-8]
	shr rax, 63
	xor rax, 1
	mov rcx, r12
	and rcx, 3
	or rax, rcx
	je 227f
	mov rax, QWORD PTR [r10+r12*8-8]
	mov edx, 1
	mov ecx, 64
	cmp rax, 1
	je 229f
231:
	shr rax, 1
	add rdx, rdx
	sub rcx, 1
	cmp rax, 1
	jne 231b
	jmp 230f
229:
230:
	mov QWORD PTR [rdi+208], rcx
	mov rcx, r12
	sub rcx, 1
	mov r8, QWORD PTR [rdi+96]
	xor eax, eax
	xor r14d, r14d
232:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 232b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov rcx, QWORD PTR [rdi+208]
	add rcx, QWORD PTR [rdi+48]
	call {vg_bignum_doubles_r2}
	mov eax, 6
	mov QWORD PTR [rdi+208], rax
233:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call {vg_rsa_mont_mul_adx}
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 233b
	jmp 228f
227:
	mov rbx, QWORD PTR [rdi+96]
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov r8, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
234:
	xor eax, eax
	add rbp, rbp
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 234b
	call {vg_bignum_recip}
	mov rcx, QWORD PTR [rdi+48]
	shr rcx, 2
	call {vg_bignum_r2_steps}
	mov eax, 2
	mov QWORD PTR [rdi+208], rax
235:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call {vg_rsa_mont_mul_adx}
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 235b
228:
	mov edx, 6
	mov ecx, 4
	mov r8d, 7
	call {vg_rsa_mont_mul_adx}
	mov rdx, QWORD PTR [rsp+48]
	mov QWORD PTR [rdi+136], rdx
	mov rdx, QWORD PTR [rdx+16]
	mov QWORD PTR [rdi+144], rdx
	mov QWORD PTR [rdi+168], rdx
	mov rax, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rax+160]
	mov QWORD PTR [rdi+184], rdx
	mov rax, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rax+168]
	mov QWORD PTR [rdi+192], rdx
236:
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov r8, QWORD PTR [rdi+104]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
237:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 237b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rsi, QWORD PTR [rdi+184]
	mov r9, QWORD PTR [rdi+192]
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+168]
	sub rax, 1
	mov rdx, QWORD PTR [rdi+144]
	imul rdx, rdx, 0
	add rax, rdx
	mov rdx, r9
	shl rdx, 3
	cmp rax, rdx
	jb 238f
	xor edx, edx
	jmp 239f
238:
	mov r8, rax
	shr r8, 3
	mov r10, r9
	sub r10, r8
	movzx edx, BYTE PTR [rsi+r10*1-1]
	mov rcx, rax
	and rcx, 7
	shr rdx, cl
	and rdx, 1
239:
	or r13, rdx
	mov rax, QWORD PTR [rdi+168]
	sub rax, 1
	mov rdx, QWORD PTR [rdi+144]
	imul rdx, rdx, 1
	add rax, rdx
	mov rdx, r9
	shl rdx, 3
	cmp rax, rdx
	jb 240f
	xor edx, edx
	jmp 241f
240:
	mov r8, rax
	shr r8, 3
	mov r10, r9
	sub r10, r8
	movzx edx, BYTE PTR [rsi+r10*1-1]
	mov rcx, rax
	and rcx, 7
	shr rdx, cl
	and rdx, 1
241:
	shl rdx, 1
	or r13, rdx
	mov rax, QWORD PTR [rdi+168]
	sub rax, 1
	mov rdx, QWORD PTR [rdi+144]
	imul rdx, rdx, 2
	add rax, rdx
	mov rdx, r9
	shl rdx, 3
	cmp rax, rdx
	jb 242f
	xor edx, edx
	jmp 243f
242:
	mov r8, rax
	shr r8, 3
	mov r10, r9
	sub r10, r8
	movzx edx, BYTE PTR [rsi+r10*1-1]
	mov rcx, rax
	and rcx, 7
	shr rdx, cl
	and rdx, 1
243:
	shl rdx, 2
	or r13, rdx
	mov rax, QWORD PTR [rdi+168]
	sub rax, 1
	mov rdx, QWORD PTR [rdi+144]
	imul rdx, rdx, 3
	add rax, rdx
	mov rdx, r9
	shl rdx, 3
	cmp rax, rdx
	jb 244f
	xor edx, edx
	jmp 245f
244:
	mov r8, rax
	shr r8, 3
	mov r10, r9
	sub r10, r8
	movzx edx, BYTE PTR [rsi+r10*1-1]
	mov rcx, rax
	and rcx, 7
	shr rdx, cl
	and rdx, 1
245:
	shl rdx, 3
	or r13, rdx
	mov rax, QWORD PTR [rdi+168]
	sub rax, 1
	mov rdx, QWORD PTR [rdi+144]
	imul rdx, rdx, 4
	add rax, rdx
	mov rdx, r9
	shl rdx, 3
	cmp rax, rdx
	jb 246f
	xor edx, edx
	jmp 247f
246:
	mov r8, rax
	shr r8, 3
	mov r10, r9
	sub r10, r8
	movzx edx, BYTE PTR [rsi+r10*1-1]
	mov rcx, rax
	and rcx, 7
	shr rdx, cl
	and rdx, 1
247:
	shl rdx, 4
	or r13, rdx
	xor eax, eax
	mov QWORD PTR [rdi+176], rax
248:
	mov rax, QWORD PTR [rdi+176]
	mov rdx, rax
	xor rdx, r13
	cmp rdx, 1
	sbb rdx, rdx
	add rax, 2
	mov r12, QWORD PTR [rdi+48]
	mov rbx, rax
	imul rbx, r12
	shl rbx, 3
	add rbx, QWORD PTR [rdi+136]
	add rbx, 24
	mov rsi, rbx
	mov rbx, QWORD PTR [rdi+104]
	xor r14d, r14d
249:
	mov rax, QWORD PTR [rsi+r14*8]
	and rax, rdx
	or rax, QWORD PTR [rbx+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 249b
	mov rax, QWORD PTR [rdi+176]
	add rax, 1
	mov QWORD PTR [rdi+176], rax
	cmp rax, 32
	jne 248b
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call {vg_rsa_mont_mul_adx}
	mov rax, QWORD PTR [rdi+168]
	sub rax, 1
	mov QWORD PTR [rdi+168], rax
	jne 236b
	mov edx, 6
	mov ecx, 6
	mov r8d, 7
	call {vg_rsa_mont_mul_adx}
	mov rax, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rax+152]
	mov QWORD PTR [rax+176], rdx
	mov rdx, QWORD PTR [rax+216]
	mov QWORD PTR [rax+152], rdx
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+120]
	mov r10, QWORD PTR [rdi+112]
	xor ebp, ebp
	xor r14d, r14d
250:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 250b
	mov rax, rbp
	and rax, 1
	mov QWORD PTR [rdi+240], rax
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+88]
	xor r14d, r14d
251:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 251b
	mov rbx, QWORD PTR [rdi+88]
	mov rax, QWORD PTR [rbx]
	or rax, 1
	mov QWORD PTR [rbx], rax
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+88]
	mov r10, QWORD PTR [rdi+64]
	xor ebp, ebp
	xor r14d, r14d
252:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 252b
	mov rax, rbp
	and rax, 1
	and rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+240], rax
	xor r15d, r15d
	sub r15, rax
	mov rbx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+176]
	mov rcx, QWORD PTR [rax+144]
	xor edx, edx
	mov r14, rsi
	add r14, rcx
253:
	mov rbp, rdx
	and rbp, 7
	je 254f
	jmp 255f
254:
	mov rbp, rdx
	shr rbp, 3
	mov rax, QWORD PTR [rbx+rbp*8]
	and rax, r15
255:
	sub r14, 1
	mov BYTE PTR [r14], al
	shr rax, 8
	add rdx, 1
	cmp rdx, rcx
	jne 253b
	mov rax, QWORD PTR [rdi+240]
	mov rdi, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+240], rax
	xor r15d, r15d
	sub r15, rax
	mov r11, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+144]
	sub rdx, QWORD PTR [rdi+168]
	sub r11, rdx
	mov rcx, QWORD PTR [rdi+144]
256:
	movzx eax, BYTE PTR [r11]
	and rax, r15
	mov BYTE PTR [r11], al
	add r11, 1
	sub rcx, 1
	jne 256b
	mov rax, QWORD PTR [rdi+240]
	shl rax, 1
	mov edx, 3
	sub rdx, rax
	mov rax, rdx
	jmp 226f
225:
	mov rdi, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+240], rax
	xor r15d, r15d
	sub r15, rax
	mov r11, QWORD PTR [rdi+160]
	mov rdx, QWORD PTR [rdi+144]
	sub rdx, QWORD PTR [rdi+168]
	sub r11, rdx
	mov rcx, QWORD PTR [rdi+144]
257:
	movzx eax, BYTE PTR [r11]
	and rax, r15
	mov BYTE PTR [r11], al
	add r11, 1
	sub rcx, 1
	jne 257b
	mov eax, 2
226:
	jmp 21f
20:
	mov eax, 0
21:
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	ret
	.p2align 6
