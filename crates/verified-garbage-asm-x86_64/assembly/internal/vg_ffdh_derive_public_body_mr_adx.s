// The functions of `src/internal/vg_ffdh_derive_public_body_mr_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_derive_public_body_mr_adx:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rax, QWORD PTR [rsp+16]
	mov r10, QWORD PTR [rsp+8]
	mov QWORD PTR [rax], rbx
	mov QWORD PTR [rax+8], rbp
	mov QWORD PTR [rax+16], r12
	mov QWORD PTR [rax+24], r13
	mov QWORD PTR [rax+32], r14
	mov QWORD PTR [rax+40], r15
	mov QWORD PTR [rax+128], rdx
	mov QWORD PTR [rax+136], rcx
	mov QWORD PTR [rax+144], r8
	mov QWORD PTR [rax+152], rdi
	mov QWORD PTR [rax+160], r9
	mov QWORD PTR [rax+168], r10
	mov rdi, rax
	mov rsi, QWORD PTR [rdi+152]
	mov rcx, QWORD PTR [rdi+144]
	xor eax, eax
20:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 20b
	mov rdx, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+144]
	mov rax, rdx
	add rax, rcx
	mov QWORD PTR [rdi+216], rax
	add rax, rcx
	mov QWORD PTR [rdi+224], rax
	movzx eax, BYTE PTR [rdx]
	cmp rax, 1
	sbb r8, r8
	movzx eax, BYTE PTR [rdx+rcx*1-1]
	and rax, 1
	cmp rax, 1
	sbb rsi, rsi
	or r8, rsi
	mov rsi, rcx
	sub rsi, 64
	ror rsi, 56
	movzx eax, BYTE PTR [rdx]
	add rsi, rax
	cmp rsi, 128
	sbb rsi, rsi
	or r8, rsi
	test r8, r8
	jne 21f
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
	jb 23f
	jmp 24f
23:
	mov r12d, 2
24:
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
25:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 25b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+128]
	mov rcx, QWORD PTR [rax+144]
	mov rbx, QWORD PTR [rdi+64]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
26:
	sub rdx, 1
	ror rax, 56
	movzx esi, BYTE PTR [r14]
	add rax, rsi
	add r14, 1
	mov rsi, rdx
	and rsi, 7
	je 27f
	jmp 28f
27:
	mov rsi, rdx
	shr rsi, 3
	mov QWORD PTR [rbx+rsi*8], rax
	xor eax, eax
28:
	test rdx, rdx
	jne 26b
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
29:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 29b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov r8, QWORD PTR [rdi+104]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
210:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 210b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+160]
	mov rcx, QWORD PTR [rax+168]
	mov rbx, QWORD PTR [rdi+104]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
211:
	sub rdx, 1
	ror rax, 56
	movzx esi, BYTE PTR [r14]
	add rax, rsi
	add r14, 1
	mov rsi, rdx
	and rsi, 7
	je 212f
	jmp 213f
212:
	mov rsi, rdx
	shr rsi, 3
	mov QWORD PTR [rbx+rsi*8], rax
	xor eax, eax
213:
	test rdx, rdx
	jne 211b
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+104]
	mov r10, QWORD PTR [rdi+120]
	xor r15d, r15d
	xor r14d, r14d
214:
	add r15, r15
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 214b
	mov rax, r15
	and rax, 1
	xor rax, 1
	mov QWORD PTR [rdi+240], rax
	mov rdi, QWORD PTR [rdi+128]
	mov rax, QWORD PTR [rdi+136]
	sub rax, QWORD PTR [rdi+144]
	sub rax, QWORD PTR [rdi+144]
	je 215f
	mov rdi, QWORD PTR [rdi+232]
	mov r8, QWORD PTR [rdi+112]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
217:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 217b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+224]
	mov rcx, QWORD PTR [rax+144]
	mov rbx, QWORD PTR [rdi+112]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
218:
	sub rdx, 1
	ror rax, 56
	movzx esi, BYTE PTR [r14]
	add rax, rsi
	add r14, 1
	mov rsi, rdx
	and rsi, 7
	je 219f
	jmp 220f
219:
	mov rsi, rdx
	shr rsi, 3
	mov QWORD PTR [rbx+rsi*8], rax
	xor eax, eax
220:
	test rdx, rdx
	jne 218b
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+104]
	mov r10, QWORD PTR [rdi+112]
	xor r15d, r15d
	xor r14d, r14d
221:
	add r15, r15
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 221b
	mov rax, r15
	and rax, 1
	jmp 216f
215:
	mov rdi, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+104]
	mov rbx, QWORD PTR [rdi+88]
	xor r14d, r14d
222:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 222b
	mov rbx, QWORD PTR [rdi+88]
	mov rax, QWORD PTR [rbx]
	or rax, 1
	mov QWORD PTR [rbx], rax
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+88]
	mov r10, QWORD PTR [rdi+64]
	xor r15d, r15d
	xor r14d, r14d
223:
	add r15, r15
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 223b
	mov rax, r15
	and rax, 1
216:
	and rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+240], rax
	test rax, rax
	je 224f
	mov r12, QWORD PTR [rdi+48]
	mov r10, QWORD PTR [rdi+64]
	mov rax, QWORD PTR [r10+r12*8-8]
	shr rax, 63
	xor rax, 1
	mov rcx, r12
	and rcx, 3
	or rax, rcx
	je 226f
	mov rax, QWORD PTR [r10+r12*8-8]
	mov edx, 1
	mov ecx, 64
	cmp rax, 1
	je 228f
229:
	shr rax, 1
	add rdx, rdx
	sub rcx, 1
	cmp rax, 1
	jne 229b
228:
	mov QWORD PTR [rdi+208], rcx
	mov rcx, r12
	sub rcx, 1
	mov r8, QWORD PTR [rdi+96]
	xor eax, eax
	xor r14d, r14d
230:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 230b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov rcx, QWORD PTR [rdi+208]
	add rcx, QWORD PTR [rdi+48]
	call {vg_bignum_doubles_r2}
	mov eax, 6
	mov QWORD PTR [rdi+208], rax
231:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call {vg_rsa_mont_mul_adx}
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 231b
	jmp 227f
226:
	mov rbx, QWORD PTR [rdi+96]
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov r8, QWORD PTR [rdi+88]
	xor r15d, r15d
	xor r14d, r14d
232:
	xor eax, eax
	add r15, r15
	sbb rax, QWORD PTR [r10+r14*8]
	sbb r15, r15
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 232b
	call {vg_bignum_recip}
	mov rcx, QWORD PTR [rdi+48]
	shr rcx, 2
	call {vg_bignum_r2_steps}
	mov eax, 2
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
227:
	mov r8, QWORD PTR [rdi+104]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
234:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 234b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+216]
	mov rcx, QWORD PTR [rax+144]
	mov rbx, QWORD PTR [rdi+104]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
235:
	sub rdx, 1
	ror rax, 56
	movzx esi, BYTE PTR [r14]
	add rax, rsi
	add r14, 1
	mov rsi, rdx
	and rsi, 7
	je 236f
	jmp 237f
236:
	mov rsi, rdx
	shr rsi, 3
	mov QWORD PTR [rbx+rsi*8], rax
	xor eax, eax
237:
	test rdx, rdx
	jne 235b
	mov edx, 6
	mov ecx, 4
	mov r8d, 7
	call {vg_rsa_mont_mul_adx}
	mov edx, 5
	mov ecx, 5
	mov r8d, 4
	call {vg_rsa_mont_mul_adx}
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+96]
	mov rbx, QWORD PTR [rdi+72]
	xor r14d, r14d
238:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 238b
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+104]
	mov rbx, QWORD PTR [rdi+96]
	xor r14d, r14d
239:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 239b
	mov rax, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rax+160]
	mov QWORD PTR [rdi+136], rdx
	mov rdx, QWORD PTR [rax+168]
	mov QWORD PTR [rdi+144], rdx
	xor edx, edx
	mov QWORD PTR [rdi+152], rdx
	mov rax, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+200], rax
	mov QWORD PTR [rdi+208], rax
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
240:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 240b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+96]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
241:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 241b
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+96]
	mov rbx, QWORD PTR [rdi+104]
	xor r14d, r14d
242:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 242b
	mov eax, 14
	mov QWORD PTR [rdi+160], rax
243:
	mov edx, 5
	mov ecx, 5
	mov r8d, 4
	call {vg_rsa_mont_mul_adx}
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+104]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
244:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 244b
	mov rax, QWORD PTR [rdi+160]
	sub rax, 1
	mov QWORD PTR [rdi+160], rax
	jne 243b
245:
	mov rax, QWORD PTR [rdi+136]
	mov rcx, QWORD PTR [rdi+152]
	movzx eax, BYTE PTR [rax+rcx*1]
	mov QWORD PTR [rdi+168], rax
	mov eax, 2
	mov QWORD PTR [rdi+160], rax
246:
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov rdx, QWORD PTR [rdi+168]
	mov rax, rdx
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	mov QWORD PTR [rdi+168], rax
	shr rdx, 4
	and rdx, 15
	mov QWORD PTR [rdi+216], rdx
	mov rax, QWORD PTR [rdi+200]
	mov QWORD PTR [rdi+208], rax
	xor eax, eax
	mov QWORD PTR [rdi+224], rax
	call {vg_bignum_tab_select}
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call {vg_rsa_mont_mul_adx}
	mov rax, QWORD PTR [rdi+160]
	sub rax, 1
	mov QWORD PTR [rdi+160], rax
	jne 246b
	mov rax, QWORD PTR [rdi+152]
	add rax, 1
	mov QWORD PTR [rdi+152], rax
	cmp rax, QWORD PTR [rdi+144]
	jne 245b
	mov edx, 6
	mov ecx, 6
	mov r8d, 7
	call {vg_rsa_mont_mul_adx}
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+72]
	mov rbx, QWORD PTR [rdi+96]
	xor r14d, r14d
247:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 247b
	mov rax, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rax+152]
	mov QWORD PTR [rax+176], rdx
	mov rdx, QWORD PTR [rax+216]
	mov QWORD PTR [rax+152], rdx
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+120]
	mov r10, QWORD PTR [rdi+112]
	xor r15d, r15d
	xor r14d, r14d
248:
	add r15, r15
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 248b
	mov rax, r15
	and rax, 1
	mov QWORD PTR [rdi+240], rax
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+88]
	xor r14d, r14d
249:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 249b
	mov rbx, QWORD PTR [rdi+88]
	mov rax, QWORD PTR [rbx]
	or rax, 1
	mov QWORD PTR [rbx], rax
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+88]
	mov r10, QWORD PTR [rdi+64]
	xor r15d, r15d
	xor r14d, r14d
250:
	add r15, r15
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 250b
	mov rax, r15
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
251:
	mov rsi, rdx
	and rsi, 7
	je 252f
	jmp 253f
252:
	mov rsi, rdx
	shr rsi, 3
	mov rax, QWORD PTR [rbx+rsi*8]
	and rax, r15
253:
	sub r14, 1
	mov BYTE PTR [r14], al
	shr rax, 8
	add rdx, 1
	cmp rdx, rcx
	jne 251b
	mov rax, QWORD PTR [rdi+240]
	mov rdi, QWORD PTR [rdi+128]
	shl rax, 1
	mov edx, 3
	sub rdx, rax
	mov rax, rdx
	jmp 225f
224:
	mov rdi, QWORD PTR [rdi+128]
	mov eax, 2
225:
	jmp 22f
21:
	mov eax, 0
22:
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	ret
	.cfi_endproc
	.p2align 6
