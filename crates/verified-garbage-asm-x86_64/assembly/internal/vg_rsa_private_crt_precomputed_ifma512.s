// The functions of `src/internal/vg_rsa_private_crt_precomputed_ifma512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_private_crt_precomputed_ifma512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov r11, QWORD PTR [rsp+88]
	mov QWORD PTR [r11], rbx
	mov QWORD PTR [r11+8], rbp
	mov QWORD PTR [r11+16], r12
	mov QWORD PTR [r11+24], r13
	mov QWORD PTR [r11+32], r14
	mov QWORD PTR [r11+40], r15
	mov QWORD PTR [r11+128], rdi
	mov QWORD PTR [r11+136], rdx
	mov QWORD PTR [r11+144], rcx
	mov QWORD PTR [r11+168], r8
	mov rax, QWORD PTR [rsp+8]
	mov QWORD PTR [r11+152], rax
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [r11+160], rax
	mov rax, QWORD PTR [rsp+24]
	mov QWORD PTR [r11+184], rax
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [r11+192], rax
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [r11+200], rax
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [r11+216], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [r11+224], rax
	mov rdi, r11
	mov rdx, QWORD PTR [rdi+136]
	mov rcx, QWORD PTR [rdi+144]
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
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
22:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 23f
	jmp 24f
23:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
24:
	test rdx, rdx
	jne 22b
	mov rsi, QWORD PTR [rdi+168]
	mov rcx, QWORD PTR [rdi+144]
	mov rbx, QWORD PTR [rdi+72]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
25:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 26f
	jmp 27f
26:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
27:
	test rdx, rdx
	jne 25b
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+64]
	xor ebp, ebp
	xor r14d, r14d
28:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 28b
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
29:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 29b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov rsi, QWORD PTR [rsp+104]
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	add rsi, rax
	mov rbx, QWORD PTR [rdi+96]
	xor r14d, r14d
210:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 210b
	mov edx, 5
	mov ecx, 1
	mov r8d, 4
	call {vg_rsa_mont_mul_adx}
	mov rdx, rdi
	mov rax, QWORD PTR [rdx+120]
	mov rdx, QWORD PTR [rdx+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+232], rax
	mov r12, QWORD PTR [rdi+160]
	add r12, 7
	shr r12, 3
	cmp r12, 2
	jb 211f
	jmp 212f
211:
	mov r12d, 2
212:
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
	mov rdx, QWORD PTR [rdi+232]
	mov rax, QWORD PTR [rdx+120]
	mov rdx, QWORD PTR [rdx+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+240], rax
	mov r12, QWORD PTR [rdi+192]
	add r12, 7
	shr r12, 3
	cmp r12, 2
	jb 213f
	jmp 214f
213:
	mov r12d, 2
214:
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
215:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 215b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+152]
	mov rcx, QWORD PTR [rax+160]
	mov rbx, QWORD PTR [rdi+64]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
216:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 217f
	jmp 218f
217:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
218:
	test rdx, rdx
	jne 216b
	mov r8, QWORD PTR [rdi+72]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
219:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 219b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+224]
	mov rcx, QWORD PTR [rax+160]
	mov rbx, QWORD PTR [rdi+72]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
220:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 221f
	jmp 222f
221:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
222:
	test rdx, rdx
	jne 220b
	mov rdi, QWORD PTR [rdi+128]
	mov rdi, QWORD PTR [rdi+240]
	mov r8, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
223:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 223b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+184]
	mov rcx, QWORD PTR [rax+192]
	mov rbx, QWORD PTR [rdi+64]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
224:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 225f
	jmp 226f
225:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
226:
	test rdx, rdx
	jne 224b
	mov rdi, QWORD PTR [rdi+128]
	mov rdi, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+64]
	xor ebp, ebp
	xor r14d, r14d
227:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 227b
	mov rax, QWORD PTR [rdi+128]
	and rbp, QWORD PTR [rax+176]
	mov QWORD PTR [rax+176], rbp
	mov rax, QWORD PTR [rdi+128]
	mov rax, QWORD PTR [rax+176]
	mov QWORD PTR [rdi+192], rax
	mov r15, QWORD PTR [rdi+192]
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+64]
	xor r14d, r14d
228:
	mov rax, QWORD PTR [rbx+r14*8]
	and rax, r15
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 228b
	mov rax, r15
	xor rax, -1
	and rax, 3
	or rax, QWORD PTR [rbx]
	mov QWORD PTR [rbx], rax
	mov rbx, rax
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
229:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 229b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov rdi, QWORD PTR [rdi+128]
	mov rdi, QWORD PTR [rdi+240]
	mov rax, QWORD PTR [rdi+128]
	mov rax, QWORD PTR [rax+176]
	mov QWORD PTR [rdi+192], rax
	mov r15, QWORD PTR [rdi+192]
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+64]
	xor r14d, r14d
230:
	mov rax, QWORD PTR [rbx+r14*8]
	and rax, r15
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 230b
	mov rax, r15
	xor rax, -1
	and rax, 3
	or rax, QWORD PTR [rbx]
	mov QWORD PTR [rbx], rax
	mov rbx, rax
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
231:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 231b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov rdi, QWORD PTR [rdi+128]
	mov rax, QWORD PTR [rdi+48]
	xor rax, 32
	mov rdx, QWORD PTR [rdi+160]
	add rdx, 7
	shr rdx, 3
	xor rdx, 16
	or rax, rdx
	mov rdx, QWORD PTR [rdi+192]
	add rdx, 7
	shr rdx, 3
	xor rdx, 16
	or rax, rdx
	je 232f
	mov rax, QWORD PTR [rdi+48]
	xor rax, 48
	mov rdx, QWORD PTR [rdi+160]
	add rdx, 7
	shr rdx, 3
	xor rdx, 24
	or rax, rdx
	mov rdx, QWORD PTR [rdi+192]
	add rdx, 7
	shr rdx, 3
	xor rdx, 24
	or rax, rdx
	je 233f
	mov rax, QWORD PTR [rdi+48]
	xor rax, 64
	mov rdx, QWORD PTR [rdi+160]
	add rdx, 7
	shr rdx, 3
	xor rdx, 32
	or rax, rdx
	mov rdx, QWORD PTR [rdi+192]
	add rdx, 7
	shr rdx, 3
	xor rdx, 32
	or rax, rdx
233:
232:
	je 234f
	call {vg_rsa_crt_ifma_rest}
	jmp 235f
234:
	mov rdi, QWORD PTR [rdi+240]
	mov rsi, QWORD PTR [rsp+104]
	mov rax, QWORD PTR [rdi+48]
	add rax, rax
	add rax, rax
	add rax, rax
	add rsi, rax
	add rax, rax
	add rax, rax
	add rsi, rax
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+112]
	xor r14d, r14d
236:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 236b
	mov rax, QWORD PTR [rdi+128]
	mov r15, QWORD PTR [rax+176]
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+112]
	xor r14d, r14d
237:
	mov rax, QWORD PTR [rbx+r14*8]
	and rax, r15
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 237b
	mov rax, r15
	xor rax, -1
	and rax, 1
	or rax, QWORD PTR [rbx]
	mov QWORD PTR [rbx], rax
	mov r8, QWORD PTR [rdi+96]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
238:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 238b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rax+104]
	mov QWORD PTR [rdi+184], rdx
	mov rdx, QWORD PTR [rax+48]
	mov QWORD PTR [rdi+176], rdx
239:
	mov r8, QWORD PTR [rdi+72]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
240:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 240b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov r12, QWORD PTR [rdi+176]
	cmp r12, QWORD PTR [rdi+48]
	jb 241f
	mov r12, QWORD PTR [rdi+48]
241:
	mov rsi, QWORD PTR [rdi+184]
	mov rbx, QWORD PTR [rdi+72]
	xor r14d, r14d
242:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 242b
	mov rax, QWORD PTR [rdi+176]
	sub rax, r12
	mov QWORD PTR [rdi+176], rax
	add r12, r12
	add r12, r12
	add r12, r12
	add r12, QWORD PTR [rdi+184]
	mov QWORD PTR [rdi+184], r12
	mov edx, 4
	mov ecx, 4
	mov r8d, 7
	call {vg_rsa_mont_mul_adx}
	mov edx, 5
	mov ecx, 1
	mov r8d, 7
	call {vg_rsa_mont_mul_adx}
	mov rbx, QWORD PTR [rdi+96]
	mov r9, QWORD PTR [rdi+104]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
243:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, QWORD PTR [r9+r14*8]
	mov QWORD PTR [r8+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 243b
	xor eax, eax
	add rbp, rbp
	adc rax, 0
	mov QWORD PTR [r8+r12*8], rax
	mov rbx, QWORD PTR [rdi+96]
	xor ebp, ebp
	xor r14d, r14d
244:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 244b
	mov rax, QWORD PTR [r8+r12*8]
	add rbp, rbp
	sbb rax, 0
	sbb rbp, rbp
	xor r14d, r14d
245:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 245b
	mov rax, QWORD PTR [rdi+176]
	test rax, rax
	jne 239b
	mov edx, 5
	mov ecx, 6
	mov r8d, 4
	call {vg_rsa_mont_mul_adx}
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+104]
	mov rbx, QWORD PTR [rdi+96]
	xor r14d, r14d
246:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 246b
	mov edx, 6
	mov ecx, 6
	mov r8d, 7
	call {vg_rsa_mont_mul_adx}
	mov rdi, QWORD PTR [rdi+128]
	mov rdi, QWORD PTR [rdi+232]
	mov rsi, QWORD PTR [rsp+104]
	mov rax, QWORD PTR [rdi+48]
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rsi, rax
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+112]
	xor r14d, r14d
247:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 247b
	mov rax, QWORD PTR [rdi+128]
	mov r15, QWORD PTR [rax+176]
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+112]
	xor r14d, r14d
248:
	mov rax, QWORD PTR [rbx+r14*8]
	and rax, r15
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 248b
	mov rax, r15
	xor rax, -1
	and rax, 1
	or rax, QWORD PTR [rbx]
	mov QWORD PTR [rbx], rax
	mov r8, QWORD PTR [rdi+96]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
249:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 249b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rax+104]
	mov QWORD PTR [rdi+184], rdx
	mov rdx, QWORD PTR [rax+48]
	mov QWORD PTR [rdi+176], rdx
250:
	mov r8, QWORD PTR [rdi+72]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
251:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 251b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov r12, QWORD PTR [rdi+176]
	cmp r12, QWORD PTR [rdi+48]
	jb 252f
	mov r12, QWORD PTR [rdi+48]
252:
	mov rsi, QWORD PTR [rdi+184]
	mov rbx, QWORD PTR [rdi+72]
	xor r14d, r14d
253:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 253b
	mov rax, QWORD PTR [rdi+176]
	sub rax, r12
	mov QWORD PTR [rdi+176], rax
	add r12, r12
	add r12, r12
	add r12, r12
	add r12, QWORD PTR [rdi+184]
	mov QWORD PTR [rdi+184], r12
	mov edx, 4
	mov ecx, 4
	mov r8d, 7
	call {vg_rsa_mont_mul_adx}
	mov edx, 5
	mov ecx, 1
	mov r8d, 7
	call {vg_rsa_mont_mul_adx}
	mov rbx, QWORD PTR [rdi+96]
	mov r9, QWORD PTR [rdi+104]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
254:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, QWORD PTR [r9+r14*8]
	mov QWORD PTR [r8+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 254b
	xor eax, eax
	add rbp, rbp
	adc rax, 0
	mov QWORD PTR [r8+r12*8], rax
	mov rbx, QWORD PTR [rdi+96]
	xor ebp, ebp
	xor r14d, r14d
255:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 255b
	mov rax, QWORD PTR [r8+r12*8]
	add rbp, rbp
	sbb rax, 0
	sbb rbp, rbp
	xor r14d, r14d
256:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 256b
	mov rax, QWORD PTR [rdi+176]
	test rax, rax
	jne 250b
	mov edx, 5
	mov ecx, 6
	mov r8d, 4
	call {vg_rsa_mont_mul_adx}
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+104]
	mov rbx, QWORD PTR [rdi+96]
	xor r14d, r14d
257:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 257b
	mov edx, 6
	mov ecx, 6
	mov r8d, 7
	call {vg_rsa_mont_mul_adx}
	mov rdi, QWORD PTR [rdi+128]
	mov rax, QWORD PTR [rdi+48]
	xor rax, 32
	mov rdx, QWORD PTR [rdi+160]
	add rdx, 7
	shr rdx, 3
	xor rdx, 16
	or rax, rdx
	mov rdx, QWORD PTR [rdi+192]
	add rdx, 7
	shr rdx, 3
	xor rdx, 16
	or rax, rdx
	je 258f
	mov rax, QWORD PTR [rdi+48]
	xor rax, 48
	mov rdx, QWORD PTR [rdi+160]
	add rdx, 7
	shr rdx, 3
	xor rdx, 24
	or rax, rdx
	mov rdx, QWORD PTR [rdi+192]
	add rdx, 7
	shr rdx, 3
	xor rdx, 24
	or rax, rdx
	je 260f
	call {vg_rsa_crt_ifma_4096}
	jmp 261f
260:
	call {vg_rsa_crt_ifma_3072}
261:
	jmp 259f
258:
	mov rdx, QWORD PTR [rdi+240]
	mov rax, QWORD PTR [rdx+120]
	mov rdx, QWORD PTR [rdx+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov rdx, QWORD PTR [rdi+232]
	mov QWORD PTR [rdx+232], rax
	mov rdx, QWORD PTR [rdi+240]
	mov QWORD PTR [rdx+232], rax
	mov rdi, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+104]
	xor r14d, r14d
262:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 262b
	mov ecx, 34
	mov QWORD PTR [rdi+240], rcx
263:
	mov rbx, QWORD PTR [rdi+104]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
264:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [r8+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 264b
	xor eax, eax
	add rbp, rbp
	adc rax, 0
	mov QWORD PTR [r8+r12*8], rax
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
	mov rcx, QWORD PTR [rdi+240]
	sub rcx, 1
	mov QWORD PTR [rdi+240], rcx
	jne 263b
	mov r8d, 5
267:
	cmp r8, 5
	je 268f
	cmp r8, 4
	je 270f
	cmp r8, 3
	je 272f
	cmp r8, 2
	je 274f
	mov rsi, QWORD PTR [rdi+112]
	mov r11, QWORD PTR [rdi+232]
	add r11, 4224
	movabs r12, 4503599627370495
	jmp 275f
274:
	mov rsi, QWORD PTR [rdi+112]
	mov r11, QWORD PTR [rdi+232]
	add r11, 224
	movabs r12, 4503599627370495
275:
	jmp 273f
272:
	mov rsi, QWORD PTR [rdi+96]
	mov r11, QWORD PTR [rdi+232]
	add r11, 416
	movabs r12, 4503599627370495
273:
	jmp 271f
270:
	mov rsi, QWORD PTR [rdi+104]
	mov r11, QWORD PTR [rdi+232]
	add r11, 4000
	movabs r12, 4503599627370495
271:
	jmp 269f
268:
	mov rsi, QWORD PTR [rdi+64]
	mov r11, QWORD PTR [rdi+232]
	add r11, 0
	movabs r12, 4503599627370495
269:
	mov rax, QWORD PTR [rsi]
	and rax, r12
	mov QWORD PTR [r11], rax
	mov rax, QWORD PTR [rsi]
	shr rax, 52
	mov rcx, QWORD PTR [rsi+8]
	ror rcx, 52
	mov rbp, -4096
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+32], rax
	mov rax, QWORD PTR [rsi+8]
	shr rax, 40
	mov rcx, QWORD PTR [rsi+16]
	ror rcx, 40
	mov rbp, -16777216
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+64], rax
	mov rax, QWORD PTR [rsi+16]
	shr rax, 28
	mov rcx, QWORD PTR [rsi+24]
	ror rcx, 28
	movabs rbp, -68719476736
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+96], rax
	mov rax, QWORD PTR [rsi+24]
	shr rax, 16
	mov rcx, QWORD PTR [rsi+32]
	ror rcx, 16
	movabs rbp, -281474976710656
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+128], rax
	mov rax, QWORD PTR [rsi+32]
	shr rax, 4
	and rax, r12
	mov QWORD PTR [r11+160], rax
	mov rax, QWORD PTR [rsi+32]
	shr rax, 56
	mov rcx, QWORD PTR [rsi+40]
	ror rcx, 56
	mov rbp, -256
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+8], rax
	mov rax, QWORD PTR [rsi+40]
	shr rax, 44
	mov rcx, QWORD PTR [rsi+48]
	ror rcx, 44
	mov rbp, -1048576
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+40], rax
	mov rax, QWORD PTR [rsi+48]
	shr rax, 32
	mov rcx, QWORD PTR [rsi+56]
	ror rcx, 32
	movabs rbp, -4294967296
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+72], rax
	mov rax, QWORD PTR [rsi+56]
	shr rax, 20
	mov rcx, QWORD PTR [rsi+64]
	ror rcx, 20
	movabs rbp, -17592186044416
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+104], rax
	mov rax, QWORD PTR [rsi+64]
	shr rax, 8
	and rax, r12
	mov QWORD PTR [r11+136], rax
	mov rax, QWORD PTR [rsi+64]
	shr rax, 60
	mov rcx, QWORD PTR [rsi+72]
	ror rcx, 60
	mov rbp, -16
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+168], rax
	mov rax, QWORD PTR [rsi+72]
	shr rax, 48
	mov rcx, QWORD PTR [rsi+80]
	ror rcx, 48
	mov rbp, -65536
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+16], rax
	mov rax, QWORD PTR [rsi+80]
	shr rax, 36
	mov rcx, QWORD PTR [rsi+88]
	ror rcx, 36
	mov rbp, -268435456
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+48], rax
	mov rax, QWORD PTR [rsi+88]
	shr rax, 24
	mov rcx, QWORD PTR [rsi+96]
	ror rcx, 24
	movabs rbp, -1099511627776
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+80], rax
	mov rax, QWORD PTR [rsi+96]
	shr rax, 12
	and rax, r12
	mov QWORD PTR [r11+112], rax
	mov rax, QWORD PTR [rsi+104]
	and rax, r12
	mov QWORD PTR [r11+144], rax
	mov rax, QWORD PTR [rsi+104]
	shr rax, 52
	mov rcx, QWORD PTR [rsi+112]
	ror rcx, 52
	mov rbp, -4096
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+176], rax
	mov rax, QWORD PTR [rsi+112]
	shr rax, 40
	mov rcx, QWORD PTR [rsi+120]
	ror rcx, 40
	mov rbp, -16777216
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+24], rax
	mov rax, QWORD PTR [rsi+120]
	shr rax, 28
	and rax, r12
	mov QWORD PTR [r11+56], rax
	xor eax, eax
	mov QWORD PTR [r11+88], rax
	xor eax, eax
	mov QWORD PTR [r11+120], rax
	xor eax, eax
	mov QWORD PTR [r11+152], rax
	xor eax, eax
	mov QWORD PTR [r11+184], rax
	sub r8, 1
	jne 267b
	mov r11, QWORD PTR [rdi+232]
	add r11, 0
	mov rax, QWORD PTR [rdi+56]
	and rax, r12
	mov QWORD PTR [r11+192], rax
	mov QWORD PTR [r11+200], rax
	mov QWORD PTR [r11+208], rax
	mov QWORD PTR [r11+216], rax
	xor eax, eax
	mov QWORD PTR [r11+3872], rax
	mov QWORD PTR [r11+3880], rax
	mov QWORD PTR [r11+3888], rax
	mov QWORD PTR [r11+3896], rax
	mov QWORD PTR [r11+3904], rax
	mov QWORD PTR [r11+3912], rax
	mov QWORD PTR [r11+3920], rax
	mov QWORD PTR [r11+3928], rax
	mov QWORD PTR [r11+3936], rax
	mov QWORD PTR [r11+3944], rax
	mov QWORD PTR [r11+3952], rax
	mov QWORD PTR [r11+3960], rax
	mov QWORD PTR [r11+3968], rax
	mov QWORD PTR [r11+3976], rax
	mov QWORD PTR [r11+3984], rax
	mov QWORD PTR [r11+3992], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+200]
	mov rcx, QWORD PTR [rax+160]
	add r11, 4000
	sub r11, rcx
276:
	movzx eax, BYTE PTR [rsi]
	mov BYTE PTR [r11], al
	add rsi, 1
	add r11, 1
	sub rcx, 1
	jne 276b
	mov rdi, QWORD PTR [rdi+128]
	mov rdi, QWORD PTR [rdi+240]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+104]
	xor r14d, r14d
277:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 277b
	mov ecx, 34
	mov QWORD PTR [rdi+240], rcx
278:
	mov rbx, QWORD PTR [rdi+104]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
279:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [r8+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 279b
	xor eax, eax
	add rbp, rbp
	adc rax, 0
	mov QWORD PTR [r8+r12*8], rax
	xor ebp, ebp
	xor r14d, r14d
280:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 280b
	mov rax, QWORD PTR [r8+r12*8]
	add rbp, rbp
	sbb rax, 0
	sbb rbp, rbp
	xor r14d, r14d
281:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 281b
	mov rcx, QWORD PTR [rdi+240]
	sub rcx, 1
	mov QWORD PTR [rdi+240], rcx
	jne 278b
	mov r8d, 5
282:
	cmp r8, 5
	je 283f
	cmp r8, 4
	je 285f
	cmp r8, 3
	je 287f
	cmp r8, 2
	je 289f
	mov rsi, QWORD PTR [rdi+112]
	mov r11, QWORD PTR [rdi+232]
	add r11, 9024
	movabs r12, 4503599627370495
	jmp 290f
289:
	mov rsi, QWORD PTR [rdi+112]
	mov r11, QWORD PTR [rdi+232]
	add r11, 5024
	movabs r12, 4503599627370495
290:
	jmp 288f
287:
	mov rsi, QWORD PTR [rdi+96]
	mov r11, QWORD PTR [rdi+232]
	add r11, 5216
	movabs r12, 4503599627370495
288:
	jmp 286f
285:
	mov rsi, QWORD PTR [rdi+104]
	mov r11, QWORD PTR [rdi+232]
	add r11, 8800
	movabs r12, 4503599627370495
286:
	jmp 284f
283:
	mov rsi, QWORD PTR [rdi+64]
	mov r11, QWORD PTR [rdi+232]
	add r11, 4800
	movabs r12, 4503599627370495
284:
	mov rax, QWORD PTR [rsi]
	and rax, r12
	mov QWORD PTR [r11], rax
	mov rax, QWORD PTR [rsi]
	shr rax, 52
	mov rcx, QWORD PTR [rsi+8]
	ror rcx, 52
	mov rbp, -4096
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+32], rax
	mov rax, QWORD PTR [rsi+8]
	shr rax, 40
	mov rcx, QWORD PTR [rsi+16]
	ror rcx, 40
	mov rbp, -16777216
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+64], rax
	mov rax, QWORD PTR [rsi+16]
	shr rax, 28
	mov rcx, QWORD PTR [rsi+24]
	ror rcx, 28
	movabs rbp, -68719476736
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+96], rax
	mov rax, QWORD PTR [rsi+24]
	shr rax, 16
	mov rcx, QWORD PTR [rsi+32]
	ror rcx, 16
	movabs rbp, -281474976710656
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+128], rax
	mov rax, QWORD PTR [rsi+32]
	shr rax, 4
	and rax, r12
	mov QWORD PTR [r11+160], rax
	mov rax, QWORD PTR [rsi+32]
	shr rax, 56
	mov rcx, QWORD PTR [rsi+40]
	ror rcx, 56
	mov rbp, -256
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+8], rax
	mov rax, QWORD PTR [rsi+40]
	shr rax, 44
	mov rcx, QWORD PTR [rsi+48]
	ror rcx, 44
	mov rbp, -1048576
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+40], rax
	mov rax, QWORD PTR [rsi+48]
	shr rax, 32
	mov rcx, QWORD PTR [rsi+56]
	ror rcx, 32
	movabs rbp, -4294967296
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+72], rax
	mov rax, QWORD PTR [rsi+56]
	shr rax, 20
	mov rcx, QWORD PTR [rsi+64]
	ror rcx, 20
	movabs rbp, -17592186044416
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+104], rax
	mov rax, QWORD PTR [rsi+64]
	shr rax, 8
	and rax, r12
	mov QWORD PTR [r11+136], rax
	mov rax, QWORD PTR [rsi+64]
	shr rax, 60
	mov rcx, QWORD PTR [rsi+72]
	ror rcx, 60
	mov rbp, -16
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+168], rax
	mov rax, QWORD PTR [rsi+72]
	shr rax, 48
	mov rcx, QWORD PTR [rsi+80]
	ror rcx, 48
	mov rbp, -65536
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+16], rax
	mov rax, QWORD PTR [rsi+80]
	shr rax, 36
	mov rcx, QWORD PTR [rsi+88]
	ror rcx, 36
	mov rbp, -268435456
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+48], rax
	mov rax, QWORD PTR [rsi+88]
	shr rax, 24
	mov rcx, QWORD PTR [rsi+96]
	ror rcx, 24
	movabs rbp, -1099511627776
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+80], rax
	mov rax, QWORD PTR [rsi+96]
	shr rax, 12
	and rax, r12
	mov QWORD PTR [r11+112], rax
	mov rax, QWORD PTR [rsi+104]
	and rax, r12
	mov QWORD PTR [r11+144], rax
	mov rax, QWORD PTR [rsi+104]
	shr rax, 52
	mov rcx, QWORD PTR [rsi+112]
	ror rcx, 52
	mov rbp, -4096
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+176], rax
	mov rax, QWORD PTR [rsi+112]
	shr rax, 40
	mov rcx, QWORD PTR [rsi+120]
	ror rcx, 40
	mov rbp, -16777216
	and rcx, rbp
	or rax, rcx
	and rax, r12
	mov QWORD PTR [r11+24], rax
	mov rax, QWORD PTR [rsi+120]
	shr rax, 28
	and rax, r12
	mov QWORD PTR [r11+56], rax
	xor eax, eax
	mov QWORD PTR [r11+88], rax
	xor eax, eax
	mov QWORD PTR [r11+120], rax
	xor eax, eax
	mov QWORD PTR [r11+152], rax
	xor eax, eax
	mov QWORD PTR [r11+184], rax
	sub r8, 1
	jne 282b
	mov r11, QWORD PTR [rdi+232]
	add r11, 4800
	mov rax, QWORD PTR [rdi+56]
	and rax, r12
	mov QWORD PTR [r11+192], rax
	mov QWORD PTR [r11+200], rax
	mov QWORD PTR [r11+208], rax
	mov QWORD PTR [r11+216], rax
	xor eax, eax
	mov QWORD PTR [r11+3872], rax
	mov QWORD PTR [r11+3880], rax
	mov QWORD PTR [r11+3888], rax
	mov QWORD PTR [r11+3896], rax
	mov QWORD PTR [r11+3904], rax
	mov QWORD PTR [r11+3912], rax
	mov QWORD PTR [r11+3920], rax
	mov QWORD PTR [r11+3928], rax
	mov QWORD PTR [r11+3936], rax
	mov QWORD PTR [r11+3944], rax
	mov QWORD PTR [r11+3952], rax
	mov QWORD PTR [r11+3960], rax
	mov QWORD PTR [r11+3968], rax
	mov QWORD PTR [r11+3976], rax
	mov QWORD PTR [r11+3984], rax
	mov QWORD PTR [r11+3992], rax
	mov QWORD PTR [r11+4224], rax
	mov QWORD PTR [r11+4256], rax
	mov QWORD PTR [r11+4288], rax
	mov QWORD PTR [r11+4320], rax
	mov QWORD PTR [r11+4352], rax
	mov QWORD PTR [r11+4384], rax
	mov QWORD PTR [r11+4232], rax
	mov QWORD PTR [r11+4264], rax
	mov QWORD PTR [r11+4296], rax
	mov QWORD PTR [r11+4328], rax
	mov QWORD PTR [r11+4360], rax
	mov QWORD PTR [r11+4392], rax
	mov QWORD PTR [r11+4240], rax
	mov QWORD PTR [r11+4272], rax
	mov QWORD PTR [r11+4304], rax
	mov QWORD PTR [r11+4336], rax
	mov QWORD PTR [r11+4368], rax
	mov QWORD PTR [r11+4400], rax
	mov QWORD PTR [r11+4248], rax
	mov QWORD PTR [r11+4280], rax
	mov QWORD PTR [r11+4312], rax
	mov QWORD PTR [r11+4344], rax
	mov QWORD PTR [r11+4376], rax
	mov QWORD PTR [r11+4408], rax
	mov eax, 1
	mov QWORD PTR [r11+4224], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+216]
	mov rcx, QWORD PTR [rax+192]
	add r11, 4000
	sub r11, rcx
291:
	movzx eax, BYTE PTR [rsi]
	mov BYTE PTR [r11], al
	add rsi, 1
	add r11, 1
	sub rcx, 1
	jne 291b
	mov rbx, QWORD PTR [rdi+232]
	xor eax, eax
	mov QWORD PTR [rbx+608], rax
	mov QWORD PTR [rbx+640], rax
	mov QWORD PTR [rbx+672], rax
	mov QWORD PTR [rbx+704], rax
	mov QWORD PTR [rbx+736], rax
	mov QWORD PTR [rbx+768], rax
	mov QWORD PTR [rbx+616], rax
	mov QWORD PTR [rbx+648], rax
	mov QWORD PTR [rbx+680], rax
	mov QWORD PTR [rbx+712], rax
	mov QWORD PTR [rbx+744], rax
	mov QWORD PTR [rbx+776], rax
	mov QWORD PTR [rbx+624], rax
	mov QWORD PTR [rbx+656], rax
	mov QWORD PTR [rbx+688], rax
	mov QWORD PTR [rbx+720], rax
	mov QWORD PTR [rbx+752], rax
	mov QWORD PTR [rbx+784], rax
	mov QWORD PTR [rbx+632], rax
	mov QWORD PTR [rbx+664], rax
	mov QWORD PTR [rbx+696], rax
	mov QWORD PTR [rbx+728], rax
	mov QWORD PTR [rbx+760], rax
	mov QWORD PTR [rbx+792], rax
	mov rax, 1
	mov QWORD PTR [rbx+744], rax
	xor eax, eax
	mov QWORD PTR [rbx+5408], rax
	mov QWORD PTR [rbx+5440], rax
	mov QWORD PTR [rbx+5472], rax
	mov QWORD PTR [rbx+5504], rax
	mov QWORD PTR [rbx+5536], rax
	mov QWORD PTR [rbx+5568], rax
	mov QWORD PTR [rbx+5416], rax
	mov QWORD PTR [rbx+5448], rax
	mov QWORD PTR [rbx+5480], rax
	mov QWORD PTR [rbx+5512], rax
	mov QWORD PTR [rbx+5544], rax
	mov QWORD PTR [rbx+5576], rax
	mov QWORD PTR [rbx+5424], rax
	mov QWORD PTR [rbx+5456], rax
	mov QWORD PTR [rbx+5488], rax
	mov QWORD PTR [rbx+5520], rax
	mov QWORD PTR [rbx+5552], rax
	mov QWORD PTR [rbx+5584], rax
	mov QWORD PTR [rbx+5432], rax
	mov QWORD PTR [rbx+5464], rax
	mov QWORD PTR [rbx+5496], rax
	mov QWORD PTR [rbx+5528], rax
	mov QWORD PTR [rbx+5560], rax
	mov QWORD PTR [rbx+5592], rax
	mov rax, 1
	mov QWORD PTR [rbx+5544], rax
	mov r8, rbx
	add r8, 608
	mov r9, rbx
	add r9, 608
	mov r11, rbx
	add r11, 4416
	call {vg_rsa_amm_core_ifma512}
	xor eax, eax
	mov QWORD PTR [rbx+608], rax
	mov QWORD PTR [rbx+640], rax
	mov QWORD PTR [rbx+672], rax
	mov QWORD PTR [rbx+704], rax
	mov QWORD PTR [rbx+736], rax
	mov QWORD PTR [rbx+768], rax
	mov QWORD PTR [rbx+616], rax
	mov QWORD PTR [rbx+648], rax
	mov QWORD PTR [rbx+680], rax
	mov QWORD PTR [rbx+712], rax
	mov QWORD PTR [rbx+744], rax
	mov QWORD PTR [rbx+776], rax
	mov QWORD PTR [rbx+624], rax
	mov QWORD PTR [rbx+656], rax
	mov QWORD PTR [rbx+688], rax
	mov QWORD PTR [rbx+720], rax
	mov QWORD PTR [rbx+752], rax
	mov QWORD PTR [rbx+784], rax
	mov QWORD PTR [rbx+632], rax
	mov QWORD PTR [rbx+664], rax
	mov QWORD PTR [rbx+696], rax
	mov QWORD PTR [rbx+728], rax
	mov QWORD PTR [rbx+760], rax
	mov QWORD PTR [rbx+792], rax
	movabs rax, 2251799813685248
	mov QWORD PTR [rbx+792], rax
	xor eax, eax
	mov QWORD PTR [rbx+5408], rax
	mov QWORD PTR [rbx+5440], rax
	mov QWORD PTR [rbx+5472], rax
	mov QWORD PTR [rbx+5504], rax
	mov QWORD PTR [rbx+5536], rax
	mov QWORD PTR [rbx+5568], rax
	mov QWORD PTR [rbx+5416], rax
	mov QWORD PTR [rbx+5448], rax
	mov QWORD PTR [rbx+5480], rax
	mov QWORD PTR [rbx+5512], rax
	mov QWORD PTR [rbx+5544], rax
	mov QWORD PTR [rbx+5576], rax
	mov QWORD PTR [rbx+5424], rax
	mov QWORD PTR [rbx+5456], rax
	mov QWORD PTR [rbx+5488], rax
	mov QWORD PTR [rbx+5520], rax
	mov QWORD PTR [rbx+5552], rax
	mov QWORD PTR [rbx+5584], rax
	mov QWORD PTR [rbx+5432], rax
	mov QWORD PTR [rbx+5464], rax
	mov QWORD PTR [rbx+5496], rax
	mov QWORD PTR [rbx+5528], rax
	mov QWORD PTR [rbx+5560], rax
	mov QWORD PTR [rbx+5592], rax
	movabs rax, 2251799813685248
	mov QWORD PTR [rbx+5592], rax
	mov r8, rbx
	add r8, 608
	mov r9, rbx
	add r9, 4000
	mov r11, rbx
	add r11, 4000
	call {vg_rsa_amm_ifma512}
	mov r8, rbx
	add r8, 608
	mov r9, rbx
	add r9, 224
	mov r11, rbx
	add r11, 224
	call {vg_rsa_amm_ifma512}
	mov r8, rbx
	add r8, 608
	mov r9, rbx
	add r9, 416
	mov r11, rbx
	add r11, 416
	call {vg_rsa_amm_ifma512}
	vmovdqu64 ymm0, YMMWORD PTR [rbx+4224]
	vmovdqu64 YMMWORD PTR [rbx+4608], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+4256]
	vmovdqu64 YMMWORD PTR [rbx+4640], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+4288]
	vmovdqu64 YMMWORD PTR [rbx+4672], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+4320]
	vmovdqu64 YMMWORD PTR [rbx+4704], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+4352]
	vmovdqu64 YMMWORD PTR [rbx+4736], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+4384]
	vmovdqu64 YMMWORD PTR [rbx+4768], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+9024]
	vmovdqu64 YMMWORD PTR [rbx+9408], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+9056]
	vmovdqu64 YMMWORD PTR [rbx+9440], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+9088]
	vmovdqu64 YMMWORD PTR [rbx+9472], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+9120]
	vmovdqu64 YMMWORD PTR [rbx+9504], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+9152]
	vmovdqu64 YMMWORD PTR [rbx+9536], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+9184]
	vmovdqu64 YMMWORD PTR [rbx+9568], ymm0
	mov r8, rbx
	add r8, 224
	mov r9, rbx
	add r9, 4000
	mov r11, rbx
	add r11, 4224
	call {vg_rsa_amm_ifma512}
	mov r13d, 800
292:
	cmp r13, 1184
	jb 293f
	mov r8, rbx
	add r8, r13
	sub r8, 192
	mov r9, rbx
	add r9, 416
	mov r11, rbx
	add r11, r13
	jmp 294f
293:
	mov r8, rbx
	add r8, r13
	sub r8, 576
	mov r9, rbx
	add r9, 4000
	mov r11, r8
294:
	call {vg_rsa_amm_ifma512}
	cmp r13, 992
	je 295f
	jmp 296f
295:
	vmovdqu64 ymm0, YMMWORD PTR [rbx+224]
	vmovdqu64 YMMWORD PTR [rbx+800], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+256]
	vmovdqu64 YMMWORD PTR [rbx+832], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+288]
	vmovdqu64 YMMWORD PTR [rbx+864], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+320]
	vmovdqu64 YMMWORD PTR [rbx+896], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+352]
	vmovdqu64 YMMWORD PTR [rbx+928], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+384]
	vmovdqu64 YMMWORD PTR [rbx+960], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+5024]
	vmovdqu64 YMMWORD PTR [rbx+5600], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+5056]
	vmovdqu64 YMMWORD PTR [rbx+5632], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+5088]
	vmovdqu64 YMMWORD PTR [rbx+5664], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+5120]
	vmovdqu64 YMMWORD PTR [rbx+5696], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+5152]
	vmovdqu64 YMMWORD PTR [rbx+5728], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+5184]
	vmovdqu64 YMMWORD PTR [rbx+5760], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+416]
	vmovdqu64 YMMWORD PTR [rbx+992], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+448]
	vmovdqu64 YMMWORD PTR [rbx+1024], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+480]
	vmovdqu64 YMMWORD PTR [rbx+1056], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+512]
	vmovdqu64 YMMWORD PTR [rbx+1088], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+544]
	vmovdqu64 YMMWORD PTR [rbx+1120], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+576]
	vmovdqu64 YMMWORD PTR [rbx+1152], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+5216]
	vmovdqu64 YMMWORD PTR [rbx+5792], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+5248]
	vmovdqu64 YMMWORD PTR [rbx+5824], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+5280]
	vmovdqu64 YMMWORD PTR [rbx+5856], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+5312]
	vmovdqu64 YMMWORD PTR [rbx+5888], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+5344]
	vmovdqu64 YMMWORD PTR [rbx+5920], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+5376]
	vmovdqu64 YMMWORD PTR [rbx+5952], ymm0
296:
	add r13, 192
	cmp r13, 3872
	jne 292b
	mov r13d, 0
297:
	cmp r13, 256
	je 298f
	mov r8, r13
	shr r8, 1
	mov rdx, r13
	and rdx, 1
	sub rdx, 1
	movzx eax, BYTE PTR [rbx+r8*1+3872]
	movzx esi, BYTE PTR [rbx+r8*1+8672]
	mov rcx, rax
	shr rcx, 4
	and rax, 15
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [rbx+4192], rax
	mov rcx, rsi
	shr rcx, 4
	and rsi, 15
	xor rcx, rsi
	and rcx, rdx
	xor rsi, rcx
	mov QWORD PTR [rbx+8992], rsi
	mov r8, rbx
	add r8, 800
	mov rdx, QWORD PTR [rbx+4192]
	xor ecx, ecx
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm2, ymm2, ymm2
	vpxorq ymm3, ymm3, ymm3
	vpxorq ymm4, ymm4, ymm4
	vpxorq ymm5, ymm5, ymm5
2100:
	mov rax, rcx
	xor rax, rdx
	cmp rax, 1
	sbb rax, rax
	vmovq xmm6, rax
	vpbroadcastq ymm6, xmm6
	vmovdqu64 ymm7, YMMWORD PTR [r8]
	vpternlogq ymm0, ymm7, ymm6, 248
	vmovdqu64 ymm7, YMMWORD PTR [r8+32]
	vpternlogq ymm1, ymm7, ymm6, 248
	vmovdqu64 ymm7, YMMWORD PTR [r8+64]
	vpternlogq ymm2, ymm7, ymm6, 248
	vmovdqu64 ymm7, YMMWORD PTR [r8+96]
	vpternlogq ymm3, ymm7, ymm6, 248
	vmovdqu64 ymm7, YMMWORD PTR [r8+128]
	vpternlogq ymm4, ymm7, ymm6, 248
	vmovdqu64 ymm7, YMMWORD PTR [r8+160]
	vpternlogq ymm5, ymm7, ymm6, 248
	add r8, 192
	add rcx, 1
	cmp rcx, 16
	jne 2100b
	vmovdqu64 YMMWORD PTR [rbx+608], ymm0
	vmovdqu64 YMMWORD PTR [rbx+640], ymm1
	vmovdqu64 YMMWORD PTR [rbx+672], ymm2
	vmovdqu64 YMMWORD PTR [rbx+704], ymm3
	vmovdqu64 YMMWORD PTR [rbx+736], ymm4
	vmovdqu64 YMMWORD PTR [rbx+768], ymm5
	mov r8, rbx
	add r8, 5600
	mov rdx, QWORD PTR [rbx+8992]
	xor ecx, ecx
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm2, ymm2, ymm2
	vpxorq ymm3, ymm3, ymm3
	vpxorq ymm4, ymm4, ymm4
	vpxorq ymm5, ymm5, ymm5
2101:
	mov rax, rcx
	xor rax, rdx
	cmp rax, 1
	sbb rax, rax
	vmovq xmm6, rax
	vpbroadcastq ymm6, xmm6
	vmovdqu64 ymm7, YMMWORD PTR [r8]
	vpternlogq ymm0, ymm7, ymm6, 248
	vmovdqu64 ymm7, YMMWORD PTR [r8+32]
	vpternlogq ymm1, ymm7, ymm6, 248
	vmovdqu64 ymm7, YMMWORD PTR [r8+64]
	vpternlogq ymm2, ymm7, ymm6, 248
	vmovdqu64 ymm7, YMMWORD PTR [r8+96]
	vpternlogq ymm3, ymm7, ymm6, 248
	vmovdqu64 ymm7, YMMWORD PTR [r8+128]
	vpternlogq ymm4, ymm7, ymm6, 248
	vmovdqu64 ymm7, YMMWORD PTR [r8+160]
	vpternlogq ymm5, ymm7, ymm6, 248
	add r8, 192
	add rcx, 1
	cmp rcx, 16
	jne 2101b
	vmovdqu64 YMMWORD PTR [rbx+5408], ymm0
	vmovdqu64 YMMWORD PTR [rbx+5440], ymm1
	vmovdqu64 YMMWORD PTR [rbx+5472], ymm2
	vmovdqu64 YMMWORD PTR [rbx+5504], ymm3
	vmovdqu64 YMMWORD PTR [rbx+5536], ymm4
	vmovdqu64 YMMWORD PTR [rbx+5568], ymm5
	mov r15d, 5
	jmp 299f
298:
	vmovdqu64 ymm0, YMMWORD PTR [rbx+4224]
	vmovdqu64 YMMWORD PTR [rbx+608], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+4256]
	vmovdqu64 YMMWORD PTR [rbx+640], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+4288]
	vmovdqu64 YMMWORD PTR [rbx+672], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+4320]
	vmovdqu64 YMMWORD PTR [rbx+704], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+4352]
	vmovdqu64 YMMWORD PTR [rbx+736], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+4384]
	vmovdqu64 YMMWORD PTR [rbx+768], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+9024]
	vmovdqu64 YMMWORD PTR [rbx+5408], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+9056]
	vmovdqu64 YMMWORD PTR [rbx+5440], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+9088]
	vmovdqu64 YMMWORD PTR [rbx+5472], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+9120]
	vmovdqu64 YMMWORD PTR [rbx+5504], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+9152]
	vmovdqu64 YMMWORD PTR [rbx+5536], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+9184]
	vmovdqu64 YMMWORD PTR [rbx+5568], ymm0
	mov r15d, 1
299:
2102:
	cmp r15, 1
	je 2103f
	mov r8, rbx
	add r8, 224
	mov r9, rbx
	add r9, 224
	mov r11, rbx
	add r11, 224
	jmp 2104f
2103:
	mov r8, rbx
	add r8, 224
	mov r9, rbx
	add r9, 608
	mov r11, rbx
	add r11, 224
2104:
	call {vg_rsa_amm_ifma512}
	sub r15, 1
	jne 2102b
	add r13, 1
	cmp r13, 257
	jne 297b
	mov r8, rbx
	add r8, 224
	mov r9, rbx
	add r9, 4608
	mov r11, rbx
	add r11, 224
	call {vg_rsa_amm_core_ifma512}
	vzeroupper
	mov r11, QWORD PTR [rdi+232]
	add r11, 5024
	mov r8, QWORD PTR [rdi+80]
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
	mov rcx, QWORD PTR [r11+8]
	ror rcx, 8
	movabs rbp, -72057594037927936
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+32], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+8]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+40]
	ror rcx, 20
	movabs rbp, -17592186044416
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+40], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+40]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+72]
	ror rcx, 32
	movabs rbp, -4294967296
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+48], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+72]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+104]
	ror rcx, 44
	mov rbp, -1048576
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+56], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+104]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+136]
	ror rcx, 56
	mov rbp, -256
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+168]
	ror rcx, 4
	movabs rbp, -1152921504606846976
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+64], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+168]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+16]
	ror rcx, 16
	movabs rbp, -281474976710656
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+72], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+16]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+48]
	ror rcx, 28
	movabs rbp, -68719476736
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+80], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+48]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+80]
	ror rcx, 40
	mov rbp, -16777216
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+88], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+80]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+112]
	ror rcx, 52
	mov rbp, -4096
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+96], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+144]
	or rax, rcx
	mov rcx, QWORD PTR [r11+176]
	ror rcx, 12
	movabs rbp, -4503599627370496
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+104], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+176]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+24]
	ror rcx, 24
	movabs rbp, -1099511627776
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+112], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+24]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+56]
	ror rcx, 36
	mov rbp, -268435456
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+120], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+56]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+88]
	ror rcx, 48
	mov rbp, -65536
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+128], rax
	mov rbx, QWORD PTR [rdi+112]
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
2105:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 2105b
	mov rax, QWORD PTR [r8+r12*8]
	add rbp, rbp
	sbb rax, 0
	sbb rbp, rbp
	xor r14d, r14d
2106:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2106b
	mov rdi, QWORD PTR [rdi+128]
	mov rdi, QWORD PTR [rdi+232]
	mov r11, QWORD PTR [rdi+232]
	add r11, 224
	mov r8, QWORD PTR [rdi+80]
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
	mov rcx, QWORD PTR [r11+8]
	ror rcx, 8
	movabs rbp, -72057594037927936
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+32], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+8]
	shr rcx, 8
	or rax, rcx
	mov rcx, QWORD PTR [r11+40]
	ror rcx, 20
	movabs rbp, -17592186044416
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+40], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+40]
	shr rcx, 20
	or rax, rcx
	mov rcx, QWORD PTR [r11+72]
	ror rcx, 32
	movabs rbp, -4294967296
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+48], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+72]
	shr rcx, 32
	or rax, rcx
	mov rcx, QWORD PTR [r11+104]
	ror rcx, 44
	mov rbp, -1048576
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+56], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+104]
	shr rcx, 44
	or rax, rcx
	mov rcx, QWORD PTR [r11+136]
	ror rcx, 56
	mov rbp, -256
	and rcx, rbp
	or rax, rcx
	mov rcx, QWORD PTR [r11+168]
	ror rcx, 4
	movabs rbp, -1152921504606846976
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+64], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+168]
	shr rcx, 4
	or rax, rcx
	mov rcx, QWORD PTR [r11+16]
	ror rcx, 16
	movabs rbp, -281474976710656
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+72], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+16]
	shr rcx, 16
	or rax, rcx
	mov rcx, QWORD PTR [r11+48]
	ror rcx, 28
	movabs rbp, -68719476736
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+80], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+48]
	shr rcx, 28
	or rax, rcx
	mov rcx, QWORD PTR [r11+80]
	ror rcx, 40
	mov rbp, -16777216
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+88], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+80]
	shr rcx, 40
	or rax, rcx
	mov rcx, QWORD PTR [r11+112]
	ror rcx, 52
	mov rbp, -4096
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+96], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+144]
	or rax, rcx
	mov rcx, QWORD PTR [r11+176]
	ror rcx, 12
	movabs rbp, -4503599627370496
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+104], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+176]
	shr rcx, 12
	or rax, rcx
	mov rcx, QWORD PTR [r11+24]
	ror rcx, 24
	movabs rbp, -1099511627776
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+112], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+24]
	shr rcx, 24
	or rax, rcx
	mov rcx, QWORD PTR [r11+56]
	ror rcx, 36
	mov rbp, -268435456
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+120], rax
	xor eax, eax
	mov rcx, QWORD PTR [r11+56]
	shr rcx, 36
	or rax, rcx
	mov rcx, QWORD PTR [r11+88]
	ror rcx, 48
	mov rbp, -65536
	and rcx, rbp
	or rax, rcx
	mov QWORD PTR [r8+128], rax
	mov rbx, QWORD PTR [rdi+112]
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
2107:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 2107b
	mov rax, QWORD PTR [r8+r12*8]
	add rbp, rbp
	sbb rax, 0
	sbb rbp, rbp
	xor r14d, r14d
2108:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2108b
	mov rdi, QWORD PTR [rdi+128]
259:
	mov rdi, QWORD PTR [rdi+232]
	mov rsi, QWORD PTR [rsp+104]
	mov rax, QWORD PTR [rdi+48]
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rsi, rax
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+96]
	xor r14d, r14d
2109:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2109b
	mov rax, QWORD PTR [rdi+128]
	mov r15, QWORD PTR [rax+176]
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+96]
	xor r14d, r14d
2110:
	mov rax, QWORD PTR [rbx+r14*8]
	and rax, r15
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2110b
	mov rax, r15
	xor rax, -1
	and rax, 1
	or rax, QWORD PTR [rbx]
	mov QWORD PTR [rbx], rax
	mov rax, QWORD PTR [rdi+128]
	mov rax, QWORD PTR [rax+240]
	mov rsi, QWORD PTR [rax+112]
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+72]
	xor r14d, r14d
2111:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2111b
	mov edx, 1
	mov ecx, 1
	mov r8d, 4
	call {vg_rsa_mont_mul_adx}
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+72]
	mov rbx, QWORD PTR [rdi+96]
	xor r14d, r14d
2112:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2112b
	mov r8, QWORD PTR [rdi+112]
	mov r10, QWORD PTR [rdi+96]
	mov rsi, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	xor ebp, ebp
	xor r14d, r14d
2113:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 2113b
	mov r15, rbp
	xor ebp, ebp
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	mov rbx, QWORD PTR [rdi+104]
	xor r14d, r14d
2114:
	mov rax, QWORD PTR [r10+r14*8]
	and rax, r15
	add rbp, rbp
	adc rax, QWORD PTR [r8+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 2114b
	mov r8, QWORD PTR [rdi+72]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
2115:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2115b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+224]
	mov rcx, QWORD PTR [rax+160]
	mov rbx, QWORD PTR [rdi+72]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
2116:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 2117f
	jmp 2118f
2117:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
2118:
	test rdx, rdx
	jne 2116b
	mov r15, QWORD PTR [rdi+192]
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+72]
	xor r14d, r14d
2119:
	mov rax, QWORD PTR [rbx+r14*8]
	and rax, r15
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2119b
	mov edx, 6
	mov ecx, 5
	mov r8d, 1
	call {vg_rsa_mont_mul_adx}
	mov rdi, QWORD PTR [rdi+128]
235:
	mov r8, QWORD PTR [rdi+80]
	mov rbx, QWORD PTR [rdi+48]
	xor eax, eax
	mov rcx, rbx
	add rcx, rcx
	add rcx, 2
	xor r14d, r14d
2120:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, rcx
	jne 2120b
	mov rax, QWORD PTR [rdi+240]
	mov rsi, QWORD PTR [rax+112]
	mov r12, QWORD PTR [rax+48]
	mov rbx, QWORD PTR [rdi+80]
	xor r14d, r14d
2121:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2121b
	mov rax, QWORD PTR [rdi+232]
	mov r11, QWORD PTR [rax+112]
	mov r10, QWORD PTR [rax+48]
	mov rax, QWORD PTR [rdi+240]
	mov r9, QWORD PTR [rax+64]
	mov r12, QWORD PTR [rax+48]
	mov r8, QWORD PTR [rdi+80]
	xor r13d, r13d
2122:
	mov rcx, QWORD PTR [r11+r13*8]
	xor ebp, ebp
	xor r14d, r14d
2123:
	mov rax, QWORD PTR [r9+r14*8]
	mul rcx
	add rax, QWORD PTR [r8+r14*8]
	adc rdx, 0
	add rax, rbp
	adc rdx, 0
	mov QWORD PTR [r8+r14*8], rax
	mov rbp, rdx
	add r14, 1
	cmp r14, r12
	jne 2123b
	mov rax, QWORD PTR [r8+r12*8]
	add rax, rbp
	mov QWORD PTR [r8+r12*8], rax
	mov rax, QWORD PTR [r8+r12*8+8]
	adc rax, 0
	mov QWORD PTR [r8+r12*8+8], rax
	add r8, 8
	add r13, 1
	cmp r13, r10
	jne 2122b
	mov rbx, QWORD PTR [rdi+80]
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+144]
	mov r15, QWORD PTR [rdi+176]
	xor edx, edx
	mov r14, rsi
	add r14, rcx
2124:
	mov rbp, rdx
	and rbp, 7
	je 2125f
	jmp 2126f
2125:
	mov rbp, rdx
	shr rbp, 3
	mov rax, QWORD PTR [rbx+rbp*8]
	and rax, r15
2126:
	sub r14, 1
	mov BYTE PTR [r14], al
	shr rax, 8
	add rdx, 1
	cmp rdx, rcx
	jne 2124b
	mov rax, QWORD PTR [rdi+176]
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	jmp 21f
20:
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+144]
	xor eax, eax
2127:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 2127b
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
21:
	ret
	.cfi_endproc
	.p2align 6
