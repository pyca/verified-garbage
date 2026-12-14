// The functions of `src/internal/vg_argon2_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_argon2_shared:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbx
	.cfi_def_cfa_offset 16
	push rbp
	.cfi_def_cfa_offset 24
	push r12
	.cfi_def_cfa_offset 32
	push r13
	.cfi_def_cfa_offset 40
	push r14
	.cfi_def_cfa_offset 48
	push r15
	.cfi_def_cfa_offset 56
	push rax
	.cfi_def_cfa_offset 64
	push rax
	.cfi_def_cfa_offset 72
	push rax
	.cfi_def_cfa_offset 80
	push rax
	.cfi_def_cfa_offset 88
	push rax
	.cfi_def_cfa_offset 96
	push rax
	.cfi_def_cfa_offset 104
	push rax
	.cfi_def_cfa_offset 112
	push rax
	.cfi_def_cfa_offset 120
	push rax
	.cfi_def_cfa_offset 128
	push rax
	.cfi_def_cfa_offset 136
	push rax
	.cfi_def_cfa_offset 144
	push rax
	.cfi_def_cfa_offset 152
	push rax
	.cfi_def_cfa_offset 160
	push rax
	.cfi_def_cfa_offset 168
	push rax
	.cfi_def_cfa_offset 176
	push rax
	.cfi_def_cfa_offset 184
	push rax
	.cfi_def_cfa_offset 192
	push rax
	.cfi_def_cfa_offset 200
	push rax
	.cfi_def_cfa_offset 208
	push rax
	.cfi_def_cfa_offset 216
	push rax
	.cfi_def_cfa_offset 224
	push rax
	.cfi_def_cfa_offset 232
	push rax
	.cfi_def_cfa_offset 240
	push rax
	.cfi_def_cfa_offset 248
	push rax
	.cfi_def_cfa_offset 256
	push rax
	.cfi_def_cfa_offset 264
	push rax
	.cfi_def_cfa_offset 272
	push rax
	.cfi_def_cfa_offset 280
	push rax
	.cfi_def_cfa_offset 288
	push rax
	.cfi_def_cfa_offset 296
	push rax
	.cfi_def_cfa_offset 304
	push rax
	.cfi_def_cfa_offset 312
	push rax
	.cfi_def_cfa_offset 320
	push rax
	.cfi_def_cfa_offset 328
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+176], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+184], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+192], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+200], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+208], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+216], rax
	mov rax, QWORD PTR [rsp+376]
	mov QWORD PTR [rsp+224], rax
	mov rax, QWORD PTR [rsp+384]
	mov QWORD PTR [rsp+232], rax
	mov rax, QWORD PTR [rsp+392]
	mov QWORD PTR [rsp+240], rax
	mov rax, QWORD PTR [rsp+400]
	mov QWORD PTR [rsp+248], rax
	mov rax, QWORD PTR [rsp+408]
	mov QWORD PTR [rsp+256], rax
	mov rax, QWORD PTR [rsp+416]
	mov QWORD PTR [rsp+264], rax
	mov rbp, rsp
	mov edi, edi
	mov r9d, r9d
	mov QWORD PTR [rbp+72], r9
	mov QWORD PTR [rbp+80], r8
	mov QWORD PTR [rbp+88], rcx
	mov QWORD PTR [rbp+96], rdx
	mov QWORD PTR [rbp+104], rsi
	mov QWORD PTR [rbp+112], rdi
	mov rbx, QWORD PTR [rbp+248]
	mov rax, QWORD PTR [rbp+176]
	mov eax, eax
	mov QWORD PTR [rbp+176], rax
	mov rax, QWORD PTR [rbp+184]
	mov eax, eax
	mov QWORD PTR [rbp+184], rax
	mov rax, QWORD PTR [rbp+192]
	mov eax, eax
	mov QWORD PTR [rbp+192], rax
	mov rdi, QWORD PTR [rbp+176]
	mov rsi, QWORD PTR [rbp+184]
	add rsi, rsi
	add rsi, rsi
	xor r8d, r8d
	xor r9d, r9d
	xor eax, eax
	cmp rax, 0
	mov rcx, rdi
	shr rcx, 32
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 31
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 30
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 29
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 28
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 27
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 26
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 25
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 24
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 23
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 22
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 21
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 20
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 19
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 18
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 17
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 16
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 15
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 14
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 13
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 12
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 11
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 10
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 9
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 8
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 7
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 6
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 5
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 4
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 3
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 2
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 1
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov r13, r9
	add r13, r13
	add r13, r13
	mov esi, 64
	mov rdi, rbx
	mov rdx, rbx
	add rdx, 832
	xor ecx, ecx
	call {vg_blake2b_init_core}
	mov rax, QWORD PTR [rbp+184]
	mov DWORD PTR [rbx+768], eax
	mov rax, QWORD PTR [rbp+264]
	mov DWORD PTR [rbx+772], eax
	mov rax, QWORD PTR [rbp+176]
	mov DWORD PTR [rbx+776], eax
	mov rax, QWORD PTR [rbp+72]
	mov DWORD PTR [rbx+780], eax
	mov eax, 19
	mov DWORD PTR [rbx+784], eax
	mov rax, QWORD PTR [rbp+112]
	mov DWORD PTR [rbx+788], eax
	xor esi, esi
	mov rdx, rbx
	add rdx, 768
	mov ecx, 24
	mov rdi, rbx
	mov r8, rbx
	add r8, 192
	call QWORD PTR [rsp+440]
	mov r12d, 24
	mov r14, QWORD PTR [rbp+96]
	mov DWORD PTR [rbx+792], r14d
	mov rsi, r12
	mov rdx, rbx
	add rdx, 792
	mov ecx, 4
	mov rdi, rbx
	mov r8, rbx
	add r8, 192
	call QWORD PTR [rsp+440]
	add r12, 4
	mov rsi, r12
	mov rdx, QWORD PTR [rbp+104]
	mov rcx, r14
	mov rdi, rbx
	mov r8, rbx
	add r8, 192
	call QWORD PTR [rsp+440]
	add r12, r14
	mov r14, QWORD PTR [rbp+80]
	mov DWORD PTR [rbx+792], r14d
	mov rsi, r12
	mov rdx, rbx
	add rdx, 792
	mov ecx, 4
	mov rdi, rbx
	mov r8, rbx
	add r8, 192
	call QWORD PTR [rsp+440]
	add r12, 4
	mov rsi, r12
	mov rdx, QWORD PTR [rbp+88]
	mov rcx, r14
	mov rdi, rbx
	mov r8, rbx
	add r8, 192
	call QWORD PTR [rsp+440]
	add r12, r14
	mov r14, QWORD PTR [rbp+208]
	mov DWORD PTR [rbx+792], r14d
	mov rsi, r12
	mov rdx, rbx
	add rdx, 792
	mov ecx, 4
	mov rdi, rbx
	mov r8, rbx
	add r8, 192
	call QWORD PTR [rsp+440]
	add r12, 4
	mov rsi, r12
	mov rdx, QWORD PTR [rbp+200]
	mov rcx, r14
	mov rdi, rbx
	mov r8, rbx
	add r8, 192
	call QWORD PTR [rsp+440]
	add r12, r14
	mov r14, QWORD PTR [rbp+224]
	mov DWORD PTR [rbx+792], r14d
	mov rsi, r12
	mov rdx, rbx
	add rdx, 792
	mov ecx, 4
	mov rdi, rbx
	mov r8, rbx
	add r8, 192
	call QWORD PTR [rsp+440]
	add r12, 4
	mov rsi, r12
	mov rdx, QWORD PTR [rbp+216]
	mov rcx, r14
	mov rdi, rbx
	mov r8, rbx
	add r8, 192
	call QWORD PTR [rsp+440]
	add r12, r14
	mov rsi, r12
	mov rdi, rbx
	mov rdx, rbx
	add rdx, 768
	mov rcx, rbx
	add rcx, 192
	call QWORD PTR [rsp+448]
	mov r14, rbp
	mov eax, 64
	mov rdx, rbx
	add rdx, 768
20:
	movzx ecx, BYTE PTR [rdx]
	mov BYTE PTR [r14], cl
	add rdx, 1
	add r14, 1
	sub rax, 1
	jne 20b
	mov r14, QWORD PTR [rbp+232]
	mov rax, QWORD PTR [rbp+240]
	xor ecx, ecx
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
21:
	mov QWORD PTR [r14], rcx
	add r14, 8
	sub rax, 1
	jne 21b
	mov r14, QWORD PTR [rbp+232]
	xor r12d, r12d
	mov r15, QWORD PTR [rbp+184]
	add r13, r13
	add r13, r13
	add r13, r13
	add r13, r13
	add r13, r13
	add r13, r13
	add r13, r13
	add r13, r13
	add r13, r13
	add r13, r13
22:
	mov eax, 0
	mov DWORD PTR [rbp+64], eax
	mov DWORD PTR [rbp+68], r12d
	mov rdi, rbp
	mov esi, 72
	mov rdx, r14
	mov ecx, 1024
	mov r8, rbx
	call QWORD PTR [rsp+432]
	add r14, 1024
	mov eax, 1
	mov DWORD PTR [rbp+64], eax
	mov DWORD PTR [rbp+68], r12d
	mov rdi, rbp
	mov esi, 72
	mov rdx, r14
	mov ecx, 1024
	mov r8, rbx
	call QWORD PTR [rsp+432]
	add r14, r13
	sub r14, 1024
	add r12, 1
	sub r15, 1
	jne 22b
	mov r12, r13
	shr r12, 10
	shr r13, 12
	xor eax, eax
	mov QWORD PTR [rbp], rax
	xor ebx, ebx
	xor r14d, r14d
23:
	xor r14d, r14d
24:
	xor ebx, ebx
25:
	xor eax, eax
	mov QWORD PTR [rbp+8], rax
	mov rcx, QWORD PTR [rbp]
	or rcx, r14
	cmp rcx, 0
	je 26f
	xor r15d, r15d
	jmp 27f
26:
	mov r15, 2
27:
	cmp r15, r13
	jb 28f
	jmp 29f
28:
210:
	mov rax, QWORD PTR [rbp+112]
	mov r10, rax
	xor r10, 1
	cmp r10, 1
	sbb r10, r10
	mov r8, rax
	xor r8, 2
	cmp r8, 1
	sbb r8, r8
	mov r9, QWORD PTR [rbp]
	cmp r9, 1
	sbb r9, r9
	cmp r14, 2
	sbb r11, r11
	and r8, r9
	and r8, r11
	or r10, r8
	and r10, 1
	cmp r10, 0
	je 211f
	mov rax, r15
	shr rax, 7
	add rax, 1
	cmp rax, QWORD PTR [rbp+8]
	je 213f
	mov QWORD PTR [rbp+8], rax
	mov rdi, QWORD PTR [rbp+248]
	add rdi, 5120
	pxor xmm0, xmm0
	xor eax, eax
214:
	movdqu XMMWORD PTR [rdi+rax*1], xmm0
	movdqu XMMWORD PTR [rdi+rax*1+16], xmm0
	movdqu XMMWORD PTR [rdi+rax*1+32], xmm0
	movdqu XMMWORD PTR [rdi+rax*1+48], xmm0
	add rax, 64
	cmp rax, 1024
	jne 214b
	mov rdi, QWORD PTR [rbp+248]
	add rdi, 7168
	pxor xmm0, xmm0
	xor eax, eax
215:
	movdqu XMMWORD PTR [rdi+rax*1], xmm0
	movdqu XMMWORD PTR [rdi+rax*1+16], xmm0
	movdqu XMMWORD PTR [rdi+rax*1+32], xmm0
	movdqu XMMWORD PTR [rdi+rax*1+48], xmm0
	add rax, 64
	cmp rax, 1024
	jne 215b
	mov rdi, QWORD PTR [rbp+248]
	add rdi, 5120
	mov rax, QWORD PTR [rbp]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], rbx
	mov QWORD PTR [rdi+16], r14
	mov rax, QWORD PTR [rbp+240]
	mov QWORD PTR [rdi+24], rax
	mov rax, QWORD PTR [rbp+72]
	mov QWORD PTR [rdi+32], rax
	mov rax, QWORD PTR [rbp+112]
	mov QWORD PTR [rdi+40], rax
	mov rax, QWORD PTR [rbp+8]
	mov QWORD PTR [rdi+48], rax
	mov rcx, QWORD PTR [rbp+248]
	mov rdi, rcx
	add rdi, 7168
	mov rsi, rcx
	add rsi, 5120
	mov rdx, rcx
	add rdx, 4096
	call QWORD PTR [rsp+424]
	mov rcx, QWORD PTR [rbp+248]
	mov rdi, rcx
	add rdi, 7168
	mov rsi, rcx
	add rsi, 4096
	mov rdx, rcx
	add rdx, 6144
	call QWORD PTR [rsp+424]
213:
	mov rcx, QWORD PTR [rbp+248]
	mov rax, r15
	and rax, 127
	mov rdi, QWORD PTR [rcx+rax*8+6144]
	jmp 212f
211:
	mov r8, QWORD PTR [rbp+232]
	mov rax, r14
	mul r13
	mov rcx, rax
	add rcx, r15
	cmp rcx, 0
	je 216f
	mov rdi, rcx
	jmp 217f
216:
	mov rdi, r12
217:
	sub rdi, 1
	mov rcx, rdi
	mov rax, rbx
	mul r12
	add rax, rcx
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, r8
	mov rdi, QWORD PTR [rax]
212:
	mov rsi, QWORD PTR [rbp+184]
	mov r11, rdi
	shr rdi, 32
	xor r8d, r8d
	xor r9d, r9d
	xor eax, eax
	cmp rax, 0
	mov rcx, rdi
	shr rcx, 32
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 31
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 30
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 29
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 28
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 27
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 26
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 25
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 24
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 23
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 22
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 21
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 20
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 19
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 18
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 17
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 16
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 15
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 14
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 13
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 12
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 11
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 10
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 9
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 8
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 7
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 6
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 5
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 4
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 3
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 2
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov rcx, rdi
	shr rcx, 1
	adc r8, r8
	mov r10, r8
	sub r8, rsi
	sbb rax, rax
	xor r10, r8
	and r10, rax
	xor r8, r10
	add rax, 1
	add r9, r9
	add r9, rax
	mov r9, QWORD PTR [rbp]
	mov rax, r9
	or rax, r14
	je 218f
	jmp 219f
218:
	mov r8, rbx
219:
	mov rdi, r8
	mov rsi, rbx
	cmp r9, 0
	je 220f
	mov rax, r14
	add rax, 1
	mul r13
	mov r10, rax
	cmp r14, 3
	je 222f
	jmp 223f
222:
	xor r10d, r10d
223:
	jmp 221f
220:
	xor r10d, r10d
221:
	cmp r9, 0
	je 224f
	mov rax, r12
	sub rax, r13
	mov rcx, rax
	mov rdx, rax
	add rdx, r15
	sub rdx, 1
	jmp 225f
224:
	mov rax, r13
	mul r14
	mov rcx, rax
	mov rdx, rax
	add rdx, r15
	sub rdx, 1
225:
	mov r8, r15
	sub r8, 1
	sbb r9, r9
	add rcx, r9
	mov rax, rdi
	xor rax, rsi
	sub rax, 1
	sbb rax, rax
	mov r8, rcx
	xor rdx, rcx
	and rdx, rax
	xor r8, rdx
	mov r9, rdi
	mov rdi, r11
	mov rsi, r8
	mov eax, edi
	mul rax
	shr rax, 32
	mul rsi
	shr rax, 32
	mov rcx, rsi
	sub rcx, 1
	sub rcx, rax
	mov rax, rcx
	mov rdi, rax
	add rdi, r10
	mov rsi, r12
	mov r10, rdi
	sub rdi, rsi
	sbb rax, rax
	xor r10, rdi
	and r10, rax
	xor rdi, r10
	mov r8, QWORD PTR [rbp+232]
	mov rsi, rdi
	mov rax, r14
	mul r13
	mov rcx, rax
	add rcx, r15
	cmp rcx, 0
	je 226f
	mov rdi, rcx
	jmp 227f
226:
	mov rdi, r12
227:
	sub rdi, 1
	mov rax, rbx
	mul r12
	add rax, rcx
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, r8
	mov r10, rax
	mov rcx, rdi
	mov rax, rbx
	mul r12
	add rax, rcx
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, r8
	mov r11, rax
	mov rcx, rsi
	mov rax, r9
	mul r12
	add rax, rcx
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, r8
	mov rsi, rax
	mov rdi, r11
	mov QWORD PTR [rbp+16], r10
	mov rcx, QWORD PTR [rbp+248]
	mov rdx, rcx
	add rdx, 4096
	call QWORD PTR [rsp+424]
	mov rdi, QWORD PTR [rbp+16]
	mov rsi, QWORD PTR [rbp+248]
	add rsi, 4096
	mov r9, QWORD PTR [rbp]
	cmp r9, 0
	je 228f
	xor eax, eax
230:
	movdqu xmm0, XMMWORD PTR [rsi+rax*1]
	movdqu xmm4, XMMWORD PTR [rdi+rax*1]
	pxor xmm0, xmm4
	movdqu XMMWORD PTR [rdi+rax*1], xmm0
	movdqu xmm1, XMMWORD PTR [rsi+rax*1+16]
	movdqu xmm5, XMMWORD PTR [rdi+rax*1+16]
	pxor xmm1, xmm5
	movdqu XMMWORD PTR [rdi+rax*1+16], xmm1
	movdqu xmm2, XMMWORD PTR [rsi+rax*1+32]
	movdqu xmm6, XMMWORD PTR [rdi+rax*1+32]
	pxor xmm2, xmm6
	movdqu XMMWORD PTR [rdi+rax*1+32], xmm2
	movdqu xmm3, XMMWORD PTR [rsi+rax*1+48]
	movdqu xmm7, XMMWORD PTR [rdi+rax*1+48]
	pxor xmm3, xmm7
	movdqu XMMWORD PTR [rdi+rax*1+48], xmm3
	add rax, 64
	cmp rax, 1024
	jne 230b
	jmp 229f
228:
	xor eax, eax
231:
	movdqu xmm0, XMMWORD PTR [rsi+rax*1]
	movdqu XMMWORD PTR [rdi+rax*1], xmm0
	movdqu xmm1, XMMWORD PTR [rsi+rax*1+16]
	movdqu XMMWORD PTR [rdi+rax*1+16], xmm1
	movdqu xmm2, XMMWORD PTR [rsi+rax*1+32]
	movdqu XMMWORD PTR [rdi+rax*1+32], xmm2
	movdqu xmm3, XMMWORD PTR [rsi+rax*1+48]
	movdqu XMMWORD PTR [rdi+rax*1+48], xmm3
	add rax, 64
	cmp rax, 1024
	jne 231b
229:
	add r15, 1
	cmp r15, r13
	jb 210b
29:
	add rbx, 1
	cmp rbx, QWORD PTR [rbp+184]
	jb 25b
	add r14, 1
	cmp r14, 4
	jb 24b
	mov rax, QWORD PTR [rbp]
	add rax, 1
	mov QWORD PTR [rbp], rax
	cmp rax, QWORD PTR [rbp+72]
	jb 23b
	mov rdi, QWORD PTR [rbp+232]
	xor ebx, ebx
	pxor xmm0, xmm0
	xor eax, eax
232:
	movdqu XMMWORD PTR [rdi+rax*1], xmm0
	movdqu XMMWORD PTR [rdi+rax*1+16], xmm0
	movdqu XMMWORD PTR [rdi+rax*1+32], xmm0
	movdqu XMMWORD PTR [rdi+rax*1+48], xmm0
	add rax, 64
	cmp rax, 1024
	jne 232b
233:
	mov r8, QWORD PTR [rbp+232]
	mov rax, rbx
	mov rcx, r12
	sub rcx, 1
	mul r12
	add rax, rcx
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, r8
	mov rsi, rax
	mov rdi, r8
	xor eax, eax
234:
	movdqu xmm0, XMMWORD PTR [rsi+rax*1]
	movdqu xmm4, XMMWORD PTR [rdi+rax*1]
	pxor xmm0, xmm4
	movdqu XMMWORD PTR [rdi+rax*1], xmm0
	movdqu xmm1, XMMWORD PTR [rsi+rax*1+16]
	movdqu xmm5, XMMWORD PTR [rdi+rax*1+16]
	pxor xmm1, xmm5
	movdqu XMMWORD PTR [rdi+rax*1+16], xmm1
	movdqu xmm2, XMMWORD PTR [rsi+rax*1+32]
	movdqu xmm6, XMMWORD PTR [rdi+rax*1+32]
	pxor xmm2, xmm6
	movdqu XMMWORD PTR [rdi+rax*1+32], xmm2
	movdqu xmm3, XMMWORD PTR [rsi+rax*1+48]
	movdqu xmm7, XMMWORD PTR [rdi+rax*1+48]
	pxor xmm3, xmm7
	movdqu XMMWORD PTR [rdi+rax*1+48], xmm3
	add rax, 64
	cmp rax, 1024
	jne 234b
	add rbx, 1
	cmp rbx, QWORD PTR [rbp+184]
	jb 233b
	mov rdi, QWORD PTR [rbp+232]
	mov rsi, 1024
	mov rdx, QWORD PTR [rbp+256]
	mov rcx, QWORD PTR [rbp+264]
	mov r8, QWORD PTR [rbp+248]
	call QWORD PTR [rsp+432]
	pop rax
	.cfi_def_cfa_offset 320
	pop rax
	.cfi_def_cfa_offset 312
	pop rax
	.cfi_def_cfa_offset 304
	pop rax
	.cfi_def_cfa_offset 296
	pop rax
	.cfi_def_cfa_offset 288
	pop rax
	.cfi_def_cfa_offset 280
	pop rax
	.cfi_def_cfa_offset 272
	pop rax
	.cfi_def_cfa_offset 264
	pop rax
	.cfi_def_cfa_offset 256
	pop rax
	.cfi_def_cfa_offset 248
	pop rax
	.cfi_def_cfa_offset 240
	pop rax
	.cfi_def_cfa_offset 232
	pop rax
	.cfi_def_cfa_offset 224
	pop rax
	.cfi_def_cfa_offset 216
	pop rax
	.cfi_def_cfa_offset 208
	pop rax
	.cfi_def_cfa_offset 200
	pop rax
	.cfi_def_cfa_offset 192
	pop rax
	.cfi_def_cfa_offset 184
	pop rax
	.cfi_def_cfa_offset 176
	pop rax
	.cfi_def_cfa_offset 168
	pop rax
	.cfi_def_cfa_offset 160
	pop rax
	.cfi_def_cfa_offset 152
	pop rax
	.cfi_def_cfa_offset 144
	pop rax
	.cfi_def_cfa_offset 136
	pop rax
	.cfi_def_cfa_offset 128
	pop rax
	.cfi_def_cfa_offset 120
	pop rax
	.cfi_def_cfa_offset 112
	pop rax
	.cfi_def_cfa_offset 104
	pop rax
	.cfi_def_cfa_offset 96
	pop rax
	.cfi_def_cfa_offset 88
	pop rax
	.cfi_def_cfa_offset 80
	pop rax
	.cfi_def_cfa_offset 72
	pop rax
	.cfi_def_cfa_offset 64
	pop rax
	.cfi_def_cfa_offset 56
	pop r15
	.cfi_def_cfa_offset 48
	pop r14
	.cfi_def_cfa_offset 40
	pop r13
	.cfi_def_cfa_offset 32
	pop r12
	.cfi_def_cfa_offset 24
	pop rbp
	.cfi_def_cfa_offset 16
	pop rbx
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
