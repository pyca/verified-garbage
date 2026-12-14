// The functions of `src/internal/vg_ffdh_generate_parameters_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_generate_parameters_shared:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov r8d, r8d
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rax+32], r12
	mov r12, rax
	mov QWORD PTR [r12+40], rdi
	mov QWORD PTR [r12+48], rsi
	mov QWORD PTR [r12+56], rdx
	mov QWORD PTR [r12+64], rcx
	mov QWORD PTR [r12+72], r8
	mov QWORD PTR [r12+80], r9
	mov r10, QWORD PTR [rsp+8]
	mov r11, QWORD PTR [rsp+16]
	mov rax, QWORD PTR [rsp+24]
	mov QWORD PTR [r12+88], r10
	mov QWORD PTR [r12+104], r11
	mov QWORD PTR [r12+120], rax
	xor eax, eax
	mov QWORD PTR [r12+96], rax
20:
	mov rax, QWORD PTR [r12]
	test rax, rax
	je 21f
	sub rsp, 32
	.cfi_def_cfa_offset 40
	mov rdi, QWORD PTR [r12+40]
	mov rsi, QWORD PTR [r12+48]
	mov rdx, QWORD PTR [r12+56]
	mov rcx, QWORD PTR [r12+64]
	mov r8, QWORD PTR [r12+72]
	mov r9, QWORD PTR [r12+80]
	mov rax, QWORD PTR [r12+88]
	mov r10, QWORD PTR [r12+104]
	mov r11, QWORD PTR [r12+120]
	mov QWORD PTR [rsp+8], rax
	mov QWORD PTR [rsp+16], r10
	mov QWORD PTR [rsp+24], r11
	mov rax, QWORD PTR [rsp+16]
	mov r10, QWORD PTR [rsp+8]
	mov QWORD PTR [rax], rbx
	mov QWORD PTR [rax+8], rbp
	mov QWORD PTR [rax+16], r12
	mov QWORD PTR [rax+24], r13
	mov QWORD PTR [rax+32], r14
	mov QWORD PTR [rax+40], r15
	mov r8d, r8d
	mov QWORD PTR [rax+48], rdi
	mov QWORD PTR [rax+56], rsi
	mov QWORD PTR [rax+64], rdx
	mov QWORD PTR [rax+72], rcx
	mov QWORD PTR [rax+80], r8
	mov QWORD PTR [rax+88], r9
	mov QWORD PTR [rax+96], r9
	mov QWORD PTR [rax+104], r10
	xor r10d, r10d
	mov QWORD PTR [rax+112], r10
	mov QWORD PTR [rax+152], r10
	mov rdi, rax
	mov rax, QWORD PTR [rdi+104]
	cmp rax, QWORD PTR [rdi+56]
	jb 23f
	mov rbp, rdi
	mov rax, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	mov rcx, QWORD PTR [rdi+56]
	mov rdx, QWORD PTR [rdi+72]
	mov rdi, rax
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
24:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 24b
	movzx eax, BYTE PTR [r11-1]
	or rax, 1
	mov BYTE PTR [r11-1], al
	mov rdi, rbp
	mov rcx, QWORD PTR [rdi+56]
	mov rax, QWORD PTR [rdi+96]
	add rax, rcx
	mov QWORD PTR [rdi+96], rax
	mov rax, QWORD PTR [rdi+104]
	sub rax, rcx
	mov QWORD PTR [rdi+104], rax
	mov QWORD PTR [rdi+112], rcx
	mov rdx, QWORD PTR [rdi+80]
	cmp rdx, 2
	je 25f
	mov r10, QWORD PTR [rdi+48]
	mov rcx, QWORD PTR [rdi+56]
	xor esi, esi
27:
	movzx eax, BYTE PTR [r10]
	add rsi, rax
	add r10, 1
	sub rcx, 1
	jne 27b
	mov rdx, rsi
	shl rdx, 32
	shr rdx, 32
	shr rsi, 32
	add rsi, rdx
	mov rdx, rsi
	shl rdx, 48
	shr rdx, 48
	shr rsi, 16
	add rsi, rdx
	mov rdx, rsi
	shl rdx, 56
	shr rdx, 56
	shr rsi, 8
	add rsi, rdx
	mov rdx, rsi
	shl rdx, 56
	shr rdx, 56
	shr rsi, 8
	add rsi, rdx
	mov rdx, rsi
	sub rdx, 255
	cmovae rsi, rdx
	xor eax, eax
	mov ecx, 1
	cmp rsi, 2
	cmove rax, rcx
	cmp rsi, 8
	cmove rax, rcx
	cmp rsi, 23
	cmove rax, rcx
	cmp rsi, 32
	cmove rax, rcx
	cmp rsi, 38
	cmove rax, rcx
	cmp rsi, 47
	cmove rax, rcx
	cmp rsi, 53
	cmove rax, rcx
	cmp rsi, 62
	cmove rax, rcx
	cmp rsi, 77
	cmove rax, rcx
	cmp rsi, 83
	cmove rax, rcx
	cmp rsi, 92
	cmove rax, rcx
	cmp rsi, 98
	cmove rax, rcx
	cmp rsi, 107
	cmove rax, rcx
	cmp rsi, 113
	cmove rax, rcx
	cmp rsi, 122
	cmove rax, rcx
	cmp rsi, 128
	cmove rax, rcx
	cmp rsi, 143
	cmove rax, rcx
	cmp rsi, 152
	cmove rax, rcx
	cmp rsi, 158
	cmove rax, rcx
	cmp rsi, 167
	cmove rax, rcx
	cmp rsi, 173
	cmove rax, rcx
	cmp rsi, 182
	cmove rax, rcx
	cmp rsi, 197
	cmove rax, rcx
	cmp rsi, 203
	cmove rax, rcx
	cmp rsi, 212
	cmove rax, rcx
	cmp rsi, 218
	cmove rax, rcx
	cmp rsi, 227
	cmove rax, rcx
	cmp rsi, 233
	cmove rax, rcx
	cmp rsi, 242
	cmove rax, rcx
	cmp rsi, 248
	cmove rax, rcx
	movzx edx, BYTE PTR [r10-1]
	and rdx, 3
	xor ecx, ecx
	cmp rdx, 3
	cmovne rax, rcx
	cmp rax, 1
	jmp 26f
25:
	mov r10, QWORD PTR [rdi+48]
	mov rcx, QWORD PTR [rdi+56]
	xor esi, esi
28:
	movzx eax, BYTE PTR [r10]
	add rsi, rax
	add r10, 1
	sub rcx, 1
	jne 28b
	mov rdx, rsi
	shl rdx, 32
	shr rdx, 32
	shr rsi, 32
	add rsi, rdx
	mov rdx, rsi
	shl rdx, 48
	shr rdx, 48
	shr rsi, 16
	add rsi, rdx
	mov rdx, rsi
	shl rdx, 56
	shr rdx, 56
	shr rsi, 8
	add rsi, rdx
	mov rdx, rsi
	shl rdx, 56
	shr rdx, 56
	shr rsi, 8
	add rsi, rdx
	mov rdx, rsi
	sub rdx, 255
	cmovae rsi, rdx
	xor eax, eax
	mov ecx, 1
	cmp rsi, 2
	cmove rax, rcx
	cmp rsi, 8
	cmove rax, rcx
	cmp rsi, 14
	cmove rax, rcx
	cmp rsi, 23
	cmove rax, rcx
	cmp rsi, 29
	cmove rax, rcx
	cmp rsi, 32
	cmove rax, rcx
	cmp rsi, 38
	cmove rax, rcx
	cmp rsi, 44
	cmove rax, rcx
	cmp rsi, 47
	cmove rax, rcx
	cmp rsi, 53
	cmove rax, rcx
	cmp rsi, 59
	cmove rax, rcx
	cmp rsi, 62
	cmove rax, rcx
	cmp rsi, 74
	cmove rax, rcx
	cmp rsi, 77
	cmove rax, rcx
	cmp rsi, 83
	cmove rax, rcx
	cmp rsi, 89
	cmove rax, rcx
	cmp rsi, 92
	cmove rax, rcx
	cmp rsi, 98
	cmove rax, rcx
	cmp rsi, 104
	cmove rax, rcx
	cmp rsi, 107
	cmove rax, rcx
	cmp rsi, 113
	cmove rax, rcx
	cmp rsi, 122
	cmove rax, rcx
	cmp rsi, 128
	cmove rax, rcx
	cmp rsi, 134
	cmove rax, rcx
	cmp rsi, 143
	cmove rax, rcx
	cmp rsi, 149
	cmove rax, rcx
	cmp rsi, 152
	cmove rax, rcx
	cmp rsi, 158
	cmove rax, rcx
	cmp rsi, 164
	cmove rax, rcx
	cmp rsi, 167
	cmove rax, rcx
	cmp rsi, 173
	cmove rax, rcx
	cmp rsi, 179
	cmove rax, rcx
	cmp rsi, 182
	cmove rax, rcx
	cmp rsi, 194
	cmove rax, rcx
	cmp rsi, 197
	cmove rax, rcx
	cmp rsi, 203
	cmove rax, rcx
	cmp rsi, 209
	cmove rax, rcx
	cmp rsi, 212
	cmove rax, rcx
	cmp rsi, 218
	cmove rax, rcx
	cmp rsi, 224
	cmove rax, rcx
	cmp rsi, 227
	cmove rax, rcx
	cmp rsi, 233
	cmove rax, rcx
	cmp rsi, 242
	cmove rax, rcx
	cmp rsi, 248
	cmove rax, rcx
	cmp rsi, 254
	cmove rax, rcx
	movzx edx, BYTE PTR [r10-1]
	and rdx, 7
	xor ecx, ecx
	cmp rdx, 3
	cmovne rax, rcx
	cmp rax, 1
26:
	je 29f
	mov eax, 2
	mov QWORD PTR [rdi+152], rax
	jmp 210f
29:
	mov rdx, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+120], rdx
	mov rcx, rdx
	add rcx, 7
	shr rcx, 3
	mov QWORD PTR [rdi+128], rcx
	mov eax, 64
	mov ecx, 128
	cmp rdx, 2049
	cmovae rax, rcx
	mov QWORD PTR [rdi+136], rax
	mov rax, rdi
	add rax, 256
	mov QWORD PTR [rdi+160], rax
	mov r12, QWORD PTR [rdi+128]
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
	mov rdi, QWORD PTR [rdi+160]
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+48]
	mov rcx, QWORD PTR [rax+56]
	mov rbx, QWORD PTR [rdi+64]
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
	mov rax, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rax+80]
	cmp rdx, 2
	je 216f
	mov r12, QWORD PTR [rdi+48]
	mov r8, QWORD PTR [rdi+64]
	xor esi, esi
	xor r14d, r14d
218:
	mov rax, r12
	sub rax, 1
	sub rax, r14
	add rsi, QWORD PTR [r8+rax*8]
	adc rsi, 0
	add r14, 1
	cmp r14, r12
	jne 218b
	mov rdx, rsi
	shl rdx, 32
	shr rdx, 32
	shr rsi, 32
	add rsi, rdx
	mov rdx, rsi
	shl rdx, 48
	shr rdx, 48
	shr rsi, 16
	add rsi, rdx
	mov rdx, rsi
	shl rdx, 56
	shr rdx, 56
	shr rsi, 8
	add rsi, rdx
	mov rdx, rsi
	shl rdx, 56
	shr rdx, 56
	shr rsi, 8
	add rsi, rdx
	mov rdx, rsi
	sub rdx, 255
	cmovae rsi, rdx
	xor eax, eax
	mov ecx, 1
	cmp rsi, 2
	cmove rax, rcx
	cmp rsi, 8
	cmove rax, rcx
	cmp rsi, 23
	cmove rax, rcx
	cmp rsi, 32
	cmove rax, rcx
	cmp rsi, 38
	cmove rax, rcx
	cmp rsi, 47
	cmove rax, rcx
	cmp rsi, 53
	cmove rax, rcx
	cmp rsi, 62
	cmove rax, rcx
	cmp rsi, 77
	cmove rax, rcx
	cmp rsi, 83
	cmove rax, rcx
	cmp rsi, 92
	cmove rax, rcx
	cmp rsi, 98
	cmove rax, rcx
	cmp rsi, 107
	cmove rax, rcx
	cmp rsi, 113
	cmove rax, rcx
	cmp rsi, 122
	cmove rax, rcx
	cmp rsi, 128
	cmove rax, rcx
	cmp rsi, 143
	cmove rax, rcx
	cmp rsi, 152
	cmove rax, rcx
	cmp rsi, 158
	cmove rax, rcx
	cmp rsi, 167
	cmove rax, rcx
	cmp rsi, 173
	cmove rax, rcx
	cmp rsi, 182
	cmove rax, rcx
	cmp rsi, 197
	cmove rax, rcx
	cmp rsi, 203
	cmove rax, rcx
	cmp rsi, 212
	cmove rax, rcx
	cmp rsi, 218
	cmove rax, rcx
	cmp rsi, 227
	cmove rax, rcx
	cmp rsi, 233
	cmove rax, rcx
	cmp rsi, 242
	cmove rax, rcx
	cmp rsi, 248
	cmove rax, rcx
	mov rdx, QWORD PTR [r8]
	and rdx, 3
	xor ecx, ecx
	cmp rdx, 3
	cmovne rax, rcx
	cmp rax, 1
	jmp 217f
216:
	mov r12, QWORD PTR [rdi+48]
	mov r8, QWORD PTR [rdi+64]
	xor esi, esi
	xor r14d, r14d
219:
	mov rax, r12
	sub rax, 1
	sub rax, r14
	add rsi, QWORD PTR [r8+rax*8]
	adc rsi, 0
	add r14, 1
	cmp r14, r12
	jne 219b
	mov rdx, rsi
	shl rdx, 32
	shr rdx, 32
	shr rsi, 32
	add rsi, rdx
	mov rdx, rsi
	shl rdx, 48
	shr rdx, 48
	shr rsi, 16
	add rsi, rdx
	mov rdx, rsi
	shl rdx, 56
	shr rdx, 56
	shr rsi, 8
	add rsi, rdx
	mov rdx, rsi
	shl rdx, 56
	shr rdx, 56
	shr rsi, 8
	add rsi, rdx
	mov rdx, rsi
	sub rdx, 255
	cmovae rsi, rdx
	xor eax, eax
	mov ecx, 1
	cmp rsi, 2
	cmove rax, rcx
	cmp rsi, 8
	cmove rax, rcx
	cmp rsi, 14
	cmove rax, rcx
	cmp rsi, 23
	cmove rax, rcx
	cmp rsi, 29
	cmove rax, rcx
	cmp rsi, 32
	cmove rax, rcx
	cmp rsi, 38
	cmove rax, rcx
	cmp rsi, 44
	cmove rax, rcx
	cmp rsi, 47
	cmove rax, rcx
	cmp rsi, 53
	cmove rax, rcx
	cmp rsi, 59
	cmove rax, rcx
	cmp rsi, 62
	cmove rax, rcx
	cmp rsi, 74
	cmove rax, rcx
	cmp rsi, 77
	cmove rax, rcx
	cmp rsi, 83
	cmove rax, rcx
	cmp rsi, 89
	cmove rax, rcx
	cmp rsi, 92
	cmove rax, rcx
	cmp rsi, 98
	cmove rax, rcx
	cmp rsi, 104
	cmove rax, rcx
	cmp rsi, 107
	cmove rax, rcx
	cmp rsi, 113
	cmove rax, rcx
	cmp rsi, 122
	cmove rax, rcx
	cmp rsi, 128
	cmove rax, rcx
	cmp rsi, 134
	cmove rax, rcx
	cmp rsi, 143
	cmove rax, rcx
	cmp rsi, 149
	cmove rax, rcx
	cmp rsi, 152
	cmove rax, rcx
	cmp rsi, 158
	cmove rax, rcx
	cmp rsi, 164
	cmove rax, rcx
	cmp rsi, 167
	cmove rax, rcx
	cmp rsi, 173
	cmove rax, rcx
	cmp rsi, 179
	cmove rax, rcx
	cmp rsi, 182
	cmove rax, rcx
	cmp rsi, 194
	cmove rax, rcx
	cmp rsi, 197
	cmove rax, rcx
	cmp rsi, 203
	cmove rax, rcx
	cmp rsi, 209
	cmove rax, rcx
	cmp rsi, 212
	cmove rax, rcx
	cmp rsi, 218
	cmove rax, rcx
	cmp rsi, 224
	cmove rax, rcx
	cmp rsi, 227
	cmove rax, rcx
	cmp rsi, 233
	cmove rax, rcx
	cmp rsi, 242
	cmove rax, rcx
	cmp rsi, 248
	cmove rax, rcx
	cmp rsi, 254
	cmove rax, rcx
	mov rdx, QWORD PTR [r8]
	and rdx, 7
	xor ecx, ecx
	cmp rdx, 3
	cmovne rax, rcx
	cmp rax, 1
217:
	je 220f
	mov rdi, QWORD PTR [rdi+128]
	mov eax, 2
	mov QWORD PTR [rdi+152], rax
	jmp 221f
220:
	call {vg_ffdh_early_check}
	je 222f
	mov rdi, QWORD PTR [rdi+128]
	mov eax, 2
	mov QWORD PTR [rdi+152], rax
	jmp 223f
222:
	mov rdi, QWORD PTR [rdi+128]
	mov rbp, rdi
	mov rax, QWORD PTR [rdi+48]
	mov rcx, QWORD PTR [rdi+56]
	mov rdi, rax
	mov r10, rdi
	xor r8d, r8d
224:
	movzx eax, BYTE PTR [r10]
	mov rdx, rax
	shr rax, 1
	or rax, r8
	mov BYTE PTR [r10], al
	and rdx, 1
	shl rdx, 7
	mov r8, rdx
	add r10, 1
	sub rcx, 1
	jne 224b
	mov rdi, rbp
	mov rdx, QWORD PTR [rdi+72]
	sub rdx, 1
	mov QWORD PTR [rdi+120], rdx
	mov rcx, rdx
	add rcx, 7
	shr rcx, 3
	mov QWORD PTR [rdi+128], rcx
	mov eax, 64
	mov ecx, 128
	cmp rdx, 2049
	cmovae rax, rcx
	mov QWORD PTR [rdi+136], rax
	mov rax, rdi
	add rax, 256
	mov QWORD PTR [rdi+160], rax
	mov r12, QWORD PTR [rdi+128]
	add r12, 7
	shr r12, 3
	cmp r12, 2
	jb 225f
	jmp 226f
225:
	mov r12d, 2
226:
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
	mov rdi, QWORD PTR [rdi+160]
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+48]
	mov rcx, QWORD PTR [rax+56]
	mov rbx, QWORD PTR [rdi+64]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
227:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 228f
	jmp 229f
228:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
229:
	test rdx, rdx
	jne 227b
	call {vg_ffdh_prime_check}
	je 230f
	mov rdi, QWORD PTR [rdi+128]
	mov eax, 2
	mov QWORD PTR [rdi+152], rax
	jmp 231f
230:
	mov rdi, QWORD PTR [rdi+128]
	mov rbp, rdi
	mov rax, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	mov rcx, QWORD PTR [rdi+56]
	mov rdx, QWORD PTR [rdi+72]
	mov rdi, rax
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
232:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 232b
	movzx eax, BYTE PTR [r11-1]
	or rax, 1
	mov BYTE PTR [r11-1], al
	mov rdi, rbp
	mov rdx, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+120], rdx
	mov rcx, rdx
	add rcx, 7
	shr rcx, 3
	mov QWORD PTR [rdi+128], rcx
	mov eax, 64
	mov ecx, 128
	cmp rdx, 2049
	cmovae rax, rcx
	mov QWORD PTR [rdi+136], rax
	mov rax, rdi
	add rax, 256
	mov QWORD PTR [rdi+160], rax
	mov r12, QWORD PTR [rdi+128]
	add r12, 7
	shr r12, 3
	cmp r12, 2
	jb 233f
	jmp 234f
233:
	mov r12d, 2
234:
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
	mov rdi, QWORD PTR [rdi+160]
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+48]
	mov rcx, QWORD PTR [rax+56]
	mov rbx, QWORD PTR [rdi+64]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
235:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 236f
	jmp 237f
236:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
237:
	test rdx, rdx
	jne 235b
	call {vg_ffdh_prime_check}
	je 238f
	mov rdi, QWORD PTR [rdi+128]
	mov eax, 2
	mov QWORD PTR [rdi+152], rax
	jmp 239f
238:
	mov rdi, QWORD PTR [rdi+128]
	mov rbp, rdi
	mov rax, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	mov rcx, QWORD PTR [rdi+56]
	mov rdx, QWORD PTR [rdi+72]
	mov rdi, rax
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
240:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 240b
	movzx eax, BYTE PTR [r11-1]
	or rax, 1
	mov BYTE PTR [r11-1], al
	mov rdi, rbp
	mov rdx, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+120], rdx
	mov rcx, rdx
	add rcx, 7
	shr rcx, 3
	mov QWORD PTR [rdi+128], rcx
	mov eax, 64
	mov ecx, 128
	cmp rdx, 2049
	cmovae rax, rcx
	mov eax, 1
	mov QWORD PTR [rdi+136], rax
	mov rax, rdi
	add rax, 256
	mov QWORD PTR [rdi+160], rax
	mov r12, QWORD PTR [rdi+128]
	add r12, 7
	shr r12, 3
	cmp r12, 2
	jb 241f
	jmp 242f
241:
	mov r12d, 2
242:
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
	mov rdi, QWORD PTR [rdi+160]
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+48]
	mov rcx, QWORD PTR [rax+56]
	mov rbx, QWORD PTR [rdi+64]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
243:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 244f
	jmp 245f
244:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
245:
	test rdx, rdx
	jne 243b
	call QWORD PTR [rsp+80]
	mov rax, QWORD PTR [rdi+128]
	xor ecx, ecx
	mov QWORD PTR [rax+144], rcx
246:
247:
	mov rax, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rax+104]
	cmp rcx, QWORD PTR [rax+128]
	jb 248f
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+96]
	mov rcx, QWORD PTR [rax+128]
	mov rdx, QWORD PTR [rax+120]
	mov r8, rsi
	add r8, rcx
	mov QWORD PTR [rax+96], r8
	mov r8, QWORD PTR [rax+104]
	sub r8, rcx
	mov QWORD PTR [rax+104], r8
	mov r8, QWORD PTR [rax+112]
	add r8, rcx
	mov QWORD PTR [rax+112], r8
	mov rbp, rdi
	mov rdi, QWORD PTR [rax+48]
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	or r8, r9
	xor r9d, r9d
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
250:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 250b
	mov rdi, rbp
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+48]
	mov rcx, QWORD PTR [rax+128]
	mov rbx, QWORD PTR [rdi+104]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
251:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 252f
	jmp 253f
252:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
253:
	test rdx, rdx
	jne 251b
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+120]
	mov r10, QWORD PTR [rdi+104]
	xor ebp, ebp
	xor r14d, r14d
254:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 254b
	mov rax, rbp
	and rax, 1
	mov QWORD PTR [rdi+240], rax
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+104]
	mov rbx, QWORD PTR [rdi+88]
	xor r14d, r14d
255:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 255b
	mov rbx, QWORD PTR [rdi+88]
	mov rax, QWORD PTR [rbx]
	or rax, 1
	mov QWORD PTR [rbx], rax
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+88]
	mov r10, QWORD PTR [rdi+64]
	xor ebp, ebp
	xor r14d, r14d
256:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 256b
	mov rax, rbp
	and rax, 1
	and rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+240], rax
	test rax, rax
	mov rax, QWORD PTR [rdi+128]
	mov edx, 1
	mov QWORD PTR [rax+152], rdx
	jmp 249f
248:
	mov rax, QWORD PTR [rdi+128]
	xor edx, edx
	mov QWORD PTR [rax+152], rdx
	cmp rdx, 1
249:
	je 247b
	mov rax, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rax+152]
	test rcx, rcx
	je 257f
	mov edx, 5
	mov ecx, 5
	mov r8d, 4
	call QWORD PTR [rsp+72]
	mov rax, QWORD PTR [rdi+48]
	mov rcx, 208
	imul rcx, rax
	add rcx, 656
	add rcx, rdi
	mov QWORD PTR [rcx], rbx
	mov rbx, rdi
	mov rsi, rax
	mov rdx, 28
	imul rsi, rdx
	add rsi, 88
	call QWORD PTR [rsp+88]
	mov rdi, rbx
	mov eax, eax
	xor ecx, ecx
	sub rcx, rax
	mov QWORD PTR [rdi+176], rcx
	mov rax, QWORD PTR [rdi+48]
	mov rcx, 208
	imul rcx, rax
	add rcx, 656
	add rcx, rdi
	mov rbx, QWORD PTR [rcx]
	mov rax, QWORD PTR [rdi+176]
	test rax, rax
	je 258f
	mov r9, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [r9+144]
	add rcx, 1
	mov QWORD PTR [r9+144], rcx
	cmp rcx, QWORD PTR [r9+136]
	mov eax, 4
	mov edx, 1
	cmovae rax, rdx
	mov QWORD PTR [r9+152], rax
	jmp 259f
258:
	mov rax, QWORD PTR [rdi+128]
	mov edx, 2
	mov QWORD PTR [rax+152], rdx
259:
257:
	mov rax, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rax+152]
	cmp rcx, 4
	je 246b
	mov rdi, QWORD PTR [rdi+128]
	mov rax, QWORD PTR [rdi+152]
	cmp rax, 1
	je 260f
	jmp 261f
260:
	mov rbp, rdi
	mov rax, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	mov rcx, QWORD PTR [rdi+56]
	mov rdx, QWORD PTR [rdi+72]
	mov rdi, rax
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
262:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 262b
	movzx eax, BYTE PTR [r11-1]
	or rax, 1
	mov BYTE PTR [r11-1], al
	mov rdi, rbp
	mov rbp, rdi
	mov rax, QWORD PTR [rdi+48]
	mov rcx, QWORD PTR [rdi+56]
	mov rdi, rax
	mov r10, rdi
	xor r8d, r8d
263:
	movzx eax, BYTE PTR [r10]
	mov rdx, rax
	shr rax, 1
	or rax, r8
	mov BYTE PTR [r10], al
	and rdx, 1
	shl rdx, 7
	mov r8, rdx
	add r10, 1
	sub rcx, 1
	jne 263b
	mov rdi, rbp
	mov rdx, QWORD PTR [rdi+72]
	sub rdx, 1
	mov QWORD PTR [rdi+120], rdx
	mov rcx, rdx
	add rcx, 7
	shr rcx, 3
	mov QWORD PTR [rdi+128], rcx
	mov eax, 64
	mov ecx, 128
	cmp rdx, 2049
	cmovae rax, rcx
	mov QWORD PTR [rdi+136], rax
	mov rax, rdi
	add rax, 256
	mov QWORD PTR [rdi+160], rax
	mov r12, QWORD PTR [rdi+128]
	add r12, 7
	shr r12, 3
	cmp r12, 2
	jb 264f
	jmp 265f
264:
	mov r12d, 2
265:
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
	mov rdi, QWORD PTR [rdi+160]
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+48]
	mov rcx, QWORD PTR [rax+56]
	mov rbx, QWORD PTR [rdi+64]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
266:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 267f
	jmp 268f
267:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
268:
	test rdx, rdx
	jne 266b
	call QWORD PTR [rsp+80]
	mov rax, QWORD PTR [rdi+128]
	xor ecx, ecx
	mov QWORD PTR [rax+144], rcx
269:
270:
	mov rax, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rax+104]
	cmp rcx, QWORD PTR [rax+128]
	jb 271f
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+96]
	mov rcx, QWORD PTR [rax+128]
	mov rdx, QWORD PTR [rax+120]
	mov r8, rsi
	add r8, rcx
	mov QWORD PTR [rax+96], r8
	mov r8, QWORD PTR [rax+104]
	sub r8, rcx
	mov QWORD PTR [rax+104], r8
	mov r8, QWORD PTR [rax+112]
	add r8, rcx
	mov QWORD PTR [rax+112], r8
	mov rbp, rdi
	mov rdi, QWORD PTR [rax+48]
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	or r8, r9
	xor r9d, r9d
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
273:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 273b
	mov rdi, rbp
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+48]
	mov rcx, QWORD PTR [rax+128]
	mov rbx, QWORD PTR [rdi+104]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
274:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 275f
	jmp 276f
275:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
276:
	test rdx, rdx
	jne 274b
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+120]
	mov r10, QWORD PTR [rdi+104]
	xor ebp, ebp
	xor r14d, r14d
277:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 277b
	mov rax, rbp
	and rax, 1
	mov QWORD PTR [rdi+240], rax
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+104]
	mov rbx, QWORD PTR [rdi+88]
	xor r14d, r14d
278:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 278b
	mov rbx, QWORD PTR [rdi+88]
	mov rax, QWORD PTR [rbx]
	or rax, 1
	mov QWORD PTR [rbx], rax
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+88]
	mov r10, QWORD PTR [rdi+64]
	xor ebp, ebp
	xor r14d, r14d
279:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 279b
	mov rax, rbp
	and rax, 1
	and rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+240], rax
	test rax, rax
	mov rax, QWORD PTR [rdi+128]
	mov edx, 1
	mov QWORD PTR [rax+152], rdx
	jmp 272f
271:
	mov rax, QWORD PTR [rdi+128]
	xor edx, edx
	mov QWORD PTR [rax+152], rdx
	cmp rdx, 1
272:
	je 270b
	mov rax, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rax+152]
	test rcx, rcx
	je 280f
	mov edx, 5
	mov ecx, 5
	mov r8d, 4
	call QWORD PTR [rsp+72]
	mov rax, QWORD PTR [rdi+48]
	mov rcx, 208
	imul rcx, rax
	add rcx, 656
	add rcx, rdi
	mov QWORD PTR [rcx], rbx
	mov rbx, rdi
	mov rsi, rax
	mov rdx, 28
	imul rsi, rdx
	add rsi, 88
	call QWORD PTR [rsp+88]
	mov rdi, rbx
	mov eax, eax
	xor ecx, ecx
	sub rcx, rax
	mov QWORD PTR [rdi+176], rcx
	mov rax, QWORD PTR [rdi+48]
	mov rcx, 208
	imul rcx, rax
	add rcx, 656
	add rcx, rdi
	mov rbx, QWORD PTR [rcx]
	mov rax, QWORD PTR [rdi+176]
	test rax, rax
	je 281f
	mov r9, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [r9+144]
	add rcx, 1
	mov QWORD PTR [r9+144], rcx
	cmp rcx, QWORD PTR [r9+136]
	mov eax, 4
	mov edx, 1
	cmovae rax, rdx
	mov QWORD PTR [r9+152], rax
	jmp 282f
281:
	mov rax, QWORD PTR [rdi+128]
	mov edx, 2
	mov QWORD PTR [rax+152], rdx
282:
280:
	mov rax, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rax+152]
	cmp rcx, 4
	je 269b
	mov rdi, QWORD PTR [rdi+128]
	mov rax, QWORD PTR [rdi+152]
	cmp rax, 1
	je 283f
	jmp 284f
283:
	mov rbp, rdi
	mov rax, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	mov rcx, QWORD PTR [rdi+56]
	mov rdx, QWORD PTR [rdi+72]
	mov rdi, rax
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
285:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 285b
	movzx eax, BYTE PTR [r11-1]
	or rax, 1
	mov BYTE PTR [r11-1], al
	mov rdi, rbp
	mov rdx, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+120], rdx
	mov rcx, rdx
	add rcx, 7
	shr rcx, 3
	mov QWORD PTR [rdi+128], rcx
	mov eax, 64
	mov ecx, 128
	cmp rdx, 2049
	cmovae rax, rcx
	sub rax, 1
	mov QWORD PTR [rdi+136], rax
	mov rax, rdi
	add rax, 256
	mov QWORD PTR [rdi+160], rax
	mov r12, QWORD PTR [rdi+128]
	add r12, 7
	shr r12, 3
	cmp r12, 2
	jb 286f
	jmp 287f
286:
	mov r12d, 2
287:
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
	mov rdi, QWORD PTR [rdi+160]
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+48]
	mov rcx, QWORD PTR [rax+56]
	mov rbx, QWORD PTR [rdi+64]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
288:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 289f
	jmp 290f
289:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
290:
	test rdx, rdx
	jne 288b
	call QWORD PTR [rsp+80]
	mov rax, QWORD PTR [rdi+128]
	xor ecx, ecx
	mov QWORD PTR [rax+144], rcx
291:
292:
	mov rax, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rax+104]
	cmp rcx, QWORD PTR [rax+128]
	jb 293f
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+96]
	mov rcx, QWORD PTR [rax+128]
	mov rdx, QWORD PTR [rax+120]
	mov r8, rsi
	add r8, rcx
	mov QWORD PTR [rax+96], r8
	mov r8, QWORD PTR [rax+104]
	sub r8, rcx
	mov QWORD PTR [rax+104], r8
	mov r8, QWORD PTR [rax+112]
	add r8, rcx
	mov QWORD PTR [rax+112], r8
	mov rbp, rdi
	mov rdi, QWORD PTR [rax+48]
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	or r8, r9
	xor r9d, r9d
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
295:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 295b
	mov rdi, rbp
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+48]
	mov rcx, QWORD PTR [rax+128]
	mov rbx, QWORD PTR [rdi+104]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
296:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 297f
	jmp 298f
297:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
298:
	test rdx, rdx
	jne 296b
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+120]
	mov r10, QWORD PTR [rdi+104]
	xor ebp, ebp
	xor r14d, r14d
299:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 299b
	mov rax, rbp
	and rax, 1
	mov QWORD PTR [rdi+240], rax
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+104]
	mov rbx, QWORD PTR [rdi+88]
	xor r14d, r14d
2100:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2100b
	mov rbx, QWORD PTR [rdi+88]
	mov rax, QWORD PTR [rbx]
	or rax, 1
	mov QWORD PTR [rbx], rax
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+88]
	mov r10, QWORD PTR [rdi+64]
	xor ebp, ebp
	xor r14d, r14d
2101:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 2101b
	mov rax, rbp
	and rax, 1
	and rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+240], rax
	test rax, rax
	mov rax, QWORD PTR [rdi+128]
	mov edx, 1
	mov QWORD PTR [rax+152], rdx
	jmp 294f
293:
	mov rax, QWORD PTR [rdi+128]
	xor edx, edx
	mov QWORD PTR [rax+152], rdx
	cmp rdx, 1
294:
	je 292b
	mov rax, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rax+152]
	test rcx, rcx
	je 2102f
	mov edx, 5
	mov ecx, 5
	mov r8d, 4
	call QWORD PTR [rsp+72]
	mov rax, QWORD PTR [rdi+48]
	mov rcx, 208
	imul rcx, rax
	add rcx, 656
	add rcx, rdi
	mov QWORD PTR [rcx], rbx
	mov rbx, rdi
	mov rsi, rax
	mov rdx, 28
	imul rsi, rdx
	add rsi, 88
	call QWORD PTR [rsp+88]
	mov rdi, rbx
	mov eax, eax
	xor ecx, ecx
	sub rcx, rax
	mov QWORD PTR [rdi+176], rcx
	mov rax, QWORD PTR [rdi+48]
	mov rcx, 208
	imul rcx, rax
	add rcx, 656
	add rcx, rdi
	mov rbx, QWORD PTR [rcx]
	mov rax, QWORD PTR [rdi+176]
	test rax, rax
	je 2103f
	mov r9, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [r9+144]
	add rcx, 1
	mov QWORD PTR [r9+144], rcx
	cmp rcx, QWORD PTR [r9+136]
	mov eax, 4
	mov edx, 1
	cmovae rax, rdx
	mov QWORD PTR [r9+152], rax
	jmp 2104f
2103:
	mov rax, QWORD PTR [rdi+128]
	mov edx, 2
	mov QWORD PTR [rax+152], rdx
2104:
2102:
	mov rax, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rax+152]
	cmp rcx, 4
	je 291b
	mov rdi, QWORD PTR [rdi+128]
	mov rax, QWORD PTR [rdi+152]
	cmp rax, 1
	je 2105f
	jmp 2106f
2105:
	mov rbp, rdi
	mov rax, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	mov rcx, QWORD PTR [rdi+56]
	mov rdx, QWORD PTR [rdi+72]
	mov rdi, rax
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
2107:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 2107b
	movzx eax, BYTE PTR [r11-1]
	or rax, 1
	mov BYTE PTR [r11-1], al
	mov rdi, rbp
2106:
284:
261:
239:
231:
223:
221:
210:
23:
	mov rax, QWORD PTR [rdi+152]
	cmp rax, 1
	je 2108f
	mov rsi, QWORD PTR [rdi+48]
	mov rcx, QWORD PTR [rdi+56]
	xor eax, eax
2109:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 2109b
2108:
	mov rax, QWORD PTR [rdi+152]
	mov rdx, QWORD PTR [rdi+64]
	mov rcx, QWORD PTR [rdi+112]
	test rax, rax
	cmove rcx, rax
	mov QWORD PTR [rdx], rcx
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	add rsp, 32
	.cfi_def_cfa_offset 8
	mov eax, eax
	cmp rax, 1
	je 2110f
	cmp rax, 2
	je 2112f
	mov rax, QWORD PTR [r12+88]
	cmp rax, QWORD PTR [r12+16]
	jae 2114f
	mov rcx, QWORD PTR [r12+8]
	shl rcx, 8
	cmp rax, rcx
	cmovb rax, rcx
	shl rax, 1
	mov rcx, QWORD PTR [r12+16]
	cmp rax, rcx
	cmovae rax, rcx
	mov QWORD PTR [r12+24], rax
	xor eax, eax
	mov QWORD PTR [r12+112], rax
	jmp 2115f
2114:
	xor eax, eax
	mov QWORD PTR [r12], rax
	mov QWORD PTR [r12+24], rax
	mov eax, 3
	mov QWORD PTR [r12+112], rax
	mov rdi, r12
	mov rsi, QWORD PTR [rdi+40]
	mov rcx, QWORD PTR [rdi+48]
	xor eax, eax
2116:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 2116b
2115:
	jmp 2113f
2112:
	mov rax, QWORD PTR [r12+56]
	mov rcx, QWORD PTR [rax]
	mov rax, QWORD PTR [r12+96]
	add rax, rcx
	mov QWORD PTR [r12+96], rax
	mov rax, QWORD PTR [r12+80]
	add rax, rcx
	mov QWORD PTR [r12+80], rax
	mov rax, QWORD PTR [r12+88]
	sub rax, rcx
	mov QWORD PTR [r12+88], rax
	mov rax, QWORD PTR [r12]
	sub rax, 1
	mov QWORD PTR [r12], rax
	mov eax, 4
	mov QWORD PTR [r12+112], rax
2113:
	jmp 2111f
2110:
	mov rax, QWORD PTR [r12+56]
	mov rcx, QWORD PTR [rax]
	mov rax, QWORD PTR [r12+96]
	add rax, rcx
	mov QWORD PTR [r12+96], rax
	xor eax, eax
	mov QWORD PTR [r12], rax
	mov QWORD PTR [r12+24], rax
	mov eax, 1
	mov QWORD PTR [r12+112], rax
2111:
	jmp 22f
21:
	xor eax, eax
	mov QWORD PTR [r12], rax
	mov QWORD PTR [r12+24], rax
	mov eax, 3
	mov QWORD PTR [r12+112], rax
	mov rdi, r12
	mov rsi, QWORD PTR [rdi+40]
	mov rcx, QWORD PTR [rdi+48]
	xor eax, eax
2117:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 2117b
22:
	mov rax, QWORD PTR [r12+112]
	cmp rax, 4
	je 20b
	mov rdx, QWORD PTR [r12+56]
	mov rcx, QWORD PTR [r12+96]
	mov rax, QWORD PTR [r12+112]
	mov r12, QWORD PTR [r12+32]
	mov QWORD PTR [rdx], rcx
	ret
	.cfi_endproc
	.p2align 6
