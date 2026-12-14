// The functions of `src/internal/vg_dsa_validate_private_key_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_validate_private_key_shared:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov r11, r8
	mov QWORD PTR [r11], rbx
	mov QWORD PTR [r11+8], rbp
	mov QWORD PTR [r11+16], r12
	mov QWORD PTR [r11+24], r13
	mov QWORD PTR [r11+32], r14
	mov QWORD PTR [r11+40], r15
	xor eax, eax
	mov QWORD PTR [r11+296], rax
	mov QWORD PTR [r11+320], rax
	mov QWORD PTR [r11+304], rax
	mov QWORD PTR [r11+312], rax
	mov QWORD PTR [r11+344], rax
	mov QWORD PTR [r11+256], rdi
	mov QWORD PTR [r11+328], rdx
	mov QWORD PTR [r11+336], rcx
	mov rax, QWORD PTR [r11+256]
	add rax, QWORD PTR [r11+328]
	mov QWORD PTR [r11+264], rax
	add rax, QWORD PTR [r11+336]
	mov QWORD PTR [r11+272], rax
	add rax, QWORD PTR [r11+328]
	mov QWORD PTR [r11+280], rax
	add rax, QWORD PTR [r11+328]
	mov QWORD PTR [r11+288], rax
	mov rdi, r11
	mov rax, QWORD PTR [r11+288]
	mov QWORD PTR [r11+304], rax
	call {vg_dsa_domain_shape}
	je 20f
	call {vg_dsa_workspaces}
	mov rax, QWORD PTR [rdi+272]
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+136], rax
	add rdi, 3456
	call {vg_dsa_load_1_16_17}
	call {vg_dsa_range_mask_above_one}
	mov rdi, QWORD PTR [rdi+128]
	and rax, QWORD PTR [rdi+360]
	mov QWORD PTR [rdi+360], rax
	mov rax, QWORD PTR [rdi+280]
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+136], rax
	add rdi, 3456
	call {vg_dsa_load_1_16_17}
	call {vg_dsa_range_mask_above_one}
	mov rdi, QWORD PTR [rdi+128]
	and rax, QWORD PTR [rdi+360]
	mov QWORD PTR [rdi+360], rax
	mov rax, rdi
	add rax, 14944
	mov QWORD PTR [rdi+160], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+168], rax
	add rdi, 3456
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+64]
	mov rbx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rsi]
	sub rax, 1
	mov QWORD PTR [rbx], rax
	sbb rbp, rbp
	mov r14d, 1
22:
	add rbp, rbp
	mov rax, QWORD PTR [rsi+r14*8]
	sbb rax, 0
	mov QWORD PTR [rbx+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 22b
	call {vg_dsa_store_6_20_21}
	mov rdi, QWORD PTR [rdi+128]
	mov rax, rdi
	add rax, 14944
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+136], rax
	mov rax, rdi
	add rax, 14816
	mov QWORD PTR [rdi+160], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+168], rax
	add rdi, 13312
	call {vg_dsa_small_7_1}
	mov r12, QWORD PTR [rdi+48]
	mov r10, QWORD PTR [rdi+64]
	mov rax, QWORD PTR [r10+r12*8-8]
	test rax, rax
	je 23f
	mov rax, QWORD PTR [r10+r12*8-8]
	shr rax, 63
	xor rax, 1
	mov rcx, r12
	and rcx, 3
	or rax, rcx
	je 25f
	mov rax, QWORD PTR [r10+r12*8-8]
	mov edx, 1
	mov ecx, 64
	cmp rax, 1
	je 27f
28:
	shr rax, 1
	add rdx, rdx
	sub rcx, 1
	cmp rax, 1
	jne 28b
27:
	mov QWORD PTR [rdi+208], rcx
	mov rcx, r12
	sub rcx, 1
	mov r8, QWORD PTR [rdi+96]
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
	mov rcx, QWORD PTR [rdi+208]
	add rcx, QWORD PTR [rdi+48]
	call {vg_bignum_doubles_r2}
	mov eax, 6
	mov QWORD PTR [rdi+208], rax
210:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call QWORD PTR [rsp+8]
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 210b
	jmp 26f
25:
	mov rbx, QWORD PTR [rdi+96]
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov r8, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
211:
	xor eax, eax
	add rbp, rbp
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 211b
	call {vg_bignum_recip}
	mov rcx, QWORD PTR [rdi+48]
	shr rcx, 2
	call {vg_bignum_r2_steps}
	mov eax, 2
	mov QWORD PTR [rdi+208], rax
212:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call QWORD PTR [rsp+8]
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 212b
26:
	jmp 24f
23:
	call {vg_dsa_doubling_r2}
24:
	mov edx, 4
	mov ecx, 4
	mov r8d, 7
	call QWORD PTR [rsp+8]
	mov ecx, 8
	call {vg_bignum_doubles_r2}
	mov r8, QWORD PTR [rdi+112]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
213:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 213b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov r8, QWORD PTR [rdi+72]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
214:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 214b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+128]
	mov rcx, QWORD PTR [rax+136]
	mov QWORD PTR [rdi+184], rsi
	mov QWORD PTR [rdi+176], rcx
	test rcx, rcx
	je 215f
216:
	mov rsi, QWORD PTR [rdi+184]
	movzx eax, BYTE PTR [rsi]
	mov rbx, QWORD PTR [rdi+72]
	mov QWORD PTR [rbx], rax
	add rsi, 1
	mov QWORD PTR [rdi+184], rsi
	mov edx, 6
	mov ecx, 4
	mov r8d, 6
	call QWORD PTR [rsp+8]
	mov rbx, QWORD PTR [rdi+112]
	mov r9, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
217:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, QWORD PTR [r9+r14*8]
	mov QWORD PTR [r8+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 217b
	xor eax, eax
	add rbp, rbp
	adc rax, 0
	mov QWORD PTR [r8+r12*8], rax
	mov rbx, QWORD PTR [rdi+112]
	xor ebp, ebp
	xor r14d, r14d
218:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 218b
	mov rax, QWORD PTR [r8+r12*8]
	add rbp, rbp
	sbb rax, 0
	sbb rbp, rbp
	xor r14d, r14d
219:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 219b
	mov rax, QWORD PTR [rdi+176]
	sub rax, 1
	mov QWORD PTR [rdi+176], rax
	jne 216b
215:
	call {vg_dsa_store_6_20_21}
	mov rdi, QWORD PTR [rdi+128]
	mov rax, rdi
	add rax, 14816
	mov rsi, rax
	mov rcx, QWORD PTR [rdi+336]
	xor r8d, r8d
220:
	movzx eax, BYTE PTR [rsi]
	or r8, rax
	add rsi, 1
	sub rcx, 1
	jne 220b
	cmp r8, 1
	sbb rax, rax
	and rax, QWORD PTR [rdi+360]
	mov QWORD PTR [rdi+360], rax
	mov rax, rdi
	add rax, 14912
	mov QWORD PTR [rdi+160], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+168], rax
	add rdi, 13312
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+64]
	mov rbx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rsi]
	sub rax, 2
	mov QWORD PTR [rbx], rax
	sbb rbp, rbp
	mov r14d, 1
221:
	add rbp, rbp
	mov rax, QWORD PTR [rsi+r14*8]
	sbb rax, 0
	mov QWORD PTR [rbx+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 221b
	call {vg_dsa_store_6_20_21}
	mov rdi, QWORD PTR [rdi+128]
	mov rax, QWORD PTR [rdi+272]
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+136], rax
	mov rax, QWORD PTR [rdi+264]
	mov QWORD PTR [rdi+144], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+152], rax
	mov rax, rdi
	add rax, 14944
	mov QWORD PTR [rdi+160], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+168], rax
	add rdi, 3456
	call {vg_dsa_small_7_1}
	mov r12, QWORD PTR [rdi+48]
	mov r10, QWORD PTR [rdi+64]
	mov rax, QWORD PTR [r10+r12*8-8]
	test rax, rax
	je 222f
	mov rax, QWORD PTR [r10+r12*8-8]
	shr rax, 63
	xor rax, 1
	mov rcx, r12
	and rcx, 3
	or rax, rcx
	je 224f
	mov rax, QWORD PTR [r10+r12*8-8]
	mov edx, 1
	mov ecx, 64
	cmp rax, 1
	je 226f
227:
	shr rax, 1
	add rdx, rdx
	sub rcx, 1
	cmp rax, 1
	jne 227b
226:
	mov QWORD PTR [rdi+208], rcx
	mov rcx, r12
	sub rcx, 1
	mov r8, QWORD PTR [rdi+96]
	xor eax, eax
	xor r14d, r14d
228:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 228b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov rcx, QWORD PTR [rdi+208]
	add rcx, QWORD PTR [rdi+48]
	call {vg_bignum_doubles_r2}
	mov eax, 6
	mov QWORD PTR [rdi+208], rax
229:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call QWORD PTR [rsp+8]
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 229b
	jmp 225f
224:
	mov rbx, QWORD PTR [rdi+96]
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov r8, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
230:
	xor eax, eax
	add rbp, rbp
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 230b
	call {vg_bignum_recip}
	mov rcx, QWORD PTR [rdi+48]
	shr rcx, 2
	call {vg_bignum_r2_steps}
	mov eax, 2
	mov QWORD PTR [rdi+208], rax
231:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call QWORD PTR [rsp+8]
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 231b
225:
	jmp 223f
222:
	call {vg_dsa_doubling_r2}
223:
	call {vg_dsa_load_1_16_17}
	mov edx, 6
	mov ecx, 4
	mov r8d, 7
	call QWORD PTR [rsp+8]
	mov edx, 5
	mov ecx, 1
	mov r8d, 4
	call QWORD PTR [rsp+8]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+104]
	mov rbx, QWORD PTR [rdi+96]
	xor r14d, r14d
232:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 232b
	mov rax, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rax+144]
	mov QWORD PTR [rdi+136], rdx
	mov rdx, QWORD PTR [rax+152]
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
233:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 233b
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
234:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 234b
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+96]
	mov rbx, QWORD PTR [rdi+104]
	xor r14d, r14d
235:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 235b
	mov eax, 14
	mov QWORD PTR [rdi+160], rax
236:
	mov edx, 5
	mov ecx, 5
	mov r8d, 4
	call QWORD PTR [rsp+8]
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
237:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 237b
	mov rax, QWORD PTR [rdi+160]
	sub rax, 1
	mov QWORD PTR [rdi+160], rax
	jne 236b
238:
	mov rax, QWORD PTR [rdi+136]
	mov rcx, QWORD PTR [rdi+152]
	movzx eax, BYTE PTR [rax+rcx*1]
	mov QWORD PTR [rdi+168], rax
	mov eax, 2
	mov QWORD PTR [rdi+160], rax
239:
	mov eax, 4
	mov QWORD PTR [rdi+216], rax
240:
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call QWORD PTR [rsp+16]
	mov rax, QWORD PTR [rdi+216]
	sub rax, 1
	mov QWORD PTR [rdi+216], rax
	jne 240b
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
	mov rax, QWORD PTR [rdi+216]
	test rax, rax
	je 241f
	mov r12, QWORD PTR [rdi+48]
	mov rax, r12
	add rax, 2
	mov rdx, QWORD PTR [rdi+216]
	imul rax, rdx
	add rax, rax
	add rax, rax
	add rax, rax
	mov rsi, QWORD PTR [rdi+200]
	add rsi, rax
	mov rbx, QWORD PTR [rdi+104]
	xor r14d, r14d
242:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 242b
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call QWORD PTR [rsp+8]
241:
	mov rax, QWORD PTR [rdi+160]
	sub rax, 1
	mov QWORD PTR [rdi+160], rax
	jne 239b
	mov rax, QWORD PTR [rdi+152]
	add rax, 1
	mov QWORD PTR [rdi+152], rax
	cmp rax, QWORD PTR [rdi+144]
	jne 238b
	mov edx, 6
	mov ecx, 6
	mov r8d, 7
	call QWORD PTR [rsp+8]
	call {vg_dsa_store_6_20_21}
	mov rdi, QWORD PTR [rdi+128]
	mov rax, rdi
	add rax, 14944
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+136], rax
	add rdi, 3456
	call {vg_dsa_load_1_16_17}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+72]
	mov r15, QWORD PTR [rbx]
	xor r15, 1
	mov r14d, 1
243:
	mov rax, QWORD PTR [rbx+r14*8]
	or r15, rax
	add r14, 1
	cmp r14, r12
	jne 243b
	cmp r15, 1
	sbb rax, rax
	mov rdi, QWORD PTR [rdi+128]
	and rax, QWORD PTR [rdi+360]
	mov QWORD PTR [rdi+360], rax
	mov rax, QWORD PTR [rdi+288]
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+136], rax
	add rdi, 13312
	call {vg_dsa_load_1_16_17}
	call {vg_dsa_range_mask}
	mov rdi, QWORD PTR [rdi+128]
	and rax, QWORD PTR [rdi+360]
	mov QWORD PTR [rdi+360], rax
	mov rax, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+136], rax
	add rdi, 13312
	call {vg_dsa_load_1_16_17}
	call {vg_dsa_range_mask}
	mov rdi, QWORD PTR [rdi+128]
	and rax, QWORD PTR [rdi+360]
	mov QWORD PTR [rdi+360], rax
	mov rax, QWORD PTR [rdi+272]
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+136], rax
	mov rax, QWORD PTR [rdi+288]
	mov QWORD PTR [rdi+144], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+152], rax
	mov rax, rdi
	add rax, 14944
	mov QWORD PTR [rdi+160], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+168], rax
	add rdi, 3456
	call {vg_dsa_small_7_1}
	mov r12, QWORD PTR [rdi+48]
	mov r10, QWORD PTR [rdi+64]
	mov rax, QWORD PTR [r10+r12*8-8]
	test rax, rax
	je 244f
	mov rax, QWORD PTR [r10+r12*8-8]
	shr rax, 63
	xor rax, 1
	mov rcx, r12
	and rcx, 3
	or rax, rcx
	je 246f
	mov rax, QWORD PTR [r10+r12*8-8]
	mov edx, 1
	mov ecx, 64
	cmp rax, 1
	je 248f
249:
	shr rax, 1
	add rdx, rdx
	sub rcx, 1
	cmp rax, 1
	jne 249b
248:
	mov QWORD PTR [rdi+208], rcx
	mov rcx, r12
	sub rcx, 1
	mov r8, QWORD PTR [rdi+96]
	xor eax, eax
	xor r14d, r14d
250:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 250b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov rcx, QWORD PTR [rdi+208]
	add rcx, QWORD PTR [rdi+48]
	call {vg_bignum_doubles_r2}
	mov eax, 6
	mov QWORD PTR [rdi+208], rax
251:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call QWORD PTR [rsp+8]
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 251b
	jmp 247f
246:
	mov rbx, QWORD PTR [rdi+96]
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov r8, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
252:
	xor eax, eax
	add rbp, rbp
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 252b
	call {vg_bignum_recip}
	mov rcx, QWORD PTR [rdi+48]
	shr rcx, 2
	call {vg_bignum_r2_steps}
	mov eax, 2
	mov QWORD PTR [rdi+208], rax
253:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call QWORD PTR [rsp+8]
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 253b
247:
	jmp 245f
244:
	call {vg_dsa_doubling_r2}
245:
	call {vg_dsa_load_1_16_17}
	mov edx, 6
	mov ecx, 4
	mov r8d, 7
	call QWORD PTR [rsp+8]
	mov edx, 5
	mov ecx, 1
	mov r8d, 4
	call QWORD PTR [rsp+8]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+104]
	mov rbx, QWORD PTR [rdi+96]
	xor r14d, r14d
254:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 254b
	mov rax, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rax+144]
	mov QWORD PTR [rdi+136], rdx
	mov rdx, QWORD PTR [rax+152]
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
255:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 255b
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
256:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 256b
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+96]
	mov rbx, QWORD PTR [rdi+104]
	xor r14d, r14d
257:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 257b
	mov eax, 14
	mov QWORD PTR [rdi+160], rax
258:
	mov edx, 5
	mov ecx, 5
	mov r8d, 4
	call QWORD PTR [rsp+8]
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
259:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 259b
	mov rax, QWORD PTR [rdi+160]
	sub rax, 1
	mov QWORD PTR [rdi+160], rax
	jne 258b
260:
	mov rax, QWORD PTR [rdi+136]
	mov rcx, QWORD PTR [rdi+152]
	movzx eax, BYTE PTR [rax+rcx*1]
	mov QWORD PTR [rdi+168], rax
	mov eax, 2
	mov QWORD PTR [rdi+160], rax
261:
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call QWORD PTR [rsp+16]
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call QWORD PTR [rsp+16]
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call QWORD PTR [rsp+16]
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call QWORD PTR [rsp+16]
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
	call QWORD PTR [rsp+8]
	mov rax, QWORD PTR [rdi+160]
	sub rax, 1
	mov QWORD PTR [rdi+160], rax
	jne 261b
	mov rax, QWORD PTR [rdi+152]
	add rax, 1
	mov QWORD PTR [rdi+152], rax
	cmp rax, QWORD PTR [rdi+144]
	jne 260b
	mov edx, 6
	mov ecx, 6
	mov r8d, 7
	call QWORD PTR [rsp+8]
	call {vg_dsa_store_6_20_21}
	mov rdi, QWORD PTR [rdi+128]
	mov rax, rdi
	add rax, 14944
	mov rsi, rax
	mov rax, QWORD PTR [rdi+280]
	mov rdx, rax
	mov rcx, QWORD PTR [rdi+328]
	xor r8d, r8d
262:
	movzx eax, BYTE PTR [rsi]
	movzx r9d, BYTE PTR [rdx]
	xor rax, r9
	or r8, rax
	add rsi, 1
	add rdx, 1
	sub rcx, 1
	jne 262b
	cmp r8, 1
	sbb rax, rax
	and rax, QWORD PTR [rdi+360]
	mov QWORD PTR [rdi+360], rax
	mov rax, QWORD PTR [rdi+360]
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	jmp 21f
20:
	xor eax, eax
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
