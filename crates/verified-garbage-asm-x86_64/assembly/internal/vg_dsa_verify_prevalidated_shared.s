// The functions of `src/internal/vg_dsa_verify_prevalidated_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_verify_prevalidated_shared:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov r11, QWORD PTR [rsp+24]
	mov QWORD PTR [r11], rbx
	mov QWORD PTR [r11+8], rbp
	mov QWORD PTR [r11+16], r12
	mov QWORD PTR [r11+24], r13
	mov QWORD PTR [r11+32], r14
	mov QWORD PTR [r11+40], r15
	xor eax, eax
	mov QWORD PTR [r11+320], rax
	mov QWORD PTR [r11+304], rax
	mov QWORD PTR [r11+256], rdi
	mov QWORD PTR [r11+328], rdx
	mov QWORD PTR [r11+336], rcx
	mov QWORD PTR [r11+296], r8
	mov rax, QWORD PTR [rsp+8]
	mov QWORD PTR [r11+312], rax
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [r11+344], rax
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
	call {vg_dsa_domain_shape}
	je 20f
	call {vg_dsa_workspaces}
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
	mov rax, QWORD PTR [rdi+296]
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+136], rax
	add rdi, 13312
	call {vg_dsa_load_1_16_17}
	call {vg_dsa_range_mask}
	mov rdi, QWORD PTR [rdi+128]
	and rax, QWORD PTR [rdi+360]
	mov QWORD PTR [rdi+360], rax
	mov rax, QWORD PTR [rdi+296]
	add rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+136], rax
	add rdi, 13312
	call {vg_dsa_load_1_16_17}
	call {vg_dsa_range_mask}
	mov rdi, QWORD PTR [rdi+128]
	and rax, QWORD PTR [rdi+360]
	mov QWORD PTR [rdi+360], rax
	mov rax, QWORD PTR [rdi+296]
	add rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+136], rax
	mov rax, rdi
	add rax, 14912
	mov QWORD PTR [rdi+144], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+152], rax
	mov rax, rdi
	add rax, 14784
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
	call QWORD PTR [rsp+40]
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
	call QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 212b
26:
	jmp 24f
23:
	call {vg_dsa_doubling_r2}
24:
	call {vg_dsa_load_1_16_17}
	mov edx, 6
	mov ecx, 4
	mov r8d, 7
	call QWORD PTR [rsp+40]
	mov edx, 5
	mov ecx, 1
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+104]
	mov rbx, QWORD PTR [rdi+96]
	xor r14d, r14d
213:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 213b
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
214:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 214b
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
215:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 215b
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+96]
	mov rbx, QWORD PTR [rdi+104]
	xor r14d, r14d
216:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 216b
	mov eax, 14
	mov QWORD PTR [rdi+160], rax
217:
	mov edx, 5
	mov ecx, 5
	mov r8d, 4
	call QWORD PTR [rsp+40]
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
218:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 218b
	mov rax, QWORD PTR [rdi+160]
	sub rax, 1
	mov QWORD PTR [rdi+160], rax
	jne 217b
219:
	mov rax, QWORD PTR [rdi+136]
	mov rcx, QWORD PTR [rdi+152]
	movzx eax, BYTE PTR [rax+rcx*1]
	mov QWORD PTR [rdi+168], rax
	mov eax, 2
	mov QWORD PTR [rdi+160], rax
220:
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call QWORD PTR [rsp+48]
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call QWORD PTR [rsp+48]
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call QWORD PTR [rsp+48]
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call QWORD PTR [rsp+48]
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
	call QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rdi+160]
	sub rax, 1
	mov QWORD PTR [rdi+160], rax
	jne 220b
	mov rax, QWORD PTR [rdi+152]
	add rax, 1
	mov QWORD PTR [rdi+152], rax
	cmp rax, QWORD PTR [rdi+144]
	jne 219b
	mov edx, 6
	mov ecx, 6
	mov r8d, 7
	call QWORD PTR [rsp+40]
	call {vg_dsa_store_6_20_21}
	mov rdi, QWORD PTR [rdi+128]
	mov rax, QWORD PTR [rdi+312]
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdi+352]
	mov QWORD PTR [rdi+136], rax
	mov rax, rdi
	add rax, 14880
	mov QWORD PTR [rdi+160], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+168], rax
	add rdi, 13312
	call {vg_dsa_small_7_1}
	mov r12, QWORD PTR [rdi+48]
	mov r10, QWORD PTR [rdi+64]
	mov rax, QWORD PTR [r10+r12*8-8]
	test rax, rax
	je 221f
	mov rax, QWORD PTR [r10+r12*8-8]
	shr rax, 63
	xor rax, 1
	mov rcx, r12
	and rcx, 3
	or rax, rcx
	je 223f
	mov rax, QWORD PTR [r10+r12*8-8]
	mov edx, 1
	mov ecx, 64
	cmp rax, 1
	je 225f
226:
	shr rax, 1
	add rdx, rdx
	sub rcx, 1
	cmp rax, 1
	jne 226b
225:
	mov QWORD PTR [rdi+208], rcx
	mov rcx, r12
	sub rcx, 1
	mov r8, QWORD PTR [rdi+96]
	xor eax, eax
	xor r14d, r14d
227:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 227b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov rcx, QWORD PTR [rdi+208]
	add rcx, QWORD PTR [rdi+48]
	call {vg_bignum_doubles_r2}
	mov eax, 6
	mov QWORD PTR [rdi+208], rax
228:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 228b
	jmp 224f
223:
	mov rbx, QWORD PTR [rdi+96]
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov r8, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
229:
	xor eax, eax
	add rbp, rbp
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 229b
	call {vg_bignum_recip}
	mov rcx, QWORD PTR [rdi+48]
	shr rcx, 2
	call {vg_bignum_r2_steps}
	mov eax, 2
	mov QWORD PTR [rdi+208], rax
230:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 230b
224:
	jmp 222f
221:
	call {vg_dsa_doubling_r2}
222:
	mov edx, 4
	mov ecx, 4
	mov r8d, 7
	call QWORD PTR [rsp+40]
	mov ecx, 8
	call {vg_bignum_doubles_r2}
	mov r8, QWORD PTR [rdi+112]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
231:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 231b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov r8, QWORD PTR [rdi+72]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
232:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 232b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+128]
	mov rcx, QWORD PTR [rax+136]
	mov QWORD PTR [rdi+184], rsi
	mov QWORD PTR [rdi+176], rcx
	test rcx, rcx
	je 233f
234:
	mov rsi, QWORD PTR [rdi+184]
	movzx eax, BYTE PTR [rsi]
	mov rbx, QWORD PTR [rdi+72]
	mov QWORD PTR [rbx], rax
	add rsi, 1
	mov QWORD PTR [rdi+184], rsi
	mov edx, 6
	mov ecx, 4
	mov r8d, 6
	call QWORD PTR [rsp+40]
	mov rbx, QWORD PTR [rdi+112]
	mov r9, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
235:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, QWORD PTR [r9+r14*8]
	mov QWORD PTR [r8+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 235b
	xor eax, eax
	add rbp, rbp
	adc rax, 0
	mov QWORD PTR [r8+r12*8], rax
	mov rbx, QWORD PTR [rdi+112]
	xor ebp, ebp
	xor r14d, r14d
236:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 236b
	mov rax, QWORD PTR [r8+r12*8]
	add rbp, rbp
	sbb rax, 0
	sbb rbp, rbp
	xor r14d, r14d
237:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 237b
	mov rax, QWORD PTR [rdi+176]
	sub rax, 1
	mov QWORD PTR [rdi+176], rax
	jne 234b
233:
	call {vg_dsa_store_6_20_21}
	mov rdi, QWORD PTR [rdi+128]
	mov rax, rdi
	add rax, 14880
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+136], rax
	mov rax, rdi
	add rax, 14784
	mov QWORD PTR [rdi+144], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+152], rax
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
	je 238f
	mov rax, QWORD PTR [r10+r12*8-8]
	shr rax, 63
	xor rax, 1
	mov rcx, r12
	and rcx, 3
	or rax, rcx
	je 240f
	mov rax, QWORD PTR [r10+r12*8-8]
	mov edx, 1
	mov ecx, 64
	cmp rax, 1
	je 242f
243:
	shr rax, 1
	add rdx, rdx
	sub rcx, 1
	cmp rax, 1
	jne 243b
242:
	mov QWORD PTR [rdi+208], rcx
	mov rcx, r12
	sub rcx, 1
	mov r8, QWORD PTR [rdi+96]
	xor eax, eax
	xor r14d, r14d
244:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 244b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov rcx, QWORD PTR [rdi+208]
	add rcx, QWORD PTR [rdi+48]
	call {vg_bignum_doubles_r2}
	mov eax, 6
	mov QWORD PTR [rdi+208], rax
245:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 245b
	jmp 241f
240:
	mov rbx, QWORD PTR [rdi+96]
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov r8, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
246:
	xor eax, eax
	add rbp, rbp
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 246b
	call {vg_bignum_recip}
	mov rcx, QWORD PTR [rdi+48]
	shr rcx, 2
	call {vg_bignum_r2_steps}
	mov eax, 2
	mov QWORD PTR [rdi+208], rax
247:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 247b
241:
	jmp 239f
238:
	call {vg_dsa_doubling_r2}
239:
	call {vg_dsa_load_1_16_17}
	call {vg_dsa_load_5_18_19}
	mov edx, 1
	mov ecx, 1
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov edx, 5
	mov ecx, 5
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov edx, 6
	mov ecx, 5
	mov r8d, 1
	call QWORD PTR [rsp+40]
	mov edx, 6
	mov ecx, 6
	mov r8d, 7
	call QWORD PTR [rsp+40]
	call {vg_dsa_store_6_20_21}
	mov rdi, QWORD PTR [rdi+128]
	mov rax, QWORD PTR [rdi+296]
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+136], rax
	mov rax, rdi
	add rax, 14784
	mov QWORD PTR [rdi+144], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+152], rax
	mov rax, rdi
	add rax, 14848
	mov QWORD PTR [rdi+160], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+168], rax
	add rdi, 13312
	call {vg_dsa_small_7_1}
	mov r12, QWORD PTR [rdi+48]
	mov r10, QWORD PTR [rdi+64]
	mov rax, QWORD PTR [r10+r12*8-8]
	test rax, rax
	je 248f
	mov rax, QWORD PTR [r10+r12*8-8]
	shr rax, 63
	xor rax, 1
	mov rcx, r12
	and rcx, 3
	or rax, rcx
	je 250f
	mov rax, QWORD PTR [r10+r12*8-8]
	mov edx, 1
	mov ecx, 64
	cmp rax, 1
	je 252f
253:
	shr rax, 1
	add rdx, rdx
	sub rcx, 1
	cmp rax, 1
	jne 253b
252:
	mov QWORD PTR [rdi+208], rcx
	mov rcx, r12
	sub rcx, 1
	mov r8, QWORD PTR [rdi+96]
	xor eax, eax
	xor r14d, r14d
254:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 254b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov rcx, QWORD PTR [rdi+208]
	add rcx, QWORD PTR [rdi+48]
	call {vg_bignum_doubles_r2}
	mov eax, 6
	mov QWORD PTR [rdi+208], rax
255:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 255b
	jmp 251f
250:
	mov rbx, QWORD PTR [rdi+96]
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov r8, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
256:
	xor eax, eax
	add rbp, rbp
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 256b
	call {vg_bignum_recip}
	mov rcx, QWORD PTR [rdi+48]
	shr rcx, 2
	call {vg_bignum_r2_steps}
	mov eax, 2
	mov QWORD PTR [rdi+208], rax
257:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 257b
251:
	jmp 249f
248:
	call {vg_dsa_doubling_r2}
249:
	call {vg_dsa_load_1_16_17}
	call {vg_dsa_load_5_18_19}
	mov edx, 1
	mov ecx, 1
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov edx, 5
	mov ecx, 5
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov edx, 6
	mov ecx, 5
	mov r8d, 1
	call QWORD PTR [rsp+40]
	mov edx, 6
	mov ecx, 6
	mov r8d, 7
	call QWORD PTR [rsp+40]
	call {vg_dsa_store_6_20_21}
	mov rdi, QWORD PTR [rdi+128]
	mov rax, QWORD PTR [rdi+272]
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+136], rax
	mov rax, QWORD PTR [rdi+280]
	mov QWORD PTR [rdi+144], rax
	mov rax, QWORD PTR [rdi+328]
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
	je 258f
	mov rax, QWORD PTR [r10+r12*8-8]
	shr rax, 63
	xor rax, 1
	mov rcx, r12
	and rcx, 3
	or rax, rcx
	je 260f
	mov rax, QWORD PTR [r10+r12*8-8]
	mov edx, 1
	mov ecx, 64
	cmp rax, 1
	je 262f
263:
	shr rax, 1
	add rdx, rdx
	sub rcx, 1
	cmp rax, 1
	jne 263b
262:
	mov QWORD PTR [rdi+208], rcx
	mov rcx, r12
	sub rcx, 1
	mov r8, QWORD PTR [rdi+96]
	xor eax, eax
	xor r14d, r14d
264:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 264b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov rcx, QWORD PTR [rdi+208]
	add rcx, QWORD PTR [rdi+48]
	call {vg_bignum_doubles_r2}
	mov eax, 6
	mov QWORD PTR [rdi+208], rax
265:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 265b
	jmp 261f
260:
	mov rbx, QWORD PTR [rdi+96]
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov r8, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
266:
	xor eax, eax
	add rbp, rbp
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 266b
	call {vg_bignum_recip}
	mov rcx, QWORD PTR [rdi+48]
	shr rcx, 2
	call {vg_bignum_r2_steps}
	mov eax, 2
	mov QWORD PTR [rdi+208], rax
267:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 267b
261:
	jmp 259f
258:
	call {vg_dsa_doubling_r2}
259:
	call {vg_dsa_load_1_16_17}
	call {vg_dsa_load_5_18_19}
	mov edx, 6
	mov ecx, 4
	mov r8d, 7
	call QWORD PTR [rsp+40]
	mov edx, 1
	mov ecx, 1
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov edx, 5
	mov ecx, 5
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+72]
	mov rbx, QWORD PTR [rdi+96]
	xor r14d, r14d
268:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 268b
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+120]
	xor r14d, r14d
269:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 269b
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+72]
	xor r14d, r14d
270:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 270b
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
271:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 271b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
272:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 272b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
273:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 273b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
274:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 274b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov edx, 1
	mov ecx, 1
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+72]
	mov rbx, QWORD PTR [rdi+112]
	xor r14d, r14d
275:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 275b
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
276:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 276b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
277:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 277b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
278:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 278b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
279:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 279b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov edx, 1
	mov ecx, 1
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+72]
	mov rbx, QWORD PTR [rdi+112]
	xor r14d, r14d
280:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 280b
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
281:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 281b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
282:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 282b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
283:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 283b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
284:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 284b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov edx, 1
	mov ecx, 1
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+72]
	mov rbx, QWORD PTR [rdi+112]
	xor r14d, r14d
285:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 285b
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
286:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 286b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
287:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 287b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
288:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 288b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
289:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 289b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov edx, 1
	mov ecx, 1
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+72]
	mov rbx, QWORD PTR [rdi+112]
	xor r14d, r14d
290:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 290b
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+120]
	mov rbx, QWORD PTR [rdi+112]
	xor r14d, r14d
291:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 291b
	call {vg_dsa_small_7_1}
	mov rax, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rax+336]
	mov rdx, rax
	add rdx, 14816
	mov QWORD PTR [rdi+136], rdx
	mov rdx, rax
	add rdx, 14848
	mov QWORD PTR [rdi+176], rdx
	mov QWORD PTR [rdi+144], rcx
	xor edx, edx
	mov QWORD PTR [rdi+152], rdx
292:
	mov rcx, QWORD PTR [rdi+152]
	mov rax, QWORD PTR [rdi+136]
	mov rsi, QWORD PTR [rdi+176]
	movzx edx, BYTE PTR [rax+rcx*1]
	shl rdx, 8
	movzx eax, BYTE PTR [rsi+rcx*1]
	add rax, rdx
	mov QWORD PTR [rdi+168], rax
	mov eax, 4
	mov QWORD PTR [rdi+160], rax
293:
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call QWORD PTR [rsp+48]
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call QWORD PTR [rsp+48]
	mov rax, QWORD PTR [rdi+168]
	mov rdx, rax
	mov rcx, rax
	add rax, rax
	add rax, rax
	mov QWORD PTR [rdi+168], rax
	shr rdx, 14
	and rdx, 3
	add rdx, rdx
	add rdx, rdx
	shr rcx, 6
	and rcx, 3
	add rdx, rcx
	mov QWORD PTR [rdi+216], rdx
	mov rax, QWORD PTR [rdi+200]
	mov QWORD PTR [rdi+208], rax
	xor eax, eax
	mov QWORD PTR [rdi+224], rax
	call {vg_bignum_tab_select}
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rdi+160]
	sub rax, 1
	mov QWORD PTR [rdi+160], rax
	jne 293b
	mov rax, QWORD PTR [rdi+152]
	add rax, 1
	mov QWORD PTR [rdi+152], rax
	cmp rax, QWORD PTR [rdi+144]
	jne 292b
	mov edx, 6
	mov ecx, 6
	mov r8d, 7
	call QWORD PTR [rsp+40]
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
	je 294f
	mov rax, QWORD PTR [r10+r12*8-8]
	shr rax, 63
	xor rax, 1
	mov rcx, r12
	and rcx, 3
	or rax, rcx
	je 296f
	mov rax, QWORD PTR [r10+r12*8-8]
	mov edx, 1
	mov ecx, 64
	cmp rax, 1
	je 298f
299:
	shr rax, 1
	add rdx, rdx
	sub rcx, 1
	cmp rax, 1
	jne 299b
298:
	mov QWORD PTR [rdi+208], rcx
	mov rcx, r12
	sub rcx, 1
	mov r8, QWORD PTR [rdi+96]
	xor eax, eax
	xor r14d, r14d
2100:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2100b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov rcx, QWORD PTR [rdi+208]
	add rcx, QWORD PTR [rdi+48]
	call {vg_bignum_doubles_r2}
	mov eax, 6
	mov QWORD PTR [rdi+208], rax
2101:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 2101b
	jmp 297f
296:
	mov rbx, QWORD PTR [rdi+96]
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov r8, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
2102:
	xor eax, eax
	add rbp, rbp
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2102b
	call {vg_bignum_recip}
	mov rcx, QWORD PTR [rdi+48]
	shr rcx, 2
	call {vg_bignum_r2_steps}
	mov eax, 2
	mov QWORD PTR [rdi+208], rax
2103:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call QWORD PTR [rsp+40]
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 2103b
297:
	jmp 295f
294:
	call {vg_dsa_doubling_r2}
295:
	mov edx, 4
	mov ecx, 4
	mov r8d, 7
	call QWORD PTR [rsp+40]
	mov ecx, 8
	call {vg_bignum_doubles_r2}
	mov r8, QWORD PTR [rdi+112]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
2104:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2104b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov r8, QWORD PTR [rdi+72]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
2105:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2105b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rax, QWORD PTR [rdi+128]
	mov rsi, QWORD PTR [rax+128]
	mov rcx, QWORD PTR [rax+136]
	mov QWORD PTR [rdi+184], rsi
	mov QWORD PTR [rdi+176], rcx
	test rcx, rcx
	je 2106f
2107:
	mov rsi, QWORD PTR [rdi+184]
	movzx eax, BYTE PTR [rsi]
	mov rbx, QWORD PTR [rdi+72]
	mov QWORD PTR [rbx], rax
	add rsi, 1
	mov QWORD PTR [rdi+184], rsi
	mov edx, 6
	mov ecx, 4
	mov r8d, 6
	call QWORD PTR [rsp+40]
	mov rbx, QWORD PTR [rdi+112]
	mov r9, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	xor ebp, ebp
	xor r14d, r14d
2108:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, QWORD PTR [r9+r14*8]
	mov QWORD PTR [r8+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 2108b
	xor eax, eax
	add rbp, rbp
	adc rax, 0
	mov QWORD PTR [r8+r12*8], rax
	mov rbx, QWORD PTR [rdi+112]
	xor ebp, ebp
	xor r14d, r14d
2109:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 2109b
	mov rax, QWORD PTR [r8+r12*8]
	add rbp, rbp
	sbb rax, 0
	sbb rbp, rbp
	xor r14d, r14d
2110:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 2110b
	mov rax, QWORD PTR [rdi+176]
	sub rax, 1
	mov QWORD PTR [rdi+176], rax
	jne 2107b
2106:
	call {vg_dsa_store_6_20_21}
	mov rdi, QWORD PTR [rdi+128]
	mov rax, rdi
	add rax, 14816
	mov rsi, rax
	mov rax, QWORD PTR [rdi+296]
	mov rdx, rax
	mov rcx, QWORD PTR [rdi+336]
	xor r8d, r8d
2111:
	movzx eax, BYTE PTR [rsi]
	movzx r9d, BYTE PTR [rdx]
	xor rax, r9
	or r8, rax
	add rsi, 1
	add rdx, 1
	sub rcx, 1
	jne 2111b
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
