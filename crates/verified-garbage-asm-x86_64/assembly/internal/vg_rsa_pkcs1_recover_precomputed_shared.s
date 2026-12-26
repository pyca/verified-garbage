// The functions of `src/internal/vg_rsa_pkcs1_recover_precomputed_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_recover_precomputed_shared:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rax, QWORD PTR [rsp+24]
	cmp rax, rcx
	jne 20f
	sub rsp, 2136
	.cfi_def_cfa_offset 2144
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp+32], rdi
	mov QWORD PTR [rsp+40], rsi
	mov QWORD PTR [rsp+48], rdx
	mov QWORD PTR [rsp+56], rcx
	mov QWORD PTR [rsp+64], r8
	mov QWORD PTR [rsp+72], r9
	mov rax, QWORD PTR [rsp+2152]
	mov r10, QWORD PTR [rsp+2168]
	mov r11, QWORD PTR [rsp+2176]
	mov QWORD PTR [rsp], rax
	mov QWORD PTR [rsp+8], rcx
	mov QWORD PTR [rsp+16], r10
	mov QWORD PTR [rsp+24], r11
	mov rsi, rcx
	mov rdi, rsp
	add rdi, 80
	mov rdx, QWORD PTR [rsp+2184]
	mov rcx, QWORD PTR [rsp+2192]
	call QWORD PTR [rsp+2200]
	mov QWORD PTR [rsp], rax
	mov r8, rsp
	add r8, 1104
	mov rcx, QWORD PTR [rsp+56]
	mov rdx, QWORD PTR [rsp+2144]
	mov edx, edx
	mov r9, QWORD PTR [rsp+40]
	mov rsi, rsp
	add rsi, 80
	add rsi, rcx
	sub rsi, r9
	cmp edx, 0
	je 22f
	cmp edx, 1
	je 24f
	cmp edx, 2
	je 26f
	cmp edx, 3
	je 28f
	cmp edx, 4
	je 210f
	cmp edx, 5
	je 212f
	cmp edx, 6
	je 214f
	cmp edx, 7
	je 216f
	cmp edx, 8
	je 218f
	cmp edx, 9
	je 220f
	cmp edx, 10
	je 222f
	cmp edx, 11
	je 224f
	mov r10d, 2048
	xor r11d, r11d
	jmp 225f
224:
	mov r10d, 83
	mov r11d, 64
225:
	jmp 223f
222:
	mov r10d, 67
	mov r11d, 48
223:
	jmp 221f
220:
	mov r10d, 51
	mov r11d, 32
221:
	jmp 219f
218:
	mov r10d, 47
	mov r11d, 28
219:
	jmp 217f
216:
	mov r10d, 51
	mov r11d, 32
217:
	jmp 215f
214:
	mov r10d, 47
	mov r11d, 28
215:
	jmp 213f
212:
	mov r10d, 83
	mov r11d, 64
213:
	jmp 211f
210:
	mov r10d, 67
	mov r11d, 48
211:
	jmp 29f
28:
	mov r10d, 51
	mov r11d, 32
29:
	jmp 27f
26:
	mov r10d, 47
	mov r11d, 28
27:
	jmp 25f
24:
	mov r10d, 35
	mov r11d, 20
25:
	jmp 23f
22:
	mov r10d, 34
	mov r11d, 16
23:
	cmp r9, r11
	jne 226f
	mov rax, r10
	add rax, 11
	cmp rcx, rax
	jb 228f
	mov rdi, r8
	mov eax, 0
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 1
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov rax, rcx
	sub rax, r10
	sub rax, 3
	mov r10, rax
	mov eax, 255
230:
	mov BYTE PTR [rdi], al
	add rdi, 1
	sub r10, 1
	jne 230b
	mov eax, 0
	mov BYTE PTR [rdi], al
	add rdi, 1
	cmp edx, 0
	je 231f
	cmp edx, 1
	je 233f
	cmp edx, 2
	je 235f
	cmp edx, 3
	je 237f
	cmp edx, 4
	je 239f
	cmp edx, 5
	je 241f
	cmp edx, 6
	je 243f
	cmp edx, 7
	je 245f
	cmp edx, 8
	je 247f
	cmp edx, 9
	je 249f
	cmp edx, 10
	je 251f
	cmp edx, 11
	je 253f
	jmp 254f
253:
	movabs rax, -8763994953267261136
	mov QWORD PTR [rdi], rax
	add rdi, 8
	movabs rax, 363104936216822088
	mov QWORD PTR [rdi], rax
	add rdi, 8
	mov eax, 0
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 4
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 64
	mov BYTE PTR [rdi], al
	add rdi, 1
254:
	jmp 252f
251:
	movabs rax, -8763994953267265232
	mov QWORD PTR [rdi], rax
	add rdi, 8
	movabs rax, 362823461240111432
	mov QWORD PTR [rdi], rax
	add rdi, 8
	mov eax, 0
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 4
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 48
	mov BYTE PTR [rdi], al
	add rdi, 1
252:
	jmp 250f
249:
	movabs rax, -8763994953267269328
	mov QWORD PTR [rdi], rax
	add rdi, 8
	movabs rax, 362541986263400776
	mov QWORD PTR [rdi], rax
	add rdi, 8
	mov eax, 0
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 4
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 32
	mov BYTE PTR [rdi], al
	add rdi, 1
250:
	jmp 248f
247:
	movabs rax, -8763994953267270352
	mov QWORD PTR [rdi], rax
	add rdi, 8
	movabs rax, 362260511286690120
	mov QWORD PTR [rdi], rax
	add rdi, 8
	mov eax, 0
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 4
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 28
	mov BYTE PTR [rdi], al
	add rdi, 1
248:
	jmp 246f
245:
	movabs rax, -8763994953267269328
	mov QWORD PTR [rdi], rax
	add rdi, 8
	movabs rax, 361979036309979464
	mov QWORD PTR [rdi], rax
	add rdi, 8
	mov eax, 0
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 4
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 32
	mov BYTE PTR [rdi], al
	add rdi, 1
246:
	jmp 244f
243:
	movabs rax, -8763994953267270352
	mov QWORD PTR [rdi], rax
	add rdi, 8
	movabs rax, 361697561333268808
	mov QWORD PTR [rdi], rax
	add rdi, 8
	mov eax, 0
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 4
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 28
	mov BYTE PTR [rdi], al
	add rdi, 1
244:
	jmp 242f
241:
	movabs rax, -8763994953267261136
	mov QWORD PTR [rdi], rax
	add rdi, 8
	movabs rax, 361134611379847496
	mov QWORD PTR [rdi], rax
	add rdi, 8
	mov eax, 0
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 4
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 64
	mov BYTE PTR [rdi], al
	add rdi, 1
242:
	jmp 240f
239:
	movabs rax, -8763994953267265232
	mov QWORD PTR [rdi], rax
	add rdi, 8
	movabs rax, 360853136403136840
	mov QWORD PTR [rdi], rax
	add rdi, 8
	mov eax, 0
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 4
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 48
	mov BYTE PTR [rdi], al
	add rdi, 1
240:
	jmp 238f
237:
	movabs rax, -8763994953267269328
	mov QWORD PTR [rdi], rax
	add rdi, 8
	movabs rax, 360571661426426184
	mov QWORD PTR [rdi], rax
	add rdi, 8
	mov eax, 0
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 4
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 32
	mov BYTE PTR [rdi], al
	add rdi, 1
238:
	jmp 236f
235:
	movabs rax, -8763994953267270352
	mov QWORD PTR [rdi], rax
	add rdi, 8
	movabs rax, 361416086356558152
	mov QWORD PTR [rdi], rax
	add rdi, 8
	mov eax, 0
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 4
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 28
	mov BYTE PTR [rdi], al
	add rdi, 1
236:
	jmp 234f
233:
	movabs rax, 1020915264011641136
	mov QWORD PTR [rdi], rax
	add rdi, 8
	mov eax, 3
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 2
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 26
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 5
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 0
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 4
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 20
	mov BYTE PTR [rdi], al
	add rdi, 1
234:
	jmp 232f
231:
	movabs rax, -8779195701538054096
	mov QWORD PTR [rdi], rax
	add rdi, 8
	movabs rax, 1412881265952328
	mov QWORD PTR [rdi], rax
	add rdi, 8
	mov eax, 4
	mov BYTE PTR [rdi], al
	add rdi, 1
	mov eax, 16
	mov BYTE PTR [rdi], al
	add rdi, 1
232:
255:
	movzx eax, BYTE PTR [rsi]
	mov BYTE PTR [rdi], al
	add rsi, 1
	add rdi, 1
	sub r9, 1
	jne 255b
	mov eax, 1
	jmp 229f
228:
	xor eax, eax
229:
	jmp 227f
226:
	xor eax, eax
227:
	cmp eax, 0
	je 256f
	mov rdi, rsp
	add rdi, 80
	mov rsi, rsp
	add rsi, 1104
	xor r11d, r11d
	xor edx, edx
	mov rax, rcx
	and rax, 7
	je 258f
260:
	movzx eax, BYTE PTR [rdi+r11*1]
	movzx r10d, BYTE PTR [rsi+r11*1]
	xor rax, r10
	or rdx, rax
	add r11, 1
	cmp r11, rcx
	jne 260b
	jmp 259f
258:
261:
	mov rax, QWORD PTR [rdi+r11*1]
	xor rax, QWORD PTR [rsi+r11*1]
	or rdx, rax
	add r11, 8
	cmp r11, rcx
	jne 261b
259:
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rsp]
	cmp eax, 1
	sbb rax, rax
	xor rax, -1
	and rdx, rax
	mov QWORD PTR [rsp+8], rdx
	mov r8, QWORD PTR [rsp+32]
	mov rdi, r8
	mov r9, QWORD PTR [rsp+40]
	mov rsi, rsp
	add rsi, 80
	add rsi, rcx
	sub rsi, r9
262:
	movzx eax, BYTE PTR [rsi]
	mov BYTE PTR [rdi], al
	add rsi, 1
	add rdi, 1
	sub r9, 1
	jne 262b
	mov eax, 1
	mov rdi, QWORD PTR [rsp+32]
	mov rcx, QWORD PTR [rsp+40]
	mov rdx, QWORD PTR [rsp+8]
	xor r10d, r10d
263:
	movzx eax, BYTE PTR [rdi+r10*1]
	and rax, rdx
	mov BYTE PTR [rdi+r10*1], al
	xor eax, eax
	mov BYTE PTR [rsp+r10*1+80], al
	add r10, 1
	cmp r10, rcx
	jne 263b
	mov rax, rdx
	and rax, 1
	jmp 257f
256:
	mov rdi, QWORD PTR [rsp+32]
	mov rsi, QWORD PTR [rsp+40]
	mov r8, rdi
	mov r10, rsi
	xor eax, eax
264:
	mov BYTE PTR [rdi], al
	add rdi, 1
	sub r10, 1
	jne 264b
257:
	add rsp, 2136
	.cfi_def_cfa_offset 8
	jmp 21f
20:
	mov r8, rdi
	mov r10, rsi
	xor eax, eax
265:
	mov BYTE PTR [rdi], al
	add rdi, 1
	sub r10, 1
	jne 265b
21:
	ret
	.cfi_endproc
	.p2align 6
