// The functions of `src/internal/vg_rsa_pkcs1_sign_precomputed_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_sign_precomputed_shared:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 1192
	.cfi_def_cfa_offset 1200
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp+112], rdi
	mov QWORD PTR [rsp+120], rsi
	mov QWORD PTR [rsp+128], rdx
	mov QWORD PTR [rsp+136], rcx
	mov QWORD PTR [rsp+144], r8
	mov QWORD PTR [rsp+152], r9
	mov r8, rsp
	add r8, 160
	mov rdx, QWORD PTR [rsp+1200]
	mov edx, edx
	mov rsi, QWORD PTR [rsp+1208]
	mov r9, QWORD PTR [rsp+1216]
	cmp edx, 0
	je 20f
	cmp edx, 1
	je 22f
	cmp edx, 2
	je 24f
	cmp edx, 3
	je 26f
	cmp edx, 4
	je 28f
	cmp edx, 5
	je 210f
	cmp edx, 6
	je 212f
	cmp edx, 7
	je 214f
	cmp edx, 8
	je 216f
	cmp edx, 9
	je 218f
	cmp edx, 10
	je 220f
	cmp edx, 11
	je 222f
	mov r10d, 2048
	xor r11d, r11d
	jmp 223f
222:
	mov r10d, 83
	mov r11d, 64
223:
	jmp 221f
220:
	mov r10d, 67
	mov r11d, 48
221:
	jmp 219f
218:
	mov r10d, 51
	mov r11d, 32
219:
	jmp 217f
216:
	mov r10d, 47
	mov r11d, 28
217:
	jmp 215f
214:
	mov r10d, 51
	mov r11d, 32
215:
	jmp 213f
212:
	mov r10d, 47
	mov r11d, 28
213:
	jmp 211f
210:
	mov r10d, 83
	mov r11d, 64
211:
	jmp 29f
28:
	mov r10d, 67
	mov r11d, 48
29:
	jmp 27f
26:
	mov r10d, 51
	mov r11d, 32
27:
	jmp 25f
24:
	mov r10d, 47
	mov r11d, 28
25:
	jmp 23f
22:
	mov r10d, 35
	mov r11d, 20
23:
	jmp 21f
20:
	mov r10d, 34
	mov r11d, 16
21:
	cmp r9, r11
	jne 224f
	mov rax, r10
	add rax, 11
	cmp rcx, rax
	jb 226f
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
228:
	mov BYTE PTR [rdi], al
	add rdi, 1
	sub r10, 1
	jne 228b
	mov eax, 0
	mov BYTE PTR [rdi], al
	add rdi, 1
	cmp edx, 0
	je 229f
	cmp edx, 1
	je 231f
	cmp edx, 2
	je 233f
	cmp edx, 3
	je 235f
	cmp edx, 4
	je 237f
	cmp edx, 5
	je 239f
	cmp edx, 6
	je 241f
	cmp edx, 7
	je 243f
	cmp edx, 8
	je 245f
	cmp edx, 9
	je 247f
	cmp edx, 10
	je 249f
	cmp edx, 11
	je 251f
	jmp 252f
251:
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
252:
	jmp 250f
249:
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
250:
	jmp 248f
247:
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
248:
	jmp 246f
245:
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
246:
	jmp 244f
243:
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
244:
	jmp 242f
241:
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
242:
	jmp 240f
239:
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
240:
	jmp 238f
237:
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
238:
	jmp 236f
235:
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
236:
	jmp 234f
233:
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
234:
	jmp 232f
231:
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
232:
	jmp 230f
229:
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
230:
253:
	movzx eax, BYTE PTR [rsi]
	mov BYTE PTR [rdi], al
	add rsi, 1
	add rdi, 1
	sub r9, 1
	jne 253b
	mov eax, 1
	jmp 227f
226:
	xor eax, eax
227:
	jmp 225f
224:
	xor eax, eax
225:
	cmp eax, 0
	je 254f
	mov rdi, QWORD PTR [rsp+112]
	mov rsi, QWORD PTR [rsp+120]
	mov rdx, QWORD PTR [rsp+128]
	mov rcx, QWORD PTR [rsp+136]
	mov r8, QWORD PTR [rsp+144]
	mov r9, QWORD PTR [rsp+152]
	mov rax, rsp
	add rax, 160
	mov QWORD PTR [rsp], rax
	mov QWORD PTR [rsp+8], rcx
	mov rax, QWORD PTR [rsp+1224]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+1232]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+1240]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+1248]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+1256]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+1264]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+1272]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+1280]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+1288]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+1296]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+1304]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+1312]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+1320]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+1328]
	mov QWORD PTR [rsp+120], rax
	call QWORD PTR [rsp+1336]
	mov r11, QWORD PTR [rsp+136]
	xor edx, edx
	mov r10, rsp
	add r10, 160
256:
	mov BYTE PTR [r10], dl
	add r10, 1
	sub r11, 1
	jne 256b
	jmp 255f
254:
	mov rdi, QWORD PTR [rsp+112]
	mov rsi, QWORD PTR [rsp+120]
	mov r8, rdi
	mov r10, rsi
	xor eax, eax
257:
	mov BYTE PTR [rdi], al
	add rdi, 1
	sub r10, 1
	jne 257b
255:
	add rsp, 1192
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
