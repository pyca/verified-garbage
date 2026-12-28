// The functions of `src/internal/vg_rsa_pkcs1_encode.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_encode:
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
	mov ebx, 2048
	mov eax, 0
	jmp 223f
222:
	mov ebx, 83
	sub eax, 64
223:
	jmp 221f
220:
	mov ebx, 67
	sub eax, 48
221:
	jmp 219f
218:
	mov ebx, 51
	sub eax, 32
219:
	jmp 217f
216:
	mov ebx, 47
	sub eax, 28
217:
	jmp 215f
214:
	mov ebx, 51
	sub eax, 32
215:
	jmp 213f
212:
	mov ebx, 47
	sub eax, 28
213:
	jmp 211f
210:
	mov ebx, 83
	sub eax, 64
211:
	jmp 29f
28:
	mov ebx, 67
	sub eax, 48
29:
	jmp 27f
26:
	mov ebx, 51
	sub eax, 32
27:
	jmp 25f
24:
	mov ebx, 47
	sub eax, 28
25:
	jmp 23f
22:
	mov ebx, 35
	sub eax, 20
23:
	jmp 21f
20:
	mov ebx, 34
	sub eax, 16
21:
	cmp eax, 0
	jne 224f
	mov eax, ebx
	add eax, 11
	cmp ecx, eax
	jb 226f
	mov eax, 0
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 1
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, ecx
	sub eax, ebx
	sub eax, 3
	mov ebx, eax
	mov eax, 255
228:
	mov BYTE PTR [edi], al
	add edi, 1
	sub ebx, 1
	jne 228b
	mov eax, 0
	mov BYTE PTR [edi], al
	add edi, 1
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
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 81
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 13
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 6
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 9
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 96
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 134
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 72
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 1
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 101
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 3
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 2
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 10
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 5
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 0
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 64
	mov BYTE PTR [edi], al
	add edi, 1
	mov edx, 64
252:
	jmp 250f
249:
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 65
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 13
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 6
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 9
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 96
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 134
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 72
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 1
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 101
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 3
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 2
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 9
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 5
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 0
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov edx, 48
250:
	jmp 248f
247:
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 49
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 13
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 6
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 9
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 96
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 134
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 72
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 1
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 101
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 3
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 2
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 8
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 5
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 0
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 32
	mov BYTE PTR [edi], al
	add edi, 1
	mov edx, 32
248:
	jmp 246f
245:
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 45
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 13
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 6
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 9
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 96
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 134
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 72
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 1
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 101
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 3
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 2
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 7
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 5
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 0
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 28
	mov BYTE PTR [edi], al
	add edi, 1
	mov edx, 28
246:
	jmp 244f
243:
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 49
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 13
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 6
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 9
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 96
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 134
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 72
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 1
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 101
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 3
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 2
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 6
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 5
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 0
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 32
	mov BYTE PTR [edi], al
	add edi, 1
	mov edx, 32
244:
	jmp 242f
241:
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 45
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 13
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 6
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 9
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 96
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 134
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 72
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 1
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 101
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 3
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 2
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 5
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 5
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 0
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 28
	mov BYTE PTR [edi], al
	add edi, 1
	mov edx, 28
242:
	jmp 240f
239:
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 81
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 13
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 6
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 9
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 96
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 134
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 72
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 1
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 101
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 3
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 2
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 3
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 5
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 0
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 64
	mov BYTE PTR [edi], al
	add edi, 1
	mov edx, 64
240:
	jmp 238f
237:
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 65
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 13
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 6
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 9
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 96
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 134
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 72
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 1
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 101
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 3
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 2
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 2
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 5
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 0
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov edx, 48
238:
	jmp 236f
235:
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 49
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 13
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 6
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 9
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 96
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 134
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 72
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 1
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 101
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 3
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 2
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 1
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 5
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 0
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 32
	mov BYTE PTR [edi], al
	add edi, 1
	mov edx, 32
236:
	jmp 234f
233:
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 45
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 13
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 6
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 9
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 96
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 134
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 72
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 1
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 101
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 3
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 2
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 5
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 0
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 28
	mov BYTE PTR [edi], al
	add edi, 1
	mov edx, 28
234:
	jmp 232f
231:
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 33
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 9
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 6
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 5
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 43
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 14
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 3
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 2
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 26
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 5
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 0
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 20
	mov BYTE PTR [edi], al
	add edi, 1
	mov edx, 20
232:
	jmp 230f
229:
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 32
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 48
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 12
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 6
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 8
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 42
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 134
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 72
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 134
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 247
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 13
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 2
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 5
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 5
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 0
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 4
	mov BYTE PTR [edi], al
	add edi, 1
	mov eax, 16
	mov BYTE PTR [edi], al
	add edi, 1
	mov edx, 16
230:
253:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi], al
	add esi, 1
	add edi, 1
	sub edx, 1
	jne 253b
	mov eax, 1
	jmp 227f
226:
	mov eax, 0
227:
	jmp 225f
224:
	mov eax, 0
225:
	ret
	.p2align 6
