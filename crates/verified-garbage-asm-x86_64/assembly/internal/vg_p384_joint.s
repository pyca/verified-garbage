// The functions of `src/internal/vg_p384_joint.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_joint:
	mov rax, QWORD PTR [rdi+1888]
	mov QWORD PTR [rdi+4096], rax
	mov rax, QWORD PTR [rdi+1896]
	mov QWORD PTR [rdi+4104], rax
	mov rax, QWORD PTR [rdi+1904]
	mov QWORD PTR [rdi+4112], rax
	mov rax, QWORD PTR [rdi+1912]
	mov QWORD PTR [rdi+4120], rax
	mov rax, QWORD PTR [rdi+1920]
	mov QWORD PTR [rdi+4128], rax
	mov rax, QWORD PTR [rdi+1928]
	mov QWORD PTR [rdi+4136], rax
	mov rax, QWORD PTR [rdi+2128]
	mov QWORD PTR [rdi+4144], rax
	mov rax, QWORD PTR [rdi+2136]
	mov QWORD PTR [rdi+4152], rax
	mov rax, QWORD PTR [rdi+2144]
	mov QWORD PTR [rdi+4160], rax
	mov rax, QWORD PTR [rdi+2152]
	mov QWORD PTR [rdi+4168], rax
	mov rax, QWORD PTR [rdi+2160]
	mov QWORD PTR [rdi+4176], rax
	mov rax, QWORD PTR [rdi+2168]
	mov QWORD PTR [rdi+4184], rax
	mov rax, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+4192], rax
	mov rax, QWORD PTR [rdi+312]
	mov QWORD PTR [rdi+4200], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [rdi+4208], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [rdi+4216], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [rdi+4224], rax
	mov rax, QWORD PTR [rdi+344]
	mov QWORD PTR [rdi+4232], rax
	mov ebx, 1
	mov esi, 1168
	mov edx, 1888
	mov ecx, 1888
	call {vg_p384_mul_mod_p}
	mov esi, 1216
	mov edx, 2128
	mov ecx, 2128
	call {vg_p384_mul_mod_p}
	mov esi, 784
	mov edx, 1216
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov esi, 736
	mov edx, 1888
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov esi, 736
	mov edx, 736
	mov ecx, 736
	call {vg_p384_add}
	mov esi, 736
	mov edx, 736
	mov ecx, 736
	call {vg_p384_add}
	mov esi, 1264
	mov edx, 1168
	mov ecx, 304
	call {vg_p384_sub}
	mov esi, 1312
	mov edx, 1264
	mov ecx, 1264
	call {vg_p384_add}
	mov esi, 1264
	mov edx, 1312
	mov ecx, 1264
	call {vg_p384_add}
	mov esi, 1024
	mov edx, 1264
	mov ecx, 1264
	call {vg_p384_mul_mod_p}
	mov esi, 1024
	mov edx, 1024
	mov ecx, 736
	call {vg_p384_sub}
	mov esi, 1024
	mov edx, 1024
	mov ecx, 736
	call {vg_p384_sub}
	mov esi, 1312
	mov edx, 736
	mov ecx, 1024
	call {vg_p384_sub}
	mov esi, 1072
	mov edx, 1264
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov esi, 784
	mov edx, 784
	mov ecx, 784
	call {vg_p384_add}
	mov esi, 784
	mov edx, 784
	mov ecx, 784
	call {vg_p384_add}
	mov esi, 784
	mov edx, 784
	mov ecx, 784
	call {vg_p384_add}
	mov esi, 1072
	mov edx, 1072
	mov ecx, 784
	call {vg_p384_sub}
	mov esi, 832
	mov edx, 2128
	mov ecx, 2128
	call {vg_p384_add}
20:
	mov esi, 1168
	mov edx, 1024
	mov ecx, 736
	call {vg_p384_sub}
	mov esi, 1216
	mov edx, 1168
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov esi, 832
	mov edx, 832
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov esi, 1024
	mov edx, 1024
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov esi, 1312
	mov edx, 736
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov esi, 1360
	mov edx, 1072
	mov ecx, 784
	call {vg_p384_sub}
	mov esi, 1408
	mov edx, 1360
	mov ecx, 1360
	call {vg_p384_mul_mod_p}
	mov esi, 1264
	mov edx, 1024
	mov ecx, 1312
	call {vg_p384_sub}
	mov esi, 1072
	mov edx, 1072
	mov ecx, 1264
	call {vg_p384_mul_mod_p}
	mov esi, 736
	mov edx, 1408
	mov ecx, 1024
	call {vg_p384_sub}
	mov esi, 736
	mov edx, 736
	mov ecx, 1312
	call {vg_p384_sub}
	mov esi, 784
	mov edx, 1024
	mov ecx, 736
	call {vg_p384_sub}
	mov esi, 784
	mov edx, 1360
	mov ecx, 784
	call {vg_p384_mul_mod_p}
	mov esi, 784
	mov edx, 784
	mov ecx, 1072
	call {vg_p384_sub}
	mov rax, rbx
	mov ecx, 144
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdi+736]
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu xmm1, XMMWORD PTR [rdi+752]
	movdqu XMMWORD PTR [rdx+16], xmm1
	movdqu xmm2, XMMWORD PTR [rdi+768]
	movdqu XMMWORD PTR [rdx+32], xmm2
	movdqu xmm3, XMMWORD PTR [rdi+784]
	movdqu XMMWORD PTR [rdx+48], xmm3
	movdqu xmm4, XMMWORD PTR [rdi+800]
	movdqu XMMWORD PTR [rdx+64], xmm4
	movdqu xmm5, XMMWORD PTR [rdi+816]
	movdqu XMMWORD PTR [rdx+80], xmm5
	movdqu xmm6, XMMWORD PTR [rdi+832]
	movdqu XMMWORD PTR [rdx+96], xmm6
	movdqu xmm7, XMMWORD PTR [rdi+848]
	movdqu XMMWORD PTR [rdx+112], xmm7
	movdqu xmm8, XMMWORD PTR [rdi+864]
	movdqu XMMWORD PTR [rdx+128], xmm8
	add rbx, 1
	cmp rbx, 8
	jb 20b
	mov rax, QWORD PTR [rdi+1024]
	mov QWORD PTR [rdi+5248], rax
	mov rax, QWORD PTR [rdi+1032]
	mov QWORD PTR [rdi+5256], rax
	mov rax, QWORD PTR [rdi+1040]
	mov QWORD PTR [rdi+5264], rax
	mov rax, QWORD PTR [rdi+1048]
	mov QWORD PTR [rdi+5272], rax
	mov rax, QWORD PTR [rdi+1056]
	mov QWORD PTR [rdi+5280], rax
	mov rax, QWORD PTR [rdi+1064]
	mov QWORD PTR [rdi+5288], rax
	mov rax, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+5296], rax
	mov rax, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+5304], rax
	mov rax, QWORD PTR [rdi+1088]
	mov QWORD PTR [rdi+5312], rax
	mov rax, QWORD PTR [rdi+1096]
	mov QWORD PTR [rdi+5320], rax
	mov rax, QWORD PTR [rdi+1104]
	mov QWORD PTR [rdi+5328], rax
	mov rax, QWORD PTR [rdi+1112]
	mov QWORD PTR [rdi+5336], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+5344], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+5352], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+5360], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+5368], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+5376], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+5384], rax
	xor ebx, ebx
21:
	mov rax, rbx
	mov ecx, 144
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx+96]
	movdqu XMMWORD PTR [rdi+1120], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+112]
	movdqu XMMWORD PTR [rdi+1136], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+128]
	movdqu XMMWORD PTR [rdi+1152], xmm2
	mov esi, 1024
	mov edx, 1120
	mov ecx, 1120
	call {vg_p384_mul_mod_p}
	mov esi, 1072
	mov edx, 1024
	mov ecx, 1120
	call {vg_p384_mul_mod_p}
	mov rax, rbx
	mov ecx, 96
	mul rcx
	mov rdx, rdi
	add rdx, 5392
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdi+1024]
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu xmm1, XMMWORD PTR [rdi+1040]
	movdqu XMMWORD PTR [rdx+16], xmm1
	movdqu xmm2, XMMWORD PTR [rdi+1056]
	movdqu XMMWORD PTR [rdx+32], xmm2
	movdqu xmm3, XMMWORD PTR [rdi+1072]
	movdqu XMMWORD PTR [rdx+48], xmm3
	movdqu xmm4, XMMWORD PTR [rdi+1088]
	movdqu XMMWORD PTR [rdx+64], xmm4
	movdqu xmm5, XMMWORD PTR [rdi+1104]
	movdqu XMMWORD PTR [rdx+80], xmm5
	add rbx, 1
	cmp rbx, 8
	jb 21b
	xor eax, eax
	mov QWORD PTR [rdi+736], rax
	mov QWORD PTR [rdi+744], rax
	mov QWORD PTR [rdi+752], rax
	mov QWORD PTR [rdi+760], rax
	mov QWORD PTR [rdi+768], rax
	mov QWORD PTR [rdi+776], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+784], rax
	mov eax, -1
	mov QWORD PTR [rdi+792], rax
	mov eax, 1
	mov QWORD PTR [rdi+800], rax
	xor eax, eax
	mov QWORD PTR [rdi+808], rax
	mov QWORD PTR [rdi+816], rax
	mov QWORD PTR [rdi+824], rax
	xor eax, eax
	mov QWORD PTR [rdi+832], rax
	mov QWORD PTR [rdi+840], rax
	mov QWORD PTR [rdi+848], rax
	mov QWORD PTR [rdi+856], rax
	mov QWORD PTR [rdi+864], rax
	mov QWORD PTR [rdi+872], rax
	mov ebx, 385
22:
	sub rbx, 1
	cmp rbx, 384
	je 23f
	call {vg_p384_double_in}
23:
	movzx r8d, BYTE PTR [rdi+rbx*1+3568]
	test r8, r8
	je 24f
	cmp r8, 128
	jb 25f
	mov eax, 256
	sub rax, r8
	mov r8, rax
	mov rax, r8
	sub rax, 1
	shr rax, 1
	mov ecx, 144
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+1040], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+1056], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+1072], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+1088], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+1104], xmm5
	movdqu xmm6, XMMWORD PTR [rdx+96]
	movdqu XMMWORD PTR [rdi+1120], xmm6
	movdqu xmm7, XMMWORD PTR [rdx+112]
	movdqu XMMWORD PTR [rdi+1136], xmm7
	movdqu xmm8, XMMWORD PTR [rdx+128]
	movdqu XMMWORD PTR [rdi+1152], xmm8
	mov rax, r8
	sub rax, 1
	mov ecx, 48
	mul rcx
	mov rdx, rdi
	add rdx, 5392
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+6160], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+6176], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+6192], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+6208], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+6224], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+6240], xmm5
	mov r8, QWORD PTR [rdi+208]
	mov r9, QWORD PTR [rdi+216]
	mov r10, QWORD PTR [rdi+224]
	mov r11, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+240]
	mov r13, QWORD PTR [rdi+248]
	sub r8, QWORD PTR [rdi+1072]
	sbb r9, QWORD PTR [rdi+1080]
	sbb r10, QWORD PTR [rdi+1088]
	sbb r11, QWORD PTR [rdi+1096]
	sbb r12, QWORD PTR [rdi+1104]
	sbb r13, QWORD PTR [rdi+1112]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1072], r8
	mov QWORD PTR [rdi+1080], r9
	mov QWORD PTR [rdi+1088], r10
	mov QWORD PTR [rdi+1096], r11
	mov QWORD PTR [rdi+1104], r12
	mov QWORD PTR [rdi+1112], r13
	jmp 26f
25:
	mov rax, r8
	sub rax, 1
	shr rax, 1
	mov ecx, 144
	mul rcx
	mov rdx, rdi
	add rdx, 4096
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+1040], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+1056], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+1072], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+1088], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+1104], xmm5
	movdqu xmm6, XMMWORD PTR [rdx+96]
	movdqu XMMWORD PTR [rdi+1120], xmm6
	movdqu xmm7, XMMWORD PTR [rdx+112]
	movdqu XMMWORD PTR [rdi+1136], xmm7
	movdqu xmm8, XMMWORD PTR [rdx+128]
	movdqu XMMWORD PTR [rdi+1152], xmm8
	mov rax, r8
	sub rax, 1
	mov ecx, 48
	mul rcx
	mov rdx, rdi
	add rdx, 5392
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+6160], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+6176], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+6192], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+6208], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+6224], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+6240], xmm5
26:
	call {vg_p384_jac_add_cached}
24:
	movzx r8d, WORD PTR [rdi+rbx*2+6400]
	test r8, r8
	je 27f
	cmp r8, 256
	jb 28f
	mov eax, 65536
	sub rax, r8
	mov r8, rax
	mov rax, r8
	sub rax, 1
	mov ecx, 48
	mul rcx
	lea rdx, {VG_P384_GTAB}
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+1040], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+1056], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+1072], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+1088], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+1104], xmm5
	movabs rax, -4294967295
	mov QWORD PTR [rdi+1120], rax
	mov eax, -1
	mov QWORD PTR [rdi+1128], rax
	mov eax, 1
	mov QWORD PTR [rdi+1136], rax
	xor eax, eax
	mov QWORD PTR [rdi+1144], rax
	mov QWORD PTR [rdi+1152], rax
	mov QWORD PTR [rdi+1160], rax
	mov r8, QWORD PTR [rdi+208]
	mov r9, QWORD PTR [rdi+216]
	mov r10, QWORD PTR [rdi+224]
	mov r11, QWORD PTR [rdi+232]
	mov r12, QWORD PTR [rdi+240]
	mov r13, QWORD PTR [rdi+248]
	sub r8, QWORD PTR [rdi+1072]
	sbb r9, QWORD PTR [rdi+1080]
	sbb r10, QWORD PTR [rdi+1088]
	sbb r11, QWORD PTR [rdi+1096]
	sbb r12, QWORD PTR [rdi+1104]
	sbb r13, QWORD PTR [rdi+1112]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1072], r8
	mov QWORD PTR [rdi+1080], r9
	mov QWORD PTR [rdi+1088], r10
	mov QWORD PTR [rdi+1096], r11
	mov QWORD PTR [rdi+1104], r12
	mov QWORD PTR [rdi+1112], r13
	jmp 29f
28:
	mov rax, r8
	sub rax, 1
	mov ecx, 48
	mul rcx
	lea rdx, {VG_P384_GTAB}
	add rdx, rax
	movdqu xmm0, XMMWORD PTR [rdx]
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu xmm1, XMMWORD PTR [rdx+16]
	movdqu XMMWORD PTR [rdi+1040], xmm1
	movdqu xmm2, XMMWORD PTR [rdx+32]
	movdqu XMMWORD PTR [rdi+1056], xmm2
	movdqu xmm3, XMMWORD PTR [rdx+48]
	movdqu XMMWORD PTR [rdi+1072], xmm3
	movdqu xmm4, XMMWORD PTR [rdx+64]
	movdqu XMMWORD PTR [rdi+1088], xmm4
	movdqu xmm5, XMMWORD PTR [rdx+80]
	movdqu XMMWORD PTR [rdi+1104], xmm5
	movabs rax, -4294967295
	mov QWORD PTR [rdi+1120], rax
	mov eax, -1
	mov QWORD PTR [rdi+1128], rax
	mov eax, 1
	mov QWORD PTR [rdi+1136], rax
	xor eax, eax
	mov QWORD PTR [rdi+1144], rax
	mov QWORD PTR [rdi+1152], rax
	mov QWORD PTR [rdi+1160], rax
29:
	call {vg_p384_jac_add_affine}
27:
	test rbx, rbx
	jne 22b
	ret
	.p2align 6
