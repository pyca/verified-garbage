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
	mov r12, rsi
	mov esi, 1168
	mov edx, 1888
	mov ecx, 1888
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 2128
	mov ecx, 2128
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 784
	mov edx, 1216
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 736
	mov edx, 1888
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+736]
	adc r9, QWORD PTR [rdi+744]
	adc r10, QWORD PTR [rdi+752]
	adc r11, QWORD PTR [rdi+760]
	adc r12, QWORD PTR [rdi+768]
	adc r13, QWORD PTR [rdi+776]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], r9
	mov QWORD PTR [rdi+752], r10
	mov QWORD PTR [rdi+760], r11
	mov QWORD PTR [rdi+768], r12
	mov QWORD PTR [rdi+776], r13
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+736]
	adc r9, QWORD PTR [rdi+744]
	adc r10, QWORD PTR [rdi+752]
	adc r11, QWORD PTR [rdi+760]
	adc r12, QWORD PTR [rdi+768]
	adc r13, QWORD PTR [rdi+776]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], r9
	mov QWORD PTR [rdi+752], r10
	mov QWORD PTR [rdi+760], r11
	mov QWORD PTR [rdi+768], r12
	mov QWORD PTR [rdi+776], r13
	mov r8, QWORD PTR [rdi+1168]
	mov r9, QWORD PTR [rdi+1176]
	mov r10, QWORD PTR [rdi+1184]
	mov r11, QWORD PTR [rdi+1192]
	mov r12, QWORD PTR [rdi+1200]
	mov r13, QWORD PTR [rdi+1208]
	sub r8, QWORD PTR [rdi+304]
	sbb r9, QWORD PTR [rdi+312]
	sbb r10, QWORD PTR [rdi+320]
	sbb r11, QWORD PTR [rdi+328]
	sbb r12, QWORD PTR [rdi+336]
	sbb r13, QWORD PTR [rdi+344]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1264]
	adc r9, QWORD PTR [rdi+1272]
	adc r10, QWORD PTR [rdi+1280]
	adc r11, QWORD PTR [rdi+1288]
	adc r12, QWORD PTR [rdi+1296]
	adc r13, QWORD PTR [rdi+1304]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov r8, QWORD PTR [rdi+1312]
	mov r9, QWORD PTR [rdi+1320]
	mov r10, QWORD PTR [rdi+1328]
	mov r11, QWORD PTR [rdi+1336]
	mov r12, QWORD PTR [rdi+1344]
	mov r13, QWORD PTR [rdi+1352]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1264]
	adc r9, QWORD PTR [rdi+1272]
	adc r10, QWORD PTR [rdi+1280]
	adc r11, QWORD PTR [rdi+1288]
	adc r12, QWORD PTR [rdi+1296]
	adc r13, QWORD PTR [rdi+1304]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov r12, rsi
	mov esi, 1024
	mov edx, 1264
	mov ecx, 1264
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1024]
	mov r9, QWORD PTR [rdi+1032]
	mov r10, QWORD PTR [rdi+1040]
	mov r11, QWORD PTR [rdi+1048]
	mov r12, QWORD PTR [rdi+1056]
	mov r13, QWORD PTR [rdi+1064]
	sub r8, QWORD PTR [rdi+736]
	sbb r9, QWORD PTR [rdi+744]
	sbb r10, QWORD PTR [rdi+752]
	sbb r11, QWORD PTR [rdi+760]
	sbb r12, QWORD PTR [rdi+768]
	sbb r13, QWORD PTR [rdi+776]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1024], r8
	mov QWORD PTR [rdi+1032], r9
	mov QWORD PTR [rdi+1040], r10
	mov QWORD PTR [rdi+1048], r11
	mov QWORD PTR [rdi+1056], r12
	mov QWORD PTR [rdi+1064], r13
	mov r8, QWORD PTR [rdi+1024]
	mov r9, QWORD PTR [rdi+1032]
	mov r10, QWORD PTR [rdi+1040]
	mov r11, QWORD PTR [rdi+1048]
	mov r12, QWORD PTR [rdi+1056]
	mov r13, QWORD PTR [rdi+1064]
	sub r8, QWORD PTR [rdi+736]
	sbb r9, QWORD PTR [rdi+744]
	sbb r10, QWORD PTR [rdi+752]
	sbb r11, QWORD PTR [rdi+760]
	sbb r12, QWORD PTR [rdi+768]
	sbb r13, QWORD PTR [rdi+776]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1024], r8
	mov QWORD PTR [rdi+1032], r9
	mov QWORD PTR [rdi+1040], r10
	mov QWORD PTR [rdi+1048], r11
	mov QWORD PTR [rdi+1056], r12
	mov QWORD PTR [rdi+1064], r13
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1024]
	sbb r9, QWORD PTR [rdi+1032]
	sbb r10, QWORD PTR [rdi+1040]
	sbb r11, QWORD PTR [rdi+1048]
	sbb r12, QWORD PTR [rdi+1056]
	sbb r13, QWORD PTR [rdi+1064]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov r12, rsi
	mov esi, 1072
	mov edx, 1264
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+784]
	mov r9, QWORD PTR [rdi+792]
	mov r10, QWORD PTR [rdi+800]
	mov r11, QWORD PTR [rdi+808]
	mov r12, QWORD PTR [rdi+816]
	mov r13, QWORD PTR [rdi+824]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+784]
	adc r9, QWORD PTR [rdi+792]
	adc r10, QWORD PTR [rdi+800]
	adc r11, QWORD PTR [rdi+808]
	adc r12, QWORD PTR [rdi+816]
	adc r13, QWORD PTR [rdi+824]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], r9
	mov QWORD PTR [rdi+800], r10
	mov QWORD PTR [rdi+808], r11
	mov QWORD PTR [rdi+816], r12
	mov QWORD PTR [rdi+824], r13
	mov r8, QWORD PTR [rdi+784]
	mov r9, QWORD PTR [rdi+792]
	mov r10, QWORD PTR [rdi+800]
	mov r11, QWORD PTR [rdi+808]
	mov r12, QWORD PTR [rdi+816]
	mov r13, QWORD PTR [rdi+824]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+784]
	adc r9, QWORD PTR [rdi+792]
	adc r10, QWORD PTR [rdi+800]
	adc r11, QWORD PTR [rdi+808]
	adc r12, QWORD PTR [rdi+816]
	adc r13, QWORD PTR [rdi+824]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], r9
	mov QWORD PTR [rdi+800], r10
	mov QWORD PTR [rdi+808], r11
	mov QWORD PTR [rdi+816], r12
	mov QWORD PTR [rdi+824], r13
	mov r8, QWORD PTR [rdi+784]
	mov r9, QWORD PTR [rdi+792]
	mov r10, QWORD PTR [rdi+800]
	mov r11, QWORD PTR [rdi+808]
	mov r12, QWORD PTR [rdi+816]
	mov r13, QWORD PTR [rdi+824]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+784]
	adc r9, QWORD PTR [rdi+792]
	adc r10, QWORD PTR [rdi+800]
	adc r11, QWORD PTR [rdi+808]
	adc r12, QWORD PTR [rdi+816]
	adc r13, QWORD PTR [rdi+824]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], r9
	mov QWORD PTR [rdi+800], r10
	mov QWORD PTR [rdi+808], r11
	mov QWORD PTR [rdi+816], r12
	mov QWORD PTR [rdi+824], r13
	mov r8, QWORD PTR [rdi+1072]
	mov r9, QWORD PTR [rdi+1080]
	mov r10, QWORD PTR [rdi+1088]
	mov r11, QWORD PTR [rdi+1096]
	mov r12, QWORD PTR [rdi+1104]
	mov r13, QWORD PTR [rdi+1112]
	sub r8, QWORD PTR [rdi+784]
	sbb r9, QWORD PTR [rdi+792]
	sbb r10, QWORD PTR [rdi+800]
	sbb r11, QWORD PTR [rdi+808]
	sbb r12, QWORD PTR [rdi+816]
	sbb r13, QWORD PTR [rdi+824]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1072], r8
	mov QWORD PTR [rdi+1080], r9
	mov QWORD PTR [rdi+1088], r10
	mov QWORD PTR [rdi+1096], r11
	mov QWORD PTR [rdi+1104], r12
	mov QWORD PTR [rdi+1112], r13
	mov r8, QWORD PTR [rdi+2128]
	mov r9, QWORD PTR [rdi+2136]
	mov r10, QWORD PTR [rdi+2144]
	mov r11, QWORD PTR [rdi+2152]
	mov r12, QWORD PTR [rdi+2160]
	mov r13, QWORD PTR [rdi+2168]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+2128]
	adc r9, QWORD PTR [rdi+2136]
	adc r10, QWORD PTR [rdi+2144]
	adc r11, QWORD PTR [rdi+2152]
	adc r12, QWORD PTR [rdi+2160]
	adc r13, QWORD PTR [rdi+2168]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
20:
	mov r8, QWORD PTR [rdi+1024]
	mov r9, QWORD PTR [rdi+1032]
	mov r10, QWORD PTR [rdi+1040]
	mov r11, QWORD PTR [rdi+1048]
	mov r12, QWORD PTR [rdi+1056]
	mov r13, QWORD PTR [rdi+1064]
	sub r8, QWORD PTR [rdi+736]
	sbb r9, QWORD PTR [rdi+744]
	sbb r10, QWORD PTR [rdi+752]
	sbb r11, QWORD PTR [rdi+760]
	sbb r12, QWORD PTR [rdi+768]
	sbb r13, QWORD PTR [rdi+776]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1168], r8
	mov QWORD PTR [rdi+1176], r9
	mov QWORD PTR [rdi+1184], r10
	mov QWORD PTR [rdi+1192], r11
	mov QWORD PTR [rdi+1200], r12
	mov QWORD PTR [rdi+1208], r13
	mov r12, rsi
	mov esi, 1216
	mov edx, 1168
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 832
	mov edx, 832
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1024
	mov edx, 1024
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1312
	mov edx, 736
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1072]
	mov r9, QWORD PTR [rdi+1080]
	mov r10, QWORD PTR [rdi+1088]
	mov r11, QWORD PTR [rdi+1096]
	mov r12, QWORD PTR [rdi+1104]
	mov r13, QWORD PTR [rdi+1112]
	sub r8, QWORD PTR [rdi+784]
	sbb r9, QWORD PTR [rdi+792]
	sbb r10, QWORD PTR [rdi+800]
	sbb r11, QWORD PTR [rdi+808]
	sbb r12, QWORD PTR [rdi+816]
	sbb r13, QWORD PTR [rdi+824]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1360], r8
	mov QWORD PTR [rdi+1368], r9
	mov QWORD PTR [rdi+1376], r10
	mov QWORD PTR [rdi+1384], r11
	mov QWORD PTR [rdi+1392], r12
	mov QWORD PTR [rdi+1400], r13
	mov r12, rsi
	mov esi, 1408
	mov edx, 1360
	mov ecx, 1360
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1024]
	mov r9, QWORD PTR [rdi+1032]
	mov r10, QWORD PTR [rdi+1040]
	mov r11, QWORD PTR [rdi+1048]
	mov r12, QWORD PTR [rdi+1056]
	mov r13, QWORD PTR [rdi+1064]
	sub r8, QWORD PTR [rdi+1312]
	sbb r9, QWORD PTR [rdi+1320]
	sbb r10, QWORD PTR [rdi+1328]
	sbb r11, QWORD PTR [rdi+1336]
	sbb r12, QWORD PTR [rdi+1344]
	sbb r13, QWORD PTR [rdi+1352]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov r12, rsi
	mov esi, 1072
	mov edx, 1072
	mov ecx, 1264
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1408]
	mov r9, QWORD PTR [rdi+1416]
	mov r10, QWORD PTR [rdi+1424]
	mov r11, QWORD PTR [rdi+1432]
	mov r12, QWORD PTR [rdi+1440]
	mov r13, QWORD PTR [rdi+1448]
	sub r8, QWORD PTR [rdi+1024]
	sbb r9, QWORD PTR [rdi+1032]
	sbb r10, QWORD PTR [rdi+1040]
	sbb r11, QWORD PTR [rdi+1048]
	sbb r12, QWORD PTR [rdi+1056]
	sbb r13, QWORD PTR [rdi+1064]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], r9
	mov QWORD PTR [rdi+752], r10
	mov QWORD PTR [rdi+760], r11
	mov QWORD PTR [rdi+768], r12
	mov QWORD PTR [rdi+776], r13
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1312]
	sbb r9, QWORD PTR [rdi+1320]
	sbb r10, QWORD PTR [rdi+1328]
	sbb r11, QWORD PTR [rdi+1336]
	sbb r12, QWORD PTR [rdi+1344]
	sbb r13, QWORD PTR [rdi+1352]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], r9
	mov QWORD PTR [rdi+752], r10
	mov QWORD PTR [rdi+760], r11
	mov QWORD PTR [rdi+768], r12
	mov QWORD PTR [rdi+776], r13
	mov r8, QWORD PTR [rdi+1024]
	mov r9, QWORD PTR [rdi+1032]
	mov r10, QWORD PTR [rdi+1040]
	mov r11, QWORD PTR [rdi+1048]
	mov r12, QWORD PTR [rdi+1056]
	mov r13, QWORD PTR [rdi+1064]
	sub r8, QWORD PTR [rdi+736]
	sbb r9, QWORD PTR [rdi+744]
	sbb r10, QWORD PTR [rdi+752]
	sbb r11, QWORD PTR [rdi+760]
	sbb r12, QWORD PTR [rdi+768]
	sbb r13, QWORD PTR [rdi+776]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], r9
	mov QWORD PTR [rdi+800], r10
	mov QWORD PTR [rdi+808], r11
	mov QWORD PTR [rdi+816], r12
	mov QWORD PTR [rdi+824], r13
	mov r12, rsi
	mov esi, 784
	mov edx, 1360
	mov ecx, 784
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+784]
	mov r9, QWORD PTR [rdi+792]
	mov r10, QWORD PTR [rdi+800]
	mov r11, QWORD PTR [rdi+808]
	mov r12, QWORD PTR [rdi+816]
	mov r13, QWORD PTR [rdi+824]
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], r9
	mov QWORD PTR [rdi+800], r10
	mov QWORD PTR [rdi+808], r11
	mov QWORD PTR [rdi+816], r12
	mov QWORD PTR [rdi+824], r13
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
	mov r12, rsi
	mov esi, 1024
	mov edx, 1120
	mov ecx, 1120
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1072
	mov edx, 1024
	mov ecx, 1120
	call {vg_p384_mul_mod_p}
	mov rsi, r12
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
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
	mov rdx, QWORD PTR [rdi+832]
	or rdx, QWORD PTR [rdi+840]
	or rdx, QWORD PTR [rdi+848]
	or rdx, QWORD PTR [rdi+856]
	or rdx, QWORD PTR [rdi+864]
	or rdx, QWORD PTR [rdi+872]
	test rdx, rdx
	je 27f
	mov rdx, QWORD PTR [rdi+1120]
	or rdx, QWORD PTR [rdi+1128]
	or rdx, QWORD PTR [rdi+1136]
	or rdx, QWORD PTR [rdi+1144]
	or rdx, QWORD PTR [rdi+1152]
	or rdx, QWORD PTR [rdi+1160]
	test rdx, rdx
	je 29f
	mov r12, rsi
	mov esi, 976
	mov edx, 832
	mov ecx, 1120
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1264
	mov edx, 736
	mov ecx, 6160
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1312
	mov edx, 1024
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1360
	mov edx, 784
	mov ecx, 6208
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1408
	mov edx, 1072
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1408
	mov edx, 1408
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1312]
	mov r9, QWORD PTR [rdi+1320]
	mov r10, QWORD PTR [rdi+1328]
	mov r11, QWORD PTR [rdi+1336]
	mov r12, QWORD PTR [rdi+1344]
	mov r13, QWORD PTR [rdi+1352]
	sub r8, QWORD PTR [rdi+1264]
	sbb r9, QWORD PTR [rdi+1272]
	sbb r10, QWORD PTR [rdi+1280]
	sbb r11, QWORD PTR [rdi+1288]
	sbb r12, QWORD PTR [rdi+1296]
	sbb r13, QWORD PTR [rdi+1304]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov r8, QWORD PTR [rdi+1408]
	mov r9, QWORD PTR [rdi+1416]
	mov r10, QWORD PTR [rdi+1424]
	mov r11, QWORD PTR [rdi+1432]
	mov r12, QWORD PTR [rdi+1440]
	mov r13, QWORD PTR [rdi+1448]
	sub r8, QWORD PTR [rdi+1360]
	sbb r9, QWORD PTR [rdi+1368]
	sbb r10, QWORD PTR [rdi+1376]
	sbb r11, QWORD PTR [rdi+1384]
	sbb r12, QWORD PTR [rdi+1392]
	sbb r13, QWORD PTR [rdi+1400]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov rdx, QWORD PTR [rdi+1312]
	or rdx, QWORD PTR [rdi+1320]
	or rdx, QWORD PTR [rdi+1328]
	or rdx, QWORD PTR [rdi+1336]
	or rdx, QWORD PTR [rdi+1344]
	or rdx, QWORD PTR [rdi+1352]
	test rdx, rdx
	je 211f
	mov r12, rsi
	mov esi, 1168
	mov edx, 1312
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 1168
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1264
	mov edx, 1264
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 1408
	mov ecx, 1408
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+1216]
	sbb r9, QWORD PTR [rdi+1224]
	sbb r10, QWORD PTR [rdi+1232]
	sbb r11, QWORD PTR [rdi+1240]
	sbb r12, QWORD PTR [rdi+1248]
	sbb r13, QWORD PTR [rdi+1256]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+1264]
	sbb r9, QWORD PTR [rdi+1272]
	sbb r10, QWORD PTR [rdi+1280]
	sbb r11, QWORD PTR [rdi+1288]
	sbb r12, QWORD PTR [rdi+1296]
	sbb r13, QWORD PTR [rdi+1304]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+1264]
	sbb r9, QWORD PTR [rdi+1272]
	sbb r10, QWORD PTR [rdi+1280]
	sbb r11, QWORD PTR [rdi+1288]
	sbb r12, QWORD PTR [rdi+1296]
	sbb r13, QWORD PTR [rdi+1304]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	sub r8, QWORD PTR [rdi+880]
	sbb r9, QWORD PTR [rdi+888]
	sbb r10, QWORD PTR [rdi+896]
	sbb r11, QWORD PTR [rdi+904]
	sbb r12, QWORD PTR [rdi+912]
	sbb r13, QWORD PTR [rdi+920]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], r9
	mov QWORD PTR [rdi+944], r10
	mov QWORD PTR [rdi+952], r11
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov r12, rsi
	mov esi, 928
	mov edx, 1408
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+928]
	mov r9, QWORD PTR [rdi+936]
	mov r10, QWORD PTR [rdi+944]
	mov r11, QWORD PTR [rdi+952]
	mov r12, QWORD PTR [rdi+960]
	mov r13, QWORD PTR [rdi+968]
	sub r8, QWORD PTR [rdi+1360]
	sbb r9, QWORD PTR [rdi+1368]
	sbb r10, QWORD PTR [rdi+1376]
	sbb r11, QWORD PTR [rdi+1384]
	sbb r12, QWORD PTR [rdi+1392]
	sbb r13, QWORD PTR [rdi+1400]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], r9
	mov QWORD PTR [rdi+944], r10
	mov QWORD PTR [rdi+952], r11
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov r12, rsi
	mov esi, 976
	mov edx, 976
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	jmp 212f
211:
	mov rdx, QWORD PTR [rdi+1408]
	or rdx, QWORD PTR [rdi+1416]
	or rdx, QWORD PTR [rdi+1424]
	or rdx, QWORD PTR [rdi+1432]
	or rdx, QWORD PTR [rdi+1440]
	or rdx, QWORD PTR [rdi+1448]
	test rdx, rdx
	je 213f
	xor eax, eax
	mov QWORD PTR [rdi+880], rax
	mov QWORD PTR [rdi+888], rax
	mov QWORD PTR [rdi+896], rax
	mov QWORD PTR [rdi+904], rax
	mov QWORD PTR [rdi+912], rax
	mov QWORD PTR [rdi+920], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+928], rax
	mov eax, -1
	mov QWORD PTR [rdi+936], rax
	mov eax, 1
	mov QWORD PTR [rdi+944], rax
	xor eax, eax
	mov QWORD PTR [rdi+952], rax
	mov QWORD PTR [rdi+960], rax
	mov QWORD PTR [rdi+968], rax
	xor eax, eax
	mov QWORD PTR [rdi+976], rax
	mov QWORD PTR [rdi+984], rax
	mov QWORD PTR [rdi+992], rax
	mov QWORD PTR [rdi+1000], rax
	mov QWORD PTR [rdi+1008], rax
	mov QWORD PTR [rdi+1016], rax
	jmp 214f
213:
	mov r12, rsi
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 784
	mov ecx, 784
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1216]
	mov r9, QWORD PTR [rdi+1224]
	mov r10, QWORD PTR [rdi+1232]
	mov r11, QWORD PTR [rdi+1240]
	mov r12, QWORD PTR [rdi+1248]
	mov r13, QWORD PTR [rdi+1256]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1216]
	adc r9, QWORD PTR [rdi+1224]
	adc r10, QWORD PTR [rdi+1232]
	adc r11, QWORD PTR [rdi+1240]
	adc r12, QWORD PTR [rdi+1248]
	adc r13, QWORD PTR [rdi+1256]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1216], r8
	mov QWORD PTR [rdi+1224], r9
	mov QWORD PTR [rdi+1232], r10
	mov QWORD PTR [rdi+1240], r11
	mov QWORD PTR [rdi+1248], r12
	mov QWORD PTR [rdi+1256], r13
	mov r12, rsi
	mov esi, 1264
	mov edx, 736
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1168]
	sbb r9, QWORD PTR [rdi+1176]
	sbb r10, QWORD PTR [rdi+1184]
	sbb r11, QWORD PTR [rdi+1192]
	sbb r12, QWORD PTR [rdi+1200]
	sbb r13, QWORD PTR [rdi+1208]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1168]
	adc r9, QWORD PTR [rdi+1176]
	adc r10, QWORD PTR [rdi+1184]
	adc r11, QWORD PTR [rdi+1192]
	adc r12, QWORD PTR [rdi+1200]
	adc r13, QWORD PTR [rdi+1208]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r12, rsi
	mov esi, 1312
	mov edx, 1312
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1312]
	mov r9, QWORD PTR [rdi+1320]
	mov r10, QWORD PTR [rdi+1328]
	mov r11, QWORD PTR [rdi+1336]
	mov r12, QWORD PTR [rdi+1344]
	mov r13, QWORD PTR [rdi+1352]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1312]
	adc r9, QWORD PTR [rdi+1320]
	adc r10, QWORD PTR [rdi+1328]
	adc r11, QWORD PTR [rdi+1336]
	adc r12, QWORD PTR [rdi+1344]
	adc r13, QWORD PTR [rdi+1352]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1312]
	adc r9, QWORD PTR [rdi+1320]
	adc r10, QWORD PTR [rdi+1328]
	adc r11, QWORD PTR [rdi+1336]
	adc r12, QWORD PTR [rdi+1344]
	adc r13, QWORD PTR [rdi+1352]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1264]
	adc r9, QWORD PTR [rdi+1272]
	adc r10, QWORD PTR [rdi+1280]
	adc r11, QWORD PTR [rdi+1288]
	adc r12, QWORD PTR [rdi+1296]
	adc r13, QWORD PTR [rdi+1304]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov r12, rsi
	mov esi, 976
	mov edx, 784
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+976]
	mov r9, QWORD PTR [rdi+984]
	mov r10, QWORD PTR [rdi+992]
	mov r11, QWORD PTR [rdi+1000]
	mov r12, QWORD PTR [rdi+1008]
	mov r13, QWORD PTR [rdi+1016]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+976]
	adc r9, QWORD PTR [rdi+984]
	adc r10, QWORD PTR [rdi+992]
	adc r11, QWORD PTR [rdi+1000]
	adc r12, QWORD PTR [rdi+1008]
	adc r13, QWORD PTR [rdi+1016]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+976], r8
	mov QWORD PTR [rdi+984], r9
	mov QWORD PTR [rdi+992], r10
	mov QWORD PTR [rdi+1000], r11
	mov QWORD PTR [rdi+1008], r12
	mov QWORD PTR [rdi+1016], r13
	mov r12, rsi
	mov esi, 880
	mov edx, 1312
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+1264]
	sbb r9, QWORD PTR [rdi+1272]
	sbb r10, QWORD PTR [rdi+1280]
	sbb r11, QWORD PTR [rdi+1288]
	sbb r12, QWORD PTR [rdi+1296]
	sbb r13, QWORD PTR [rdi+1304]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+1264]
	sbb r9, QWORD PTR [rdi+1272]
	sbb r10, QWORD PTR [rdi+1280]
	sbb r11, QWORD PTR [rdi+1288]
	sbb r12, QWORD PTR [rdi+1296]
	sbb r13, QWORD PTR [rdi+1304]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	sub r8, QWORD PTR [rdi+880]
	sbb r9, QWORD PTR [rdi+888]
	sbb r10, QWORD PTR [rdi+896]
	sbb r11, QWORD PTR [rdi+904]
	sbb r12, QWORD PTR [rdi+912]
	sbb r13, QWORD PTR [rdi+920]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], r9
	mov QWORD PTR [rdi+944], r10
	mov QWORD PTR [rdi+952], r11
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov r12, rsi
	mov esi, 928
	mov edx, 1312
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 1216
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1216]
	mov r9, QWORD PTR [rdi+1224]
	mov r10, QWORD PTR [rdi+1232]
	mov r11, QWORD PTR [rdi+1240]
	mov r12, QWORD PTR [rdi+1248]
	mov r13, QWORD PTR [rdi+1256]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1216]
	adc r9, QWORD PTR [rdi+1224]
	adc r10, QWORD PTR [rdi+1232]
	adc r11, QWORD PTR [rdi+1240]
	adc r12, QWORD PTR [rdi+1248]
	adc r13, QWORD PTR [rdi+1256]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1216], r8
	mov QWORD PTR [rdi+1224], r9
	mov QWORD PTR [rdi+1232], r10
	mov QWORD PTR [rdi+1240], r11
	mov QWORD PTR [rdi+1248], r12
	mov QWORD PTR [rdi+1256], r13
	mov r8, QWORD PTR [rdi+928]
	mov r9, QWORD PTR [rdi+936]
	mov r10, QWORD PTR [rdi+944]
	mov r11, QWORD PTR [rdi+952]
	mov r12, QWORD PTR [rdi+960]
	mov r13, QWORD PTR [rdi+968]
	sub r8, QWORD PTR [rdi+1216]
	sbb r9, QWORD PTR [rdi+1224]
	sbb r10, QWORD PTR [rdi+1232]
	sbb r11, QWORD PTR [rdi+1240]
	sbb r12, QWORD PTR [rdi+1248]
	sbb r13, QWORD PTR [rdi+1256]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], r9
	mov QWORD PTR [rdi+944], r10
	mov QWORD PTR [rdi+952], r11
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
214:
212:
	jmp 210f
29:
	mov rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+768]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+776]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+976], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+984], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+992], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+1000], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+1008], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+1016], rax
210:
	jmp 28f
27:
	mov rax, QWORD PTR [rdi+1024]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+1032]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+1040]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+1048]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+1056]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+1064]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+1088]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+1096]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+1104]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+1112]
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+1120]
	mov QWORD PTR [rdi+976], rax
	mov rax, QWORD PTR [rdi+1128]
	mov QWORD PTR [rdi+984], rax
	mov rax, QWORD PTR [rdi+1136]
	mov QWORD PTR [rdi+992], rax
	mov rax, QWORD PTR [rdi+1144]
	mov QWORD PTR [rdi+1000], rax
	mov rax, QWORD PTR [rdi+1152]
	mov QWORD PTR [rdi+1008], rax
	mov rax, QWORD PTR [rdi+1160]
	mov QWORD PTR [rdi+1016], rax
28:
	mov rax, QWORD PTR [rdi+880]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+888]
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+896]
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+904]
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+912]
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+920]
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+928]
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+936]
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+944]
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+952]
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+960]
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+968]
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+976]
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+984]
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+992]
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+1000]
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+1008]
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+1016]
	mov QWORD PTR [rdi+872], rax
24:
	movzx r8d, WORD PTR [rdi+rbx*2+6400]
	test r8, r8
	je 215f
	cmp r8, 256
	jb 216f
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
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1072], r8
	mov QWORD PTR [rdi+1080], r9
	mov QWORD PTR [rdi+1088], r10
	mov QWORD PTR [rdi+1096], r11
	mov QWORD PTR [rdi+1104], r12
	mov QWORD PTR [rdi+1112], r13
	jmp 217f
216:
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
217:
	mov rdx, QWORD PTR [rdi+832]
	or rdx, QWORD PTR [rdi+840]
	or rdx, QWORD PTR [rdi+848]
	or rdx, QWORD PTR [rdi+856]
	or rdx, QWORD PTR [rdi+864]
	or rdx, QWORD PTR [rdi+872]
	test rdx, rdx
	je 218f
	mov rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+1264], rax
	mov rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+1272], rax
	mov rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+1280], rax
	mov rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+1288], rax
	mov rax, QWORD PTR [rdi+768]
	mov QWORD PTR [rdi+1296], rax
	mov rax, QWORD PTR [rdi+776]
	mov QWORD PTR [rdi+1304], rax
	mov rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+976], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+984], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+992], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+1000], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [rdi+1008], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [rdi+1016], rax
	mov r12, rsi
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1312
	mov edx, 1024
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1408
	mov edx, 1072
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1408
	mov edx, 1408
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1312]
	mov r9, QWORD PTR [rdi+1320]
	mov r10, QWORD PTR [rdi+1328]
	mov r11, QWORD PTR [rdi+1336]
	mov r12, QWORD PTR [rdi+1344]
	mov r13, QWORD PTR [rdi+1352]
	sub r8, QWORD PTR [rdi+1264]
	sbb r9, QWORD PTR [rdi+1272]
	sbb r10, QWORD PTR [rdi+1280]
	sbb r11, QWORD PTR [rdi+1288]
	sbb r12, QWORD PTR [rdi+1296]
	sbb r13, QWORD PTR [rdi+1304]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov r8, QWORD PTR [rdi+1408]
	mov r9, QWORD PTR [rdi+1416]
	mov r10, QWORD PTR [rdi+1424]
	mov r11, QWORD PTR [rdi+1432]
	mov r12, QWORD PTR [rdi+1440]
	mov r13, QWORD PTR [rdi+1448]
	sub r8, QWORD PTR [rdi+1360]
	sbb r9, QWORD PTR [rdi+1368]
	sbb r10, QWORD PTR [rdi+1376]
	sbb r11, QWORD PTR [rdi+1384]
	sbb r12, QWORD PTR [rdi+1392]
	sbb r13, QWORD PTR [rdi+1400]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov rdx, QWORD PTR [rdi+1312]
	or rdx, QWORD PTR [rdi+1320]
	or rdx, QWORD PTR [rdi+1328]
	or rdx, QWORD PTR [rdi+1336]
	or rdx, QWORD PTR [rdi+1344]
	or rdx, QWORD PTR [rdi+1352]
	test rdx, rdx
	je 220f
	mov r12, rsi
	mov esi, 1168
	mov edx, 1312
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 1168
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1264
	mov edx, 1264
	mov ecx, 1168
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 880
	mov edx, 1408
	mov ecx, 1408
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+1216]
	sbb r9, QWORD PTR [rdi+1224]
	sbb r10, QWORD PTR [rdi+1232]
	sbb r11, QWORD PTR [rdi+1240]
	sbb r12, QWORD PTR [rdi+1248]
	sbb r13, QWORD PTR [rdi+1256]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+1264]
	sbb r9, QWORD PTR [rdi+1272]
	sbb r10, QWORD PTR [rdi+1280]
	sbb r11, QWORD PTR [rdi+1288]
	sbb r12, QWORD PTR [rdi+1296]
	sbb r13, QWORD PTR [rdi+1304]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+1264]
	sbb r9, QWORD PTR [rdi+1272]
	sbb r10, QWORD PTR [rdi+1280]
	sbb r11, QWORD PTR [rdi+1288]
	sbb r12, QWORD PTR [rdi+1296]
	sbb r13, QWORD PTR [rdi+1304]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	sub r8, QWORD PTR [rdi+880]
	sbb r9, QWORD PTR [rdi+888]
	sbb r10, QWORD PTR [rdi+896]
	sbb r11, QWORD PTR [rdi+904]
	sbb r12, QWORD PTR [rdi+912]
	sbb r13, QWORD PTR [rdi+920]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], r9
	mov QWORD PTR [rdi+944], r10
	mov QWORD PTR [rdi+952], r11
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov r12, rsi
	mov esi, 928
	mov edx, 1408
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+928]
	mov r9, QWORD PTR [rdi+936]
	mov r10, QWORD PTR [rdi+944]
	mov r11, QWORD PTR [rdi+952]
	mov r12, QWORD PTR [rdi+960]
	mov r13, QWORD PTR [rdi+968]
	sub r8, QWORD PTR [rdi+1360]
	sbb r9, QWORD PTR [rdi+1368]
	sbb r10, QWORD PTR [rdi+1376]
	sbb r11, QWORD PTR [rdi+1384]
	sbb r12, QWORD PTR [rdi+1392]
	sbb r13, QWORD PTR [rdi+1400]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], r9
	mov QWORD PTR [rdi+944], r10
	mov QWORD PTR [rdi+952], r11
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov r12, rsi
	mov esi, 976
	mov edx, 976
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	jmp 221f
220:
	mov rdx, QWORD PTR [rdi+1408]
	or rdx, QWORD PTR [rdi+1416]
	or rdx, QWORD PTR [rdi+1424]
	or rdx, QWORD PTR [rdi+1432]
	or rdx, QWORD PTR [rdi+1440]
	or rdx, QWORD PTR [rdi+1448]
	test rdx, rdx
	je 222f
	xor eax, eax
	mov QWORD PTR [rdi+880], rax
	mov QWORD PTR [rdi+888], rax
	mov QWORD PTR [rdi+896], rax
	mov QWORD PTR [rdi+904], rax
	mov QWORD PTR [rdi+912], rax
	mov QWORD PTR [rdi+920], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+928], rax
	mov eax, -1
	mov QWORD PTR [rdi+936], rax
	mov eax, 1
	mov QWORD PTR [rdi+944], rax
	xor eax, eax
	mov QWORD PTR [rdi+952], rax
	mov QWORD PTR [rdi+960], rax
	mov QWORD PTR [rdi+968], rax
	xor eax, eax
	mov QWORD PTR [rdi+976], rax
	mov QWORD PTR [rdi+984], rax
	mov QWORD PTR [rdi+992], rax
	mov QWORD PTR [rdi+1000], rax
	mov QWORD PTR [rdi+1008], rax
	mov QWORD PTR [rdi+1016], rax
	jmp 223f
222:
	mov r12, rsi
	mov esi, 1168
	mov edx, 832
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 784
	mov ecx, 784
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1216]
	mov r9, QWORD PTR [rdi+1224]
	mov r10, QWORD PTR [rdi+1232]
	mov r11, QWORD PTR [rdi+1240]
	mov r12, QWORD PTR [rdi+1248]
	mov r13, QWORD PTR [rdi+1256]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1216]
	adc r9, QWORD PTR [rdi+1224]
	adc r10, QWORD PTR [rdi+1232]
	adc r11, QWORD PTR [rdi+1240]
	adc r12, QWORD PTR [rdi+1248]
	adc r13, QWORD PTR [rdi+1256]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1216], r8
	mov QWORD PTR [rdi+1224], r9
	mov QWORD PTR [rdi+1232], r10
	mov QWORD PTR [rdi+1240], r11
	mov QWORD PTR [rdi+1248], r12
	mov QWORD PTR [rdi+1256], r13
	mov r12, rsi
	mov esi, 1264
	mov edx, 736
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	sub r8, QWORD PTR [rdi+1168]
	sbb r9, QWORD PTR [rdi+1176]
	sbb r10, QWORD PTR [rdi+1184]
	sbb r11, QWORD PTR [rdi+1192]
	sbb r12, QWORD PTR [rdi+1200]
	sbb r13, QWORD PTR [rdi+1208]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov r8, QWORD PTR [rdi+736]
	mov r9, QWORD PTR [rdi+744]
	mov r10, QWORD PTR [rdi+752]
	mov r11, QWORD PTR [rdi+760]
	mov r12, QWORD PTR [rdi+768]
	mov r13, QWORD PTR [rdi+776]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1168]
	adc r9, QWORD PTR [rdi+1176]
	adc r10, QWORD PTR [rdi+1184]
	adc r11, QWORD PTR [rdi+1192]
	adc r12, QWORD PTR [rdi+1200]
	adc r13, QWORD PTR [rdi+1208]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r12, rsi
	mov esi, 1312
	mov edx, 1312
	mov ecx, 880
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1312]
	mov r9, QWORD PTR [rdi+1320]
	mov r10, QWORD PTR [rdi+1328]
	mov r11, QWORD PTR [rdi+1336]
	mov r12, QWORD PTR [rdi+1344]
	mov r13, QWORD PTR [rdi+1352]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1312]
	adc r9, QWORD PTR [rdi+1320]
	adc r10, QWORD PTR [rdi+1328]
	adc r11, QWORD PTR [rdi+1336]
	adc r12, QWORD PTR [rdi+1344]
	adc r13, QWORD PTR [rdi+1352]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1312]
	adc r9, QWORD PTR [rdi+1320]
	adc r10, QWORD PTR [rdi+1328]
	adc r11, QWORD PTR [rdi+1336]
	adc r12, QWORD PTR [rdi+1344]
	adc r13, QWORD PTR [rdi+1352]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1312], r8
	mov QWORD PTR [rdi+1320], r9
	mov QWORD PTR [rdi+1328], r10
	mov QWORD PTR [rdi+1336], r11
	mov QWORD PTR [rdi+1344], r12
	mov QWORD PTR [rdi+1352], r13
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1264]
	adc r9, QWORD PTR [rdi+1272]
	adc r10, QWORD PTR [rdi+1280]
	adc r11, QWORD PTR [rdi+1288]
	adc r12, QWORD PTR [rdi+1296]
	adc r13, QWORD PTR [rdi+1304]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1264], r8
	mov QWORD PTR [rdi+1272], r9
	mov QWORD PTR [rdi+1280], r10
	mov QWORD PTR [rdi+1288], r11
	mov QWORD PTR [rdi+1296], r12
	mov QWORD PTR [rdi+1304], r13
	mov r12, rsi
	mov esi, 976
	mov edx, 784
	mov ecx, 832
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+976]
	mov r9, QWORD PTR [rdi+984]
	mov r10, QWORD PTR [rdi+992]
	mov r11, QWORD PTR [rdi+1000]
	mov r12, QWORD PTR [rdi+1008]
	mov r13, QWORD PTR [rdi+1016]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+976]
	adc r9, QWORD PTR [rdi+984]
	adc r10, QWORD PTR [rdi+992]
	adc r11, QWORD PTR [rdi+1000]
	adc r12, QWORD PTR [rdi+1008]
	adc r13, QWORD PTR [rdi+1016]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+976], r8
	mov QWORD PTR [rdi+984], r9
	mov QWORD PTR [rdi+992], r10
	mov QWORD PTR [rdi+1000], r11
	mov QWORD PTR [rdi+1008], r12
	mov QWORD PTR [rdi+1016], r13
	mov r12, rsi
	mov esi, 880
	mov edx, 1312
	mov ecx, 1312
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+1264]
	sbb r9, QWORD PTR [rdi+1272]
	sbb r10, QWORD PTR [rdi+1280]
	sbb r11, QWORD PTR [rdi+1288]
	sbb r12, QWORD PTR [rdi+1296]
	sbb r13, QWORD PTR [rdi+1304]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r8, QWORD PTR [rdi+880]
	mov r9, QWORD PTR [rdi+888]
	mov r10, QWORD PTR [rdi+896]
	mov r11, QWORD PTR [rdi+904]
	mov r12, QWORD PTR [rdi+912]
	mov r13, QWORD PTR [rdi+920]
	sub r8, QWORD PTR [rdi+1264]
	sbb r9, QWORD PTR [rdi+1272]
	sbb r10, QWORD PTR [rdi+1280]
	sbb r11, QWORD PTR [rdi+1288]
	sbb r12, QWORD PTR [rdi+1296]
	sbb r13, QWORD PTR [rdi+1304]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	mov QWORD PTR [rdi+896], r10
	mov QWORD PTR [rdi+904], r11
	mov QWORD PTR [rdi+912], r12
	mov QWORD PTR [rdi+920], r13
	mov r8, QWORD PTR [rdi+1264]
	mov r9, QWORD PTR [rdi+1272]
	mov r10, QWORD PTR [rdi+1280]
	mov r11, QWORD PTR [rdi+1288]
	mov r12, QWORD PTR [rdi+1296]
	mov r13, QWORD PTR [rdi+1304]
	sub r8, QWORD PTR [rdi+880]
	sbb r9, QWORD PTR [rdi+888]
	sbb r10, QWORD PTR [rdi+896]
	sbb r11, QWORD PTR [rdi+904]
	sbb r12, QWORD PTR [rdi+912]
	sbb r13, QWORD PTR [rdi+920]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], r9
	mov QWORD PTR [rdi+944], r10
	mov QWORD PTR [rdi+952], r11
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
	mov r12, rsi
	mov esi, 928
	mov edx, 1312
	mov ecx, 928
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 1216
	mov ecx, 1216
	call {vg_p384_mul_mod_p}
	mov rsi, r12
	mov r8, QWORD PTR [rdi+1216]
	mov r9, QWORD PTR [rdi+1224]
	mov r10, QWORD PTR [rdi+1232]
	mov r11, QWORD PTR [rdi+1240]
	mov r12, QWORD PTR [rdi+1248]
	mov r13, QWORD PTR [rdi+1256]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+1216]
	adc r9, QWORD PTR [rdi+1224]
	adc r10, QWORD PTR [rdi+1232]
	adc r11, QWORD PTR [rdi+1240]
	adc r12, QWORD PTR [rdi+1248]
	adc r13, QWORD PTR [rdi+1256]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+1216], r8
	mov QWORD PTR [rdi+1224], r9
	mov QWORD PTR [rdi+1232], r10
	mov QWORD PTR [rdi+1240], r11
	mov QWORD PTR [rdi+1248], r12
	mov QWORD PTR [rdi+1256], r13
	mov r8, QWORD PTR [rdi+928]
	mov r9, QWORD PTR [rdi+936]
	mov r10, QWORD PTR [rdi+944]
	mov r11, QWORD PTR [rdi+952]
	mov r12, QWORD PTR [rdi+960]
	mov r13, QWORD PTR [rdi+968]
	sub r8, QWORD PTR [rdi+1216]
	sbb r9, QWORD PTR [rdi+1224]
	sbb r10, QWORD PTR [rdi+1232]
	sbb r11, QWORD PTR [rdi+1240]
	sbb r12, QWORD PTR [rdi+1248]
	sbb r13, QWORD PTR [rdi+1256]
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], r9
	mov QWORD PTR [rdi+944], r10
	mov QWORD PTR [rdi+952], r11
	mov QWORD PTR [rdi+960], r12
	mov QWORD PTR [rdi+968], r13
223:
221:
	jmp 219f
218:
	mov rax, QWORD PTR [rdi+1024]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+1032]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+1040]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+1048]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+1056]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+1064]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+1088]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+1096]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+1104]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+1112]
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+1120]
	mov QWORD PTR [rdi+976], rax
	mov rax, QWORD PTR [rdi+1128]
	mov QWORD PTR [rdi+984], rax
	mov rax, QWORD PTR [rdi+1136]
	mov QWORD PTR [rdi+992], rax
	mov rax, QWORD PTR [rdi+1144]
	mov QWORD PTR [rdi+1000], rax
	mov rax, QWORD PTR [rdi+1152]
	mov QWORD PTR [rdi+1008], rax
	mov rax, QWORD PTR [rdi+1160]
	mov QWORD PTR [rdi+1016], rax
219:
	mov rax, QWORD PTR [rdi+880]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+888]
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+896]
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+904]
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+912]
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+920]
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+928]
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+936]
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+944]
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+952]
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+960]
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+968]
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+976]
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+984]
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+992]
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+1000]
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+1008]
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+1016]
	mov QWORD PTR [rdi+872], rax
215:
	test rbx, rbx
	jne 22b
	ret
	.p2align 6
