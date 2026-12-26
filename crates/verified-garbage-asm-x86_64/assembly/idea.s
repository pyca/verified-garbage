// The functions of `src/idea.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_idea_expand_key:
	.cfi_startproc
	mov rdx, QWORD PTR [rdi]
	ror rdx, 8
	movabs rcx, 71777214294589695
	and rdx, rcx
	mov rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 56
	movabs rcx, -71777214294589696
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rsi], rax
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 8
	movabs rcx, 71777214294589695
	and rdx, rcx
	mov rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 56
	movabs rcx, -71777214294589696
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rsi+8], rax
	mov rdx, QWORD PTR [rdi]
	ror rdx, 47
	mov rcx, 65537
	and rdx, rcx
	mov rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 31
	mov rcx, 33423870
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 15
	movabs rcx, 279280214932992
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 47
	movabs rcx, 281479271677952
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 31
	movabs rcx, 143554428555755520
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 15
	movabs rcx, -144115188075855872
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rsi+16], rax
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 47
	mov rcx, 65537
	and rdx, rcx
	mov rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 31
	mov rcx, 33423870
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 15
	movabs rcx, 279280214932992
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 47
	movabs rcx, 281479271677952
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 31
	movabs rcx, 143554428555755520
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 15
	movabs rcx, -144115188075855872
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rsi+24], rax
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 6
	movabs rcx, 844437815230467
	and rdx, rcx
	mov rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 54
	mov rcx, 1020
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 38
	mov rcx, 64512
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 54
	movabs rcx, 287108857178357760
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 38
	movabs rcx, -287953294993653760
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rsi+32], rax
	mov rdx, QWORD PTR [rdi]
	ror rdx, 6
	movabs rcx, 844437815230467
	and rdx, rcx
	mov rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 54
	mov rcx, 1020
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 38
	mov rcx, 64512
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 54
	movabs rcx, 287108857178357760
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 38
	movabs rcx, -287953294993653760
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rsi+40], rax
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 29
	movabs rcx, 30065229831
	and rdx, rcx
	mov rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 13
	movabs rcx, 8761866979320
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 61
	movabs rcx, -576188069258921984
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 29
	movabs rcx, 1970324836974592
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 13
	movabs rcx, 574208952489738240
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rsi+48], rax
	mov rdx, QWORD PTR [rdi]
	ror rdx, 29
	movabs rcx, 30065229831
	and rdx, rcx
	mov rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 13
	movabs rcx, 8761866979320
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 61
	movabs rcx, -576188069258921984
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 29
	movabs rcx, 1970324836974592
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 13
	movabs rcx, 574208952489738240
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rsi+56], rax
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 52
	mov rcx, 15
	and rdx, rcx
	mov rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 36
	mov rcx, 267390960
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 20
	movabs rcx, 4026593280
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 52
	movabs rcx, 4222189076152320
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 36
	movabs rcx, 1148435428446044160
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 20
	movabs rcx, -1152657621816180736
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rsi+64], rax
	mov rdx, QWORD PTR [rdi]
	ror rdx, 52
	mov rcx, 15
	and rdx, rcx
	mov rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 36
	mov rcx, 267390960
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 20
	movabs rcx, 4026593280
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 52
	movabs rcx, 4222189076152320
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 36
	movabs rcx, 1148435428446044160
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 20
	movabs rcx, -1152657621816180736
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rsi+72], rax
	mov rdx, QWORD PTR [rdi]
	ror rdx, 11
	movabs rcx, 8725857424048159
	and rdx, rcx
	mov rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 59
	movabs rcx, 2296870857426870240
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 43
	mov rcx, 57344
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 43
	movabs rcx, -2305596714850975744
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rsi+80], rax
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 11
	movabs rcx, 8725857424048159
	and rdx, rcx
	mov rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 59
	movabs rcx, 2296870857426870240
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 43
	mov rcx, 57344
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 43
	movabs rcx, -2305596714850975744
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rsi+88], rax
	mov rdx, QWORD PTR [rdi]
	ror rdx, 34
	mov rcx, 4128831
	and rdx, rcx
	mov rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 18
	movabs rcx, 70094935834560
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi]
	ror rdx, 2
	movabs rcx, 211109453807616
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 34
	movabs rcx, 17733194115710976
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 18
	movabs rcx, 4593671619917905920
	and rdx, rcx
	xor rax, rdx
	mov rdx, QWORD PTR [rdi+8]
	ror rdx, 2
	movabs rcx, -4611686018427387904
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rsi+96], rax
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	ret
	.cfi_endproc
	.p2align 6

vg_idea_invert_key:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	push rbx
	mov rdx, QWORD PTR [rdi+96]
	call {vg_idea_inverse}
	mov r10, rdx
	mov r11, QWORD PTR [rdi+96]
	shr r11, 16
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	shl rdx, 16
	or r10, rdx
	mov r11, QWORD PTR [rdi+96]
	shr r11, 32
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	shl rdx, 32
	or r10, rdx
	mov rdx, QWORD PTR [rdi+96]
	shr rdx, 48
	call {vg_idea_inverse}
	shl rdx, 48
	or r10, rdx
	mov QWORD PTR [rsi], r10
	mov rdx, QWORD PTR [rdi+92]
	and rdx, 65535
	mov r10, rdx
	mov rdx, QWORD PTR [rdi+94]
	and rdx, 65535
	shl rdx, 16
	or r10, rdx
	mov rdx, QWORD PTR [rdi+84]
	call {vg_idea_inverse}
	shl rdx, 32
	or r10, rdx
	mov r11, QWORD PTR [rdi+88]
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	shl rdx, 48
	or r10, rdx
	mov QWORD PTR [rsi+8], r10
	mov r11, QWORD PTR [rdi+86]
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	mov r10, rdx
	mov rdx, QWORD PTR [rdi+90]
	call {vg_idea_inverse}
	shl rdx, 16
	or r10, rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, 65535
	shl rdx, 32
	or r10, rdx
	mov rdx, QWORD PTR [rdi+82]
	and rdx, 65535
	shl rdx, 48
	or r10, rdx
	mov QWORD PTR [rsi+16], r10
	mov rdx, QWORD PTR [rdi+72]
	call {vg_idea_inverse}
	mov r10, rdx
	mov r11, QWORD PTR [rdi+76]
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	shl rdx, 16
	or r10, rdx
	mov r11, QWORD PTR [rdi+74]
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	shl rdx, 32
	or r10, rdx
	mov rdx, QWORD PTR [rdi+78]
	call {vg_idea_inverse}
	shl rdx, 48
	or r10, rdx
	mov QWORD PTR [rsi+24], r10
	mov rdx, QWORD PTR [rdi+68]
	and rdx, 65535
	mov r10, rdx
	mov rdx, QWORD PTR [rdi+70]
	and rdx, 65535
	shl rdx, 16
	or r10, rdx
	mov rdx, QWORD PTR [rdi+60]
	call {vg_idea_inverse}
	shl rdx, 32
	or r10, rdx
	mov r11, QWORD PTR [rdi+64]
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	shl rdx, 48
	or r10, rdx
	mov QWORD PTR [rsi+32], r10
	mov r11, QWORD PTR [rdi+62]
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	mov r10, rdx
	mov rdx, QWORD PTR [rdi+66]
	call {vg_idea_inverse}
	shl rdx, 16
	or r10, rdx
	mov rdx, QWORD PTR [rdi+56]
	and rdx, 65535
	shl rdx, 32
	or r10, rdx
	mov rdx, QWORD PTR [rdi+58]
	and rdx, 65535
	shl rdx, 48
	or r10, rdx
	mov QWORD PTR [rsi+40], r10
	mov rdx, QWORD PTR [rdi+48]
	call {vg_idea_inverse}
	mov r10, rdx
	mov r11, QWORD PTR [rdi+52]
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	shl rdx, 16
	or r10, rdx
	mov r11, QWORD PTR [rdi+50]
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	shl rdx, 32
	or r10, rdx
	mov rdx, QWORD PTR [rdi+54]
	call {vg_idea_inverse}
	shl rdx, 48
	or r10, rdx
	mov QWORD PTR [rsi+48], r10
	mov rdx, QWORD PTR [rdi+44]
	and rdx, 65535
	mov r10, rdx
	mov rdx, QWORD PTR [rdi+46]
	and rdx, 65535
	shl rdx, 16
	or r10, rdx
	mov rdx, QWORD PTR [rdi+36]
	call {vg_idea_inverse}
	shl rdx, 32
	or r10, rdx
	mov r11, QWORD PTR [rdi+40]
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	shl rdx, 48
	or r10, rdx
	mov QWORD PTR [rsi+56], r10
	mov r11, QWORD PTR [rdi+38]
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	mov r10, rdx
	mov rdx, QWORD PTR [rdi+42]
	call {vg_idea_inverse}
	shl rdx, 16
	or r10, rdx
	mov rdx, QWORD PTR [rdi+32]
	and rdx, 65535
	shl rdx, 32
	or r10, rdx
	mov rdx, QWORD PTR [rdi+34]
	and rdx, 65535
	shl rdx, 48
	or r10, rdx
	mov QWORD PTR [rsi+64], r10
	mov rdx, QWORD PTR [rdi+24]
	call {vg_idea_inverse}
	mov r10, rdx
	mov r11, QWORD PTR [rdi+28]
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	shl rdx, 16
	or r10, rdx
	mov r11, QWORD PTR [rdi+26]
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	shl rdx, 32
	or r10, rdx
	mov rdx, QWORD PTR [rdi+30]
	call {vg_idea_inverse}
	shl rdx, 48
	or r10, rdx
	mov QWORD PTR [rsi+72], r10
	mov rdx, QWORD PTR [rdi+20]
	and rdx, 65535
	mov r10, rdx
	mov rdx, QWORD PTR [rdi+22]
	and rdx, 65535
	shl rdx, 16
	or r10, rdx
	mov rdx, QWORD PTR [rdi+12]
	call {vg_idea_inverse}
	shl rdx, 32
	or r10, rdx
	mov r11, QWORD PTR [rdi+16]
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	shl rdx, 48
	or r10, rdx
	mov QWORD PTR [rsi+80], r10
	mov r11, QWORD PTR [rdi+14]
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	mov r10, rdx
	mov rdx, QWORD PTR [rdi+18]
	call {vg_idea_inverse}
	shl rdx, 16
	or r10, rdx
	mov rdx, QWORD PTR [rdi+8]
	and rdx, 65535
	shl rdx, 32
	or r10, rdx
	mov rdx, QWORD PTR [rdi+10]
	and rdx, 65535
	shl rdx, 48
	or r10, rdx
	mov QWORD PTR [rsi+88], r10
	mov rdx, QWORD PTR [rdi]
	call {vg_idea_inverse}
	mov r10, rdx
	mov r11, QWORD PTR [rdi+2]
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	shl rdx, 16
	or r10, rdx
	mov r11, QWORD PTR [rdi+4]
	xor edx, edx
	sub rdx, r11
	and rdx, 65535
	shl rdx, 32
	or r10, rdx
	mov rdx, QWORD PTR [rdi+6]
	call {vg_idea_inverse}
	shl rdx, 48
	or r10, rdx
	mov QWORD PTR [rsi+96], r10
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	sub rsp, 8
	test byte ptr [rsp], 0
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	pop rbx
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_idea_ecb:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r14
	sub rsp, 24
	.cfi_def_cfa_offset 32
	test byte ptr [rsp], 0
	mov rcx, rsp
	add rcx, 8
	test rdx, rdx
	je 20f
	mov QWORD PTR [rcx], rbx
	mov QWORD PTR [rcx+8], r14
	mov r14, rdx
21:
	movzx r8d, BYTE PTR [rsi]
	shl r8, 8
	movzx eax, BYTE PTR [rsi+1]
	or r8, rax
	movzx r9d, BYTE PTR [rsi+2]
	shl r9, 8
	movzx eax, BYTE PTR [rsi+3]
	or r9, rax
	movzx r10d, BYTE PTR [rsi+4]
	shl r10, 8
	movzx eax, BYTE PTR [rsi+5]
	or r10, rax
	movzx r11d, BYTE PTR [rsi+6]
	shl r11, 8
	movzx eax, BYTE PTR [rsi+7]
	or r11, rax
	mov rax, r8
	mov rdx, QWORD PTR [rdi]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r8, rdx
	mov rax, r11
	mov rdx, QWORD PTR [rdi+6]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r11, rdx
	mov rdx, QWORD PTR [rdi+2]
	add r9, rdx
	and r9, 65535
	mov rdx, QWORD PTR [rdi+4]
	add r10, rdx
	and r10, 65535
	mov rax, r8
	xor rax, r10
	mov rdx, QWORD PTR [rdi+8]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov rbx, rdx
	mov rax, r9
	xor rax, r11
	add rax, rbx
	mov rdx, QWORD PTR [rdi+10]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	add rbx, rdx
	and rbx, 65535
	xor r8, rdx
	xor r10, rdx
	xor r9, rbx
	xor r11, rbx
	mov rax, r9
	mov r9, r10
	mov r10, rax
	mov rax, r8
	mov rdx, QWORD PTR [rdi+12]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r8, rdx
	mov rax, r11
	mov rdx, QWORD PTR [rdi+18]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r11, rdx
	mov rdx, QWORD PTR [rdi+14]
	add r9, rdx
	and r9, 65535
	mov rdx, QWORD PTR [rdi+16]
	add r10, rdx
	and r10, 65535
	mov rax, r8
	xor rax, r10
	mov rdx, QWORD PTR [rdi+20]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov rbx, rdx
	mov rax, r9
	xor rax, r11
	add rax, rbx
	mov rdx, QWORD PTR [rdi+22]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	add rbx, rdx
	and rbx, 65535
	xor r8, rdx
	xor r10, rdx
	xor r9, rbx
	xor r11, rbx
	mov rax, r9
	mov r9, r10
	mov r10, rax
	mov rax, r8
	mov rdx, QWORD PTR [rdi+24]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r8, rdx
	mov rax, r11
	mov rdx, QWORD PTR [rdi+30]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r11, rdx
	mov rdx, QWORD PTR [rdi+26]
	add r9, rdx
	and r9, 65535
	mov rdx, QWORD PTR [rdi+28]
	add r10, rdx
	and r10, 65535
	mov rax, r8
	xor rax, r10
	mov rdx, QWORD PTR [rdi+32]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov rbx, rdx
	mov rax, r9
	xor rax, r11
	add rax, rbx
	mov rdx, QWORD PTR [rdi+34]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	add rbx, rdx
	and rbx, 65535
	xor r8, rdx
	xor r10, rdx
	xor r9, rbx
	xor r11, rbx
	mov rax, r9
	mov r9, r10
	mov r10, rax
	mov rax, r8
	mov rdx, QWORD PTR [rdi+36]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r8, rdx
	mov rax, r11
	mov rdx, QWORD PTR [rdi+42]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r11, rdx
	mov rdx, QWORD PTR [rdi+38]
	add r9, rdx
	and r9, 65535
	mov rdx, QWORD PTR [rdi+40]
	add r10, rdx
	and r10, 65535
	mov rax, r8
	xor rax, r10
	mov rdx, QWORD PTR [rdi+44]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov rbx, rdx
	mov rax, r9
	xor rax, r11
	add rax, rbx
	mov rdx, QWORD PTR [rdi+46]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	add rbx, rdx
	and rbx, 65535
	xor r8, rdx
	xor r10, rdx
	xor r9, rbx
	xor r11, rbx
	mov rax, r9
	mov r9, r10
	mov r10, rax
	mov rax, r8
	mov rdx, QWORD PTR [rdi+48]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r8, rdx
	mov rax, r11
	mov rdx, QWORD PTR [rdi+54]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r11, rdx
	mov rdx, QWORD PTR [rdi+50]
	add r9, rdx
	and r9, 65535
	mov rdx, QWORD PTR [rdi+52]
	add r10, rdx
	and r10, 65535
	mov rax, r8
	xor rax, r10
	mov rdx, QWORD PTR [rdi+56]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov rbx, rdx
	mov rax, r9
	xor rax, r11
	add rax, rbx
	mov rdx, QWORD PTR [rdi+58]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	add rbx, rdx
	and rbx, 65535
	xor r8, rdx
	xor r10, rdx
	xor r9, rbx
	xor r11, rbx
	mov rax, r9
	mov r9, r10
	mov r10, rax
	mov rax, r8
	mov rdx, QWORD PTR [rdi+60]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r8, rdx
	mov rax, r11
	mov rdx, QWORD PTR [rdi+66]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r11, rdx
	mov rdx, QWORD PTR [rdi+62]
	add r9, rdx
	and r9, 65535
	mov rdx, QWORD PTR [rdi+64]
	add r10, rdx
	and r10, 65535
	mov rax, r8
	xor rax, r10
	mov rdx, QWORD PTR [rdi+68]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov rbx, rdx
	mov rax, r9
	xor rax, r11
	add rax, rbx
	mov rdx, QWORD PTR [rdi+70]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	add rbx, rdx
	and rbx, 65535
	xor r8, rdx
	xor r10, rdx
	xor r9, rbx
	xor r11, rbx
	mov rax, r9
	mov r9, r10
	mov r10, rax
	mov rax, r8
	mov rdx, QWORD PTR [rdi+72]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r8, rdx
	mov rax, r11
	mov rdx, QWORD PTR [rdi+78]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r11, rdx
	mov rdx, QWORD PTR [rdi+74]
	add r9, rdx
	and r9, 65535
	mov rdx, QWORD PTR [rdi+76]
	add r10, rdx
	and r10, 65535
	mov rax, r8
	xor rax, r10
	mov rdx, QWORD PTR [rdi+80]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov rbx, rdx
	mov rax, r9
	xor rax, r11
	add rax, rbx
	mov rdx, QWORD PTR [rdi+82]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	add rbx, rdx
	and rbx, 65535
	xor r8, rdx
	xor r10, rdx
	xor r9, rbx
	xor r11, rbx
	mov rax, r9
	mov r9, r10
	mov r10, rax
	mov rax, r8
	mov rdx, QWORD PTR [rdi+84]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r8, rdx
	mov rax, r11
	mov rdx, QWORD PTR [rdi+90]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r11, rdx
	mov rdx, QWORD PTR [rdi+86]
	add r9, rdx
	and r9, 65535
	mov rdx, QWORD PTR [rdi+88]
	add r10, rdx
	and r10, 65535
	mov rax, r8
	xor rax, r10
	mov rdx, QWORD PTR [rdi+92]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov rbx, rdx
	mov rax, r9
	xor rax, r11
	add rax, rbx
	mov rdx, QWORD PTR [rdi+94]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	add rbx, rdx
	and rbx, 65535
	xor r8, rdx
	xor r10, rdx
	xor r9, rbx
	xor r11, rbx
	mov rax, r9
	mov r9, r10
	mov r10, rax
	mov rax, r8
	mov rdx, QWORD PTR [rdi+96]
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r8, rdx
	mov rax, r11
	mov rdx, QWORD PTR [rdi+96]
	shr rdx, 48
	sub rax, 1
	and rax, 65535
	add rax, 1
	sub rdx, 1
	and rdx, 65535
	add rdx, 1
	imul rax, rdx
	mov rdx, rax
	and rdx, 65535
	shr rax, 16
	sub rdx, rax
	mov rax, rdx
	shr rax, 63
	add rdx, rax
	shl rax, 16
	add rdx, rax
	and rdx, 65535
	mov r11, rdx
	mov rdx, QWORD PTR [rdi+96]
	shr rdx, 16
	add r10, rdx
	and r10, 65535
	mov rdx, QWORD PTR [rdi+96]
	shr rdx, 32
	add r9, rdx
	and r9, 65535
	mov BYTE PTR [rsi+1], r8b
	mov rax, r8
	shr rax, 8
	mov BYTE PTR [rsi], al
	mov BYTE PTR [rsi+3], r10b
	mov rax, r10
	shr rax, 8
	mov BYTE PTR [rsi+2], al
	mov BYTE PTR [rsi+5], r9b
	mov rax, r9
	shr rax, 8
	mov BYTE PTR [rsi+4], al
	mov BYTE PTR [rsi+7], r11b
	mov rax, r11
	shr rax, 8
	mov BYTE PTR [rsi+6], al
	add rsi, 8
	sub r14, 1
	jne 21b
	mov rbx, QWORD PTR [rcx]
	mov r14, QWORD PTR [rcx+8]
20:
	add rsp, 24
	.cfi_def_cfa_offset 8
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 16
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 16
	.cfi_def_cfa_offset 32
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 16
	.cfi_def_cfa_offset 16
	add rsp, 8
	.cfi_def_cfa_offset 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.cfi_endproc
	.p2align 6
