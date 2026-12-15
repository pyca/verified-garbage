// The functions of `src/internal/vg_ecdsa_rfc6979_sign_q66.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_rfc6979_sign_q66:
	mov rcx, r8
	mov r10, QWORD PTR [r9+32]
	mov r11, QWORD PTR [r9+40]
	push r9
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push r11
	push r10
	push rdi
	push rsi
	push rdx
	push rcx
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	push rax
	xor eax, eax
	mov QWORD PTR [rsp+320], rax
	xor eax, eax
	mov QWORD PTR [rsp+328], rax
	xor eax, eax
	mov QWORD PTR [rsp+336], rax
	xor eax, eax
	mov QWORD PTR [rsp+344], rax
	xor eax, eax
	mov QWORD PTR [rsp+352], rax
	xor eax, eax
	mov QWORD PTR [rsp+360], rax
	xor eax, eax
	mov QWORD PTR [rsp+368], rax
	xor eax, eax
	mov QWORD PTR [rsp+376], rax
	xor eax, eax
	mov QWORD PTR [rsp+384], rax
	mov rcx, QWORD PTR [rsp+216]
	mov eax, 66
	cmp rcx, rax
	cmovae rcx, rax
	mov rdi, rsp
	add rdi, 386
	sub rdi, rcx
	mov rsi, QWORD PTR [rsp+192]
	xor r8d, r8d
20:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 20b
	xor eax, eax
	mov QWORD PTR [rsp+392], rax
	xor eax, eax
	mov QWORD PTR [rsp+400], rax
	xor eax, eax
	mov QWORD PTR [rsp+408], rax
	xor eax, eax
	mov QWORD PTR [rsp+416], rax
	xor eax, eax
	mov QWORD PTR [rsp+424], rax
	xor eax, eax
	mov QWORD PTR [rsp+432], rax
	xor eax, eax
	mov QWORD PTR [rsp+440], rax
	xor eax, eax
	mov QWORD PTR [rsp+448], rax
	xor eax, eax
	mov QWORD PTR [rsp+456], rax
	mov rcx, QWORD PTR [rsp+216]
	mov rdi, rsp
	add rdi, 457
	sub rdi, rcx
	mov rsi, QWORD PTR [rsp+192]
	xor r8d, r8d
21:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 21b
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, rsp
	add rsi, 392
	mov rax, QWORD PTR [rsi+58]
	bswap rax
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rsi+50]
	bswap rax
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rsi+42]
	bswap rax
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rsi+34]
	bswap rax
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rsi+26]
	bswap rax
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rsi+18]
	bswap rax
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rsi+10]
	bswap rax
	mov QWORD PTR [rdi+3840], rax
	mov rax, QWORD PTR [rsi+2]
	bswap rax
	mov QWORD PTR [rdi+3848], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	shr rax, 48
	mov QWORD PTR [rdi+3856], rax
	mov rax, QWORD PTR [rdi+3792]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3800]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rdi+3800]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3808]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rdi+3808]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3816]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rdi+3816]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3824]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rdi+3824]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3832]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rdi+3832]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3840]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rdi+3840]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3848]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3840], rax
	mov rax, QWORD PTR [rdi+3848]
	shr rax, 1
	mov rdx, QWORD PTR [rdi+3856]
	and rdx, 1
	ror rdx, 1
	or rax, rdx
	mov QWORD PTR [rdi+3848], rax
	mov rax, QWORD PTR [rdi+3856]
	shr rax, 1
	mov QWORD PTR [rdi+3856], rax
	mov rcx, -1
	mov rax, QWORD PTR [rdi+3792]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+450], rax
	mov rax, QWORD PTR [rdi+3800]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+442], rax
	mov rax, QWORD PTR [rdi+3808]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+434], rax
	mov rax, QWORD PTR [rdi+3816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+426], rax
	mov rax, QWORD PTR [rdi+3824]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+418], rax
	mov rax, QWORD PTR [rdi+3832]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+410], rax
	mov rax, QWORD PTR [rdi+3840]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+402], rax
	mov rax, QWORD PTR [rdi+3848]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+394], rax
	mov rax, QWORD PTR [rdi+3856]
	and rax, rcx
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsp+392], dl
	mov rdx, rax
	mov BYTE PTR [rsp+393], dl
	movabs rax, 72340172838076673
	xor ecx, ecx
	mov QWORD PTR [rsp+64], rax
	mov QWORD PTR [rsp], rcx
	mov QWORD PTR [rsp+72], rax
	mov QWORD PTR [rsp+8], rcx
	mov QWORD PTR [rsp+80], rax
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+88], rax
	mov QWORD PTR [rsp+24], rcx
	mov QWORD PTR [rsp+96], rax
	mov QWORD PTR [rsp+32], rcx
	mov QWORD PTR [rsp+104], rax
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+112], rax
	mov QWORD PTR [rsp+48], rcx
	mov QWORD PTR [rsp+120], rax
	mov QWORD PTR [rsp+56], rcx
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 0
	mov BYTE PTR [rdi+3488], al
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3489], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3497], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3505], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3513], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rdi+3521], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rdi+3529], rax
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsi+58]
	mov QWORD PTR [rdi+3547], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rdi+3555], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rdi+3563], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rdi+3571], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rdi+3579], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rdi+3587], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rdi+3595], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rdi+3603], rax
	mov rax, QWORD PTR [rsp+376]
	mov QWORD PTR [rdi+3611], rax
	mov rax, QWORD PTR [rsp+378]
	mov QWORD PTR [rdi+3613], rax
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 133
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 133
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 1
	mov BYTE PTR [rdi+3488], al
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3489], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3497], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3505], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3513], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rdi+3521], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rdi+3529], rax
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [rdi+3537], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rdi+3545], rax
	mov rax, QWORD PTR [rsi+58]
	mov QWORD PTR [rdi+3547], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rdi+3555], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rdi+3563], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rdi+3571], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rdi+3579], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rdi+3587], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rdi+3595], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rdi+3603], rax
	mov rax, QWORD PTR [rsp+376]
	mov QWORD PTR [rdi+3611], rax
	mov rax, QWORD PTR [rsp+378]
	mov QWORD PTR [rdi+3613], rax
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_restore}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 133
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 133
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rax, QWORD PTR [rsp+624]
	mov QWORD PTR [rsp+176], rax
22:
	xor eax, eax
	mov QWORD PTR [rsp+128], rax
23:
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_restore}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rsi, rsp
	add rsi, 64
	mov rdi, rsp
	add rdi, 464
	add rdi, QWORD PTR [rsp+128]
	mov rcx, QWORD PTR [rsp+216]
	xor r8d, r8d
24:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, rcx
	jne 24b
	mov rax, QWORD PTR [rsp+128]
	add rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+128], rax
	cmp rax, 66
	jb 23b
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, rsp
	add rsi, 464
	mov rax, QWORD PTR [rsi+58]
	bswap rax
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rsi+50]
	bswap rax
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rsi+42]
	bswap rax
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rsi+34]
	bswap rax
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rsi+26]
	bswap rax
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rsi+18]
	bswap rax
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rsi+10]
	bswap rax
	mov QWORD PTR [rdi+3840], rax
	mov rax, QWORD PTR [rsi+2]
	bswap rax
	mov QWORD PTR [rdi+3848], rax
	mov rax, QWORD PTR [rsi]
	bswap rax
	shr rax, 48
	mov QWORD PTR [rdi+3856], rax
	mov rax, QWORD PTR [rdi+3792]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3800]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3792], rax
	mov rax, QWORD PTR [rdi+3800]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3808]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3800], rax
	mov rax, QWORD PTR [rdi+3808]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3816]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3808], rax
	mov rax, QWORD PTR [rdi+3816]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3824]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3816], rax
	mov rax, QWORD PTR [rdi+3824]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3832]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3824], rax
	mov rax, QWORD PTR [rdi+3832]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3840]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3832], rax
	mov rax, QWORD PTR [rdi+3840]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3848]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3840], rax
	mov rax, QWORD PTR [rdi+3848]
	shr rax, 7
	mov rdx, QWORD PTR [rdi+3856]
	and rdx, 127
	ror rdx, 7
	or rax, rdx
	mov QWORD PTR [rdi+3848], rax
	mov rax, QWORD PTR [rdi+3856]
	shr rax, 7
	mov QWORD PTR [rdi+3856], rax
	mov rcx, -1
	mov rax, QWORD PTR [rdi+3792]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+522], rax
	mov rax, QWORD PTR [rdi+3800]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+514], rax
	mov rax, QWORD PTR [rdi+3808]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+506], rax
	mov rax, QWORD PTR [rdi+3816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+498], rax
	mov rax, QWORD PTR [rdi+3824]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+490], rax
	mov rax, QWORD PTR [rdi+3832]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+482], rax
	mov rax, QWORD PTR [rdi+3840]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+474], rax
	mov rax, QWORD PTR [rdi+3848]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsp+466], rax
	mov rax, QWORD PTR [rdi+3856]
	and rax, rcx
	mov rdx, rax
	shr rdx, 8
	mov BYTE PTR [rsp+464], dl
	mov rdx, rax
	mov BYTE PTR [rsp+465], dl
	mov rdi, QWORD PTR [rsp+208]
	mov rsi, QWORD PTR [rsp+200]
	mov rdx, rsp
	add rdx, 392
	mov rcx, rsp
	add rcx, 464
	mov r8, QWORD PTR [rsp+184]
	call QWORD PTR [rsp+616]
	mov rcx, QWORD PTR [rsp+176]
	sub rcx, 1
	mov QWORD PTR [rsp+176], rcx
	cmp eax, 1
	sbb rdx, rdx
	and rdx, rcx
	test rdx, rdx
	jne 25f
	xor edx, edx
	jmp 26f
25:
	mov rdi, QWORD PTR [rsp+184]
	mov rsi, QWORD PTR [rsp+200]
	mov eax, 0
	mov BYTE PTR [rdi+3488], al
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	add rsi, QWORD PTR [rsp+216]
	mov rdx, QWORD PTR [rsp+184]
	add rdx, 3488
	mov ecx, 1
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 1
	mov rcx, rsp
	add rcx, 0
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, rsp
	add rdx, 0
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	call {vg_rfc6979_save}
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+224]
	mov rdx, rsp
	add rdx, 64
	mov rcx, QWORD PTR [rsp+216]
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+8]
	call r11
	mov rdi, QWORD PTR [rsp+184]
	add rdi, 0
	mov rsi, QWORD PTR [rsp+184]
	add rsi, 192
	mov rdx, QWORD PTR [rsp+224]
	add rdx, QWORD PTR [rsp+216]
	add rdx, 0
	mov rcx, rsp
	add rcx, 64
	mov r8, QWORD PTR [rsp+184]
	add r8, 384
	mov r11, QWORD PTR [rsp+600]
	mov r11, QWORD PTR [r11+16]
	call r11
	mov edx, 1
	test rdx, rdx
26:
	jne 22b
	xor ecx, ecx
	mov QWORD PTR [rsp], rcx
	mov QWORD PTR [rsp+8], rcx
	mov QWORD PTR [rsp+16], rcx
	mov QWORD PTR [rsp+24], rcx
	mov QWORD PTR [rsp+32], rcx
	mov QWORD PTR [rsp+40], rcx
	mov QWORD PTR [rsp+48], rcx
	mov QWORD PTR [rsp+56], rcx
	mov QWORD PTR [rsp+64], rcx
	mov QWORD PTR [rsp+72], rcx
	mov QWORD PTR [rsp+80], rcx
	mov QWORD PTR [rsp+88], rcx
	mov QWORD PTR [rsp+96], rcx
	mov QWORD PTR [rsp+104], rcx
	mov QWORD PTR [rsp+112], rcx
	mov QWORD PTR [rsp+120], rcx
	mov QWORD PTR [rsp+232], rcx
	mov QWORD PTR [rsp+240], rcx
	mov QWORD PTR [rsp+248], rcx
	mov QWORD PTR [rsp+256], rcx
	mov QWORD PTR [rsp+264], rcx
	mov QWORD PTR [rsp+272], rcx
	mov QWORD PTR [rsp+280], rcx
	mov QWORD PTR [rsp+288], rcx
	mov QWORD PTR [rsp+296], rcx
	mov QWORD PTR [rsp+304], rcx
	mov QWORD PTR [rsp+312], rcx
	mov QWORD PTR [rsp+320], rcx
	mov QWORD PTR [rsp+328], rcx
	mov QWORD PTR [rsp+336], rcx
	mov QWORD PTR [rsp+344], rcx
	mov QWORD PTR [rsp+352], rcx
	mov QWORD PTR [rsp+360], rcx
	mov QWORD PTR [rsp+368], rcx
	mov QWORD PTR [rsp+376], rcx
	mov QWORD PTR [rsp+384], rcx
	mov QWORD PTR [rsp+392], rcx
	mov QWORD PTR [rsp+400], rcx
	mov QWORD PTR [rsp+408], rcx
	mov QWORD PTR [rsp+416], rcx
	mov QWORD PTR [rsp+424], rcx
	mov QWORD PTR [rsp+432], rcx
	mov QWORD PTR [rsp+440], rcx
	mov QWORD PTR [rsp+448], rcx
	mov QWORD PTR [rsp+456], rcx
	mov QWORD PTR [rsp+464], rcx
	mov QWORD PTR [rsp+472], rcx
	mov QWORD PTR [rsp+480], rcx
	mov QWORD PTR [rsp+488], rcx
	mov QWORD PTR [rsp+496], rcx
	mov QWORD PTR [rsp+504], rcx
	mov QWORD PTR [rsp+512], rcx
	mov QWORD PTR [rsp+520], rcx
	mov QWORD PTR [rsp+528], rcx
	mov QWORD PTR [rsp+536], rcx
	mov QWORD PTR [rsp+544], rcx
	mov QWORD PTR [rsp+552], rcx
	mov QWORD PTR [rsp+560], rcx
	mov QWORD PTR [rsp+568], rcx
	mov QWORD PTR [rsp+576], rcx
	mov QWORD PTR [rsp+584], rcx
	mov QWORD PTR [rsp+592], rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	pop rcx
	ret
	.p2align 6
