// The functions of `src/internal/vg_p384_joint_digits.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_joint_digits:
	mov r8, QWORD PTR [rdi+1696]
	mov r9, QWORD PTR [rdi+1704]
	mov r10, QWORD PTR [rdi+1712]
	mov r11, QWORD PTR [rdi+1720]
	mov r12, QWORD PTR [rdi+1728]
	mov r13, QWORD PTR [rdi+1736]
	xor r14d, r14d
	xor ebx, ebx
	xor eax, eax
	mov QWORD PTR [rdi+6400], rax
	mov QWORD PTR [rdi+6408], rax
	mov QWORD PTR [rdi+6416], rax
	mov QWORD PTR [rdi+6424], rax
	mov QWORD PTR [rdi+6432], rax
	mov QWORD PTR [rdi+6440], rax
	mov QWORD PTR [rdi+6448], rax
	mov QWORD PTR [rdi+6456], rax
	mov QWORD PTR [rdi+6464], rax
	mov QWORD PTR [rdi+6472], rax
	mov QWORD PTR [rdi+6480], rax
	mov QWORD PTR [rdi+6488], rax
	mov QWORD PTR [rdi+6496], rax
	mov QWORD PTR [rdi+6504], rax
	mov QWORD PTR [rdi+6512], rax
	mov QWORD PTR [rdi+6520], rax
	mov QWORD PTR [rdi+6528], rax
	mov QWORD PTR [rdi+6536], rax
	mov QWORD PTR [rdi+6544], rax
	mov QWORD PTR [rdi+6552], rax
	mov QWORD PTR [rdi+6560], rax
	mov QWORD PTR [rdi+6568], rax
	mov QWORD PTR [rdi+6576], rax
	mov QWORD PTR [rdi+6584], rax
	mov QWORD PTR [rdi+6592], rax
	mov QWORD PTR [rdi+6600], rax
	mov QWORD PTR [rdi+6608], rax
	mov QWORD PTR [rdi+6616], rax
	mov QWORD PTR [rdi+6624], rax
	mov QWORD PTR [rdi+6632], rax
	mov QWORD PTR [rdi+6640], rax
	mov QWORD PTR [rdi+6648], rax
	mov QWORD PTR [rdi+6656], rax
	mov QWORD PTR [rdi+6664], rax
	mov QWORD PTR [rdi+6672], rax
	mov QWORD PTR [rdi+6680], rax
	mov QWORD PTR [rdi+6688], rax
	mov QWORD PTR [rdi+6696], rax
	mov QWORD PTR [rdi+6704], rax
	mov QWORD PTR [rdi+6712], rax
	mov QWORD PTR [rdi+6720], rax
	mov QWORD PTR [rdi+6728], rax
	mov QWORD PTR [rdi+6736], rax
	mov QWORD PTR [rdi+6744], rax
	mov QWORD PTR [rdi+6752], rax
	mov QWORD PTR [rdi+6760], rax
	mov QWORD PTR [rdi+6768], rax
	mov QWORD PTR [rdi+6776], rax
	mov QWORD PTR [rdi+6784], rax
	mov QWORD PTR [rdi+6792], rax
	mov QWORD PTR [rdi+6800], rax
	mov QWORD PTR [rdi+6808], rax
	mov QWORD PTR [rdi+6816], rax
	mov QWORD PTR [rdi+6824], rax
	mov QWORD PTR [rdi+6832], rax
	mov QWORD PTR [rdi+6840], rax
	mov QWORD PTR [rdi+6848], rax
	mov QWORD PTR [rdi+6856], rax
	mov QWORD PTR [rdi+6864], rax
	mov QWORD PTR [rdi+6872], rax
	mov QWORD PTR [rdi+6880], rax
	mov QWORD PTR [rdi+6888], rax
	mov QWORD PTR [rdi+6896], rax
	mov QWORD PTR [rdi+6904], rax
	mov QWORD PTR [rdi+6912], rax
	mov QWORD PTR [rdi+6920], rax
	mov QWORD PTR [rdi+6928], rax
	mov QWORD PTR [rdi+6936], rax
	mov QWORD PTR [rdi+6944], rax
	mov QWORD PTR [rdi+6952], rax
	mov QWORD PTR [rdi+6960], rax
	mov QWORD PTR [rdi+6968], rax
	mov QWORD PTR [rdi+6976], rax
	mov QWORD PTR [rdi+6984], rax
	mov QWORD PTR [rdi+6992], rax
	mov QWORD PTR [rdi+7000], rax
	mov QWORD PTR [rdi+7008], rax
	mov QWORD PTR [rdi+7016], rax
	mov QWORD PTR [rdi+7024], rax
	mov QWORD PTR [rdi+7032], rax
	mov QWORD PTR [rdi+7040], rax
	mov QWORD PTR [rdi+7048], rax
	mov QWORD PTR [rdi+7056], rax
	mov QWORD PTR [rdi+7064], rax
	mov QWORD PTR [rdi+7072], rax
	mov QWORD PTR [rdi+7080], rax
	mov QWORD PTR [rdi+7088], rax
	mov QWORD PTR [rdi+7096], rax
	mov QWORD PTR [rdi+7104], rax
	mov QWORD PTR [rdi+7112], rax
	mov QWORD PTR [rdi+7120], rax
	mov QWORD PTR [rdi+7128], rax
	mov QWORD PTR [rdi+7136], rax
	mov QWORD PTR [rdi+7144], rax
	mov QWORD PTR [rdi+7152], rax
	mov QWORD PTR [rdi+7160], rax
	mov QWORD PTR [rdi+7168], rax
20:
	mov rcx, r8
	and rcx, 1
	test rcx, rcx
	je 21f
	mov rcx, r8
	and rcx, 511
	cmp rcx, 256
	jb 23f
	sub rcx, 512
23:
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	sub r8, rcx
	sbb r9, rdx
	sbb r10, rdx
	sbb r11, rdx
	sbb r12, rdx
	sbb r13, rdx
	sbb r14, rdx
	mov WORD PTR [rdi+rbx*2+6400], cx
	shr r8, 9
	mov rax, r9
	shl rax, 55
	or r8, rax
	shr r9, 9
	mov rax, r10
	shl rax, 55
	or r9, rax
	shr r10, 9
	mov rax, r11
	shl rax, 55
	or r10, rax
	shr r11, 9
	mov rax, r12
	shl rax, 55
	or r11, rax
	shr r12, 9
	mov rax, r13
	shl rax, 55
	or r12, rax
	shr r13, 9
	mov rax, r14
	shl rax, 55
	or r13, rax
	shr r14, 9
	add rbx, 9
	jmp 22f
21:
	shr r8, 1
	mov rax, r9
	shl rax, 63
	or r8, rax
	shr r9, 1
	mov rax, r10
	shl rax, 63
	or r9, rax
	shr r10, 1
	mov rax, r11
	shl rax, 63
	or r10, rax
	shr r11, 1
	mov rax, r12
	shl rax, 63
	or r11, rax
	shr r12, 1
	mov rax, r13
	shl rax, 63
	or r12, rax
	shr r13, 1
	mov rax, r14
	shl rax, 63
	or r13, rax
	shr r14, 1
	add rbx, 1
22:
	cmp rbx, 385
	jb 20b
	mov r8, QWORD PTR [rdi+1744]
	mov r9, QWORD PTR [rdi+1752]
	mov r10, QWORD PTR [rdi+1760]
	mov r11, QWORD PTR [rdi+1768]
	mov r12, QWORD PTR [rdi+1776]
	mov r13, QWORD PTR [rdi+1784]
	xor r14d, r14d
	xor ebx, ebx
	xor eax, eax
	mov QWORD PTR [rdi+3568], rax
	mov QWORD PTR [rdi+3576], rax
	mov QWORD PTR [rdi+3584], rax
	mov QWORD PTR [rdi+3592], rax
	mov QWORD PTR [rdi+3600], rax
	mov QWORD PTR [rdi+3608], rax
	mov QWORD PTR [rdi+3616], rax
	mov QWORD PTR [rdi+3624], rax
	mov QWORD PTR [rdi+3632], rax
	mov QWORD PTR [rdi+3640], rax
	mov QWORD PTR [rdi+3648], rax
	mov QWORD PTR [rdi+3656], rax
	mov QWORD PTR [rdi+3664], rax
	mov QWORD PTR [rdi+3672], rax
	mov QWORD PTR [rdi+3680], rax
	mov QWORD PTR [rdi+3688], rax
	mov QWORD PTR [rdi+3696], rax
	mov QWORD PTR [rdi+3704], rax
	mov QWORD PTR [rdi+3712], rax
	mov QWORD PTR [rdi+3720], rax
	mov QWORD PTR [rdi+3728], rax
	mov QWORD PTR [rdi+3736], rax
	mov QWORD PTR [rdi+3744], rax
	mov QWORD PTR [rdi+3752], rax
	mov QWORD PTR [rdi+3760], rax
	mov QWORD PTR [rdi+3768], rax
	mov QWORD PTR [rdi+3776], rax
	mov QWORD PTR [rdi+3784], rax
	mov QWORD PTR [rdi+3792], rax
	mov QWORD PTR [rdi+3800], rax
	mov QWORD PTR [rdi+3808], rax
	mov QWORD PTR [rdi+3816], rax
	mov QWORD PTR [rdi+3824], rax
	mov QWORD PTR [rdi+3832], rax
	mov QWORD PTR [rdi+3840], rax
	mov QWORD PTR [rdi+3848], rax
	mov QWORD PTR [rdi+3856], rax
	mov QWORD PTR [rdi+3864], rax
	mov QWORD PTR [rdi+3872], rax
	mov QWORD PTR [rdi+3880], rax
	mov QWORD PTR [rdi+3888], rax
	mov QWORD PTR [rdi+3896], rax
	mov QWORD PTR [rdi+3904], rax
	mov QWORD PTR [rdi+3912], rax
	mov QWORD PTR [rdi+3920], rax
	mov QWORD PTR [rdi+3928], rax
	mov QWORD PTR [rdi+3936], rax
	mov QWORD PTR [rdi+3944], rax
	mov QWORD PTR [rdi+3952], rax
24:
	mov rcx, r8
	and rcx, 1
	test rcx, rcx
	je 25f
	mov rcx, r8
	and rcx, 31
	cmp rcx, 16
	jb 27f
	sub rcx, 32
27:
	mov rax, rcx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	sub r8, rcx
	sbb r9, rdx
	sbb r10, rdx
	sbb r11, rdx
	sbb r12, rdx
	sbb r13, rdx
	sbb r14, rdx
	mov BYTE PTR [rdi+rbx*1+3568], cl
	shr r8, 5
	mov rax, r9
	shl rax, 59
	or r8, rax
	shr r9, 5
	mov rax, r10
	shl rax, 59
	or r9, rax
	shr r10, 5
	mov rax, r11
	shl rax, 59
	or r10, rax
	shr r11, 5
	mov rax, r12
	shl rax, 59
	or r11, rax
	shr r12, 5
	mov rax, r13
	shl rax, 59
	or r12, rax
	shr r13, 5
	mov rax, r14
	shl rax, 59
	or r13, rax
	shr r14, 5
	add rbx, 5
	jmp 26f
25:
	shr r8, 1
	mov rax, r9
	shl rax, 63
	or r8, rax
	shr r9, 1
	mov rax, r10
	shl rax, 63
	or r9, rax
	shr r10, 1
	mov rax, r11
	shl rax, 63
	or r10, rax
	shr r11, 1
	mov rax, r12
	shl rax, 63
	or r11, rax
	shr r12, 1
	mov rax, r13
	shl rax, 63
	or r12, rax
	shr r13, 1
	mov rax, r14
	shl rax, 63
	or r13, rax
	shr r14, 1
	add rbx, 1
26:
	cmp rbx, 385
	jb 24b
	ret
	.p2align 6
