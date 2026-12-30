// The functions of `src/internal/vg_sm4_from_planes.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_from_planes:
	movabs r14, 4294901760
	mov QWORD PTR [r9+8], r14
	movabs r14, 280375465148160
	mov QWORD PTR [r9+16], r14
	movabs r14, 71777214294589695
	mov QWORD PTR [r9+24], r14
	movabs r14, 6148914691236517205
	mov QWORD PTR [r9+32], r14
	movabs r14, 3689348814741910323
	mov QWORD PTR [r9+40], r14
	movabs r14, 1085102592571150095
	mov QWORD PTR [r9+48], r14
	mov rax, QWORD PTR [r9+704]
	mov rbx, QWORD PTR [r9+712]
	mov rcx, QWORD PTR [r9+720]
	mov r8, QWORD PTR [r9+728]
	mov r10, QWORD PTR [r9+736]
	mov r11, QWORD PTR [r9+744]
	mov r12, QWORD PTR [r9+752]
	mov r13, QWORD PTR [r9+760]
	mov r14, rax
	shr r14, 4
	xor r14, r10
	and r14, QWORD PTR [r9+48]
	xor r10, r14
	ror r14, 60
	xor rax, r14
	mov r14, rbx
	shr r14, 4
	xor r14, r11
	and r14, QWORD PTR [r9+48]
	xor r11, r14
	ror r14, 60
	xor rbx, r14
	mov r14, rcx
	shr r14, 4
	xor r14, r12
	and r14, QWORD PTR [r9+48]
	xor r12, r14
	ror r14, 60
	xor rcx, r14
	mov r14, r8
	shr r14, 4
	xor r14, r13
	and r14, QWORD PTR [r9+48]
	xor r13, r14
	ror r14, 60
	xor r8, r14
	mov r14, rax
	shr r14, 2
	xor r14, rcx
	and r14, QWORD PTR [r9+40]
	xor rcx, r14
	ror r14, 62
	xor rax, r14
	mov r14, rbx
	shr r14, 2
	xor r14, r8
	and r14, QWORD PTR [r9+40]
	xor r8, r14
	ror r14, 62
	xor rbx, r14
	mov r14, r10
	shr r14, 2
	xor r14, r12
	and r14, QWORD PTR [r9+40]
	xor r12, r14
	ror r14, 62
	xor r10, r14
	mov r14, r11
	shr r14, 2
	xor r14, r13
	and r14, QWORD PTR [r9+40]
	xor r13, r14
	ror r14, 62
	xor r11, r14
	mov r14, rax
	shr r14, 1
	xor r14, rbx
	and r14, QWORD PTR [r9+32]
	xor rbx, r14
	ror r14, 63
	xor rax, r14
	mov r14, rcx
	shr r14, 1
	xor r14, r8
	and r14, QWORD PTR [r9+32]
	xor r8, r14
	ror r14, 63
	xor rcx, r14
	mov r14, r10
	shr r14, 1
	xor r14, r11
	and r14, QWORD PTR [r9+32]
	xor r11, r14
	ror r14, 63
	xor r10, r14
	mov r14, r12
	shr r14, 1
	xor r14, r13
	and r14, QWORD PTR [r9+32]
	xor r13, r14
	ror r14, 63
	xor r12, r14
	mov QWORD PTR [r9+768], rax
	mov QWORD PTR [r9+784], rbx
	mov QWORD PTR [r9+800], rcx
	mov QWORD PTR [r9+816], r8
	mov QWORD PTR [r9+832], r10
	mov QWORD PTR [r9+848], r11
	mov QWORD PTR [r9+864], r12
	mov QWORD PTR [r9+880], r13
	mov rax, QWORD PTR [r9+640]
	mov rbx, QWORD PTR [r9+648]
	mov rcx, QWORD PTR [r9+656]
	mov r8, QWORD PTR [r9+664]
	mov r10, QWORD PTR [r9+672]
	mov r11, QWORD PTR [r9+680]
	mov r12, QWORD PTR [r9+688]
	mov r13, QWORD PTR [r9+696]
	mov r14, rax
	shr r14, 4
	xor r14, r10
	and r14, QWORD PTR [r9+48]
	xor r10, r14
	ror r14, 60
	xor rax, r14
	mov r14, rbx
	shr r14, 4
	xor r14, r11
	and r14, QWORD PTR [r9+48]
	xor r11, r14
	ror r14, 60
	xor rbx, r14
	mov r14, rcx
	shr r14, 4
	xor r14, r12
	and r14, QWORD PTR [r9+48]
	xor r12, r14
	ror r14, 60
	xor rcx, r14
	mov r14, r8
	shr r14, 4
	xor r14, r13
	and r14, QWORD PTR [r9+48]
	xor r13, r14
	ror r14, 60
	xor r8, r14
	mov r14, rax
	shr r14, 2
	xor r14, rcx
	and r14, QWORD PTR [r9+40]
	xor rcx, r14
	ror r14, 62
	xor rax, r14
	mov r14, rbx
	shr r14, 2
	xor r14, r8
	and r14, QWORD PTR [r9+40]
	xor r8, r14
	ror r14, 62
	xor rbx, r14
	mov r14, r10
	shr r14, 2
	xor r14, r12
	and r14, QWORD PTR [r9+40]
	xor r12, r14
	ror r14, 62
	xor r10, r14
	mov r14, r11
	shr r14, 2
	xor r14, r13
	and r14, QWORD PTR [r9+40]
	xor r13, r14
	ror r14, 62
	xor r11, r14
	mov r14, rax
	shr r14, 1
	xor r14, rbx
	and r14, QWORD PTR [r9+32]
	xor rbx, r14
	ror r14, 63
	xor rax, r14
	mov r14, rcx
	shr r14, 1
	xor r14, r8
	and r14, QWORD PTR [r9+32]
	xor r8, r14
	ror r14, 63
	xor rcx, r14
	mov r14, r10
	shr r14, 1
	xor r14, r11
	and r14, QWORD PTR [r9+32]
	xor r11, r14
	ror r14, 63
	xor r10, r14
	mov r14, r12
	shr r14, 1
	xor r14, r13
	and r14, QWORD PTR [r9+32]
	xor r13, r14
	ror r14, 63
	xor r12, r14
	mov QWORD PTR [r9+896], rax
	mov QWORD PTR [r9+912], rbx
	mov QWORD PTR [r9+928], rcx
	mov QWORD PTR [r9+944], r8
	mov QWORD PTR [r9+960], r10
	mov QWORD PTR [r9+976], r11
	mov QWORD PTR [r9+992], r12
	mov QWORD PTR [r9+1008], r13
	mov rax, QWORD PTR [r9+576]
	mov rbx, QWORD PTR [r9+584]
	mov rcx, QWORD PTR [r9+592]
	mov r8, QWORD PTR [r9+600]
	mov r10, QWORD PTR [r9+608]
	mov r11, QWORD PTR [r9+616]
	mov r12, QWORD PTR [r9+624]
	mov r13, QWORD PTR [r9+632]
	mov r14, rax
	shr r14, 4
	xor r14, r10
	and r14, QWORD PTR [r9+48]
	xor r10, r14
	ror r14, 60
	xor rax, r14
	mov r14, rbx
	shr r14, 4
	xor r14, r11
	and r14, QWORD PTR [r9+48]
	xor r11, r14
	ror r14, 60
	xor rbx, r14
	mov r14, rcx
	shr r14, 4
	xor r14, r12
	and r14, QWORD PTR [r9+48]
	xor r12, r14
	ror r14, 60
	xor rcx, r14
	mov r14, r8
	shr r14, 4
	xor r14, r13
	and r14, QWORD PTR [r9+48]
	xor r13, r14
	ror r14, 60
	xor r8, r14
	mov r14, rax
	shr r14, 2
	xor r14, rcx
	and r14, QWORD PTR [r9+40]
	xor rcx, r14
	ror r14, 62
	xor rax, r14
	mov r14, rbx
	shr r14, 2
	xor r14, r8
	and r14, QWORD PTR [r9+40]
	xor r8, r14
	ror r14, 62
	xor rbx, r14
	mov r14, r10
	shr r14, 2
	xor r14, r12
	and r14, QWORD PTR [r9+40]
	xor r12, r14
	ror r14, 62
	xor r10, r14
	mov r14, r11
	shr r14, 2
	xor r14, r13
	and r14, QWORD PTR [r9+40]
	xor r13, r14
	ror r14, 62
	xor r11, r14
	mov r14, rax
	shr r14, 1
	xor r14, rbx
	and r14, QWORD PTR [r9+32]
	xor rbx, r14
	ror r14, 63
	xor rax, r14
	mov r14, rcx
	shr r14, 1
	xor r14, r8
	and r14, QWORD PTR [r9+32]
	xor r8, r14
	ror r14, 63
	xor rcx, r14
	mov r14, r10
	shr r14, 1
	xor r14, r11
	and r14, QWORD PTR [r9+32]
	xor r11, r14
	ror r14, 63
	xor r10, r14
	mov r14, r12
	shr r14, 1
	xor r14, r13
	and r14, QWORD PTR [r9+32]
	xor r13, r14
	ror r14, 63
	xor r12, r14
	mov QWORD PTR [r9+776], rax
	mov QWORD PTR [r9+792], rbx
	mov QWORD PTR [r9+808], rcx
	mov QWORD PTR [r9+824], r8
	mov QWORD PTR [r9+840], r10
	mov QWORD PTR [r9+856], r11
	mov QWORD PTR [r9+872], r12
	mov QWORD PTR [r9+888], r13
	mov rax, QWORD PTR [r9+512]
	mov rbx, QWORD PTR [r9+520]
	mov rcx, QWORD PTR [r9+528]
	mov r8, QWORD PTR [r9+536]
	mov r10, QWORD PTR [r9+544]
	mov r11, QWORD PTR [r9+552]
	mov r12, QWORD PTR [r9+560]
	mov r13, QWORD PTR [r9+568]
	mov r14, rax
	shr r14, 4
	xor r14, r10
	and r14, QWORD PTR [r9+48]
	xor r10, r14
	ror r14, 60
	xor rax, r14
	mov r14, rbx
	shr r14, 4
	xor r14, r11
	and r14, QWORD PTR [r9+48]
	xor r11, r14
	ror r14, 60
	xor rbx, r14
	mov r14, rcx
	shr r14, 4
	xor r14, r12
	and r14, QWORD PTR [r9+48]
	xor r12, r14
	ror r14, 60
	xor rcx, r14
	mov r14, r8
	shr r14, 4
	xor r14, r13
	and r14, QWORD PTR [r9+48]
	xor r13, r14
	ror r14, 60
	xor r8, r14
	mov r14, rax
	shr r14, 2
	xor r14, rcx
	and r14, QWORD PTR [r9+40]
	xor rcx, r14
	ror r14, 62
	xor rax, r14
	mov r14, rbx
	shr r14, 2
	xor r14, r8
	and r14, QWORD PTR [r9+40]
	xor r8, r14
	ror r14, 62
	xor rbx, r14
	mov r14, r10
	shr r14, 2
	xor r14, r12
	and r14, QWORD PTR [r9+40]
	xor r12, r14
	ror r14, 62
	xor r10, r14
	mov r14, r11
	shr r14, 2
	xor r14, r13
	and r14, QWORD PTR [r9+40]
	xor r13, r14
	ror r14, 62
	xor r11, r14
	mov r14, rax
	shr r14, 1
	xor r14, rbx
	and r14, QWORD PTR [r9+32]
	xor rbx, r14
	ror r14, 63
	xor rax, r14
	mov r14, rcx
	shr r14, 1
	xor r14, r8
	and r14, QWORD PTR [r9+32]
	xor r8, r14
	ror r14, 63
	xor rcx, r14
	mov r14, r10
	shr r14, 1
	xor r14, r11
	and r14, QWORD PTR [r9+32]
	xor r11, r14
	ror r14, 63
	xor r10, r14
	mov r14, r12
	shr r14, 1
	xor r14, r13
	and r14, QWORD PTR [r9+32]
	xor r13, r14
	ror r14, 63
	xor r12, r14
	mov QWORD PTR [r9+904], rax
	mov QWORD PTR [r9+920], rbx
	mov QWORD PTR [r9+936], rcx
	mov QWORD PTR [r9+952], r8
	mov QWORD PTR [r9+968], r10
	mov QWORD PTR [r9+984], r11
	mov QWORD PTR [r9+1000], r12
	mov QWORD PTR [r9+1016], r13
	mov rax, QWORD PTR [r9+768]
	mov r10, QWORD PTR [r9+896]
	mov rbx, QWORD PTR [r9+784]
	mov r11, QWORD PTR [r9+912]
	mov rcx, QWORD PTR [r9+800]
	mov r12, QWORD PTR [r9+928]
	mov r8, QWORD PTR [r9+816]
	mov r13, QWORD PTR [r9+944]
	mov r14, rax
	shr r14, 8
	xor r14, r10
	and r14, QWORD PTR [r9+24]
	xor r10, r14
	ror r14, 56
	xor rax, r14
	mov r14, rbx
	shr r14, 8
	xor r14, r11
	and r14, QWORD PTR [r9+24]
	xor r11, r14
	ror r14, 56
	xor rbx, r14
	mov r14, rcx
	shr r14, 8
	xor r14, r12
	and r14, QWORD PTR [r9+24]
	xor r12, r14
	ror r14, 56
	xor rcx, r14
	mov r14, r8
	shr r14, 8
	xor r14, r13
	and r14, QWORD PTR [r9+24]
	xor r13, r14
	ror r14, 56
	xor r8, r14
	mov r14, rax
	shr r14, 8
	xor r14, rax
	and r14, QWORD PTR [r9+16]
	xor rax, r14
	ror r14, 56
	xor rax, r14
	mov r14, rbx
	shr r14, 8
	xor r14, rbx
	and r14, QWORD PTR [r9+16]
	xor rbx, r14
	ror r14, 56
	xor rbx, r14
	mov r14, rcx
	shr r14, 8
	xor r14, rcx
	and r14, QWORD PTR [r9+16]
	xor rcx, r14
	ror r14, 56
	xor rcx, r14
	mov r14, r8
	shr r14, 8
	xor r14, r8
	and r14, QWORD PTR [r9+16]
	xor r8, r14
	ror r14, 56
	xor r8, r14
	mov r14, r10
	shr r14, 8
	xor r14, r10
	and r14, QWORD PTR [r9+16]
	xor r10, r14
	ror r14, 56
	xor r10, r14
	mov r14, r11
	shr r14, 8
	xor r14, r11
	and r14, QWORD PTR [r9+16]
	xor r11, r14
	ror r14, 56
	xor r11, r14
	mov r14, r12
	shr r14, 8
	xor r14, r12
	and r14, QWORD PTR [r9+16]
	xor r12, r14
	ror r14, 56
	xor r12, r14
	mov r14, r13
	shr r14, 8
	xor r14, r13
	and r14, QWORD PTR [r9+16]
	xor r13, r14
	ror r14, 56
	xor r13, r14
	mov r14, rax
	shr r14, 16
	xor r14, rax
	and r14, QWORD PTR [r9+8]
	xor rax, r14
	ror r14, 48
	xor rax, r14
	mov r14, rbx
	shr r14, 16
	xor r14, rbx
	and r14, QWORD PTR [r9+8]
	xor rbx, r14
	ror r14, 48
	xor rbx, r14
	mov r14, rcx
	shr r14, 16
	xor r14, rcx
	and r14, QWORD PTR [r9+8]
	xor rcx, r14
	ror r14, 48
	xor rcx, r14
	mov r14, r8
	shr r14, 16
	xor r14, r8
	and r14, QWORD PTR [r9+8]
	xor r8, r14
	ror r14, 48
	xor r8, r14
	mov r14, r10
	shr r14, 16
	xor r14, r10
	and r14, QWORD PTR [r9+8]
	xor r10, r14
	ror r14, 48
	xor r10, r14
	mov r14, r11
	shr r14, 16
	xor r14, r11
	and r14, QWORD PTR [r9+8]
	xor r11, r14
	ror r14, 48
	xor r11, r14
	mov r14, r12
	shr r14, 16
	xor r14, r12
	and r14, QWORD PTR [r9+8]
	xor r12, r14
	ror r14, 48
	xor r12, r14
	mov r14, r13
	shr r14, 16
	xor r14, r13
	and r14, QWORD PTR [r9+8]
	xor r13, r14
	ror r14, 48
	xor r13, r14
	mov QWORD PTR [r9+768], rax
	mov QWORD PTR [r9+896], r10
	mov QWORD PTR [r9+784], rbx
	mov QWORD PTR [r9+912], r11
	mov QWORD PTR [r9+800], rcx
	mov QWORD PTR [r9+928], r12
	mov QWORD PTR [r9+816], r8
	mov QWORD PTR [r9+944], r13
	mov rax, QWORD PTR [r9+832]
	mov r10, QWORD PTR [r9+960]
	mov rbx, QWORD PTR [r9+848]
	mov r11, QWORD PTR [r9+976]
	mov rcx, QWORD PTR [r9+864]
	mov r12, QWORD PTR [r9+992]
	mov r8, QWORD PTR [r9+880]
	mov r13, QWORD PTR [r9+1008]
	mov r14, rax
	shr r14, 8
	xor r14, r10
	and r14, QWORD PTR [r9+24]
	xor r10, r14
	ror r14, 56
	xor rax, r14
	mov r14, rbx
	shr r14, 8
	xor r14, r11
	and r14, QWORD PTR [r9+24]
	xor r11, r14
	ror r14, 56
	xor rbx, r14
	mov r14, rcx
	shr r14, 8
	xor r14, r12
	and r14, QWORD PTR [r9+24]
	xor r12, r14
	ror r14, 56
	xor rcx, r14
	mov r14, r8
	shr r14, 8
	xor r14, r13
	and r14, QWORD PTR [r9+24]
	xor r13, r14
	ror r14, 56
	xor r8, r14
	mov r14, rax
	shr r14, 8
	xor r14, rax
	and r14, QWORD PTR [r9+16]
	xor rax, r14
	ror r14, 56
	xor rax, r14
	mov r14, rbx
	shr r14, 8
	xor r14, rbx
	and r14, QWORD PTR [r9+16]
	xor rbx, r14
	ror r14, 56
	xor rbx, r14
	mov r14, rcx
	shr r14, 8
	xor r14, rcx
	and r14, QWORD PTR [r9+16]
	xor rcx, r14
	ror r14, 56
	xor rcx, r14
	mov r14, r8
	shr r14, 8
	xor r14, r8
	and r14, QWORD PTR [r9+16]
	xor r8, r14
	ror r14, 56
	xor r8, r14
	mov r14, r10
	shr r14, 8
	xor r14, r10
	and r14, QWORD PTR [r9+16]
	xor r10, r14
	ror r14, 56
	xor r10, r14
	mov r14, r11
	shr r14, 8
	xor r14, r11
	and r14, QWORD PTR [r9+16]
	xor r11, r14
	ror r14, 56
	xor r11, r14
	mov r14, r12
	shr r14, 8
	xor r14, r12
	and r14, QWORD PTR [r9+16]
	xor r12, r14
	ror r14, 56
	xor r12, r14
	mov r14, r13
	shr r14, 8
	xor r14, r13
	and r14, QWORD PTR [r9+16]
	xor r13, r14
	ror r14, 56
	xor r13, r14
	mov r14, rax
	shr r14, 16
	xor r14, rax
	and r14, QWORD PTR [r9+8]
	xor rax, r14
	ror r14, 48
	xor rax, r14
	mov r14, rbx
	shr r14, 16
	xor r14, rbx
	and r14, QWORD PTR [r9+8]
	xor rbx, r14
	ror r14, 48
	xor rbx, r14
	mov r14, rcx
	shr r14, 16
	xor r14, rcx
	and r14, QWORD PTR [r9+8]
	xor rcx, r14
	ror r14, 48
	xor rcx, r14
	mov r14, r8
	shr r14, 16
	xor r14, r8
	and r14, QWORD PTR [r9+8]
	xor r8, r14
	ror r14, 48
	xor r8, r14
	mov r14, r10
	shr r14, 16
	xor r14, r10
	and r14, QWORD PTR [r9+8]
	xor r10, r14
	ror r14, 48
	xor r10, r14
	mov r14, r11
	shr r14, 16
	xor r14, r11
	and r14, QWORD PTR [r9+8]
	xor r11, r14
	ror r14, 48
	xor r11, r14
	mov r14, r12
	shr r14, 16
	xor r14, r12
	and r14, QWORD PTR [r9+8]
	xor r12, r14
	ror r14, 48
	xor r12, r14
	mov r14, r13
	shr r14, 16
	xor r14, r13
	and r14, QWORD PTR [r9+8]
	xor r13, r14
	ror r14, 48
	xor r13, r14
	mov QWORD PTR [r9+832], rax
	mov QWORD PTR [r9+960], r10
	mov QWORD PTR [r9+848], rbx
	mov QWORD PTR [r9+976], r11
	mov QWORD PTR [r9+864], rcx
	mov QWORD PTR [r9+992], r12
	mov QWORD PTR [r9+880], r8
	mov QWORD PTR [r9+1008], r13
	mov rax, QWORD PTR [r9+776]
	mov r10, QWORD PTR [r9+904]
	mov rbx, QWORD PTR [r9+792]
	mov r11, QWORD PTR [r9+920]
	mov rcx, QWORD PTR [r9+808]
	mov r12, QWORD PTR [r9+936]
	mov r8, QWORD PTR [r9+824]
	mov r13, QWORD PTR [r9+952]
	mov r14, rax
	shr r14, 8
	xor r14, r10
	and r14, QWORD PTR [r9+24]
	xor r10, r14
	ror r14, 56
	xor rax, r14
	mov r14, rbx
	shr r14, 8
	xor r14, r11
	and r14, QWORD PTR [r9+24]
	xor r11, r14
	ror r14, 56
	xor rbx, r14
	mov r14, rcx
	shr r14, 8
	xor r14, r12
	and r14, QWORD PTR [r9+24]
	xor r12, r14
	ror r14, 56
	xor rcx, r14
	mov r14, r8
	shr r14, 8
	xor r14, r13
	and r14, QWORD PTR [r9+24]
	xor r13, r14
	ror r14, 56
	xor r8, r14
	mov r14, rax
	shr r14, 8
	xor r14, rax
	and r14, QWORD PTR [r9+16]
	xor rax, r14
	ror r14, 56
	xor rax, r14
	mov r14, rbx
	shr r14, 8
	xor r14, rbx
	and r14, QWORD PTR [r9+16]
	xor rbx, r14
	ror r14, 56
	xor rbx, r14
	mov r14, rcx
	shr r14, 8
	xor r14, rcx
	and r14, QWORD PTR [r9+16]
	xor rcx, r14
	ror r14, 56
	xor rcx, r14
	mov r14, r8
	shr r14, 8
	xor r14, r8
	and r14, QWORD PTR [r9+16]
	xor r8, r14
	ror r14, 56
	xor r8, r14
	mov r14, r10
	shr r14, 8
	xor r14, r10
	and r14, QWORD PTR [r9+16]
	xor r10, r14
	ror r14, 56
	xor r10, r14
	mov r14, r11
	shr r14, 8
	xor r14, r11
	and r14, QWORD PTR [r9+16]
	xor r11, r14
	ror r14, 56
	xor r11, r14
	mov r14, r12
	shr r14, 8
	xor r14, r12
	and r14, QWORD PTR [r9+16]
	xor r12, r14
	ror r14, 56
	xor r12, r14
	mov r14, r13
	shr r14, 8
	xor r14, r13
	and r14, QWORD PTR [r9+16]
	xor r13, r14
	ror r14, 56
	xor r13, r14
	mov r14, rax
	shr r14, 16
	xor r14, rax
	and r14, QWORD PTR [r9+8]
	xor rax, r14
	ror r14, 48
	xor rax, r14
	mov r14, rbx
	shr r14, 16
	xor r14, rbx
	and r14, QWORD PTR [r9+8]
	xor rbx, r14
	ror r14, 48
	xor rbx, r14
	mov r14, rcx
	shr r14, 16
	xor r14, rcx
	and r14, QWORD PTR [r9+8]
	xor rcx, r14
	ror r14, 48
	xor rcx, r14
	mov r14, r8
	shr r14, 16
	xor r14, r8
	and r14, QWORD PTR [r9+8]
	xor r8, r14
	ror r14, 48
	xor r8, r14
	mov r14, r10
	shr r14, 16
	xor r14, r10
	and r14, QWORD PTR [r9+8]
	xor r10, r14
	ror r14, 48
	xor r10, r14
	mov r14, r11
	shr r14, 16
	xor r14, r11
	and r14, QWORD PTR [r9+8]
	xor r11, r14
	ror r14, 48
	xor r11, r14
	mov r14, r12
	shr r14, 16
	xor r14, r12
	and r14, QWORD PTR [r9+8]
	xor r12, r14
	ror r14, 48
	xor r12, r14
	mov r14, r13
	shr r14, 16
	xor r14, r13
	and r14, QWORD PTR [r9+8]
	xor r13, r14
	ror r14, 48
	xor r13, r14
	mov QWORD PTR [r9+776], rax
	mov QWORD PTR [r9+904], r10
	mov QWORD PTR [r9+792], rbx
	mov QWORD PTR [r9+920], r11
	mov QWORD PTR [r9+808], rcx
	mov QWORD PTR [r9+936], r12
	mov QWORD PTR [r9+824], r8
	mov QWORD PTR [r9+952], r13
	mov rax, QWORD PTR [r9+840]
	mov r10, QWORD PTR [r9+968]
	mov rbx, QWORD PTR [r9+856]
	mov r11, QWORD PTR [r9+984]
	mov rcx, QWORD PTR [r9+872]
	mov r12, QWORD PTR [r9+1000]
	mov r8, QWORD PTR [r9+888]
	mov r13, QWORD PTR [r9+1016]
	mov r14, rax
	shr r14, 8
	xor r14, r10
	and r14, QWORD PTR [r9+24]
	xor r10, r14
	ror r14, 56
	xor rax, r14
	mov r14, rbx
	shr r14, 8
	xor r14, r11
	and r14, QWORD PTR [r9+24]
	xor r11, r14
	ror r14, 56
	xor rbx, r14
	mov r14, rcx
	shr r14, 8
	xor r14, r12
	and r14, QWORD PTR [r9+24]
	xor r12, r14
	ror r14, 56
	xor rcx, r14
	mov r14, r8
	shr r14, 8
	xor r14, r13
	and r14, QWORD PTR [r9+24]
	xor r13, r14
	ror r14, 56
	xor r8, r14
	mov r14, rax
	shr r14, 8
	xor r14, rax
	and r14, QWORD PTR [r9+16]
	xor rax, r14
	ror r14, 56
	xor rax, r14
	mov r14, rbx
	shr r14, 8
	xor r14, rbx
	and r14, QWORD PTR [r9+16]
	xor rbx, r14
	ror r14, 56
	xor rbx, r14
	mov r14, rcx
	shr r14, 8
	xor r14, rcx
	and r14, QWORD PTR [r9+16]
	xor rcx, r14
	ror r14, 56
	xor rcx, r14
	mov r14, r8
	shr r14, 8
	xor r14, r8
	and r14, QWORD PTR [r9+16]
	xor r8, r14
	ror r14, 56
	xor r8, r14
	mov r14, r10
	shr r14, 8
	xor r14, r10
	and r14, QWORD PTR [r9+16]
	xor r10, r14
	ror r14, 56
	xor r10, r14
	mov r14, r11
	shr r14, 8
	xor r14, r11
	and r14, QWORD PTR [r9+16]
	xor r11, r14
	ror r14, 56
	xor r11, r14
	mov r14, r12
	shr r14, 8
	xor r14, r12
	and r14, QWORD PTR [r9+16]
	xor r12, r14
	ror r14, 56
	xor r12, r14
	mov r14, r13
	shr r14, 8
	xor r14, r13
	and r14, QWORD PTR [r9+16]
	xor r13, r14
	ror r14, 56
	xor r13, r14
	mov r14, rax
	shr r14, 16
	xor r14, rax
	and r14, QWORD PTR [r9+8]
	xor rax, r14
	ror r14, 48
	xor rax, r14
	mov r14, rbx
	shr r14, 16
	xor r14, rbx
	and r14, QWORD PTR [r9+8]
	xor rbx, r14
	ror r14, 48
	xor rbx, r14
	mov r14, rcx
	shr r14, 16
	xor r14, rcx
	and r14, QWORD PTR [r9+8]
	xor rcx, r14
	ror r14, 48
	xor rcx, r14
	mov r14, r8
	shr r14, 16
	xor r14, r8
	and r14, QWORD PTR [r9+8]
	xor r8, r14
	ror r14, 48
	xor r8, r14
	mov r14, r10
	shr r14, 16
	xor r14, r10
	and r14, QWORD PTR [r9+8]
	xor r10, r14
	ror r14, 48
	xor r10, r14
	mov r14, r11
	shr r14, 16
	xor r14, r11
	and r14, QWORD PTR [r9+8]
	xor r11, r14
	ror r14, 48
	xor r11, r14
	mov r14, r12
	shr r14, 16
	xor r14, r12
	and r14, QWORD PTR [r9+8]
	xor r12, r14
	ror r14, 48
	xor r12, r14
	mov r14, r13
	shr r14, 16
	xor r14, r13
	and r14, QWORD PTR [r9+8]
	xor r13, r14
	ror r14, 48
	xor r13, r14
	mov QWORD PTR [r9+840], rax
	mov QWORD PTR [r9+968], r10
	mov QWORD PTR [r9+856], rbx
	mov QWORD PTR [r9+984], r11
	mov QWORD PTR [r9+872], rcx
	mov QWORD PTR [r9+1000], r12
	mov QWORD PTR [r9+888], r8
	mov QWORD PTR [r9+1016], r13
	ret
	.p2align 6
