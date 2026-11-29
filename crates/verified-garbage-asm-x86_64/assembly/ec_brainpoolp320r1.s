// The functions of `src/ec_brainpoolp320r1.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp320r1_public_key:
	mov r8, rdx
	mov rcx, rsi
	mov rdx, rsi
	call {vg_brainpoolp320r1_setup}
	call {vg_brainpoolp320r1_bits_p}
	call {vg_brainpoolp320r1_bits_n}
	mov rax, QWORD PTR [rdi+384]
	mov QWORD PTR [rdi+624], rax
	mov rax, QWORD PTR [rdi+392]
	mov QWORD PTR [rdi+632], rax
	mov rax, QWORD PTR [rdi+400]
	mov QWORD PTR [rdi+640], rax
	mov rax, QWORD PTR [rdi+408]
	mov QWORD PTR [rdi+648], rax
	mov rax, QWORD PTR [rdi+416]
	mov QWORD PTR [rdi+656], rax
	mov rax, QWORD PTR [rdi+424]
	mov QWORD PTR [rdi+664], rax
	mov rax, QWORD PTR [rdi+432]
	mov QWORD PTR [rdi+672], rax
	mov rax, QWORD PTR [rdi+440]
	mov QWORD PTR [rdi+680], rax
	mov rax, QWORD PTR [rdi+448]
	mov QWORD PTR [rdi+688], rax
	mov rax, QWORD PTR [rdi+456]
	mov QWORD PTR [rdi+696], rax
	movq xmm0, rbx
	movq xmm1, rbp
	movq xmm2, r12
	movq xmm3, r13
	movq xmm4, r14
	movq xmm5, r15
	mov ebx, 0
20:
	movzx eax, BYTE PTR [rdi+rbx*1+1304]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1864], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1865], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1866], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1867], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1868], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1869], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1870], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+1871], dl
	add rbx, 1
	cmp rbx, 40
	jne 20b
	mov rax, QWORD PTR [rdi+624]
	mov QWORD PTR [rdi+1224], rax
	mov rax, QWORD PTR [rdi+632]
	mov QWORD PTR [rdi+1232], rax
	mov rax, QWORD PTR [rdi+640]
	mov QWORD PTR [rdi+1240], rax
	mov rax, QWORD PTR [rdi+648]
	mov QWORD PTR [rdi+1248], rax
	mov rax, QWORD PTR [rdi+656]
	mov QWORD PTR [rdi+1256], rax
	mov rax, QWORD PTR [rdi+664]
	mov QWORD PTR [rdi+1664], rax
	mov rax, QWORD PTR [rdi+672]
	mov QWORD PTR [rdi+1672], rax
	mov rax, QWORD PTR [rdi+680]
	mov QWORD PTR [rdi+1680], rax
	mov rax, QWORD PTR [rdi+688]
	mov QWORD PTR [rdi+1688], rax
	mov rax, QWORD PTR [rdi+696]
	mov QWORD PTR [rdi+1696], rax
	mov rax, QWORD PTR [rdi+184]
	mov QWORD PTR [rdi+624], rax
	mov rax, QWORD PTR [rdi+192]
	mov QWORD PTR [rdi+632], rax
	mov rax, QWORD PTR [rdi+200]
	mov QWORD PTR [rdi+640], rax
	mov rax, QWORD PTR [rdi+208]
	mov QWORD PTR [rdi+648], rax
	mov rax, QWORD PTR [rdi+216]
	mov QWORD PTR [rdi+656], rax
	mov rax, QWORD PTR [rdi+264]
	mov QWORD PTR [rdi+664], rax
	mov rax, QWORD PTR [rdi+272]
	mov QWORD PTR [rdi+672], rax
	mov rax, QWORD PTR [rdi+280]
	mov QWORD PTR [rdi+680], rax
	mov rax, QWORD PTR [rdi+288]
	mov QWORD PTR [rdi+688], rax
	mov rax, QWORD PTR [rdi+296]
	mov QWORD PTR [rdi+696], rax
	mov rax, QWORD PTR [rdi+184]
	mov QWORD PTR [rdi+704], rax
	mov rax, QWORD PTR [rdi+192]
	mov QWORD PTR [rdi+712], rax
	mov rax, QWORD PTR [rdi+200]
	mov QWORD PTR [rdi+720], rax
	mov rax, QWORD PTR [rdi+208]
	mov QWORD PTR [rdi+728], rax
	mov rax, QWORD PTR [rdi+216]
	mov QWORD PTR [rdi+736], rax
	movabs rax, 7053452331654788352
	mov QWORD PTR [rdi+1264], rax
	movabs rax, -6986561034376603457
	mov QWORD PTR [rdi+1272], rax
	movabs rax, 6189360142709985548
	mov QWORD PTR [rdi+1280], rax
	movabs rax, -1011369721526533541
	mov QWORD PTR [rdi+1288], rax
	movabs rax, 1362199378405645001
	mov QWORD PTR [rdi+1296], rax
	mov ebx, 320
21:
	sub rbx, 1
	mov rax, QWORD PTR [rdi+624]
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+632]
	mov QWORD PTR [rdi+872], rax
	mov rax, QWORD PTR [rdi+640]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+648]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+656]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+664]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+672]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+680]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+688]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+696]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+704]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+712]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+720]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+728]
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rdi+976], rax
	call {vg_brainpoolp320r1_add_complete}
	mov rax, QWORD PTR [rdi+744]
	mov QWORD PTR [rdi+624], rax
	mov rax, QWORD PTR [rdi+752]
	mov QWORD PTR [rdi+632], rax
	mov rax, QWORD PTR [rdi+760]
	mov QWORD PTR [rdi+640], rax
	mov rax, QWORD PTR [rdi+768]
	mov QWORD PTR [rdi+648], rax
	mov rax, QWORD PTR [rdi+776]
	mov QWORD PTR [rdi+656], rax
	mov rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+664], rax
	mov rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+672], rax
	mov rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+680], rax
	mov rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+688], rax
	mov rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+696], rax
	mov rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+704], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [rdi+712], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [rdi+720], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [rdi+728], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+1224]
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+1232]
	mov QWORD PTR [rdi+872], rax
	mov rax, QWORD PTR [rdi+1240]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [rdi+1248]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [rdi+1256]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [rdi+1664]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [rdi+1672]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [rdi+1680]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [rdi+1688]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [rdi+1696]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [rdi+264]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [rdi+272]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [rdi+280]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [rdi+288]
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [rdi+296]
	mov QWORD PTR [rdi+976], rax
	call {vg_brainpoolp320r1_add_complete}
	movzx eax, BYTE PTR [rdi+rbx*1+1864]
	mov ecx, 0
	sub rcx, rax
	mov rax, QWORD PTR [rdi+624]
	mov rdx, QWORD PTR [rdi+744]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+624], rax
	mov rax, QWORD PTR [rdi+632]
	mov rdx, QWORD PTR [rdi+752]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+632], rax
	mov rax, QWORD PTR [rdi+640]
	mov rdx, QWORD PTR [rdi+760]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+640], rax
	mov rax, QWORD PTR [rdi+648]
	mov rdx, QWORD PTR [rdi+768]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+648], rax
	mov rax, QWORD PTR [rdi+656]
	mov rdx, QWORD PTR [rdi+776]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+656], rax
	mov rax, QWORD PTR [rdi+664]
	mov rdx, QWORD PTR [rdi+784]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+664], rax
	mov rax, QWORD PTR [rdi+672]
	mov rdx, QWORD PTR [rdi+792]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+672], rax
	mov rax, QWORD PTR [rdi+680]
	mov rdx, QWORD PTR [rdi+800]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+680], rax
	mov rax, QWORD PTR [rdi+688]
	mov rdx, QWORD PTR [rdi+808]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+688], rax
	mov rax, QWORD PTR [rdi+696]
	mov rdx, QWORD PTR [rdi+816]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+696], rax
	mov rax, QWORD PTR [rdi+704]
	mov rdx, QWORD PTR [rdi+824]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+704], rax
	mov rax, QWORD PTR [rdi+712]
	mov rdx, QWORD PTR [rdi+832]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+712], rax
	mov rax, QWORD PTR [rdi+720]
	mov rdx, QWORD PTR [rdi+840]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+720], rax
	mov rax, QWORD PTR [rdi+728]
	mov rdx, QWORD PTR [rdi+848]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+728], rax
	mov rax, QWORD PTR [rdi+736]
	mov rdx, QWORD PTR [rdi+856]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+736], rax
	test rbx, rbx
	jne 21b
	movq rbx, xmm0
	movq rbp, xmm1
	movq r12, xmm2
	movq r13, xmm3
	movq r14, xmm4
	movq r15, xmm5
	call {vg_brainpoolp320r1_inv_mod_p}
	call {vg_brainpoolp320r1_affine_x}
	mov r8d, 0
	mov r9d, 0
	mov r10d, 0
	mov r11d, 0
	mov r12d, 0
	mov r13d, 0
	mov r14d, 0
	mov rcx, QWORD PTR [rdi+664]
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rbp
	adc rdx, 0
	mov rbp, rdx
	add r13, rbp
	adc r14, 0
	movabs rcx, 4404128606415658601
	imul rcx, r8
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+96]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rbp
	adc rdx, 0
	mov rbp, rdx
	add r13, rbp
	adc r14, 0
	mov rcx, QWORD PTR [rdi+672]
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rbp
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r8, 0
	movabs rcx, 4404128606415658601
	imul rcx, r9
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+96]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rbp
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r8, 0
	mov rcx, QWORD PTR [rdi+680]
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rbp
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	movabs rcx, 4404128606415658601
	imul rcx, r10
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+96]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rbp
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, QWORD PTR [rdi+688]
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rbp
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	movabs rcx, 4404128606415658601
	imul rcx, r11
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+96]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rbp
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, QWORD PTR [rdi+696]
	mov rax, QWORD PTR [rdi+1224]
	mul rcx
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1232]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1240]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1248]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+1256]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rbp
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	movabs rcx, 4404128606415658601
	imul rcx, r12
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+96]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rbp
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rax, r13
	sub rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+144], rax
	mov rax, r14
	sbb rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+152], rax
	mov rax, r8
	sbb rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+160], rax
	mov rax, r9
	sbb rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+168], rax
	mov rax, r10
	sbb rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+176], rax
	mov rax, r11
	sbb rax, 0
	cmovae r13, QWORD PTR [rdi+144]
	cmovae r14, QWORD PTR [rdi+152]
	cmovae r8, QWORD PTR [rdi+160]
	cmovae r9, QWORD PTR [rdi+168]
	cmovae r10, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1584], r13
	mov QWORD PTR [rdi+1592], r14
	mov QWORD PTR [rdi+1600], r8
	mov QWORD PTR [rdi+1608], r9
	mov QWORD PTR [rdi+1616], r10
	mov r8d, 0
	mov r9d, 0
	mov r10d, 0
	mov r11d, 0
	mov r12d, 0
	mov r13d, 0
	mov r14d, 0
	mov rcx, QWORD PTR [rdi+1584]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+256]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rbp
	adc rdx, 0
	mov rbp, rdx
	add r13, rbp
	adc r14, 0
	movabs rcx, 4404128606415658601
	imul rcx, r8
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+96]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rbp
	adc rdx, 0
	mov rbp, rdx
	add r13, rbp
	adc r14, 0
	mov rcx, QWORD PTR [rdi+1592]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+256]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rbp
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r8, 0
	movabs rcx, 4404128606415658601
	imul rcx, r9
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+96]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rbp
	adc rdx, 0
	mov rbp, rdx
	add r14, rbp
	adc r8, 0
	mov rcx, QWORD PTR [rdi+1600]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+256]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rbp
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	movabs rcx, 4404128606415658601
	imul rcx, r10
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+96]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rbp
	adc rdx, 0
	mov rbp, rdx
	add r8, rbp
	adc r9, 0
	mov rcx, QWORD PTR [rdi+1608]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+256]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rbp
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	movabs rcx, 4404128606415658601
	imul rcx, r11
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+96]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rbp
	adc rdx, 0
	mov rbp, rdx
	add r9, rbp
	adc r10, 0
	mov rcx, QWORD PTR [rdi+1616]
	mov rax, QWORD PTR [rdi+224]
	mul rcx
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+232]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+240]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+248]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+256]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rbp
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	movabs rcx, 4404128606415658601
	imul rcx, r12
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r12, rax
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rbp
	adc rdx, 0
	mov rbp, rdx
	mov rax, QWORD PTR [rdi+96]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rbp
	adc rdx, 0
	mov rbp, rdx
	add r10, rbp
	adc r11, 0
	mov rax, r13
	sub rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rdi+144], rax
	mov rax, r14
	sbb rax, QWORD PTR [rdi+72]
	mov QWORD PTR [rdi+152], rax
	mov rax, r8
	sbb rax, QWORD PTR [rdi+80]
	mov QWORD PTR [rdi+160], rax
	mov rax, r9
	sbb rax, QWORD PTR [rdi+88]
	mov QWORD PTR [rdi+168], rax
	mov rax, r10
	sbb rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rdi+176], rax
	mov rax, r11
	sbb rax, 0
	cmovae r13, QWORD PTR [rdi+144]
	cmovae r14, QWORD PTR [rdi+152]
	cmovae r8, QWORD PTR [rdi+160]
	cmovae r9, QWORD PTR [rdi+168]
	cmovae r10, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+1784], r13
	mov QWORD PTR [rdi+1792], r14
	mov QWORD PTR [rdi+1800], r8
	mov QWORD PTR [rdi+1808], r9
	mov QWORD PTR [rdi+1816], r10
	mov rdx, QWORD PTR [rdi+1344]
	sub rdx, QWORD PTR [rdi+104]
	mov rdx, QWORD PTR [rdi+1352]
	sbb rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1360]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1368]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1376]
	sbb rdx, QWORD PTR [rdi+136]
	sbb rax, rax
	mov rbp, rax
	mov rdx, QWORD PTR [rdi+1344]
	or rdx, QWORD PTR [rdi+1352]
	or rdx, QWORD PTR [rdi+1360]
	or rdx, QWORD PTR [rdi+1368]
	or rdx, QWORD PTR [rdi+1376]
	mov ecx, 0
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rbp
	mov rax, QWORD PTR [rdi+1824]
	and rax, rdx
	mov QWORD PTR [rdi+1824], rax
	mov rdx, QWORD PTR [rdi+704]
	or rdx, QWORD PTR [rdi+712]
	or rdx, QWORD PTR [rdi+720]
	or rdx, QWORD PTR [rdi+728]
	or rdx, QWORD PTR [rdi+736]
	mov ecx, 0
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1824]
	and rax, rdx
	mov QWORD PTR [rdi+1824], rax
	mov rcx, QWORD PTR [rdi+1824]
	mov eax, 4
	and rax, rcx
	mov BYTE PTR [rsi], al
	mov rax, QWORD PTR [rdi+1464]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+33], rax
	mov rax, QWORD PTR [rdi+1472]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+25], rax
	mov rax, QWORD PTR [rdi+1480]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+17], rax
	mov rax, QWORD PTR [rdi+1488]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+9], rax
	mov rax, QWORD PTR [rdi+1496]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+1], rax
	mov rax, QWORD PTR [rdi+1784]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+73], rax
	mov rax, QWORD PTR [rdi+1792]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+65], rax
	mov rax, QWORD PTR [rdi+1800]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+57], rax
	mov rax, QWORD PTR [rdi+1808]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+49], rax
	mov rax, QWORD PTR [rdi+1816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+41], rax
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6
