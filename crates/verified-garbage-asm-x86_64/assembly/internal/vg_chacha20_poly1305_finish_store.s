// The functions of `src/internal/vg_chacha20_poly1305_finish_store.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_finish_store:
	.cfi_startproc
	vmovdqu YMMWORD PTR [rcx], ymm12
	vmovdqu YMMWORD PTR [rcx+32], ymm13
	vpunpckldq ymm12, ymm0, ymm1
	vpunpckhdq ymm13, ymm0, ymm1
	vpunpckldq ymm14, ymm2, ymm3
	vpunpckhdq ymm15, ymm2, ymm3
	vpunpcklqdq ymm0, ymm12, ymm14
	vpunpckhqdq ymm1, ymm12, ymm14
	vpunpcklqdq ymm2, ymm13, ymm15
	vpunpckhqdq ymm3, ymm13, ymm15
	vbroadcasti128 ymm14, XMMWORD PTR [rdi]
	vpaddd ymm0, ymm0, ymm14
	vpaddd ymm1, ymm1, ymm14
	vpaddd ymm2, ymm2, ymm14
	vpaddd ymm3, ymm3, ymm14
	vmovdqu XMMWORD PTR [rcx+608], xmm0
	vextracti128 xmm13, ymm0, 1
	vmovdqu XMMWORD PTR [rcx+864], xmm13
	vmovdqu XMMWORD PTR [rcx+672], xmm1
	vextracti128 xmm13, ymm1, 1
	vmovdqu XMMWORD PTR [rcx+928], xmm13
	vmovdqu XMMWORD PTR [rcx+736], xmm2
	vextracti128 xmm13, ymm2, 1
	vmovdqu XMMWORD PTR [rcx+992], xmm13
	vmovdqu XMMWORD PTR [rcx+800], xmm3
	vextracti128 xmm13, ymm3, 1
	vmovdqu XMMWORD PTR [rcx+1056], xmm13
	vpunpckldq ymm12, ymm4, ymm5
	vpunpckhdq ymm13, ymm4, ymm5
	vpunpckldq ymm14, ymm6, ymm7
	vpunpckhdq ymm15, ymm6, ymm7
	vpunpcklqdq ymm4, ymm12, ymm14
	vpunpckhqdq ymm5, ymm12, ymm14
	vpunpcklqdq ymm6, ymm13, ymm15
	vpunpckhqdq ymm7, ymm13, ymm15
	vbroadcasti128 ymm14, XMMWORD PTR [rdi+16]
	vpaddd ymm4, ymm4, ymm14
	vpaddd ymm5, ymm5, ymm14
	vpaddd ymm6, ymm6, ymm14
	vpaddd ymm7, ymm7, ymm14
	vmovdqu XMMWORD PTR [rcx+624], xmm4
	vextracti128 xmm13, ymm4, 1
	vmovdqu XMMWORD PTR [rcx+880], xmm13
	vmovdqu XMMWORD PTR [rcx+688], xmm5
	vextracti128 xmm13, ymm5, 1
	vmovdqu XMMWORD PTR [rcx+944], xmm13
	vmovdqu XMMWORD PTR [rcx+752], xmm6
	vextracti128 xmm13, ymm6, 1
	vmovdqu XMMWORD PTR [rcx+1008], xmm13
	vmovdqu XMMWORD PTR [rcx+816], xmm7
	vextracti128 xmm13, ymm7, 1
	vmovdqu XMMWORD PTR [rcx+1072], xmm13
	vmovdqu ymm15, YMMWORD PTR [rcx+192]
	vpaddd ymm8, ymm8, ymm15
	vpunpckldq ymm12, ymm8, ymm9
	vpunpckhdq ymm13, ymm8, ymm9
	vpunpckldq ymm14, ymm10, ymm11
	vpunpckhdq ymm15, ymm10, ymm11
	vpunpcklqdq ymm8, ymm12, ymm14
	vpunpckhqdq ymm9, ymm12, ymm14
	vpunpcklqdq ymm10, ymm13, ymm15
	vpunpckhqdq ymm11, ymm13, ymm15
	vbroadcasti128 ymm14, XMMWORD PTR [rdi+48]
	vpaddd ymm8, ymm8, ymm14
	vpaddd ymm9, ymm9, ymm14
	vpaddd ymm10, ymm10, ymm14
	vpaddd ymm11, ymm11, ymm14
	vmovdqu XMMWORD PTR [rcx+656], xmm8
	vextracti128 xmm13, ymm8, 1
	vmovdqu XMMWORD PTR [rcx+912], xmm13
	vmovdqu XMMWORD PTR [rcx+720], xmm9
	vextracti128 xmm13, ymm9, 1
	vmovdqu XMMWORD PTR [rcx+976], xmm13
	vmovdqu XMMWORD PTR [rcx+784], xmm10
	vextracti128 xmm13, ymm10, 1
	vmovdqu XMMWORD PTR [rcx+1040], xmm13
	vmovdqu XMMWORD PTR [rcx+848], xmm11
	vextracti128 xmm13, ymm11, 1
	vmovdqu XMMWORD PTR [rcx+1104], xmm13
	vmovdqu ymm0, YMMWORD PTR [rcx]
	vmovdqu ymm1, YMMWORD PTR [rcx+32]
	vmovdqu ymm2, YMMWORD PTR [rcx+64]
	vmovdqu ymm3, YMMWORD PTR [rcx+96]
	vpunpckldq ymm12, ymm0, ymm1
	vpunpckhdq ymm13, ymm0, ymm1
	vpunpckldq ymm14, ymm2, ymm3
	vpunpckhdq ymm15, ymm2, ymm3
	vpunpcklqdq ymm0, ymm12, ymm14
	vpunpckhqdq ymm1, ymm12, ymm14
	vpunpcklqdq ymm2, ymm13, ymm15
	vpunpckhqdq ymm3, ymm13, ymm15
	vbroadcasti128 ymm14, XMMWORD PTR [rdi+32]
	vpaddd ymm0, ymm0, ymm14
	vpaddd ymm1, ymm1, ymm14
	vpaddd ymm2, ymm2, ymm14
	vpaddd ymm3, ymm3, ymm14
	vmovdqu XMMWORD PTR [rcx+640], xmm0
	vextracti128 xmm13, ymm0, 1
	vmovdqu XMMWORD PTR [rcx+896], xmm13
	vmovdqu XMMWORD PTR [rcx+704], xmm1
	vextracti128 xmm13, ymm1, 1
	vmovdqu XMMWORD PTR [rcx+960], xmm13
	vmovdqu XMMWORD PTR [rcx+768], xmm2
	vextracti128 xmm13, ymm2, 1
	vmovdqu XMMWORD PTR [rcx+1024], xmm13
	vmovdqu XMMWORD PTR [rcx+832], xmm3
	vextracti128 xmm13, ymm3, 1
	vmovdqu XMMWORD PTR [rcx+1088], xmm13
	ret
	.cfi_endproc
	.p2align 6
