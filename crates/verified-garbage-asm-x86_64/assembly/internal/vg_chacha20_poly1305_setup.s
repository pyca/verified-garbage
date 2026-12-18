// The functions of `src/internal/vg_chacha20_poly1305_setup.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_setup:
	.cfi_startproc
	vbroadcasti128 ymm12, XMMWORD PTR [rdi]
	vpshufd ymm0, ymm12, 0
	vpshufd ymm1, ymm12, 85
	vpshufd ymm2, ymm12, 170
	vpshufd ymm3, ymm12, 255
	vbroadcasti128 ymm12, XMMWORD PTR [rdi+16]
	vpshufd ymm4, ymm12, 0
	vpshufd ymm5, ymm12, 85
	vpshufd ymm6, ymm12, 170
	vpshufd ymm7, ymm12, 255
	vbroadcasti128 ymm12, XMMWORD PTR [rdi+48]
	vpshufd ymm8, ymm12, 0
	vpshufd ymm9, ymm12, 85
	vpshufd ymm10, ymm12, 170
	vpshufd ymm11, ymm12, 255
	vmovdqu ymm13, YMMWORD PTR [rcx+192]
	vpaddd ymm8, ymm8, ymm13
	vbroadcasti128 ymm14, XMMWORD PTR [rdi+32]
	vpshufd ymm12, ymm14, 0
	vpshufd ymm13, ymm14, 85
	vpshufd ymm15, ymm14, 170
	vmovdqu YMMWORD PTR [rcx+64], ymm15
	vpshufd ymm15, ymm14, 255
	vmovdqu YMMWORD PTR [rcx+96], ymm15
	vmovdqu ymm15, YMMWORD PTR [rcx+128]
	ret
	.cfi_endproc
	.p2align 6
