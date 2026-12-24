// The functions of `src/internal/vg_p384_chain_win2_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_chain_win2_ifma:
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1152]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1664]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+1920]
	vpermq ymm19, ymm16, 164
	vpermq ymm20, ymm17, 164
	vpermq ymm21, ymm18, 164
	vmovdqu64 YMMWORD PTR [rdi+1152], ymm19
	vmovdqu64 YMMWORD PTR [rdi+1664], ymm20
	vmovdqu64 YMMWORD PTR [rdi+1920], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1184]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1696]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+1952]
	vpermq ymm19, ymm16, 164
	vpermq ymm20, ymm17, 164
	vpermq ymm21, ymm18, 164
	vmovdqu64 YMMWORD PTR [rdi+1184], ymm19
	vmovdqu64 YMMWORD PTR [rdi+1696], ymm20
	vmovdqu64 YMMWORD PTR [rdi+1952], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1216]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1728]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+1984]
	vpermq ymm19, ymm16, 164
	vpermq ymm20, ymm17, 164
	vpermq ymm21, ymm18, 164
	vmovdqu64 YMMWORD PTR [rdi+1216], ymm19
	vmovdqu64 YMMWORD PTR [rdi+1728], ymm20
	vmovdqu64 YMMWORD PTR [rdi+1984], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1248]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1760]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2016]
	vpermq ymm19, ymm16, 164
	vpermq ymm20, ymm17, 164
	vpermq ymm21, ymm18, 164
	vmovdqu64 YMMWORD PTR [rdi+1248], ymm19
	vmovdqu64 YMMWORD PTR [rdi+1760], ymm20
	vmovdqu64 YMMWORD PTR [rdi+2016], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1280]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1792]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2048]
	vpermq ymm19, ymm16, 164
	vpermq ymm20, ymm17, 164
	vpermq ymm21, ymm18, 164
	vmovdqu64 YMMWORD PTR [rdi+1280], ymm19
	vmovdqu64 YMMWORD PTR [rdi+1792], ymm20
	vmovdqu64 YMMWORD PTR [rdi+2048], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1312]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1824]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2080]
	vpermq ymm19, ymm16, 164
	vpermq ymm20, ymm17, 164
	vpermq ymm21, ymm18, 164
	vmovdqu64 YMMWORD PTR [rdi+1312], ymm19
	vmovdqu64 YMMWORD PTR [rdi+1824], ymm20
	vmovdqu64 YMMWORD PTR [rdi+2080], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1344]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1856]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2112]
	vpermq ymm19, ymm16, 164
	vpermq ymm20, ymm17, 164
	vpermq ymm21, ymm18, 164
	vmovdqu64 YMMWORD PTR [rdi+1344], ymm19
	vmovdqu64 YMMWORD PTR [rdi+1856], ymm20
	vmovdqu64 YMMWORD PTR [rdi+2112], ymm21
	vmovdqu64 ymm16, YMMWORD PTR [rdi+1376]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+1888]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2144]
	vpermq ymm19, ymm16, 164
	vpermq ymm20, ymm17, 164
	vpermq ymm21, ymm18, 164
	vmovdqu64 YMMWORD PTR [rdi+1376], ymm19
	vmovdqu64 YMMWORD PTR [rdi+1888], ymm20
	vmovdqu64 YMMWORD PTR [rdi+2144], ymm21
	call {vg_p384_chain_win_ifma}
	ret
	.p2align 6
