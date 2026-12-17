// The functions of `src/internal/vg_wipe_2664_avx512_aligned.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_wipe_2664_avx512_aligned:
	sub rsp, 2664
	test byte ptr [rsp], 0
	mov r11, rsp
	add r11, 32
	and r11, -32
	vmovdqu YMMWORD PTR [rsp], ymm0
	vmovdqu YMMWORD PTR [r11], ymm0
	vmovdqu YMMWORD PTR [r11+32], ymm0
	vmovdqu YMMWORD PTR [r11+64], ymm0
	vmovdqu YMMWORD PTR [r11+96], ymm0
	vmovdqu YMMWORD PTR [r11+128], ymm0
	vmovdqu YMMWORD PTR [r11+160], ymm0
	vmovdqu YMMWORD PTR [r11+192], ymm0
	vmovdqu YMMWORD PTR [r11+224], ymm0
	vmovdqu YMMWORD PTR [r11+256], ymm0
	vmovdqu YMMWORD PTR [r11+288], ymm0
	vmovdqu YMMWORD PTR [r11+320], ymm0
	vmovdqu YMMWORD PTR [r11+352], ymm0
	vmovdqu YMMWORD PTR [r11+384], ymm0
	vmovdqu YMMWORD PTR [r11+416], ymm0
	vmovdqu YMMWORD PTR [r11+448], ymm0
	vmovdqu YMMWORD PTR [r11+480], ymm0
	vmovdqu YMMWORD PTR [r11+512], ymm0
	vmovdqu YMMWORD PTR [r11+544], ymm0
	vmovdqu YMMWORD PTR [r11+576], ymm0
	vmovdqu YMMWORD PTR [r11+608], ymm0
	vmovdqu YMMWORD PTR [r11+640], ymm0
	vmovdqu YMMWORD PTR [r11+672], ymm0
	vmovdqu YMMWORD PTR [r11+704], ymm0
	vmovdqu YMMWORD PTR [r11+736], ymm0
	vmovdqu YMMWORD PTR [r11+768], ymm0
	vmovdqu YMMWORD PTR [r11+800], ymm0
	vmovdqu YMMWORD PTR [r11+832], ymm0
	vmovdqu YMMWORD PTR [r11+864], ymm0
	vmovdqu YMMWORD PTR [r11+896], ymm0
	vmovdqu YMMWORD PTR [r11+928], ymm0
	vmovdqu YMMWORD PTR [r11+960], ymm0
	vmovdqu YMMWORD PTR [r11+992], ymm0
	vmovdqu YMMWORD PTR [r11+1024], ymm0
	vmovdqu YMMWORD PTR [r11+1056], ymm0
	vmovdqu YMMWORD PTR [r11+1088], ymm0
	vmovdqu YMMWORD PTR [r11+1120], ymm0
	vmovdqu YMMWORD PTR [r11+1152], ymm0
	vmovdqu YMMWORD PTR [r11+1184], ymm0
	vmovdqu YMMWORD PTR [r11+1216], ymm0
	vmovdqu YMMWORD PTR [r11+1248], ymm0
	vmovdqu YMMWORD PTR [r11+1280], ymm0
	vmovdqu YMMWORD PTR [r11+1312], ymm0
	vmovdqu YMMWORD PTR [r11+1344], ymm0
	vmovdqu YMMWORD PTR [r11+1376], ymm0
	vmovdqu YMMWORD PTR [r11+1408], ymm0
	vmovdqu YMMWORD PTR [r11+1440], ymm0
	vmovdqu YMMWORD PTR [r11+1472], ymm0
	vmovdqu YMMWORD PTR [r11+1504], ymm0
	vmovdqu YMMWORD PTR [r11+1536], ymm0
	vmovdqu YMMWORD PTR [r11+1568], ymm0
	vmovdqu YMMWORD PTR [r11+1600], ymm0
	vmovdqu YMMWORD PTR [r11+1632], ymm0
	vmovdqu YMMWORD PTR [r11+1664], ymm0
	vmovdqu YMMWORD PTR [r11+1696], ymm0
	vmovdqu YMMWORD PTR [r11+1728], ymm0
	vmovdqu YMMWORD PTR [r11+1760], ymm0
	vmovdqu YMMWORD PTR [r11+1792], ymm0
	vmovdqu YMMWORD PTR [r11+1824], ymm0
	vmovdqu YMMWORD PTR [r11+1856], ymm0
	vmovdqu YMMWORD PTR [r11+1888], ymm0
	vmovdqu YMMWORD PTR [r11+1920], ymm0
	vmovdqu YMMWORD PTR [r11+1952], ymm0
	vmovdqu YMMWORD PTR [r11+1984], ymm0
	vmovdqu YMMWORD PTR [r11+2016], ymm0
	vmovdqu YMMWORD PTR [r11+2048], ymm0
	vmovdqu YMMWORD PTR [r11+2080], ymm0
	vmovdqu YMMWORD PTR [r11+2112], ymm0
	vmovdqu YMMWORD PTR [r11+2144], ymm0
	vmovdqu YMMWORD PTR [r11+2176], ymm0
	vmovdqu YMMWORD PTR [r11+2208], ymm0
	vmovdqu YMMWORD PTR [r11+2240], ymm0
	vmovdqu YMMWORD PTR [r11+2272], ymm0
	vmovdqu YMMWORD PTR [r11+2304], ymm0
	vmovdqu YMMWORD PTR [r11+2336], ymm0
	vmovdqu YMMWORD PTR [r11+2368], ymm0
	vmovdqu YMMWORD PTR [r11+2400], ymm0
	vmovdqu YMMWORD PTR [r11+2432], ymm0
	vmovdqu YMMWORD PTR [r11+2464], ymm0
	vmovdqu YMMWORD PTR [r11+2496], ymm0
	vmovdqu YMMWORD PTR [r11+2528], ymm0
	vmovdqu YMMWORD PTR [r11+2560], ymm0
	vmovdqu YMMWORD PTR [r11+2592], ymm0
	vmovdqu YMMWORD PTR [rsp+2624], ymm0
	vmovdqu YMMWORD PTR [rsp+2632], ymm0
	xor r11d, r11d
	add rsp, 2664
	ret
	.p2align 6
