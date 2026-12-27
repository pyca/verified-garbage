// The functions of `src/internal/vg_p521_tree_leaf_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_tree_leaf_ifma:
	call {vg_p521_hcomb_point_ifma}
	vmovq QWORD PTR [r15], xmm0
	vpsrldq xmm0, xmm0, 8
	vmovq QWORD PTR [r15+352], xmm0
	vmovq QWORD PTR [r15+32], xmm1
	vpsrldq xmm1, xmm1, 8
	vmovq QWORD PTR [r15+384], xmm1
	vmovq QWORD PTR [r15+64], xmm2
	vpsrldq xmm2, xmm2, 8
	vmovq QWORD PTR [r15+416], xmm2
	vmovq QWORD PTR [r15+96], xmm3
	vpsrldq xmm3, xmm3, 8
	vmovq QWORD PTR [r15+448], xmm3
	vmovq QWORD PTR [r15+128], xmm4
	vpsrldq xmm4, xmm4, 8
	vmovq QWORD PTR [r15+480], xmm4
	vmovq QWORD PTR [r15+160], xmm5
	vpsrldq xmm5, xmm5, 8
	vmovq QWORD PTR [r15+512], xmm5
	vmovq QWORD PTR [r15+192], xmm6
	vpsrldq xmm6, xmm6, 8
	vmovq QWORD PTR [r15+544], xmm6
	vmovq QWORD PTR [r15+224], xmm7
	vpsrldq xmm7, xmm7, 8
	vmovq QWORD PTR [r15+576], xmm7
	vmovq QWORD PTR [r15+256], xmm8
	vpsrldq xmm8, xmm8, 8
	vmovq QWORD PTR [r15+608], xmm8
	vmovq QWORD PTR [r15+288], xmm9
	vpsrldq xmm9, xmm9, 8
	vmovq QWORD PTR [r15+640], xmm9
	vmovq QWORD PTR [r15+320], xmm10
	vpsrldq xmm10, xmm10, 8
	vmovq QWORD PTR [r15+672], xmm10
	add rbx, 1
	call {vg_p521_hcomb_point_ifma}
	vmovq QWORD PTR [r15+8], xmm0
	vpsrldq xmm0, xmm0, 8
	vmovq QWORD PTR [r15+360], xmm0
	vmovq QWORD PTR [r15+40], xmm1
	vpsrldq xmm1, xmm1, 8
	vmovq QWORD PTR [r15+392], xmm1
	vmovq QWORD PTR [r15+72], xmm2
	vpsrldq xmm2, xmm2, 8
	vmovq QWORD PTR [r15+424], xmm2
	vmovq QWORD PTR [r15+104], xmm3
	vpsrldq xmm3, xmm3, 8
	vmovq QWORD PTR [r15+456], xmm3
	vmovq QWORD PTR [r15+136], xmm4
	vpsrldq xmm4, xmm4, 8
	vmovq QWORD PTR [r15+488], xmm4
	vmovq QWORD PTR [r15+168], xmm5
	vpsrldq xmm5, xmm5, 8
	vmovq QWORD PTR [r15+520], xmm5
	vmovq QWORD PTR [r15+200], xmm6
	vpsrldq xmm6, xmm6, 8
	vmovq QWORD PTR [r15+552], xmm6
	vmovq QWORD PTR [r15+232], xmm7
	vpsrldq xmm7, xmm7, 8
	vmovq QWORD PTR [r15+584], xmm7
	vmovq QWORD PTR [r15+264], xmm8
	vpsrldq xmm8, xmm8, 8
	vmovq QWORD PTR [r15+616], xmm8
	vmovq QWORD PTR [r15+296], xmm9
	vpsrldq xmm9, xmm9, 8
	vmovq QWORD PTR [r15+648], xmm9
	vmovq QWORD PTR [r15+328], xmm10
	vpsrldq xmm10, xmm10, 8
	vmovq QWORD PTR [r15+680], xmm10
	add rbx, 1
	call {vg_p521_hcomb_point_ifma}
	vmovq QWORD PTR [r15+16], xmm0
	vpsrldq xmm0, xmm0, 8
	vmovq QWORD PTR [r15+368], xmm0
	vmovq QWORD PTR [r15+48], xmm1
	vpsrldq xmm1, xmm1, 8
	vmovq QWORD PTR [r15+400], xmm1
	vmovq QWORD PTR [r15+80], xmm2
	vpsrldq xmm2, xmm2, 8
	vmovq QWORD PTR [r15+432], xmm2
	vmovq QWORD PTR [r15+112], xmm3
	vpsrldq xmm3, xmm3, 8
	vmovq QWORD PTR [r15+464], xmm3
	vmovq QWORD PTR [r15+144], xmm4
	vpsrldq xmm4, xmm4, 8
	vmovq QWORD PTR [r15+496], xmm4
	vmovq QWORD PTR [r15+176], xmm5
	vpsrldq xmm5, xmm5, 8
	vmovq QWORD PTR [r15+528], xmm5
	vmovq QWORD PTR [r15+208], xmm6
	vpsrldq xmm6, xmm6, 8
	vmovq QWORD PTR [r15+560], xmm6
	vmovq QWORD PTR [r15+240], xmm7
	vpsrldq xmm7, xmm7, 8
	vmovq QWORD PTR [r15+592], xmm7
	vmovq QWORD PTR [r15+272], xmm8
	vpsrldq xmm8, xmm8, 8
	vmovq QWORD PTR [r15+624], xmm8
	vmovq QWORD PTR [r15+304], xmm9
	vpsrldq xmm9, xmm9, 8
	vmovq QWORD PTR [r15+656], xmm9
	vmovq QWORD PTR [r15+336], xmm10
	vpsrldq xmm10, xmm10, 8
	vmovq QWORD PTR [r15+688], xmm10
	add rbx, 1
	call {vg_p521_hcomb_point_ifma}
	vmovq QWORD PTR [r15+24], xmm0
	vpsrldq xmm0, xmm0, 8
	vmovq QWORD PTR [r15+376], xmm0
	vmovq QWORD PTR [r15+56], xmm1
	vpsrldq xmm1, xmm1, 8
	vmovq QWORD PTR [r15+408], xmm1
	vmovq QWORD PTR [r15+88], xmm2
	vpsrldq xmm2, xmm2, 8
	vmovq QWORD PTR [r15+440], xmm2
	vmovq QWORD PTR [r15+120], xmm3
	vpsrldq xmm3, xmm3, 8
	vmovq QWORD PTR [r15+472], xmm3
	vmovq QWORD PTR [r15+152], xmm4
	vpsrldq xmm4, xmm4, 8
	vmovq QWORD PTR [r15+504], xmm4
	vmovq QWORD PTR [r15+184], xmm5
	vpsrldq xmm5, xmm5, 8
	vmovq QWORD PTR [r15+536], xmm5
	vmovq QWORD PTR [r15+216], xmm6
	vpsrldq xmm6, xmm6, 8
	vmovq QWORD PTR [r15+568], xmm6
	vmovq QWORD PTR [r15+248], xmm7
	vpsrldq xmm7, xmm7, 8
	vmovq QWORD PTR [r15+600], xmm7
	vmovq QWORD PTR [r15+280], xmm8
	vpsrldq xmm8, xmm8, 8
	vmovq QWORD PTR [r15+632], xmm8
	vmovq QWORD PTR [r15+312], xmm9
	vpsrldq xmm9, xmm9, 8
	vmovq QWORD PTR [r15+664], xmm9
	vmovq QWORD PTR [r15+344], xmm10
	vpsrldq xmm10, xmm10, 8
	vmovq QWORD PTR [r15+696], xmm10
	add rbx, 1
	ret
	.p2align 6
