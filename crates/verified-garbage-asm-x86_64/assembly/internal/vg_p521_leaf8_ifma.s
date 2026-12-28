// The functions of `src/internal/vg_p521_leaf8_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_leaf8_ifma:
	call {vg_p521_hcomb_point_ifma}
	vmovq QWORD PTR [r15], xmm0
	vpsrldq xmm0, xmm0, 8
	vmovq QWORD PTR [r15+704], xmm0
	vmovq QWORD PTR [r15+64], xmm1
	vpsrldq xmm1, xmm1, 8
	vmovq QWORD PTR [r15+768], xmm1
	vmovq QWORD PTR [r15+128], xmm2
	vpsrldq xmm2, xmm2, 8
	vmovq QWORD PTR [r15+832], xmm2
	vmovq QWORD PTR [r15+192], xmm3
	vpsrldq xmm3, xmm3, 8
	vmovq QWORD PTR [r15+896], xmm3
	vmovq QWORD PTR [r15+256], xmm4
	vpsrldq xmm4, xmm4, 8
	vmovq QWORD PTR [r15+960], xmm4
	vmovq QWORD PTR [r15+320], xmm5
	vpsrldq xmm5, xmm5, 8
	vmovq QWORD PTR [r15+1024], xmm5
	vmovq QWORD PTR [r15+384], xmm6
	vpsrldq xmm6, xmm6, 8
	vmovq QWORD PTR [r15+1088], xmm6
	vmovq QWORD PTR [r15+448], xmm7
	vpsrldq xmm7, xmm7, 8
	vmovq QWORD PTR [r15+1152], xmm7
	vmovq QWORD PTR [r15+512], xmm8
	vpsrldq xmm8, xmm8, 8
	vmovq QWORD PTR [r15+1216], xmm8
	vmovq QWORD PTR [r15+576], xmm9
	vpsrldq xmm9, xmm9, 8
	vmovq QWORD PTR [r15+1280], xmm9
	vmovq QWORD PTR [r15+640], xmm10
	vpsrldq xmm10, xmm10, 8
	vmovq QWORD PTR [r15+1344], xmm10
	add rbx, 1
	call {vg_p521_hcomb_point_ifma}
	vmovq QWORD PTR [r15+8], xmm0
	vpsrldq xmm0, xmm0, 8
	vmovq QWORD PTR [r15+712], xmm0
	vmovq QWORD PTR [r15+72], xmm1
	vpsrldq xmm1, xmm1, 8
	vmovq QWORD PTR [r15+776], xmm1
	vmovq QWORD PTR [r15+136], xmm2
	vpsrldq xmm2, xmm2, 8
	vmovq QWORD PTR [r15+840], xmm2
	vmovq QWORD PTR [r15+200], xmm3
	vpsrldq xmm3, xmm3, 8
	vmovq QWORD PTR [r15+904], xmm3
	vmovq QWORD PTR [r15+264], xmm4
	vpsrldq xmm4, xmm4, 8
	vmovq QWORD PTR [r15+968], xmm4
	vmovq QWORD PTR [r15+328], xmm5
	vpsrldq xmm5, xmm5, 8
	vmovq QWORD PTR [r15+1032], xmm5
	vmovq QWORD PTR [r15+392], xmm6
	vpsrldq xmm6, xmm6, 8
	vmovq QWORD PTR [r15+1096], xmm6
	vmovq QWORD PTR [r15+456], xmm7
	vpsrldq xmm7, xmm7, 8
	vmovq QWORD PTR [r15+1160], xmm7
	vmovq QWORD PTR [r15+520], xmm8
	vpsrldq xmm8, xmm8, 8
	vmovq QWORD PTR [r15+1224], xmm8
	vmovq QWORD PTR [r15+584], xmm9
	vpsrldq xmm9, xmm9, 8
	vmovq QWORD PTR [r15+1288], xmm9
	vmovq QWORD PTR [r15+648], xmm10
	vpsrldq xmm10, xmm10, 8
	vmovq QWORD PTR [r15+1352], xmm10
	add rbx, 1
	call {vg_p521_hcomb_point_ifma}
	vmovq QWORD PTR [r15+16], xmm0
	vpsrldq xmm0, xmm0, 8
	vmovq QWORD PTR [r15+720], xmm0
	vmovq QWORD PTR [r15+80], xmm1
	vpsrldq xmm1, xmm1, 8
	vmovq QWORD PTR [r15+784], xmm1
	vmovq QWORD PTR [r15+144], xmm2
	vpsrldq xmm2, xmm2, 8
	vmovq QWORD PTR [r15+848], xmm2
	vmovq QWORD PTR [r15+208], xmm3
	vpsrldq xmm3, xmm3, 8
	vmovq QWORD PTR [r15+912], xmm3
	vmovq QWORD PTR [r15+272], xmm4
	vpsrldq xmm4, xmm4, 8
	vmovq QWORD PTR [r15+976], xmm4
	vmovq QWORD PTR [r15+336], xmm5
	vpsrldq xmm5, xmm5, 8
	vmovq QWORD PTR [r15+1040], xmm5
	vmovq QWORD PTR [r15+400], xmm6
	vpsrldq xmm6, xmm6, 8
	vmovq QWORD PTR [r15+1104], xmm6
	vmovq QWORD PTR [r15+464], xmm7
	vpsrldq xmm7, xmm7, 8
	vmovq QWORD PTR [r15+1168], xmm7
	vmovq QWORD PTR [r15+528], xmm8
	vpsrldq xmm8, xmm8, 8
	vmovq QWORD PTR [r15+1232], xmm8
	vmovq QWORD PTR [r15+592], xmm9
	vpsrldq xmm9, xmm9, 8
	vmovq QWORD PTR [r15+1296], xmm9
	vmovq QWORD PTR [r15+656], xmm10
	vpsrldq xmm10, xmm10, 8
	vmovq QWORD PTR [r15+1360], xmm10
	add rbx, 1
	call {vg_p521_hcomb_point_ifma}
	vmovq QWORD PTR [r15+24], xmm0
	vpsrldq xmm0, xmm0, 8
	vmovq QWORD PTR [r15+728], xmm0
	vmovq QWORD PTR [r15+88], xmm1
	vpsrldq xmm1, xmm1, 8
	vmovq QWORD PTR [r15+792], xmm1
	vmovq QWORD PTR [r15+152], xmm2
	vpsrldq xmm2, xmm2, 8
	vmovq QWORD PTR [r15+856], xmm2
	vmovq QWORD PTR [r15+216], xmm3
	vpsrldq xmm3, xmm3, 8
	vmovq QWORD PTR [r15+920], xmm3
	vmovq QWORD PTR [r15+280], xmm4
	vpsrldq xmm4, xmm4, 8
	vmovq QWORD PTR [r15+984], xmm4
	vmovq QWORD PTR [r15+344], xmm5
	vpsrldq xmm5, xmm5, 8
	vmovq QWORD PTR [r15+1048], xmm5
	vmovq QWORD PTR [r15+408], xmm6
	vpsrldq xmm6, xmm6, 8
	vmovq QWORD PTR [r15+1112], xmm6
	vmovq QWORD PTR [r15+472], xmm7
	vpsrldq xmm7, xmm7, 8
	vmovq QWORD PTR [r15+1176], xmm7
	vmovq QWORD PTR [r15+536], xmm8
	vpsrldq xmm8, xmm8, 8
	vmovq QWORD PTR [r15+1240], xmm8
	vmovq QWORD PTR [r15+600], xmm9
	vpsrldq xmm9, xmm9, 8
	vmovq QWORD PTR [r15+1304], xmm9
	vmovq QWORD PTR [r15+664], xmm10
	vpsrldq xmm10, xmm10, 8
	vmovq QWORD PTR [r15+1368], xmm10
	add rbx, 41
	call {vg_p521_hcomb_point_ifma}
	vmovq QWORD PTR [r15+32], xmm0
	vpsrldq xmm0, xmm0, 8
	vmovq QWORD PTR [r15+736], xmm0
	vmovq QWORD PTR [r15+96], xmm1
	vpsrldq xmm1, xmm1, 8
	vmovq QWORD PTR [r15+800], xmm1
	vmovq QWORD PTR [r15+160], xmm2
	vpsrldq xmm2, xmm2, 8
	vmovq QWORD PTR [r15+864], xmm2
	vmovq QWORD PTR [r15+224], xmm3
	vpsrldq xmm3, xmm3, 8
	vmovq QWORD PTR [r15+928], xmm3
	vmovq QWORD PTR [r15+288], xmm4
	vpsrldq xmm4, xmm4, 8
	vmovq QWORD PTR [r15+992], xmm4
	vmovq QWORD PTR [r15+352], xmm5
	vpsrldq xmm5, xmm5, 8
	vmovq QWORD PTR [r15+1056], xmm5
	vmovq QWORD PTR [r15+416], xmm6
	vpsrldq xmm6, xmm6, 8
	vmovq QWORD PTR [r15+1120], xmm6
	vmovq QWORD PTR [r15+480], xmm7
	vpsrldq xmm7, xmm7, 8
	vmovq QWORD PTR [r15+1184], xmm7
	vmovq QWORD PTR [r15+544], xmm8
	vpsrldq xmm8, xmm8, 8
	vmovq QWORD PTR [r15+1248], xmm8
	vmovq QWORD PTR [r15+608], xmm9
	vpsrldq xmm9, xmm9, 8
	vmovq QWORD PTR [r15+1312], xmm9
	vmovq QWORD PTR [r15+672], xmm10
	vpsrldq xmm10, xmm10, 8
	vmovq QWORD PTR [r15+1376], xmm10
	add rbx, 1
	call {vg_p521_hcomb_point_ifma}
	vmovq QWORD PTR [r15+40], xmm0
	vpsrldq xmm0, xmm0, 8
	vmovq QWORD PTR [r15+744], xmm0
	vmovq QWORD PTR [r15+104], xmm1
	vpsrldq xmm1, xmm1, 8
	vmovq QWORD PTR [r15+808], xmm1
	vmovq QWORD PTR [r15+168], xmm2
	vpsrldq xmm2, xmm2, 8
	vmovq QWORD PTR [r15+872], xmm2
	vmovq QWORD PTR [r15+232], xmm3
	vpsrldq xmm3, xmm3, 8
	vmovq QWORD PTR [r15+936], xmm3
	vmovq QWORD PTR [r15+296], xmm4
	vpsrldq xmm4, xmm4, 8
	vmovq QWORD PTR [r15+1000], xmm4
	vmovq QWORD PTR [r15+360], xmm5
	vpsrldq xmm5, xmm5, 8
	vmovq QWORD PTR [r15+1064], xmm5
	vmovq QWORD PTR [r15+424], xmm6
	vpsrldq xmm6, xmm6, 8
	vmovq QWORD PTR [r15+1128], xmm6
	vmovq QWORD PTR [r15+488], xmm7
	vpsrldq xmm7, xmm7, 8
	vmovq QWORD PTR [r15+1192], xmm7
	vmovq QWORD PTR [r15+552], xmm8
	vpsrldq xmm8, xmm8, 8
	vmovq QWORD PTR [r15+1256], xmm8
	vmovq QWORD PTR [r15+616], xmm9
	vpsrldq xmm9, xmm9, 8
	vmovq QWORD PTR [r15+1320], xmm9
	vmovq QWORD PTR [r15+680], xmm10
	vpsrldq xmm10, xmm10, 8
	vmovq QWORD PTR [r15+1384], xmm10
	add rbx, 1
	call {vg_p521_hcomb_point_ifma}
	vmovq QWORD PTR [r15+48], xmm0
	vpsrldq xmm0, xmm0, 8
	vmovq QWORD PTR [r15+752], xmm0
	vmovq QWORD PTR [r15+112], xmm1
	vpsrldq xmm1, xmm1, 8
	vmovq QWORD PTR [r15+816], xmm1
	vmovq QWORD PTR [r15+176], xmm2
	vpsrldq xmm2, xmm2, 8
	vmovq QWORD PTR [r15+880], xmm2
	vmovq QWORD PTR [r15+240], xmm3
	vpsrldq xmm3, xmm3, 8
	vmovq QWORD PTR [r15+944], xmm3
	vmovq QWORD PTR [r15+304], xmm4
	vpsrldq xmm4, xmm4, 8
	vmovq QWORD PTR [r15+1008], xmm4
	vmovq QWORD PTR [r15+368], xmm5
	vpsrldq xmm5, xmm5, 8
	vmovq QWORD PTR [r15+1072], xmm5
	vmovq QWORD PTR [r15+432], xmm6
	vpsrldq xmm6, xmm6, 8
	vmovq QWORD PTR [r15+1136], xmm6
	vmovq QWORD PTR [r15+496], xmm7
	vpsrldq xmm7, xmm7, 8
	vmovq QWORD PTR [r15+1200], xmm7
	vmovq QWORD PTR [r15+560], xmm8
	vpsrldq xmm8, xmm8, 8
	vmovq QWORD PTR [r15+1264], xmm8
	vmovq QWORD PTR [r15+624], xmm9
	vpsrldq xmm9, xmm9, 8
	vmovq QWORD PTR [r15+1328], xmm9
	vmovq QWORD PTR [r15+688], xmm10
	vpsrldq xmm10, xmm10, 8
	vmovq QWORD PTR [r15+1392], xmm10
	add rbx, 1
	call {vg_p521_hcomb_point_ifma}
	vmovq QWORD PTR [r15+56], xmm0
	vpsrldq xmm0, xmm0, 8
	vmovq QWORD PTR [r15+760], xmm0
	vmovq QWORD PTR [r15+120], xmm1
	vpsrldq xmm1, xmm1, 8
	vmovq QWORD PTR [r15+824], xmm1
	vmovq QWORD PTR [r15+184], xmm2
	vpsrldq xmm2, xmm2, 8
	vmovq QWORD PTR [r15+888], xmm2
	vmovq QWORD PTR [r15+248], xmm3
	vpsrldq xmm3, xmm3, 8
	vmovq QWORD PTR [r15+952], xmm3
	vmovq QWORD PTR [r15+312], xmm4
	vpsrldq xmm4, xmm4, 8
	vmovq QWORD PTR [r15+1016], xmm4
	vmovq QWORD PTR [r15+376], xmm5
	vpsrldq xmm5, xmm5, 8
	vmovq QWORD PTR [r15+1080], xmm5
	vmovq QWORD PTR [r15+440], xmm6
	vpsrldq xmm6, xmm6, 8
	vmovq QWORD PTR [r15+1144], xmm6
	vmovq QWORD PTR [r15+504], xmm7
	vpsrldq xmm7, xmm7, 8
	vmovq QWORD PTR [r15+1208], xmm7
	vmovq QWORD PTR [r15+568], xmm8
	vpsrldq xmm8, xmm8, 8
	vmovq QWORD PTR [r15+1272], xmm8
	vmovq QWORD PTR [r15+632], xmm9
	vpsrldq xmm9, xmm9, 8
	vmovq QWORD PTR [r15+1336], xmm9
	vmovq QWORD PTR [r15+696], xmm10
	vpsrldq xmm10, xmm10, 8
	vmovq QWORD PTR [r15+1400], xmm10
	sub rbx, 43
	ret
	.p2align 6
