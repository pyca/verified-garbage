mov eax, 12
kmovw k1, eax
vpbroadcastq ymm5, QWORD PTR [rbx]
vpbroadcastq zmm5 {k1}, QWORD PTR [rbx+24]
vmovdqu64 zmm6, ZMMWORD PTR [r8]
vprolvq zmm5, zmm5, zmm6
vpsllq zmm7, zmm5, 43
vpsraq zmm7, zmm7, 63
vmovdqu64 zmm8, ZMMWORD PTR [r8+128]
vpternlogq zmm5, zmm7, zmm8, 210
vpsllq zmm16, zmm5, 47
vpsraq zmm16, zmm16, 63
vpternlogq zmm17, zmm7, zmm7, 51
vmovdqu64 zmm9, ZMMWORD PTR [r8+192]
vpandq zmm11, zmm5, zmm9
vpsrlq zmm12, zmm11, 3
vpsrlq zmm13, zmm11, 6
vpsrlq zmm14, zmm11, 9
vpternlogq zmm11, zmm12, zmm13, 254
vporq zmm11, zmm11, zmm14
vpsllq zmm12, zmm11, 1
vpsllq zmm13, zmm11, 33
vmovdqu64 zmm4, ZMMWORD PTR [r8+256]
vpternlogq zmm4, zmm12, zmm13, 224
vmovdqu64 zmm15, ZMMWORD PTR [r8+320]
vporq zmm4, zmm4, zmm15
vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
vmovdqu64 zmm5, ZMMWORD PTR [rdx+26112]
vmovdqu64 zmm6, ZMMWORD PTR [rdx+26176]
vmovdqu64 zmm7, ZMMWORD PTR [rdx+26240]
vmovdqu64 zmm8, ZMMWORD PTR [rdx+26304]
vpermt2d zmm0, zmm4, zmm1
vpermt2d zmm2, zmm4, zmm3
vpternlogq zmm0, zmm2, zmm16, 216
vpermt2d zmm5, zmm4, zmm6
vpermt2d zmm7, zmm4, zmm8
vpternlogq zmm5, zmm7, zmm16, 216
vpblendmq zmm20 {k1}, zmm0, zmm5
vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
vmovdqu64 zmm5, ZMMWORD PTR [rdx+26368]
vmovdqu64 zmm6, ZMMWORD PTR [rdx+26432]
vmovdqu64 zmm7, ZMMWORD PTR [rdx+26496]
vmovdqu64 zmm8, ZMMWORD PTR [rdx+26560]
vpermt2d zmm0, zmm4, zmm1
vpermt2d zmm2, zmm4, zmm3
vpternlogq zmm0, zmm2, zmm16, 216
vpermt2d zmm5, zmm4, zmm6
vpermt2d zmm7, zmm4, zmm8
vpternlogq zmm5, zmm7, zmm16, 216
vpblendmq zmm21 {k1}, zmm0, zmm5
vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
vmovdqu64 zmm5, ZMMWORD PTR [rdx+26624]
vmovdqu64 zmm6, ZMMWORD PTR [rdx+26688]
vmovdqu64 zmm7, ZMMWORD PTR [rdx+26752]
vmovdqu64 zmm8, ZMMWORD PTR [rdx+26816]
vpermt2d zmm0, zmm4, zmm1
vpermt2d zmm2, zmm4, zmm3
vpternlogq zmm0, zmm2, zmm16, 216
vpermt2d zmm5, zmm4, zmm6
vpermt2d zmm7, zmm4, zmm8
vpternlogq zmm5, zmm7, zmm16, 216
vpblendmq zmm22 {k1}, zmm0, zmm5
vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
vmovdqu64 zmm5, ZMMWORD PTR [rdx+26880]
vmovdqu64 zmm6, ZMMWORD PTR [rdx+26944]
vmovdqu64 zmm7, ZMMWORD PTR [rdx+27008]
vmovdqu64 zmm8, ZMMWORD PTR [rdx+27072]
vpermt2d zmm0, zmm4, zmm1
vpermt2d zmm2, zmm4, zmm3
vpternlogq zmm0, zmm2, zmm16, 216
vpermt2d zmm5, zmm4, zmm6
vpermt2d zmm7, zmm4, zmm8
vpternlogq zmm5, zmm7, zmm16, 216
vpblendmq zmm23 {k1}, zmm0, zmm5
vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
vmovdqu64 zmm5, ZMMWORD PTR [rdx+27136]
vmovdqu64 zmm6, ZMMWORD PTR [rdx+27200]
vmovdqu64 zmm7, ZMMWORD PTR [rdx+27264]
vmovdqu64 zmm8, ZMMWORD PTR [rdx+27328]
vpermt2d zmm0, zmm4, zmm1
vpermt2d zmm2, zmm4, zmm3
vpternlogq zmm0, zmm2, zmm16, 216
vpermt2d zmm5, zmm4, zmm6
vpermt2d zmm7, zmm4, zmm8
vpternlogq zmm5, zmm7, zmm16, 216
vpblendmq zmm24 {k1}, zmm0, zmm5
vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
vmovdqu64 zmm5, ZMMWORD PTR [rdx+27392]
vmovdqu64 zmm6, ZMMWORD PTR [rdx+27456]
vmovdqu64 zmm7, ZMMWORD PTR [rdx+27520]
vmovdqu64 zmm8, ZMMWORD PTR [rdx+27584]
vpermt2d zmm0, zmm4, zmm1
vpermt2d zmm2, zmm4, zmm3
vpternlogq zmm0, zmm2, zmm16, 216
vpermt2d zmm5, zmm4, zmm6
vpermt2d zmm7, zmm4, zmm8
vpternlogq zmm5, zmm7, zmm16, 216
vpblendmq zmm25 {k1}, zmm0, zmm5
vmovdqu64 zmm15, ZMMWORD PTR [r8+384]
vpandq zmm26, zmm20, zmm15
vmovdqu64 zmm27, ZMMWORD PTR [r8+448]
vpsubq zmm27, zmm27, zmm26
vpternlogq zmm26, zmm27, zmm17, 216
vmovdqu64 YMMWORD PTR [rcx], ymm26
vpsrlq zmm26, zmm20, 48
vpsllq zmm27, zmm21, 16
vpternlogq zmm26, zmm27, zmm15, 248
vmovdqu64 zmm27, ZMMWORD PTR [r8+512]
vpsubq zmm27, zmm27, zmm26
vpternlogq zmm26, zmm27, zmm17, 216
vmovdqu64 YMMWORD PTR [rcx+32], ymm26
vpsrlq zmm26, zmm21, 32
vpsllq zmm27, zmm22, 32
vpternlogq zmm26, zmm27, zmm15, 248
vmovdqu64 zmm27, ZMMWORD PTR [r8+576]
vpsubq zmm27, zmm27, zmm26
vpternlogq zmm26, zmm27, zmm17, 216
vmovdqu64 YMMWORD PTR [rcx+64], ymm26
vpsrlq zmm26, zmm22, 16
vmovdqu64 zmm27, ZMMWORD PTR [r8+640]
vpsubq zmm27, zmm27, zmm26
vpternlogq zmm26, zmm27, zmm17, 216
vmovdqu64 YMMWORD PTR [rcx+96], ymm26
vpandq zmm26, zmm23, zmm15
vmovdqu64 zmm27, ZMMWORD PTR [r8+704]
vpsubq zmm27, zmm27, zmm26
vpternlogq zmm26, zmm27, zmm17, 216
vmovdqu64 YMMWORD PTR [rcx+128], ymm26
vpsrlq zmm26, zmm23, 48
vpsllq zmm27, zmm24, 16
vpternlogq zmm26, zmm27, zmm15, 248
vmovdqu64 zmm27, ZMMWORD PTR [r8+768]
vpsubq zmm27, zmm27, zmm26
vpternlogq zmm26, zmm27, zmm17, 216
vmovdqu64 YMMWORD PTR [rcx+160], ymm26
vpsrlq zmm26, zmm24, 32
vpsllq zmm27, zmm25, 32
vpternlogq zmm26, zmm27, zmm15, 248
vmovdqu64 zmm27, ZMMWORD PTR [r8+832]
vpsubq zmm27, zmm27, zmm26
vpternlogq zmm26, zmm27, zmm17, 216
vmovdqu64 YMMWORD PTR [rcx+192], ymm26
vpsrlq zmm26, zmm25, 16
vmovdqu64 zmm27, ZMMWORD PTR [r8+896]
vpsubq zmm27, zmm27, zmm26
vpternlogq zmm26, zmm27, zmm17, 216
vmovdqu64 YMMWORD PTR [rcx+224], ymm26
ret