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
vmovdqu64 zmm0, ZMMWORD PTR [rdx]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
vmovdqu64 zmm5, ZMMWORD PTR [rdx+24576]
vmovdqu64 zmm6, ZMMWORD PTR [rdx+24640]
vmovdqu64 zmm7, ZMMWORD PTR [rdx+24704]
vmovdqu64 zmm8, ZMMWORD PTR [rdx+24768]
vpermt2d zmm0, zmm4, zmm1
vpermt2d zmm2, zmm4, zmm3
vpternlogq zmm0, zmm2, zmm16, 216
vpermt2d zmm5, zmm4, zmm6
vpermt2d zmm7, zmm4, zmm8
vpternlogq zmm5, zmm7, zmm16, 216
vpblendmq zmm20 {k1}, zmm0, zmm5
vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
vmovdqu64 zmm5, ZMMWORD PTR [rdx+24832]
vmovdqu64 zmm6, ZMMWORD PTR [rdx+24896]
vmovdqu64 zmm7, ZMMWORD PTR [rdx+24960]
vmovdqu64 zmm8, ZMMWORD PTR [rdx+25024]
vpermt2d zmm0, zmm4, zmm1
vpermt2d zmm2, zmm4, zmm3
vpternlogq zmm0, zmm2, zmm16, 216
vpermt2d zmm5, zmm4, zmm6
vpermt2d zmm7, zmm4, zmm8
vpternlogq zmm5, zmm7, zmm16, 216
vpblendmq zmm21 {k1}, zmm0, zmm5
vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
vmovdqu64 zmm5, ZMMWORD PTR [rdx+25088]
vmovdqu64 zmm6, ZMMWORD PTR [rdx+25152]
vmovdqu64 zmm7, ZMMWORD PTR [rdx+25216]
vmovdqu64 zmm8, ZMMWORD PTR [rdx+25280]
vpermt2d zmm0, zmm4, zmm1
vpermt2d zmm2, zmm4, zmm3
vpternlogq zmm0, zmm2, zmm16, 216
vpermt2d zmm5, zmm4, zmm6
vpermt2d zmm7, zmm4, zmm8
vpternlogq zmm5, zmm7, zmm16, 216
vpblendmq zmm22 {k1}, zmm0, zmm5
vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
vmovdqu64 zmm5, ZMMWORD PTR [rdx+25344]
vmovdqu64 zmm6, ZMMWORD PTR [rdx+25408]
vmovdqu64 zmm7, ZMMWORD PTR [rdx+25472]
vmovdqu64 zmm8, ZMMWORD PTR [rdx+25536]
vpermt2d zmm0, zmm4, zmm1
vpermt2d zmm2, zmm4, zmm3
vpternlogq zmm0, zmm2, zmm16, 216
vpermt2d zmm5, zmm4, zmm6
vpermt2d zmm7, zmm4, zmm8
vpternlogq zmm5, zmm7, zmm16, 216
vpblendmq zmm23 {k1}, zmm0, zmm5
vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
vmovdqu64 zmm5, ZMMWORD PTR [rdx+25600]
vmovdqu64 zmm6, ZMMWORD PTR [rdx+25664]
vmovdqu64 zmm7, ZMMWORD PTR [rdx+25728]
vmovdqu64 zmm8, ZMMWORD PTR [rdx+25792]
vpermt2d zmm0, zmm4, zmm1
vpermt2d zmm2, zmm4, zmm3
vpternlogq zmm0, zmm2, zmm16, 216
vpermt2d zmm5, zmm4, zmm6
vpermt2d zmm7, zmm4, zmm8
vpternlogq zmm5, zmm7, zmm16, 216
vpblendmq zmm24 {k1}, zmm0, zmm5
vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
vmovdqu64 zmm5, ZMMWORD PTR [rdx+25856]
vmovdqu64 zmm6, ZMMWORD PTR [rdx+25920]
vmovdqu64 zmm7, ZMMWORD PTR [rdx+25984]
vmovdqu64 zmm8, ZMMWORD PTR [rdx+26048]
vpermt2d zmm0, zmm4, zmm1
vpermt2d zmm2, zmm4, zmm3
vpternlogq zmm0, zmm2, zmm16, 216
vpermt2d zmm5, zmm4, zmm6
vpermt2d zmm7, zmm4, zmm8
vpternlogq zmm5, zmm7, zmm16, 216
vpblendmq zmm25 {k1}, zmm0, zmm5
vmovdqu64 zmm15, ZMMWORD PTR [r8+384]
vpandq zmm26, zmm20, zmm15
vmovdqu64 YMMWORD PTR [rcx], ymm26
vpsrlq zmm26, zmm20, 48
vpsllq zmm27, zmm21, 16
vpternlogq zmm26, zmm27, zmm15, 248
vmovdqu64 YMMWORD PTR [rcx+32], ymm26
vpsrlq zmm26, zmm21, 32
vpsllq zmm27, zmm22, 32
vpternlogq zmm26, zmm27, zmm15, 248
vmovdqu64 YMMWORD PTR [rcx+64], ymm26
vpsrlq zmm26, zmm22, 16
vmovdqu64 YMMWORD PTR [rcx+96], ymm26
vpandq zmm26, zmm23, zmm15
vmovdqu64 YMMWORD PTR [rcx+128], ymm26
vpsrlq zmm26, zmm23, 48
vpsllq zmm27, zmm24, 16
vpternlogq zmm26, zmm27, zmm15, 248
vmovdqu64 YMMWORD PTR [rcx+160], ymm26
vpsrlq zmm26, zmm24, 32
vpsllq zmm27, zmm25, 32
vpternlogq zmm26, zmm27, zmm15, 248
vmovdqu64 YMMWORD PTR [rcx+192], ymm26
vpsrlq zmm26, zmm25, 16
vmovdqu64 YMMWORD PTR [rcx+224], ymm26
ret