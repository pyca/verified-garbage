.intel_syntax noprefix
.text
.globl wi
.p2align 6
wi:
	lea r9, [rip+RT_wi]

	mov eax, 8380417
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	mov eax, -58728449
	vmovq xmm14, rax
	vpbroadcastd ymm14, xmm14
	mov eax, 41978
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov rdx, rdi
	mov r8d, 1760
	mov ecx, 16
20:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm2, YMMWORD PTR [rdx+32]
	vmovdqu ymm13, YMMWORD PTR [r9+r8]
	vpermq ymm13, ymm13, 27
	vpshufd ymm13, ymm13, 177
	vpshufd ymm12, ymm13, 245
	add r8, -32
	vpshufd ymm0, ymm0, 216
	vpshufd ymm2, ymm2, 216
	vmovdqa ymm1, ymm0
	vpunpcklqdq ymm0, ymm0, ymm2
	vpunpckhqdq ymm1, ymm1, ymm2
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm3, ymm3, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm3, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm3, ymm3, ymm2
	vpsrlq ymm3, ymm3, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm3, ymm3, ymm4
	vmovdqa ymm1, ymm0
	vpunpckldq ymm0, ymm0, ymm3
	vpunpckhdq ymm1, ymm1, ymm3
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm1
	add rdx, 64
	sub rcx, 1
	jne 20b
	mov rdx, rdi
	mov r8d, 1248
	mov ecx, 16
21:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+32]
	vmovdqu ymm13, YMMWORD PTR [r9+r8]
	vpermq ymm13, ymm13, 27
	vmovdqa ymm12, ymm13
	add r8, -32
	vmovdqa ymm2, ymm0
	vpunpcklqdq ymm0, ymm0, ymm1
	vpunpckhqdq ymm2, ymm2, ymm1
	vmovdqa ymm1, ymm2
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm3, ymm3, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm3, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm3, ymm3, ymm2
	vpsrlq ymm3, ymm3, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm3, ymm3, ymm4
	vmovdqa ymm1, ymm0
	vpunpcklqdq ymm0, ymm0, ymm3
	vpunpckhqdq ymm1, ymm1, ymm3
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm1
	add rdx, 64
	sub rcx, 1
	jne 21b
	mov rdx, rdi
	mov r8d, 736
	mov ecx, 16
22:
	vmovdqu ymm4, YMMWORD PTR [rdx]
	vmovdqu ymm5, YMMWORD PTR [rdx+32]
	vmovdqu ymm13, YMMWORD PTR [r9+r8]
	vpermq ymm13, ymm13, 27
	vmovdqa ymm12, ymm13
	add r8, -32
	vperm2i128 ymm0, ymm4, ymm5, 32
	vperm2i128 ymm1, ymm4, ymm5, 49
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm3, ymm3, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm3, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm3, ymm3, ymm2
	vpsrlq ymm3, ymm3, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm3, ymm3, ymm4
	vperm2i128 ymm4, ymm0, ymm3, 32
	vperm2i128 ymm5, ymm0, ymm3, 49
	vmovdqu YMMWORD PTR [rdx], ymm4
	vmovdqu YMMWORD PTR [rdx+32], ymm5
	add rdx, 64
	sub rcx, 1
	jne 22b
	mov rdx, rdi
	mov r8d, 248
	mov eax, 16
23:
	vmovdqu ymm13, YMMWORD PTR [r9+r8]
	vpermq ymm13, ymm13, 0
	vmovdqa ymm12, ymm13
	add r8, -8
	mov ecx, 1
24:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+32]
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm3, ymm3, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm3, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm3, ymm3, ymm2
	vpsrlq ymm3, ymm3, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm3, ymm3, ymm4
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm3
	add rdx, 32
	sub rcx, 1
	jne 24b
	add rdx, 32
	sub rax, 1
	jne 23b
	mov rdx, rdi
	mov r8d, 120
	mov eax, 8
25:
	vmovdqu ymm13, YMMWORD PTR [r9+r8]
	vpermq ymm13, ymm13, 0
	vmovdqa ymm12, ymm13
	add r8, -8
	mov ecx, 2
26:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+64]
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm3, ymm3, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm3, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm3, ymm3, ymm2
	vpsrlq ymm3, ymm3, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm3, ymm3, ymm4
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+64], ymm3
	add rdx, 32
	sub rcx, 1
	jne 26b
	add rdx, 64
	sub rax, 1
	jne 25b
	mov rdx, rdi
	mov r8d, 56
	mov eax, 4
27:
	vmovdqu ymm13, YMMWORD PTR [r9+r8]
	vpermq ymm13, ymm13, 0
	vmovdqa ymm12, ymm13
	add r8, -8
	mov ecx, 4
28:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+128]
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm3, ymm3, ymm13
	vpmuldq ymm4, ymm4, ymm12
	vpmuldq ymm2, ymm3, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm3, ymm3, ymm2
	vpsrlq ymm3, ymm3, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm3, ymm3, ymm4
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+128], ymm3
	add rdx, 32
	sub rcx, 1
	jne 28b
	add rdx, 128
	sub rax, 1
	jne 27b
	mov rdx, rdi
	mov eax, 7861508
	vmovq xmm7, rax
	vpbroadcastd ymm7, xmm7
	mov eax, 5771523
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	mov eax, 4404704
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	mov ecx, 8
29:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+256]
	vmovdqu ymm5, YMMWORD PTR [rdx+512]
	vmovdqu ymm6, YMMWORD PTR [rdx+768]
	vpsubd ymm3, ymm1, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm3, ymm3, ymm7
	vpmuldq ymm4, ymm4, ymm7
	vpmuldq ymm2, ymm3, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm3, ymm3, ymm2
	vpsrlq ymm3, ymm3, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm3, ymm3, ymm4
	vpsubd ymm1, ymm6, ymm5
	vpaddd ymm5, ymm5, ymm6
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm1, ymm1, ymm8
	vpmuldq ymm4, ymm4, ymm8
	vpmuldq ymm2, ymm1, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm1, ymm1, ymm2
	vpsrlq ymm1, ymm1, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm1, ymm1, ymm4
	vpsubd ymm6, ymm5, ymm0
	vpaddd ymm0, ymm0, ymm5
	vpshufd ymm4, ymm6, 245
	vpmuldq ymm6, ymm6, ymm9
	vpmuldq ymm4, ymm4, ymm9
	vpmuldq ymm2, ymm6, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm6, ymm6, ymm2
	vpsrlq ymm6, ymm6, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm6, ymm6, ymm4
	vpsubd ymm5, ymm1, ymm3
	vpaddd ymm3, ymm3, ymm1
	vpshufd ymm4, ymm5, 245
	vpmuldq ymm5, ymm5, ymm9
	vpmuldq ymm4, ymm4, ymm9
	vpmuldq ymm2, ymm5, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm5, ymm5, ymm2
	vpsrlq ymm5, ymm5, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm5, ymm5, ymm4
	vpshufd ymm4, ymm0, 245
	vpmuldq ymm0, ymm0, ymm11
	vpmuldq ymm4, ymm4, ymm11
	vpmuldq ymm2, ymm0, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm0, ymm0, ymm2
	vpsrlq ymm0, ymm0, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm0, ymm0, ymm4
	vpaddd ymm2, ymm0, ymm15
	vpminud ymm0, ymm0, ymm2
	vpshufd ymm4, ymm3, 245
	vpmuldq ymm3, ymm3, ymm11
	vpmuldq ymm4, ymm4, ymm11
	vpmuldq ymm2, ymm3, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm3, ymm3, ymm2
	vpsrlq ymm3, ymm3, 32
	vpmuldq ymm2, ymm4, ymm14
	vpmuldq ymm2, ymm2, ymm15
	vpaddq ymm4, ymm4, ymm2
	vpor ymm3, ymm3, ymm4
	vpaddd ymm2, ymm3, ymm15
	vpminud ymm3, ymm3, ymm2
	vpaddd ymm2, ymm6, ymm15
	vpminud ymm6, ymm6, ymm2
	vpaddd ymm2, ymm5, ymm15
	vpminud ymm5, ymm5, ymm2
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+256], ymm3
	vmovdqu YMMWORD PTR [rdx+512], ymm6
	vmovdqu YMMWORD PTR [rdx+768], ymm5
	add rdx, 32
	sub rcx, 1
	jne 29b
	vzeroupper
	ret
	.p2align 6
.section .note.GNU-stack,"",@progbits

.section .rodata
.p2align 6
RT_wi:
.long 4193792
.long 4193792
.long 25847
.long 25847
.long 5771523
.long 5771523
.long 7861508
.long 7861508
.long 237124
.long 237124
.long 7602457
.long 7602457
.long 7504169
.long 7504169
.long 466468
.long 466468
.long 1826347
.long 1826347
.long 2353451
.long 2353451
.long 8021166
.long 8021166
.long 6288512
.long 6288512
.long 3119733
.long 3119733
.long 5495562
.long 5495562
.long 3111497
.long 3111497
.long 2680103
.long 2680103
.long 2725464
.long 2725464
.long 1024112
.long 1024112
.long 7300517
.long 7300517
.long 3585928
.long 3585928
.long 7830929
.long 7830929
.long 7260833
.long 7260833
.long 2619752
.long 2619752
.long 6271868
.long 6271868
.long 6262231
.long 6262231
.long 4520680
.long 4520680
.long 6980856
.long 6980856
.long 5102745
.long 5102745
.long 1757237
.long 1757237
.long 8360995
.long 8360995
.long 4010497
.long 4010497
.long 280005
.long 280005
.long 2706023
.long 2706023
.long 2706023
.long 2706023
.long 95776
.long 95776
.long 95776
.long 95776
.long 3077325
.long 3077325
.long 3077325
.long 3077325
.long 3530437
.long 3530437
.long 3530437
.long 3530437
.long 6718724
.long 6718724
.long 6718724
.long 6718724
.long 4788269
.long 4788269
.long 4788269
.long 4788269
.long 5842901
.long 5842901
.long 5842901
.long 5842901
.long 3915439
.long 3915439
.long 3915439
.long 3915439
.long 4519302
.long 4519302
.long 4519302
.long 4519302
.long 5336701
.long 5336701
.long 5336701
.long 5336701
.long 3574422
.long 3574422
.long 3574422
.long 3574422
.long 5512770
.long 5512770
.long 5512770
.long 5512770
.long 3539968
.long 3539968
.long 3539968
.long 3539968
.long 8079950
.long 8079950
.long 8079950
.long 8079950
.long 2348700
.long 2348700
.long 2348700
.long 2348700
.long 7841118
.long 7841118
.long 7841118
.long 7841118
.long 6681150
.long 6681150
.long 6681150
.long 6681150
.long 6736599
.long 6736599
.long 6736599
.long 6736599
.long 3505694
.long 3505694
.long 3505694
.long 3505694
.long 4558682
.long 4558682
.long 4558682
.long 4558682
.long 3507263
.long 3507263
.long 3507263
.long 3507263
.long 6239768
.long 6239768
.long 6239768
.long 6239768
.long 6779997
.long 6779997
.long 6779997
.long 6779997
.long 3699596
.long 3699596
.long 3699596
.long 3699596
.long 811944
.long 811944
.long 811944
.long 811944
.long 531354
.long 531354
.long 531354
.long 531354
.long 954230
.long 954230
.long 954230
.long 954230
.long 3881043
.long 3881043
.long 3881043
.long 3881043
.long 3900724
.long 3900724
.long 3900724
.long 3900724
.long 5823537
.long 5823537
.long 5823537
.long 5823537
.long 2071892
.long 2071892
.long 2071892
.long 2071892
.long 5582638
.long 5582638
.long 5582638
.long 5582638
.long 4450022
.long 4450022
.long 4702672
.long 4702672
.long 6851714
.long 6851714
.long 5339162
.long 5339162
.long 6927966
.long 6927966
.long 2176455
.long 2176455
.long 3475950
.long 3475950
.long 6795196
.long 6795196
.long 7122806
.long 7122806
.long 4296819
.long 4296819
.long 1939314
.long 1939314
.long 7380215
.long 7380215
.long 5190273
.long 5190273
.long 4747489
.long 4747489
.long 5223087
.long 5223087
.long 126922
.long 126922
.long 3412210
.long 3412210
.long 2147896
.long 2147896
.long 7396998
.long 7396998
.long 2715295
.long 2715295
.long 5412772
.long 5412772
.long 7969390
.long 7969390
.long 4686924
.long 4686924
.long 5903370
.long 5903370
.long 7709315
.long 7709315
.long 8357436
.long 8357436
.long 7151892
.long 7151892
.long 7072248
.long 7072248
.long 7998430
.long 7998430
.long 1852771
.long 1852771
.long 1349076
.long 1349076
.long 6949987
.long 6949987
.long 5037034
.long 5037034
.long 508951
.long 508951
.long 264944
.long 264944
.long 3097992
.long 3097992
.long 44288
.long 44288
.long 904516
.long 904516
.long 7280319
.long 7280319
.long 3958618
.long 3958618
.long 4656075
.long 4656075
.long 1653064
.long 1653064
.long 8371839
.long 8371839
.long 5130689
.long 5130689
.long 2389356
.long 2389356
.long 759969
.long 759969
.long 8169440
.long 8169440
.long 7063561
.long 7063561
.long 189548
.long 189548
.long 3159746
.long 3159746
.long 4827145
.long 4827145
.long 6529015
.long 6529015
.long 5971092
.long 5971092
.long 1315589
.long 1315589
.long 8202977
.long 8202977
.long 1341330
.long 1341330
.long 1285669
.long 1285669
.long 7567685
.long 7567685
.long 6795489
.long 6795489
.long 6940675
.long 6940675
.long 5361315
.long 5361315
.long 4751448
.long 4751448
.long 4499357
.long 4499357
.long 3839961
.long 3839961
.long 2091667
.long 3407706
.long 5037939
.long 2244091
.long 2316500
.long 3817976
.long 5933984
.long 4817955
.long 266997
.long 2434439
.long 4860065
.long 4621053
.long 7144689
.long 3513181
.long 7183191
.long 5187039
.long 900702
.long 1859098
.long 495491
.long 6767243
.long 909542
.long 819034
.long 8337157
.long 7857917
.long 7725090
.long 5257975
.long 4823422
.long 7855319
.long 2031748
.long 3207046
.long 7611795
.long 4784579
.long 342297
.long 286988
.long 3437287
.long 5038140
.long 5942594
.long 4108315
.long 1735879
.long 203044
.long 2842341
.long 2691481
.long 4055324
.long 1247620
.long 5790267
.long 1265009
.long 2486353
.long 1595974
.long 4613401
.long 1250494
.long 5386378
.long 1869119
.long 2635921
.long 4832145
.long 1903435
.long 7329447
.long 7047359
.long 1237275
.long 7929317
.long 1312455
.long 5062207
.long 6950192
.long 3306115
.long 6417775
.long 7100756
.long 1917081
.long 1500165
.long 777191
.long 5834105
.long 7005614
.long 2235880
.long 3406031
.long 7838005
.long 5548557
.long 5796124
.long 4656147
.long 6709241
.long 6533464
.long 594136
.long 4603424
.long 6366809
.long 2432395
.long 1957272
.long 3369112
.long 2454455
.long 8215696
.long 185531
.long 7173032
.long 5196991
.long 162844
.long 810149
.long 1652634
.long 1616392
.long 3014001
.long 4686184
.long 6581310
.long 5341501
.long 3523897
.long 2213111
.long 7404533
.long 3866901
.long 269760
.long 1717735
.long 472078
.long 7953734
.long 1723600
.long 6712985
.long 7276084
.long 6577327
.long 1910376
.long 8119771
.long 4546524
.long 5441381
.long 6144432
.long 183443
.long 7403526
.long 7959518
.long 6094090
.long 1612842
.long 4834730
.long 7826001
.long 3919660
.long 3937738
.long 1400424
.long 8332111
.long 7018208
.long 7534263
.long 1976782
