// The functions of `src/internal/vg_ed448_scalar_base.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_scalar_base:
	mov QWORD PTR [rdx], rbx
	mov QWORD PTR [rdx+8], rbp
	mov QWORD PTR [rdx+16], r12
	mov QWORD PTR [rdx+24], r13
	mov QWORD PTR [rdx+32], r14
	mov QWORD PTR [rdx+40], r15
	mov r15, rdi
	mov rdi, rdx
	mov r8, 0
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+64], r8
	mov QWORD PTR [rdi+72], r9
	mov QWORD PTR [rdi+80], r10
	mov QWORD PTR [rdi+88], r11
	mov QWORD PTR [rdi+96], r12
	mov QWORD PTR [rdi+104], r13
	mov QWORD PTR [rdi+112], r14
	mov r8, 1
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+128], r8
	mov QWORD PTR [rdi+136], r9
	mov QWORD PTR [rdi+144], r10
	mov QWORD PTR [rdi+152], r11
	mov QWORD PTR [rdi+160], r12
	mov QWORD PTR [rdi+168], r13
	mov QWORD PTR [rdi+176], r14
	mov r8, 1
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	movabs r8, 2749069528532828254
	movabs r9, 4844607530355168142
	movabs r10, 1346042987506197777
	movabs r11, -1554336549866068892
	movabs r12, -7055903183279810713
	movabs r13, 2458144774905870042
	movabs r14, 5699710800930606573
	mov QWORD PTR [rdi+576], r8
	mov QWORD PTR [rdi+584], r9
	mov QWORD PTR [rdi+592], r10
	mov QWORD PTR [rdi+600], r11
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r14
	movabs r8, -7491604544318539244
	movabs r9, -162952930493216595
	movabs r10, 4239012173876836804
	movabs r11, -8685020228626627881
	movabs r12, 5470311636975982656
	movabs r13, -8613661815248140446
	movabs r14, 7583857750517922852
	mov QWORD PTR [rdi+640], r8
	mov QWORD PTR [rdi+648], r9
	mov QWORD PTR [rdi+656], r10
	mov QWORD PTR [rdi+664], r11
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r14
	mov r8, 1
	mov r9, 0
	mov r10, 0
	mov r11, 0
	mov r12, 0
	mov r13, 0
	mov r14, 0
	mov QWORD PTR [rdi+704], r8
	mov QWORD PTR [rdi+712], r9
	mov QWORD PTR [rdi+720], r10
	mov QWORD PTR [rdi+728], r11
	mov QWORD PTR [rdi+736], r12
	mov QWORD PTR [rdi+744], r13
	mov QWORD PTR [rdi+752], r14
	mov r8, -39082
	mov r9, -1
	mov r10, -1
	movabs r11, -4294967297
	mov r12, -1
	mov r13, -1
	mov r14, -1
	mov QWORD PTR [rdi+768], r8
	mov QWORD PTR [rdi+776], r9
	mov QWORD PTR [rdi+784], r10
	mov QWORD PTR [rdi+792], r11
	mov QWORD PTR [rdi+800], r12
	mov QWORD PTR [rdi+808], r13
	mov QWORD PTR [rdi+816], r14
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rsi+rbx*1]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2048], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2049], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2050], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2051], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2052], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2053], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2054], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+2055], dl
	add rbx, 1
	cmp rbx, 57
	jne 20b
	mov QWORD PTR [rdi+48], r15
	mov rsi, r15
	mov ebx, 114
21:
	sub rbx, 1
	call {vg_ed448_r64_point_double}
	movzx r15d, BYTE PTR [rdi+rbx*1+2390]
	movzx edx, BYTE PTR [rdi+rbx*1+2276]
	add r15, r15
	add r15, rdx
	movzx edx, BYTE PTR [rdi+rbx*1+2162]
	add r15, r15
	add r15, rdx
	movzx edx, BYTE PTR [rdi+rbx*1+2048]
	add r15, r15
	add r15, rdx
	cmp r15, 0
	mov rax, 0
	cmove r8, rax
	mov rax, 0
	cmove r9, rax
	mov rax, 0
	cmove r10, rax
	mov rax, 0
	cmove r11, rax
	mov rax, 0
	cmove r12, rax
	mov rax, 0
	cmove r13, rax
	mov rax, 0
	cmove r14, rax
	cmp r15, 1
	movabs rax, 2749069528532828254
	cmove r8, rax
	movabs rax, 4844607530355168142
	cmove r9, rax
	movabs rax, 1346042987506197777
	cmove r10, rax
	movabs rax, -1554336549866068892
	cmove r11, rax
	movabs rax, -7055903183279810713
	cmove r12, rax
	movabs rax, 2458144774905870042
	cmove r13, rax
	movabs rax, 5699710800930606573
	cmove r14, rax
	cmp r15, 2
	movabs rax, 8476786567168877144
	cmove r8, rax
	movabs rax, -2314234268006181703
	cmove r9, rax
	movabs rax, 4900457673962889283
	cmove r10, rax
	movabs rax, -4834407711458556773
	cmove r11, rax
	movabs rax, -3138605425432715589
	cmove r12, rax
	movabs rax, 1816374484619006845
	cmove r13, rax
	movabs rax, 2742009522714786716
	cmove r14, rax
	cmp r15, 3
	movabs rax, -6883104612690751721
	cmove r8, rax
	movabs rax, 1302957142708968366
	cmove r9, rax
	movabs rax, -2374259868669405312
	cmove r10, rax
	movabs rax, -2087150705783029941
	cmove r11, rax
	movabs rax, 9206582763775039926
	cmove r12, rax
	movabs rax, 4442466098178225627
	cmove r13, rax
	movabs rax, -3519033093842493678
	cmove r14, rax
	cmp r15, 4
	movabs rax, 5473959769461929568
	cmove r8, rax
	movabs rax, 1160653111361746410
	cmove r9, rax
	movabs rax, -7835412994044195166
	cmove r10, rax
	movabs rax, -3673184946560233423
	cmove r11, rax
	movabs rax, 843686057780763752
	cmove r12, rax
	movabs rax, 6938642973991502469
	cmove r13, rax
	movabs rax, 304388332870265350
	cmove r14, rax
	cmp r15, 5
	movabs rax, 2481400398930568261
	cmove r8, rax
	movabs rax, -6743137452074519768
	cmove r9, rax
	movabs rax, -5015702305884632307
	cmove r10, rax
	movabs rax, 4177468630837878711
	cmove r11, rax
	movabs rax, 8184176015566594014
	cmove r12, rax
	movabs rax, -8131818316798540591
	cmove r13, rax
	movabs rax, 1813655758263815040
	cmove r14, rax
	cmp r15, 6
	movabs rax, -3475845446275876726
	cmove r8, rax
	movabs rax, 1719908932397632593
	cmove r9, rax
	movabs rax, -7802449085406334199
	cmove r10, rax
	movabs rax, 2763083905751925048
	cmove r11, rax
	movabs rax, 8768446642892501011
	cmove r12, rax
	movabs rax, 556142426436735170
	cmove r13, rax
	movabs rax, 5571840851599297074
	cmove r14, rax
	cmp r15, 7
	movabs rax, -2022533952042583150
	cmove r8, rax
	movabs rax, -7415886146418374712
	cmove r9, rax
	movabs rax, -4475849828347113597
	cmove r10, rax
	movabs rax, 2840926305292148793
	cmove r11, rax
	movabs rax, 5646615169314045051
	cmove r12, rax
	movabs rax, -7214145702694117195
	cmove r13, rax
	movabs rax, 5421381891167786205
	cmove r14, rax
	cmp r15, 8
	movabs rax, 6408086288777134272
	cmove r8, rax
	movabs rax, -7874953203424683120
	cmove r9, rax
	movabs rax, -5598008657128468283
	cmove r10, rax
	movabs rax, 4267969709021920606
	cmove r11, rax
	movabs rax, -884332472252606074
	cmove r12, rax
	movabs rax, 6749163961302558518
	cmove r13, rax
	movabs rax, -8405588640273007556
	cmove r14, rax
	cmp r15, 9
	movabs rax, -3006028961793724648
	cmove r8, rax
	movabs rax, 7100195325546677469
	cmove r9, rax
	movabs rax, -1039927944951049356
	cmove r10, rax
	movabs rax, -8287660293266937522
	cmove r11, rax
	movabs rax, 893178540746101322
	cmove r12, rax
	movabs rax, 7792751824047469980
	cmove r13, rax
	movabs rax, 5169839397035113271
	cmove r14, rax
	cmp r15, 10
	movabs rax, -427009011496462576
	cmove r8, rax
	movabs rax, -176083608346856260
	cmove r9, rax
	movabs rax, -6532879775815621354
	cmove r10, rax
	movabs rax, 1792030209621025489
	cmove r11, rax
	movabs rax, 985516991101375153
	cmove r12, rax
	movabs rax, -9026943860966086173
	cmove r13, rax
	movabs rax, 7919629121564358099
	cmove r14, rax
	cmp r15, 11
	movabs rax, -9145317026340900391
	cmove r8, rax
	movabs rax, -8579007235526122950
	cmove r9, rax
	movabs rax, -3966189613074341105
	cmove r10, rax
	movabs rax, 449959165644105103
	cmove r11, rax
	movabs rax, 2419287169597322850
	cmove r12, rax
	movabs rax, 485270871873138948
	cmove r13, rax
	movabs rax, 4072121982413302749
	cmove r14, rax
	cmp r15, 12
	movabs rax, -397377243902735754
	cmove r8, rax
	movabs rax, 3106836320746297630
	cmove r9, rax
	movabs rax, -7523028428132892550
	cmove r10, rax
	movabs rax, -155219412448040697
	cmove r11, rax
	movabs rax, -829511053260761249
	cmove r12, rax
	movabs rax, 256113999559477274
	cmove r13, rax
	movabs rax, 821118533019946359
	cmove r14, rax
	cmp r15, 13
	movabs rax, -6341154224092063015
	cmove r8, rax
	movabs rax, -7554849561758496052
	cmove r9, rax
	movabs rax, 5011689964934432892
	cmove r10, rax
	movabs rax, 4379796149454460743
	cmove r11, rax
	movabs rax, 4854221743547531633
	cmove r12, rax
	movabs rax, -4168288762058693953
	cmove r13, rax
	movabs rax, -261114278587201555
	cmove r14, rax
	cmp r15, 14
	movabs rax, 6532706108792931455
	cmove r8, rax
	movabs rax, -2125511502109289278
	cmove r9, rax
	movabs rax, 2092091067016684646
	cmove r10, rax
	movabs rax, -6208552362939238204
	cmove r11, rax
	movabs rax, -6335271337363820232
	cmove r12, rax
	movabs rax, -1181713874509189342
	cmove r13, rax
	movabs rax, -2381854401707592156
	cmove r14, rax
	cmp r15, 15
	movabs rax, -8158609265006769338
	cmove r8, rax
	movabs rax, 6348633278856198671
	cmove r9, rax
	movabs rax, 2428715454416313253
	cmove r10, rax
	movabs rax, -5789878678028916544
	cmove r11, rax
	movabs rax, -1121212554818974556
	cmove r12, rax
	movabs rax, -7055869052615924064
	cmove r13, rax
	movabs rax, 7971057690321048563
	cmove r14, rax
	mov QWORD PTR [rdi+576], r8
	mov QWORD PTR [rdi+584], r9
	mov QWORD PTR [rdi+592], r10
	mov QWORD PTR [rdi+600], r11
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r14
	cmp r15, 0
	mov rax, 1
	cmove r8, rax
	mov rax, 0
	cmove r9, rax
	mov rax, 0
	cmove r10, rax
	mov rax, 0
	cmove r11, rax
	mov rax, 0
	cmove r12, rax
	mov rax, 0
	cmove r13, rax
	mov rax, 0
	cmove r14, rax
	cmp r15, 1
	movabs rax, -7491604544318539244
	cmove r8, rax
	movabs rax, -162952930493216595
	cmove r9, rax
	movabs rax, 4239012173876836804
	cmove r10, rax
	movabs rax, -8685020228626627881
	cmove r11, rax
	movabs rax, 5470311636975982656
	cmove r12, rax
	movabs rax, -8613661815248140446
	cmove r13, rax
	movabs rax, 7583857750517922852
	cmove r14, rax
	cmp r15, 2
	movabs rax, -5251902906361450077
	cmove r8, rax
	movabs rax, -1346548124728273842
	cmove r9, rax
	movabs rax, -6868364787628893876
	cmove r10, rax
	movabs rax, -2130981827691279384
	cmove r11, rax
	movabs rax, 8550329732868618762
	cmove r12, rax
	movabs rax, 4861322587364674033
	cmove r13, rax
	movabs rax, -5563315882851820428
	cmove r14, rax
	cmp r15, 3
	movabs rax, 2850704633646404851
	cmove r8, rax
	movabs rax, -7691203833508733001
	cmove r9, rax
	movabs rax, -6156258291514430863
	cmove r10, rax
	movabs rax, -3503443754931576384
	cmove r11, rax
	movabs rax, -3941084127381473226
	cmove r12, rax
	movabs rax, -5014355107601480022
	cmove r13, rax
	movabs rax, 3030966416740923162
	cmove r14, rax
	cmp r15, 4
	movabs rax, -6925556042019212651
	cmove r8, rax
	movabs rax, 8079562902487926234
	cmove r9, rax
	movabs rax, -6761850020911227168
	cmove r10, rax
	movabs rax, -1637402680460057473
	cmove r11, rax
	movabs rax, 3852271263334335143
	cmove r12, rax
	movabs rax, 2319491162962954939
	cmove r13, rax
	movabs rax, -1726771370465284483
	cmove r14, rax
	cmp r15, 5
	movabs rax, -8714590863143903621
	cmove r8, rax
	movabs rax, -3672856716973811893
	cmove r9, rax
	movabs rax, -1698797131649473986
	cmove r10, rax
	movabs rax, 7976223299843096485
	cmove r11, rax
	movabs rax, 7637643269915391633
	cmove r12, rax
	movabs rax, 7640396604781089643
	cmove r13, rax
	movabs rax, 2708878663985405737
	cmove r14, rax
	cmp r15, 6
	movabs rax, -5581061496372636541
	cmove r8, rax
	movabs rax, -3367927390856732819
	cmove r9, rax
	movabs rax, -4917572798429279622
	cmove r10, rax
	movabs rax, 59613725927233167
	cmove r11, rax
	movabs rax, 902735705502244361
	cmove r12, rax
	movabs rax, -6085969048521690241
	cmove r13, rax
	movabs rax, 2671330284601499796
	cmove r14, rax
	cmp r15, 7
	movabs rax, -1042596189054335276
	cmove r8, rax
	movabs rax, -9129336190292022469
	cmove r9, rax
	movabs rax, 7758807905550851022
	cmove r10, rax
	movabs rax, -5339723757402269834
	cmove r11, rax
	movabs rax, 5102887440008414109
	cmove r12, rax
	movabs rax, 6594519608203872233
	cmove r13, rax
	movabs rax, -7144179260832411104
	cmove r14, rax
	cmp r15, 8
	movabs rax, -3850811272321271981
	cmove r8, rax
	movabs rax, -1697780216792967295
	cmove r9, rax
	movabs rax, 7172940744806932768
	cmove r10, rax
	movabs rax, 8695039594045797391
	cmove r11, rax
	movabs rax, -5952764174520046699
	cmove r12, rax
	movabs rax, 8761818474228299673
	cmove r13, rax
	movabs rax, 2459886060397807820
	cmove r14, rax
	cmp r15, 9
	movabs rax, -772559868293284928
	cmove r8, rax
	movabs rax, 4978823913325519432
	cmove r9, rax
	movabs rax, 8444868394312981492
	cmove r10, rax
	movabs rax, 3750321246721863135
	cmove r11, rax
	movabs rax, 5119824999478117958
	cmove r12, rax
	movabs rax, 5983425823960246423
	cmove r13, rax
	movabs rax, 5283994718483983061
	cmove r14, rax
	cmp r15, 10
	movabs rax, -6632196601877855653
	cmove r8, rax
	movabs rax, 8165547200347965869
	cmove r9, rax
	movabs rax, -5945200797176538636
	cmove r10, rax
	movabs rax, 4375502544888930216
	cmove r11, rax
	movabs rax, -6683892198370873813
	cmove r12, rax
	movabs rax, -8517721501772011651
	cmove r13, rax
	movabs rax, -2853734778493185571
	cmove r14, rax
	cmp r15, 11
	movabs rax, -1348892654287038719
	cmove r8, rax
	movabs rax, -7667191665289877838
	cmove r9, rax
	movabs rax, -6805112492164246407
	cmove r10, rax
	movabs rax, 6350807447189560770
	cmove r11, rax
	movabs rax, -7287284233306294828
	cmove r12, rax
	movabs rax, -7177925300378278660
	cmove r13, rax
	movabs rax, -1477018954814986629
	cmove r14, rax
	cmp r15, 12
	movabs rax, 6291080852900986209
	cmove r8, rax
	movabs rax, 7782647537704799514
	cmove r9, rax
	movabs rax, -2154413580351857172
	cmove r10, rax
	movabs rax, -762553163870202230
	cmove r11, rax
	movabs rax, 7758857205949897042
	cmove r12, rax
	movabs rax, 7192497824938309673
	cmove r13, rax
	movabs rax, -4953348833181351759
	cmove r14, rax
	cmp r15, 13
	movabs rax, -4220092344499213572
	cmove r8, rax
	movabs rax, -7559614831638389491
	cmove r9, rax
	movabs rax, 5178229751948271818
	cmove r10, rax
	movabs rax, -120121189533848566
	cmove r11, rax
	movabs rax, -1175269896242805429
	cmove r12, rax
	movabs rax, 2522703743598888287
	cmove r13, rax
	movabs rax, 4251314926296813419
	cmove r14, rax
	cmp r15, 14
	movabs rax, 8300271263465807730
	cmove r8, rax
	movabs rax, -5216178954035038225
	cmove r9, rax
	movabs rax, -5488397119723558483
	cmove r10, rax
	movabs rax, 5953346180193106969
	cmove r11, rax
	movabs rax, -1333753955514731723
	cmove r12, rax
	movabs rax, 3090552537384560716
	cmove r13, rax
	movabs rax, 6321505630760784403
	cmove r14, rax
	cmp r15, 15
	movabs rax, -3781594264426438654
	cmove r8, rax
	movabs rax, 6564746654706990636
	cmove r9, rax
	movabs rax, 6518069159384036439
	cmove r10, rax
	movabs rax, 679453530129020285
	cmove r11, rax
	movabs rax, -6977889989967989928
	cmove r12, rax
	movabs rax, 3456626137961454923
	cmove r13, rax
	movabs rax, -5925056567873128495
	cmove r14, rax
	mov QWORD PTR [rdi+640], r8
	mov QWORD PTR [rdi+648], r9
	mov QWORD PTR [rdi+656], r10
	mov QWORD PTR [rdi+664], r11
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r14
	call {vg_ed448_r64_point_add_affine}
	mov r8, QWORD PTR [rdi+256]
	mov r9, QWORD PTR [rdi+264]
	mov r10, QWORD PTR [rdi+272]
	mov r11, QWORD PTR [rdi+280]
	mov r12, QWORD PTR [rdi+288]
	mov r13, QWORD PTR [rdi+296]
	mov r14, QWORD PTR [rdi+304]
	mov QWORD PTR [rdi+64], r8
	mov QWORD PTR [rdi+72], r9
	mov QWORD PTR [rdi+80], r10
	mov QWORD PTR [rdi+88], r11
	mov QWORD PTR [rdi+96], r12
	mov QWORD PTR [rdi+104], r13
	mov QWORD PTR [rdi+112], r14
	mov r8, QWORD PTR [rdi+320]
	mov r9, QWORD PTR [rdi+328]
	mov r10, QWORD PTR [rdi+336]
	mov r11, QWORD PTR [rdi+344]
	mov r12, QWORD PTR [rdi+352]
	mov r13, QWORD PTR [rdi+360]
	mov r14, QWORD PTR [rdi+368]
	mov QWORD PTR [rdi+128], r8
	mov QWORD PTR [rdi+136], r9
	mov QWORD PTR [rdi+144], r10
	mov QWORD PTR [rdi+152], r11
	mov QWORD PTR [rdi+160], r12
	mov QWORD PTR [rdi+168], r13
	mov QWORD PTR [rdi+176], r14
	mov r8, QWORD PTR [rdi+384]
	mov r9, QWORD PTR [rdi+392]
	mov r10, QWORD PTR [rdi+400]
	mov r11, QWORD PTR [rdi+408]
	mov r12, QWORD PTR [rdi+416]
	mov r13, QWORD PTR [rdi+424]
	mov r14, QWORD PTR [rdi+432]
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov QWORD PTR [rdi+224], r12
	mov QWORD PTR [rdi+232], r13
	mov QWORD PTR [rdi+240], r14
	test rbx, rbx
	jne 21b
	mov QWORD PTR [rdi+48], rsi
	mov r8, QWORD PTR [rdi+192]
	mov r9, QWORD PTR [rdi+200]
	mov r10, QWORD PTR [rdi+208]
	mov r11, QWORD PTR [rdi+216]
	mov r12, QWORD PTR [rdi+224]
	mov r13, QWORD PTR [rdi+232]
	mov r14, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov QWORD PTR [rdi+1456], r14
	mov r12, QWORD PTR [rdi+48]
	mov ebx, 1
	mov eax, 192
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 2
	mov eax, 1024
	mov edx, 1024
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 4
	mov eax, 1088
	mov edx, 1088
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 8
	mov eax, 1152
	mov edx, 1152
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 16
	mov eax, 1216
	mov edx, 1216
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 32
	mov eax, 1280
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 64
	mov eax, 1280
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 64
	mov eax, 1280
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 16
	mov eax, 1216
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 8
	mov eax, 1152
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 4
	mov eax, 1088
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 2
	mov eax, 1024
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 1
	mov eax, 192
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 223
	mov eax, 1280
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 2
	mov eax, 192
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov QWORD PTR [rdi+48], r12
	mov r8, QWORD PTR [rdi+1408]
	mov r9, QWORD PTR [rdi+1416]
	mov r10, QWORD PTR [rdi+1424]
	mov r11, QWORD PTR [rdi+1432]
	mov r12, QWORD PTR [rdi+1440]
	mov r13, QWORD PTR [rdi+1448]
	mov r14, QWORD PTR [rdi+1456]
	xor r15d, r15d
	xor ecx, ecx
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+64]
	mul r8
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov QWORD PTR [rdi+1536], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+64]
	mul r9
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+72]
	mul r8
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1544], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+64]
	mul r10
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+72]
	mul r9
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+80]
	mul r8
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1552], rbp
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+64]
	mul r11
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+72]
	mul r10
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+80]
	mul r9
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+88]
	mul r8
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov QWORD PTR [rdi+1560], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+64]
	mul r12
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+72]
	mul r11
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+80]
	mul r10
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+88]
	mul r9
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+96]
	mul r8
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1568], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+64]
	mul r13
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+72]
	mul r12
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+80]
	mul r11
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+88]
	mul r10
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+96]
	mul r9
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+104]
	mul r8
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1576], rbp
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+64]
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+72]
	mul r13
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+80]
	mul r12
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+88]
	mul r11
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+96]
	mul r10
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+104]
	mul r9
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+112]
	mul r8
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov QWORD PTR [rdi+1584], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+72]
	mul r14
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+80]
	mul r13
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+88]
	mul r12
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+96]
	mul r11
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+104]
	mul r10
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+112]
	mul r9
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1592], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+80]
	mul r14
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+88]
	mul r13
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+96]
	mul r12
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+104]
	mul r11
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+112]
	mul r10
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1600], rbp
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+88]
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+96]
	mul r13
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+104]
	mul r12
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+112]
	mul r11
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov QWORD PTR [rdi+1608], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+96]
	mul r14
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+104]
	mul r13
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+112]
	mul r12
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1616], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+104]
	mul r14
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+112]
	mul r13
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1624], rbp
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+112]
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov QWORD PTR [rdi+1632], r15
	xor r15d, r15d
	mov QWORD PTR [rdi+1640], rcx
	xor ecx, ecx
	xor r15d, r15d
	mov r8, QWORD PTR [rdi+1536]
	mov r9, QWORD PTR [rdi+1544]
	mov r10, QWORD PTR [rdi+1552]
	mov r11, QWORD PTR [rdi+1560]
	mov r12, QWORD PTR [rdi+1568]
	mov r13, QWORD PTR [rdi+1576]
	mov r14, QWORD PTR [rdi+1584]
	add r8, QWORD PTR [rdi+1592]
	adc r9, QWORD PTR [rdi+1600]
	adc r10, QWORD PTR [rdi+1608]
	adc r11, QWORD PTR [rdi+1616]
	adc r12, QWORD PTR [rdi+1624]
	adc r13, QWORD PTR [rdi+1632]
	adc r14, QWORD PTR [rdi+1640]
	adc r15, 0
	mov rax, QWORD PTR [rdi+1616]
	mov edx, eax
	sub rax, rdx
	add r11, rax
	adc r12, QWORD PTR [rdi+1624]
	adc r13, QWORD PTR [rdi+1632]
	adc r14, QWORD PTR [rdi+1640]
	adc r15, 0
	mov rcx, QWORD PTR [rdi+1588]
	mov edx, ecx
	sub rcx, rdx
	mov edx, DWORD PTR [rdi+1644]
	add rcx, rdx
	add r8, QWORD PTR [rdi+1620]
	adc r9, QWORD PTR [rdi+1628]
	adc r10, QWORD PTR [rdi+1636]
	adc r11, rcx
	adc r12, QWORD PTR [rdi+1596]
	adc r13, QWORD PTR [rdi+1604]
	adc r14, QWORD PTR [rdi+1612]
	adc r15, 0
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	mov QWORD PTR [rdi+256], r8
	mov QWORD PTR [rdi+264], r9
	mov QWORD PTR [rdi+272], r10
	mov QWORD PTR [rdi+280], r11
	mov QWORD PTR [rdi+288], r12
	mov QWORD PTR [rdi+296], r13
	mov QWORD PTR [rdi+304], r14
	mov r8, QWORD PTR [rdi+1408]
	mov r9, QWORD PTR [rdi+1416]
	mov r10, QWORD PTR [rdi+1424]
	mov r11, QWORD PTR [rdi+1432]
	mov r12, QWORD PTR [rdi+1440]
	mov r13, QWORD PTR [rdi+1448]
	mov r14, QWORD PTR [rdi+1456]
	xor r15d, r15d
	xor ecx, ecx
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+128]
	mul r8
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov QWORD PTR [rdi+1536], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+128]
	mul r9
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+136]
	mul r8
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1544], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+128]
	mul r10
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+136]
	mul r9
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+144]
	mul r8
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1552], rbp
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+128]
	mul r11
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+136]
	mul r10
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+144]
	mul r9
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+152]
	mul r8
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov QWORD PTR [rdi+1560], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+128]
	mul r12
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+136]
	mul r11
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+144]
	mul r10
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+152]
	mul r9
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+160]
	mul r8
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1568], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+128]
	mul r13
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+136]
	mul r12
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+144]
	mul r11
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+152]
	mul r10
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+160]
	mul r9
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+168]
	mul r8
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1576], rbp
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+128]
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+136]
	mul r13
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+144]
	mul r12
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+152]
	mul r11
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+160]
	mul r10
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+168]
	mul r9
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+176]
	mul r8
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov QWORD PTR [rdi+1584], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+136]
	mul r14
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+144]
	mul r13
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+152]
	mul r12
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+160]
	mul r11
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+168]
	mul r10
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+176]
	mul r9
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1592], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+144]
	mul r14
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+152]
	mul r13
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+160]
	mul r12
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+168]
	mul r11
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+176]
	mul r10
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1600], rbp
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+152]
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+160]
	mul r13
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+168]
	mul r12
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov rax, QWORD PTR [rdi+176]
	mul r11
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov QWORD PTR [rdi+1608], r15
	xor r15d, r15d
	mov rax, QWORD PTR [rdi+160]
	mul r14
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+168]
	mul r13
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov rax, QWORD PTR [rdi+176]
	mul r12
	add rcx, rax
	adc rbp, rdx
	adc r15, 0
	mov QWORD PTR [rdi+1616], rcx
	xor ecx, ecx
	mov rax, QWORD PTR [rdi+168]
	mul r14
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov rax, QWORD PTR [rdi+176]
	mul r13
	add rbp, rax
	adc r15, rdx
	adc rcx, 0
	mov QWORD PTR [rdi+1624], rbp
	xor ebp, ebp
	mov rax, QWORD PTR [rdi+176]
	mul r14
	add r15, rax
	adc rcx, rdx
	adc rbp, 0
	mov QWORD PTR [rdi+1632], r15
	xor r15d, r15d
	mov QWORD PTR [rdi+1640], rcx
	xor ecx, ecx
	xor r15d, r15d
	mov r8, QWORD PTR [rdi+1536]
	mov r9, QWORD PTR [rdi+1544]
	mov r10, QWORD PTR [rdi+1552]
	mov r11, QWORD PTR [rdi+1560]
	mov r12, QWORD PTR [rdi+1568]
	mov r13, QWORD PTR [rdi+1576]
	mov r14, QWORD PTR [rdi+1584]
	add r8, QWORD PTR [rdi+1592]
	adc r9, QWORD PTR [rdi+1600]
	adc r10, QWORD PTR [rdi+1608]
	adc r11, QWORD PTR [rdi+1616]
	adc r12, QWORD PTR [rdi+1624]
	adc r13, QWORD PTR [rdi+1632]
	adc r14, QWORD PTR [rdi+1640]
	adc r15, 0
	mov rax, QWORD PTR [rdi+1616]
	mov edx, eax
	sub rax, rdx
	add r11, rax
	adc r12, QWORD PTR [rdi+1624]
	adc r13, QWORD PTR [rdi+1632]
	adc r14, QWORD PTR [rdi+1640]
	adc r15, 0
	mov rcx, QWORD PTR [rdi+1588]
	mov edx, ecx
	sub rcx, rdx
	mov edx, DWORD PTR [rdi+1644]
	add rcx, rdx
	add r8, QWORD PTR [rdi+1620]
	adc r9, QWORD PTR [rdi+1628]
	adc r10, QWORD PTR [rdi+1636]
	adc r11, rcx
	adc r12, QWORD PTR [rdi+1596]
	adc r13, QWORD PTR [rdi+1604]
	adc r14, QWORD PTR [rdi+1612]
	adc r15, 0
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	mov QWORD PTR [rdi+320], r8
	mov QWORD PTR [rdi+328], r9
	mov QWORD PTR [rdi+336], r10
	mov QWORD PTR [rdi+344], r11
	mov QWORD PTR [rdi+352], r12
	mov QWORD PTR [rdi+360], r13
	mov QWORD PTR [rdi+368], r14
	mov r15d, 1
	mov r8, QWORD PTR [rdi+256]
	mov r9, QWORD PTR [rdi+264]
	mov r10, QWORD PTR [rdi+272]
	mov r11, QWORD PTR [rdi+280]
	mov r12, QWORD PTR [rdi+288]
	mov r13, QWORD PTR [rdi+296]
	mov r14, QWORD PTR [rdi+304]
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	sbb r15, r15
	mov rax, QWORD PTR [rdi+256]
	xor r8, rax
	and r8, r15
	xor r8, rax
	mov rax, QWORD PTR [rdi+264]
	xor r9, rax
	and r9, r15
	xor r9, rax
	mov rax, QWORD PTR [rdi+272]
	xor r10, rax
	and r10, r15
	xor r10, rax
	mov rax, QWORD PTR [rdi+280]
	xor r11, rax
	and r11, r15
	xor r11, rax
	mov rax, QWORD PTR [rdi+288]
	xor r12, rax
	and r12, r15
	xor r12, rax
	mov rax, QWORD PTR [rdi+296]
	xor r13, rax
	and r13, r15
	xor r13, rax
	mov rax, QWORD PTR [rdi+304]
	xor r14, rax
	and r14, r15
	xor r14, rax
	mov rsi, r8
	and rsi, 1
	ror rsi, 57
	mov r15d, 1
	mov r8, QWORD PTR [rdi+320]
	mov r9, QWORD PTR [rdi+328]
	mov r10, QWORD PTR [rdi+336]
	mov r11, QWORD PTR [rdi+344]
	mov r12, QWORD PTR [rdi+352]
	mov r13, QWORD PTR [rdi+360]
	mov r14, QWORD PTR [rdi+368]
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	sbb r15, r15
	mov rax, QWORD PTR [rdi+320]
	xor r8, rax
	and r8, r15
	xor r8, rax
	mov rax, QWORD PTR [rdi+328]
	xor r9, rax
	and r9, r15
	xor r9, rax
	mov rax, QWORD PTR [rdi+336]
	xor r10, rax
	and r10, r15
	xor r10, rax
	mov rax, QWORD PTR [rdi+344]
	xor r11, rax
	and r11, r15
	xor r11, rax
	mov rax, QWORD PTR [rdi+352]
	xor r12, rax
	and r12, r15
	xor r12, rax
	mov rax, QWORD PTR [rdi+360]
	xor r13, rax
	and r13, r15
	xor r13, rax
	mov rax, QWORD PTR [rdi+368]
	xor r14, rax
	and r14, r15
	xor r14, rax
	mov rax, QWORD PTR [rdi+48]
	mov QWORD PTR [rax], r8
	mov QWORD PTR [rax+8], r9
	mov QWORD PTR [rax+16], r10
	mov QWORD PTR [rax+24], r11
	mov QWORD PTR [rax+32], r12
	mov QWORD PTR [rax+40], r13
	mov QWORD PTR [rax+48], r14
	mov BYTE PTR [rax+56], sil
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	ret
	.p2align 6
