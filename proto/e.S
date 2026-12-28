.intel_syntax noprefix
.text
.globl e_vg_p521_mul_base_ifma
.p2align 6
e_vg_p521_mul_base_ifma:
mov QWORD PTR [rdi+2152], rbx
mov QWORD PTR [rdi+2168], r12
mov QWORD PTR [rdi+2176], r13
mov QWORD PTR [rdi+2184], r14
mov QWORD PTR [rdi+2192], r15
movq rsi, xmm10
movabs rax, -6753107574710350341
mov QWORD PTR [rdi+3024], rax
movabs rax, -2151283406721131480
mov QWORD PTR [rdi+3032], rax
movabs rax, 4619003661374926103
mov QWORD PTR [rdi+3040], rax
movabs rax, -2937265881934711606
mov QWORD PTR [rdi+3048], rax
mov eax, 2
mov QWORD PTR [rdi+3056], rax
xor eax, eax
mov QWORD PTR [rdi+3064], rax
mov QWORD PTR [rdi+3072], rax
mov QWORD PTR [rdi+3080], rax
mov eax, 32512
mov QWORD PTR [rdi+3088], rax
xor eax, eax
mov QWORD PTR [rdi+3096], rax
mov r8, QWORD PTR [rdi+3024]
add r8, QWORD PTR [rdi+2296]
mov QWORD PTR [rdi+3024], r8
mov r8, QWORD PTR [rdi+3032]
adc r8, QWORD PTR [rdi+2304]
mov QWORD PTR [rdi+3032], r8
mov r8, QWORD PTR [rdi+3040]
adc r8, QWORD PTR [rdi+2312]
mov QWORD PTR [rdi+3040], r8
mov r8, QWORD PTR [rdi+3048]
adc r8, QWORD PTR [rdi+2320]
mov QWORD PTR [rdi+3048], r8
mov r8, QWORD PTR [rdi+3056]
adc r8, QWORD PTR [rdi+2328]
mov QWORD PTR [rdi+3056], r8
mov r8, QWORD PTR [rdi+3064]
adc r8, QWORD PTR [rdi+2336]
mov QWORD PTR [rdi+3064], r8
mov r8, QWORD PTR [rdi+3072]
adc r8, QWORD PTR [rdi+2344]
mov QWORD PTR [rdi+3072], r8
mov r8, QWORD PTR [rdi+3080]
adc r8, QWORD PTR [rdi+2352]
mov QWORD PTR [rdi+3080], r8
mov r8, QWORD PTR [rdi+3088]
adc r8, QWORD PTR [rdi+2360]
mov QWORD PTR [rdi+3088], r8
mov r8, QWORD PTR [rdi+3096]
adc r8, 0
mov QWORD PTR [rdi+3096], r8
mov eax, 1
mov QWORD PTR [rdi+3104], rax
xor eax, eax
mov QWORD PTR [rdi+3112], rax
mov QWORD PTR [rdi+3120], rax
mov QWORD PTR [rdi+3128], rax
mov QWORD PTR [rdi+3136], rax
mov QWORD PTR [rdi+3144], rax
mov QWORD PTR [rdi+3152], rax
mov QWORD PTR [rdi+3160], rax
mov QWORD PTR [rdi+3168], rax
mov QWORD PTR [rdi+3176], rax
mov QWORD PTR [rdi+3184], rax
movabs rax, 4611686018427355136
mov QWORD PTR [rdi+2560], rax
mov QWORD PTR [rdi+2568], rax
mov QWORD PTR [rdi+2576], rax
mov QWORD PTR [rdi+2584], rax
movabs rax, 4611686018427371520
mov QWORD PTR [rdi+2592], rax
mov QWORD PTR [rdi+2600], rax
mov QWORD PTR [rdi+2608], rax
mov QWORD PTR [rdi+2616], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+2624], rax
mov QWORD PTR [rdi+2632], rax
mov QWORD PTR [rdi+2640], rax
mov QWORD PTR [rdi+2648], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+2656], rax
mov QWORD PTR [rdi+2664], rax
mov QWORD PTR [rdi+2672], rax
mov QWORD PTR [rdi+2680], rax
xor eax, eax
mov QWORD PTR [rdi+2688], rax
mov QWORD PTR [rdi+2696], rax
mov rax, -1
mov QWORD PTR [rdi+2704], rax
xor eax, eax
mov QWORD PTR [rdi+2712], rax
mov QWORD PTR [rdi+2720], rax
mov QWORD PTR [rdi+2728], rax
mov rax, -1
mov QWORD PTR [rdi+2736], rax
mov QWORD PTR [rdi+2744], rax
xor eax, eax
mov QWORD PTR [rdi+2752], rax
mov QWORD PTR [rdi+2760], rax
mov QWORD PTR [rdi+2768], rax
mov QWORD PTR [rdi+2776], rax
mov QWORD PTR [rdi+2784], rax
mov QWORD PTR [rdi+2792], rax
mov QWORD PTR [rdi+2800], rax
mov QWORD PTR [rdi+2808], rax
mov QWORD PTR [rdi+2816], rax
mov QWORD PTR [rdi+2824], rax
mov r10, rdi
add r10, 2560
xor ebx, ebx
movabs rax, 281474976710655
mov QWORD PTR [rdi+3328], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+3336], rax
movabs rax, 18014398509481920
mov QWORD PTR [rdi+3344], rax
mov eax, 1
mov QWORD PTR [rdi+3352], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3360], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3368], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3376], rax
xor eax, eax
mov QWORD PTR [rdi+3384], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+3392], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+3400], rax
movabs rax, 18014398509481920
mov QWORD PTR [rdi+3408], rax
xor eax, eax
mov QWORD PTR [rdi+3416], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3424], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3432], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3440], rax
xor eax, eax
mov QWORD PTR [rdi+3448], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3456], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3464], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3472], rax
xor eax, eax
mov QWORD PTR [rdi+3480], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+3488], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+3496], rax
movabs rax, 18014398509481920
mov QWORD PTR [rdi+3504], rax
xor eax, eax
mov QWORD PTR [rdi+3512], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3520], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3528], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3536], rax
xor eax, eax
mov QWORD PTR [rdi+3544], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3552], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3560], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3568], rax
xor eax, eax
mov QWORD PTR [rdi+3576], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+3584], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+3592], rax
movabs rax, 18014398509481920
mov QWORD PTR [rdi+3600], rax
xor eax, eax
mov QWORD PTR [rdi+3608], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3616], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3624], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3632], rax
xor eax, eax
mov QWORD PTR [rdi+3640], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3648], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3656], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3664], rax
xor eax, eax
mov QWORD PTR [rdi+3672], rax
movabs rax, 3377699720527867
mov QWORD PTR [rdi+24096], rax
mov QWORD PTR [rdi+24104], rax
mov QWORD PTR [rdi+24112], rax
mov QWORD PTR [rdi+24120], rax
movabs rax, 2533274790395903
mov QWORD PTR [rdi+24128], rax
mov QWORD PTR [rdi+24136], rax
mov QWORD PTR [rdi+24144], rax
mov QWORD PTR [rdi+24152], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+24160], rax
mov QWORD PTR [rdi+24168], rax
mov QWORD PTR [rdi+24176], rax
mov QWORD PTR [rdi+24184], rax
movabs rax, 844424930131962
mov QWORD PTR [rdi+24192], rax
mov QWORD PTR [rdi+24200], rax
mov QWORD PTR [rdi+24208], rax
mov QWORD PTR [rdi+24216], rax
movabs rax, 703687441776639
mov QWORD PTR [rdi+24224], rax
mov QWORD PTR [rdi+24232], rax
mov QWORD PTR [rdi+24240], rax
mov QWORD PTR [rdi+24248], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+24256], rax
mov QWORD PTR [rdi+24264], rax
mov QWORD PTR [rdi+24272], rax
mov QWORD PTR [rdi+24280], rax
movabs rax, 844424930131956
mov QWORD PTR [rdi+24288], rax
mov QWORD PTR [rdi+24296], rax
mov QWORD PTR [rdi+24304], rax
mov QWORD PTR [rdi+24312], rax
movabs rax, 140737488355319
mov QWORD PTR [rdi+24320], rax
mov QWORD PTR [rdi+24328], rax
mov QWORD PTR [rdi+24336], rax
mov QWORD PTR [rdi+24344], rax
movabs rax, 140737488355323
mov QWORD PTR [rdi+24352], rax
mov QWORD PTR [rdi+24360], rax
mov QWORD PTR [rdi+24368], rax
mov QWORD PTR [rdi+24376], rax
movabs rax, 140737488355325
mov QWORD PTR [rdi+24384], rax
mov QWORD PTR [rdi+24392], rax
mov QWORD PTR [rdi+24400], rax
mov QWORD PTR [rdi+24408], rax
movabs rax, 555631604026832970
mov QWORD PTR [rdi+24416], rax
mov QWORD PTR [rdi+24424], rax
mov QWORD PTR [rdi+24432], rax
mov QWORD PTR [rdi+24440], rax
movabs rax, 833447406040248468
mov QWORD PTR [rdi+24448], rax
mov QWORD PTR [rdi+24456], rax
mov QWORD PTR [rdi+24464], rax
mov QWORD PTR [rdi+24472], rax
movabs rax, 1111263208053663966
mov QWORD PTR [rdi+24480], rax
mov QWORD PTR [rdi+24488], rax
mov QWORD PTR [rdi+24496], rax
mov QWORD PTR [rdi+24504], rax
movabs rax, 277815802013415498
mov QWORD PTR [rdi+24512], rax
mov QWORD PTR [rdi+24520], rax
mov QWORD PTR [rdi+24528], rax
mov QWORD PTR [rdi+24536], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+24544], rax
mov QWORD PTR [rdi+24552], rax
mov QWORD PTR [rdi+24560], rax
mov QWORD PTR [rdi+24568], rax
vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
vmovdqu64 YMMWORD PTR [rdi+8768], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
vmovdqu64 YMMWORD PTR [rdi+8800], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3360]
vmovdqu64 YMMWORD PTR [rdi+8832], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3360]
vmovdqu64 YMMWORD PTR [rdi+8864], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3392]
vmovdqu64 YMMWORD PTR [rdi+8896], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3392]
vmovdqu64 YMMWORD PTR [rdi+8928], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3424]
vmovdqu64 YMMWORD PTR [rdi+8960], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3424]
vmovdqu64 YMMWORD PTR [rdi+8992], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3456]
vmovdqu64 YMMWORD PTR [rdi+9024], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3456]
vmovdqu64 YMMWORD PTR [rdi+9056], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3488]
vmovdqu64 YMMWORD PTR [rdi+9088], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3488]
vmovdqu64 YMMWORD PTR [rdi+9120], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3520]
vmovdqu64 YMMWORD PTR [rdi+9152], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3520]
vmovdqu64 YMMWORD PTR [rdi+9184], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3552]
vmovdqu64 YMMWORD PTR [rdi+9216], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3552]
vmovdqu64 YMMWORD PTR [rdi+9248], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3584]
vmovdqu64 YMMWORD PTR [rdi+9280], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3584]
vmovdqu64 YMMWORD PTR [rdi+9312], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3616]
vmovdqu64 YMMWORD PTR [rdi+9344], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3616]
vmovdqu64 YMMWORD PTR [rdi+9376], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3648]
vmovdqu64 YMMWORD PTR [rdi+9408], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+3648]
vmovdqu64 YMMWORD PTR [rdi+9440], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24096]
vmovdqu64 YMMWORD PTR [rdi+7808], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24096]
vmovdqu64 YMMWORD PTR [rdi+7840], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24128]
vmovdqu64 YMMWORD PTR [rdi+7872], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24128]
vmovdqu64 YMMWORD PTR [rdi+7904], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24160]
vmovdqu64 YMMWORD PTR [rdi+7936], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24160]
vmovdqu64 YMMWORD PTR [rdi+7968], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24192]
vmovdqu64 YMMWORD PTR [rdi+8000], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24192]
vmovdqu64 YMMWORD PTR [rdi+8032], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24224]
vmovdqu64 YMMWORD PTR [rdi+8064], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24224]
vmovdqu64 YMMWORD PTR [rdi+8096], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24256]
vmovdqu64 YMMWORD PTR [rdi+8128], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24256]
vmovdqu64 YMMWORD PTR [rdi+8160], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24288]
vmovdqu64 YMMWORD PTR [rdi+8192], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24288]
vmovdqu64 YMMWORD PTR [rdi+8224], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24320]
vmovdqu64 YMMWORD PTR [rdi+8256], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24320]
vmovdqu64 YMMWORD PTR [rdi+8288], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24352]
vmovdqu64 YMMWORD PTR [rdi+8320], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24352]
vmovdqu64 YMMWORD PTR [rdi+8352], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24384]
vmovdqu64 YMMWORD PTR [rdi+8384], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24384]
vmovdqu64 YMMWORD PTR [rdi+8416], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24416]
vmovdqu64 YMMWORD PTR [rdi+8448], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24416]
vmovdqu64 YMMWORD PTR [rdi+8480], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24448]
vmovdqu64 YMMWORD PTR [rdi+8512], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24448]
vmovdqu64 YMMWORD PTR [rdi+8544], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24480]
vmovdqu64 YMMWORD PTR [rdi+8576], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24480]
vmovdqu64 YMMWORD PTR [rdi+8608], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24512]
vmovdqu64 YMMWORD PTR [rdi+8640], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24512]
vmovdqu64 YMMWORD PTR [rdi+8672], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24544]
vmovdqu64 YMMWORD PTR [rdi+8704], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+24544]
vmovdqu64 YMMWORD PTR [rdi+8736], ymm0
mov r15, rdi
add r15, 3328
mov r13d, 2
20:
call e_vg_p521_leaf8_ifma
add r15, 1408
sub r13, 1
jne 20b
mov r15, rdi
add r15, 11136
mov r13d, 7
21:
call e_vg_p521_leaf8_ifma
add r15, 1408
sub r13, 1
jne 21b
mov eax, 0
kmovw k2, eax
kmovw k3, eax
kmovw k4, eax
kmovw k5, eax
kmovw k6, eax
kmovw k7, eax
mov r8d, 0
mov r9d, 0
mov edx, 0
mov r10d, 0
mov r11d, 0
mov r10d, 3904
mov eax, 17
kmovw k2, eax
mov eax, 34
kmovw k3, eax
mov eax, 68
kmovw k4, eax
mov eax, 136
kmovw k5, eax
mov r8d, 1664
mov r9d, 2368
mov edx, 3072
call e_vg_p521_sub2_zmm_ifma
mov r8d, 5568
mov r9d, 6272
mov edx, 10496
call e_vg_p521_sub2_zmm_ifma
mov r8d, 10496
mov r9d, 3072
mov edx, 10496
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 6976
mov r9d, 7680
mov edx, 10848
call e_vg_p521_sub2_zmm_ifma
mov r8d, 10496
mov r9d, 10848
mov edx, 10848
call e_vg_p521_mul_zmm_ifma
mov r8d, 10848
mov r9d, 10848
mov edx, 11200
call e_vg_p521_mul_zmm_ifma
mov r8d, 11200
mov r9d, 10848
mov edx, 11552
call e_vg_p521_mul_zmm_ifma
mov r8d, 6976
mov r9d, 7680
mov edx, 11904
call e_vg_p521_sub2_zmm_ifma
mov r8d, 6976
mov r9d, 7680
mov edx, 6976
call e_vg_p521_add_zmm_ifma
mov r8d, 11200
mov r9d, 6976
mov edx, 6976
call e_vg_p521_mul_zmm_ifma
mov r8d, 7328
mov r9d, 8032
mov edx, 7680
call e_vg_p521_sub3_zmm_ifma
mov r8d, 7680
mov r9d, 10496
mov edx, 7680
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 7680
mov r9d, 7680
mov edx, 10496
call e_vg_p521_mul_zmm_ifma
mov r8d, 6976
mov r9d, 10496
mov edx, 10496
call e_vg_p521_sub2_zmm_ifma
mov r8d, 6976
mov r9d, 10496
mov edx, 6976
call e_vg_p521_dsub_zmm_ifma
mov r8d, 7680
mov r9d, 6976
mov edx, 7680
call e_vg_p521_mul_cb_zmm_ifma
mov r8d, 7328
mov r9d, 8032
mov edx, 7328
call e_vg_p521_add3_zmm_ifma
mov r8d, 7328
mov r9d, 11552
mov edx, 7328
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 7680
mov r9d, 7328
mov edx, 7680
call e_vg_p521_add_zmm_ifma
mov r8d, 11904
mov r9d, 3072
mov edx, 3072
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 5568
mov r9d, 6272
mov edx, 6976
call e_vg_p521_sub2_zmm_ifma
mov r8d, 6976
mov r9d, 11904
mov edx, 6976
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 5568
mov r9d, 6272
mov edx, 5568
call e_vg_p521_add_zmm_ifma
mov r8d, 11200
mov r9d, 5568
mov edx, 5568
call e_vg_p521_mul_zmm_ifma
mov r8d, 5920
mov r9d, 6624
mov edx, 6272
call e_vg_p521_sub3_zmm_ifma
mov r8d, 6272
mov r9d, 3072
mov edx, 6272
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 6272
mov r9d, 6272
mov edx, 3072
call e_vg_p521_mul_zmm_ifma
mov r8d, 5568
mov r9d, 3072
mov edx, 3072
call e_vg_p521_sub2_zmm_ifma
mov r8d, 5568
mov r9d, 3072
mov edx, 5568
call e_vg_p521_dsub_zmm_ifma
mov r8d, 6272
mov r9d, 5568
mov edx, 6272
call e_vg_p521_mul_cb_zmm_ifma
mov r8d, 5920
mov r9d, 6624
mov edx, 5920
call e_vg_p521_add3_zmm_ifma
mov r8d, 5920
mov r9d, 11552
mov edx, 5920
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 6272
mov r9d, 5920
mov edx, 6272
call e_vg_p521_add_zmm_ifma
mov r8d, 1664
mov r9d, 2368
mov edx, 1664
call e_vg_p521_add_zmm_ifma
mov r8d, 11200
mov r9d, 1664
mov edx, 11200
call e_vg_p521_mul_zmm_ifma
mov r8d, 2016
mov r9d, 2720
mov edx, 1664
call e_vg_p521_sub3_zmm_ifma
mov r8d, 1664
mov r9d, 6976
mov edx, 1664
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 1664
mov r9d, 1664
mov edx, 2368
call e_vg_p521_mul_zmm_ifma
mov r8d, 11200
mov r9d, 2368
mov edx, 2368
call e_vg_p521_sub2_zmm_ifma
mov r8d, 11200
mov r9d, 2368
mov edx, 11200
call e_vg_p521_dsub_zmm_ifma
mov r8d, 1664
mov r9d, 11200
mov edx, 1664
call e_vg_p521_mul_cb_zmm_ifma
mov r8d, 2016
mov r9d, 2720
mov edx, 2016
call e_vg_p521_add3_zmm_ifma
mov r8d, 2016
mov r9d, 11552
mov edx, 2016
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 1664
mov r9d, 2016
mov edx, 1664
call e_vg_p521_add_zmm_ifma
mov r8d, 8384
mov r9d, 9088
mov edx, 2016
call e_vg_p521_sub2_zmm_ifma
mov r8d, 10848
mov r9d, 2016
mov edx, 2016
call e_vg_p521_mul_zmm_ifma
mov r10, rdi
add r10, 2560
mov r15, rdi
add r15, 11136
call e_vg_p521_leaf8_ifma
mov eax, 0
kmovw k2, eax
kmovw k3, eax
kmovw k4, eax
kmovw k5, eax
kmovw k6, eax
kmovw k7, eax
mov r8d, 0
mov r9d, 0
mov edx, 0
mov r10d, 0
mov r11d, 0
mov r10d, 3904
mov eax, 17
kmovw k2, eax
mov eax, 34
kmovw k3, eax
mov eax, 68
kmovw k4, eax
mov eax, 136
kmovw k5, eax
mov r8d, 9792
mov r9d, 5568
mov edx, 2720
call e_vg_p521_sub2_zmm_ifma
mov r8d, 2016
mov r9d, 2720
mov edx, 2720
call e_vg_p521_mul_zmm_ifma
mov r8d, 2720
mov r9d, 2720
mov edx, 6624
call e_vg_p521_mul_zmm_ifma
mov r8d, 6624
mov r9d, 2720
mov edx, 6976
call e_vg_p521_mul_zmm_ifma
mov r8d, 9792
mov r9d, 5568
mov edx, 7328
call e_vg_p521_sub2_zmm_ifma
mov r8d, 9792
mov r9d, 5568
mov edx, 8032
call e_vg_p521_add_zmm_ifma
mov r8d, 6624
mov r9d, 8032
mov edx, 8032
call e_vg_p521_mul_zmm_ifma
mov r8d, 10144
mov r9d, 5920
mov edx, 11200
call e_vg_p521_sub3_zmm_ifma
mov r8d, 11200
mov r9d, 2016
mov edx, 11200
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 11200
mov r9d, 11200
mov edx, 2016
call e_vg_p521_mul_zmm_ifma
mov r8d, 8032
mov r9d, 2016
mov edx, 2016
call e_vg_p521_sub2_zmm_ifma
mov r8d, 8032
mov r9d, 2016
mov edx, 8032
call e_vg_p521_dsub_zmm_ifma
mov r8d, 11200
mov r9d, 8032
mov edx, 11200
call e_vg_p521_mul_cb_zmm_ifma
mov r8d, 10144
mov r9d, 5920
mov edx, 10144
call e_vg_p521_add3_zmm_ifma
mov r8d, 10144
mov r9d, 6976
mov edx, 10144
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 11200
mov r9d, 10144
mov edx, 11200
call e_vg_p521_add_zmm_ifma
mov r8d, 10848
mov r9d, 7328
mov edx, 10848
call e_vg_p521_mul_zmm_ifma
mov r8d, 8384
mov r9d, 9088
mov edx, 5920
call e_vg_p521_add_zmm_ifma
mov r8d, 6624
mov r9d, 5920
mov edx, 5920
call e_vg_p521_mul_zmm_ifma
mov r8d, 8736
mov r9d, 9440
mov edx, 7328
call e_vg_p521_sub3_zmm_ifma
mov r8d, 7328
mov r9d, 10848
mov edx, 7328
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 7328
mov r9d, 7328
mov edx, 8032
call e_vg_p521_mul_zmm_ifma
mov r8d, 5920
mov r9d, 8032
mov edx, 8032
call e_vg_p521_sub2_zmm_ifma
mov r8d, 5920
mov r9d, 8032
mov edx, 5920
call e_vg_p521_dsub_zmm_ifma
mov r8d, 7328
mov r9d, 5920
mov edx, 7328
call e_vg_p521_mul_cb_zmm_ifma
mov r8d, 8736
mov r9d, 9440
mov edx, 8736
call e_vg_p521_add3_zmm_ifma
mov r8d, 8736
mov r9d, 6976
mov edx, 8736
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 7328
mov r9d, 8736
mov edx, 7328
call e_vg_p521_add_zmm_ifma
mov r10, rdi
add r10, 2560
mov r15, rdi
add r15, 23104
call e_vg_p521_leaf8_ifma
mov eax, 0
kmovw k2, eax
kmovw k3, eax
kmovw k4, eax
kmovw k5, eax
kmovw k6, eax
kmovw k7, eax
mov r8d, 0
mov r9d, 0
mov edx, 0
mov r10d, 0
mov r11d, 0
mov r10d, 3904
mov eax, 17
kmovw k2, eax
mov eax, 34
kmovw k3, eax
mov eax, 68
kmovw k4, eax
mov eax, 136
kmovw k5, eax
mov r8d, 11552
mov r9d, 6624
mov edx, 11552
call e_vg_p521_mul_zmm_ifma
mov r11d, 0
mov ecx, 11
22:
vmovdqu64 zmm16, ZMMWORD PTR [rdi+r11*2+23808]
vmovdqu64 zmm17, ZMMWORD PTR [rdi+r11*2+8768]
vpxorq zmm18, zmm18, zmm18
vpermq zmm30, zmm17, 0
vmovdqa64 zmm31, zmm30
vpaddq zmm30, zmm30, zmm30
vpaddq zmm30, zmm30, zmm31
vpaddq zmm18, zmm18, zmm30
vpsllq zmm30, zmm16, 1
vpsubq zmm18, zmm18, zmm30
vmovdqu64 ZMMWORD PTR [rdi+r11*2+23808], zmm18
lea r11, QWORD PTR [r11+32]
sub rcx, 1
jne 22b
mov r8d, 11904
mov r9d, 6976
mov edx, 11904
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 8384
mov r9d, 9088
mov edx, 8384
call e_vg_p521_sub2_zmm_ifma
mov r8d, 9792
mov r9d, 5568
mov edx, 9792
call e_vg_p521_sub2_zmm_ifma
mov r8d, 8384
mov r9d, 9792
mov edx, 8384
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 8384
mov r9d, 8384
mov edx, 5568
call e_vg_p521_mul_zmm_ifma
mov r8d, 5568
mov r9d, 8384
mov edx, 5920
call e_vg_p521_mul_zmm_ifma
mov r8d, 5568
mov r9d, 2368
mov edx, 5568
call e_vg_p521_mul_zmm_ifma
mov r8d, 5920
mov r9d, 1664
mov edx, 5920
call e_vg_p521_mul_zmm_ifma
mov r8d, 8384
mov r9d, 8384
mov edx, 1664
call e_vg_p521_mul_zmm_ifma
mov r8d, 1664
mov r9d, 8384
mov edx, 2368
call e_vg_p521_mul_zmm_ifma
mov r8d, 1664
mov r9d, 3072
mov edx, 1664
call e_vg_p521_mul_zmm_ifma
mov r8d, 2368
mov r9d, 6272
mov edx, 2368
call e_vg_p521_mul_zmm_ifma
mov r8d, 8384
mov r9d, 8384
mov edx, 3072
call e_vg_p521_mul_zmm_ifma
mov r8d, 3072
mov r9d, 8384
mov edx, 8384
call e_vg_p521_mul_zmm_ifma
mov r8d, 3072
mov r9d, 10496
mov edx, 3072
call e_vg_p521_mul_zmm_ifma
mov r8d, 8384
mov r9d, 7680
mov edx, 8384
call e_vg_p521_mul_zmm_ifma
mov r8d, 5568
mov r9d, 1664
mov edx, 6272
call e_vg_p521_sub2_zmm_ifma
mov r8d, 3072
mov r9d, 8032
mov edx, 6624
call e_vg_p521_sub2_zmm_ifma
mov r8d, 6624
mov r9d, 6272
mov edx, 6624
call e_vg_p521_mul_ca_zmm_ifma
mov r11d, 0
mov ecx, 11
23:
vmovdqu64 zmm16, ZMMWORD PTR [rdi+r11*2+4032]
vmovdqu64 zmm17, ZMMWORD PTR [rdi+r11*2+23104]
vmovdqu64 zmm18, ZMMWORD PTR [rdi+r11*2+8768]
vmovdqa64 zmm19, zmm17
vpermq zmm30, zmm18, 0
vpsllq zmm30, zmm30, 2
vpaddq zmm19, zmm19, zmm30
vpsubq zmm19, zmm19, zmm16
vmovdqu64 ZMMWORD PTR [rdi+r11*2+13952], zmm19
lea r11, QWORD PTR [r11+32]
sub rcx, 1
jne 23b
mov r8d, 6976
mov r9d, 6624
mov edx, 6976
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 6976
mov r9d, 6976
mov edx, 7680
call e_vg_p521_add_zmm_ifma
mov r8d, 7680
mov r9d, 7680
mov edx, 7680
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 7680
mov r9d, 6976
mov edx, 8736
call e_vg_p521_mul_zmm_ifma
mov r11d, 0
mov ecx, 11
24:
vmovdqu64 zmm16, ZMMWORD PTR [rdi+r11*2+4032]
vmovdqu64 zmm17, ZMMWORD PTR [rdi+r11*2+23104]
vmovdqu64 zmm18, ZMMWORD PTR [rdi+r11*2+8768]
vmovdqa64 zmm19, zmm17
vpermq zmm30, zmm18, 0
vpsllq zmm30, zmm30, 2
vpaddq zmm19, zmm19, zmm30
vpsubq zmm19, zmm19, zmm16
vmovdqu64 ZMMWORD PTR [rdi+r11*2+18176], zmm19
lea r11, QWORD PTR [r11+32]
sub rcx, 1
jne 24b
mov r8d, 2016
mov r9d, 11552
mov edx, 2016
call e_vg_p521_add_zmm_ifma
mov r8d, 2016
mov r9d, 7680
mov edx, 2016
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 11200
mov r9d, 11904
mov edx, 9440
call e_vg_p521_sub3_zmm_ifma
mov r8d, 9440
mov r9d, 6624
mov edx, 9440
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 9440
mov r9d, 9440
mov edx, 6624
call e_vg_p521_mul_zmm_ifma
mov r8d, 2016
mov r9d, 6624
mov edx, 6624
call e_vg_p521_sub2_zmm_ifma
mov r8d, 2016
mov r9d, 6624
mov edx, 2016
call e_vg_p521_dsub_zmm_ifma
mov r8d, 9440
mov r9d, 2016
mov edx, 9440
call e_vg_p521_mul_cb_zmm_ifma
mov r8d, 11200
mov r9d, 11904
mov edx, 11200
call e_vg_p521_add_zmm_ifma
mov r8d, 8736
mov r9d, 11200
mov edx, 11200
call e_vg_p521_mul_zmm_ifma
mov r8d, 9440
mov r9d, 11200
mov edx, 9440
call e_vg_p521_add_zmm_ifma
mov r8d, 9088
mov r9d, 6272
mov edx, 6272
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 3072
mov r9d, 8032
mov edx, 2016
call e_vg_p521_sub2_zmm_ifma
mov r8d, 2016
mov r9d, 9088
mov edx, 2016
call e_vg_p521_mul_ca_cb_zmm_ifma
mov r8d, 8032
mov r9d, 3072
mov edx, 8032
call e_vg_p521_add_zmm_ifma
mov r8d, 8032
mov r9d, 7680
mov edx, 8032
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 8384
mov r9d, 7328
mov edx, 3072
call e_vg_p521_sub2_zmm_ifma
mov r8d, 3072
mov r9d, 6272
mov edx, 3072
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 3072
mov r9d, 3072
mov edx, 6272
call e_vg_p521_mul_zmm_ifma
mov r8d, 8032
mov r9d, 6272
mov edx, 6272
call e_vg_p521_sub2_zmm_ifma
mov r8d, 8032
mov r9d, 6272
mov edx, 8032
call e_vg_p521_dsub_zmm_ifma
mov r8d, 3072
mov r9d, 8032
mov edx, 3072
call e_vg_p521_mul_cb_zmm_ifma
mov r8d, 7328
mov r9d, 8384
mov edx, 7328
call e_vg_p521_add_zmm_ifma
mov r8d, 8736
mov r9d, 7328
mov edx, 7328
call e_vg_p521_mul_zmm_ifma
mov r8d, 3072
mov r9d, 7328
mov edx, 3072
call e_vg_p521_add_zmm_ifma
mov r8d, 5568
mov r9d, 1664
mov edx, 5568
call e_vg_p521_add_zmm_ifma
mov r8d, 7680
mov r9d, 5568
mov edx, 7680
call e_vg_p521_mul_zmm_ifma
mov r8d, 5920
mov r9d, 2368
mov edx, 1664
call e_vg_p521_sub2_zmm_ifma
mov r8d, 2016
mov r9d, 1664
mov edx, 2016
call e_vg_p521_mul_zmm_ifma
mov r8d, 2016
mov r9d, 2016
mov edx, 1664
call e_vg_p521_mul_zmm_ifma
mov r8d, 7680
mov r9d, 1664
mov edx, 1664
call e_vg_p521_sub2_zmm_ifma
mov r8d, 7680
mov r9d, 1664
mov edx, 7680
call e_vg_p521_dsub_zmm_ifma
mov r8d, 2016
mov r9d, 7680
mov edx, 2016
call e_vg_p521_mul_cb_zmm_ifma
mov r8d, 5920
mov r9d, 2368
mov edx, 5920
call e_vg_p521_add_zmm_ifma
mov r8d, 8736
mov r9d, 5920
mov edx, 8736
call e_vg_p521_mul_zmm_ifma
mov r8d, 2016
mov r9d, 8736
mov edx, 2016
call e_vg_p521_add_zmm_ifma
mov r8d, 1664
mov r9d, 6272
mov edx, 2368
call e_vg_p521_sub3_zmm_ifma
mov r8d, 2368
mov r9d, 2368
mov edx, 5568
call e_vg_p521_add_zmm_ifma
mov r8d, 5568
mov r9d, 5568
mov edx, 5568
call e_vg_p521_mul_ca_cb_zmm_ifma
mov r8d, 5568
mov r9d, 2368
mov edx, 5920
call e_vg_p521_mul_cb_zmm_ifma
mov r8d, 6272
mov r9d, 1664
mov edx, 6272
call e_vg_p521_add_zmm_ifma
mov r8d, 6272
mov r9d, 5568
mov edx, 6272
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 2016
mov r9d, 3072
mov edx, 1664
call e_vg_p521_sub3_zmm_ifma
mov r8d, 1664
mov r9d, 1664
mov edx, 7328
call e_vg_p521_mul_ca_cb_zmm_ifma
mov r8d, 6272
mov r9d, 7328
mov edx, 7328
call e_vg_p521_sub2_zmm_ifma
mov r8d, 6272
mov r9d, 7328
mov edx, 6272
call e_vg_p521_dsub_zmm_ifma
mov r8d, 1664
mov r9d, 6272
mov edx, 1664
call e_vg_p521_mul_ca_cb_zmm_ifma
mov r8d, 3072
mov r9d, 2016
mov edx, 3072
call e_vg_p521_add_zmm_ifma
mov r8d, 3072
mov r9d, 5920
mov edx, 3072
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 1664
mov r9d, 3072
mov edx, 1664
call e_vg_p521_add_zmm_ifma
mov r8d, 5568
mov r9d, 6624
mov edx, 5568
call e_vg_p521_mul_zmm_ifma
mov r11d, 0
mov ecx, 11
25:
vmovdqu64 zmm16, ZMMWORD PTR [rdi+r11*2+18880]
vmovdqu64 zmm17, ZMMWORD PTR [rdi+r11*2+8768]
vpxorq zmm18, zmm18, zmm18
vpermq zmm30, zmm17, 0
vmovdqa64 zmm31, zmm30
vpaddq zmm30, zmm30, zmm30
vpaddq zmm30, zmm30, zmm30
vpaddq zmm30, zmm30, zmm31
vpaddq zmm18, zmm18, zmm30
vpsllq zmm30, zmm16, 1
vpsubq zmm18, zmm18, zmm30
vmovdqu64 ZMMWORD PTR [rdi+r11*2+18880], zmm18
lea r11, QWORD PTR [r11+32]
sub rcx, 1
jne 25b
mov r8d, 9440
mov r9d, 5920
mov edx, 9440
call e_vg_p521_mul_ca_zmm_ifma
mov r11d, 0
mov ecx, 11
26:
vmovdqu64 zmm16, ZMMWORD PTR [rdi+r11*2+14656]
vmovdqu64 zmm17, ZMMWORD PTR [rdi+r11*2+11136]
vmovdqu64 zmm18, ZMMWORD PTR [rdi+r11*2+8768]
vmovdqa64 zmm19, zmm17
vpermq zmm30, zmm18, 0
vpsllq zmm30, zmm30, 2
vpaddq zmm19, zmm19, zmm30
vpsubq zmm19, zmm19, zmm16
vmovdqu64 ZMMWORD PTR [rdi+r11*2+4032], zmm19
lea r11, QWORD PTR [r11+32]
sub rcx, 1
jne 26b
mov r8d, 2016
mov r9d, 2016
mov edx, 3072
call e_vg_p521_add_zmm_ifma
mov r8d, 3072
mov r9d, 3072
mov edx, 3072
call e_vg_p521_mul_ca_cb_zmm_ifma
mov r8d, 3072
mov r9d, 2016
mov edx, 5920
call e_vg_p521_mul_cb_zmm_ifma
mov r8d, 7328
mov r9d, 5568
mov edx, 7328
call e_vg_p521_add_zmm_ifma
mov r8d, 7328
mov r9d, 3072
mov edx, 7328
call e_vg_p521_mul_ca_zmm_ifma
mov r8d, 1664
mov r9d, 9440
mov edx, 3072
call e_vg_p521_sub3_zmm_ifma
mov r8d, 3072
mov r9d, 3072
mov edx, 5568
call e_vg_p521_mul_ca_cb_zmm_ifma
mov r8d, 7328
mov r9d, 5568
mov edx, 5568
call e_vg_p521_sub2_zmm_ifma
mov r8d, 7328
mov r9d, 5568
mov edx, 7328
call e_vg_p521_dsub_zmm_ifma
mov r8d, 3072
mov r9d, 7328
mov edx, 3072
call e_vg_p521_mul_ca_cb_zmm_ifma
mov r8d, 1664
mov r9d, 9440
mov edx, 1664
call e_vg_p521_add_zmm_ifma
mov r8d, 5920
mov r9d, 1664
mov edx, 5920
call e_vg_p521_mul_zmm_ifma
mov r8d, 3072
mov r9d, 5920
mov edx, 3072
call e_vg_p521_add_zmm_ifma
mov r8d, 6976
mov r9d, 6976
mov edx, 6976
call e_vg_p521_add_zmm_ifma
mov r8d, 2720
mov r9d, 6976
mov edx, 2720
call e_vg_p521_mul_zmm_ifma
mov r8d, 2368
mov r9d, 2368
mov edx, 2368
call e_vg_p521_add_zmm_ifma
mov r8d, 2720
mov r9d, 2368
mov edx, 2720
call e_vg_p521_mul_cb_zmm_ifma
mov r8d, 2016
mov r9d, 2016
mov edx, 2016
call e_vg_p521_add_zmm_ifma
mov r8d, 2720
mov r9d, 2016
mov edx, 2720
call e_vg_p521_mul_cb_zmm_ifma
vmovdqu64 ymm0, YMMWORD PTR [rdi+8768]
vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+8832]
vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+8896]
vmovdqu64 YMMWORD PTR [rdi+3392], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+8960]
vmovdqu64 YMMWORD PTR [rdi+3424], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+9024]
vmovdqu64 YMMWORD PTR [rdi+3456], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+9088]
vmovdqu64 YMMWORD PTR [rdi+3488], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+9152]
vmovdqu64 YMMWORD PTR [rdi+3520], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+9216]
vmovdqu64 YMMWORD PTR [rdi+3552], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+9280]
vmovdqu64 YMMWORD PTR [rdi+3584], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+9344]
vmovdqu64 YMMWORD PTR [rdi+3616], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+9408]
vmovdqu64 YMMWORD PTR [rdi+3648], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+7808]
vmovdqu64 YMMWORD PTR [rdi+24096], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+7872]
vmovdqu64 YMMWORD PTR [rdi+24128], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+7936]
vmovdqu64 YMMWORD PTR [rdi+24160], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+8000]
vmovdqu64 YMMWORD PTR [rdi+24192], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+8064]
vmovdqu64 YMMWORD PTR [rdi+24224], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+8128]
vmovdqu64 YMMWORD PTR [rdi+24256], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+8192]
vmovdqu64 YMMWORD PTR [rdi+24288], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+8256]
vmovdqu64 YMMWORD PTR [rdi+24320], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+8320]
vmovdqu64 YMMWORD PTR [rdi+24352], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+8384]
vmovdqu64 YMMWORD PTR [rdi+24384], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+8448]
vmovdqu64 YMMWORD PTR [rdi+24416], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+8512]
vmovdqu64 YMMWORD PTR [rdi+24448], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+8576]
vmovdqu64 YMMWORD PTR [rdi+24480], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+8640]
vmovdqu64 YMMWORD PTR [rdi+24512], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+8704]
vmovdqu64 YMMWORD PTR [rdi+24544], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11136]
vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11200]
vmovdqu64 YMMWORD PTR [rdi+3712], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11264]
vmovdqu64 YMMWORD PTR [rdi+3744], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11328]
vmovdqu64 YMMWORD PTR [rdi+3776], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11392]
vmovdqu64 YMMWORD PTR [rdi+3808], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11456]
vmovdqu64 YMMWORD PTR [rdi+3840], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11520]
vmovdqu64 YMMWORD PTR [rdi+3872], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11584]
vmovdqu64 YMMWORD PTR [rdi+3904], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11648]
vmovdqu64 YMMWORD PTR [rdi+3936], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11712]
vmovdqu64 YMMWORD PTR [rdi+3968], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11776]
vmovdqu64 YMMWORD PTR [rdi+4000], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6144]
vmovdqu64 YMMWORD PTR [rdi+4032], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6208]
vmovdqu64 YMMWORD PTR [rdi+4064], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6272]
vmovdqu64 YMMWORD PTR [rdi+4096], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6336]
vmovdqu64 YMMWORD PTR [rdi+4128], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6400]
vmovdqu64 YMMWORD PTR [rdi+4160], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6464]
vmovdqu64 YMMWORD PTR [rdi+4192], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6528]
vmovdqu64 YMMWORD PTR [rdi+4224], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6592]
vmovdqu64 YMMWORD PTR [rdi+4256], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6656]
vmovdqu64 YMMWORD PTR [rdi+4288], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6720]
vmovdqu64 YMMWORD PTR [rdi+4320], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6784]
vmovdqu64 YMMWORD PTR [rdi+4352], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5440]
vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5504]
vmovdqu64 YMMWORD PTR [rdi+4416], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5568]
vmovdqu64 YMMWORD PTR [rdi+4448], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5632]
vmovdqu64 YMMWORD PTR [rdi+4480], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5696]
vmovdqu64 YMMWORD PTR [rdi+4512], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5760]
vmovdqu64 YMMWORD PTR [rdi+4544], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5824]
vmovdqu64 YMMWORD PTR [rdi+4576], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5888]
vmovdqu64 YMMWORD PTR [rdi+4608], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5952]
vmovdqu64 YMMWORD PTR [rdi+4640], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6016]
vmovdqu64 YMMWORD PTR [rdi+4672], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6080]
vmovdqu64 YMMWORD PTR [rdi+4704], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11168]
vmovdqu64 YMMWORD PTR [rdi+6848], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11232]
vmovdqu64 YMMWORD PTR [rdi+6880], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11296]
vmovdqu64 YMMWORD PTR [rdi+6912], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11360]
vmovdqu64 YMMWORD PTR [rdi+6944], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11424]
vmovdqu64 YMMWORD PTR [rdi+6976], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11488]
vmovdqu64 YMMWORD PTR [rdi+7008], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11552]
vmovdqu64 YMMWORD PTR [rdi+7040], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11616]
vmovdqu64 YMMWORD PTR [rdi+7072], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11680]
vmovdqu64 YMMWORD PTR [rdi+7104], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11744]
vmovdqu64 YMMWORD PTR [rdi+7136], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+11808]
vmovdqu64 YMMWORD PTR [rdi+7168], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6176]
vmovdqu64 YMMWORD PTR [rdi+7200], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6240]
vmovdqu64 YMMWORD PTR [rdi+7232], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6304]
vmovdqu64 YMMWORD PTR [rdi+7264], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6368]
vmovdqu64 YMMWORD PTR [rdi+7296], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6432]
vmovdqu64 YMMWORD PTR [rdi+7328], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6496]
vmovdqu64 YMMWORD PTR [rdi+7360], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6560]
vmovdqu64 YMMWORD PTR [rdi+7392], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6624]
vmovdqu64 YMMWORD PTR [rdi+7424], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6688]
vmovdqu64 YMMWORD PTR [rdi+7456], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6752]
vmovdqu64 YMMWORD PTR [rdi+7488], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6816]
vmovdqu64 YMMWORD PTR [rdi+7520], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5472]
vmovdqu64 YMMWORD PTR [rdi+8192], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5536]
vmovdqu64 YMMWORD PTR [rdi+8224], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5600]
vmovdqu64 YMMWORD PTR [rdi+8256], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5664]
vmovdqu64 YMMWORD PTR [rdi+8288], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5728]
vmovdqu64 YMMWORD PTR [rdi+8320], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5792]
vmovdqu64 YMMWORD PTR [rdi+8352], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5856]
vmovdqu64 YMMWORD PTR [rdi+8384], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5920]
vmovdqu64 YMMWORD PTR [rdi+8416], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+5984]
vmovdqu64 YMMWORD PTR [rdi+8448], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6048]
vmovdqu64 YMMWORD PTR [rdi+8480], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+6112]
vmovdqu64 YMMWORD PTR [rdi+8512], ymm0
mov r10, rdi
add r10, 24096
mov eax, 1
kmovw k2, eax
mov eax, 2
kmovw k3, eax
mov eax, 4
kmovw k4, eax
mov eax, 8
kmovw k5, eax
lea r8, QWORD PTR [rdi+4384]
lea r9, QWORD PTR [rdi+8192]
lea rdx, QWORD PTR [rdi+8544]
call e_vg_p521_mul_ifma
lea r11, QWORD PTR [rdi]
mov ecx, 11
27:
vmovdqu64 ymm16, YMMWORD PTR [r11+8544]
vpermq ymm17, ymm16, 177
vmovdqu64 YMMWORD PTR [r11+8896], ymm17
add r11, 32
sub rcx, 1
jne 27b
lea r8, QWORD PTR [rdi+8544]
lea r9, QWORD PTR [rdi+8896]
lea rdx, QWORD PTR [rdi+8896]
call e_vg_p521_mul_ifma
lea r11, QWORD PTR [rdi]
mov ecx, 11
28:
vmovdqu64 ymm16, YMMWORD PTR [r11+8544]
vpermq ymm17, ymm16, 177
vmovdqu64 YMMWORD PTR [r11+9248], ymm17
add r11, 32
sub rcx, 1
jne 28b
lea r11, QWORD PTR [rdi]
mov ecx, 11
29:
vmovdqu64 ymm16, YMMWORD PTR [r11+8896]
vpermq ymm17, ymm16, 78
vmovdqu64 YMMWORD PTR [r11+8896], ymm17
add r11, 32
sub rcx, 1
jne 29b
lea r8, QWORD PTR [rdi+9248]
lea r9, QWORD PTR [rdi+8896]
lea rdx, QWORD PTR [rdi+9248]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+8544]
lea r9, QWORD PTR [rdi+9248]
lea rdx, QWORD PTR [rdi+8544]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+9248]
lea r9, QWORD PTR [rdi+8192]
lea rdx, QWORD PTR [rdi+8192]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+9248]
lea r9, QWORD PTR [rdi+4384]
lea rdx, QWORD PTR [rdi+9248]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+8192]
lea r9, QWORD PTR [rdi+8192]
lea rdx, QWORD PTR [rdi+4384]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+4384]
lea r9, QWORD PTR [rdi+8192]
lea rdx, QWORD PTR [rdi+8192]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+4384]
lea r9, QWORD PTR [rdi+3680]
lea rdx, QWORD PTR [rdi+4384]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+8192]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+8192]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+9248]
lea r9, QWORD PTR [rdi+9248]
lea rdx, QWORD PTR [rdi+3680]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+3680]
lea r9, QWORD PTR [rdi+9248]
lea rdx, QWORD PTR [rdi+9248]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+3680]
lea r9, QWORD PTR [rdi+6848]
lea rdx, QWORD PTR [rdi+3680]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+9248]
lea r9, QWORD PTR [rdi+7200]
lea rdx, QWORD PTR [rdi+9248]
call e_vg_p521_mul_ifma
mov eax, 3
kmovw k6, eax
mov eax, 12
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
210:
vmovdqu64 ymm16, YMMWORD PTR [r11+4384]
vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 232
vpaddq ymm18 {k6}, ymm18, ymm30
vpermq ymm30, ymm17, 132
vpaddq ymm18 {k7}, ymm18, ymm30
vmovdqu64 YMMWORD PTR [r11+4032], ymm18
add r11, 32
sub rcx, 1
jne 210b
mov eax, 3
kmovw k6, eax
mov eax, 12
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
211:
vmovdqu64 ymm16, YMMWORD PTR [r11+8192]
vmovdqu64 ymm17, YMMWORD PTR [r11+9248]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 232
vpaddq ymm18 {k6}, ymm18, ymm30
vpermq ymm30, ymm17, 132
vpaddq ymm18 {k7}, ymm18, ymm30
vmovdqu64 YMMWORD PTR [r11+6848], ymm18
add r11, 32
sub rcx, 1
jne 211b
mov eax, 3
kmovw k6, eax
mov eax, 12
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
212:
vmovdqu64 ymm16, YMMWORD PTR [r11+4384]
vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 237
vpaddq ymm18 {k6}, ymm18, ymm30
vpermq ymm30, ymm17, 212
vpaddq ymm18 {k7}, ymm18, ymm30
vmovdqu64 YMMWORD PTR [r11+4384], ymm18
add r11, 32
sub rcx, 1
jne 212b
mov eax, 3
kmovw k6, eax
mov eax, 12
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
213:
vmovdqu64 ymm16, YMMWORD PTR [r11+8192]
vmovdqu64 ymm17, YMMWORD PTR [r11+9248]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 237
vpaddq ymm18 {k6}, ymm18, ymm30
vpermq ymm30, ymm17, 212
vpaddq ymm18 {k7}, ymm18, ymm30
vmovdqu64 YMMWORD PTR [r11+8192], ymm18
add r11, 32
sub rcx, 1
jne 213b
lea r8, QWORD PTR [rdi+4032]
lea r9, QWORD PTR [rdi+4384]
lea rdx, QWORD PTR [rdi+3680]
call e_vg_p521_sub2_ifma
lea r11, QWORD PTR [rdi]
mov ecx, 11
214:
vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
vpermq ymm17, ymm16, 177
vmovdqu64 YMMWORD PTR [r11+7200], ymm17
add r11, 32
sub rcx, 1
jne 214b
lea r8, QWORD PTR [rdi+3680]
lea r9, QWORD PTR [rdi+7200]
lea rdx, QWORD PTR [rdi+7200]
call e_vg_p521_mul_ca_ifma
lea r11, QWORD PTR [rdi]
mov ecx, 11
215:
vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
vpermq ymm17, ymm16, 177
vmovdqu64 YMMWORD PTR [r11+8896], ymm17
add r11, 32
sub rcx, 1
jne 215b
lea r11, QWORD PTR [rdi]
mov ecx, 11
216:
vmovdqu64 ymm16, YMMWORD PTR [r11+7200]
vpermq ymm17, ymm16, 78
vmovdqu64 YMMWORD PTR [r11+7200], ymm17
add r11, 32
sub rcx, 1
jne 216b
lea r8, QWORD PTR [rdi+7200]
lea r9, QWORD PTR [rdi+8896]
lea rdx, QWORD PTR [rdi+7200]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+7200]
lea r9, QWORD PTR [rdi+3680]
lea rdx, QWORD PTR [rdi+3680]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+3680]
lea r9, QWORD PTR [rdi+3680]
lea rdx, QWORD PTR [rdi+8896]
call e_vg_p521_add_ifma
lea r8, QWORD PTR [rdi+8896]
lea r9, QWORD PTR [rdi+8896]
lea rdx, QWORD PTR [rdi+8896]
call e_vg_p521_mul_ca_ifma
lea r8, QWORD PTR [rdi+8896]
lea r9, QWORD PTR [rdi+3680]
lea rdx, QWORD PTR [rdi+9248]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+4032]
lea r9, QWORD PTR [rdi+4384]
lea rdx, QWORD PTR [rdi+4032]
call e_vg_p521_add_ifma
lea r8, QWORD PTR [rdi+8896]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+8896]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+6848]
lea r9, QWORD PTR [rdi+8192]
lea rdx, QWORD PTR [rdi+4032]
call e_vg_p521_sub2_ifma
lea r8, QWORD PTR [rdi+7200]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+7200]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+7200]
lea r9, QWORD PTR [rdi+7200]
lea rdx, QWORD PTR [rdi+4032]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+8896]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+4032]
call e_vg_p521_sub2_ifma
lea r8, QWORD PTR [rdi+8896]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+8896]
call e_vg_p521_dsub_ifma
lea r8, QWORD PTR [rdi+7200]
lea r9, QWORD PTR [rdi+8896]
lea rdx, QWORD PTR [rdi+7200]
call e_vg_p521_mul_cb_ifma
lea r8, QWORD PTR [rdi+6848]
lea r9, QWORD PTR [rdi+8192]
lea rdx, QWORD PTR [rdi+6848]
call e_vg_p521_add_ifma
lea r8, QWORD PTR [rdi+9248]
lea r9, QWORD PTR [rdi+6848]
lea rdx, QWORD PTR [rdi+9248]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+7200]
lea r9, QWORD PTR [rdi+9248]
lea rdx, QWORD PTR [rdi+7200]
call e_vg_p521_add_ifma
lea r11, QWORD PTR [rdi]
mov ecx, 11
217:
vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
vpermq ymm17, ymm16, 136
vmovdqu64 YMMWORD PTR [r11+4384], ymm17
add r11, 32
sub rcx, 1
jne 217b
lea r11, QWORD PTR [rdi]
mov ecx, 11
218:
vmovdqu64 ymm16, YMMWORD PTR [r11+7200]
vpermq ymm17, ymm16, 136
vmovdqu64 YMMWORD PTR [r11+6848], ymm17
add r11, 32
sub rcx, 1
jne 218b
lea r11, QWORD PTR [rdi]
mov ecx, 11
219:
vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
vpermq ymm17, ymm16, 221
vmovdqu64 YMMWORD PTR [r11+4032], ymm17
add r11, 32
sub rcx, 1
jne 219b
lea r11, QWORD PTR [rdi]
mov ecx, 11
220:
vmovdqu64 ymm16, YMMWORD PTR [r11+7200]
vpermq ymm17, ymm16, 221
vmovdqu64 YMMWORD PTR [r11+7200], ymm17
add r11, 32
sub rcx, 1
jne 220b
lea r8, QWORD PTR [rdi+4384]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+8192]
call e_vg_p521_sub3_ifma
lea r11, QWORD PTR [rdi]
mov ecx, 11
221:
vmovdqu64 ymm16, YMMWORD PTR [r11+8192]
vpermq ymm17, ymm16, 177
vmovdqu64 YMMWORD PTR [r11+8896], ymm17
add r11, 32
sub rcx, 1
jne 221b
lea r8, QWORD PTR [rdi+8192]
lea r9, QWORD PTR [rdi+8896]
lea rdx, QWORD PTR [rdi+8192]
call e_vg_p521_mul_ca_cb_ifma
lea r8, QWORD PTR [rdi+8192]
lea r9, QWORD PTR [rdi+8192]
lea rdx, QWORD PTR [rdi+9248]
call e_vg_p521_add_ifma
lea r8, QWORD PTR [rdi+9248]
lea r9, QWORD PTR [rdi+9248]
lea rdx, QWORD PTR [rdi+9248]
call e_vg_p521_mul_ca_ifma
lea r8, QWORD PTR [rdi+9248]
lea r9, QWORD PTR [rdi+8192]
lea rdx, QWORD PTR [rdi+9600]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+4384]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+4384]
call e_vg_p521_add_ifma
lea r8, QWORD PTR [rdi+4384]
lea r9, QWORD PTR [rdi+9248]
lea rdx, QWORD PTR [rdi+4384]
call e_vg_p521_mul_ca_ifma
lea r8, QWORD PTR [rdi+6848]
lea r9, QWORD PTR [rdi+7200]
lea rdx, QWORD PTR [rdi+4032]
call e_vg_p521_sub3_ifma
lea r8, QWORD PTR [rdi+4032]
lea r9, QWORD PTR [rdi+8896]
lea rdx, QWORD PTR [rdi+4032]
call e_vg_p521_mul_ca_cb_ifma
lea r8, QWORD PTR [rdi+4032]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+8896]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+4384]
lea r9, QWORD PTR [rdi+8896]
lea rdx, QWORD PTR [rdi+8896]
call e_vg_p521_sub2_ifma
lea r8, QWORD PTR [rdi+4384]
lea r9, QWORD PTR [rdi+8896]
lea rdx, QWORD PTR [rdi+4384]
call e_vg_p521_dsub_ifma
lea r8, QWORD PTR [rdi+4032]
lea r9, QWORD PTR [rdi+4384]
lea rdx, QWORD PTR [rdi+4032]
call e_vg_p521_mul_cb_ifma
lea r8, QWORD PTR [rdi+6848]
lea r9, QWORD PTR [rdi+7200]
lea rdx, QWORD PTR [rdi+6848]
call e_vg_p521_add_ifma
lea r8, QWORD PTR [rdi+6848]
lea r9, QWORD PTR [rdi+9600]
lea rdx, QWORD PTR [rdi+6848]
call e_vg_p521_mul_ca_ifma
lea r8, QWORD PTR [rdi+4032]
lea r9, QWORD PTR [rdi+6848]
lea rdx, QWORD PTR [rdi+4032]
call e_vg_p521_add_ifma
lea r8, QWORD PTR [rdi+3680]
lea r9, QWORD PTR [rdi+3680]
lea rdx, QWORD PTR [rdi+3680]
call e_vg_p521_add_ifma
lea r8, QWORD PTR [rdi+8544]
lea r9, QWORD PTR [rdi+3680]
lea rdx, QWORD PTR [rdi+8544]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+8192]
lea r9, QWORD PTR [rdi+8192]
lea rdx, QWORD PTR [rdi+8192]
call e_vg_p521_add_ifma
lea r8, QWORD PTR [rdi+8544]
lea r9, QWORD PTR [rdi+8192]
lea rdx, QWORD PTR [rdi+8544]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+8544]
lea r9, QWORD PTR [rdi+8544]
lea rdx, QWORD PTR [rdi+3680]
call e_vg_p521_mul_ifma
lea r11, QWORD PTR [rdi]
mov ecx, 11
222:
vmovdqu64 ymm16, YMMWORD PTR [r11+8896]
vpermq ymm17, ymm16, 177
vmovdqu64 YMMWORD PTR [r11+4384], ymm17
add r11, 32
sub rcx, 1
jne 222b
lea r11, QWORD PTR [rdi]
mov ecx, 11
223:
vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
vpermq ymm17, ymm16, 177
vmovdqu64 YMMWORD PTR [r11+6848], ymm17
add r11, 32
sub rcx, 1
jne 223b
lea r8, QWORD PTR [rdi+3680]
lea r9, QWORD PTR [rdi+4384]
lea rdx, QWORD PTR [rdi+7200]
call e_vg_p521_sub2_ifma
lea r8, QWORD PTR [rdi+3680]
lea r9, QWORD PTR [rdi+4384]
lea rdx, QWORD PTR [rdi+3680]
call e_vg_p521_add_ifma
lea r8, QWORD PTR [rdi+7200]
lea r9, QWORD PTR [rdi+3680]
lea rdx, QWORD PTR [rdi+7200]
call e_vg_p521_mul_ca_cb_ifma
lea r11, QWORD PTR [rdi]
mov ecx, 11
224:
vmovdqu64 ymm16, YMMWORD PTR [r11+7200]
vpxorq ymm17, ymm17, ymm17
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm17, ymm17, ymm30
vmovdqu64 YMMWORD PTR [r11+3680], ymm17
add r11, 32
sub rcx, 1
jne 224b
lea r8, QWORD PTR [rdi+3680]
lea r9, QWORD PTR [rdi+3680]
lea rdx, QWORD PTR [rdi+3680]
call e_vg_p521_mul_ca_ifma
lea r8, QWORD PTR [rdi+6848]
lea r9, QWORD PTR [rdi+6848]
lea rdx, QWORD PTR [rdi+8192]
call e_vg_p521_mul_ca_ifma
lea r8, QWORD PTR [rdi+8192]
lea r9, QWORD PTR [rdi+4384]
lea rdx, QWORD PTR [rdi+4384]
call e_vg_p521_mul_ifma
lea r11, QWORD PTR [rdi]
mov ecx, 11
225:
vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
vmovdqu64 ymm17, YMMWORD PTR [r11+4384]
vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
vmovdqa64 ymm19, ymm16
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpsllq ymm30, ymm17, 1
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+9248], ymm19
add r11, 32
sub rcx, 1
jne 225b
lea r8, QWORD PTR [rdi+8192]
lea r9, QWORD PTR [rdi+8192]
lea rdx, QWORD PTR [rdi+8192]
call e_vg_p521_mul_ifma
lea r11, QWORD PTR [rdi]
mov ecx, 11
226:
vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
vmovdqu64 ymm17, YMMWORD PTR [r11+4384]
vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
vmovdqa64 ymm19, ymm16
vpermq ymm30, ymm18, 0
vpsllq ymm30, ymm30, 2
vpaddq ymm19, ymm19, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+3680], ymm19
add r11, 32
sub rcx, 1
jne 226b
lea r11, QWORD PTR [rdi]
mov ecx, 11
227:
vmovdqu64 ymm16, YMMWORD PTR [r11+7200]
vpxorq ymm17, ymm17, ymm17
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm17, ymm17, ymm30
vmovdqu64 YMMWORD PTR [r11+7200], ymm17
add r11, 32
sub rcx, 1
jne 227b
lea r8, QWORD PTR [rdi+3680]
lea r9, QWORD PTR [rdi+7200]
lea rdx, QWORD PTR [rdi+3680]
call e_vg_p521_mul_ca_ifma
lea r11, QWORD PTR [rdi]
mov ecx, 11
228:
vmovdqu64 ymm16, YMMWORD PTR [r11+8192]
vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm18, 0
vpsllq ymm30, ymm30, 2
vpaddq ymm19, ymm19, ymm30
vpsllq ymm30, ymm17, 1
vpsubq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqu64 YMMWORD PTR [r11+8192], ymm19
add r11, 32
sub rcx, 1
jne 228b
lea r8, QWORD PTR [rdi+8544]
lea r9, QWORD PTR [rdi+6848]
lea rdx, QWORD PTR [rdi+8544]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+6848]
lea r9, QWORD PTR [rdi+6848]
lea rdx, QWORD PTR [rdi+3680]
call e_vg_p521_mul_ca_ifma
lea r8, QWORD PTR [rdi+3680]
lea r9, QWORD PTR [rdi+6848]
lea rdx, QWORD PTR [rdi+6848]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+3680]
lea r9, QWORD PTR [rdi+8896]
lea rdx, QWORD PTR [rdi+3680]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+6848]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+6848]
call e_vg_p521_mul_ifma
lea r11, QWORD PTR [rdi]
mov ecx, 11
229:
vmovdqu64 ymm16, YMMWORD PTR [r11+9248]
vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
vmovdqa64 ymm19, ymm17
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqu64 YMMWORD PTR [r11+4032], ymm19
add r11, 32
sub rcx, 1
jne 229b
lea r8, QWORD PTR [rdi+4032]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+4384]
call e_vg_p521_add_ifma
lea r8, QWORD PTR [rdi+4384]
lea r9, QWORD PTR [rdi+4384]
lea rdx, QWORD PTR [rdi+4384]
call e_vg_p521_mul_ca_cb_ifma
lea r8, QWORD PTR [rdi+4384]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+7200]
call e_vg_p521_mul_cb_ifma
lea r8, QWORD PTR [rdi+9248]
lea r9, QWORD PTR [rdi+3680]
lea rdx, QWORD PTR [rdi+9248]
call e_vg_p521_add_ifma
lea r8, QWORD PTR [rdi+9248]
lea r9, QWORD PTR [rdi+4384]
lea rdx, QWORD PTR [rdi+9248]
call e_vg_p521_mul_ca_ifma
lea r11, QWORD PTR [rdi]
mov ecx, 11
230:
vmovdqu64 ymm16, YMMWORD PTR [r11+8192]
vmovdqu64 ymm17, YMMWORD PTR [r11+6848]
vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
vmovdqa64 ymm19, ymm17
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqu64 YMMWORD PTR [r11+3680], ymm19
add r11, 32
sub rcx, 1
jne 230b
lea r8, QWORD PTR [rdi+3680]
lea r9, QWORD PTR [rdi+3680]
lea rdx, QWORD PTR [rdi+4384]
call e_vg_p521_mul_ca_cb_ifma
lea r8, QWORD PTR [rdi+9248]
lea r9, QWORD PTR [rdi+4384]
lea rdx, QWORD PTR [rdi+4384]
call e_vg_p521_sub2_ifma
lea r8, QWORD PTR [rdi+9248]
lea r9, QWORD PTR [rdi+4384]
lea rdx, QWORD PTR [rdi+9248]
call e_vg_p521_dsub_ifma
lea r8, QWORD PTR [rdi+3680]
lea r9, QWORD PTR [rdi+9248]
lea rdx, QWORD PTR [rdi+3680]
call e_vg_p521_mul_ca_cb_ifma
lea r8, QWORD PTR [rdi+8192]
lea r9, QWORD PTR [rdi+6848]
lea rdx, QWORD PTR [rdi+8192]
call e_vg_p521_add_ifma
lea r8, QWORD PTR [rdi+8192]
lea r9, QWORD PTR [rdi+7200]
lea rdx, QWORD PTR [rdi+8192]
call e_vg_p521_mul_ca_ifma
lea r8, QWORD PTR [rdi+3680]
lea r9, QWORD PTR [rdi+8192]
lea rdx, QWORD PTR [rdi+3680]
call e_vg_p521_add_ifma
lea r8, QWORD PTR [rdi+4032]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+4032]
call e_vg_p521_add_ifma
lea r8, QWORD PTR [rdi+8544]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+8544]
call e_vg_p521_mul_cb_ifma
lea r8, QWORD PTR [rdi+8544]
lea r9, QWORD PTR [rdi+8544]
lea rdx, QWORD PTR [rdi+4032]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+4032]
lea r9, QWORD PTR [rdi+8544]
lea rdx, QWORD PTR [rdi+4032]
call e_vg_p521_mul_ifma
lea r8, QWORD PTR [rdi+8544]
lea r9, QWORD PTR [rdi+4384]
lea rdx, QWORD PTR [rdi+8544]
call e_vg_p521_mul_ifma
lea r11, QWORD PTR [rdi]
mov ecx, 11
231:
vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
vmovdqu64 ymm17, YMMWORD PTR [r11+8544]
vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
vpxorq ymm19, ymm19, ymm19
vpsllq ymm30, ymm17, 1
vpaddq ymm19 {k2}, ymm19, ymm30
vpermq ymm30, ymm18, 224
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {k3}, ymm19, ymm30
vpermq ymm30, ymm16, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {k4}, ymm19, ymm30
vpsubq ymm19 {k3}, ymm19, QWORD PTR [r11+3680]{1to4}
vmovdqu64 YMMWORD PTR [r11+3680], ymm19
add r11, 32
sub rcx, 1
jne 231b
lea r8, QWORD PTR [rdi+3680]
call e_vg_p521_carry_r_ifma
mov r10, rdi
add r10, 2560
call e_vg_p521_words_ifma
add rdi, 1072
mov rsi, QWORD PTR [rdi]
mov r8, QWORD PTR [rdi+8]
mov r9, QWORD PTR [rdi+16]
mov r10, QWORD PTR [rdi+24]
mov r11, QWORD PTR [rdi+32]
mov r12, QWORD PTR [rdi+40]
mov r13, QWORD PTR [rdi+48]
mov r14, QWORD PTR [rdi+56]
mov r15, QWORD PTR [rdi+64]
add rdi, 920
xor eax, eax
cmp rax, -1
adc rsi, QWORD PTR [rdi]
adc r8, QWORD PTR [rdi+8]
adc r9, QWORD PTR [rdi+16]
adc r10, QWORD PTR [rdi+24]
adc r11, QWORD PTR [rdi+32]
adc r12, QWORD PTR [rdi+40]
adc r13, QWORD PTR [rdi+48]
adc r14, QWORD PTR [rdi+56]
adc r15, QWORD PTR [rdi+64]
add rdi, -920
mov rax, r15
shr rax, 9
xor rax, 1
sub rsi, rax
sbb r8, 0
sbb r9, 0
sbb r10, 0
sbb r11, 0
sbb r12, 0
sbb r13, 0
sbb r14, 0
sbb r15, 0
and r15, 511
mov QWORD PTR [rdi], rsi
mov QWORD PTR [rdi+8], r8
mov QWORD PTR [rdi+16], r9
mov QWORD PTR [rdi+24], r10
mov QWORD PTR [rdi+32], r11
mov QWORD PTR [rdi+40], r12
mov QWORD PTR [rdi+48], r13
mov QWORD PTR [rdi+56], r14
mov QWORD PTR [rdi+64], r15
sub rdi, 1072
add rdi, 1144
mov rsi, QWORD PTR [rdi]
mov r8, QWORD PTR [rdi+8]
mov r9, QWORD PTR [rdi+16]
mov r10, QWORD PTR [rdi+24]
mov r11, QWORD PTR [rdi+32]
mov r12, QWORD PTR [rdi+40]
mov r13, QWORD PTR [rdi+48]
mov r14, QWORD PTR [rdi+56]
mov r15, QWORD PTR [rdi+64]
add rdi, 920
xor eax, eax
cmp rax, -1
adc rsi, QWORD PTR [rdi]
adc r8, QWORD PTR [rdi+8]
adc r9, QWORD PTR [rdi+16]
adc r10, QWORD PTR [rdi+24]
adc r11, QWORD PTR [rdi+32]
adc r12, QWORD PTR [rdi+40]
adc r13, QWORD PTR [rdi+48]
adc r14, QWORD PTR [rdi+56]
adc r15, QWORD PTR [rdi+64]
add rdi, -920
mov rax, r15
shr rax, 9
xor rax, 1
sub rsi, rax
sbb r8, 0
sbb r9, 0
sbb r10, 0
sbb r11, 0
sbb r12, 0
sbb r13, 0
sbb r14, 0
sbb r15, 0
and r15, 511
mov QWORD PTR [rdi], rsi
mov QWORD PTR [rdi+8], r8
mov QWORD PTR [rdi+16], r9
mov QWORD PTR [rdi+24], r10
mov QWORD PTR [rdi+32], r11
mov QWORD PTR [rdi+40], r12
mov QWORD PTR [rdi+48], r13
mov QWORD PTR [rdi+56], r14
mov QWORD PTR [rdi+64], r15
sub rdi, 1144
add rdi, 1216
mov rsi, QWORD PTR [rdi]
mov r8, QWORD PTR [rdi+8]
mov r9, QWORD PTR [rdi+16]
mov r10, QWORD PTR [rdi+24]
mov r11, QWORD PTR [rdi+32]
mov r12, QWORD PTR [rdi+40]
mov r13, QWORD PTR [rdi+48]
mov r14, QWORD PTR [rdi+56]
mov r15, QWORD PTR [rdi+64]
add rdi, 72
xor eax, eax
cmp rax, -1
adc rsi, QWORD PTR [rdi]
adc r8, QWORD PTR [rdi+8]
adc r9, QWORD PTR [rdi+16]
adc r10, QWORD PTR [rdi+24]
adc r11, QWORD PTR [rdi+32]
adc r12, QWORD PTR [rdi+40]
adc r13, QWORD PTR [rdi+48]
adc r14, QWORD PTR [rdi+56]
adc r15, QWORD PTR [rdi+64]
add rdi, -72
mov rax, r15
shr rax, 9
xor rax, 1
sub rsi, rax
sbb r8, 0
sbb r9, 0
sbb r10, 0
sbb r11, 0
sbb r12, 0
sbb r13, 0
sbb r14, 0
sbb r15, 0
and r15, 511
mov QWORD PTR [rdi], rsi
mov QWORD PTR [rdi+8], r8
mov QWORD PTR [rdi+16], r9
mov QWORD PTR [rdi+24], r10
mov QWORD PTR [rdi+32], r11
mov QWORD PTR [rdi+40], r12
mov QWORD PTR [rdi+48], r13
mov QWORD PTR [rdi+56], r14
mov QWORD PTR [rdi+64], r15
sub rdi, 1216
mov esi, 1072
mov edx, 1072
mov ecx, 2224
call e_vg_p521_mul_mod_p_adx
mov esi, 1144
mov edx, 1144
mov ecx, 2224
call e_vg_p521_mul_mod_p_adx
mov esi, 1216
mov edx, 1216
mov ecx, 2224
call e_vg_p521_mul_mod_p_adx
mov rbx, QWORD PTR [rdi+2152]
mov r12, QWORD PTR [rdi+2168]
mov r13, QWORD PTR [rdi+2176]
mov r14, QWORD PTR [rdi+2184]
mov r15, QWORD PTR [rdi+2192]
ret
.globl e_vg_p521_leaf8_ifma
.p2align 6
e_vg_p521_leaf8_ifma:
call e_vg_p521_hcomb_point_ifma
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
call e_vg_p521_hcomb_point_ifma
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
call e_vg_p521_hcomb_point_ifma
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
call e_vg_p521_hcomb_point_ifma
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
call e_vg_p521_hcomb_point_ifma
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
call e_vg_p521_hcomb_point_ifma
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
call e_vg_p521_hcomb_point_ifma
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
call e_vg_p521_hcomb_point_ifma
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
.globl e_vg_p521_hcomb_point_ifma
.p2align 6
e_vg_p521_hcomb_point_ifma:
mov rax, rbx
sub rax, 44
sbb rcx, rcx
mov rdx, rcx
add rdx, 1
and rcx, 44
add rax, rcx
mov rcx, rax
shl rcx, 1
add rcx, rax
shl rcx, 2
add rcx, rdx
mov rdx, rcx
shr rdx, 3
add rdx, rdi
mov rax, QWORD PTR [rdx+3024]
and rcx, 7
shr rax, cl
and rax, 1365
mov rdx, rax
shr rdx, 1
or rax, rdx
and rax, 819
mov rdx, rax
shr rdx, 2
or rax, rdx
and rax, 3855
mov rdx, rax
shr rdx, 4
or rax, rdx
and rax, 255
mov rdx, rax
shr rdx, 5
sub rdx, 1
mov r9, rdx
and rdx, 31
and rax, 31
xor rax, rdx
add rax, 1
mov r8, rax
sub r8, 1
sbb r12, r12
mov rax, rbx
sub rax, 44
sbb rcx, rcx
and rcx, 44
add rax, rcx
mov ecx, 4608
mul rcx
lea rdx, [rip+VG_P521_HCOMB6]
add rdx, rax
mov rax, r8
shl rax, 63
shr rax, 63
xor ecx, ecx
sub rcx, rax
vmovq xmm10, rcx
vpbroadcastq zmm10, xmm10
mov rax, r8
shl rax, 62
shr rax, 63
xor ecx, ecx
sub rcx, rax
vmovq xmm11, rcx
vpbroadcastq zmm11, xmm11
mov rax, r8
shl rax, 61
shr rax, 63
xor ecx, ecx
sub rcx, rax
vmovq xmm12, rcx
vpbroadcastq zmm12, xmm12
mov rax, r8
shl rax, 60
shr rax, 63
xor ecx, ecx
sub rcx, rax
vmovq xmm13, rcx
vpbroadcastq zmm13, xmm13
mov rax, r8
shl rax, 59
shr rax, 63
xor ecx, ecx
sub rcx, rax
vmovq xmm14, rcx
vpbroadcastq zmm14, xmm14
mov r11, rdi
add r11, 7232
mov ecx, 9
20:
vmovdqu32 zmm0, ZMMWORD PTR [rdx]
vmovdqu32 zmm1, ZMMWORD PTR [rdx+576]
vpternlogd zmm0, zmm1, zmm12, 216
vmovdqu32 zmm1, ZMMWORD PTR [rdx+1152]
vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
vpternlogd zmm1, zmm2, zmm12, 216
vpternlogd zmm0, zmm1, zmm13, 216
vmovdqu32 zmm1, ZMMWORD PTR [rdx+2304]
vmovdqu32 zmm2, ZMMWORD PTR [rdx+2880]
vpternlogd zmm1, zmm2, zmm12, 216
vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
vpternlogd zmm2, zmm3, zmm12, 216
vpternlogd zmm1, zmm2, zmm13, 216
vpternlogd zmm0, zmm1, zmm14, 216
vmovdqu32 ZMMWORD PTR [r11], zmm0
add rdx, 64
add r11, 64
sub rcx, 1
jne 20b
mov rdx, rdi
add rdx, 7232
vmovdqu32 zmm0, ZMMWORD PTR [rdx]
vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
vpternlogd zmm0, zmm1, zmm10, 216
vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
vpternlogd zmm1, zmm2, zmm10, 216
vpternlogd zmm0, zmm1, zmm11, 216
vmovdqu32 ZMMWORD PTR [rdi+2880], zmm0
vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
vpternlogd zmm0, zmm1, zmm10, 216
vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
vpternlogd zmm1, zmm2, zmm10, 216
vpternlogd zmm0, zmm1, zmm11, 216
vmovdqu32 ZMMWORD PTR [rdi+2944], zmm0
vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
vpternlogd zmm0, zmm1, zmm10, 216
vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
vpternlogd zmm1, zmm2, zmm10, 216
vpternlogd zmm0, zmm1, zmm11, 216
vmovdqu32 ZMMWORD PTR [rdi+2960], zmm0
vzeroupper
mov rdx, rdi
add rdx, 2880
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm26, YMMWORD PTR [r10+176]
vmovdqu64 ymm27, YMMWORD PTR [r10+64]
vmovdqu64 ymm28, YMMWORD PTR [r10+96]
vpandq ymm27, ymm27, ymm26
vpandq ymm28, ymm28, ymm26
vpbroadcastq ymm0, QWORD PTR [rdx+6]
vpbroadcastq ymm17, QWORD PTR [rdx+78]
vpternlogq ymm0, ymm17, ymm29, 216
vpsrlq ymm0, ymm0, 7
vpandq ymm0, ymm0, ymm28
vpbroadcastq ymm1, QWORD PTR [rdx+12]
vpbroadcastq ymm17, QWORD PTR [rdx+84]
vpternlogq ymm1, ymm17, ymm29, 216
vpsrlq ymm1, ymm1, 7
vpandq ymm1, ymm1, ymm27
vpbroadcastq ymm2, QWORD PTR [rdx+18]
vpbroadcastq ymm17, QWORD PTR [rdx+90]
vpternlogq ymm2, ymm17, ymm29, 216
vpsrlq ymm2, ymm2, 6
vpandq ymm2, ymm2, ymm28
vpbroadcastq ymm3, QWORD PTR [rdx+24]
vpbroadcastq ymm17, QWORD PTR [rdx+96]
vpternlogq ymm3, ymm17, ymm29, 216
vpsrlq ymm3, ymm3, 6
vpandq ymm3, ymm3, ymm27
vpbroadcastq ymm4, QWORD PTR [rdx+30]
vpbroadcastq ymm17, QWORD PTR [rdx+102]
vpternlogq ymm4, ymm17, ymm29, 216
vpsrlq ymm4, ymm4, 5
vpandq ymm4, ymm4, ymm27
vpbroadcastq ymm5, QWORD PTR [rdx+36]
vpbroadcastq ymm17, QWORD PTR [rdx+108]
vpternlogq ymm5, ymm17, ymm29, 216
vpsrlq ymm5, ymm5, 4
vpandq ymm5, ymm5, ymm28
vpbroadcastq ymm6, QWORD PTR [rdx+42]
vpbroadcastq ymm17, QWORD PTR [rdx+114]
vpternlogq ymm6, ymm17, ymm29, 216
vpsrlq ymm6, ymm6, 4
vpandq ymm6, ymm6, ymm27
vpbroadcastq ymm7, QWORD PTR [rdx+48]
vpbroadcastq ymm17, QWORD PTR [rdx+120]
vpternlogq ymm7, ymm17, ymm29, 216
vpsrlq ymm7, ymm7, 3
vpandq ymm7, ymm7, ymm27
vpbroadcastq ymm8, QWORD PTR [rdx+54]
vpbroadcastq ymm17, QWORD PTR [rdx+126]
vpternlogq ymm8, ymm17, ymm29, 216
vpsrlq ymm8, ymm8, 2
vpandq ymm8, ymm8, ymm28
vpbroadcastq ymm9, QWORD PTR [rdx+60]
vpbroadcastq ymm17, QWORD PTR [rdx+132]
vpternlogq ymm9, ymm17, ymm29, 216
vpsrlq ymm9, ymm9, 2
vpbroadcastq ymm18, QWORD PTR [rdx]
vpbroadcastq ymm17, QWORD PTR [rdx+72]
vpternlogq ymm18, ymm17, ymm29, 216
vpsllq ymm18, ymm18, 39
vpaddq ymm9, ymm9, ymm18
vpandq ymm9, ymm9, ymm27
vpbroadcastq ymm10, QWORD PTR [rdx+1]
vpbroadcastq ymm17, QWORD PTR [rdx+73]
vpternlogq ymm10, ymm17, ymm29, 216
vpsrlq ymm10, ymm10, 0
vpandq ymm10, ymm10, ymm27
vmovq xmm30, r9
vpermq ymm30, ymm30, 81
vpxorq ymm0, ymm0, ymm30
vpsubq ymm0, ymm0, ymm30
vpxorq ymm1, ymm1, ymm30
vpsubq ymm1, ymm1, ymm30
vpxorq ymm2, ymm2, ymm30
vpsubq ymm2, ymm2, ymm30
vpxorq ymm3, ymm3, ymm30
vpsubq ymm3, ymm3, ymm30
vpxorq ymm4, ymm4, ymm30
vpsubq ymm4, ymm4, ymm30
vpxorq ymm5, ymm5, ymm30
vpsubq ymm5, ymm5, ymm30
vpxorq ymm6, ymm6, ymm30
vpsubq ymm6, ymm6, ymm30
vpxorq ymm7, ymm7, ymm30
vpsubq ymm7, ymm7, ymm30
vpxorq ymm8, ymm8, ymm30
vpsubq ymm8, ymm8, ymm30
vpxorq ymm9, ymm9, ymm30
vpsubq ymm9, ymm9, ymm30
vpxorq ymm10, ymm10, ymm30
vpsubq ymm10, ymm10, ymm30
ret
.globl e_vg_p521_sub2_zmm_ifma
.p2align 6
e_vg_p521_sub2_zmm_ifma:
vmovdqu64 zmm0, ZMMWORD PTR [rdi+r8*2]
vmovdqu64 zmm1, ZMMWORD PTR [rdi+r8*2+64]
vmovdqu64 zmm2, ZMMWORD PTR [rdi+r8*2+128]
vmovdqu64 zmm3, ZMMWORD PTR [rdi+r8*2+192]
vmovdqu64 zmm4, ZMMWORD PTR [rdi+r8*2+256]
vmovdqu64 zmm5, ZMMWORD PTR [rdi+r8*2+320]
vmovdqu64 zmm6, ZMMWORD PTR [rdi+r8*2+384]
vmovdqu64 zmm7, ZMMWORD PTR [rdi+r8*2+448]
vmovdqu64 zmm8, ZMMWORD PTR [rdi+r8*2+512]
vmovdqu64 zmm9, ZMMWORD PTR [rdi+r8*2+576]
vmovdqu64 zmm10, ZMMWORD PTR [rdi+r8*2+640]
vmovdqu64 zmm11, ZMMWORD PTR [rdi+r9*2]
vmovdqu64 zmm12, ZMMWORD PTR [rdi+r9*2+64]
vmovdqu64 zmm13, ZMMWORD PTR [rdi+r9*2+128]
vmovdqu64 zmm14, ZMMWORD PTR [rdi+r9*2+192]
vmovdqu64 zmm15, ZMMWORD PTR [rdi+r9*2+256]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+r9*2+320]
vmovdqu64 zmm17, ZMMWORD PTR [rdi+r9*2+384]
vmovdqu64 zmm18, ZMMWORD PTR [rdi+r9*2+448]
vmovdqu64 zmm19, ZMMWORD PTR [rdi+r9*2+512]
vmovdqu64 zmm20, ZMMWORD PTR [rdi+r9*2+576]
vmovdqu64 zmm21, ZMMWORD PTR [rdi+r9*2+640]
vpsubq zmm11, zmm11, zmm0
vmovdqu64 zmm22, ZMMWORD PTR [rdi+8768]
vpermq zmm22, zmm22, 0
vpsllq zmm22, zmm22, 1
vpaddq zmm11, zmm11, zmm22
vpsubq zmm12, zmm12, zmm1
vmovdqu64 zmm22, ZMMWORD PTR [rdi+8832]
vpermq zmm22, zmm22, 0
vpsllq zmm22, zmm22, 1
vpaddq zmm12, zmm12, zmm22
vpsubq zmm13, zmm13, zmm2
vmovdqu64 zmm22, ZMMWORD PTR [rdi+8896]
vpermq zmm22, zmm22, 0
vpsllq zmm22, zmm22, 1
vpaddq zmm13, zmm13, zmm22
vpsubq zmm14, zmm14, zmm3
vmovdqu64 zmm22, ZMMWORD PTR [rdi+8960]
vpermq zmm22, zmm22, 0
vpsllq zmm22, zmm22, 1
vpaddq zmm14, zmm14, zmm22
vpsubq zmm15, zmm15, zmm4
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9024]
vpermq zmm22, zmm22, 0
vpsllq zmm22, zmm22, 1
vpaddq zmm15, zmm15, zmm22
vpsubq zmm16, zmm16, zmm5
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9088]
vpermq zmm22, zmm22, 0
vpsllq zmm22, zmm22, 1
vpaddq zmm16, zmm16, zmm22
vpsubq zmm17, zmm17, zmm6
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9152]
vpermq zmm22, zmm22, 0
vpsllq zmm22, zmm22, 1
vpaddq zmm17, zmm17, zmm22
vpsubq zmm18, zmm18, zmm7
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9216]
vpermq zmm22, zmm22, 0
vpsllq zmm22, zmm22, 1
vpaddq zmm18, zmm18, zmm22
vpsubq zmm19, zmm19, zmm8
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9280]
vpermq zmm22, zmm22, 0
vpsllq zmm22, zmm22, 1
vpaddq zmm19, zmm19, zmm22
vpsubq zmm20, zmm20, zmm9
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9344]
vpermq zmm22, zmm22, 0
vpsllq zmm22, zmm22, 1
vpaddq zmm20, zmm20, zmm22
vpsubq zmm21, zmm21, zmm10
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9408]
vpermq zmm22, zmm22, 0
vpsllq zmm22, zmm22, 1
vpaddq zmm21, zmm21, zmm22
vmovdqu64 ZMMWORD PTR [rdi+rdx*2], zmm11
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+64], zmm12
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+128], zmm13
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+192], zmm14
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+256], zmm15
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+320], zmm16
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+384], zmm17
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+448], zmm18
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+512], zmm19
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+576], zmm20
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+640], zmm21
ret
.globl e_vg_p521_mul_ca_zmm_ifma
.p2align 6
e_vg_p521_mul_ca_zmm_ifma:
vmovdqu64 zmm0, ZMMWORD PTR [rdi+r8*2]
vmovdqu64 zmm1, ZMMWORD PTR [rdi+r8*2+64]
vmovdqu64 zmm2, ZMMWORD PTR [rdi+r8*2+128]
vmovdqu64 zmm3, ZMMWORD PTR [rdi+r8*2+192]
vmovdqu64 zmm4, ZMMWORD PTR [rdi+r8*2+256]
vmovdqu64 zmm5, ZMMWORD PTR [rdi+r8*2+320]
vmovdqu64 zmm6, ZMMWORD PTR [rdi+r8*2+384]
vmovdqu64 zmm7, ZMMWORD PTR [rdi+r8*2+448]
vmovdqu64 zmm8, ZMMWORD PTR [rdi+r8*2+512]
vmovdqu64 zmm9, ZMMWORD PTR [rdi+r8*2+576]
vmovdqu64 zmm10, ZMMWORD PTR [rdi+r8*2+640]
vmovdqu64 zmm11, ZMMWORD PTR [rdi+r9*2]
vmovdqu64 zmm12, ZMMWORD PTR [rdi+r9*2+64]
vmovdqu64 zmm13, ZMMWORD PTR [rdi+r9*2+128]
vmovdqu64 zmm14, ZMMWORD PTR [rdi+r9*2+192]
vmovdqu64 zmm15, ZMMWORD PTR [rdi+r9*2+256]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+r9*2+320]
vmovdqu64 zmm17, ZMMWORD PTR [rdi+r9*2+384]
vmovdqu64 zmm18, ZMMWORD PTR [rdi+r9*2+448]
vmovdqu64 zmm19, ZMMWORD PTR [rdi+r9*2+512]
vmovdqu64 zmm20, ZMMWORD PTR [rdi+r9*2+576]
vmovdqu64 zmm21, ZMMWORD PTR [rdi+r9*2+640]
vmovdqu64 zmm28, ZMMWORD PTR [rdi+r10*2+896]
vmovdqu64 zmm29, ZMMWORD PTR [rdi+r10*2+320]
vpsrlq zmm30, zmm0, 48
vpandq zmm0, zmm0, zmm28
vpsrlq zmm31, zmm1, 47
vpandq zmm1, zmm1, zmm29
vpaddq zmm1, zmm1, zmm30
vpsrlq zmm30, zmm2, 48
vpandq zmm2, zmm2, zmm28
vpaddq zmm2, zmm2, zmm31
vpsrlq zmm31, zmm3, 47
vpandq zmm3, zmm3, zmm29
vpaddq zmm3, zmm3, zmm30
vpsrlq zmm30, zmm4, 47
vpandq zmm4, zmm4, zmm29
vpaddq zmm4, zmm4, zmm31
vpsrlq zmm31, zmm5, 48
vpandq zmm5, zmm5, zmm28
vpaddq zmm5, zmm5, zmm30
vpsrlq zmm30, zmm6, 47
vpandq zmm6, zmm6, zmm29
vpaddq zmm6, zmm6, zmm31
vpsrlq zmm31, zmm7, 47
vpandq zmm7, zmm7, zmm29
vpaddq zmm7, zmm7, zmm30
vpsrlq zmm30, zmm8, 48
vpandq zmm8, zmm8, zmm28
vpaddq zmm8, zmm8, zmm31
vpsrlq zmm31, zmm9, 47
vpandq zmm9, zmm9, zmm29
vpaddq zmm9, zmm9, zmm30
vpsrlq zmm30, zmm10, 47
vpandq zmm10, zmm10, zmm29
vpaddq zmm10, zmm10, zmm31
vpaddq zmm0, zmm0, zmm30
call e_vg_p521_mulk_zmm_ifma
vmovdqu64 ZMMWORD PTR [rdi+rdx*2], zmm0
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+64], zmm1
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+128], zmm2
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+192], zmm3
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+256], zmm4
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+320], zmm5
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+384], zmm6
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+448], zmm7
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+512], zmm8
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+576], zmm9
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+640], zmm10
ret
.globl e_vg_p521_mulk_zmm_ifma
.p2align 6
e_vg_p521_mulk_zmm_ifma:
vmovdqu64 zmm31, ZMMWORD PTR [rdi+r10*2]
vpaddq zmm31, zmm11, zmm31
vmovdqu64 zmm30, ZMMWORD PTR [rdi+r10*2+64]
vpaddq zmm30, zmm19, zmm30
vmovdqu64 zmm29, ZMMWORD PTR [rdi+r10*2+128]
vpaddq zmm29, zmm16, zmm29
vmovdqu64 zmm28, ZMMWORD PTR [rdi+r10*2+192]
vpaddq zmm28, zmm13, zmm28
vmovdqu64 zmm27, ZMMWORD PTR [rdi+r10*2+256]
vpaddq zmm27, zmm21, zmm27
vmovdqu64 zmm26, ZMMWORD PTR [rdi+r10*2+320]
vpaddq zmm26, zmm18, zmm26
vmovdqu64 zmm25, ZMMWORD PTR [rdi+r10*2+256]
vpaddq zmm25, zmm15, zmm25
vmovdqu64 zmm24, ZMMWORD PTR [rdi+r10*2+384]
vpaddq zmm24, zmm12, zmm24
vmovdqu64 zmm23, ZMMWORD PTR [rdi+r10*2+448]
vpaddq zmm23, zmm20, zmm23
vmovdqu64 zmm22, ZMMWORD PTR [rdi+r10*2+512]
vpaddq zmm22, zmm17, zmm22
vmovdqu64 zmm21, ZMMWORD PTR [rdi+r10*2+576]
vpaddq zmm21, zmm14, zmm21
vmovdqu64 zmm20, ZMMWORD PTR [rdi+r10*2+640]
vmovdqu64 zmm19, ZMMWORD PTR [rdi+r10*2+640]
vmovdqu64 zmm18, ZMMWORD PTR [rdi+r10*2+640]
vmovdqu64 zmm17, ZMMWORD PTR [rdi+r10*2+704]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+r10*2+704]
vmovdqu64 zmm15, ZMMWORD PTR [rdi+r10*2+704]
vpaddq zmm14, zmm3, zmm3
vpaddq zmm13, zmm1, zmm1
vpaddq zmm12, zmm14, zmm13
vpsubq zmm11, zmm27, zmm21
vpmadd52luq zmm20, zmm12, zmm11
vmovdqu64 ZMMWORD PTR [rdi+9472], zmm13
vpxorq zmm13, zmm13, zmm13
vpmadd52huq zmm13, zmm12, zmm11
vpmadd52luq zmm19, zmm12, zmm26
vmovdqu64 ZMMWORD PTR [rdi+9536], zmm21
vpxorq zmm21, zmm21, zmm21
vpmadd52huq zmm21, zmm12, zmm26
vpaddq zmm12, zmm9, zmm5
vmovdqu64 ZMMWORD PTR [rdi+9600], zmm3
vpsubq zmm3, zmm31, zmm28
vpmadd52luq zmm15, zmm12, zmm3
vmovdqu64 ZMMWORD PTR [rdi+9664], zmm2
vpxorq zmm2, zmm2, zmm2
vpmadd52huq zmm2, zmm12, zmm3
vmovdqu64 ZMMWORD PTR [rdi+9728], zmm12
vpaddq zmm12, zmm6, zmm6
vmovdqu64 ZMMWORD PTR [rdi+9792], zmm6
vpaddq zmm6, zmm8, zmm12
vmovdqu64 ZMMWORD PTR [rdi+9856], zmm25
vpsubq zmm25, zmm28, zmm22
vpmadd52luq zmm19, zmm6, zmm25
vpmadd52huq zmm21, zmm6, zmm25
vpmadd52luq zmm18, zmm6, zmm11
vmovdqu64 ZMMWORD PTR [rdi+9920], zmm28
vpxorq zmm28, zmm28, zmm28
vpmadd52huq zmm28, zmm6, zmm11
vpaddq zmm1, zmm1, zmm8
vpmadd52luq zmm16, zmm1, zmm3
vmovdqu64 ZMMWORD PTR [rdi+9984], zmm6
vpxorq zmm6, zmm6, zmm6
vpmadd52huq zmm6, zmm1, zmm3
vmovdqu64 ZMMWORD PTR [rdi+10048], zmm22
vpsubq zmm22, zmm30, zmm27
vpmadd52luq zmm15, zmm1, zmm22
vpmadd52huq zmm2, zmm1, zmm22
vpaddq zmm9, zmm9, zmm9
vmovdqu64 ZMMWORD PTR [rdi+10112], zmm27
vpaddq zmm27, zmm0, zmm9
vpmadd52luq zmm20, zmm27, zmm25
vpmadd52huq zmm13, zmm27, zmm25
vpmadd52luq zmm19, zmm27, zmm11
vpmadd52huq zmm21, zmm27, zmm11
vpmadd52luq zmm18, zmm27, zmm26
vpmadd52huq zmm28, zmm27, zmm26
vpaddq zmm27, zmm4, zmm0
vpmadd52luq zmm17, zmm27, zmm3
vmovdqu64 ZMMWORD PTR [rdi+10176], zmm1
vpxorq zmm1, zmm1, zmm1
vpmadd52huq zmm1, zmm27, zmm3
vpmadd52luq zmm16, zmm27, zmm22
vpmadd52huq zmm6, zmm27, zmm22
vpsubq zmm3, zmm29, zmm26
vpmadd52luq zmm15, zmm27, zmm3
vpmadd52huq zmm2, zmm27, zmm3
vpaddq zmm4, zmm4, zmm4
vmovdqu64 ZMMWORD PTR [rdi+10240], zmm27
vpaddq zmm27, zmm12, zmm4
vpmadd52luq zmm20, zmm27, zmm26
vpmadd52huq zmm13, zmm27, zmm26
vpaddq zmm27, zmm7, zmm14
vpmadd52luq zmm17, zmm27, zmm22
vpmadd52huq zmm1, zmm27, zmm22
vpmadd52luq zmm16, zmm27, zmm3
vpmadd52huq zmm6, zmm27, zmm3
vpaddq zmm22, zmm5, zmm14
vpmadd52luq zmm18, zmm22, zmm25
vpmadd52huq zmm28, zmm22, zmm25
vmovdqu64 ZMMWORD PTR [rdi+10304], zmm9
vpaddq zmm9, zmm10, zmm12
vpmadd52luq zmm17, zmm9, zmm3
vpmadd52huq zmm1, zmm9, zmm3
vpsubq zmm3, zmm29, zmm23
vmovdqu64 ZMMWORD PTR [rdi+10368], zmm29
vpsubq zmm29, zmm3, zmm26
vmovdqu64 ZMMWORD PTR [rdi+10432], zmm26
vmovdqa64 zmm26, zmm20
vpmadd52luq zmm26, zmm12, zmm29
vmovdqu64 ZMMWORD PTR [rdi+10496], zmm9
vmovdqa64 zmm9, zmm13
vpmadd52huq zmm9, zmm12, zmm29
vpsubq zmm12, zmm30, zmm24
vpsubq zmm11, zmm12, zmm11
vpmadd52luq zmm26, zmm14, zmm11
vpmadd52huq zmm9, zmm14, zmm11
vmovdqu64 ZMMWORD PTR [rdi+10560], zmm30
vmovdqa64 zmm30, zmm19
vpmadd52luq zmm30, zmm14, zmm29
vmovdqu64 ZMMWORD PTR [rdi+10624], zmm27
vmovdqa64 zmm27, zmm21
vpmadd52huq zmm27, zmm14, zmm29
vmovdqu64 zmm14, ZMMWORD PTR [rdi+9856]
vmovdqu64 ZMMWORD PTR [rdi+10688], zmm4
vpsubq zmm4, zmm31, zmm14
vpsubq zmm25, zmm4, zmm25
vpmadd52luq zmm26, zmm0, zmm25
vpmadd52huq zmm9, zmm0, zmm25
vpmadd52luq zmm30, zmm0, zmm11
vpmadd52huq zmm27, zmm0, zmm11
vmovdqu64 ZMMWORD PTR [rdi+10752], zmm31
vmovdqa64 zmm31, zmm18
vpmadd52luq zmm31, zmm0, zmm29
vmovdqu64 ZMMWORD PTR [rdi+10816], zmm22
vmovdqa64 zmm22, zmm28
vpmadd52huq zmm22, zmm0, zmm29
vpmadd52luq zmm30, zmm8, zmm25
vpmadd52huq zmm27, zmm8, zmm25
vpmadd52luq zmm31, zmm8, zmm11
vpmadd52huq zmm22, zmm8, zmm11
vpmadd52luq zmm31, zmm5, zmm25
vpmadd52huq zmm22, zmm5, zmm25
vpsubq zmm29, zmm17, zmm26
vpsubq zmm25, zmm1, zmm9
vpsubq zmm17, zmm16, zmm30
vpsubq zmm16, zmm6, zmm27
vpsubq zmm15, zmm15, zmm31
vpsubq zmm11, zmm2, zmm22
vmovdqu64 zmm6, ZMMWORD PTR [rdi+9792]
vmovdqu64 zmm2, ZMMWORD PTR [rdi+9664]
vpaddq zmm6, zmm6, zmm2
vpaddq zmm1, zmm6, zmm6
vpmadd52luq zmm26, zmm1, zmm23
vpmadd52huq zmm9, zmm1, zmm23
vmovdqu64 ZMMWORD PTR [rdi+9792], zmm25
vpaddq zmm25, zmm2, zmm0
vpmadd52luq zmm20, zmm25, zmm4
vpmadd52huq zmm13, zmm25, zmm4
vpmadd52luq zmm19, zmm25, zmm12
vpmadd52huq zmm21, zmm25, zmm12
vpmadd52luq zmm18, zmm25, zmm3
vpmadd52huq zmm28, zmm25, zmm3
vmovdqu64 zmm25, ZMMWORD PTR [rdi+9600]
vpaddq zmm25, zmm25, zmm10
vmovdqu64 ZMMWORD PTR [rdi+9600], zmm29
vpaddq zmm29, zmm25, zmm25
vmovdqu64 ZMMWORD PTR [rdi+10880], zmm6
vmovdqu64 zmm6, ZMMWORD PTR [rdi+9536]
vmovdqu64 ZMMWORD PTR [rdi+10944], zmm16
vpsubq zmm16, zmm24, zmm6
vpmadd52luq zmm26, zmm29, zmm16
vpmadd52huq zmm9, zmm29, zmm16
vpmadd52luq zmm30, zmm29, zmm23
vpmadd52huq zmm27, zmm29, zmm23
vpaddq zmm10, zmm10, zmm8
vpmadd52luq zmm19, zmm10, zmm4
vpmadd52huq zmm21, zmm10, zmm4
vpmadd52luq zmm18, zmm10, zmm12
vpmadd52huq zmm28, zmm10, zmm12
vpaddq zmm10, zmm7, zmm7
vpaddq zmm10, zmm0, zmm10
vmovdqu64 zmm0, ZMMWORD PTR [rdi+10048]
vmovdqu64 ZMMWORD PTR [rdi+11008], zmm17
vpsubq zmm17, zmm14, zmm0
vpmadd52luq zmm26, zmm10, zmm17
vpmadd52huq zmm9, zmm10, zmm17
vpmadd52luq zmm30, zmm10, zmm16
vpmadd52huq zmm27, zmm10, zmm16
vpmadd52luq zmm31, zmm10, zmm23
vpmadd52huq zmm22, zmm10, zmm23
vmovdqu64 ZMMWORD PTR [rdi+11072], zmm25
vmovdqu64 zmm25, ZMMWORD PTR [rdi+10816]
vpmadd52luq zmm20, zmm25, zmm12
vpmadd52huq zmm13, zmm25, zmm12
vpmadd52luq zmm19, zmm25, zmm3
vpmadd52huq zmm21, zmm25, zmm3
vmovdqu64 zmm25, ZMMWORD PTR [rdi+10688]
vpaddq zmm25, zmm8, zmm25
vpmadd52luq zmm30, zmm25, zmm17
vpmadd52huq zmm27, zmm25, zmm17
vpmadd52luq zmm31, zmm25, zmm16
vpmadd52huq zmm22, zmm25, zmm16
vpaddq zmm16, zmm7, zmm5
vpmadd52luq zmm18, zmm16, zmm4
vpmadd52huq zmm28, zmm16, zmm4
vmovdqu64 zmm16, ZMMWORD PTR [rdi+9472]
vpaddq zmm16, zmm5, zmm16
vpmadd52luq zmm31, zmm16, zmm17
vpmadd52huq zmm22, zmm16, zmm17
vmovdqu64 zmm17, ZMMWORD PTR [rdi+9984]
vpmadd52luq zmm20, zmm17, zmm3
vpmadd52huq zmm13, zmm17, zmm3
vmovdqu64 zmm17, ZMMWORD PTR [rdi+r10*2+768]
vmovdqu64 zmm12, ZMMWORD PTR [rdi+r10*2+768]
vpsubq zmm18, zmm18, zmm31
vpsubq zmm28, zmm28, zmm22
vmovdqu64 zmm8, ZMMWORD PTR [rdi+r10*2+832]
vpaddq zmm8, zmm18, zmm8
vmovdqu64 zmm18, ZMMWORD PTR [rdi+10624]
vpaddq zmm7, zmm18, zmm16
vpmadd52luq zmm8, zmm7, zmm14
vpmadd52huq zmm28, zmm7, zmm14
vmovdqu64 zmm5, ZMMWORD PTR [rdi+10496]
vpaddq zmm4, zmm5, zmm25
vpmadd52luq zmm8, zmm4, zmm24
vpmadd52huq zmm28, zmm4, zmm24
vmovdqu64 zmm3, ZMMWORD PTR [rdi+10304]
vpaddq zmm3, zmm2, zmm3
vpaddq zmm2, zmm3, zmm10
vpmadd52luq zmm8, zmm2, zmm23
vpmadd52huq zmm28, zmm2, zmm23
vpaddq zmm25, zmm25, zmm1
vmovdqa64 zmm1, zmm30
vpmadd52luq zmm1, zmm25, zmm0
vmovdqu64 ZMMWORD PTR [rdi+10304], zmm8
vmovdqa64 zmm8, zmm27
vpmadd52huq zmm8, zmm25, zmm0
vmovdqu64 ZMMWORD PTR [rdi+9664], zmm28
vmovdqu64 zmm28, ZMMWORD PTR [rdi+9728]
vmovdqu64 ZMMWORD PTR [rdi+9984], zmm22
vpaddq zmm22, zmm28, zmm28
vpaddq zmm22, zmm10, zmm22
vpmadd52luq zmm1, zmm22, zmm6
vpmadd52huq zmm8, zmm22, zmm6
vpaddq zmm28, zmm28, zmm18
vmovdqu64 zmm18, ZMMWORD PTR [rdi+9920]
vpmadd52luq zmm15, zmm28, zmm18
vpmadd52huq zmm11, zmm28, zmm18
vmovdqu64 zmm10, ZMMWORD PTR [rdi+10176]
vpaddq zmm5, zmm10, zmm5
vmovdqu64 ZMMWORD PTR [rdi+10496], zmm8
vmovdqu64 zmm8, ZMMWORD PTR [rdi+10112]
vpmadd52luq zmm15, zmm5, zmm8
vpmadd52huq zmm11, zmm5, zmm8
vmovdqu64 ZMMWORD PTR [rdi+10624], zmm1
vmovdqu64 zmm1, ZMMWORD PTR [rdi+10240]
vpaddq zmm3, zmm1, zmm3
vmovdqu64 ZMMWORD PTR [rdi+9728], zmm31
vmovdqu64 zmm31, ZMMWORD PTR [rdi+10432]
vpmadd52luq zmm15, zmm3, zmm31
vpmadd52huq zmm11, zmm3, zmm31
vpsubq zmm30, zmm19, zmm30
vpsubq zmm27, zmm21, zmm27
vmovdqu64 ZMMWORD PTR [rdi+9472], zmm15
vmovdqu64 zmm15, ZMMWORD PTR [rdi+r10*2+832]
vpaddq zmm15, zmm30, zmm15
vpmadd52luq zmm15, zmm4, zmm14
vpmadd52huq zmm27, zmm4, zmm14
vpmadd52luq zmm15, zmm2, zmm24
vpmadd52huq zmm27, zmm2, zmm24
vpaddq zmm30, zmm16, zmm29
vpmadd52luq zmm15, zmm30, zmm23
vpmadd52huq zmm27, zmm30, zmm23
vmovdqa64 zmm29, zmm26
vpmadd52luq zmm29, zmm22, zmm0
vmovdqa64 zmm16, zmm9
vpmadd52huq zmm16, zmm22, zmm0
vmovdqu64 zmm22, ZMMWORD PTR [rdi+11072]
vpaddq zmm22, zmm22, zmm10
vpaddq zmm10, zmm22, zmm22
vpmadd52luq zmm29, zmm10, zmm6
vpmadd52huq zmm16, zmm10, zmm6
vpsubq zmm19, zmm12, zmm19
vpxorq zmm12, zmm12, zmm12
vpsubq zmm21, zmm12, zmm21
vmovdqu64 zmm12, ZMMWORD PTR [rdi+11008]
vpsubq zmm19, zmm19, zmm12
vmovdqu64 zmm10, ZMMWORD PTR [rdi+10944]
vpsubq zmm21, zmm21, zmm10
vpmadd52luq zmm12, zmm5, zmm18
vpmadd52huq zmm10, zmm5, zmm18
vpmadd52luq zmm12, zmm3, zmm8
vpmadd52huq zmm10, zmm3, zmm8
vpmadd52luq zmm12, zmm7, zmm31
vpmadd52huq zmm10, zmm7, zmm31
vpsubq zmm26, zmm20, zmm26
vpsubq zmm9, zmm13, zmm9
vmovdqu64 ZMMWORD PTR [rdi+10944], zmm12
vmovdqu64 zmm12, ZMMWORD PTR [rdi+r10*2+640]
vpaddq zmm12, zmm26, zmm12
vpmadd52luq zmm12, zmm2, zmm14
vpmadd52huq zmm9, zmm2, zmm14
vpmadd52luq zmm12, zmm30, zmm24
vpmadd52huq zmm9, zmm30, zmm24
vpmadd52luq zmm12, zmm25, zmm23
vpmadd52huq zmm9, zmm25, zmm23
vmovdqu64 zmm26, ZMMWORD PTR [rdi+10752]
vpmadd52luq zmm19, zmm22, zmm26
vpmadd52huq zmm21, zmm22, zmm26
vmovdqu64 zmm24, ZMMWORD PTR [rdi+10880]
vpaddq zmm24, zmm24, zmm1
vmovdqu64 zmm23, ZMMWORD PTR [rdi+10560]
vpmadd52luq zmm19, zmm24, zmm23
vpmadd52huq zmm21, zmm24, zmm23
vmovdqu64 zmm22, ZMMWORD PTR [rdi+10368]
vpmadd52luq zmm19, zmm28, zmm22
vpmadd52huq zmm21, zmm28, zmm22
vpsubq zmm20, zmm17, zmm20
vpxorq zmm17, zmm17, zmm17
vpsubq zmm17, zmm17, zmm13
vmovdqu64 zmm14, ZMMWORD PTR [rdi+9600]
vpsubq zmm20, zmm20, zmm14
vmovdqu64 zmm13, ZMMWORD PTR [rdi+9792]
vpsubq zmm17, zmm17, zmm13
vpmadd52luq zmm14, zmm3, zmm18
vpmadd52huq zmm13, zmm3, zmm18
vpmadd52luq zmm14, zmm7, zmm8
vpmadd52huq zmm13, zmm7, zmm8
vpmadd52luq zmm14, zmm4, zmm31
vpmadd52huq zmm13, zmm4, zmm31
vmovdqu64 zmm31, ZMMWORD PTR [rdi+9728]
vpmadd52luq zmm31, zmm30, zmm0
vmovdqu64 zmm18, ZMMWORD PTR [rdi+9984]
vpmadd52huq zmm18, zmm30, zmm0
vpmadd52luq zmm31, zmm25, zmm6
vpmadd52huq zmm18, zmm25, zmm6
vpmadd52luq zmm20, zmm24, zmm26
vpmadd52huq zmm17, zmm24, zmm26
vpmadd52luq zmm20, zmm28, zmm23
vpmadd52huq zmm17, zmm28, zmm23
vpmadd52luq zmm20, zmm5, zmm22
vpmadd52huq zmm17, zmm5, zmm22
vpsllq zmm30, zmm27, 5
vpaddq zmm30, zmm29, zmm30
vmovdqu64 zmm29, ZMMWORD PTR [rdi+9664]
vpsllq zmm29, zmm29, 5
vmovdqu64 zmm28, ZMMWORD PTR [rdi+10624]
vpaddq zmm29, zmm28, zmm29
vpsllq zmm28, zmm13, 5
vpaddq zmm31, zmm31, zmm28
vpsllq zmm28, zmm10, 5
vpaddq zmm28, zmm12, zmm28
vpsllq zmm27, zmm11, 5
vpaddq zmm27, zmm15, zmm27
vpsllq zmm26, zmm17, 5
vmovdqu64 zmm25, ZMMWORD PTR [rdi+10304]
vpaddq zmm26, zmm25, zmm26
vpsllq zmm25, zmm21, 5
vpaddq zmm25, zmm14, zmm25
vpsllq zmm24, zmm16, 4
vmovdqu64 zmm23, ZMMWORD PTR [rdi+10944]
vpaddq zmm24, zmm23, zmm24
vmovdqu64 zmm23, ZMMWORD PTR [rdi+10496]
vpsllq zmm23, zmm23, 4
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9472]
vpaddq zmm23, zmm22, zmm23
vpsllq zmm22, zmm18, 4
vpaddq zmm22, zmm20, zmm22
vpsllq zmm21, zmm9, 4
vpaddq zmm21, zmm19, zmm21
vmovdqu64 zmm20, ZMMWORD PTR [rdi+r10*2+896]
vpandq zmm20, zmm30, zmm20
vpsrlq zmm19, zmm27, 47
vpaddq zmm0, zmm20, zmm19
vmovdqu64 zmm20, ZMMWORD PTR [rdi+r10*2+896]
vpandq zmm20, zmm29, zmm20
vpsrlq zmm19, zmm26, 47
vpaddq zmm8, zmm20, zmm19
vmovdqu64 zmm20, ZMMWORD PTR [rdi+r10*2+896]
vpandq zmm20, zmm31, zmm20
vpsrlq zmm19, zmm25, 47
vpaddq zmm5, zmm20, zmm19
vmovdqu64 zmm20, ZMMWORD PTR [rdi+r10*2+896]
vpandq zmm20, zmm28, zmm20
vpsrlq zmm19, zmm24, 47
vpaddq zmm2, zmm20, zmm19
vmovdqu64 zmm20, ZMMWORD PTR [rdi+r10*2+320]
vpandq zmm20, zmm27, zmm20
vpsrlq zmm27, zmm23, 47
vpaddq zmm10, zmm20, zmm27
vmovdqu64 zmm27, ZMMWORD PTR [rdi+r10*2+320]
vpandq zmm27, zmm26, zmm27
vpsrlq zmm26, zmm22, 47
vpaddq zmm7, zmm27, zmm26
vmovdqu64 zmm27, ZMMWORD PTR [rdi+r10*2+320]
vpandq zmm27, zmm25, zmm27
vpsrlq zmm26, zmm21, 47
vpaddq zmm4, zmm27, zmm26
vmovdqu64 zmm27, ZMMWORD PTR [rdi+r10*2+320]
vpandq zmm27, zmm24, zmm27
vpsrlq zmm30, zmm30, 48
vpaddq zmm1, zmm27, zmm30
vmovdqu64 zmm30, ZMMWORD PTR [rdi+r10*2+320]
vpandq zmm30, zmm23, zmm30
vpsrlq zmm29, zmm29, 48
vpaddq zmm9, zmm30, zmm29
vmovdqu64 zmm30, ZMMWORD PTR [rdi+r10*2+320]
vpandq zmm30, zmm22, zmm30
vpsrlq zmm31, zmm31, 48
vpaddq zmm6, zmm30, zmm31
vmovdqu64 zmm31, ZMMWORD PTR [rdi+r10*2+320]
vpandq zmm31, zmm21, zmm31
vpsrlq zmm30, zmm28, 48
vpaddq zmm3, zmm31, zmm30
ret
.globl e_vg_p521_mul_zmm_ifma
.p2align 6
e_vg_p521_mul_zmm_ifma:
vmovdqu64 zmm0, ZMMWORD PTR [rdi+r8*2]
vmovdqu64 zmm1, ZMMWORD PTR [rdi+r8*2+64]
vmovdqu64 zmm2, ZMMWORD PTR [rdi+r8*2+128]
vmovdqu64 zmm3, ZMMWORD PTR [rdi+r8*2+192]
vmovdqu64 zmm4, ZMMWORD PTR [rdi+r8*2+256]
vmovdqu64 zmm5, ZMMWORD PTR [rdi+r8*2+320]
vmovdqu64 zmm6, ZMMWORD PTR [rdi+r8*2+384]
vmovdqu64 zmm7, ZMMWORD PTR [rdi+r8*2+448]
vmovdqu64 zmm8, ZMMWORD PTR [rdi+r8*2+512]
vmovdqu64 zmm9, ZMMWORD PTR [rdi+r8*2+576]
vmovdqu64 zmm10, ZMMWORD PTR [rdi+r8*2+640]
vmovdqu64 zmm11, ZMMWORD PTR [rdi+r9*2]
vmovdqu64 zmm12, ZMMWORD PTR [rdi+r9*2+64]
vmovdqu64 zmm13, ZMMWORD PTR [rdi+r9*2+128]
vmovdqu64 zmm14, ZMMWORD PTR [rdi+r9*2+192]
vmovdqu64 zmm15, ZMMWORD PTR [rdi+r9*2+256]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+r9*2+320]
vmovdqu64 zmm17, ZMMWORD PTR [rdi+r9*2+384]
vmovdqu64 zmm18, ZMMWORD PTR [rdi+r9*2+448]
vmovdqu64 zmm19, ZMMWORD PTR [rdi+r9*2+512]
vmovdqu64 zmm20, ZMMWORD PTR [rdi+r9*2+576]
vmovdqu64 zmm21, ZMMWORD PTR [rdi+r9*2+640]
call e_vg_p521_mulk_zmm_ifma
vmovdqu64 ZMMWORD PTR [rdi+rdx*2], zmm0
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+64], zmm1
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+128], zmm2
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+192], zmm3
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+256], zmm4
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+320], zmm5
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+384], zmm6
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+448], zmm7
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+512], zmm8
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+576], zmm9
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+640], zmm10
ret
.globl e_vg_p521_add_zmm_ifma
.p2align 6
e_vg_p521_add_zmm_ifma:
vmovdqu64 zmm0, ZMMWORD PTR [rdi+r8*2]
vmovdqu64 zmm1, ZMMWORD PTR [rdi+r8*2+64]
vmovdqu64 zmm2, ZMMWORD PTR [rdi+r8*2+128]
vmovdqu64 zmm3, ZMMWORD PTR [rdi+r8*2+192]
vmovdqu64 zmm4, ZMMWORD PTR [rdi+r8*2+256]
vmovdqu64 zmm5, ZMMWORD PTR [rdi+r8*2+320]
vmovdqu64 zmm6, ZMMWORD PTR [rdi+r8*2+384]
vmovdqu64 zmm7, ZMMWORD PTR [rdi+r8*2+448]
vmovdqu64 zmm8, ZMMWORD PTR [rdi+r8*2+512]
vmovdqu64 zmm9, ZMMWORD PTR [rdi+r8*2+576]
vmovdqu64 zmm10, ZMMWORD PTR [rdi+r8*2+640]
vmovdqu64 zmm11, ZMMWORD PTR [rdi+r9*2]
vmovdqu64 zmm12, ZMMWORD PTR [rdi+r9*2+64]
vmovdqu64 zmm13, ZMMWORD PTR [rdi+r9*2+128]
vmovdqu64 zmm14, ZMMWORD PTR [rdi+r9*2+192]
vmovdqu64 zmm15, ZMMWORD PTR [rdi+r9*2+256]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+r9*2+320]
vmovdqu64 zmm17, ZMMWORD PTR [rdi+r9*2+384]
vmovdqu64 zmm18, ZMMWORD PTR [rdi+r9*2+448]
vmovdqu64 zmm19, ZMMWORD PTR [rdi+r9*2+512]
vmovdqu64 zmm20, ZMMWORD PTR [rdi+r9*2+576]
vmovdqu64 zmm21, ZMMWORD PTR [rdi+r9*2+640]
vpaddq zmm11, zmm11, zmm0
vpaddq zmm12, zmm12, zmm1
vpaddq zmm13, zmm13, zmm2
vpaddq zmm14, zmm14, zmm3
vpaddq zmm15, zmm15, zmm4
vpaddq zmm16, zmm16, zmm5
vpaddq zmm17, zmm17, zmm6
vpaddq zmm18, zmm18, zmm7
vpaddq zmm19, zmm19, zmm8
vpaddq zmm20, zmm20, zmm9
vpaddq zmm21, zmm21, zmm10
vmovdqu64 ZMMWORD PTR [rdi+rdx*2], zmm11
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+64], zmm12
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+128], zmm13
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+192], zmm14
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+256], zmm15
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+320], zmm16
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+384], zmm17
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+448], zmm18
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+512], zmm19
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+576], zmm20
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+640], zmm21
ret
.globl e_vg_p521_sub3_zmm_ifma
.p2align 6
e_vg_p521_sub3_zmm_ifma:
vmovdqu64 zmm0, ZMMWORD PTR [rdi+r8*2]
vmovdqu64 zmm1, ZMMWORD PTR [rdi+r8*2+64]
vmovdqu64 zmm2, ZMMWORD PTR [rdi+r8*2+128]
vmovdqu64 zmm3, ZMMWORD PTR [rdi+r8*2+192]
vmovdqu64 zmm4, ZMMWORD PTR [rdi+r8*2+256]
vmovdqu64 zmm5, ZMMWORD PTR [rdi+r8*2+320]
vmovdqu64 zmm6, ZMMWORD PTR [rdi+r8*2+384]
vmovdqu64 zmm7, ZMMWORD PTR [rdi+r8*2+448]
vmovdqu64 zmm8, ZMMWORD PTR [rdi+r8*2+512]
vmovdqu64 zmm9, ZMMWORD PTR [rdi+r8*2+576]
vmovdqu64 zmm10, ZMMWORD PTR [rdi+r8*2+640]
vmovdqu64 zmm11, ZMMWORD PTR [rdi+r9*2]
vmovdqu64 zmm12, ZMMWORD PTR [rdi+r9*2+64]
vmovdqu64 zmm13, ZMMWORD PTR [rdi+r9*2+128]
vmovdqu64 zmm14, ZMMWORD PTR [rdi+r9*2+192]
vmovdqu64 zmm15, ZMMWORD PTR [rdi+r9*2+256]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+r9*2+320]
vmovdqu64 zmm17, ZMMWORD PTR [rdi+r9*2+384]
vmovdqu64 zmm18, ZMMWORD PTR [rdi+r9*2+448]
vmovdqu64 zmm19, ZMMWORD PTR [rdi+r9*2+512]
vmovdqu64 zmm20, ZMMWORD PTR [rdi+r9*2+576]
vmovdqu64 zmm21, ZMMWORD PTR [rdi+r9*2+640]
vpsubq zmm11, zmm11, zmm0
vmovdqu64 zmm22, ZMMWORD PTR [rdi+8768]
vpermq zmm22, zmm22, 0
vpaddq zmm11, zmm11, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm11, zmm11, zmm22
vpsubq zmm12, zmm12, zmm1
vmovdqu64 zmm22, ZMMWORD PTR [rdi+8832]
vpermq zmm22, zmm22, 0
vpaddq zmm12, zmm12, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm12, zmm12, zmm22
vpsubq zmm13, zmm13, zmm2
vmovdqu64 zmm22, ZMMWORD PTR [rdi+8896]
vpermq zmm22, zmm22, 0
vpaddq zmm13, zmm13, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm13, zmm13, zmm22
vpsubq zmm14, zmm14, zmm3
vmovdqu64 zmm22, ZMMWORD PTR [rdi+8960]
vpermq zmm22, zmm22, 0
vpaddq zmm14, zmm14, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm14, zmm14, zmm22
vpsubq zmm15, zmm15, zmm4
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9024]
vpermq zmm22, zmm22, 0
vpaddq zmm15, zmm15, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm15, zmm15, zmm22
vpsubq zmm16, zmm16, zmm5
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9088]
vpermq zmm22, zmm22, 0
vpaddq zmm16, zmm16, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm16, zmm16, zmm22
vpsubq zmm17, zmm17, zmm6
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9152]
vpermq zmm22, zmm22, 0
vpaddq zmm17, zmm17, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm17, zmm17, zmm22
vpsubq zmm18, zmm18, zmm7
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9216]
vpermq zmm22, zmm22, 0
vpaddq zmm18, zmm18, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm18, zmm18, zmm22
vpsubq zmm19, zmm19, zmm8
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9280]
vpermq zmm22, zmm22, 0
vpaddq zmm19, zmm19, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm19, zmm19, zmm22
vpsubq zmm20, zmm20, zmm9
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9344]
vpermq zmm22, zmm22, 0
vpaddq zmm20, zmm20, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm20, zmm20, zmm22
vpsubq zmm21, zmm21, zmm10
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9408]
vpermq zmm22, zmm22, 0
vpaddq zmm21, zmm21, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm21, zmm21, zmm22
vmovdqu64 ZMMWORD PTR [rdi+rdx*2], zmm11
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+64], zmm12
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+128], zmm13
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+192], zmm14
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+256], zmm15
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+320], zmm16
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+384], zmm17
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+448], zmm18
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+512], zmm19
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+576], zmm20
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+640], zmm21
ret
.globl e_vg_p521_dsub_zmm_ifma
.p2align 6
e_vg_p521_dsub_zmm_ifma:
vmovdqu64 zmm0, ZMMWORD PTR [rdi+r8*2]
vmovdqu64 zmm1, ZMMWORD PTR [rdi+r8*2+64]
vmovdqu64 zmm2, ZMMWORD PTR [rdi+r8*2+128]
vmovdqu64 zmm3, ZMMWORD PTR [rdi+r8*2+192]
vmovdqu64 zmm4, ZMMWORD PTR [rdi+r8*2+256]
vmovdqu64 zmm5, ZMMWORD PTR [rdi+r8*2+320]
vmovdqu64 zmm6, ZMMWORD PTR [rdi+r8*2+384]
vmovdqu64 zmm7, ZMMWORD PTR [rdi+r8*2+448]
vmovdqu64 zmm8, ZMMWORD PTR [rdi+r8*2+512]
vmovdqu64 zmm9, ZMMWORD PTR [rdi+r8*2+576]
vmovdqu64 zmm10, ZMMWORD PTR [rdi+r8*2+640]
vmovdqu64 zmm11, ZMMWORD PTR [rdi+r9*2]
vmovdqu64 zmm12, ZMMWORD PTR [rdi+r9*2+64]
vmovdqu64 zmm13, ZMMWORD PTR [rdi+r9*2+128]
vmovdqu64 zmm14, ZMMWORD PTR [rdi+r9*2+192]
vmovdqu64 zmm15, ZMMWORD PTR [rdi+r9*2+256]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+r9*2+320]
vmovdqu64 zmm17, ZMMWORD PTR [rdi+r9*2+384]
vmovdqu64 zmm18, ZMMWORD PTR [rdi+r9*2+448]
vmovdqu64 zmm19, ZMMWORD PTR [rdi+r9*2+512]
vmovdqu64 zmm20, ZMMWORD PTR [rdi+r9*2+576]
vmovdqu64 zmm21, ZMMWORD PTR [rdi+r9*2+640]
vpsllq zmm11, zmm11, 1
vpsubq zmm11, zmm11, zmm0
vpsllq zmm12, zmm12, 1
vpsubq zmm12, zmm12, zmm1
vpsllq zmm13, zmm13, 1
vpsubq zmm13, zmm13, zmm2
vpsllq zmm14, zmm14, 1
vpsubq zmm14, zmm14, zmm3
vpsllq zmm15, zmm15, 1
vpsubq zmm15, zmm15, zmm4
vpsllq zmm16, zmm16, 1
vpsubq zmm16, zmm16, zmm5
vpsllq zmm17, zmm17, 1
vpsubq zmm17, zmm17, zmm6
vpsllq zmm18, zmm18, 1
vpsubq zmm18, zmm18, zmm7
vpsllq zmm19, zmm19, 1
vpsubq zmm19, zmm19, zmm8
vpsllq zmm20, zmm20, 1
vpsubq zmm20, zmm20, zmm9
vpsllq zmm21, zmm21, 1
vpsubq zmm21, zmm21, zmm10
vmovdqu64 ZMMWORD PTR [rdi+rdx*2], zmm11
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+64], zmm12
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+128], zmm13
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+192], zmm14
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+256], zmm15
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+320], zmm16
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+384], zmm17
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+448], zmm18
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+512], zmm19
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+576], zmm20
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+640], zmm21
ret
.globl e_vg_p521_mul_cb_zmm_ifma
.p2align 6
e_vg_p521_mul_cb_zmm_ifma:
vmovdqu64 zmm0, ZMMWORD PTR [rdi+r8*2]
vmovdqu64 zmm1, ZMMWORD PTR [rdi+r8*2+64]
vmovdqu64 zmm2, ZMMWORD PTR [rdi+r8*2+128]
vmovdqu64 zmm3, ZMMWORD PTR [rdi+r8*2+192]
vmovdqu64 zmm4, ZMMWORD PTR [rdi+r8*2+256]
vmovdqu64 zmm5, ZMMWORD PTR [rdi+r8*2+320]
vmovdqu64 zmm6, ZMMWORD PTR [rdi+r8*2+384]
vmovdqu64 zmm7, ZMMWORD PTR [rdi+r8*2+448]
vmovdqu64 zmm8, ZMMWORD PTR [rdi+r8*2+512]
vmovdqu64 zmm9, ZMMWORD PTR [rdi+r8*2+576]
vmovdqu64 zmm10, ZMMWORD PTR [rdi+r8*2+640]
vmovdqu64 zmm11, ZMMWORD PTR [rdi+r9*2]
vmovdqu64 zmm12, ZMMWORD PTR [rdi+r9*2+64]
vmovdqu64 zmm13, ZMMWORD PTR [rdi+r9*2+128]
vmovdqu64 zmm14, ZMMWORD PTR [rdi+r9*2+192]
vmovdqu64 zmm15, ZMMWORD PTR [rdi+r9*2+256]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+r9*2+320]
vmovdqu64 zmm17, ZMMWORD PTR [rdi+r9*2+384]
vmovdqu64 zmm18, ZMMWORD PTR [rdi+r9*2+448]
vmovdqu64 zmm19, ZMMWORD PTR [rdi+r9*2+512]
vmovdqu64 zmm20, ZMMWORD PTR [rdi+r9*2+576]
vmovdqu64 zmm21, ZMMWORD PTR [rdi+r9*2+640]
vmovdqu64 zmm28, ZMMWORD PTR [rdi+r10*2+896]
vmovdqu64 zmm29, ZMMWORD PTR [rdi+r10*2+320]
vpsrlq zmm30, zmm11, 48
vpandq zmm11, zmm11, zmm28
vpsrlq zmm31, zmm12, 47
vpandq zmm12, zmm12, zmm29
vpaddq zmm12, zmm12, zmm30
vpsrlq zmm30, zmm13, 48
vpandq zmm13, zmm13, zmm28
vpaddq zmm13, zmm13, zmm31
vpsrlq zmm31, zmm14, 47
vpandq zmm14, zmm14, zmm29
vpaddq zmm14, zmm14, zmm30
vpsrlq zmm30, zmm15, 47
vpandq zmm15, zmm15, zmm29
vpaddq zmm15, zmm15, zmm31
vpsrlq zmm31, zmm16, 48
vpandq zmm16, zmm16, zmm28
vpaddq zmm16, zmm16, zmm30
vpsrlq zmm30, zmm17, 47
vpandq zmm17, zmm17, zmm29
vpaddq zmm17, zmm17, zmm31
vpsrlq zmm31, zmm18, 47
vpandq zmm18, zmm18, zmm29
vpaddq zmm18, zmm18, zmm30
vpsrlq zmm30, zmm19, 48
vpandq zmm19, zmm19, zmm28
vpaddq zmm19, zmm19, zmm31
vpsrlq zmm31, zmm20, 47
vpandq zmm20, zmm20, zmm29
vpaddq zmm20, zmm20, zmm30
vpsrlq zmm30, zmm21, 47
vpandq zmm21, zmm21, zmm29
vpaddq zmm21, zmm21, zmm31
vpaddq zmm11, zmm11, zmm30
call e_vg_p521_mulk_zmm_ifma
vmovdqu64 ZMMWORD PTR [rdi+rdx*2], zmm0
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+64], zmm1
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+128], zmm2
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+192], zmm3
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+256], zmm4
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+320], zmm5
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+384], zmm6
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+448], zmm7
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+512], zmm8
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+576], zmm9
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+640], zmm10
ret
.globl e_vg_p521_add3_zmm_ifma
.p2align 6
e_vg_p521_add3_zmm_ifma:
vmovdqu64 zmm0, ZMMWORD PTR [rdi+r8*2]
vmovdqu64 zmm1, ZMMWORD PTR [rdi+r8*2+64]
vmovdqu64 zmm2, ZMMWORD PTR [rdi+r8*2+128]
vmovdqu64 zmm3, ZMMWORD PTR [rdi+r8*2+192]
vmovdqu64 zmm4, ZMMWORD PTR [rdi+r8*2+256]
vmovdqu64 zmm5, ZMMWORD PTR [rdi+r8*2+320]
vmovdqu64 zmm6, ZMMWORD PTR [rdi+r8*2+384]
vmovdqu64 zmm7, ZMMWORD PTR [rdi+r8*2+448]
vmovdqu64 zmm8, ZMMWORD PTR [rdi+r8*2+512]
vmovdqu64 zmm9, ZMMWORD PTR [rdi+r8*2+576]
vmovdqu64 zmm10, ZMMWORD PTR [rdi+r8*2+640]
vmovdqu64 zmm11, ZMMWORD PTR [rdi+r9*2]
vmovdqu64 zmm12, ZMMWORD PTR [rdi+r9*2+64]
vmovdqu64 zmm13, ZMMWORD PTR [rdi+r9*2+128]
vmovdqu64 zmm14, ZMMWORD PTR [rdi+r9*2+192]
vmovdqu64 zmm15, ZMMWORD PTR [rdi+r9*2+256]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+r9*2+320]
vmovdqu64 zmm17, ZMMWORD PTR [rdi+r9*2+384]
vmovdqu64 zmm18, ZMMWORD PTR [rdi+r9*2+448]
vmovdqu64 zmm19, ZMMWORD PTR [rdi+r9*2+512]
vmovdqu64 zmm20, ZMMWORD PTR [rdi+r9*2+576]
vmovdqu64 zmm21, ZMMWORD PTR [rdi+r9*2+640]
vpaddq zmm11, zmm11, zmm0
vmovdqu64 zmm22, ZMMWORD PTR [rdi+8768]
vpermq zmm22, zmm22, 0
vpaddq zmm11, zmm11, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm11, zmm11, zmm22
vpaddq zmm12, zmm12, zmm1
vmovdqu64 zmm22, ZMMWORD PTR [rdi+8832]
vpermq zmm22, zmm22, 0
vpaddq zmm12, zmm12, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm12, zmm12, zmm22
vpaddq zmm13, zmm13, zmm2
vmovdqu64 zmm22, ZMMWORD PTR [rdi+8896]
vpermq zmm22, zmm22, 0
vpaddq zmm13, zmm13, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm13, zmm13, zmm22
vpaddq zmm14, zmm14, zmm3
vmovdqu64 zmm22, ZMMWORD PTR [rdi+8960]
vpermq zmm22, zmm22, 0
vpaddq zmm14, zmm14, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm14, zmm14, zmm22
vpaddq zmm15, zmm15, zmm4
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9024]
vpermq zmm22, zmm22, 0
vpaddq zmm15, zmm15, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm15, zmm15, zmm22
vpaddq zmm16, zmm16, zmm5
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9088]
vpermq zmm22, zmm22, 0
vpaddq zmm16, zmm16, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm16, zmm16, zmm22
vpaddq zmm17, zmm17, zmm6
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9152]
vpermq zmm22, zmm22, 0
vpaddq zmm17, zmm17, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm17, zmm17, zmm22
vpaddq zmm18, zmm18, zmm7
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9216]
vpermq zmm22, zmm22, 0
vpaddq zmm18, zmm18, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm18, zmm18, zmm22
vpaddq zmm19, zmm19, zmm8
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9280]
vpermq zmm22, zmm22, 0
vpaddq zmm19, zmm19, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm19, zmm19, zmm22
vpaddq zmm20, zmm20, zmm9
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9344]
vpermq zmm22, zmm22, 0
vpaddq zmm20, zmm20, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm20, zmm20, zmm22
vpaddq zmm21, zmm21, zmm10
vmovdqu64 zmm22, ZMMWORD PTR [rdi+9408]
vpermq zmm22, zmm22, 0
vpaddq zmm21, zmm21, zmm22
vpsllq zmm22, zmm22, 1
vpaddq zmm21, zmm21, zmm22
vmovdqu64 ZMMWORD PTR [rdi+rdx*2], zmm11
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+64], zmm12
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+128], zmm13
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+192], zmm14
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+256], zmm15
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+320], zmm16
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+384], zmm17
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+448], zmm18
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+512], zmm19
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+576], zmm20
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+640], zmm21
ret
.globl e_vg_p521_mul_ca_cb_zmm_ifma
.p2align 6
e_vg_p521_mul_ca_cb_zmm_ifma:
vmovdqu64 zmm0, ZMMWORD PTR [rdi+r8*2]
vmovdqu64 zmm1, ZMMWORD PTR [rdi+r8*2+64]
vmovdqu64 zmm2, ZMMWORD PTR [rdi+r8*2+128]
vmovdqu64 zmm3, ZMMWORD PTR [rdi+r8*2+192]
vmovdqu64 zmm4, ZMMWORD PTR [rdi+r8*2+256]
vmovdqu64 zmm5, ZMMWORD PTR [rdi+r8*2+320]
vmovdqu64 zmm6, ZMMWORD PTR [rdi+r8*2+384]
vmovdqu64 zmm7, ZMMWORD PTR [rdi+r8*2+448]
vmovdqu64 zmm8, ZMMWORD PTR [rdi+r8*2+512]
vmovdqu64 zmm9, ZMMWORD PTR [rdi+r8*2+576]
vmovdqu64 zmm10, ZMMWORD PTR [rdi+r8*2+640]
vmovdqu64 zmm11, ZMMWORD PTR [rdi+r9*2]
vmovdqu64 zmm12, ZMMWORD PTR [rdi+r9*2+64]
vmovdqu64 zmm13, ZMMWORD PTR [rdi+r9*2+128]
vmovdqu64 zmm14, ZMMWORD PTR [rdi+r9*2+192]
vmovdqu64 zmm15, ZMMWORD PTR [rdi+r9*2+256]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+r9*2+320]
vmovdqu64 zmm17, ZMMWORD PTR [rdi+r9*2+384]
vmovdqu64 zmm18, ZMMWORD PTR [rdi+r9*2+448]
vmovdqu64 zmm19, ZMMWORD PTR [rdi+r9*2+512]
vmovdqu64 zmm20, ZMMWORD PTR [rdi+r9*2+576]
vmovdqu64 zmm21, ZMMWORD PTR [rdi+r9*2+640]
vmovdqu64 zmm28, ZMMWORD PTR [rdi+r10*2+896]
vmovdqu64 zmm29, ZMMWORD PTR [rdi+r10*2+320]
vpsrlq zmm30, zmm0, 48
vpandq zmm0, zmm0, zmm28
vpsrlq zmm31, zmm1, 47
vpandq zmm1, zmm1, zmm29
vpaddq zmm1, zmm1, zmm30
vpsrlq zmm30, zmm2, 48
vpandq zmm2, zmm2, zmm28
vpaddq zmm2, zmm2, zmm31
vpsrlq zmm31, zmm3, 47
vpandq zmm3, zmm3, zmm29
vpaddq zmm3, zmm3, zmm30
vpsrlq zmm30, zmm4, 47
vpandq zmm4, zmm4, zmm29
vpaddq zmm4, zmm4, zmm31
vpsrlq zmm31, zmm5, 48
vpandq zmm5, zmm5, zmm28
vpaddq zmm5, zmm5, zmm30
vpsrlq zmm30, zmm6, 47
vpandq zmm6, zmm6, zmm29
vpaddq zmm6, zmm6, zmm31
vpsrlq zmm31, zmm7, 47
vpandq zmm7, zmm7, zmm29
vpaddq zmm7, zmm7, zmm30
vpsrlq zmm30, zmm8, 48
vpandq zmm8, zmm8, zmm28
vpaddq zmm8, zmm8, zmm31
vpsrlq zmm31, zmm9, 47
vpandq zmm9, zmm9, zmm29
vpaddq zmm9, zmm9, zmm30
vpsrlq zmm30, zmm10, 47
vpandq zmm10, zmm10, zmm29
vpaddq zmm10, zmm10, zmm31
vpaddq zmm0, zmm0, zmm30
vmovdqu64 zmm28, ZMMWORD PTR [rdi+r10*2+896]
vmovdqu64 zmm29, ZMMWORD PTR [rdi+r10*2+320]
vpsrlq zmm30, zmm11, 48
vpandq zmm11, zmm11, zmm28
vpsrlq zmm31, zmm12, 47
vpandq zmm12, zmm12, zmm29
vpaddq zmm12, zmm12, zmm30
vpsrlq zmm30, zmm13, 48
vpandq zmm13, zmm13, zmm28
vpaddq zmm13, zmm13, zmm31
vpsrlq zmm31, zmm14, 47
vpandq zmm14, zmm14, zmm29
vpaddq zmm14, zmm14, zmm30
vpsrlq zmm30, zmm15, 47
vpandq zmm15, zmm15, zmm29
vpaddq zmm15, zmm15, zmm31
vpsrlq zmm31, zmm16, 48
vpandq zmm16, zmm16, zmm28
vpaddq zmm16, zmm16, zmm30
vpsrlq zmm30, zmm17, 47
vpandq zmm17, zmm17, zmm29
vpaddq zmm17, zmm17, zmm31
vpsrlq zmm31, zmm18, 47
vpandq zmm18, zmm18, zmm29
vpaddq zmm18, zmm18, zmm30
vpsrlq zmm30, zmm19, 48
vpandq zmm19, zmm19, zmm28
vpaddq zmm19, zmm19, zmm31
vpsrlq zmm31, zmm20, 47
vpandq zmm20, zmm20, zmm29
vpaddq zmm20, zmm20, zmm30
vpsrlq zmm30, zmm21, 47
vpandq zmm21, zmm21, zmm29
vpaddq zmm21, zmm21, zmm31
vpaddq zmm11, zmm11, zmm30
call e_vg_p521_mulk_zmm_ifma
vmovdqu64 ZMMWORD PTR [rdi+rdx*2], zmm0
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+64], zmm1
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+128], zmm2
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+192], zmm3
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+256], zmm4
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+320], zmm5
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+384], zmm6
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+448], zmm7
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+512], zmm8
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+576], zmm9
vmovdqu64 ZMMWORD PTR [rdi+rdx*2+640], zmm10
ret
.globl e_vg_p521_mul_ifma
.p2align 6
e_vg_p521_mul_ifma:
vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
vmovdqu64 ymm8, YMMWORD PTR [r8+256]
vmovdqu64 ymm9, YMMWORD PTR [r8+288]
vmovdqu64 ymm10, YMMWORD PTR [r8+320]
vmovdqu64 ymm11, YMMWORD PTR [r9]
vmovdqu64 ymm12, YMMWORD PTR [r9+32]
vmovdqu64 ymm13, YMMWORD PTR [r9+64]
vmovdqu64 ymm14, YMMWORD PTR [r9+96]
vmovdqu64 ymm15, YMMWORD PTR [r9+128]
vmovdqu64 ymm16, YMMWORD PTR [r9+160]
vmovdqu64 ymm17, YMMWORD PTR [r9+192]
vmovdqu64 ymm18, YMMWORD PTR [r9+224]
vmovdqu64 ymm19, YMMWORD PTR [r9+256]
vmovdqu64 ymm20, YMMWORD PTR [r9+288]
vmovdqu64 ymm21, YMMWORD PTR [r9+320]
call e_vg_p521_mulk_ifma
vmovdqu64 YMMWORD PTR [rdx], ymm0
vmovdqu64 YMMWORD PTR [rdx+32], ymm1
vmovdqu64 YMMWORD PTR [rdx+64], ymm2
vmovdqu64 YMMWORD PTR [rdx+96], ymm3
vmovdqu64 YMMWORD PTR [rdx+128], ymm4
vmovdqu64 YMMWORD PTR [rdx+160], ymm5
vmovdqu64 YMMWORD PTR [rdx+192], ymm6
vmovdqu64 YMMWORD PTR [rdx+224], ymm7
vmovdqu64 YMMWORD PTR [rdx+256], ymm8
vmovdqu64 YMMWORD PTR [rdx+288], ymm9
vmovdqu64 YMMWORD PTR [rdx+320], ymm10
ret
.globl e_vg_p521_mulk_ifma
.p2align 6
e_vg_p521_mulk_ifma:
vmovdqu64 ymm31, YMMWORD PTR [r10]
vpaddq ymm31, ymm11, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+32]
vpaddq ymm30, ymm19, ymm30
vmovdqu64 ymm29, YMMWORD PTR [r10+64]
vpaddq ymm29, ymm16, ymm29
vmovdqu64 ymm28, YMMWORD PTR [r10+96]
vpaddq ymm28, ymm13, ymm28
vmovdqu64 ymm27, YMMWORD PTR [r10+128]
vpaddq ymm27, ymm21, ymm27
vmovdqu64 ymm26, YMMWORD PTR [r10+160]
vpaddq ymm26, ymm18, ymm26
vmovdqu64 ymm25, YMMWORD PTR [r10+128]
vpaddq ymm25, ymm15, ymm25
vmovdqu64 ymm24, YMMWORD PTR [r10+192]
vpaddq ymm24, ymm12, ymm24
vmovdqu64 ymm23, YMMWORD PTR [r10+224]
vpaddq ymm23, ymm20, ymm23
vmovdqu64 ymm22, YMMWORD PTR [r10+256]
vpaddq ymm22, ymm17, ymm22
vmovdqu64 ymm21, YMMWORD PTR [r10+288]
vpaddq ymm21, ymm14, ymm21
vmovdqu64 ymm20, YMMWORD PTR [r10+320]
vmovdqu64 ymm19, YMMWORD PTR [r10+320]
vmovdqu64 ymm18, YMMWORD PTR [r10+320]
vmovdqu64 ymm17, YMMWORD PTR [r10+352]
vmovdqu64 ymm16, YMMWORD PTR [r10+352]
vmovdqu64 ymm15, YMMWORD PTR [r10+352]
vpaddq ymm14, ymm3, ymm3
vpaddq ymm13, ymm1, ymm1
vpaddq ymm12, ymm14, ymm13
vpsubq ymm11, ymm27, ymm21
vpmadd52luq ymm20, ymm12, ymm11
vmovdqu64 YMMWORD PTR [rdi+4736], ymm13
vpxorq ymm13, ymm13, ymm13
vpmadd52huq ymm13, ymm12, ymm11
vpmadd52luq ymm19, ymm12, ymm26
vmovdqu64 YMMWORD PTR [rdi+4768], ymm21
vpxorq ymm21, ymm21, ymm21
vpmadd52huq ymm21, ymm12, ymm26
vpaddq ymm12, ymm9, ymm5
vmovdqu64 YMMWORD PTR [rdi+4800], ymm3
vpsubq ymm3, ymm31, ymm28
vpmadd52luq ymm15, ymm12, ymm3
vmovdqu64 YMMWORD PTR [rdi+4832], ymm2
vpxorq ymm2, ymm2, ymm2
vpmadd52huq ymm2, ymm12, ymm3
vmovdqu64 YMMWORD PTR [rdi+4864], ymm12
vpaddq ymm12, ymm6, ymm6
vmovdqu64 YMMWORD PTR [rdi+4896], ymm6
vpaddq ymm6, ymm8, ymm12
vmovdqu64 YMMWORD PTR [rdi+4928], ymm25
vpsubq ymm25, ymm28, ymm22
vpmadd52luq ymm19, ymm6, ymm25
vpmadd52huq ymm21, ymm6, ymm25
vpmadd52luq ymm18, ymm6, ymm11
vmovdqu64 YMMWORD PTR [rdi+4960], ymm28
vpxorq ymm28, ymm28, ymm28
vpmadd52huq ymm28, ymm6, ymm11
vpaddq ymm1, ymm1, ymm8
vpmadd52luq ymm16, ymm1, ymm3
vmovdqu64 YMMWORD PTR [rdi+4992], ymm6
vpxorq ymm6, ymm6, ymm6
vpmadd52huq ymm6, ymm1, ymm3
vmovdqu64 YMMWORD PTR [rdi+5024], ymm22
vpsubq ymm22, ymm30, ymm27
vpmadd52luq ymm15, ymm1, ymm22
vpmadd52huq ymm2, ymm1, ymm22
vpaddq ymm9, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+5056], ymm27
vpaddq ymm27, ymm0, ymm9
vpmadd52luq ymm20, ymm27, ymm25
vpmadd52huq ymm13, ymm27, ymm25
vpmadd52luq ymm19, ymm27, ymm11
vpmadd52huq ymm21, ymm27, ymm11
vpmadd52luq ymm18, ymm27, ymm26
vpmadd52huq ymm28, ymm27, ymm26
vpaddq ymm27, ymm4, ymm0
vpmadd52luq ymm17, ymm27, ymm3
vmovdqu64 YMMWORD PTR [rdi+5088], ymm1
vpxorq ymm1, ymm1, ymm1
vpmadd52huq ymm1, ymm27, ymm3
vpmadd52luq ymm16, ymm27, ymm22
vpmadd52huq ymm6, ymm27, ymm22
vpsubq ymm3, ymm29, ymm26
vpmadd52luq ymm15, ymm27, ymm3
vpmadd52huq ymm2, ymm27, ymm3
vpaddq ymm4, ymm4, ymm4
vmovdqu64 YMMWORD PTR [rdi+5120], ymm27
vpaddq ymm27, ymm12, ymm4
vpmadd52luq ymm20, ymm27, ymm26
vpmadd52huq ymm13, ymm27, ymm26
vpaddq ymm27, ymm7, ymm14
vpmadd52luq ymm17, ymm27, ymm22
vpmadd52huq ymm1, ymm27, ymm22
vpmadd52luq ymm16, ymm27, ymm3
vpmadd52huq ymm6, ymm27, ymm3
vpaddq ymm22, ymm5, ymm14
vpmadd52luq ymm18, ymm22, ymm25
vpmadd52huq ymm28, ymm22, ymm25
vmovdqu64 YMMWORD PTR [rdi+5152], ymm9
vpaddq ymm9, ymm10, ymm12
vpmadd52luq ymm17, ymm9, ymm3
vpmadd52huq ymm1, ymm9, ymm3
vpsubq ymm3, ymm29, ymm23
vmovdqu64 YMMWORD PTR [rdi+5184], ymm29
vpsubq ymm29, ymm3, ymm26
vmovdqu64 YMMWORD PTR [rdi+5216], ymm26
vmovdqa64 ymm26, ymm20
vpmadd52luq ymm26, ymm12, ymm29
vmovdqu64 YMMWORD PTR [rdi+5248], ymm9
vmovdqa64 ymm9, ymm13
vpmadd52huq ymm9, ymm12, ymm29
vpsubq ymm12, ymm30, ymm24
vpsubq ymm11, ymm12, ymm11
vpmadd52luq ymm26, ymm14, ymm11
vpmadd52huq ymm9, ymm14, ymm11
vmovdqu64 YMMWORD PTR [rdi+5280], ymm30
vmovdqa64 ymm30, ymm19
vpmadd52luq ymm30, ymm14, ymm29
vmovdqu64 YMMWORD PTR [rdi+5312], ymm27
vmovdqa64 ymm27, ymm21
vpmadd52huq ymm27, ymm14, ymm29
vmovdqu64 ymm14, YMMWORD PTR [rdi+4928]
vmovdqu64 YMMWORD PTR [rdi+5344], ymm4
vpsubq ymm4, ymm31, ymm14
vpsubq ymm25, ymm4, ymm25
vpmadd52luq ymm26, ymm0, ymm25
vpmadd52huq ymm9, ymm0, ymm25
vpmadd52luq ymm30, ymm0, ymm11
vpmadd52huq ymm27, ymm0, ymm11
vmovdqu64 YMMWORD PTR [rdi+5376], ymm31
vmovdqa64 ymm31, ymm18
vpmadd52luq ymm31, ymm0, ymm29
vmovdqu64 YMMWORD PTR [rdi+5408], ymm22
vmovdqa64 ymm22, ymm28
vpmadd52huq ymm22, ymm0, ymm29
vpmadd52luq ymm30, ymm8, ymm25
vpmadd52huq ymm27, ymm8, ymm25
vpmadd52luq ymm31, ymm8, ymm11
vpmadd52huq ymm22, ymm8, ymm11
vpmadd52luq ymm31, ymm5, ymm25
vpmadd52huq ymm22, ymm5, ymm25
vpsubq ymm29, ymm17, ymm26
vpsubq ymm25, ymm1, ymm9
vpsubq ymm17, ymm16, ymm30
vpsubq ymm16, ymm6, ymm27
vpsubq ymm15, ymm15, ymm31
vpsubq ymm11, ymm2, ymm22
vmovdqu64 ymm6, YMMWORD PTR [rdi+4896]
vmovdqu64 ymm2, YMMWORD PTR [rdi+4832]
vpaddq ymm6, ymm6, ymm2
vpaddq ymm1, ymm6, ymm6
vpmadd52luq ymm26, ymm1, ymm23
vpmadd52huq ymm9, ymm1, ymm23
vmovdqu64 YMMWORD PTR [rdi+4896], ymm25
vpaddq ymm25, ymm2, ymm0
vpmadd52luq ymm20, ymm25, ymm4
vpmadd52huq ymm13, ymm25, ymm4
vpmadd52luq ymm19, ymm25, ymm12
vpmadd52huq ymm21, ymm25, ymm12
vpmadd52luq ymm18, ymm25, ymm3
vpmadd52huq ymm28, ymm25, ymm3
vmovdqu64 ymm25, YMMWORD PTR [rdi+4800]
vpaddq ymm25, ymm25, ymm10
vmovdqu64 YMMWORD PTR [rdi+4800], ymm29
vpaddq ymm29, ymm25, ymm25
vmovdqu64 YMMWORD PTR [rdi+5440], ymm6
vmovdqu64 ymm6, YMMWORD PTR [rdi+4768]
vmovdqu64 YMMWORD PTR [rdi+5472], ymm16
vpsubq ymm16, ymm24, ymm6
vpmadd52luq ymm26, ymm29, ymm16
vpmadd52huq ymm9, ymm29, ymm16
vpmadd52luq ymm30, ymm29, ymm23
vpmadd52huq ymm27, ymm29, ymm23
vpaddq ymm10, ymm10, ymm8
vpmadd52luq ymm19, ymm10, ymm4
vpmadd52huq ymm21, ymm10, ymm4
vpmadd52luq ymm18, ymm10, ymm12
vpmadd52huq ymm28, ymm10, ymm12
vpaddq ymm10, ymm7, ymm7
vpaddq ymm10, ymm0, ymm10
vmovdqu64 ymm0, YMMWORD PTR [rdi+5024]
vmovdqu64 YMMWORD PTR [rdi+5504], ymm17
vpsubq ymm17, ymm14, ymm0
vpmadd52luq ymm26, ymm10, ymm17
vpmadd52huq ymm9, ymm10, ymm17
vpmadd52luq ymm30, ymm10, ymm16
vpmadd52huq ymm27, ymm10, ymm16
vpmadd52luq ymm31, ymm10, ymm23
vpmadd52huq ymm22, ymm10, ymm23
vpmadd52luq ymm20, ymm12, YMMWORD PTR [rdi+5408]
vpmadd52huq ymm13, ymm12, YMMWORD PTR [rdi+5408]
vpmadd52luq ymm19, ymm3, YMMWORD PTR [rdi+5408]
vpmadd52huq ymm21, ymm3, YMMWORD PTR [rdi+5408]
vmovdqu64 ymm12, YMMWORD PTR [rdi+5344]
vpaddq ymm12, ymm8, ymm12
vpmadd52luq ymm30, ymm12, ymm17
vpmadd52huq ymm27, ymm12, ymm17
vpmadd52luq ymm31, ymm12, ymm16
vpmadd52huq ymm22, ymm12, ymm16
vpaddq ymm16, ymm7, ymm5
vpmadd52luq ymm18, ymm16, ymm4
vpmadd52huq ymm28, ymm16, ymm4
vmovdqu64 ymm16, YMMWORD PTR [rdi+4736]
vpaddq ymm16, ymm5, ymm16
vpmadd52luq ymm31, ymm16, ymm17
vpmadd52huq ymm22, ymm16, ymm17
vpmadd52luq ymm20, ymm3, YMMWORD PTR [rdi+4992]
vpmadd52huq ymm13, ymm3, YMMWORD PTR [rdi+4992]
vmovdqu64 ymm17, YMMWORD PTR [r10+384]
vmovdqu64 ymm8, YMMWORD PTR [r10+384]
vpsubq ymm18, ymm18, ymm31
vpsubq ymm28, ymm28, ymm22
vmovdqu64 ymm7, YMMWORD PTR [r10+416]
vpaddq ymm7, ymm18, ymm7
vmovdqu64 ymm18, YMMWORD PTR [rdi+5312]
vpaddq ymm5, ymm18, ymm16
vpmadd52luq ymm7, ymm5, ymm14
vpmadd52huq ymm28, ymm5, ymm14
vmovdqu64 ymm4, YMMWORD PTR [rdi+5248]
vpaddq ymm3, ymm4, ymm12
vpmadd52luq ymm7, ymm3, ymm24
vpmadd52huq ymm28, ymm3, ymm24
vmovdqu64 YMMWORD PTR [rdi+4992], ymm22
vmovdqu64 ymm22, YMMWORD PTR [rdi+5152]
vpaddq ymm22, ymm2, ymm22
vpaddq ymm2, ymm22, ymm10
vpmadd52luq ymm7, ymm2, ymm23
vpmadd52huq ymm28, ymm2, ymm23
vpaddq ymm12, ymm12, ymm1
vmovdqa64 ymm1, ymm30
vpmadd52luq ymm1, ymm12, ymm0
vmovdqu64 YMMWORD PTR [rdi+5152], ymm7
vmovdqa64 ymm7, ymm27
vpmadd52huq ymm7, ymm12, ymm0
vmovdqu64 YMMWORD PTR [rdi+4832], ymm28
vmovdqu64 ymm28, YMMWORD PTR [rdi+4864]
vmovdqu64 YMMWORD PTR [rdi+4736], ymm31
vpaddq ymm31, ymm28, ymm28
vpaddq ymm31, ymm10, ymm31
vpmadd52luq ymm1, ymm31, ymm6
vpmadd52huq ymm7, ymm31, ymm6
vpaddq ymm28, ymm28, ymm18
vpmadd52luq ymm15, ymm28, YMMWORD PTR [rdi+4960]
vpmadd52huq ymm11, ymm28, YMMWORD PTR [rdi+4960]
vmovdqu64 ymm18, YMMWORD PTR [rdi+5088]
vpaddq ymm10, ymm18, ymm4
vpmadd52luq ymm15, ymm10, YMMWORD PTR [rdi+5056]
vpmadd52huq ymm11, ymm10, YMMWORD PTR [rdi+5056]
vmovdqu64 ymm4, YMMWORD PTR [rdi+5120]
vpaddq ymm22, ymm4, ymm22
vpmadd52luq ymm15, ymm22, YMMWORD PTR [rdi+5216]
vpmadd52huq ymm11, ymm22, YMMWORD PTR [rdi+5216]
vpsubq ymm30, ymm19, ymm30
vpsubq ymm27, ymm21, ymm27
vmovdqu64 YMMWORD PTR [rdi+5248], ymm15
vmovdqu64 ymm15, YMMWORD PTR [r10+416]
vpaddq ymm15, ymm30, ymm15
vpmadd52luq ymm15, ymm3, ymm14
vpmadd52huq ymm27, ymm3, ymm14
vpmadd52luq ymm15, ymm2, ymm24
vpmadd52huq ymm27, ymm2, ymm24
vpaddq ymm30, ymm16, ymm29
vpmadd52luq ymm15, ymm30, ymm23
vpmadd52huq ymm27, ymm30, ymm23
vmovdqa64 ymm29, ymm26
vpmadd52luq ymm29, ymm31, ymm0
vmovdqa64 ymm16, ymm9
vpmadd52huq ymm16, ymm31, ymm0
vpaddq ymm31, ymm25, ymm18
vpaddq ymm25, ymm31, ymm31
vpmadd52luq ymm29, ymm25, ymm6
vpmadd52huq ymm16, ymm25, ymm6
vpsubq ymm25, ymm8, ymm19
vpxorq ymm19, ymm19, ymm19
vpsubq ymm21, ymm19, ymm21
vmovdqu64 ymm19, YMMWORD PTR [rdi+5504]
vpsubq ymm25, ymm25, ymm19
vmovdqu64 ymm18, YMMWORD PTR [rdi+5472]
vpsubq ymm21, ymm21, ymm18
vpmadd52luq ymm19, ymm10, YMMWORD PTR [rdi+4960]
vpmadd52huq ymm18, ymm10, YMMWORD PTR [rdi+4960]
vpmadd52luq ymm19, ymm22, YMMWORD PTR [rdi+5056]
vpmadd52huq ymm18, ymm22, YMMWORD PTR [rdi+5056]
vpmadd52luq ymm19, ymm5, YMMWORD PTR [rdi+5216]
vpmadd52huq ymm18, ymm5, YMMWORD PTR [rdi+5216]
vpsubq ymm26, ymm20, ymm26
vpsubq ymm9, ymm13, ymm9
vmovdqu64 ymm8, YMMWORD PTR [r10+320]
vpaddq ymm8, ymm26, ymm8
vpmadd52luq ymm8, ymm2, ymm14
vpmadd52huq ymm9, ymm2, ymm14
vpmadd52luq ymm8, ymm30, ymm24
vpmadd52huq ymm9, ymm30, ymm24
vpmadd52luq ymm8, ymm12, ymm23
vpmadd52huq ymm9, ymm12, ymm23
vpmadd52luq ymm25, ymm31, YMMWORD PTR [rdi+5376]
vpmadd52huq ymm21, ymm31, YMMWORD PTR [rdi+5376]
vmovdqu64 ymm31, YMMWORD PTR [rdi+5440]
vpaddq ymm31, ymm31, ymm4
vpmadd52luq ymm25, ymm31, YMMWORD PTR [rdi+5280]
vpmadd52huq ymm21, ymm31, YMMWORD PTR [rdi+5280]
vpmadd52luq ymm25, ymm28, YMMWORD PTR [rdi+5184]
vpmadd52huq ymm21, ymm28, YMMWORD PTR [rdi+5184]
vpsubq ymm26, ymm17, ymm20
vpxorq ymm24, ymm24, ymm24
vpsubq ymm24, ymm24, ymm13
vmovdqu64 ymm23, YMMWORD PTR [rdi+4800]
vpsubq ymm26, ymm26, ymm23
vmovdqu64 ymm20, YMMWORD PTR [rdi+4896]
vpsubq ymm24, ymm24, ymm20
vpmadd52luq ymm23, ymm22, YMMWORD PTR [rdi+4960]
vpmadd52huq ymm20, ymm22, YMMWORD PTR [rdi+4960]
vpmadd52luq ymm23, ymm5, YMMWORD PTR [rdi+5056]
vpmadd52huq ymm20, ymm5, YMMWORD PTR [rdi+5056]
vpmadd52luq ymm23, ymm3, YMMWORD PTR [rdi+5216]
vpmadd52huq ymm20, ymm3, YMMWORD PTR [rdi+5216]
vmovdqu64 ymm22, YMMWORD PTR [rdi+4736]
vpmadd52luq ymm22, ymm30, ymm0
vmovdqu64 ymm17, YMMWORD PTR [rdi+4992]
vpmadd52huq ymm17, ymm30, ymm0
vpmadd52luq ymm22, ymm12, ymm6
vpmadd52huq ymm17, ymm12, ymm6
vpmadd52luq ymm26, ymm31, YMMWORD PTR [rdi+5376]
vpmadd52huq ymm24, ymm31, YMMWORD PTR [rdi+5376]
vpmadd52luq ymm26, ymm28, YMMWORD PTR [rdi+5280]
vpmadd52huq ymm24, ymm28, YMMWORD PTR [rdi+5280]
vpmadd52luq ymm26, ymm10, YMMWORD PTR [rdi+5184]
vpmadd52huq ymm24, ymm10, YMMWORD PTR [rdi+5184]
vpsllq ymm31, ymm27, 5
vpaddq ymm31, ymm29, ymm31
vmovdqu64 ymm30, YMMWORD PTR [rdi+4832]
vpsllq ymm30, ymm30, 5
vpaddq ymm30, ymm1, ymm30
vpsllq ymm29, ymm20, 5
vpaddq ymm29, ymm22, ymm29
vpsllq ymm28, ymm18, 5
vpaddq ymm28, ymm8, ymm28
vpsllq ymm27, ymm11, 5
vpaddq ymm27, ymm15, ymm27
vpsllq ymm24, ymm24, 5
vmovdqu64 ymm22, YMMWORD PTR [rdi+5152]
vpaddq ymm24, ymm22, ymm24
vpsllq ymm22, ymm21, 5
vpaddq ymm23, ymm23, ymm22
vpsllq ymm22, ymm16, 4
vpaddq ymm22, ymm19, ymm22
vpsllq ymm21, ymm7, 4
vmovdqu64 ymm20, YMMWORD PTR [rdi+5248]
vpaddq ymm21, ymm20, ymm21
vpsllq ymm20, ymm17, 4
vpaddq ymm26, ymm26, ymm20
vpsllq ymm20, ymm9, 4
vpaddq ymm25, ymm25, ymm20
vmovdqu64 ymm20, YMMWORD PTR [r10+448]
vpandq ymm20, ymm31, ymm20
vpsrlq ymm19, ymm27, 47
vpaddq ymm0, ymm20, ymm19
vmovdqu64 ymm20, YMMWORD PTR [r10+448]
vpandq ymm20, ymm30, ymm20
vpsrlq ymm19, ymm24, 47
vpaddq ymm8, ymm20, ymm19
vmovdqu64 ymm20, YMMWORD PTR [r10+448]
vpandq ymm20, ymm29, ymm20
vpsrlq ymm19, ymm23, 47
vpaddq ymm5, ymm20, ymm19
vmovdqu64 ymm20, YMMWORD PTR [r10+448]
vpandq ymm20, ymm28, ymm20
vpsrlq ymm19, ymm22, 47
vpaddq ymm2, ymm20, ymm19
vmovdqu64 ymm20, YMMWORD PTR [r10+160]
vpandq ymm20, ymm27, ymm20
vpsrlq ymm27, ymm21, 47
vpaddq ymm10, ymm20, ymm27
vmovdqu64 ymm27, YMMWORD PTR [r10+160]
vpandq ymm27, ymm24, ymm27
vpsrlq ymm24, ymm26, 47
vpaddq ymm7, ymm27, ymm24
vmovdqu64 ymm27, YMMWORD PTR [r10+160]
vpandq ymm27, ymm23, ymm27
vpsrlq ymm24, ymm25, 47
vpaddq ymm4, ymm27, ymm24
vmovdqu64 ymm27, YMMWORD PTR [r10+160]
vpandq ymm27, ymm22, ymm27
vpsrlq ymm31, ymm31, 48
vpaddq ymm1, ymm27, ymm31
vmovdqu64 ymm31, YMMWORD PTR [r10+160]
vpandq ymm31, ymm21, ymm31
vpsrlq ymm30, ymm30, 48
vpaddq ymm9, ymm31, ymm30
vmovdqu64 ymm31, YMMWORD PTR [r10+160]
vpandq ymm31, ymm26, ymm31
vpsrlq ymm30, ymm29, 48
vpaddq ymm6, ymm31, ymm30
vmovdqu64 ymm31, YMMWORD PTR [r10+160]
vpandq ymm31, ymm25, ymm31
vpsrlq ymm30, ymm28, 48
vpaddq ymm3, ymm31, ymm30
ret
.globl e_vg_p521_sub2_ifma
.p2align 6
e_vg_p521_sub2_ifma:
vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
vmovdqu64 ymm8, YMMWORD PTR [r8+256]
vmovdqu64 ymm9, YMMWORD PTR [r8+288]
vmovdqu64 ymm10, YMMWORD PTR [r8+320]
vmovdqu64 ymm11, YMMWORD PTR [r9]
vmovdqu64 ymm12, YMMWORD PTR [r9+32]
vmovdqu64 ymm13, YMMWORD PTR [r9+64]
vmovdqu64 ymm14, YMMWORD PTR [r9+96]
vmovdqu64 ymm15, YMMWORD PTR [r9+128]
vmovdqu64 ymm16, YMMWORD PTR [r9+160]
vmovdqu64 ymm17, YMMWORD PTR [r9+192]
vmovdqu64 ymm18, YMMWORD PTR [r9+224]
vmovdqu64 ymm19, YMMWORD PTR [r9+256]
vmovdqu64 ymm20, YMMWORD PTR [r9+288]
vmovdqu64 ymm21, YMMWORD PTR [r9+320]
vpsubq ymm11, ymm11, ymm0
vpbroadcastq ymm22, QWORD PTR [rdi+3328]
vpsllq ymm22, ymm22, 1
vpaddq ymm11, ymm11, ymm22
vpsubq ymm12, ymm12, ymm1
vpbroadcastq ymm22, QWORD PTR [rdi+3360]
vpsllq ymm22, ymm22, 1
vpaddq ymm12, ymm12, ymm22
vpsubq ymm13, ymm13, ymm2
vpbroadcastq ymm22, QWORD PTR [rdi+3392]
vpsllq ymm22, ymm22, 1
vpaddq ymm13, ymm13, ymm22
vpsubq ymm14, ymm14, ymm3
vpbroadcastq ymm22, QWORD PTR [rdi+3424]
vpsllq ymm22, ymm22, 1
vpaddq ymm14, ymm14, ymm22
vpsubq ymm15, ymm15, ymm4
vpbroadcastq ymm22, QWORD PTR [rdi+3456]
vpsllq ymm22, ymm22, 1
vpaddq ymm15, ymm15, ymm22
vpsubq ymm16, ymm16, ymm5
vpbroadcastq ymm22, QWORD PTR [rdi+3488]
vpsllq ymm22, ymm22, 1
vpaddq ymm16, ymm16, ymm22
vpsubq ymm17, ymm17, ymm6
vpbroadcastq ymm22, QWORD PTR [rdi+3520]
vpsllq ymm22, ymm22, 1
vpaddq ymm17, ymm17, ymm22
vpsubq ymm18, ymm18, ymm7
vpbroadcastq ymm22, QWORD PTR [rdi+3552]
vpsllq ymm22, ymm22, 1
vpaddq ymm18, ymm18, ymm22
vpsubq ymm19, ymm19, ymm8
vpbroadcastq ymm22, QWORD PTR [rdi+3584]
vpsllq ymm22, ymm22, 1
vpaddq ymm19, ymm19, ymm22
vpsubq ymm20, ymm20, ymm9
vpbroadcastq ymm22, QWORD PTR [rdi+3616]
vpsllq ymm22, ymm22, 1
vpaddq ymm20, ymm20, ymm22
vpsubq ymm21, ymm21, ymm10
vpbroadcastq ymm22, QWORD PTR [rdi+3648]
vpsllq ymm22, ymm22, 1
vpaddq ymm21, ymm21, ymm22
vmovdqu64 YMMWORD PTR [rdx], ymm11
vmovdqu64 YMMWORD PTR [rdx+32], ymm12
vmovdqu64 YMMWORD PTR [rdx+64], ymm13
vmovdqu64 YMMWORD PTR [rdx+96], ymm14
vmovdqu64 YMMWORD PTR [rdx+128], ymm15
vmovdqu64 YMMWORD PTR [rdx+160], ymm16
vmovdqu64 YMMWORD PTR [rdx+192], ymm17
vmovdqu64 YMMWORD PTR [rdx+224], ymm18
vmovdqu64 YMMWORD PTR [rdx+256], ymm19
vmovdqu64 YMMWORD PTR [rdx+288], ymm20
vmovdqu64 YMMWORD PTR [rdx+320], ymm21
ret
.globl e_vg_p521_mul_ca_ifma
.p2align 6
e_vg_p521_mul_ca_ifma:
vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
vmovdqu64 ymm8, YMMWORD PTR [r8+256]
vmovdqu64 ymm9, YMMWORD PTR [r8+288]
vmovdqu64 ymm10, YMMWORD PTR [r8+320]
vmovdqu64 ymm11, YMMWORD PTR [r9]
vmovdqu64 ymm12, YMMWORD PTR [r9+32]
vmovdqu64 ymm13, YMMWORD PTR [r9+64]
vmovdqu64 ymm14, YMMWORD PTR [r9+96]
vmovdqu64 ymm15, YMMWORD PTR [r9+128]
vmovdqu64 ymm16, YMMWORD PTR [r9+160]
vmovdqu64 ymm17, YMMWORD PTR [r9+192]
vmovdqu64 ymm18, YMMWORD PTR [r9+224]
vmovdqu64 ymm19, YMMWORD PTR [r9+256]
vmovdqu64 ymm20, YMMWORD PTR [r9+288]
vmovdqu64 ymm21, YMMWORD PTR [r9+320]
vmovdqu64 ymm28, YMMWORD PTR [r10+448]
vmovdqu64 ymm29, YMMWORD PTR [r10+160]
vpsrlq ymm30, ymm0, 48
vpandq ymm0, ymm0, ymm28
vpsrlq ymm31, ymm1, 47
vpandq ymm1, ymm1, ymm29
vpaddq ymm1, ymm1, ymm30
vpsrlq ymm30, ymm2, 48
vpandq ymm2, ymm2, ymm28
vpaddq ymm2, ymm2, ymm31
vpsrlq ymm31, ymm3, 47
vpandq ymm3, ymm3, ymm29
vpaddq ymm3, ymm3, ymm30
vpsrlq ymm30, ymm4, 47
vpandq ymm4, ymm4, ymm29
vpaddq ymm4, ymm4, ymm31
vpsrlq ymm31, ymm5, 48
vpandq ymm5, ymm5, ymm28
vpaddq ymm5, ymm5, ymm30
vpsrlq ymm30, ymm6, 47
vpandq ymm6, ymm6, ymm29
vpaddq ymm6, ymm6, ymm31
vpsrlq ymm31, ymm7, 47
vpandq ymm7, ymm7, ymm29
vpaddq ymm7, ymm7, ymm30
vpsrlq ymm30, ymm8, 48
vpandq ymm8, ymm8, ymm28
vpaddq ymm8, ymm8, ymm31
vpsrlq ymm31, ymm9, 47
vpandq ymm9, ymm9, ymm29
vpaddq ymm9, ymm9, ymm30
vpsrlq ymm30, ymm10, 47
vpandq ymm10, ymm10, ymm29
vpaddq ymm10, ymm10, ymm31
vpaddq ymm0, ymm0, ymm30
call e_vg_p521_mulk_ifma
vmovdqu64 YMMWORD PTR [rdx], ymm0
vmovdqu64 YMMWORD PTR [rdx+32], ymm1
vmovdqu64 YMMWORD PTR [rdx+64], ymm2
vmovdqu64 YMMWORD PTR [rdx+96], ymm3
vmovdqu64 YMMWORD PTR [rdx+128], ymm4
vmovdqu64 YMMWORD PTR [rdx+160], ymm5
vmovdqu64 YMMWORD PTR [rdx+192], ymm6
vmovdqu64 YMMWORD PTR [rdx+224], ymm7
vmovdqu64 YMMWORD PTR [rdx+256], ymm8
vmovdqu64 YMMWORD PTR [rdx+288], ymm9
vmovdqu64 YMMWORD PTR [rdx+320], ymm10
ret
.globl e_vg_p521_add_ifma
.p2align 6
e_vg_p521_add_ifma:
vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
vmovdqu64 ymm8, YMMWORD PTR [r8+256]
vmovdqu64 ymm9, YMMWORD PTR [r8+288]
vmovdqu64 ymm10, YMMWORD PTR [r8+320]
vmovdqu64 ymm11, YMMWORD PTR [r9]
vmovdqu64 ymm12, YMMWORD PTR [r9+32]
vmovdqu64 ymm13, YMMWORD PTR [r9+64]
vmovdqu64 ymm14, YMMWORD PTR [r9+96]
vmovdqu64 ymm15, YMMWORD PTR [r9+128]
vmovdqu64 ymm16, YMMWORD PTR [r9+160]
vmovdqu64 ymm17, YMMWORD PTR [r9+192]
vmovdqu64 ymm18, YMMWORD PTR [r9+224]
vmovdqu64 ymm19, YMMWORD PTR [r9+256]
vmovdqu64 ymm20, YMMWORD PTR [r9+288]
vmovdqu64 ymm21, YMMWORD PTR [r9+320]
vpaddq ymm11, ymm11, ymm0
vpaddq ymm12, ymm12, ymm1
vpaddq ymm13, ymm13, ymm2
vpaddq ymm14, ymm14, ymm3
vpaddq ymm15, ymm15, ymm4
vpaddq ymm16, ymm16, ymm5
vpaddq ymm17, ymm17, ymm6
vpaddq ymm18, ymm18, ymm7
vpaddq ymm19, ymm19, ymm8
vpaddq ymm20, ymm20, ymm9
vpaddq ymm21, ymm21, ymm10
vmovdqu64 YMMWORD PTR [rdx], ymm11
vmovdqu64 YMMWORD PTR [rdx+32], ymm12
vmovdqu64 YMMWORD PTR [rdx+64], ymm13
vmovdqu64 YMMWORD PTR [rdx+96], ymm14
vmovdqu64 YMMWORD PTR [rdx+128], ymm15
vmovdqu64 YMMWORD PTR [rdx+160], ymm16
vmovdqu64 YMMWORD PTR [rdx+192], ymm17
vmovdqu64 YMMWORD PTR [rdx+224], ymm18
vmovdqu64 YMMWORD PTR [rdx+256], ymm19
vmovdqu64 YMMWORD PTR [rdx+288], ymm20
vmovdqu64 YMMWORD PTR [rdx+320], ymm21
ret
.globl e_vg_p521_dsub_ifma
.p2align 6
e_vg_p521_dsub_ifma:
vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
vmovdqu64 ymm8, YMMWORD PTR [r8+256]
vmovdqu64 ymm9, YMMWORD PTR [r8+288]
vmovdqu64 ymm10, YMMWORD PTR [r8+320]
vmovdqu64 ymm11, YMMWORD PTR [r9]
vmovdqu64 ymm12, YMMWORD PTR [r9+32]
vmovdqu64 ymm13, YMMWORD PTR [r9+64]
vmovdqu64 ymm14, YMMWORD PTR [r9+96]
vmovdqu64 ymm15, YMMWORD PTR [r9+128]
vmovdqu64 ymm16, YMMWORD PTR [r9+160]
vmovdqu64 ymm17, YMMWORD PTR [r9+192]
vmovdqu64 ymm18, YMMWORD PTR [r9+224]
vmovdqu64 ymm19, YMMWORD PTR [r9+256]
vmovdqu64 ymm20, YMMWORD PTR [r9+288]
vmovdqu64 ymm21, YMMWORD PTR [r9+320]
vpsllq ymm11, ymm11, 1
vpsubq ymm11, ymm11, ymm0
vpsllq ymm12, ymm12, 1
vpsubq ymm12, ymm12, ymm1
vpsllq ymm13, ymm13, 1
vpsubq ymm13, ymm13, ymm2
vpsllq ymm14, ymm14, 1
vpsubq ymm14, ymm14, ymm3
vpsllq ymm15, ymm15, 1
vpsubq ymm15, ymm15, ymm4
vpsllq ymm16, ymm16, 1
vpsubq ymm16, ymm16, ymm5
vpsllq ymm17, ymm17, 1
vpsubq ymm17, ymm17, ymm6
vpsllq ymm18, ymm18, 1
vpsubq ymm18, ymm18, ymm7
vpsllq ymm19, ymm19, 1
vpsubq ymm19, ymm19, ymm8
vpsllq ymm20, ymm20, 1
vpsubq ymm20, ymm20, ymm9
vpsllq ymm21, ymm21, 1
vpsubq ymm21, ymm21, ymm10
vmovdqu64 YMMWORD PTR [rdx], ymm11
vmovdqu64 YMMWORD PTR [rdx+32], ymm12
vmovdqu64 YMMWORD PTR [rdx+64], ymm13
vmovdqu64 YMMWORD PTR [rdx+96], ymm14
vmovdqu64 YMMWORD PTR [rdx+128], ymm15
vmovdqu64 YMMWORD PTR [rdx+160], ymm16
vmovdqu64 YMMWORD PTR [rdx+192], ymm17
vmovdqu64 YMMWORD PTR [rdx+224], ymm18
vmovdqu64 YMMWORD PTR [rdx+256], ymm19
vmovdqu64 YMMWORD PTR [rdx+288], ymm20
vmovdqu64 YMMWORD PTR [rdx+320], ymm21
ret
.globl e_vg_p521_mul_cb_ifma
.p2align 6
e_vg_p521_mul_cb_ifma:
vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
vmovdqu64 ymm8, YMMWORD PTR [r8+256]
vmovdqu64 ymm9, YMMWORD PTR [r8+288]
vmovdqu64 ymm10, YMMWORD PTR [r8+320]
vmovdqu64 ymm11, YMMWORD PTR [r9]
vmovdqu64 ymm12, YMMWORD PTR [r9+32]
vmovdqu64 ymm13, YMMWORD PTR [r9+64]
vmovdqu64 ymm14, YMMWORD PTR [r9+96]
vmovdqu64 ymm15, YMMWORD PTR [r9+128]
vmovdqu64 ymm16, YMMWORD PTR [r9+160]
vmovdqu64 ymm17, YMMWORD PTR [r9+192]
vmovdqu64 ymm18, YMMWORD PTR [r9+224]
vmovdqu64 ymm19, YMMWORD PTR [r9+256]
vmovdqu64 ymm20, YMMWORD PTR [r9+288]
vmovdqu64 ymm21, YMMWORD PTR [r9+320]
vmovdqu64 ymm28, YMMWORD PTR [r10+448]
vmovdqu64 ymm29, YMMWORD PTR [r10+160]
vpsrlq ymm30, ymm11, 48
vpandq ymm11, ymm11, ymm28
vpsrlq ymm31, ymm12, 47
vpandq ymm12, ymm12, ymm29
vpaddq ymm12, ymm12, ymm30
vpsrlq ymm30, ymm13, 48
vpandq ymm13, ymm13, ymm28
vpaddq ymm13, ymm13, ymm31
vpsrlq ymm31, ymm14, 47
vpandq ymm14, ymm14, ymm29
vpaddq ymm14, ymm14, ymm30
vpsrlq ymm30, ymm15, 47
vpandq ymm15, ymm15, ymm29
vpaddq ymm15, ymm15, ymm31
vpsrlq ymm31, ymm16, 48
vpandq ymm16, ymm16, ymm28
vpaddq ymm16, ymm16, ymm30
vpsrlq ymm30, ymm17, 47
vpandq ymm17, ymm17, ymm29
vpaddq ymm17, ymm17, ymm31
vpsrlq ymm31, ymm18, 47
vpandq ymm18, ymm18, ymm29
vpaddq ymm18, ymm18, ymm30
vpsrlq ymm30, ymm19, 48
vpandq ymm19, ymm19, ymm28
vpaddq ymm19, ymm19, ymm31
vpsrlq ymm31, ymm20, 47
vpandq ymm20, ymm20, ymm29
vpaddq ymm20, ymm20, ymm30
vpsrlq ymm30, ymm21, 47
vpandq ymm21, ymm21, ymm29
vpaddq ymm21, ymm21, ymm31
vpaddq ymm11, ymm11, ymm30
call e_vg_p521_mulk_ifma
vmovdqu64 YMMWORD PTR [rdx], ymm0
vmovdqu64 YMMWORD PTR [rdx+32], ymm1
vmovdqu64 YMMWORD PTR [rdx+64], ymm2
vmovdqu64 YMMWORD PTR [rdx+96], ymm3
vmovdqu64 YMMWORD PTR [rdx+128], ymm4
vmovdqu64 YMMWORD PTR [rdx+160], ymm5
vmovdqu64 YMMWORD PTR [rdx+192], ymm6
vmovdqu64 YMMWORD PTR [rdx+224], ymm7
vmovdqu64 YMMWORD PTR [rdx+256], ymm8
vmovdqu64 YMMWORD PTR [rdx+288], ymm9
vmovdqu64 YMMWORD PTR [rdx+320], ymm10
ret
.globl e_vg_p521_sub3_ifma
.p2align 6
e_vg_p521_sub3_ifma:
vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
vmovdqu64 ymm8, YMMWORD PTR [r8+256]
vmovdqu64 ymm9, YMMWORD PTR [r8+288]
vmovdqu64 ymm10, YMMWORD PTR [r8+320]
vmovdqu64 ymm11, YMMWORD PTR [r9]
vmovdqu64 ymm12, YMMWORD PTR [r9+32]
vmovdqu64 ymm13, YMMWORD PTR [r9+64]
vmovdqu64 ymm14, YMMWORD PTR [r9+96]
vmovdqu64 ymm15, YMMWORD PTR [r9+128]
vmovdqu64 ymm16, YMMWORD PTR [r9+160]
vmovdqu64 ymm17, YMMWORD PTR [r9+192]
vmovdqu64 ymm18, YMMWORD PTR [r9+224]
vmovdqu64 ymm19, YMMWORD PTR [r9+256]
vmovdqu64 ymm20, YMMWORD PTR [r9+288]
vmovdqu64 ymm21, YMMWORD PTR [r9+320]
vpsubq ymm11, ymm11, ymm0
vpbroadcastq ymm22, QWORD PTR [rdi+3328]
vpaddq ymm11, ymm11, ymm22
vpsllq ymm22, ymm22, 1
vpaddq ymm11, ymm11, ymm22
vpsubq ymm12, ymm12, ymm1
vpbroadcastq ymm22, QWORD PTR [rdi+3360]
vpaddq ymm12, ymm12, ymm22
vpsllq ymm22, ymm22, 1
vpaddq ymm12, ymm12, ymm22
vpsubq ymm13, ymm13, ymm2
vpbroadcastq ymm22, QWORD PTR [rdi+3392]
vpaddq ymm13, ymm13, ymm22
vpsllq ymm22, ymm22, 1
vpaddq ymm13, ymm13, ymm22
vpsubq ymm14, ymm14, ymm3
vpbroadcastq ymm22, QWORD PTR [rdi+3424]
vpaddq ymm14, ymm14, ymm22
vpsllq ymm22, ymm22, 1
vpaddq ymm14, ymm14, ymm22
vpsubq ymm15, ymm15, ymm4
vpbroadcastq ymm22, QWORD PTR [rdi+3456]
vpaddq ymm15, ymm15, ymm22
vpsllq ymm22, ymm22, 1
vpaddq ymm15, ymm15, ymm22
vpsubq ymm16, ymm16, ymm5
vpbroadcastq ymm22, QWORD PTR [rdi+3488]
vpaddq ymm16, ymm16, ymm22
vpsllq ymm22, ymm22, 1
vpaddq ymm16, ymm16, ymm22
vpsubq ymm17, ymm17, ymm6
vpbroadcastq ymm22, QWORD PTR [rdi+3520]
vpaddq ymm17, ymm17, ymm22
vpsllq ymm22, ymm22, 1
vpaddq ymm17, ymm17, ymm22
vpsubq ymm18, ymm18, ymm7
vpbroadcastq ymm22, QWORD PTR [rdi+3552]
vpaddq ymm18, ymm18, ymm22
vpsllq ymm22, ymm22, 1
vpaddq ymm18, ymm18, ymm22
vpsubq ymm19, ymm19, ymm8
vpbroadcastq ymm22, QWORD PTR [rdi+3584]
vpaddq ymm19, ymm19, ymm22
vpsllq ymm22, ymm22, 1
vpaddq ymm19, ymm19, ymm22
vpsubq ymm20, ymm20, ymm9
vpbroadcastq ymm22, QWORD PTR [rdi+3616]
vpaddq ymm20, ymm20, ymm22
vpsllq ymm22, ymm22, 1
vpaddq ymm20, ymm20, ymm22
vpsubq ymm21, ymm21, ymm10
vpbroadcastq ymm22, QWORD PTR [rdi+3648]
vpaddq ymm21, ymm21, ymm22
vpsllq ymm22, ymm22, 1
vpaddq ymm21, ymm21, ymm22
vmovdqu64 YMMWORD PTR [rdx], ymm11
vmovdqu64 YMMWORD PTR [rdx+32], ymm12
vmovdqu64 YMMWORD PTR [rdx+64], ymm13
vmovdqu64 YMMWORD PTR [rdx+96], ymm14
vmovdqu64 YMMWORD PTR [rdx+128], ymm15
vmovdqu64 YMMWORD PTR [rdx+160], ymm16
vmovdqu64 YMMWORD PTR [rdx+192], ymm17
vmovdqu64 YMMWORD PTR [rdx+224], ymm18
vmovdqu64 YMMWORD PTR [rdx+256], ymm19
vmovdqu64 YMMWORD PTR [rdx+288], ymm20
vmovdqu64 YMMWORD PTR [rdx+320], ymm21
ret
.globl e_vg_p521_mul_ca_cb_ifma
.p2align 6
e_vg_p521_mul_ca_cb_ifma:
vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
vmovdqu64 ymm8, YMMWORD PTR [r8+256]
vmovdqu64 ymm9, YMMWORD PTR [r8+288]
vmovdqu64 ymm10, YMMWORD PTR [r8+320]
vmovdqu64 ymm11, YMMWORD PTR [r9]
vmovdqu64 ymm12, YMMWORD PTR [r9+32]
vmovdqu64 ymm13, YMMWORD PTR [r9+64]
vmovdqu64 ymm14, YMMWORD PTR [r9+96]
vmovdqu64 ymm15, YMMWORD PTR [r9+128]
vmovdqu64 ymm16, YMMWORD PTR [r9+160]
vmovdqu64 ymm17, YMMWORD PTR [r9+192]
vmovdqu64 ymm18, YMMWORD PTR [r9+224]
vmovdqu64 ymm19, YMMWORD PTR [r9+256]
vmovdqu64 ymm20, YMMWORD PTR [r9+288]
vmovdqu64 ymm21, YMMWORD PTR [r9+320]
vmovdqu64 ymm28, YMMWORD PTR [r10+448]
vmovdqu64 ymm29, YMMWORD PTR [r10+160]
vpsrlq ymm30, ymm0, 48
vpandq ymm0, ymm0, ymm28
vpsrlq ymm31, ymm1, 47
vpandq ymm1, ymm1, ymm29
vpaddq ymm1, ymm1, ymm30
vpsrlq ymm30, ymm2, 48
vpandq ymm2, ymm2, ymm28
vpaddq ymm2, ymm2, ymm31
vpsrlq ymm31, ymm3, 47
vpandq ymm3, ymm3, ymm29
vpaddq ymm3, ymm3, ymm30
vpsrlq ymm30, ymm4, 47
vpandq ymm4, ymm4, ymm29
vpaddq ymm4, ymm4, ymm31
vpsrlq ymm31, ymm5, 48
vpandq ymm5, ymm5, ymm28
vpaddq ymm5, ymm5, ymm30
vpsrlq ymm30, ymm6, 47
vpandq ymm6, ymm6, ymm29
vpaddq ymm6, ymm6, ymm31
vpsrlq ymm31, ymm7, 47
vpandq ymm7, ymm7, ymm29
vpaddq ymm7, ymm7, ymm30
vpsrlq ymm30, ymm8, 48
vpandq ymm8, ymm8, ymm28
vpaddq ymm8, ymm8, ymm31
vpsrlq ymm31, ymm9, 47
vpandq ymm9, ymm9, ymm29
vpaddq ymm9, ymm9, ymm30
vpsrlq ymm30, ymm10, 47
vpandq ymm10, ymm10, ymm29
vpaddq ymm10, ymm10, ymm31
vpaddq ymm0, ymm0, ymm30
vmovdqu64 ymm28, YMMWORD PTR [r10+448]
vmovdqu64 ymm29, YMMWORD PTR [r10+160]
vpsrlq ymm30, ymm11, 48
vpandq ymm11, ymm11, ymm28
vpsrlq ymm31, ymm12, 47
vpandq ymm12, ymm12, ymm29
vpaddq ymm12, ymm12, ymm30
vpsrlq ymm30, ymm13, 48
vpandq ymm13, ymm13, ymm28
vpaddq ymm13, ymm13, ymm31
vpsrlq ymm31, ymm14, 47
vpandq ymm14, ymm14, ymm29
vpaddq ymm14, ymm14, ymm30
vpsrlq ymm30, ymm15, 47
vpandq ymm15, ymm15, ymm29
vpaddq ymm15, ymm15, ymm31
vpsrlq ymm31, ymm16, 48
vpandq ymm16, ymm16, ymm28
vpaddq ymm16, ymm16, ymm30
vpsrlq ymm30, ymm17, 47
vpandq ymm17, ymm17, ymm29
vpaddq ymm17, ymm17, ymm31
vpsrlq ymm31, ymm18, 47
vpandq ymm18, ymm18, ymm29
vpaddq ymm18, ymm18, ymm30
vpsrlq ymm30, ymm19, 48
vpandq ymm19, ymm19, ymm28
vpaddq ymm19, ymm19, ymm31
vpsrlq ymm31, ymm20, 47
vpandq ymm20, ymm20, ymm29
vpaddq ymm20, ymm20, ymm30
vpsrlq ymm30, ymm21, 47
vpandq ymm21, ymm21, ymm29
vpaddq ymm21, ymm21, ymm31
vpaddq ymm11, ymm11, ymm30
call e_vg_p521_mulk_ifma
vmovdqu64 YMMWORD PTR [rdx], ymm0
vmovdqu64 YMMWORD PTR [rdx+32], ymm1
vmovdqu64 YMMWORD PTR [rdx+64], ymm2
vmovdqu64 YMMWORD PTR [rdx+96], ymm3
vmovdqu64 YMMWORD PTR [rdx+128], ymm4
vmovdqu64 YMMWORD PTR [rdx+160], ymm5
vmovdqu64 YMMWORD PTR [rdx+192], ymm6
vmovdqu64 YMMWORD PTR [rdx+224], ymm7
vmovdqu64 YMMWORD PTR [rdx+256], ymm8
vmovdqu64 YMMWORD PTR [rdx+288], ymm9
vmovdqu64 YMMWORD PTR [rdx+320], ymm10
ret
.globl e_vg_p521_carry_r_ifma
.p2align 6
e_vg_p521_carry_r_ifma:
vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
vmovdqu64 ymm8, YMMWORD PTR [r8+256]
vmovdqu64 ymm9, YMMWORD PTR [r8+288]
vmovdqu64 ymm10, YMMWORD PTR [r8+320]
vmovdqu64 ymm28, YMMWORD PTR [r10+448]
vmovdqu64 ymm29, YMMWORD PTR [r10+160]
vpsrlq ymm30, ymm0, 48
vpandq ymm0, ymm0, ymm28
vpsrlq ymm31, ymm1, 47
vpandq ymm1, ymm1, ymm29
vpaddq ymm1, ymm1, ymm30
vpsrlq ymm30, ymm2, 48
vpandq ymm2, ymm2, ymm28
vpaddq ymm2, ymm2, ymm31
vpsrlq ymm31, ymm3, 47
vpandq ymm3, ymm3, ymm29
vpaddq ymm3, ymm3, ymm30
vpsrlq ymm30, ymm4, 47
vpandq ymm4, ymm4, ymm29
vpaddq ymm4, ymm4, ymm31
vpsrlq ymm31, ymm5, 48
vpandq ymm5, ymm5, ymm28
vpaddq ymm5, ymm5, ymm30
vpsrlq ymm30, ymm6, 47
vpandq ymm6, ymm6, ymm29
vpaddq ymm6, ymm6, ymm31
vpsrlq ymm31, ymm7, 47
vpandq ymm7, ymm7, ymm29
vpaddq ymm7, ymm7, ymm30
vpsrlq ymm30, ymm8, 48
vpandq ymm8, ymm8, ymm28
vpaddq ymm8, ymm8, ymm31
vpsrlq ymm31, ymm9, 47
vpandq ymm9, ymm9, ymm29
vpaddq ymm9, ymm9, ymm30
vpsrlq ymm30, ymm10, 47
vpandq ymm10, ymm10, ymm29
vpaddq ymm10, ymm10, ymm31
vpaddq ymm0, ymm0, ymm30
ret
.globl e_vg_p521_words_ifma
.p2align 6
e_vg_p521_words_ifma:
vmovdqu64 ymm31, YMMWORD PTR [r10]
vpaddq ymm31, ymm0, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+32]
vpaddq ymm30, ymm1, ymm30
vmovdqu64 ymm29, YMMWORD PTR [r10]
vpaddq ymm29, ymm2, ymm29
vmovdqu64 ymm28, YMMWORD PTR [r10+32]
vpaddq ymm28, ymm3, ymm28
vmovdqu64 ymm27, YMMWORD PTR [r10]
vpaddq ymm27, ymm4, ymm27
vmovdqu64 ymm26, YMMWORD PTR [r10]
vpaddq ymm26, ymm5, ymm26
vmovdqu64 ymm25, YMMWORD PTR [r10+32]
vpaddq ymm25, ymm6, ymm25
vmovdqu64 ymm24, YMMWORD PTR [r10]
vpaddq ymm24, ymm7, ymm24
vmovdqu64 ymm23, YMMWORD PTR [r10]
vpaddq ymm23, ymm8, ymm23
vmovdqu64 ymm22, YMMWORD PTR [r10+32]
vpaddq ymm22, ymm9, ymm22
vmovdqu64 ymm21, YMMWORD PTR [r10]
vpaddq ymm21, ymm10, ymm21
vmovdqu64 ymm20, YMMWORD PTR [r10+96]
vpandq ymm20, ymm31, ymm20
vmovdqu64 ymm19, YMMWORD PTR [r10+64]
vpandq ymm19, ymm30, ymm19
vmovdqu64 ymm18, YMMWORD PTR [r10+96]
vpandq ymm18, ymm29, ymm18
vmovdqu64 ymm17, YMMWORD PTR [r10+64]
vpandq ymm17, ymm28, ymm17
vmovdqu64 ymm16, YMMWORD PTR [r10+64]
vpandq ymm16, ymm27, ymm16
vmovdqu64 ymm15, YMMWORD PTR [r10+96]
vpandq ymm15, ymm26, ymm15
vmovdqu64 ymm14, YMMWORD PTR [r10+64]
vpandq ymm14, ymm25, ymm14
vmovdqu64 ymm13, YMMWORD PTR [r10+64]
vpandq ymm13, ymm24, ymm13
vmovdqu64 ymm12, YMMWORD PTR [r10+96]
vpandq ymm12, ymm23, ymm12
vmovdqu64 ymm11, YMMWORD PTR [r10+64]
vpandq ymm11, ymm22, ymm11
vmovdqu64 ymm10, YMMWORD PTR [r10+64]
vpandq ymm10, ymm21, ymm10
vpsrlq ymm31, ymm31, 48
vpsrlq ymm30, ymm30, 47
vpsrlq ymm29, ymm29, 48
vpsrlq ymm28, ymm28, 47
vpsrlq ymm27, ymm27, 47
vpsrlq ymm26, ymm26, 48
vpsrlq ymm25, ymm25, 47
vpsrlq ymm24, ymm24, 47
vpsrlq ymm23, ymm23, 48
vpsrlq ymm22, ymm22, 47
vpsrlq ymm21, ymm21, 47
vpaddq ymm0, ymm20, ymm21
vpaddq ymm1, ymm19, ymm31
vpaddq ymm2, ymm18, ymm30
vpaddq ymm3, ymm17, ymm29
vpaddq ymm4, ymm16, ymm28
vpaddq ymm5, ymm15, ymm27
vpaddq ymm6, ymm14, ymm26
vpaddq ymm7, ymm13, ymm25
vpaddq ymm8, ymm12, ymm24
vpaddq ymm9, ymm11, ymm23
vpaddq ymm10, ymm10, ymm22
vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
vzeroupper
movq xmm10, rsi
mov r8, QWORD PTR [rdi+4384]
mov r9, QWORD PTR [rdi+4448]
mov r10, r9
shl r9, 31
shr r10, 33
mov r11, QWORD PTR [rdi+4512]
mov rax, r11
shl rax, 62
shr r11, 2
add r10, rax
mov r12, QWORD PTR [rdi+4576]
mov r13, r12
shl r12, 29
shr r13, 35
mov r14, QWORD PTR [rdi+4640]
mov rax, r14
shl rax, 59
shr r14, 5
add r13, rax
mov rcx, QWORD PTR [rdi+4704]
shl rcx, 17
shr rcx, 17
mov rbx, rcx
shl rcx, 26
shr rbx, 38
mov QWORD PTR [rdi+1072], r8
mov QWORD PTR [rdi+1080], r9
mov QWORD PTR [rdi+1088], r10
mov QWORD PTR [rdi+1096], r11
mov QWORD PTR [rdi+1104], r12
mov QWORD PTR [rdi+1112], r13
mov QWORD PTR [rdi+1120], r14
mov QWORD PTR [rdi+1128], rcx
mov QWORD PTR [rdi+1136], rbx
mov r8, QWORD PTR [rdi+4416]
mov r9, r8
shl r8, 48
shr r9, 16
mov rax, QWORD PTR [rdi+4704]
shr rax, 47
add r8, rax
mov r10, QWORD PTR [rdi+4480]
shl r10, 15
mov r11, QWORD PTR [rdi+4544]
mov r12, r11
shl r11, 45
shr r12, 19
mov r13, QWORD PTR [rdi+4608]
shl r13, 12
mov r14, QWORD PTR [rdi+4672]
mov rcx, r14
shl r14, 43
shr rcx, 21
xor ebx, ebx
mov QWORD PTR [rdi+1992], r8
mov QWORD PTR [rdi+2000], r9
mov QWORD PTR [rdi+2008], r10
mov QWORD PTR [rdi+2016], r11
mov QWORD PTR [rdi+2024], r12
mov QWORD PTR [rdi+2032], r13
mov QWORD PTR [rdi+2040], r14
mov QWORD PTR [rdi+2048], rcx
mov QWORD PTR [rdi+2056], rbx
mov r8, QWORD PTR [rdi+4392]
mov r9, QWORD PTR [rdi+4456]
mov r10, r9
shl r9, 31
shr r10, 33
mov r11, QWORD PTR [rdi+4520]
mov rax, r11
shl rax, 62
shr r11, 2
add r10, rax
mov r12, QWORD PTR [rdi+4584]
mov r13, r12
shl r12, 29
shr r13, 35
mov r14, QWORD PTR [rdi+4648]
mov rax, r14
shl rax, 59
shr r14, 5
add r13, rax
mov rcx, QWORD PTR [rdi+4712]
shl rcx, 17
shr rcx, 17
mov rbx, rcx
shl rcx, 26
shr rbx, 38
mov QWORD PTR [rdi+1144], r8
mov QWORD PTR [rdi+1152], r9
mov QWORD PTR [rdi+1160], r10
mov QWORD PTR [rdi+1168], r11
mov QWORD PTR [rdi+1176], r12
mov QWORD PTR [rdi+1184], r13
mov QWORD PTR [rdi+1192], r14
mov QWORD PTR [rdi+1200], rcx
mov QWORD PTR [rdi+1208], rbx
mov r8, QWORD PTR [rdi+4424]
mov r9, r8
shl r8, 48
shr r9, 16
mov rax, QWORD PTR [rdi+4712]
shr rax, 47
add r8, rax
mov r10, QWORD PTR [rdi+4488]
shl r10, 15
mov r11, QWORD PTR [rdi+4552]
mov r12, r11
shl r11, 45
shr r12, 19
mov r13, QWORD PTR [rdi+4616]
shl r13, 12
mov r14, QWORD PTR [rdi+4680]
mov rcx, r14
shl r14, 43
shr rcx, 21
xor ebx, ebx
mov QWORD PTR [rdi+2064], r8
mov QWORD PTR [rdi+2072], r9
mov QWORD PTR [rdi+2080], r10
mov QWORD PTR [rdi+2088], r11
mov QWORD PTR [rdi+2096], r12
mov QWORD PTR [rdi+2104], r13
mov QWORD PTR [rdi+2112], r14
mov QWORD PTR [rdi+2120], rcx
mov QWORD PTR [rdi+2128], rbx
mov r8, QWORD PTR [rdi+4400]
mov r9, QWORD PTR [rdi+4464]
mov r10, r9
shl r9, 31
shr r10, 33
mov r11, QWORD PTR [rdi+4528]
mov rax, r11
shl rax, 62
shr r11, 2
add r10, rax
mov r12, QWORD PTR [rdi+4592]
mov r13, r12
shl r12, 29
shr r13, 35
mov r14, QWORD PTR [rdi+4656]
mov rax, r14
shl rax, 59
shr r14, 5
add r13, rax
mov rcx, QWORD PTR [rdi+4720]
shl rcx, 17
shr rcx, 17
mov rbx, rcx
shl rcx, 26
shr rbx, 38
mov QWORD PTR [rdi+1216], r8
mov QWORD PTR [rdi+1224], r9
mov QWORD PTR [rdi+1232], r10
mov QWORD PTR [rdi+1240], r11
mov QWORD PTR [rdi+1248], r12
mov QWORD PTR [rdi+1256], r13
mov QWORD PTR [rdi+1264], r14
mov QWORD PTR [rdi+1272], rcx
mov QWORD PTR [rdi+1280], rbx
mov r8, QWORD PTR [rdi+4432]
mov r9, r8
shl r8, 48
shr r9, 16
mov rax, QWORD PTR [rdi+4720]
shr rax, 47
add r8, rax
mov r10, QWORD PTR [rdi+4496]
shl r10, 15
mov r11, QWORD PTR [rdi+4560]
mov r12, r11
shl r11, 45
shr r12, 19
mov r13, QWORD PTR [rdi+4624]
shl r13, 12
mov r14, QWORD PTR [rdi+4688]
mov rcx, r14
shl r14, 43
shr rcx, 21
xor ebx, ebx
mov QWORD PTR [rdi+1288], r8
mov QWORD PTR [rdi+1296], r9
mov QWORD PTR [rdi+1304], r10
mov QWORD PTR [rdi+1312], r11
mov QWORD PTR [rdi+1320], r12
mov QWORD PTR [rdi+1328], r13
mov QWORD PTR [rdi+1336], r14
mov QWORD PTR [rdi+1344], rcx
mov QWORD PTR [rdi+1352], rbx
xor eax, eax
mov QWORD PTR [rdi+2224], rax
movabs rax, 140737488355328
mov QWORD PTR [rdi+2232], rax
xor eax, eax
mov QWORD PTR [rdi+2240], rax
mov QWORD PTR [rdi+2248], rax
mov QWORD PTR [rdi+2256], rax
mov QWORD PTR [rdi+2264], rax
mov QWORD PTR [rdi+2272], rax
mov QWORD PTR [rdi+2280], rax
mov QWORD PTR [rdi+2288], rax
ret
.globl e_vg_p521_mul_mod_p_adx
.p2align 6
e_vg_p521_mul_mod_p_adx:
mov esi, esi
mov edx, edx
mov ecx, ecx
movq xmm0, rbx
movq xmm1, r12
movq xmm2, r13
movq xmm3, r14
movq xmm4, r15
movq xmm5, rsi
mov rbx, rdx
add rbx, rdi
add rcx, rdi
cmp rbx, rcx
je 20f
mov rax, QWORD PTR [rbx]
mov QWORD PTR [rdi+4024], rax
mov rax, QWORD PTR [rbx+8]
mov QWORD PTR [rdi+4032], rax
mov rax, QWORD PTR [rbx+16]
mov QWORD PTR [rdi+4040], rax
mov rax, QWORD PTR [rbx+24]
mov QWORD PTR [rdi+4048], rax
mov rax, QWORD PTR [rbx+32]
mov QWORD PTR [rdi+4056], rax
mov rax, QWORD PTR [rbx+40]
mov QWORD PTR [rdi+4064], rax
mov rax, QWORD PTR [rbx+48]
mov QWORD PTR [rdi+4072], rax
mov rax, QWORD PTR [rbx+56]
mov QWORD PTR [rdi+4080], rax
mov rax, QWORD PTR [rbx+64]
mov QWORD PTR [rdi+4088], rax
mov rbx, rcx
mov rdx, QWORD PTR [rdi+4024]
xor eax, eax
mulx r8, rax, QWORD PTR [rbx]
mov QWORD PTR [rdi+4024], rax
mulx r9, rax, QWORD PTR [rbx+8]
adcx r8, rax
mulx r10, rax, QWORD PTR [rbx+16]
adcx r9, rax
mulx r11, rax, QWORD PTR [rbx+24]
adcx r10, rax
mulx r12, rax, QWORD PTR [rbx+32]
adcx r11, rax
mulx r13, rax, QWORD PTR [rbx+40]
adcx r12, rax
mulx r14, rax, QWORD PTR [rbx+48]
adcx r13, rax
mulx r15, rax, QWORD PTR [rbx+56]
adcx r14, rax
mulx rsi, rax, QWORD PTR [rbx+64]
adcx r15, rax
adc rsi, 0
mov rdx, QWORD PTR [rdi+4032]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx]
adox r8, rax
adcx r9, rcx
mov QWORD PTR [rdi+4032], r8
mov r8d, 0
mulx rcx, rax, QWORD PTR [rbx+8]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rbx+16]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox rsi, rax
adcx r8, rcx
mov eax, 0
adox r8, rax
mov rdx, QWORD PTR [rdi+4040]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx]
adox r9, rax
adcx r10, rcx
mov QWORD PTR [rdi+4040], r9
mov r9d, 0
mulx rcx, rax, QWORD PTR [rbx+8]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rbx+16]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r8, rax
adcx r9, rcx
mov eax, 0
adox r9, rax
mov rdx, QWORD PTR [rdi+4048]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx]
adox r10, rax
adcx r11, rcx
mov QWORD PTR [rdi+4048], r10
mov r10d, 0
mulx rcx, rax, QWORD PTR [rbx+8]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rbx+16]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r9, rax
adcx r10, rcx
mov eax, 0
adox r10, rax
mov rdx, QWORD PTR [rdi+4056]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx]
adox r11, rax
adcx r12, rcx
mov QWORD PTR [rdi+4056], r11
mov r11d, 0
mulx rcx, rax, QWORD PTR [rbx+8]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rbx+16]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r10, rax
adcx r11, rcx
mov eax, 0
adox r11, rax
mov rdx, QWORD PTR [rdi+4064]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx]
adox r12, rax
adcx r13, rcx
mov QWORD PTR [rdi+4064], r12
mov r12d, 0
mulx rcx, rax, QWORD PTR [rbx+8]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rbx+16]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r11, rax
adcx r12, rcx
mov eax, 0
adox r12, rax
mov rdx, QWORD PTR [rdi+4072]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx]
adox r13, rax
adcx r14, rcx
mov QWORD PTR [rdi+4072], r13
mov r13d, 0
mulx rcx, rax, QWORD PTR [rbx+8]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+16]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r12, rax
adcx r13, rcx
mov eax, 0
adox r13, rax
mov rdx, QWORD PTR [rdi+4080]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx]
adox r14, rax
adcx r15, rcx
mov QWORD PTR [rdi+4080], r14
mov r14d, 0
mulx rcx, rax, QWORD PTR [rbx+8]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+16]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r13, rax
adcx r14, rcx
mov eax, 0
adox r14, rax
mov rdx, QWORD PTR [rdi+4088]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx]
adox r15, rax
adcx rsi, rcx
mov QWORD PTR [rdi+4088], r15
mov r15d, 0
mulx rcx, rax, QWORD PTR [rbx+8]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+16]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r14, rax
adcx r15, rcx
mov eax, 0
adox r15, rax
mov edx, 512
xor eax, eax
cmp rax, -1
mulx rcx, rax, QWORD PTR [rdi+4024]
adox rax, QWORD PTR [rdi+4088]
mov QWORD PTR [rdi+4088], rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rdi+4032]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+4040]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+4048]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+4056]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+4064]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+4072]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+4080]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+4088]
adox r14, rax
adcx r15, rcx
mov eax, 0
adox r15, rax
jmp 21f
20:
xor eax, eax
mov QWORD PTR [rdi+4024], rax
mov rdx, QWORD PTR [rbx]
mulx r9, r8, QWORD PTR [rbx+8]
mulx r10, rax, QWORD PTR [rbx+16]
adcx r9, rax
mulx r11, rax, QWORD PTR [rbx+24]
adcx r10, rax
mulx r12, rax, QWORD PTR [rbx+32]
adcx r11, rax
mulx r13, rax, QWORD PTR [rbx+40]
adcx r12, rax
mulx r14, rax, QWORD PTR [rbx+48]
adcx r13, rax
mulx r15, rax, QWORD PTR [rbx+56]
adcx r14, rax
mulx rsi, rax, QWORD PTR [rbx+64]
adcx r15, rax
adc rsi, 0
mov QWORD PTR [rdi+4032], r8
xor r8d, r8d
mov rdx, QWORD PTR [rbx+8]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx+16]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox rsi, rax
adcx r8, rcx
mov eax, 0
adox r8, rax
mov QWORD PTR [rdi+4040], r9
xor r9d, r9d
mov rdx, QWORD PTR [rbx+16]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx+24]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r8, rax
adcx r9, rcx
mov eax, 0
adox r9, rax
mov QWORD PTR [rdi+4048], r10
xor r10d, r10d
mov rdx, QWORD PTR [rbx+24]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx+32]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r9, rax
adcx r10, rcx
mov eax, 0
adox r10, rax
mov QWORD PTR [rdi+4056], r11
xor r11d, r11d
mov rdx, QWORD PTR [rbx+32]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx+40]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r10, rax
adcx r11, rcx
mov eax, 0
adox r11, rax
mov QWORD PTR [rdi+4064], r12
xor r12d, r12d
mov rdx, QWORD PTR [rbx+40]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx+48]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r11, rax
adcx r12, rcx
mov eax, 0
adox r12, rax
mov QWORD PTR [rdi+4072], r13
xor r13d, r13d
mov rdx, QWORD PTR [rbx+48]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx+56]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r12, rax
adcx r13, rcx
mov eax, 0
adox r13, rax
mov QWORD PTR [rdi+4080], r14
xor r14d, r14d
mov rdx, QWORD PTR [rbx+56]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx+64]
adox r13, rax
adcx r14, rcx
mov eax, 0
adox r14, rax
mov QWORD PTR [rdi+4088], r15
xor r15d, r15d
xor eax, eax
mov rdx, QWORD PTR [rbx]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4024]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4024], rdx
mov rdx, QWORD PTR [rdi+4032]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4032], rdx
mov rdx, QWORD PTR [rbx+8]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4040]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4040], rdx
mov rdx, QWORD PTR [rdi+4048]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4048], rdx
mov rdx, QWORD PTR [rbx+16]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4064], rdx
mov rdx, QWORD PTR [rbx+24]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4072]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4072], rdx
mov rdx, QWORD PTR [rdi+4080]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4080], rdx
mov rdx, QWORD PTR [rbx+32]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4088]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4088], rdx
adcx rsi, rsi
adox rsi, rcx
mov rdx, QWORD PTR [rbx+40]
mulx rcx, rax, rdx
adcx r8, r8
adox r8, rax
adcx r9, r9
adox r9, rcx
mov rdx, QWORD PTR [rbx+48]
mulx rcx, rax, rdx
adcx r10, r10
adox r10, rax
adcx r11, r11
adox r11, rcx
mov rdx, QWORD PTR [rbx+56]
mulx rcx, rax, rdx
adcx r12, r12
adox r12, rax
adcx r13, r13
adox r13, rcx
mov rdx, QWORD PTR [rbx+64]
mulx rcx, rax, rdx
adcx r14, r14
adox r14, rax
adcx r15, r15
adox r15, rcx
mov edx, 512
xor eax, eax
cmp rax, -1
mulx rcx, rax, QWORD PTR [rdi+4024]
adox rax, QWORD PTR [rdi+4088]
mov QWORD PTR [rdi+4088], rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rdi+4032]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+4040]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+4048]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+4056]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+4064]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+4072]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+4080]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+4088]
adox r14, rax
adcx r15, rcx
mov eax, 0
adox r15, rax
21:
movq rax, xmm5
add rdi, rax
mov rax, r15
shr rax, 9
xor rax, 1
sub rsi, rax
sbb r8, 0
sbb r9, 0
sbb r10, 0
sbb r11, 0
sbb r12, 0
sbb r13, 0
sbb r14, 0
sbb r15, 0
and r15, 511
mov QWORD PTR [rdi], rsi
mov QWORD PTR [rdi+8], r8
mov QWORD PTR [rdi+16], r9
mov QWORD PTR [rdi+24], r10
mov QWORD PTR [rdi+32], r11
mov QWORD PTR [rdi+40], r12
mov QWORD PTR [rdi+48], r13
mov QWORD PTR [rdi+56], r14
mov QWORD PTR [rdi+64], r15
movq rax, xmm5
sub rdi, rax
movq rbx, xmm0
movq r12, xmm1
movq r13, xmm2
movq r14, xmm3
movq r15, xmm4
ret
.section .note.GNU-stack,"",@progbits
