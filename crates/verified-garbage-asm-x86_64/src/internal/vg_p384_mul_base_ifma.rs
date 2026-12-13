#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_mul_base_ifma() {
    core::arch::naked_asm!(
        r#"mov QWORD PTR [rdi+1456], rbx
mov QWORD PTR [rdi+1464], rbp
mov QWORD PTR [rdi+1472], r12
mov QWORD PTR [rdi+1480], r13
mov QWORD PTR [rdi+1488], r14
mov QWORD PTR [rdi+1496], r15
mov rbp, rsp
sub rsp, 4160
and rsp, -64
movabs rax, -8536024116973704378
mov QWORD PTR [rdi+3968], rax
movabs rax, 6049171194801269826
mov QWORD PTR [rdi+3976], rax
movabs rax, 2039665808462080272
mov QWORD PTR [rdi+3984], rax
xor eax, eax
mov QWORD PTR [rdi+3992], rax
mov QWORD PTR [rdi+4000], rax
mov QWORD PTR [rdi+4008], rax
mov QWORD PTR [rdi+4016], rax
mov r8, QWORD PTR [rdi+3968]
add r8, QWORD PTR [rdi+1552]
mov QWORD PTR [rdi+3968], r8
mov r8, QWORD PTR [rdi+3976]
adc r8, QWORD PTR [rdi+1560]
mov QWORD PTR [rdi+3976], r8
mov r8, QWORD PTR [rdi+3984]
adc r8, QWORD PTR [rdi+1568]
mov QWORD PTR [rdi+3984], r8
mov r8, QWORD PTR [rdi+3992]
adc r8, QWORD PTR [rdi+1576]
mov QWORD PTR [rdi+3992], r8
mov r8, QWORD PTR [rdi+4000]
adc r8, QWORD PTR [rdi+1584]
mov QWORD PTR [rdi+4000], r8
mov r8, QWORD PTR [rdi+4008]
adc r8, QWORD PTR [rdi+1592]
mov QWORD PTR [rdi+4008], r8
mov r8, QWORD PTR [rdi+4016]
adc r8, 0
mov QWORD PTR [rdi+4016], r8
xor ebx, ebx
20:
movzx eax, BYTE PTR [rdi+rbx*1+3968]
mov rdx, rax
and rdx, 1
mov BYTE PTR [rdi+rbx*8+7168], dl
mov rdx, rax
shr rdx, 1
and rdx, 1
mov BYTE PTR [rdi+rbx*8+7169], dl
mov rdx, rax
shr rdx, 2
and rdx, 1
mov BYTE PTR [rdi+rbx*8+7170], dl
mov rdx, rax
shr rdx, 3
and rdx, 1
mov BYTE PTR [rdi+rbx*8+7171], dl
mov rdx, rax
shr rdx, 4
and rdx, 1
mov BYTE PTR [rdi+rbx*8+7172], dl
mov rdx, rax
shr rdx, 5
and rdx, 1
mov BYTE PTR [rdi+rbx*8+7173], dl
mov rdx, rax
shr rdx, 6
and rdx, 1
mov BYTE PTR [rdi+rbx*8+7174], dl
mov rdx, rax
shr rdx, 7
and rdx, 1
mov BYTE PTR [rdi+rbx*8+7175], dl
add rbx, 1
cmp rbx, 56
jne 20b
movabs rax, 281341832724486
mov QWORD PTR [rdi+4096], rax
movabs rax, 281474974154751
mov QWORD PTR [rdi+4104], rax
movabs rax, 281466386776043
mov QWORD PTR [rdi+4112], rax
movabs rax, 281474976448511
mov QWORD PTR [rdi+4120], rax
movabs rax, 281462091808762
mov QWORD PTR [rdi+4128], rax
mov eax, 196607
mov QWORD PTR [rdi+4136], rax
movabs rax, 85899345932
mov QWORD PTR [rdi+4144], rax
mov eax, 1310720
mov QWORD PTR [rdi+4152], rax
movabs rax, 281470681743361
mov QWORD PTR [rdi+7040], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+7048], rax
movabs rax, 4294967296
mov QWORD PTR [rdi+7056], rax
xor eax, eax
mov QWORD PTR [rdi+7064], rax
mov QWORD PTR [rdi+7072], rax
mov QWORD PTR [rdi+7080], rax
mov QWORD PTR [rdi+7088], rax
mov QWORD PTR [rdi+7096], rax
movabs rax, 4611756387171549184
mov QWORD PTR [rdi+3296], rax
mov QWORD PTR [rdi+3304], rax
mov QWORD PTR [rdi+3312], rax
mov QWORD PTR [rdi+3320], rax
movabs rax, 4611686018427371520
mov QWORD PTR [rdi+3328], rax
mov QWORD PTR [rdi+3336], rax
mov QWORD PTR [rdi+3344], rax
mov QWORD PTR [rdi+3352], rax
movabs rax, 4611615649683177472
mov QWORD PTR [rdi+3360], rax
mov QWORD PTR [rdi+3368], rax
mov QWORD PTR [rdi+3376], rax
mov QWORD PTR [rdi+3384], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+3392], rax
mov QWORD PTR [rdi+3400], rax
mov QWORD PTR [rdi+3408], rax
mov QWORD PTR [rdi+3416], rax
xor eax, eax
mov QWORD PTR [rdi+3424], rax
mov QWORD PTR [rdi+3432], rax
mov rax, -1
mov QWORD PTR [rdi+3440], rax
xor eax, eax
mov QWORD PTR [rdi+3448], rax
mov QWORD PTR [rdi+3456], rax
mov QWORD PTR [rdi+3464], rax
mov rax, -1
mov QWORD PTR [rdi+3472], rax
mov QWORD PTR [rdi+3480], rax
xor eax, eax
mov QWORD PTR [rdi+3488], rax
mov QWORD PTR [rdi+3496], rax
movabs rax, -9187342138168278912
mov QWORD PTR [rdi+3504], rax
movabs rax, -9187333307715518336
mov QWORD PTR [rdi+3512], rax
movabs rax, -9187342138168278912
mov QWORD PTR [rdi+3520], rax
movabs rax, -9187333307715518336
mov QWORD PTR [rdi+3528], rax
mov r10, rdi
add r10, 3296
xor ebx, ebx
call {vg_p384_hcomb_point_ifma_r2}
vmovdqu64 YMMWORD PTR [rsp+1536], ymm0
vmovdqu64 YMMWORD PTR [rsp+1600], ymm1
vmovdqu64 YMMWORD PTR [rsp+1664], ymm2
vmovdqu64 YMMWORD PTR [rsp+1728], ymm3
vmovdqu64 YMMWORD PTR [rsp+1792], ymm4
vmovdqu64 YMMWORD PTR [rsp+1856], ymm5
vmovdqu64 YMMWORD PTR [rsp+1920], ymm6
vmovdqu64 YMMWORD PTR [rsp+1984], ymm7
mov r15, r12
call {vg_p384_hcomb_point_ifma_r3}
vmovdqu64 YMMWORD PTR [rsp+1568], ymm0
vmovdqu64 YMMWORD PTR [rsp+1632], ymm1
vmovdqu64 YMMWORD PTR [rsp+1696], ymm2
vmovdqu64 YMMWORD PTR [rsp+1760], ymm3
vmovdqu64 YMMWORD PTR [rsp+1824], ymm4
vmovdqu64 YMMWORD PTR [rsp+1888], ymm5
vmovdqu64 YMMWORD PTR [rsp+1952], ymm6
vmovdqu64 YMMWORD PTR [rsp+2016], ymm7
mov r14, r12
call {vg_p384_hcomb_point_ifma_r0}
vmovdqu64 YMMWORD PTR [rdi+5696], ymm0
vmovdqu64 YMMWORD PTR [rdi+5760], ymm1
vmovdqu64 YMMWORD PTR [rdi+5824], ymm2
vmovdqu64 YMMWORD PTR [rdi+5888], ymm3
vmovdqu64 YMMWORD PTR [rdi+5952], ymm4
vmovdqu64 YMMWORD PTR [rdi+6016], ymm5
vmovdqu64 YMMWORD PTR [rdi+6080], ymm6
vmovdqu64 YMMWORD PTR [rdi+6144], ymm7
mov r13, r12
call {vg_p384_hcomb_point_ifma_r1}
vmovdqu64 YMMWORD PTR [rdi+5728], ymm0
vmovdqu64 YMMWORD PTR [rdi+5792], ymm1
vmovdqu64 YMMWORD PTR [rdi+5856], ymm2
vmovdqu64 YMMWORD PTR [rdi+5920], ymm3
vmovdqu64 YMMWORD PTR [rdi+5984], ymm4
vmovdqu64 YMMWORD PTR [rdi+6048], ymm5
vmovdqu64 YMMWORD PTR [rdi+6112], ymm6
vmovdqu64 YMMWORD PTR [rdi+6176], ymm7
add rbx, 1
call {vg_p384_hcomb_point_ifma_r2}
vmovdqu64 YMMWORD PTR [rsp+0], ymm0
vmovdqu64 YMMWORD PTR [rsp+64], ymm1
vmovdqu64 YMMWORD PTR [rsp+128], ymm2
vmovdqu64 YMMWORD PTR [rsp+192], ymm3
vmovdqu64 YMMWORD PTR [rsp+256], ymm4
vmovdqu64 YMMWORD PTR [rsp+320], ymm5
vmovdqu64 YMMWORD PTR [rsp+384], ymm6
vmovdqu64 YMMWORD PTR [rsp+448], ymm7
mov r15, r12
call {vg_p384_hcomb_point_ifma_r3}
vmovdqu64 YMMWORD PTR [rsp+32], ymm0
vmovdqu64 YMMWORD PTR [rsp+96], ymm1
vmovdqu64 YMMWORD PTR [rsp+160], ymm2
vmovdqu64 YMMWORD PTR [rsp+224], ymm3
vmovdqu64 YMMWORD PTR [rsp+288], ymm4
vmovdqu64 YMMWORD PTR [rsp+352], ymm5
vmovdqu64 YMMWORD PTR [rsp+416], ymm6
vmovdqu64 YMMWORD PTR [rsp+480], ymm7
mov r14, r12
call {vg_p384_hcomb_point_ifma_r0}
vmovdqu64 YMMWORD PTR [rdi+4160], ymm0
vmovdqu64 YMMWORD PTR [rdi+4224], ymm1
vmovdqu64 YMMWORD PTR [rdi+4288], ymm2
vmovdqu64 YMMWORD PTR [rdi+4352], ymm3
vmovdqu64 YMMWORD PTR [rdi+4416], ymm4
vmovdqu64 YMMWORD PTR [rdi+4480], ymm5
vmovdqu64 YMMWORD PTR [rdi+4544], ymm6
vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
mov r13, r12
call {vg_p384_hcomb_point_ifma_r1}
vmovdqu64 YMMWORD PTR [rdi+4192], ymm0
vmovdqu64 YMMWORD PTR [rdi+4256], ymm1
vmovdqu64 YMMWORD PTR [rdi+4320], ymm2
vmovdqu64 YMMWORD PTR [rdi+4384], ymm3
vmovdqu64 YMMWORD PTR [rdi+4448], ymm4
vmovdqu64 YMMWORD PTR [rdi+4512], ymm5
vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
vmovdqu64 YMMWORD PTR [rdi+4640], ymm7
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+160]
vmovdqu64 zmm0, ZMMWORD PTR [rdi+4160]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5696]
vpermq zmm16, zmm16, 16
vpternlogq zmm0, zmm16, zmm31, 216
vmovdqu64 zmm1, ZMMWORD PTR [rdi+4224]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5760]
vpermq zmm16, zmm16, 16
vpternlogq zmm1, zmm16, zmm31, 216
vmovdqu64 zmm2, ZMMWORD PTR [rdi+4288]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5824]
vpermq zmm16, zmm16, 16
vpternlogq zmm2, zmm16, zmm31, 216
vmovdqu64 zmm3, ZMMWORD PTR [rdi+4352]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5888]
vpermq zmm16, zmm16, 16
vpternlogq zmm3, zmm16, zmm31, 216
vmovdqu64 zmm4, ZMMWORD PTR [rdi+4416]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5952]
vpermq zmm16, zmm16, 16
vpternlogq zmm4, zmm16, zmm31, 216
vmovdqu64 zmm5, ZMMWORD PTR [rdi+4480]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+6016]
vpermq zmm16, zmm16, 16
vpternlogq zmm5, zmm16, zmm31, 216
vmovdqu64 zmm6, ZMMWORD PTR [rdi+4544]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+6080]
vpermq zmm16, zmm16, 16
vpternlogq zmm6, zmm16, zmm31, 216
vmovdqu64 zmm7, ZMMWORD PTR [rdi+4608]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+6144]
vpermq zmm16, zmm16, 16
vpternlogq zmm7, zmm16, zmm31, 216
vpbroadcastq ymm8, QWORD PTR [rdi+4096]
vinserti64x4 zmm8, zmm8, ymm8, 1
vpbroadcastq ymm9, QWORD PTR [rdi+4104]
vinserti64x4 zmm9, zmm9, ymm9, 1
vpbroadcastq ymm10, QWORD PTR [rdi+4112]
vinserti64x4 zmm10, zmm10, ymm10, 1
vpbroadcastq ymm11, QWORD PTR [rdi+4120]
vinserti64x4 zmm11, zmm11, ymm11, 1
vpbroadcastq ymm12, QWORD PTR [rdi+4128]
vinserti64x4 zmm12, zmm12, ymm12, 1
vpbroadcastq ymm13, QWORD PTR [rdi+4136]
vinserti64x4 zmm13, zmm13, ymm13, 1
vpbroadcastq ymm14, QWORD PTR [rdi+4144]
vinserti64x4 zmm14, zmm14, ymm14, 1
vpbroadcastq ymm15, QWORD PTR [rdi+4152]
vinserti64x4 zmm15, zmm15, ymm15, 1
call {vg_p384_mul8_ifma}
vpbroadcastq ymm8, QWORD PTR [rdi+4096]
vinserti64x4 zmm8, zmm8, ymm8, 1
vpbroadcastq ymm9, QWORD PTR [rdi+4104]
vinserti64x4 zmm9, zmm9, ymm9, 1
vpbroadcastq ymm10, QWORD PTR [rdi+4112]
vinserti64x4 zmm10, zmm10, ymm10, 1
vpbroadcastq ymm11, QWORD PTR [rdi+4120]
vinserti64x4 zmm11, zmm11, ymm11, 1
vpbroadcastq ymm12, QWORD PTR [rdi+4128]
vinserti64x4 zmm12, zmm12, ymm12, 1
vpbroadcastq ymm13, QWORD PTR [rdi+4136]
vinserti64x4 zmm13, zmm13, ymm13, 1
vpbroadcastq ymm14, QWORD PTR [rdi+4144]
vinserti64x4 zmm14, zmm14, ymm14, 1
vpbroadcastq ymm15, QWORD PTR [rdi+4152]
vinserti64x4 zmm15, zmm15, ymm15, 1
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+176]
vpermq zmm16, zmm0, 21
vpsubq zmm16, zmm16, zmm0
vmovdqu64 ZMMWORD PTR [rdi+5184], zmm16
vpternlogq zmm0, zmm8, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+4672], zmm0
vpermq zmm16, zmm1, 21
vpsubq zmm16, zmm16, zmm1
vmovdqu64 ZMMWORD PTR [rdi+5248], zmm16
vpternlogq zmm1, zmm9, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+4736], zmm1
vpermq zmm16, zmm2, 21
vpsubq zmm16, zmm16, zmm2
vmovdqu64 ZMMWORD PTR [rdi+5312], zmm16
vpternlogq zmm2, zmm10, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+4800], zmm2
vpermq zmm16, zmm3, 21
vpsubq zmm16, zmm16, zmm3
vmovdqu64 ZMMWORD PTR [rdi+5376], zmm16
vpternlogq zmm3, zmm11, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+4864], zmm3
vpermq zmm16, zmm4, 21
vpsubq zmm16, zmm16, zmm4
vmovdqu64 ZMMWORD PTR [rdi+5440], zmm16
vpternlogq zmm4, zmm12, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+4928], zmm4
vpermq zmm16, zmm5, 21
vpsubq zmm16, zmm16, zmm5
vmovdqu64 ZMMWORD PTR [rdi+5504], zmm16
vpternlogq zmm5, zmm13, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+4992], zmm5
vpermq zmm16, zmm6, 21
vpsubq zmm16, zmm16, zmm6
vmovdqu64 ZMMWORD PTR [rdi+5568], zmm16
vpternlogq zmm6, zmm14, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+5056], zmm6
vpermq zmm16, zmm7, 21
vpsubq zmm16, zmm16, zmm7
vmovdqu64 ZMMWORD PTR [rdi+5632], zmm16
vpternlogq zmm7, zmm15, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+5120], zmm7
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+160]
vmovdqu64 zmm0, ZMMWORD PTR [rsp+0]
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1536]
vpermq zmm16, zmm16, 16
vpternlogq zmm0, zmm16, zmm31, 216
vmovdqu64 zmm1, ZMMWORD PTR [rsp+64]
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1600]
vpermq zmm16, zmm16, 16
vpternlogq zmm1, zmm16, zmm31, 216
vmovdqu64 zmm2, ZMMWORD PTR [rsp+128]
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1664]
vpermq zmm16, zmm16, 16
vpternlogq zmm2, zmm16, zmm31, 216
vmovdqu64 zmm3, ZMMWORD PTR [rsp+192]
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1728]
vpermq zmm16, zmm16, 16
vpternlogq zmm3, zmm16, zmm31, 216
vmovdqu64 zmm4, ZMMWORD PTR [rsp+256]
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1792]
vpermq zmm16, zmm16, 16
vpternlogq zmm4, zmm16, zmm31, 216
vmovdqu64 zmm5, ZMMWORD PTR [rsp+320]
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1856]
vpermq zmm16, zmm16, 16
vpternlogq zmm5, zmm16, zmm31, 216
vmovdqu64 zmm6, ZMMWORD PTR [rsp+384]
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1920]
vpermq zmm16, zmm16, 16
vpternlogq zmm6, zmm16, zmm31, 216
vmovdqu64 zmm7, ZMMWORD PTR [rsp+448]
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1984]
vpermq zmm16, zmm16, 16
vpternlogq zmm7, zmm16, zmm31, 216
vpbroadcastq ymm8, QWORD PTR [rdi+4096]
vinserti64x4 zmm8, zmm8, ymm8, 1
vpbroadcastq ymm9, QWORD PTR [rdi+4104]
vinserti64x4 zmm9, zmm9, ymm9, 1
vpbroadcastq ymm10, QWORD PTR [rdi+4112]
vinserti64x4 zmm10, zmm10, ymm10, 1
vpbroadcastq ymm11, QWORD PTR [rdi+4120]
vinserti64x4 zmm11, zmm11, ymm11, 1
vpbroadcastq ymm12, QWORD PTR [rdi+4128]
vinserti64x4 zmm12, zmm12, ymm12, 1
vpbroadcastq ymm13, QWORD PTR [rdi+4136]
vinserti64x4 zmm13, zmm13, ymm13, 1
vpbroadcastq ymm14, QWORD PTR [rdi+4144]
vinserti64x4 zmm14, zmm14, ymm14, 1
vpbroadcastq ymm15, QWORD PTR [rdi+4152]
vinserti64x4 zmm15, zmm15, ymm15, 1
call {vg_p384_mul8_ifma}
vpbroadcastq ymm8, QWORD PTR [rdi+4096]
vinserti64x4 zmm8, zmm8, ymm8, 1
vpbroadcastq ymm9, QWORD PTR [rdi+4104]
vinserti64x4 zmm9, zmm9, ymm9, 1
vpbroadcastq ymm10, QWORD PTR [rdi+4112]
vinserti64x4 zmm10, zmm10, ymm10, 1
vpbroadcastq ymm11, QWORD PTR [rdi+4120]
vinserti64x4 zmm11, zmm11, ymm11, 1
vpbroadcastq ymm12, QWORD PTR [rdi+4128]
vinserti64x4 zmm12, zmm12, ymm12, 1
vpbroadcastq ymm13, QWORD PTR [rdi+4136]
vinserti64x4 zmm13, zmm13, ymm13, 1
vpbroadcastq ymm14, QWORD PTR [rdi+4144]
vinserti64x4 zmm14, zmm14, ymm14, 1
vpbroadcastq ymm15, QWORD PTR [rdi+4152]
vinserti64x4 zmm15, zmm15, ymm15, 1
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+176]
vpermq zmm16, zmm0, 21
vpsubq zmm16, zmm16, zmm0
vmovdqu64 ZMMWORD PTR [rsp+1024], zmm16
vpternlogq zmm0, zmm8, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+512], zmm0
vpermq zmm16, zmm1, 21
vpsubq zmm16, zmm16, zmm1
vmovdqu64 ZMMWORD PTR [rsp+1088], zmm16
vpternlogq zmm1, zmm9, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+576], zmm1
vpermq zmm16, zmm2, 21
vpsubq zmm16, zmm16, zmm2
vmovdqu64 ZMMWORD PTR [rsp+1152], zmm16
vpternlogq zmm2, zmm10, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+640], zmm2
vpermq zmm16, zmm3, 21
vpsubq zmm16, zmm16, zmm3
vmovdqu64 ZMMWORD PTR [rsp+1216], zmm16
vpternlogq zmm3, zmm11, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+704], zmm3
vpermq zmm16, zmm4, 21
vpsubq zmm16, zmm16, zmm4
vmovdqu64 ZMMWORD PTR [rsp+1280], zmm16
vpternlogq zmm4, zmm12, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+768], zmm4
vpermq zmm16, zmm5, 21
vpsubq zmm16, zmm16, zmm5
vmovdqu64 ZMMWORD PTR [rsp+1344], zmm16
vpternlogq zmm5, zmm13, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+832], zmm5
vpermq zmm16, zmm6, 21
vpsubq zmm16, zmm16, zmm6
vmovdqu64 ZMMWORD PTR [rsp+1408], zmm16
vpternlogq zmm6, zmm14, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+896], zmm6
vpermq zmm16, zmm7, 21
vpsubq zmm16, zmm16, zmm7
vmovdqu64 ZMMWORD PTR [rsp+1472], zmm16
vpternlogq zmm7, zmm15, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+960], zmm7
21:
mov QWORD PTR [r10+240], r13
mov QWORD PTR [r10+248], r13
mov QWORD PTR [r10+256], r13
mov QWORD PTR [r10+264], r13
mov QWORD PTR [r10+272], r12
mov QWORD PTR [r10+280], r12
mov QWORD PTR [r10+288], r12
mov QWORD PTR [r10+296], r12
mov QWORD PTR [rsp+3584], r15
mov QWORD PTR [rsp+3592], r15
mov QWORD PTR [rsp+3600], r15
mov QWORD PTR [rsp+3608], r15
mov QWORD PTR [rsp+3616], r14
mov QWORD PTR [rsp+3624], r14
mov QWORD PTR [rsp+3632], r14
mov QWORD PTR [rsp+3640], r14
add rbx, 1
cmp rbx, 16
je 22f
call {vg_p384_hcomb_point_ifma_r2}
vmovdqu64 YMMWORD PTR [rsp+0], ymm0
vmovdqu64 YMMWORD PTR [rsp+64], ymm1
vmovdqu64 YMMWORD PTR [rsp+128], ymm2
vmovdqu64 YMMWORD PTR [rsp+192], ymm3
vmovdqu64 YMMWORD PTR [rsp+256], ymm4
vmovdqu64 YMMWORD PTR [rsp+320], ymm5
vmovdqu64 YMMWORD PTR [rsp+384], ymm6
vmovdqu64 YMMWORD PTR [rsp+448], ymm7
mov r15, r12
call {vg_p384_hcomb_point_ifma_r3}
vmovdqu64 YMMWORD PTR [rsp+32], ymm0
vmovdqu64 YMMWORD PTR [rsp+96], ymm1
vmovdqu64 YMMWORD PTR [rsp+160], ymm2
vmovdqu64 YMMWORD PTR [rsp+224], ymm3
vmovdqu64 YMMWORD PTR [rsp+288], ymm4
vmovdqu64 YMMWORD PTR [rsp+352], ymm5
vmovdqu64 YMMWORD PTR [rsp+416], ymm6
vmovdqu64 YMMWORD PTR [rsp+480], ymm7
mov r14, r12
call {vg_p384_hcomb_point_ifma_r0}
vmovdqu64 YMMWORD PTR [rdi+4160], ymm0
vmovdqu64 YMMWORD PTR [rdi+4224], ymm1
vmovdqu64 YMMWORD PTR [rdi+4288], ymm2
vmovdqu64 YMMWORD PTR [rdi+4352], ymm3
vmovdqu64 YMMWORD PTR [rdi+4416], ymm4
vmovdqu64 YMMWORD PTR [rdi+4480], ymm5
vmovdqu64 YMMWORD PTR [rdi+4544], ymm6
vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
mov r13, r12
call {vg_p384_hcomb_point_ifma_r1}
vmovdqu64 YMMWORD PTR [rdi+4192], ymm0
vmovdqu64 YMMWORD PTR [rdi+4256], ymm1
vmovdqu64 YMMWORD PTR [rdi+4320], ymm2
vmovdqu64 YMMWORD PTR [rdi+4384], ymm3
vmovdqu64 YMMWORD PTR [rdi+4448], ymm4
vmovdqu64 YMMWORD PTR [rdi+4512], ymm5
vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
vmovdqu64 YMMWORD PTR [rdi+4640], ymm7
22:
vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
vmovdqu64 zmm0, ZMMWORD PTR [rdi+4672]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5184]
vmovdqu64 zmm8, ZMMWORD PTR [rdi+4160]
vpternlogq zmm0, zmm16, zmm29, 216
vpternlogq zmm8, zmm16, zmm29, 216
vmovdqu64 zmm1, ZMMWORD PTR [rdi+4736]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5248]
vmovdqu64 zmm9, ZMMWORD PTR [rdi+4224]
vpternlogq zmm1, zmm16, zmm29, 216
vpternlogq zmm9, zmm16, zmm29, 216
vmovdqu64 zmm2, ZMMWORD PTR [rdi+4800]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5312]
vmovdqu64 zmm10, ZMMWORD PTR [rdi+4288]
vpternlogq zmm2, zmm16, zmm29, 216
vpternlogq zmm10, zmm16, zmm29, 216
vmovdqu64 zmm3, ZMMWORD PTR [rdi+4864]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5376]
vmovdqu64 zmm11, ZMMWORD PTR [rdi+4352]
vpternlogq zmm3, zmm16, zmm29, 216
vpternlogq zmm11, zmm16, zmm29, 216
vmovdqu64 zmm4, ZMMWORD PTR [rdi+4928]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5440]
vmovdqu64 zmm12, ZMMWORD PTR [rdi+4416]
vpternlogq zmm4, zmm16, zmm29, 216
vpternlogq zmm12, zmm16, zmm29, 216
vmovdqu64 zmm5, ZMMWORD PTR [rdi+4992]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5504]
vmovdqu64 zmm13, ZMMWORD PTR [rdi+4480]
vpternlogq zmm5, zmm16, zmm29, 216
vpternlogq zmm13, zmm16, zmm29, 216
vmovdqu64 zmm6, ZMMWORD PTR [rdi+5056]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5568]
vmovdqu64 zmm14, ZMMWORD PTR [rdi+4544]
vpternlogq zmm6, zmm16, zmm29, 216
vpternlogq zmm14, zmm16, zmm29, 216
vmovdqu64 zmm7, ZMMWORD PTR [rdi+5120]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5632]
vmovdqu64 zmm15, ZMMWORD PTR [rdi+4608]
vpternlogq zmm7, zmm16, zmm29, 216
vpternlogq zmm15, zmm16, zmm29, 216
call {vg_p384_mul8_ifma}
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
vbroadcasti64x4 zmm30, YMMWORD PTR [r10+152]
vmovdqu64 ZMMWORD PTR [rdi+4160], zmm0
vpermq zmm8, zmm0, 255
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4672]
vpermq zmm16, zmm16, 48
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5184]
vpternlogq zmm16, zmm17, zmm30, 216
vpternlogq zmm16, zmm0, zmm31, 216
vmovdqa64 zmm0, zmm16
vmovdqu64 ZMMWORD PTR [rdi+4224], zmm1
vpermq zmm9, zmm1, 255
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4736]
vpermq zmm16, zmm16, 48
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5248]
vpternlogq zmm16, zmm17, zmm30, 216
vpternlogq zmm16, zmm1, zmm31, 216
vmovdqa64 zmm1, zmm16
vmovdqu64 ZMMWORD PTR [rdi+4288], zmm2
vpermq zmm10, zmm2, 255
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4800]
vpermq zmm16, zmm16, 48
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5312]
vpternlogq zmm16, zmm17, zmm30, 216
vpternlogq zmm16, zmm2, zmm31, 216
vmovdqa64 zmm2, zmm16
vmovdqu64 ZMMWORD PTR [rdi+4352], zmm3
vpermq zmm11, zmm3, 255
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4864]
vpermq zmm16, zmm16, 48
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5376]
vpternlogq zmm16, zmm17, zmm30, 216
vpternlogq zmm16, zmm3, zmm31, 216
vmovdqa64 zmm3, zmm16
vmovdqu64 ZMMWORD PTR [rdi+4416], zmm4
vpermq zmm12, zmm4, 255
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4928]
vpermq zmm16, zmm16, 48
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5440]
vpternlogq zmm16, zmm17, zmm30, 216
vpternlogq zmm16, zmm4, zmm31, 216
vmovdqa64 zmm4, zmm16
vmovdqu64 ZMMWORD PTR [rdi+4480], zmm5
vpermq zmm13, zmm5, 255
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4992]
vpermq zmm16, zmm16, 48
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5504]
vpternlogq zmm16, zmm17, zmm30, 216
vpternlogq zmm16, zmm5, zmm31, 216
vmovdqa64 zmm5, zmm16
vmovdqu64 ZMMWORD PTR [rdi+4544], zmm6
vpermq zmm14, zmm6, 255
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5056]
vpermq zmm16, zmm16, 48
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5568]
vpternlogq zmm16, zmm17, zmm30, 216
vpternlogq zmm16, zmm6, zmm31, 216
vmovdqa64 zmm6, zmm16
vmovdqu64 ZMMWORD PTR [rdi+4608], zmm7
vpermq zmm15, zmm7, 255
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5120]
vpermq zmm16, zmm16, 48
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5632]
vpternlogq zmm16, zmm17, zmm30, 216
vpternlogq zmm16, zmm7, zmm31, 216
vmovdqa64 zmm7, zmm16
call {vg_p384_mul8_ifma}
vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
vpermq zmm8, zmm0, 255
vpaddq zmm16, zmm0, zmm0
vpaddq zmm16, zmm16, zmm8
vmovdqu64 zmm17, ZMMWORD PTR [rdi+4160]
vpsubq zmm16, zmm17, zmm16
vpsubq zmm18, zmm0, zmm16
vpternlogq zmm8, zmm18, zmm30, 216
vpternlogq zmm0, zmm16, zmm30, 216
vmovdqu64 ZMMWORD PTR [rdi+5696], zmm0
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4672]
vpermq zmm16, zmm16, 149
vpternlogq zmm16, zmm17, zmm29, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+5184]
vpternlogq zmm16, zmm18, zmm30, 216
vmovdqa64 zmm0, zmm16
vpermq zmm9, zmm1, 255
vpaddq zmm16, zmm1, zmm1
vpaddq zmm16, zmm16, zmm9
vmovdqu64 zmm17, ZMMWORD PTR [rdi+4224]
vpsubq zmm16, zmm17, zmm16
vpsubq zmm18, zmm1, zmm16
vpternlogq zmm9, zmm18, zmm30, 216
vpternlogq zmm1, zmm16, zmm30, 216
vmovdqu64 ZMMWORD PTR [rdi+5760], zmm1
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4736]
vpermq zmm16, zmm16, 149
vpternlogq zmm16, zmm17, zmm29, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+5248]
vpternlogq zmm16, zmm18, zmm30, 216
vmovdqa64 zmm1, zmm16
vpermq zmm10, zmm2, 255
vpaddq zmm16, zmm2, zmm2
vpaddq zmm16, zmm16, zmm10
vmovdqu64 zmm17, ZMMWORD PTR [rdi+4288]
vpsubq zmm16, zmm17, zmm16
vpsubq zmm18, zmm2, zmm16
vpternlogq zmm10, zmm18, zmm30, 216
vpternlogq zmm2, zmm16, zmm30, 216
vmovdqu64 ZMMWORD PTR [rdi+5824], zmm2
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4800]
vpermq zmm16, zmm16, 149
vpternlogq zmm16, zmm17, zmm29, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+5312]
vpternlogq zmm16, zmm18, zmm30, 216
vmovdqa64 zmm2, zmm16
vpermq zmm11, zmm3, 255
vpaddq zmm16, zmm3, zmm3
vpaddq zmm16, zmm16, zmm11
vmovdqu64 zmm17, ZMMWORD PTR [rdi+4352]
vpsubq zmm16, zmm17, zmm16
vpsubq zmm18, zmm3, zmm16
vpternlogq zmm11, zmm18, zmm30, 216
vpternlogq zmm3, zmm16, zmm30, 216
vmovdqu64 ZMMWORD PTR [rdi+5888], zmm3
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4864]
vpermq zmm16, zmm16, 149
vpternlogq zmm16, zmm17, zmm29, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+5376]
vpternlogq zmm16, zmm18, zmm30, 216
vmovdqa64 zmm3, zmm16
vpermq zmm12, zmm4, 255
vpaddq zmm16, zmm4, zmm4
vpaddq zmm16, zmm16, zmm12
vmovdqu64 zmm17, ZMMWORD PTR [rdi+4416]
vpsubq zmm16, zmm17, zmm16
vpsubq zmm18, zmm4, zmm16
vpternlogq zmm12, zmm18, zmm30, 216
vpternlogq zmm4, zmm16, zmm30, 216
vmovdqu64 ZMMWORD PTR [rdi+5952], zmm4
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4928]
vpermq zmm16, zmm16, 149
vpternlogq zmm16, zmm17, zmm29, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+5440]
vpternlogq zmm16, zmm18, zmm30, 216
vmovdqa64 zmm4, zmm16
vpermq zmm13, zmm5, 255
vpaddq zmm16, zmm5, zmm5
vpaddq zmm16, zmm16, zmm13
vmovdqu64 zmm17, ZMMWORD PTR [rdi+4480]
vpsubq zmm16, zmm17, zmm16
vpsubq zmm18, zmm5, zmm16
vpternlogq zmm13, zmm18, zmm30, 216
vpternlogq zmm5, zmm16, zmm30, 216
vmovdqu64 ZMMWORD PTR [rdi+6016], zmm5
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4992]
vpermq zmm16, zmm16, 149
vpternlogq zmm16, zmm17, zmm29, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+5504]
vpternlogq zmm16, zmm18, zmm30, 216
vmovdqa64 zmm5, zmm16
vpermq zmm14, zmm6, 255
vpaddq zmm16, zmm6, zmm6
vpaddq zmm16, zmm16, zmm14
vmovdqu64 zmm17, ZMMWORD PTR [rdi+4544]
vpsubq zmm16, zmm17, zmm16
vpsubq zmm18, zmm6, zmm16
vpternlogq zmm14, zmm18, zmm30, 216
vpternlogq zmm6, zmm16, zmm30, 216
vmovdqu64 ZMMWORD PTR [rdi+6080], zmm6
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5056]
vpermq zmm16, zmm16, 149
vpternlogq zmm16, zmm17, zmm29, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+5568]
vpternlogq zmm16, zmm18, zmm30, 216
vmovdqa64 zmm6, zmm16
vpermq zmm15, zmm7, 255
vpaddq zmm16, zmm7, zmm7
vpaddq zmm16, zmm16, zmm15
vmovdqu64 zmm17, ZMMWORD PTR [rdi+4608]
vpsubq zmm16, zmm17, zmm16
vpsubq zmm18, zmm7, zmm16
vpternlogq zmm15, zmm18, zmm30, 216
vpternlogq zmm7, zmm16, zmm30, 216
vmovdqu64 ZMMWORD PTR [rdi+6144], zmm7
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5120]
vpermq zmm16, zmm16, 149
vpternlogq zmm16, zmm17, zmm29, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+5632]
vpternlogq zmm16, zmm18, zmm30, 216
vmovdqa64 zmm7, zmm16
call {vg_p384_mul8_ifma}
vbroadcasti64x4 zmm27, YMMWORD PTR [r10+136]
vbroadcasti64x4 zmm28, YMMWORD PTR [r10+128]
vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
vmovdqu64 zmm30, ZMMWORD PTR [r10+240]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5696]
vmovdqa64 zmm17, zmm16
vpternlogq zmm17, zmm0, zmm29, 216
vpermq zmm17, zmm17, 161
vpermq zmm18, zmm0, 255
vpsubq zmm18, zmm0, zmm18
vpternlogq zmm17, zmm18, zmm28, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+4672]
vpternlogq zmm17, zmm18, zmm30, 216
vmovdqu64 ZMMWORD PTR [rdi+4672], zmm17
vpternlogq zmm16, zmm0, zmm27, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+4160]
vpternlogq zmm16, zmm18, zmm30, 216
vpermq zmm16, zmm16, 21
vpsubq zmm16, zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdi+5184], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5760]
vmovdqa64 zmm17, zmm16
vpternlogq zmm17, zmm1, zmm29, 216
vpermq zmm17, zmm17, 161
vpermq zmm18, zmm1, 255
vpsubq zmm18, zmm1, zmm18
vpternlogq zmm17, zmm18, zmm28, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+4736]
vpternlogq zmm17, zmm18, zmm30, 216
vmovdqu64 ZMMWORD PTR [rdi+4736], zmm17
vpternlogq zmm16, zmm1, zmm27, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+4224]
vpternlogq zmm16, zmm18, zmm30, 216
vpermq zmm16, zmm16, 21
vpsubq zmm16, zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdi+5248], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5824]
vmovdqa64 zmm17, zmm16
vpternlogq zmm17, zmm2, zmm29, 216
vpermq zmm17, zmm17, 161
vpermq zmm18, zmm2, 255
vpsubq zmm18, zmm2, zmm18
vpternlogq zmm17, zmm18, zmm28, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+4800]
vpternlogq zmm17, zmm18, zmm30, 216
vmovdqu64 ZMMWORD PTR [rdi+4800], zmm17
vpternlogq zmm16, zmm2, zmm27, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+4288]
vpternlogq zmm16, zmm18, zmm30, 216
vpermq zmm16, zmm16, 21
vpsubq zmm16, zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdi+5312], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5888]
vmovdqa64 zmm17, zmm16
vpternlogq zmm17, zmm3, zmm29, 216
vpermq zmm17, zmm17, 161
vpermq zmm18, zmm3, 255
vpsubq zmm18, zmm3, zmm18
vpternlogq zmm17, zmm18, zmm28, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+4864]
vpternlogq zmm17, zmm18, zmm30, 216
vmovdqu64 ZMMWORD PTR [rdi+4864], zmm17
vpternlogq zmm16, zmm3, zmm27, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+4352]
vpternlogq zmm16, zmm18, zmm30, 216
vpermq zmm16, zmm16, 21
vpsubq zmm16, zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdi+5376], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5952]
vmovdqa64 zmm17, zmm16
vpternlogq zmm17, zmm4, zmm29, 216
vpermq zmm17, zmm17, 161
vpermq zmm18, zmm4, 255
vpsubq zmm18, zmm4, zmm18
vpternlogq zmm17, zmm18, zmm28, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+4928]
vpternlogq zmm17, zmm18, zmm30, 216
vmovdqu64 ZMMWORD PTR [rdi+4928], zmm17
vpternlogq zmm16, zmm4, zmm27, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+4416]
vpternlogq zmm16, zmm18, zmm30, 216
vpermq zmm16, zmm16, 21
vpsubq zmm16, zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdi+5440], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [rdi+6016]
vmovdqa64 zmm17, zmm16
vpternlogq zmm17, zmm5, zmm29, 216
vpermq zmm17, zmm17, 161
vpermq zmm18, zmm5, 255
vpsubq zmm18, zmm5, zmm18
vpternlogq zmm17, zmm18, zmm28, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+4992]
vpternlogq zmm17, zmm18, zmm30, 216
vmovdqu64 ZMMWORD PTR [rdi+4992], zmm17
vpternlogq zmm16, zmm5, zmm27, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+4480]
vpternlogq zmm16, zmm18, zmm30, 216
vpermq zmm16, zmm16, 21
vpsubq zmm16, zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdi+5504], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [rdi+6080]
vmovdqa64 zmm17, zmm16
vpternlogq zmm17, zmm6, zmm29, 216
vpermq zmm17, zmm17, 161
vpermq zmm18, zmm6, 255
vpsubq zmm18, zmm6, zmm18
vpternlogq zmm17, zmm18, zmm28, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+5056]
vpternlogq zmm17, zmm18, zmm30, 216
vmovdqu64 ZMMWORD PTR [rdi+5056], zmm17
vpternlogq zmm16, zmm6, zmm27, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+4544]
vpternlogq zmm16, zmm18, zmm30, 216
vpermq zmm16, zmm16, 21
vpsubq zmm16, zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdi+5568], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [rdi+6144]
vmovdqa64 zmm17, zmm16
vpternlogq zmm17, zmm7, zmm29, 216
vpermq zmm17, zmm17, 161
vpermq zmm18, zmm7, 255
vpsubq zmm18, zmm7, zmm18
vpternlogq zmm17, zmm18, zmm28, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+5120]
vpternlogq zmm17, zmm18, zmm30, 216
vmovdqu64 ZMMWORD PTR [rdi+5120], zmm17
vpternlogq zmm16, zmm7, zmm27, 216
vmovdqu64 zmm18, ZMMWORD PTR [rdi+4608]
vpternlogq zmm16, zmm18, zmm30, 216
vpermq zmm16, zmm16, 21
vpsubq zmm16, zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rdi+5632], zmm16
vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
vmovdqu64 zmm0, ZMMWORD PTR [rsp+512]
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1024]
vmovdqu64 zmm8, ZMMWORD PTR [rsp+0]
vpternlogq zmm0, zmm16, zmm29, 216
vpternlogq zmm8, zmm16, zmm29, 216
vmovdqu64 zmm1, ZMMWORD PTR [rsp+576]
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1088]
vmovdqu64 zmm9, ZMMWORD PTR [rsp+64]
vpternlogq zmm1, zmm16, zmm29, 216
vpternlogq zmm9, zmm16, zmm29, 216
vmovdqu64 zmm2, ZMMWORD PTR [rsp+640]
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1152]
vmovdqu64 zmm10, ZMMWORD PTR [rsp+128]
vpternlogq zmm2, zmm16, zmm29, 216
vpternlogq zmm10, zmm16, zmm29, 216
vmovdqu64 zmm3, ZMMWORD PTR [rsp+704]
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1216]
vmovdqu64 zmm11, ZMMWORD PTR [rsp+192]
vpternlogq zmm3, zmm16, zmm29, 216
vpternlogq zmm11, zmm16, zmm29, 216
vmovdqu64 zmm4, ZMMWORD PTR [rsp+768]
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1280]
vmovdqu64 zmm12, ZMMWORD PTR [rsp+256]
vpternlogq zmm4, zmm16, zmm29, 216
vpternlogq zmm12, zmm16, zmm29, 216
vmovdqu64 zmm5, ZMMWORD PTR [rsp+832]
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1344]
vmovdqu64 zmm13, ZMMWORD PTR [rsp+320]
vpternlogq zmm5, zmm16, zmm29, 216
vpternlogq zmm13, zmm16, zmm29, 216
vmovdqu64 zmm6, ZMMWORD PTR [rsp+896]
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1408]
vmovdqu64 zmm14, ZMMWORD PTR [rsp+384]
vpternlogq zmm6, zmm16, zmm29, 216
vpternlogq zmm14, zmm16, zmm29, 216
vmovdqu64 zmm7, ZMMWORD PTR [rsp+960]
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1472]
vmovdqu64 zmm15, ZMMWORD PTR [rsp+448]
vpternlogq zmm7, zmm16, zmm29, 216
vpternlogq zmm15, zmm16, zmm29, 216
call {vg_p384_mul8_ifma}
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
vbroadcasti64x4 zmm30, YMMWORD PTR [r10+152]
vmovdqu64 ZMMWORD PTR [rsp+0], zmm0
vpermq zmm8, zmm0, 255
vmovdqu64 zmm16, ZMMWORD PTR [rsp+512]
vpermq zmm16, zmm16, 48
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1024]
vpternlogq zmm16, zmm17, zmm30, 216
vpternlogq zmm16, zmm0, zmm31, 216
vmovdqa64 zmm0, zmm16
vmovdqu64 ZMMWORD PTR [rsp+64], zmm1
vpermq zmm9, zmm1, 255
vmovdqu64 zmm16, ZMMWORD PTR [rsp+576]
vpermq zmm16, zmm16, 48
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1088]
vpternlogq zmm16, zmm17, zmm30, 216
vpternlogq zmm16, zmm1, zmm31, 216
vmovdqa64 zmm1, zmm16
vmovdqu64 ZMMWORD PTR [rsp+128], zmm2
vpermq zmm10, zmm2, 255
vmovdqu64 zmm16, ZMMWORD PTR [rsp+640]
vpermq zmm16, zmm16, 48
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1152]
vpternlogq zmm16, zmm17, zmm30, 216
vpternlogq zmm16, zmm2, zmm31, 216
vmovdqa64 zmm2, zmm16
vmovdqu64 ZMMWORD PTR [rsp+192], zmm3
vpermq zmm11, zmm3, 255
vmovdqu64 zmm16, ZMMWORD PTR [rsp+704]
vpermq zmm16, zmm16, 48
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1216]
vpternlogq zmm16, zmm17, zmm30, 216
vpternlogq zmm16, zmm3, zmm31, 216
vmovdqa64 zmm3, zmm16
vmovdqu64 ZMMWORD PTR [rsp+256], zmm4
vpermq zmm12, zmm4, 255
vmovdqu64 zmm16, ZMMWORD PTR [rsp+768]
vpermq zmm16, zmm16, 48
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1280]
vpternlogq zmm16, zmm17, zmm30, 216
vpternlogq zmm16, zmm4, zmm31, 216
vmovdqa64 zmm4, zmm16
vmovdqu64 ZMMWORD PTR [rsp+320], zmm5
vpermq zmm13, zmm5, 255
vmovdqu64 zmm16, ZMMWORD PTR [rsp+832]
vpermq zmm16, zmm16, 48
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1344]
vpternlogq zmm16, zmm17, zmm30, 216
vpternlogq zmm16, zmm5, zmm31, 216
vmovdqa64 zmm5, zmm16
vmovdqu64 ZMMWORD PTR [rsp+384], zmm6
vpermq zmm14, zmm6, 255
vmovdqu64 zmm16, ZMMWORD PTR [rsp+896]
vpermq zmm16, zmm16, 48
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1408]
vpternlogq zmm16, zmm17, zmm30, 216
vpternlogq zmm16, zmm6, zmm31, 216
vmovdqa64 zmm6, zmm16
vmovdqu64 ZMMWORD PTR [rsp+448], zmm7
vpermq zmm15, zmm7, 255
vmovdqu64 zmm16, ZMMWORD PTR [rsp+960]
vpermq zmm16, zmm16, 48
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1472]
vpternlogq zmm16, zmm17, zmm30, 216
vpternlogq zmm16, zmm7, zmm31, 216
vmovdqa64 zmm7, zmm16
call {vg_p384_mul8_ifma}
vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
vpermq zmm8, zmm0, 255
vpaddq zmm16, zmm0, zmm0
vpaddq zmm16, zmm16, zmm8
vmovdqu64 zmm17, ZMMWORD PTR [rsp+0]
vpsubq zmm16, zmm17, zmm16
vpsubq zmm18, zmm0, zmm16
vpternlogq zmm8, zmm18, zmm30, 216
vpternlogq zmm0, zmm16, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+1536], zmm0
vmovdqu64 zmm16, ZMMWORD PTR [rsp+512]
vpermq zmm16, zmm16, 149
vpternlogq zmm16, zmm17, zmm29, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+1024]
vpternlogq zmm16, zmm18, zmm30, 216
vmovdqa64 zmm0, zmm16
vpermq zmm9, zmm1, 255
vpaddq zmm16, zmm1, zmm1
vpaddq zmm16, zmm16, zmm9
vmovdqu64 zmm17, ZMMWORD PTR [rsp+64]
vpsubq zmm16, zmm17, zmm16
vpsubq zmm18, zmm1, zmm16
vpternlogq zmm9, zmm18, zmm30, 216
vpternlogq zmm1, zmm16, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+1600], zmm1
vmovdqu64 zmm16, ZMMWORD PTR [rsp+576]
vpermq zmm16, zmm16, 149
vpternlogq zmm16, zmm17, zmm29, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+1088]
vpternlogq zmm16, zmm18, zmm30, 216
vmovdqa64 zmm1, zmm16
vpermq zmm10, zmm2, 255
vpaddq zmm16, zmm2, zmm2
vpaddq zmm16, zmm16, zmm10
vmovdqu64 zmm17, ZMMWORD PTR [rsp+128]
vpsubq zmm16, zmm17, zmm16
vpsubq zmm18, zmm2, zmm16
vpternlogq zmm10, zmm18, zmm30, 216
vpternlogq zmm2, zmm16, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+1664], zmm2
vmovdqu64 zmm16, ZMMWORD PTR [rsp+640]
vpermq zmm16, zmm16, 149
vpternlogq zmm16, zmm17, zmm29, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+1152]
vpternlogq zmm16, zmm18, zmm30, 216
vmovdqa64 zmm2, zmm16
vpermq zmm11, zmm3, 255
vpaddq zmm16, zmm3, zmm3
vpaddq zmm16, zmm16, zmm11
vmovdqu64 zmm17, ZMMWORD PTR [rsp+192]
vpsubq zmm16, zmm17, zmm16
vpsubq zmm18, zmm3, zmm16
vpternlogq zmm11, zmm18, zmm30, 216
vpternlogq zmm3, zmm16, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+1728], zmm3
vmovdqu64 zmm16, ZMMWORD PTR [rsp+704]
vpermq zmm16, zmm16, 149
vpternlogq zmm16, zmm17, zmm29, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+1216]
vpternlogq zmm16, zmm18, zmm30, 216
vmovdqa64 zmm3, zmm16
vpermq zmm12, zmm4, 255
vpaddq zmm16, zmm4, zmm4
vpaddq zmm16, zmm16, zmm12
vmovdqu64 zmm17, ZMMWORD PTR [rsp+256]
vpsubq zmm16, zmm17, zmm16
vpsubq zmm18, zmm4, zmm16
vpternlogq zmm12, zmm18, zmm30, 216
vpternlogq zmm4, zmm16, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+1792], zmm4
vmovdqu64 zmm16, ZMMWORD PTR [rsp+768]
vpermq zmm16, zmm16, 149
vpternlogq zmm16, zmm17, zmm29, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+1280]
vpternlogq zmm16, zmm18, zmm30, 216
vmovdqa64 zmm4, zmm16
vpermq zmm13, zmm5, 255
vpaddq zmm16, zmm5, zmm5
vpaddq zmm16, zmm16, zmm13
vmovdqu64 zmm17, ZMMWORD PTR [rsp+320]
vpsubq zmm16, zmm17, zmm16
vpsubq zmm18, zmm5, zmm16
vpternlogq zmm13, zmm18, zmm30, 216
vpternlogq zmm5, zmm16, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+1856], zmm5
vmovdqu64 zmm16, ZMMWORD PTR [rsp+832]
vpermq zmm16, zmm16, 149
vpternlogq zmm16, zmm17, zmm29, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+1344]
vpternlogq zmm16, zmm18, zmm30, 216
vmovdqa64 zmm5, zmm16
vpermq zmm14, zmm6, 255
vpaddq zmm16, zmm6, zmm6
vpaddq zmm16, zmm16, zmm14
vmovdqu64 zmm17, ZMMWORD PTR [rsp+384]
vpsubq zmm16, zmm17, zmm16
vpsubq zmm18, zmm6, zmm16
vpternlogq zmm14, zmm18, zmm30, 216
vpternlogq zmm6, zmm16, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+1920], zmm6
vmovdqu64 zmm16, ZMMWORD PTR [rsp+896]
vpermq zmm16, zmm16, 149
vpternlogq zmm16, zmm17, zmm29, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+1408]
vpternlogq zmm16, zmm18, zmm30, 216
vmovdqa64 zmm6, zmm16
vpermq zmm15, zmm7, 255
vpaddq zmm16, zmm7, zmm7
vpaddq zmm16, zmm16, zmm15
vmovdqu64 zmm17, ZMMWORD PTR [rsp+448]
vpsubq zmm16, zmm17, zmm16
vpsubq zmm18, zmm7, zmm16
vpternlogq zmm15, zmm18, zmm30, 216
vpternlogq zmm7, zmm16, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+1984], zmm7
vmovdqu64 zmm16, ZMMWORD PTR [rsp+960]
vpermq zmm16, zmm16, 149
vpternlogq zmm16, zmm17, zmm29, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+1472]
vpternlogq zmm16, zmm18, zmm30, 216
vmovdqa64 zmm7, zmm16
call {vg_p384_mul8_ifma}
vbroadcasti64x4 zmm27, YMMWORD PTR [r10+136]
vbroadcasti64x4 zmm28, YMMWORD PTR [r10+128]
vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
vmovdqu64 zmm30, ZMMWORD PTR [rsp+3584]
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1536]
vmovdqa64 zmm17, zmm16
vpternlogq zmm17, zmm0, zmm29, 216
vpermq zmm17, zmm17, 161
vpermq zmm18, zmm0, 255
vpsubq zmm18, zmm0, zmm18
vpternlogq zmm17, zmm18, zmm28, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+512]
vpternlogq zmm17, zmm18, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+512], zmm17
vpternlogq zmm16, zmm0, zmm27, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+0]
vpternlogq zmm16, zmm18, zmm30, 216
vpermq zmm16, zmm16, 21
vpsubq zmm16, zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rsp+1024], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1600]
vmovdqa64 zmm17, zmm16
vpternlogq zmm17, zmm1, zmm29, 216
vpermq zmm17, zmm17, 161
vpermq zmm18, zmm1, 255
vpsubq zmm18, zmm1, zmm18
vpternlogq zmm17, zmm18, zmm28, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+576]
vpternlogq zmm17, zmm18, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+576], zmm17
vpternlogq zmm16, zmm1, zmm27, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+64]
vpternlogq zmm16, zmm18, zmm30, 216
vpermq zmm16, zmm16, 21
vpsubq zmm16, zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rsp+1088], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1664]
vmovdqa64 zmm17, zmm16
vpternlogq zmm17, zmm2, zmm29, 216
vpermq zmm17, zmm17, 161
vpermq zmm18, zmm2, 255
vpsubq zmm18, zmm2, zmm18
vpternlogq zmm17, zmm18, zmm28, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+640]
vpternlogq zmm17, zmm18, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+640], zmm17
vpternlogq zmm16, zmm2, zmm27, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+128]
vpternlogq zmm16, zmm18, zmm30, 216
vpermq zmm16, zmm16, 21
vpsubq zmm16, zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rsp+1152], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1728]
vmovdqa64 zmm17, zmm16
vpternlogq zmm17, zmm3, zmm29, 216
vpermq zmm17, zmm17, 161
vpermq zmm18, zmm3, 255
vpsubq zmm18, zmm3, zmm18
vpternlogq zmm17, zmm18, zmm28, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+704]
vpternlogq zmm17, zmm18, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+704], zmm17
vpternlogq zmm16, zmm3, zmm27, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+192]
vpternlogq zmm16, zmm18, zmm30, 216
vpermq zmm16, zmm16, 21
vpsubq zmm16, zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rsp+1216], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1792]
vmovdqa64 zmm17, zmm16
vpternlogq zmm17, zmm4, zmm29, 216
vpermq zmm17, zmm17, 161
vpermq zmm18, zmm4, 255
vpsubq zmm18, zmm4, zmm18
vpternlogq zmm17, zmm18, zmm28, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+768]
vpternlogq zmm17, zmm18, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+768], zmm17
vpternlogq zmm16, zmm4, zmm27, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+256]
vpternlogq zmm16, zmm18, zmm30, 216
vpermq zmm16, zmm16, 21
vpsubq zmm16, zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rsp+1280], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1856]
vmovdqa64 zmm17, zmm16
vpternlogq zmm17, zmm5, zmm29, 216
vpermq zmm17, zmm17, 161
vpermq zmm18, zmm5, 255
vpsubq zmm18, zmm5, zmm18
vpternlogq zmm17, zmm18, zmm28, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+832]
vpternlogq zmm17, zmm18, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+832], zmm17
vpternlogq zmm16, zmm5, zmm27, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+320]
vpternlogq zmm16, zmm18, zmm30, 216
vpermq zmm16, zmm16, 21
vpsubq zmm16, zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rsp+1344], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1920]
vmovdqa64 zmm17, zmm16
vpternlogq zmm17, zmm6, zmm29, 216
vpermq zmm17, zmm17, 161
vpermq zmm18, zmm6, 255
vpsubq zmm18, zmm6, zmm18
vpternlogq zmm17, zmm18, zmm28, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+896]
vpternlogq zmm17, zmm18, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+896], zmm17
vpternlogq zmm16, zmm6, zmm27, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+384]
vpternlogq zmm16, zmm18, zmm30, 216
vpermq zmm16, zmm16, 21
vpsubq zmm16, zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rsp+1408], zmm16
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1984]
vmovdqa64 zmm17, zmm16
vpternlogq zmm17, zmm7, zmm29, 216
vpermq zmm17, zmm17, 161
vpermq zmm18, zmm7, 255
vpsubq zmm18, zmm7, zmm18
vpternlogq zmm17, zmm18, zmm28, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+960]
vpternlogq zmm17, zmm18, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+960], zmm17
vpternlogq zmm16, zmm7, zmm27, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+448]
vpternlogq zmm16, zmm18, zmm30, 216
vpermq zmm16, zmm16, 21
vpsubq zmm16, zmm16, zmm17
vmovdqu64 ZMMWORD PTR [rsp+1472], zmm16
cmp rbx, 16
jne 21b
vpbroadcastq ymm8, QWORD PTR [rdi+7040]
vinserti64x4 zmm8, zmm8, ymm8, 1
vpbroadcastq ymm9, QWORD PTR [rdi+7048]
vinserti64x4 zmm9, zmm9, ymm9, 1
vpbroadcastq ymm10, QWORD PTR [rdi+7056]
vinserti64x4 zmm10, zmm10, ymm10, 1
vpbroadcastq ymm11, QWORD PTR [rdi+7064]
vinserti64x4 zmm11, zmm11, ymm11, 1
vpbroadcastq ymm12, QWORD PTR [rdi+7072]
vinserti64x4 zmm12, zmm12, ymm12, 1
vpbroadcastq ymm13, QWORD PTR [rdi+7080]
vinserti64x4 zmm13, zmm13, ymm13, 1
vpbroadcastq ymm14, QWORD PTR [rdi+7088]
vinserti64x4 zmm14, zmm14, ymm14, 1
vpbroadcastq ymm15, QWORD PTR [rdi+7096]
vinserti64x4 zmm15, zmm15, ymm15, 1
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+136]
vbroadcasti64x4 zmm30, YMMWORD PTR [r10+160]
vmovdqu64 ZMMWORD PTR [rsp+3072], zmm8
vmovdqu64 zmm16, ZMMWORD PTR [rsp+512]
vpaddq zmm17, zmm16, zmm16
vpermq zmm17, zmm17, 170
vpermq zmm0, zmm16, 64
vpternlogq zmm0, zmm17, zmm31, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+0]
vpermq zmm18, zmm18, 64
vpternlogq zmm8, zmm18, zmm30, 216
vpternlogq zmm8, zmm17, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+3136], zmm9
vmovdqu64 zmm16, ZMMWORD PTR [rsp+576]
vpaddq zmm17, zmm16, zmm16
vpermq zmm17, zmm17, 170
vpermq zmm1, zmm16, 64
vpternlogq zmm1, zmm17, zmm31, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+64]
vpermq zmm18, zmm18, 64
vpternlogq zmm9, zmm18, zmm30, 216
vpternlogq zmm9, zmm17, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+3200], zmm10
vmovdqu64 zmm16, ZMMWORD PTR [rsp+640]
vpaddq zmm17, zmm16, zmm16
vpermq zmm17, zmm17, 170
vpermq zmm2, zmm16, 64
vpternlogq zmm2, zmm17, zmm31, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+128]
vpermq zmm18, zmm18, 64
vpternlogq zmm10, zmm18, zmm30, 216
vpternlogq zmm10, zmm17, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+3264], zmm11
vmovdqu64 zmm16, ZMMWORD PTR [rsp+704]
vpaddq zmm17, zmm16, zmm16
vpermq zmm17, zmm17, 170
vpermq zmm3, zmm16, 64
vpternlogq zmm3, zmm17, zmm31, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+192]
vpermq zmm18, zmm18, 64
vpternlogq zmm11, zmm18, zmm30, 216
vpternlogq zmm11, zmm17, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+3328], zmm12
vmovdqu64 zmm16, ZMMWORD PTR [rsp+768]
vpaddq zmm17, zmm16, zmm16
vpermq zmm17, zmm17, 170
vpermq zmm4, zmm16, 64
vpternlogq zmm4, zmm17, zmm31, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+256]
vpermq zmm18, zmm18, 64
vpternlogq zmm12, zmm18, zmm30, 216
vpternlogq zmm12, zmm17, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+3392], zmm13
vmovdqu64 zmm16, ZMMWORD PTR [rsp+832]
vpaddq zmm17, zmm16, zmm16
vpermq zmm17, zmm17, 170
vpermq zmm5, zmm16, 64
vpternlogq zmm5, zmm17, zmm31, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+320]
vpermq zmm18, zmm18, 64
vpternlogq zmm13, zmm18, zmm30, 216
vpternlogq zmm13, zmm17, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+3456], zmm14
vmovdqu64 zmm16, ZMMWORD PTR [rsp+896]
vpaddq zmm17, zmm16, zmm16
vpermq zmm17, zmm17, 170
vpermq zmm6, zmm16, 64
vpternlogq zmm6, zmm17, zmm31, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+384]
vpermq zmm18, zmm18, 64
vpternlogq zmm14, zmm18, zmm30, 216
vpternlogq zmm14, zmm17, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+3520], zmm15
vmovdqu64 zmm16, ZMMWORD PTR [rsp+960]
vpaddq zmm17, zmm16, zmm16
vpermq zmm17, zmm17, 170
vpermq zmm7, zmm16, 64
vpternlogq zmm7, zmm17, zmm31, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+448]
vpermq zmm18, zmm18, 64
vpternlogq zmm15, zmm18, zmm30, 216
vpternlogq zmm15, zmm17, zmm31, 216
call {vg_p384_mul8_ifma}
vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+152]
vmovdqu64 ZMMWORD PTR [rsp+1536], zmm0
vmovdqu64 zmm16, ZMMWORD PTR [rsp+512]
vpermq zmm17, zmm0, 0
vpermq zmm8, zmm0, 85
vpermq zmm0, zmm16, 255
vpsubq zmm18, zmm0, zmm17
vpaddq zmm17, zmm0, zmm17
vpaddq zmm19, zmm16, zmm16
vpermq zmm20, zmm16, 0
vpternlogq zmm0, zmm18, zmm29, 216
vpternlogq zmm0, zmm19, zmm30, 216
vpternlogq zmm0, zmm8, zmm31, 216
vpternlogq zmm8, zmm17, zmm29, 216
vpternlogq zmm8, zmm20, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+1600], zmm1
vmovdqu64 zmm16, ZMMWORD PTR [rsp+576]
vpermq zmm17, zmm1, 0
vpermq zmm9, zmm1, 85
vpermq zmm1, zmm16, 255
vpsubq zmm18, zmm1, zmm17
vpaddq zmm17, zmm1, zmm17
vpaddq zmm19, zmm16, zmm16
vpermq zmm20, zmm16, 0
vpternlogq zmm1, zmm18, zmm29, 216
vpternlogq zmm1, zmm19, zmm30, 216
vpternlogq zmm1, zmm9, zmm31, 216
vpternlogq zmm9, zmm17, zmm29, 216
vpternlogq zmm9, zmm20, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+1664], zmm2
vmovdqu64 zmm16, ZMMWORD PTR [rsp+640]
vpermq zmm17, zmm2, 0
vpermq zmm10, zmm2, 85
vpermq zmm2, zmm16, 255
vpsubq zmm18, zmm2, zmm17
vpaddq zmm17, zmm2, zmm17
vpaddq zmm19, zmm16, zmm16
vpermq zmm20, zmm16, 0
vpternlogq zmm2, zmm18, zmm29, 216
vpternlogq zmm2, zmm19, zmm30, 216
vpternlogq zmm2, zmm10, zmm31, 216
vpternlogq zmm10, zmm17, zmm29, 216
vpternlogq zmm10, zmm20, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+1728], zmm3
vmovdqu64 zmm16, ZMMWORD PTR [rsp+704]
vpermq zmm17, zmm3, 0
vpermq zmm11, zmm3, 85
vpermq zmm3, zmm16, 255
vpsubq zmm18, zmm3, zmm17
vpaddq zmm17, zmm3, zmm17
vpaddq zmm19, zmm16, zmm16
vpermq zmm20, zmm16, 0
vpternlogq zmm3, zmm18, zmm29, 216
vpternlogq zmm3, zmm19, zmm30, 216
vpternlogq zmm3, zmm11, zmm31, 216
vpternlogq zmm11, zmm17, zmm29, 216
vpternlogq zmm11, zmm20, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+1792], zmm4
vmovdqu64 zmm16, ZMMWORD PTR [rsp+768]
vpermq zmm17, zmm4, 0
vpermq zmm12, zmm4, 85
vpermq zmm4, zmm16, 255
vpsubq zmm18, zmm4, zmm17
vpaddq zmm17, zmm4, zmm17
vpaddq zmm19, zmm16, zmm16
vpermq zmm20, zmm16, 0
vpternlogq zmm4, zmm18, zmm29, 216
vpternlogq zmm4, zmm19, zmm30, 216
vpternlogq zmm4, zmm12, zmm31, 216
vpternlogq zmm12, zmm17, zmm29, 216
vpternlogq zmm12, zmm20, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+1856], zmm5
vmovdqu64 zmm16, ZMMWORD PTR [rsp+832]
vpermq zmm17, zmm5, 0
vpermq zmm13, zmm5, 85
vpermq zmm5, zmm16, 255
vpsubq zmm18, zmm5, zmm17
vpaddq zmm17, zmm5, zmm17
vpaddq zmm19, zmm16, zmm16
vpermq zmm20, zmm16, 0
vpternlogq zmm5, zmm18, zmm29, 216
vpternlogq zmm5, zmm19, zmm30, 216
vpternlogq zmm5, zmm13, zmm31, 216
vpternlogq zmm13, zmm17, zmm29, 216
vpternlogq zmm13, zmm20, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+1920], zmm6
vmovdqu64 zmm16, ZMMWORD PTR [rsp+896]
vpermq zmm17, zmm6, 0
vpermq zmm14, zmm6, 85
vpermq zmm6, zmm16, 255
vpsubq zmm18, zmm6, zmm17
vpaddq zmm17, zmm6, zmm17
vpaddq zmm19, zmm16, zmm16
vpermq zmm20, zmm16, 0
vpternlogq zmm6, zmm18, zmm29, 216
vpternlogq zmm6, zmm19, zmm30, 216
vpternlogq zmm6, zmm14, zmm31, 216
vpternlogq zmm14, zmm17, zmm29, 216
vpternlogq zmm14, zmm20, zmm31, 216
vmovdqu64 ZMMWORD PTR [rsp+1984], zmm7
vmovdqu64 zmm16, ZMMWORD PTR [rsp+960]
vpermq zmm17, zmm7, 0
vpermq zmm15, zmm7, 85
vpermq zmm7, zmm16, 255
vpsubq zmm18, zmm7, zmm17
vpaddq zmm17, zmm7, zmm17
vpaddq zmm19, zmm16, zmm16
vpermq zmm20, zmm16, 0
vpternlogq zmm7, zmm18, zmm29, 216
vpternlogq zmm7, zmm19, zmm30, 216
vpternlogq zmm7, zmm15, zmm31, 216
vpternlogq zmm15, zmm17, zmm29, 216
vpternlogq zmm15, zmm20, zmm31, 216
call {vg_p384_mul8_ifma}
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
vbroadcasti64x4 zmm30, YMMWORD PTR [r10+168]
vbroadcasti64x4 zmm29, YMMWORD PTR [r10+152]
vmovdqu64 ZMMWORD PTR [rsp+1024], zmm0
vpaddq zmm17, zmm0, zmm0
vpaddq zmm17, zmm17, zmm0
vpermq zmm17, zmm17, 0
vmovdqu64 ZMMWORD PTR [rsp+0], zmm17
vpermq zmm0, zmm0, 234
vpternlogq zmm0, zmm17, zmm31, 216
vmovdqu64 zmm16, ZMMWORD PTR [rsp+512]
vmovdqa64 zmm8, zmm17
vpternlogq zmm8, zmm16, zmm30, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+3072]
vpternlogq zmm8, zmm18, zmm29, 216
vmovdqu64 ZMMWORD PTR [rsp+1088], zmm1
vpaddq zmm17, zmm1, zmm1
vpaddq zmm17, zmm17, zmm1
vpermq zmm17, zmm17, 0
vmovdqu64 ZMMWORD PTR [rsp+64], zmm17
vpermq zmm1, zmm1, 234
vpternlogq zmm1, zmm17, zmm31, 216
vmovdqu64 zmm16, ZMMWORD PTR [rsp+576]
vmovdqa64 zmm9, zmm17
vpternlogq zmm9, zmm16, zmm30, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+3136]
vpternlogq zmm9, zmm18, zmm29, 216
vmovdqu64 ZMMWORD PTR [rsp+1152], zmm2
vpaddq zmm17, zmm2, zmm2
vpaddq zmm17, zmm17, zmm2
vpermq zmm17, zmm17, 0
vmovdqu64 ZMMWORD PTR [rsp+128], zmm17
vpermq zmm2, zmm2, 234
vpternlogq zmm2, zmm17, zmm31, 216
vmovdqu64 zmm16, ZMMWORD PTR [rsp+640]
vmovdqa64 zmm10, zmm17
vpternlogq zmm10, zmm16, zmm30, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+3200]
vpternlogq zmm10, zmm18, zmm29, 216
vmovdqu64 ZMMWORD PTR [rsp+1216], zmm3
vpaddq zmm17, zmm3, zmm3
vpaddq zmm17, zmm17, zmm3
vpermq zmm17, zmm17, 0
vmovdqu64 ZMMWORD PTR [rsp+192], zmm17
vpermq zmm3, zmm3, 234
vpternlogq zmm3, zmm17, zmm31, 216
vmovdqu64 zmm16, ZMMWORD PTR [rsp+704]
vmovdqa64 zmm11, zmm17
vpternlogq zmm11, zmm16, zmm30, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+3264]
vpternlogq zmm11, zmm18, zmm29, 216
vmovdqu64 ZMMWORD PTR [rsp+1280], zmm4
vpaddq zmm17, zmm4, zmm4
vpaddq zmm17, zmm17, zmm4
vpermq zmm17, zmm17, 0
vmovdqu64 ZMMWORD PTR [rsp+256], zmm17
vpermq zmm4, zmm4, 234
vpternlogq zmm4, zmm17, zmm31, 216
vmovdqu64 zmm16, ZMMWORD PTR [rsp+768]
vmovdqa64 zmm12, zmm17
vpternlogq zmm12, zmm16, zmm30, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+3328]
vpternlogq zmm12, zmm18, zmm29, 216
vmovdqu64 ZMMWORD PTR [rsp+1344], zmm5
vpaddq zmm17, zmm5, zmm5
vpaddq zmm17, zmm17, zmm5
vpermq zmm17, zmm17, 0
vmovdqu64 ZMMWORD PTR [rsp+320], zmm17
vpermq zmm5, zmm5, 234
vpternlogq zmm5, zmm17, zmm31, 216
vmovdqu64 zmm16, ZMMWORD PTR [rsp+832]
vmovdqa64 zmm13, zmm17
vpternlogq zmm13, zmm16, zmm30, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+3392]
vpternlogq zmm13, zmm18, zmm29, 216
vmovdqu64 ZMMWORD PTR [rsp+1408], zmm6
vpaddq zmm17, zmm6, zmm6
vpaddq zmm17, zmm17, zmm6
vpermq zmm17, zmm17, 0
vmovdqu64 ZMMWORD PTR [rsp+384], zmm17
vpermq zmm6, zmm6, 234
vpternlogq zmm6, zmm17, zmm31, 216
vmovdqu64 zmm16, ZMMWORD PTR [rsp+896]
vmovdqa64 zmm14, zmm17
vpternlogq zmm14, zmm16, zmm30, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+3456]
vpternlogq zmm14, zmm18, zmm29, 216
vmovdqu64 ZMMWORD PTR [rsp+1472], zmm7
vpaddq zmm17, zmm7, zmm7
vpaddq zmm17, zmm17, zmm7
vpermq zmm17, zmm17, 0
vmovdqu64 ZMMWORD PTR [rsp+448], zmm17
vpermq zmm7, zmm7, 234
vpternlogq zmm7, zmm17, zmm31, 216
vmovdqu64 zmm16, ZMMWORD PTR [rsp+960]
vmovdqa64 zmm15, zmm17
vpternlogq zmm15, zmm16, zmm30, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+3520]
vpternlogq zmm15, zmm18, zmm29, 216
call {vg_p384_mul8_ifma}
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+136]
vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
vbroadcasti64x4 zmm29, YMMWORD PTR [r10+152]
vbroadcasti64x4 zmm28, YMMWORD PTR [r10+160]
vmovdqu64 ZMMWORD PTR [rsp+512], zmm0
vpermq zmm16, zmm0, 0
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1024]
vpermq zmm17, zmm17, 85
vpaddq zmm18, zmm17, zmm17
vpsubq zmm18, zmm16, zmm18
vpsubq zmm17, zmm17, zmm18
vpermq zmm19, zmm0, 255
vpsubq zmm20, zmm18, zmm19
vpaddq zmm19, zmm18, zmm19
vmovdqu64 zmm0, ZMMWORD PTR [rsp+0]
vmovdqu64 ZMMWORD PTR [rsp+0], zmm18
vpternlogq zmm0, zmm20, zmm31, 216
vmovdqu64 zmm21, ZMMWORD PTR [rsp+1536]
vpermq zmm22, zmm21, 85
vpternlogq zmm0, zmm22, zmm30, 216
vmovdqu64 zmm22, ZMMWORD PTR [rsp+1024]
vpermq zmm22, zmm22, 170
vpternlogq zmm0, zmm22, zmm29, 216
vmovdqa64 zmm8, zmm17
vpternlogq zmm8, zmm19, zmm31, 216
vpternlogq zmm8, zmm21, zmm28, 216
vmovdqu64 ZMMWORD PTR [rsp+576], zmm1
vpermq zmm16, zmm1, 0
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1088]
vpermq zmm17, zmm17, 85
vpaddq zmm18, zmm17, zmm17
vpsubq zmm18, zmm16, zmm18
vpsubq zmm17, zmm17, zmm18
vpermq zmm19, zmm1, 255
vpsubq zmm20, zmm18, zmm19
vpaddq zmm19, zmm18, zmm19
vmovdqu64 zmm1, ZMMWORD PTR [rsp+64]
vmovdqu64 ZMMWORD PTR [rsp+64], zmm18
vpternlogq zmm1, zmm20, zmm31, 216
vmovdqu64 zmm21, ZMMWORD PTR [rsp+1600]
vpermq zmm22, zmm21, 85
vpternlogq zmm1, zmm22, zmm30, 216
vmovdqu64 zmm22, ZMMWORD PTR [rsp+1088]
vpermq zmm22, zmm22, 170
vpternlogq zmm1, zmm22, zmm29, 216
vmovdqa64 zmm9, zmm17
vpternlogq zmm9, zmm19, zmm31, 216
vpternlogq zmm9, zmm21, zmm28, 216
vmovdqu64 ZMMWORD PTR [rsp+640], zmm2
vpermq zmm16, zmm2, 0
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1152]
vpermq zmm17, zmm17, 85
vpaddq zmm18, zmm17, zmm17
vpsubq zmm18, zmm16, zmm18
vpsubq zmm17, zmm17, zmm18
vpermq zmm19, zmm2, 255
vpsubq zmm20, zmm18, zmm19
vpaddq zmm19, zmm18, zmm19
vmovdqu64 zmm2, ZMMWORD PTR [rsp+128]
vmovdqu64 ZMMWORD PTR [rsp+128], zmm18
vpternlogq zmm2, zmm20, zmm31, 216
vmovdqu64 zmm21, ZMMWORD PTR [rsp+1664]
vpermq zmm22, zmm21, 85
vpternlogq zmm2, zmm22, zmm30, 216
vmovdqu64 zmm22, ZMMWORD PTR [rsp+1152]
vpermq zmm22, zmm22, 170
vpternlogq zmm2, zmm22, zmm29, 216
vmovdqa64 zmm10, zmm17
vpternlogq zmm10, zmm19, zmm31, 216
vpternlogq zmm10, zmm21, zmm28, 216
vmovdqu64 ZMMWORD PTR [rsp+704], zmm3
vpermq zmm16, zmm3, 0
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1216]
vpermq zmm17, zmm17, 85
vpaddq zmm18, zmm17, zmm17
vpsubq zmm18, zmm16, zmm18
vpsubq zmm17, zmm17, zmm18
vpermq zmm19, zmm3, 255
vpsubq zmm20, zmm18, zmm19
vpaddq zmm19, zmm18, zmm19
vmovdqu64 zmm3, ZMMWORD PTR [rsp+192]
vmovdqu64 ZMMWORD PTR [rsp+192], zmm18
vpternlogq zmm3, zmm20, zmm31, 216
vmovdqu64 zmm21, ZMMWORD PTR [rsp+1728]
vpermq zmm22, zmm21, 85
vpternlogq zmm3, zmm22, zmm30, 216
vmovdqu64 zmm22, ZMMWORD PTR [rsp+1216]
vpermq zmm22, zmm22, 170
vpternlogq zmm3, zmm22, zmm29, 216
vmovdqa64 zmm11, zmm17
vpternlogq zmm11, zmm19, zmm31, 216
vpternlogq zmm11, zmm21, zmm28, 216
vmovdqu64 ZMMWORD PTR [rsp+768], zmm4
vpermq zmm16, zmm4, 0
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1280]
vpermq zmm17, zmm17, 85
vpaddq zmm18, zmm17, zmm17
vpsubq zmm18, zmm16, zmm18
vpsubq zmm17, zmm17, zmm18
vpermq zmm19, zmm4, 255
vpsubq zmm20, zmm18, zmm19
vpaddq zmm19, zmm18, zmm19
vmovdqu64 zmm4, ZMMWORD PTR [rsp+256]
vmovdqu64 ZMMWORD PTR [rsp+256], zmm18
vpternlogq zmm4, zmm20, zmm31, 216
vmovdqu64 zmm21, ZMMWORD PTR [rsp+1792]
vpermq zmm22, zmm21, 85
vpternlogq zmm4, zmm22, zmm30, 216
vmovdqu64 zmm22, ZMMWORD PTR [rsp+1280]
vpermq zmm22, zmm22, 170
vpternlogq zmm4, zmm22, zmm29, 216
vmovdqa64 zmm12, zmm17
vpternlogq zmm12, zmm19, zmm31, 216
vpternlogq zmm12, zmm21, zmm28, 216
vmovdqu64 ZMMWORD PTR [rsp+832], zmm5
vpermq zmm16, zmm5, 0
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1344]
vpermq zmm17, zmm17, 85
vpaddq zmm18, zmm17, zmm17
vpsubq zmm18, zmm16, zmm18
vpsubq zmm17, zmm17, zmm18
vpermq zmm19, zmm5, 255
vpsubq zmm20, zmm18, zmm19
vpaddq zmm19, zmm18, zmm19
vmovdqu64 zmm5, ZMMWORD PTR [rsp+320]
vmovdqu64 ZMMWORD PTR [rsp+320], zmm18
vpternlogq zmm5, zmm20, zmm31, 216
vmovdqu64 zmm21, ZMMWORD PTR [rsp+1856]
vpermq zmm22, zmm21, 85
vpternlogq zmm5, zmm22, zmm30, 216
vmovdqu64 zmm22, ZMMWORD PTR [rsp+1344]
vpermq zmm22, zmm22, 170
vpternlogq zmm5, zmm22, zmm29, 216
vmovdqa64 zmm13, zmm17
vpternlogq zmm13, zmm19, zmm31, 216
vpternlogq zmm13, zmm21, zmm28, 216
vmovdqu64 ZMMWORD PTR [rsp+896], zmm6
vpermq zmm16, zmm6, 0
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1408]
vpermq zmm17, zmm17, 85
vpaddq zmm18, zmm17, zmm17
vpsubq zmm18, zmm16, zmm18
vpsubq zmm17, zmm17, zmm18
vpermq zmm19, zmm6, 255
vpsubq zmm20, zmm18, zmm19
vpaddq zmm19, zmm18, zmm19
vmovdqu64 zmm6, ZMMWORD PTR [rsp+384]
vmovdqu64 ZMMWORD PTR [rsp+384], zmm18
vpternlogq zmm6, zmm20, zmm31, 216
vmovdqu64 zmm21, ZMMWORD PTR [rsp+1920]
vpermq zmm22, zmm21, 85
vpternlogq zmm6, zmm22, zmm30, 216
vmovdqu64 zmm22, ZMMWORD PTR [rsp+1408]
vpermq zmm22, zmm22, 170
vpternlogq zmm6, zmm22, zmm29, 216
vmovdqa64 zmm14, zmm17
vpternlogq zmm14, zmm19, zmm31, 216
vpternlogq zmm14, zmm21, zmm28, 216
vmovdqu64 ZMMWORD PTR [rsp+960], zmm7
vpermq zmm16, zmm7, 0
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1472]
vpermq zmm17, zmm17, 85
vpaddq zmm18, zmm17, zmm17
vpsubq zmm18, zmm16, zmm18
vpsubq zmm17, zmm17, zmm18
vpermq zmm19, zmm7, 255
vpsubq zmm20, zmm18, zmm19
vpaddq zmm19, zmm18, zmm19
vmovdqu64 zmm7, ZMMWORD PTR [rsp+448]
vmovdqu64 ZMMWORD PTR [rsp+448], zmm18
vpternlogq zmm7, zmm20, zmm31, 216
vmovdqu64 zmm21, ZMMWORD PTR [rsp+1984]
vpermq zmm22, zmm21, 85
vpternlogq zmm7, zmm22, zmm30, 216
vmovdqu64 zmm22, ZMMWORD PTR [rsp+1472]
vpermq zmm22, zmm22, 170
vpternlogq zmm7, zmm22, zmm29, 216
vmovdqa64 zmm15, zmm17
vpternlogq zmm15, zmm19, zmm31, 216
vpternlogq zmm15, zmm21, zmm28, 216
call {vg_p384_mul8_ifma}
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+136]
vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
vmovdqu64 ZMMWORD PTR [rsp+1536], zmm0
vmovdqu64 zmm16, ZMMWORD PTR [rsp+512]
vpermq zmm16, zmm16, 170
vpermq zmm17, zmm0, 0
vpsubq zmm17, zmm17, zmm16
vpaddq zmm18, zmm17, zmm17
vpermq zmm19, zmm0, 85
vpaddq zmm20, zmm19, zmm19
vpaddq zmm19, zmm20, zmm19
vmovdqa64 zmm0, zmm18
vpternlogq zmm0, zmm19, zmm31, 216
vmovdqa64 zmm8, zmm0
vmovdqa64 zmm20, zmm0
vpternlogq zmm20, zmm17, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+3072], zmm20
vmovdqu64 ZMMWORD PTR [rsp+1600], zmm1
vmovdqu64 zmm16, ZMMWORD PTR [rsp+576]
vpermq zmm16, zmm16, 170
vpermq zmm17, zmm1, 0
vpsubq zmm17, zmm17, zmm16
vpaddq zmm18, zmm17, zmm17
vpermq zmm19, zmm1, 85
vpaddq zmm20, zmm19, zmm19
vpaddq zmm19, zmm20, zmm19
vmovdqa64 zmm1, zmm18
vpternlogq zmm1, zmm19, zmm31, 216
vmovdqa64 zmm9, zmm1
vmovdqa64 zmm20, zmm1
vpternlogq zmm20, zmm17, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+3136], zmm20
vmovdqu64 ZMMWORD PTR [rsp+1664], zmm2
vmovdqu64 zmm16, ZMMWORD PTR [rsp+640]
vpermq zmm16, zmm16, 170
vpermq zmm17, zmm2, 0
vpsubq zmm17, zmm17, zmm16
vpaddq zmm18, zmm17, zmm17
vpermq zmm19, zmm2, 85
vpaddq zmm20, zmm19, zmm19
vpaddq zmm19, zmm20, zmm19
vmovdqa64 zmm2, zmm18
vpternlogq zmm2, zmm19, zmm31, 216
vmovdqa64 zmm10, zmm2
vmovdqa64 zmm20, zmm2
vpternlogq zmm20, zmm17, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+3200], zmm20
vmovdqu64 ZMMWORD PTR [rsp+1728], zmm3
vmovdqu64 zmm16, ZMMWORD PTR [rsp+704]
vpermq zmm16, zmm16, 170
vpermq zmm17, zmm3, 0
vpsubq zmm17, zmm17, zmm16
vpaddq zmm18, zmm17, zmm17
vpermq zmm19, zmm3, 85
vpaddq zmm20, zmm19, zmm19
vpaddq zmm19, zmm20, zmm19
vmovdqa64 zmm3, zmm18
vpternlogq zmm3, zmm19, zmm31, 216
vmovdqa64 zmm11, zmm3
vmovdqa64 zmm20, zmm3
vpternlogq zmm20, zmm17, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+3264], zmm20
vmovdqu64 ZMMWORD PTR [rsp+1792], zmm4
vmovdqu64 zmm16, ZMMWORD PTR [rsp+768]
vpermq zmm16, zmm16, 170
vpermq zmm17, zmm4, 0
vpsubq zmm17, zmm17, zmm16
vpaddq zmm18, zmm17, zmm17
vpermq zmm19, zmm4, 85
vpaddq zmm20, zmm19, zmm19
vpaddq zmm19, zmm20, zmm19
vmovdqa64 zmm4, zmm18
vpternlogq zmm4, zmm19, zmm31, 216
vmovdqa64 zmm12, zmm4
vmovdqa64 zmm20, zmm4
vpternlogq zmm20, zmm17, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+3328], zmm20
vmovdqu64 ZMMWORD PTR [rsp+1856], zmm5
vmovdqu64 zmm16, ZMMWORD PTR [rsp+832]
vpermq zmm16, zmm16, 170
vpermq zmm17, zmm5, 0
vpsubq zmm17, zmm17, zmm16
vpaddq zmm18, zmm17, zmm17
vpermq zmm19, zmm5, 85
vpaddq zmm20, zmm19, zmm19
vpaddq zmm19, zmm20, zmm19
vmovdqa64 zmm5, zmm18
vpternlogq zmm5, zmm19, zmm31, 216
vmovdqa64 zmm13, zmm5
vmovdqa64 zmm20, zmm5
vpternlogq zmm20, zmm17, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+3392], zmm20
vmovdqu64 ZMMWORD PTR [rsp+1920], zmm6
vmovdqu64 zmm16, ZMMWORD PTR [rsp+896]
vpermq zmm16, zmm16, 170
vpermq zmm17, zmm6, 0
vpsubq zmm17, zmm17, zmm16
vpaddq zmm18, zmm17, zmm17
vpermq zmm19, zmm6, 85
vpaddq zmm20, zmm19, zmm19
vpaddq zmm19, zmm20, zmm19
vmovdqa64 zmm6, zmm18
vpternlogq zmm6, zmm19, zmm31, 216
vmovdqa64 zmm14, zmm6
vmovdqa64 zmm20, zmm6
vpternlogq zmm20, zmm17, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+3456], zmm20
vmovdqu64 ZMMWORD PTR [rsp+1984], zmm7
vmovdqu64 zmm16, ZMMWORD PTR [rsp+960]
vpermq zmm16, zmm16, 170
vpermq zmm17, zmm7, 0
vpsubq zmm17, zmm17, zmm16
vpaddq zmm18, zmm17, zmm17
vpermq zmm19, zmm7, 85
vpaddq zmm20, zmm19, zmm19
vpaddq zmm19, zmm20, zmm19
vmovdqa64 zmm7, zmm18
vpternlogq zmm7, zmm19, zmm31, 216
vmovdqa64 zmm15, zmm7
vmovdqa64 zmm20, zmm7
vpternlogq zmm20, zmm17, zmm30, 216
vmovdqu64 ZMMWORD PTR [rsp+3520], zmm20
call {vg_p384_mul8_ifma}
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+136]
vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
vbroadcasti64x4 zmm29, YMMWORD PTR [r10+152]
vpermq zmm8, zmm0, 0
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1024]
vpermq zmm16, zmm16, 255
vmovdqu64 ZMMWORD PTR [rsp+1024], zmm0
vmovdqu64 zmm0, ZMMWORD PTR [rsp+0]
vmovdqu64 zmm17, ZMMWORD PTR [rsp+3072]
vpermq zmm17, zmm17, 0
vpternlogq zmm0, zmm17, zmm31, 216
vpternlogq zmm0, zmm16, zmm30, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+1536]
vpermq zmm18, zmm18, 170
vpternlogq zmm0, zmm18, zmm29, 216
vpermq zmm9, zmm1, 0
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1088]
vpermq zmm16, zmm16, 255
vmovdqu64 ZMMWORD PTR [rsp+1088], zmm1
vmovdqu64 zmm1, ZMMWORD PTR [rsp+64]
vmovdqu64 zmm17, ZMMWORD PTR [rsp+3136]
vpermq zmm17, zmm17, 0
vpternlogq zmm1, zmm17, zmm31, 216
vpternlogq zmm1, zmm16, zmm30, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+1600]
vpermq zmm18, zmm18, 170
vpternlogq zmm1, zmm18, zmm29, 216
vpermq zmm10, zmm2, 0
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1152]
vpermq zmm16, zmm16, 255
vmovdqu64 ZMMWORD PTR [rsp+1152], zmm2
vmovdqu64 zmm2, ZMMWORD PTR [rsp+128]
vmovdqu64 zmm17, ZMMWORD PTR [rsp+3200]
vpermq zmm17, zmm17, 0
vpternlogq zmm2, zmm17, zmm31, 216
vpternlogq zmm2, zmm16, zmm30, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+1664]
vpermq zmm18, zmm18, 170
vpternlogq zmm2, zmm18, zmm29, 216
vpermq zmm11, zmm3, 0
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1216]
vpermq zmm16, zmm16, 255
vmovdqu64 ZMMWORD PTR [rsp+1216], zmm3
vmovdqu64 zmm3, ZMMWORD PTR [rsp+192]
vmovdqu64 zmm17, ZMMWORD PTR [rsp+3264]
vpermq zmm17, zmm17, 0
vpternlogq zmm3, zmm17, zmm31, 216
vpternlogq zmm3, zmm16, zmm30, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+1728]
vpermq zmm18, zmm18, 170
vpternlogq zmm3, zmm18, zmm29, 216
vpermq zmm12, zmm4, 0
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1280]
vpermq zmm16, zmm16, 255
vmovdqu64 ZMMWORD PTR [rsp+1280], zmm4
vmovdqu64 zmm4, ZMMWORD PTR [rsp+256]
vmovdqu64 zmm17, ZMMWORD PTR [rsp+3328]
vpermq zmm17, zmm17, 0
vpternlogq zmm4, zmm17, zmm31, 216
vpternlogq zmm4, zmm16, zmm30, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+1792]
vpermq zmm18, zmm18, 170
vpternlogq zmm4, zmm18, zmm29, 216
vpermq zmm13, zmm5, 0
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1344]
vpermq zmm16, zmm16, 255
vmovdqu64 ZMMWORD PTR [rsp+1344], zmm5
vmovdqu64 zmm5, ZMMWORD PTR [rsp+320]
vmovdqu64 zmm17, ZMMWORD PTR [rsp+3392]
vpermq zmm17, zmm17, 0
vpternlogq zmm5, zmm17, zmm31, 216
vpternlogq zmm5, zmm16, zmm30, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+1856]
vpermq zmm18, zmm18, 170
vpternlogq zmm5, zmm18, zmm29, 216
vpermq zmm14, zmm6, 0
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1408]
vpermq zmm16, zmm16, 255
vmovdqu64 ZMMWORD PTR [rsp+1408], zmm6
vmovdqu64 zmm6, ZMMWORD PTR [rsp+384]
vmovdqu64 zmm17, ZMMWORD PTR [rsp+3456]
vpermq zmm17, zmm17, 0
vpternlogq zmm6, zmm17, zmm31, 216
vpternlogq zmm6, zmm16, zmm30, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+1920]
vpermq zmm18, zmm18, 170
vpternlogq zmm6, zmm18, zmm29, 216
vpermq zmm15, zmm7, 0
vmovdqu64 zmm16, ZMMWORD PTR [rsp+1472]
vpermq zmm16, zmm16, 255
vmovdqu64 ZMMWORD PTR [rsp+1472], zmm7
vmovdqu64 zmm7, ZMMWORD PTR [rsp+448]
vmovdqu64 zmm17, ZMMWORD PTR [rsp+3520]
vpermq zmm17, zmm17, 0
vpternlogq zmm7, zmm17, zmm31, 216
vpternlogq zmm7, zmm16, zmm30, 216
vmovdqu64 zmm18, ZMMWORD PTR [rsp+1984]
vpermq zmm18, zmm18, 170
vpternlogq zmm7, zmm18, zmm29, 216
call {vg_p384_mul8_ifma}
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
vbroadcasti64x4 zmm30, YMMWORD PTR [r10+136]
vbroadcasti64x4 zmm29, YMMWORD PTR [r10+128]
vbroadcasti64x4 zmm28, YMMWORD PTR [r10+152]
vmovdqu64 ZMMWORD PTR [rsp+0], zmm0
vpermq zmm16, zmm0, 0
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1024]
vpermq zmm17, zmm17, 85
vpaddq zmm18, zmm16, zmm16
vpsubq zmm18, zmm17, zmm18
vpsubq zmm16, zmm16, zmm18
vpermq zmm19, zmm0, 85
vmovdqu64 zmm20, ZMMWORD PTR [rsp+3072]
vpermq zmm21, zmm20, 85
vmovdqa64 zmm0, zmm19
vpternlogq zmm0, zmm21, zmm28, 216
vmovdqa64 zmm8, zmm16
vmovdqu64 zmm21, ZMMWORD PTR [rsp+512]
vpermq zmm21, zmm21, 85
vpternlogq zmm8, zmm21, zmm31, 216
vpermq zmm20, zmm20, 170
vpternlogq zmm8, zmm20, zmm30, 216
vmovdqu64 zmm21, ZMMWORD PTR [rsp+1536]
vpermq zmm21, zmm21, 255
vpternlogq zmm8, zmm21, zmm29, 216
vmovdqu64 ZMMWORD PTR [rsp+1536], zmm18
vmovdqu64 ZMMWORD PTR [rsp+64], zmm1
vpermq zmm16, zmm1, 0
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1088]
vpermq zmm17, zmm17, 85
vpaddq zmm18, zmm16, zmm16
vpsubq zmm18, zmm17, zmm18
vpsubq zmm16, zmm16, zmm18
vpermq zmm19, zmm1, 85
vmovdqu64 zmm20, ZMMWORD PTR [rsp+3136]
vpermq zmm21, zmm20, 85
vmovdqa64 zmm1, zmm19
vpternlogq zmm1, zmm21, zmm28, 216
vmovdqa64 zmm9, zmm16
vmovdqu64 zmm21, ZMMWORD PTR [rsp+576]
vpermq zmm21, zmm21, 85
vpternlogq zmm9, zmm21, zmm31, 216
vpermq zmm20, zmm20, 170
vpternlogq zmm9, zmm20, zmm30, 216
vmovdqu64 zmm21, ZMMWORD PTR [rsp+1600]
vpermq zmm21, zmm21, 255
vpternlogq zmm9, zmm21, zmm29, 216
vmovdqu64 ZMMWORD PTR [rsp+1600], zmm18
vmovdqu64 ZMMWORD PTR [rsp+128], zmm2
vpermq zmm16, zmm2, 0
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1152]
vpermq zmm17, zmm17, 85
vpaddq zmm18, zmm16, zmm16
vpsubq zmm18, zmm17, zmm18
vpsubq zmm16, zmm16, zmm18
vpermq zmm19, zmm2, 85
vmovdqu64 zmm20, ZMMWORD PTR [rsp+3200]
vpermq zmm21, zmm20, 85
vmovdqa64 zmm2, zmm19
vpternlogq zmm2, zmm21, zmm28, 216
vmovdqa64 zmm10, zmm16
vmovdqu64 zmm21, ZMMWORD PTR [rsp+640]
vpermq zmm21, zmm21, 85
vpternlogq zmm10, zmm21, zmm31, 216
vpermq zmm20, zmm20, 170
vpternlogq zmm10, zmm20, zmm30, 216
vmovdqu64 zmm21, ZMMWORD PTR [rsp+1664]
vpermq zmm21, zmm21, 255
vpternlogq zmm10, zmm21, zmm29, 216
vmovdqu64 ZMMWORD PTR [rsp+1664], zmm18
vmovdqu64 ZMMWORD PTR [rsp+192], zmm3
vpermq zmm16, zmm3, 0
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1216]
vpermq zmm17, zmm17, 85
vpaddq zmm18, zmm16, zmm16
vpsubq zmm18, zmm17, zmm18
vpsubq zmm16, zmm16, zmm18
vpermq zmm19, zmm3, 85
vmovdqu64 zmm20, ZMMWORD PTR [rsp+3264]
vpermq zmm21, zmm20, 85
vmovdqa64 zmm3, zmm19
vpternlogq zmm3, zmm21, zmm28, 216
vmovdqa64 zmm11, zmm16
vmovdqu64 zmm21, ZMMWORD PTR [rsp+704]
vpermq zmm21, zmm21, 85
vpternlogq zmm11, zmm21, zmm31, 216
vpermq zmm20, zmm20, 170
vpternlogq zmm11, zmm20, zmm30, 216
vmovdqu64 zmm21, ZMMWORD PTR [rsp+1728]
vpermq zmm21, zmm21, 255
vpternlogq zmm11, zmm21, zmm29, 216
vmovdqu64 ZMMWORD PTR [rsp+1728], zmm18
vmovdqu64 ZMMWORD PTR [rsp+256], zmm4
vpermq zmm16, zmm4, 0
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1280]
vpermq zmm17, zmm17, 85
vpaddq zmm18, zmm16, zmm16
vpsubq zmm18, zmm17, zmm18
vpsubq zmm16, zmm16, zmm18
vpermq zmm19, zmm4, 85
vmovdqu64 zmm20, ZMMWORD PTR [rsp+3328]
vpermq zmm21, zmm20, 85
vmovdqa64 zmm4, zmm19
vpternlogq zmm4, zmm21, zmm28, 216
vmovdqa64 zmm12, zmm16
vmovdqu64 zmm21, ZMMWORD PTR [rsp+768]
vpermq zmm21, zmm21, 85
vpternlogq zmm12, zmm21, zmm31, 216
vpermq zmm20, zmm20, 170
vpternlogq zmm12, zmm20, zmm30, 216
vmovdqu64 zmm21, ZMMWORD PTR [rsp+1792]
vpermq zmm21, zmm21, 255
vpternlogq zmm12, zmm21, zmm29, 216
vmovdqu64 ZMMWORD PTR [rsp+1792], zmm18
vmovdqu64 ZMMWORD PTR [rsp+320], zmm5
vpermq zmm16, zmm5, 0
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1344]
vpermq zmm17, zmm17, 85
vpaddq zmm18, zmm16, zmm16
vpsubq zmm18, zmm17, zmm18
vpsubq zmm16, zmm16, zmm18
vpermq zmm19, zmm5, 85
vmovdqu64 zmm20, ZMMWORD PTR [rsp+3392]
vpermq zmm21, zmm20, 85
vmovdqa64 zmm5, zmm19
vpternlogq zmm5, zmm21, zmm28, 216
vmovdqa64 zmm13, zmm16
vmovdqu64 zmm21, ZMMWORD PTR [rsp+832]
vpermq zmm21, zmm21, 85
vpternlogq zmm13, zmm21, zmm31, 216
vpermq zmm20, zmm20, 170
vpternlogq zmm13, zmm20, zmm30, 216
vmovdqu64 zmm21, ZMMWORD PTR [rsp+1856]
vpermq zmm21, zmm21, 255
vpternlogq zmm13, zmm21, zmm29, 216
vmovdqu64 ZMMWORD PTR [rsp+1856], zmm18
vmovdqu64 ZMMWORD PTR [rsp+384], zmm6
vpermq zmm16, zmm6, 0
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1408]
vpermq zmm17, zmm17, 85
vpaddq zmm18, zmm16, zmm16
vpsubq zmm18, zmm17, zmm18
vpsubq zmm16, zmm16, zmm18
vpermq zmm19, zmm6, 85
vmovdqu64 zmm20, ZMMWORD PTR [rsp+3456]
vpermq zmm21, zmm20, 85
vmovdqa64 zmm6, zmm19
vpternlogq zmm6, zmm21, zmm28, 216
vmovdqa64 zmm14, zmm16
vmovdqu64 zmm21, ZMMWORD PTR [rsp+896]
vpermq zmm21, zmm21, 85
vpternlogq zmm14, zmm21, zmm31, 216
vpermq zmm20, zmm20, 170
vpternlogq zmm14, zmm20, zmm30, 216
vmovdqu64 zmm21, ZMMWORD PTR [rsp+1920]
vpermq zmm21, zmm21, 255
vpternlogq zmm14, zmm21, zmm29, 216
vmovdqu64 ZMMWORD PTR [rsp+1920], zmm18
vmovdqu64 ZMMWORD PTR [rsp+448], zmm7
vpermq zmm16, zmm7, 0
vmovdqu64 zmm17, ZMMWORD PTR [rsp+1472]
vpermq zmm17, zmm17, 85
vpaddq zmm18, zmm16, zmm16
vpsubq zmm18, zmm17, zmm18
vpsubq zmm16, zmm16, zmm18
vpermq zmm19, zmm7, 85
vmovdqu64 zmm20, ZMMWORD PTR [rsp+3520]
vpermq zmm21, zmm20, 85
vmovdqa64 zmm7, zmm19
vpternlogq zmm7, zmm21, zmm28, 216
vmovdqa64 zmm15, zmm16
vmovdqu64 zmm21, ZMMWORD PTR [rsp+960]
vpermq zmm21, zmm21, 85
vpternlogq zmm15, zmm21, zmm31, 216
vpermq zmm20, zmm20, 170
vpternlogq zmm15, zmm20, zmm30, 216
vmovdqu64 zmm21, ZMMWORD PTR [rsp+1984]
vpermq zmm21, zmm21, 255
vpternlogq zmm15, zmm21, zmm29, 216
vmovdqu64 ZMMWORD PTR [rsp+1984], zmm18
call {vg_p384_mul8_ifma}
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+136]
vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
vbroadcasti64x4 zmm29, YMMWORD PTR [r10+152]
vpermq zmm16, zmm0, 255
vpermq zmm17, zmm0, 85
vpsubq zmm16, zmm16, zmm17
vmovdqu64 zmm18, ZMMWORD PTR [rsp+0]
vmovdqu64 zmm19, ZMMWORD PTR [rsp+1536]
vpermq zmm20, zmm18, 170
vpermq zmm21, zmm0, 0
vpternlogq zmm20, zmm21, zmm31, 216
vpternlogq zmm20, zmm16, zmm30, 216
vpternlogq zmm20, zmm19, zmm29, 216
vmovdqu64 ZMMWORD PTR [rdi+5184], zmm20
vpermq zmm16, zmm1, 255
vpermq zmm17, zmm1, 85
vpsubq zmm16, zmm16, zmm17
vmovdqu64 zmm18, ZMMWORD PTR [rsp+64]
vmovdqu64 zmm19, ZMMWORD PTR [rsp+1600]
vpermq zmm20, zmm18, 170
vpermq zmm21, zmm1, 0
vpternlogq zmm20, zmm21, zmm31, 216
vpternlogq zmm20, zmm16, zmm30, 216
vpternlogq zmm20, zmm19, zmm29, 216
vmovdqu64 ZMMWORD PTR [rdi+5248], zmm20
vpermq zmm16, zmm2, 255
vpermq zmm17, zmm2, 85
vpsubq zmm16, zmm16, zmm17
vmovdqu64 zmm18, ZMMWORD PTR [rsp+128]
vmovdqu64 zmm19, ZMMWORD PTR [rsp+1664]
vpermq zmm20, zmm18, 170
vpermq zmm21, zmm2, 0
vpternlogq zmm20, zmm21, zmm31, 216
vpternlogq zmm20, zmm16, zmm30, 216
vpternlogq zmm20, zmm19, zmm29, 216
vmovdqu64 ZMMWORD PTR [rdi+5312], zmm20
vpermq zmm16, zmm3, 255
vpermq zmm17, zmm3, 85
vpsubq zmm16, zmm16, zmm17
vmovdqu64 zmm18, ZMMWORD PTR [rsp+192]
vmovdqu64 zmm19, ZMMWORD PTR [rsp+1728]
vpermq zmm20, zmm18, 170
vpermq zmm21, zmm3, 0
vpternlogq zmm20, zmm21, zmm31, 216
vpternlogq zmm20, zmm16, zmm30, 216
vpternlogq zmm20, zmm19, zmm29, 216
vmovdqu64 ZMMWORD PTR [rdi+5376], zmm20
vpermq zmm16, zmm4, 255
vpermq zmm17, zmm4, 85
vpsubq zmm16, zmm16, zmm17
vmovdqu64 zmm18, ZMMWORD PTR [rsp+256]
vmovdqu64 zmm19, ZMMWORD PTR [rsp+1792]
vpermq zmm20, zmm18, 170
vpermq zmm21, zmm4, 0
vpternlogq zmm20, zmm21, zmm31, 216
vpternlogq zmm20, zmm16, zmm30, 216
vpternlogq zmm20, zmm19, zmm29, 216
vmovdqu64 ZMMWORD PTR [rdi+5440], zmm20
vpermq zmm16, zmm5, 255
vpermq zmm17, zmm5, 85
vpsubq zmm16, zmm16, zmm17
vmovdqu64 zmm18, ZMMWORD PTR [rsp+320]
vmovdqu64 zmm19, ZMMWORD PTR [rsp+1856]
vpermq zmm20, zmm18, 170
vpermq zmm21, zmm5, 0
vpternlogq zmm20, zmm21, zmm31, 216
vpternlogq zmm20, zmm16, zmm30, 216
vpternlogq zmm20, zmm19, zmm29, 216
vmovdqu64 ZMMWORD PTR [rdi+5504], zmm20
vpermq zmm16, zmm6, 255
vpermq zmm17, zmm6, 85
vpsubq zmm16, zmm16, zmm17
vmovdqu64 zmm18, ZMMWORD PTR [rsp+384]
vmovdqu64 zmm19, ZMMWORD PTR [rsp+1920]
vpermq zmm20, zmm18, 170
vpermq zmm21, zmm6, 0
vpternlogq zmm20, zmm21, zmm31, 216
vpternlogq zmm20, zmm16, zmm30, 216
vpternlogq zmm20, zmm19, zmm29, 216
vmovdqu64 ZMMWORD PTR [rdi+5568], zmm20
vpermq zmm16, zmm7, 255
vpermq zmm17, zmm7, 85
vpsubq zmm16, zmm16, zmm17
vmovdqu64 zmm18, ZMMWORD PTR [rsp+448]
vmovdqu64 zmm19, ZMMWORD PTR [rsp+1984]
vpermq zmm20, zmm18, 170
vpermq zmm21, zmm7, 0
vpternlogq zmm20, zmm21, zmm31, 216
vpternlogq zmm20, zmm16, zmm30, 216
vpternlogq zmm20, zmm19, zmm29, 216
vmovdqu64 ZMMWORD PTR [rdi+5632], zmm20
mov rsp, rbp
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+160]
vmovdqu64 zmm0, ZMMWORD PTR [rdi+4672]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5184]
vpermq zmm8, zmm16, 68
vpermq zmm17, zmm0, 68
vpternlogq zmm8, zmm17, zmm31, 216
vpermq zmm0, zmm0, 187
vpermq zmm16, zmm16, 187
vpternlogq zmm0, zmm16, zmm31, 216
vmovdqu64 zmm1, ZMMWORD PTR [rdi+4736]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5248]
vpermq zmm9, zmm16, 68
vpermq zmm17, zmm1, 68
vpternlogq zmm9, zmm17, zmm31, 216
vpermq zmm1, zmm1, 187
vpermq zmm16, zmm16, 187
vpternlogq zmm1, zmm16, zmm31, 216
vmovdqu64 zmm2, ZMMWORD PTR [rdi+4800]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5312]
vpermq zmm10, zmm16, 68
vpermq zmm17, zmm2, 68
vpternlogq zmm10, zmm17, zmm31, 216
vpermq zmm2, zmm2, 187
vpermq zmm16, zmm16, 187
vpternlogq zmm2, zmm16, zmm31, 216
vmovdqu64 zmm3, ZMMWORD PTR [rdi+4864]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5376]
vpermq zmm11, zmm16, 68
vpermq zmm17, zmm3, 68
vpternlogq zmm11, zmm17, zmm31, 216
vpermq zmm3, zmm3, 187
vpermq zmm16, zmm16, 187
vpternlogq zmm3, zmm16, zmm31, 216
vmovdqu64 zmm4, ZMMWORD PTR [rdi+4928]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5440]
vpermq zmm12, zmm16, 68
vpermq zmm17, zmm4, 68
vpternlogq zmm12, zmm17, zmm31, 216
vpermq zmm4, zmm4, 187
vpermq zmm16, zmm16, 187
vpternlogq zmm4, zmm16, zmm31, 216
vmovdqu64 zmm5, ZMMWORD PTR [rdi+4992]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5504]
vpermq zmm13, zmm16, 68
vpermq zmm17, zmm5, 68
vpternlogq zmm13, zmm17, zmm31, 216
vpermq zmm5, zmm5, 187
vpermq zmm16, zmm16, 187
vpternlogq zmm5, zmm16, zmm31, 216
vmovdqu64 zmm6, ZMMWORD PTR [rdi+5056]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5568]
vpermq zmm14, zmm16, 68
vpermq zmm17, zmm6, 68
vpternlogq zmm14, zmm17, zmm31, 216
vpermq zmm6, zmm6, 187
vpermq zmm16, zmm16, 187
vpternlogq zmm6, zmm16, zmm31, 216
vmovdqu64 zmm7, ZMMWORD PTR [rdi+5120]
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5632]
vpermq zmm15, zmm16, 68
vpermq zmm17, zmm7, 68
vpternlogq zmm15, zmm17, zmm31, 216
vpermq zmm7, zmm7, 187
vpermq zmm16, zmm16, 187
vpternlogq zmm7, zmm16, zmm31, 216
call {vg_p384_mul8_ifma}
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+160]
vmovdqu64 ZMMWORD PTR [rdi+5696], zmm0
vpermq zmm16, zmm0, 238
vpsubq zmm0, zmm16, zmm0
vmovdqu64 ZMMWORD PTR [rdi+4160], zmm0
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4672]
vpermq zmm16, zmm16, 68
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5184]
vpermq zmm17, zmm17, 68
vmovdqa64 zmm8, zmm0
vpternlogq zmm8, zmm17, zmm31, 216
vpternlogq zmm0, zmm16, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+5760], zmm1
vpermq zmm16, zmm1, 238
vpsubq zmm1, zmm16, zmm1
vmovdqu64 ZMMWORD PTR [rdi+4224], zmm1
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4736]
vpermq zmm16, zmm16, 68
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5248]
vpermq zmm17, zmm17, 68
vmovdqa64 zmm9, zmm1
vpternlogq zmm9, zmm17, zmm31, 216
vpternlogq zmm1, zmm16, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+5824], zmm2
vpermq zmm16, zmm2, 238
vpsubq zmm2, zmm16, zmm2
vmovdqu64 ZMMWORD PTR [rdi+4288], zmm2
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4800]
vpermq zmm16, zmm16, 68
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5312]
vpermq zmm17, zmm17, 68
vmovdqa64 zmm10, zmm2
vpternlogq zmm10, zmm17, zmm31, 216
vpternlogq zmm2, zmm16, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+5888], zmm3
vpermq zmm16, zmm3, 238
vpsubq zmm3, zmm16, zmm3
vmovdqu64 ZMMWORD PTR [rdi+4352], zmm3
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4864]
vpermq zmm16, zmm16, 68
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5376]
vpermq zmm17, zmm17, 68
vmovdqa64 zmm11, zmm3
vpternlogq zmm11, zmm17, zmm31, 216
vpternlogq zmm3, zmm16, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+5952], zmm4
vpermq zmm16, zmm4, 238
vpsubq zmm4, zmm16, zmm4
vmovdqu64 ZMMWORD PTR [rdi+4416], zmm4
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4928]
vpermq zmm16, zmm16, 68
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5440]
vpermq zmm17, zmm17, 68
vmovdqa64 zmm12, zmm4
vpternlogq zmm12, zmm17, zmm31, 216
vpternlogq zmm4, zmm16, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+6016], zmm5
vpermq zmm16, zmm5, 238
vpsubq zmm5, zmm16, zmm5
vmovdqu64 ZMMWORD PTR [rdi+4480], zmm5
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4992]
vpermq zmm16, zmm16, 68
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5504]
vpermq zmm17, zmm17, 68
vmovdqa64 zmm13, zmm5
vpternlogq zmm13, zmm17, zmm31, 216
vpternlogq zmm5, zmm16, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+6080], zmm6
vpermq zmm16, zmm6, 238
vpsubq zmm6, zmm16, zmm6
vmovdqu64 ZMMWORD PTR [rdi+4544], zmm6
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5056]
vpermq zmm16, zmm16, 68
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5568]
vpermq zmm17, zmm17, 68
vmovdqa64 zmm14, zmm6
vpternlogq zmm14, zmm17, zmm31, 216
vpternlogq zmm6, zmm16, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+6144], zmm7
vpermq zmm16, zmm7, 238
vpsubq zmm7, zmm16, zmm7
vmovdqu64 ZMMWORD PTR [rdi+4608], zmm7
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5120]
vpermq zmm16, zmm16, 68
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5632]
vpermq zmm17, zmm17, 68
vmovdqa64 zmm15, zmm7
vpternlogq zmm15, zmm17, zmm31, 216
vpternlogq zmm7, zmm16, zmm31, 216
call {vg_p384_mul8_ifma}
vpbroadcastq ymm8, QWORD PTR [rdi+4096]
vinserti64x4 zmm8, zmm8, ymm8, 1
vpbroadcastq ymm9, QWORD PTR [rdi+4104]
vinserti64x4 zmm9, zmm9, ymm9, 1
vpbroadcastq ymm10, QWORD PTR [rdi+4112]
vinserti64x4 zmm10, zmm10, ymm10, 1
vpbroadcastq ymm11, QWORD PTR [rdi+4120]
vinserti64x4 zmm11, zmm11, ymm11, 1
vpbroadcastq ymm12, QWORD PTR [rdi+4128]
vinserti64x4 zmm12, zmm12, ymm12, 1
vpbroadcastq ymm13, QWORD PTR [rdi+4136]
vinserti64x4 zmm13, zmm13, ymm13, 1
vpbroadcastq ymm14, QWORD PTR [rdi+4144]
vinserti64x4 zmm14, zmm14, ymm14, 1
vpbroadcastq ymm15, QWORD PTR [rdi+4152]
vinserti64x4 zmm15, zmm15, ymm15, 1
vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
vbroadcasti64x4 zmm30, YMMWORD PTR [r10+136]
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+128]
vmovdqu64 ZMMWORD PTR [rdi+4672], zmm0
vpermq zmm16, zmm0, 0
vpternlogq zmm16, zmm8, zmm30, 216
vmovdqa64 zmm8, zmm16
vpermq zmm0, zmm0, 149
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4160]
vpternlogq zmm0, zmm16, zmm29, 216
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5696]
vpermq zmm17, zmm17, 0
vpternlogq zmm0, zmm17, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+4736], zmm1
vpermq zmm16, zmm1, 0
vpternlogq zmm16, zmm9, zmm30, 216
vmovdqa64 zmm9, zmm16
vpermq zmm1, zmm1, 149
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4224]
vpternlogq zmm1, zmm16, zmm29, 216
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5760]
vpermq zmm17, zmm17, 0
vpternlogq zmm1, zmm17, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+4800], zmm2
vpermq zmm16, zmm2, 0
vpternlogq zmm16, zmm10, zmm30, 216
vmovdqa64 zmm10, zmm16
vpermq zmm2, zmm2, 149
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4288]
vpternlogq zmm2, zmm16, zmm29, 216
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5824]
vpermq zmm17, zmm17, 0
vpternlogq zmm2, zmm17, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+4864], zmm3
vpermq zmm16, zmm3, 0
vpternlogq zmm16, zmm11, zmm30, 216
vmovdqa64 zmm11, zmm16
vpermq zmm3, zmm3, 149
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4352]
vpternlogq zmm3, zmm16, zmm29, 216
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5888]
vpermq zmm17, zmm17, 0
vpternlogq zmm3, zmm17, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+4928], zmm4
vpermq zmm16, zmm4, 0
vpternlogq zmm16, zmm12, zmm30, 216
vmovdqa64 zmm12, zmm16
vpermq zmm4, zmm4, 149
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4416]
vpternlogq zmm4, zmm16, zmm29, 216
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5952]
vpermq zmm17, zmm17, 0
vpternlogq zmm4, zmm17, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+4992], zmm5
vpermq zmm16, zmm5, 0
vpternlogq zmm16, zmm13, zmm30, 216
vmovdqa64 zmm13, zmm16
vpermq zmm5, zmm5, 149
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4480]
vpternlogq zmm5, zmm16, zmm29, 216
vmovdqu64 zmm17, ZMMWORD PTR [rdi+6016]
vpermq zmm17, zmm17, 0
vpternlogq zmm5, zmm17, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+5056], zmm6
vpermq zmm16, zmm6, 0
vpternlogq zmm16, zmm14, zmm30, 216
vmovdqa64 zmm14, zmm16
vpermq zmm6, zmm6, 149
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4544]
vpternlogq zmm6, zmm16, zmm29, 216
vmovdqu64 zmm17, ZMMWORD PTR [rdi+6080]
vpermq zmm17, zmm17, 0
vpternlogq zmm6, zmm17, zmm31, 216
vmovdqu64 ZMMWORD PTR [rdi+5120], zmm7
vpermq zmm16, zmm7, 0
vpternlogq zmm16, zmm15, zmm30, 216
vmovdqa64 zmm15, zmm16
vpermq zmm7, zmm7, 149
vmovdqu64 zmm16, ZMMWORD PTR [rdi+4608]
vpternlogq zmm7, zmm16, zmm29, 216
vmovdqu64 zmm17, ZMMWORD PTR [rdi+6144]
vpermq zmm17, zmm17, 0
vpternlogq zmm7, zmm17, zmm31, 216
call {vg_p384_mul8_ifma}
vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
vbroadcasti64x4 zmm30, YMMWORD PTR [r10+136]
vbroadcasti64x4 zmm31, YMMWORD PTR [r10+128]
vpermq zmm16, zmm0, 85
vpermq zmm17, zmm0, 170
vpermq zmm8, zmm0, 0
vpsubq zmm16, zmm16, zmm8
vpsubq zmm16, zmm16, zmm17
vpsubq zmm16, zmm16, zmm17
vpsubq zmm17, zmm17, zmm16
vpternlogq zmm8, zmm17, zmm29, 216
vpternlogq zmm0, zmm16, zmm29, 216
vmovdqu64 ZMMWORD PTR [rdi+5184], zmm0
vmovdqu64 zmm0, ZMMWORD PTR [rdi+4160]
vpermq zmm0, zmm0, 85
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5696]
vpternlogq zmm0, zmm16, zmm30, 216
vmovdqu64 zmm17, ZMMWORD PTR [rdi+4672]
vpermq zmm17, zmm17, 255
vpternlogq zmm0, zmm17, zmm31, 216
vpermq zmm16, zmm1, 85
vpermq zmm17, zmm1, 170
vpermq zmm9, zmm1, 0
vpsubq zmm16, zmm16, zmm9
vpsubq zmm16, zmm16, zmm17
vpsubq zmm16, zmm16, zmm17
vpsubq zmm17, zmm17, zmm16
vpternlogq zmm9, zmm17, zmm29, 216
vpternlogq zmm1, zmm16, zmm29, 216
vmovdqu64 ZMMWORD PTR [rdi+5248], zmm1
vmovdqu64 zmm1, ZMMWORD PTR [rdi+4224]
vpermq zmm1, zmm1, 85
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5760]
vpternlogq zmm1, zmm16, zmm30, 216
vmovdqu64 zmm17, ZMMWORD PTR [rdi+4736]
vpermq zmm17, zmm17, 255
vpternlogq zmm1, zmm17, zmm31, 216
vpermq zmm16, zmm2, 85
vpermq zmm17, zmm2, 170
vpermq zmm10, zmm2, 0
vpsubq zmm16, zmm16, zmm10
vpsubq zmm16, zmm16, zmm17
vpsubq zmm16, zmm16, zmm17
vpsubq zmm17, zmm17, zmm16
vpternlogq zmm10, zmm17, zmm29, 216
vpternlogq zmm2, zmm16, zmm29, 216
vmovdqu64 ZMMWORD PTR [rdi+5312], zmm2
vmovdqu64 zmm2, ZMMWORD PTR [rdi+4288]
vpermq zmm2, zmm2, 85
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5824]
vpternlogq zmm2, zmm16, zmm30, 216
vmovdqu64 zmm17, ZMMWORD PTR [rdi+4800]
vpermq zmm17, zmm17, 255
vpternlogq zmm2, zmm17, zmm31, 216
vpermq zmm16, zmm3, 85
vpermq zmm17, zmm3, 170
vpermq zmm11, zmm3, 0
vpsubq zmm16, zmm16, zmm11
vpsubq zmm16, zmm16, zmm17
vpsubq zmm16, zmm16, zmm17
vpsubq zmm17, zmm17, zmm16
vpternlogq zmm11, zmm17, zmm29, 216
vpternlogq zmm3, zmm16, zmm29, 216
vmovdqu64 ZMMWORD PTR [rdi+5376], zmm3
vmovdqu64 zmm3, ZMMWORD PTR [rdi+4352]
vpermq zmm3, zmm3, 85
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5888]
vpternlogq zmm3, zmm16, zmm30, 216
vmovdqu64 zmm17, ZMMWORD PTR [rdi+4864]
vpermq zmm17, zmm17, 255
vpternlogq zmm3, zmm17, zmm31, 216
vpermq zmm16, zmm4, 85
vpermq zmm17, zmm4, 170
vpermq zmm12, zmm4, 0
vpsubq zmm16, zmm16, zmm12
vpsubq zmm16, zmm16, zmm17
vpsubq zmm16, zmm16, zmm17
vpsubq zmm17, zmm17, zmm16
vpternlogq zmm12, zmm17, zmm29, 216
vpternlogq zmm4, zmm16, zmm29, 216
vmovdqu64 ZMMWORD PTR [rdi+5440], zmm4
vmovdqu64 zmm4, ZMMWORD PTR [rdi+4416]
vpermq zmm4, zmm4, 85
vmovdqu64 zmm16, ZMMWORD PTR [rdi+5952]
vpternlogq zmm4, zmm16, zmm30, 216
vmovdqu64 zmm17, ZMMWORD PTR [rdi+4928]
vpermq zmm17, zmm17, 255
vpternlogq zmm4, zmm17, zmm31, 216
vpermq zmm16, zmm5, 85
vpermq zmm17, zmm5, 170
vpermq zmm13, zmm5, 0
vpsubq zmm16, zmm16, zmm13
vpsubq zmm16, zmm16, zmm17
vpsubq zmm16, zmm16, zmm17
vpsubq zmm17, zmm17, zmm16
vpternlogq zmm13, zmm17, zmm29, 216
vpternlogq zmm5, zmm16, zmm29, 216
vmovdqu64 ZMMWORD PTR [rdi+5504], zmm5
vmovdqu64 zmm5, ZMMWORD PTR [rdi+4480]
vpermq zmm5, zmm5, 85
vmovdqu64 zmm16, ZMMWORD PTR [rdi+6016]
vpternlogq zmm5, zmm16, zmm30, 216
vmovdqu64 zmm17, ZMMWORD PTR [rdi+4992]
vpermq zmm17, zmm17, 255
vpternlogq zmm5, zmm17, zmm31, 216
vpermq zmm16, zmm6, 85
vpermq zmm17, zmm6, 170
vpermq zmm14, zmm6, 0
vpsubq zmm16, zmm16, zmm14
vpsubq zmm16, zmm16, zmm17
vpsubq zmm16, zmm16, zmm17
vpsubq zmm17, zmm17, zmm16
vpternlogq zmm14, zmm17, zmm29, 216
vpternlogq zmm6, zmm16, zmm29, 216
vmovdqu64 ZMMWORD PTR [rdi+5568], zmm6
vmovdqu64 zmm6, ZMMWORD PTR [rdi+4544]
vpermq zmm6, zmm6, 85
vmovdqu64 zmm16, ZMMWORD PTR [rdi+6080]
vpternlogq zmm6, zmm16, zmm30, 216
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5056]
vpermq zmm17, zmm17, 255
vpternlogq zmm6, zmm17, zmm31, 216
vpermq zmm16, zmm7, 85
vpermq zmm17, zmm7, 170
vpermq zmm15, zmm7, 0
vpsubq zmm16, zmm16, zmm15
vpsubq zmm16, zmm16, zmm17
vpsubq zmm16, zmm16, zmm17
vpsubq zmm17, zmm17, zmm16
vpternlogq zmm15, zmm17, zmm29, 216
vpternlogq zmm7, zmm16, zmm29, 216
vmovdqu64 ZMMWORD PTR [rdi+5632], zmm7
vmovdqu64 zmm7, ZMMWORD PTR [rdi+4608]
vpermq zmm7, zmm7, 85
vmovdqu64 zmm16, ZMMWORD PTR [rdi+6144]
vpternlogq zmm7, zmm16, zmm30, 216
vmovdqu64 zmm17, ZMMWORD PTR [rdi+5120]
vpermq zmm17, zmm17, 255
vpternlogq zmm7, zmm17, zmm31, 216
call {vg_p384_mul8_ifma}
vpbroadcastq ymm8, QWORD PTR [rdi+7040]
vinserti64x4 zmm8, zmm8, ymm8, 1
vpbroadcastq ymm9, QWORD PTR [rdi+7048]
vinserti64x4 zmm9, zmm9, ymm9, 1
vpbroadcastq ymm10, QWORD PTR [rdi+7056]
vinserti64x4 zmm10, zmm10, ymm10, 1
vpbroadcastq ymm11, QWORD PTR [rdi+7064]
vinserti64x4 zmm11, zmm11, ymm11, 1
vpbroadcastq ymm12, QWORD PTR [rdi+7072]
vinserti64x4 zmm12, zmm12, ymm12, 1
vpbroadcastq ymm13, QWORD PTR [rdi+7080]
vinserti64x4 zmm13, zmm13, ymm13, 1
vpbroadcastq ymm14, QWORD PTR [rdi+7088]
vinserti64x4 zmm14, zmm14, ymm14, 1
vpbroadcastq ymm15, QWORD PTR [rdi+7096]
vinserti64x4 zmm15, zmm15, ymm15, 1
vbroadcasti64x4 zmm30, YMMWORD PTR [r10+136]
vbroadcasti64x4 zmm29, YMMWORD PTR [r10+128]
vbroadcasti64x4 zmm28, YMMWORD PTR [r10+152]
vpermq zmm16, zmm0, 0
vpermq zmm17, zmm0, 85
vpsubq zmm16, zmm16, zmm17
vpermq zmm18, zmm0, 170
vmovdqu64 zmm19, ZMMWORD PTR [rdi+5184]
vpermq zmm0, zmm19, 255
vpternlogq zmm0, zmm18, zmm30, 216
vpternlogq zmm0, zmm16, zmm29, 216
vpermq zmm21, zmm19, 0
vpternlogq zmm0, zmm21, zmm28, 216
vpermq zmm16, zmm1, 0
vpermq zmm17, zmm1, 85
vpsubq zmm16, zmm16, zmm17
vpermq zmm18, zmm1, 170
vmovdqu64 zmm19, ZMMWORD PTR [rdi+5248]
vpermq zmm1, zmm19, 255
vpternlogq zmm1, zmm18, zmm30, 216
vpternlogq zmm1, zmm16, zmm29, 216
vpermq zmm21, zmm19, 0
vpternlogq zmm1, zmm21, zmm28, 216
vpermq zmm16, zmm2, 0
vpermq zmm17, zmm2, 85
vpsubq zmm16, zmm16, zmm17
vpermq zmm18, zmm2, 170
vmovdqu64 zmm19, ZMMWORD PTR [rdi+5312]
vpermq zmm2, zmm19, 255
vpternlogq zmm2, zmm18, zmm30, 216
vpternlogq zmm2, zmm16, zmm29, 216
vpermq zmm21, zmm19, 0
vpternlogq zmm2, zmm21, zmm28, 216
vpermq zmm16, zmm3, 0
vpermq zmm17, zmm3, 85
vpsubq zmm16, zmm16, zmm17
vpermq zmm18, zmm3, 170
vmovdqu64 zmm19, ZMMWORD PTR [rdi+5376]
vpermq zmm3, zmm19, 255
vpternlogq zmm3, zmm18, zmm30, 216
vpternlogq zmm3, zmm16, zmm29, 216
vpermq zmm21, zmm19, 0
vpternlogq zmm3, zmm21, zmm28, 216
vpermq zmm16, zmm4, 0
vpermq zmm17, zmm4, 85
vpsubq zmm16, zmm16, zmm17
vpermq zmm18, zmm4, 170
vmovdqu64 zmm19, ZMMWORD PTR [rdi+5440]
vpermq zmm4, zmm19, 255
vpternlogq zmm4, zmm18, zmm30, 216
vpternlogq zmm4, zmm16, zmm29, 216
vpermq zmm21, zmm19, 0
vpternlogq zmm4, zmm21, zmm28, 216
vpermq zmm16, zmm5, 0
vpermq zmm17, zmm5, 85
vpsubq zmm16, zmm16, zmm17
vpermq zmm18, zmm5, 170
vmovdqu64 zmm19, ZMMWORD PTR [rdi+5504]
vpermq zmm5, zmm19, 255
vpternlogq zmm5, zmm18, zmm30, 216
vpternlogq zmm5, zmm16, zmm29, 216
vpermq zmm21, zmm19, 0
vpternlogq zmm5, zmm21, zmm28, 216
vpermq zmm16, zmm6, 0
vpermq zmm17, zmm6, 85
vpsubq zmm16, zmm16, zmm17
vpermq zmm18, zmm6, 170
vmovdqu64 zmm19, ZMMWORD PTR [rdi+5568]
vpermq zmm6, zmm19, 255
vpternlogq zmm6, zmm18, zmm30, 216
vpternlogq zmm6, zmm16, zmm29, 216
vpermq zmm21, zmm19, 0
vpternlogq zmm6, zmm21, zmm28, 216
vpermq zmm16, zmm7, 0
vpermq zmm17, zmm7, 85
vpsubq zmm16, zmm16, zmm17
vpermq zmm18, zmm7, 170
vmovdqu64 zmm19, ZMMWORD PTR [rdi+5632]
vpermq zmm7, zmm19, 255
vpternlogq zmm7, zmm18, zmm30, 216
vpternlogq zmm7, zmm16, zmm29, 216
vpermq zmm21, zmm19, 0
vpternlogq zmm7, zmm21, zmm28, 216
call {vg_p384_mul8_ifma}
vmovdqu64 ZMMWORD PTR [rdi+4672], zmm0
vmovdqu64 ZMMWORD PTR [rdi+4736], zmm1
vmovdqu64 ZMMWORD PTR [rdi+4800], zmm2
vmovdqu64 ZMMWORD PTR [rdi+4864], zmm3
vmovdqu64 ZMMWORD PTR [rdi+4928], zmm4
vmovdqu64 ZMMWORD PTR [rdi+4992], zmm5
vmovdqu64 ZMMWORD PTR [rdi+5056], zmm6
vmovdqu64 ZMMWORD PTR [rdi+5120], zmm7
vmovdqu64 zmm0, ZMMWORD PTR [rdi+4672]
vmovdqu64 zmm1, ZMMWORD PTR [rdi+4736]
vmovdqu64 zmm2, ZMMWORD PTR [rdi+4800]
vmovdqu64 zmm3, ZMMWORD PTR [rdi+4864]
vmovdqu64 zmm4, ZMMWORD PTR [rdi+4928]
vmovdqu64 zmm5, ZMMWORD PTR [rdi+4992]
vmovdqu64 zmm6, ZMMWORD PTR [rdi+5056]
vmovdqu64 zmm7, ZMMWORD PTR [rdi+5120]
vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
vextracti64x4 YMMWORD PTR [rdi+2752], zmm0, 1
vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
vextracti64x4 YMMWORD PTR [rdi+2784], zmm1, 1
vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
vextracti64x4 YMMWORD PTR [rdi+2816], zmm2, 1
vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
vextracti64x4 YMMWORD PTR [rdi+2848], zmm3, 1
vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
vextracti64x4 YMMWORD PTR [rdi+2880], zmm4, 1
vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
vextracti64x4 YMMWORD PTR [rdi+2912], zmm5, 1
vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
vextracti64x4 YMMWORD PTR [rdi+2944], zmm6, 1
vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
vextracti64x4 YMMWORD PTR [rdi+2976], zmm7, 1
vpbroadcastq ymm8, QWORD PTR [rdi+7040]
vpbroadcastq ymm9, QWORD PTR [rdi+7048]
vpbroadcastq ymm10, QWORD PTR [rdi+7056]
vpbroadcastq ymm11, QWORD PTR [rdi+7064]
vpbroadcastq ymm12, QWORD PTR [rdi+7072]
vpbroadcastq ymm13, QWORD PTR [rdi+7080]
vpbroadcastq ymm14, QWORD PTR [rdi+7088]
vpbroadcastq ymm15, QWORD PTR [rdi+7096]
vmovdqu64 ymm31, YMMWORD PTR [r10+136]
vmovdqu64 ymm0, YMMWORD PTR [rdi+2752]
vpaddq ymm16, ymm0, ymm0
vpermq ymm16, ymm16, 170
vpternlogq ymm0, ymm16, ymm31, 216
vpternlogq ymm8, ymm16, ymm31, 216
vmovdqu64 ymm1, YMMWORD PTR [rdi+2784]
vpaddq ymm16, ymm1, ymm1
vpermq ymm16, ymm16, 170
vpternlogq ymm1, ymm16, ymm31, 216
vpternlogq ymm9, ymm16, ymm31, 216
vmovdqu64 ymm2, YMMWORD PTR [rdi+2816]
vpaddq ymm16, ymm2, ymm2
vpermq ymm16, ymm16, 170
vpternlogq ymm2, ymm16, ymm31, 216
vpternlogq ymm10, ymm16, ymm31, 216
vmovdqu64 ymm3, YMMWORD PTR [rdi+2848]
vpaddq ymm16, ymm3, ymm3
vpermq ymm16, ymm16, 170
vpternlogq ymm3, ymm16, ymm31, 216
vpternlogq ymm11, ymm16, ymm31, 216
vmovdqu64 ymm4, YMMWORD PTR [rdi+2880]
vpaddq ymm16, ymm4, ymm4
vpermq ymm16, ymm16, 170
vpternlogq ymm4, ymm16, ymm31, 216
vpternlogq ymm12, ymm16, ymm31, 216
vmovdqu64 ymm5, YMMWORD PTR [rdi+2912]
vpaddq ymm16, ymm5, ymm5
vpermq ymm16, ymm16, 170
vpternlogq ymm5, ymm16, ymm31, 216
vpternlogq ymm13, ymm16, ymm31, 216
vmovdqu64 ymm6, YMMWORD PTR [rdi+2944]
vpaddq ymm16, ymm6, ymm6
vpermq ymm16, ymm16, 170
vpternlogq ymm6, ymm16, ymm31, 216
vpternlogq ymm14, ymm16, ymm31, 216
vmovdqu64 ymm7, YMMWORD PTR [rdi+2976]
vpaddq ymm16, ymm7, ymm7
vpermq ymm16, ymm16, 170
vpternlogq ymm7, ymm16, ymm31, 216
vpternlogq ymm15, ymm16, ymm31, 216
call {vg_p384_mul4_ifma}
vmovdqu64 ymm29, YMMWORD PTR [r10+144]
vmovdqu64 ymm30, YMMWORD PTR [r10+128]
vmovdqu64 ymm31, YMMWORD PTR [r10+152]
vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
vpermq ymm17, ymm0, 0
vpermq ymm8, ymm0, 85
vpermq ymm0, ymm16, 255
vpsubq ymm18, ymm0, ymm17
vpaddq ymm17, ymm0, ymm17
vpaddq ymm19, ymm16, ymm16
vpermq ymm20, ymm16, 0
vpternlogq ymm0, ymm18, ymm29, 216
vpternlogq ymm0, ymm19, ymm30, 216
vpternlogq ymm0, ymm8, ymm31, 216
vpternlogq ymm8, ymm17, ymm29, 216
vpternlogq ymm8, ymm20, ymm31, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
vpermq ymm17, ymm1, 0
vpermq ymm9, ymm1, 85
vpermq ymm1, ymm16, 255
vpsubq ymm18, ymm1, ymm17
vpaddq ymm17, ymm1, ymm17
vpaddq ymm19, ymm16, ymm16
vpermq ymm20, ymm16, 0
vpternlogq ymm1, ymm18, ymm29, 216
vpternlogq ymm1, ymm19, ymm30, 216
vpternlogq ymm1, ymm9, ymm31, 216
vpternlogq ymm9, ymm17, ymm29, 216
vpternlogq ymm9, ymm20, ymm31, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
vpermq ymm17, ymm2, 0
vpermq ymm10, ymm2, 85
vpermq ymm2, ymm16, 255
vpsubq ymm18, ymm2, ymm17
vpaddq ymm17, ymm2, ymm17
vpaddq ymm19, ymm16, ymm16
vpermq ymm20, ymm16, 0
vpternlogq ymm2, ymm18, ymm29, 216
vpternlogq ymm2, ymm19, ymm30, 216
vpternlogq ymm2, ymm10, ymm31, 216
vpternlogq ymm10, ymm17, ymm29, 216
vpternlogq ymm10, ymm20, ymm31, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
vpermq ymm17, ymm3, 0
vpermq ymm11, ymm3, 85
vpermq ymm3, ymm16, 255
vpsubq ymm18, ymm3, ymm17
vpaddq ymm17, ymm3, ymm17
vpaddq ymm19, ymm16, ymm16
vpermq ymm20, ymm16, 0
vpternlogq ymm3, ymm18, ymm29, 216
vpternlogq ymm3, ymm19, ymm30, 216
vpternlogq ymm3, ymm11, ymm31, 216
vpternlogq ymm11, ymm17, ymm29, 216
vpternlogq ymm11, ymm20, ymm31, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
vpermq ymm17, ymm4, 0
vpermq ymm12, ymm4, 85
vpermq ymm4, ymm16, 255
vpsubq ymm18, ymm4, ymm17
vpaddq ymm17, ymm4, ymm17
vpaddq ymm19, ymm16, ymm16
vpermq ymm20, ymm16, 0
vpternlogq ymm4, ymm18, ymm29, 216
vpternlogq ymm4, ymm19, ymm30, 216
vpternlogq ymm4, ymm12, ymm31, 216
vpternlogq ymm12, ymm17, ymm29, 216
vpternlogq ymm12, ymm20, ymm31, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
vpermq ymm17, ymm5, 0
vpermq ymm13, ymm5, 85
vpermq ymm5, ymm16, 255
vpsubq ymm18, ymm5, ymm17
vpaddq ymm17, ymm5, ymm17
vpaddq ymm19, ymm16, ymm16
vpermq ymm20, ymm16, 0
vpternlogq ymm5, ymm18, ymm29, 216
vpternlogq ymm5, ymm19, ymm30, 216
vpternlogq ymm5, ymm13, ymm31, 216
vpternlogq ymm13, ymm17, ymm29, 216
vpternlogq ymm13, ymm20, ymm31, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
vpermq ymm17, ymm6, 0
vpermq ymm14, ymm6, 85
vpermq ymm6, ymm16, 255
vpsubq ymm18, ymm6, ymm17
vpaddq ymm17, ymm6, ymm17
vpaddq ymm19, ymm16, ymm16
vpermq ymm20, ymm16, 0
vpternlogq ymm6, ymm18, ymm29, 216
vpternlogq ymm6, ymm19, ymm30, 216
vpternlogq ymm6, ymm14, ymm31, 216
vpternlogq ymm14, ymm17, ymm29, 216
vpternlogq ymm14, ymm20, ymm31, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
vpermq ymm17, ymm7, 0
vpermq ymm15, ymm7, 85
vpermq ymm7, ymm16, 255
vpsubq ymm18, ymm7, ymm17
vpaddq ymm17, ymm7, ymm17
vpaddq ymm19, ymm16, ymm16
vpermq ymm20, ymm16, 0
vpternlogq ymm7, ymm18, ymm29, 216
vpternlogq ymm7, ymm19, ymm30, 216
vpternlogq ymm7, ymm15, ymm31, 216
vpternlogq ymm15, ymm17, ymm29, 216
vpternlogq ymm15, ymm20, ymm31, 216
call {vg_p384_mul4_ifma}
vmovdqu64 ymm29, YMMWORD PTR [r10+144]
vmovdqu64 ymm30, YMMWORD PTR [r10+168]
vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
vpaddq ymm17, ymm0, ymm0
vpaddq ymm17, ymm17, ymm0
vpermq ymm17, ymm17, 0
vmovdqu64 YMMWORD PTR [rdi+2240], ymm17
vpermq ymm0, ymm0, 170
vpternlogq ymm0, ymm17, ymm29, 216
vmovdqa64 ymm8, ymm17
vpternlogq ymm8, ymm16, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
vpaddq ymm17, ymm1, ymm1
vpaddq ymm17, ymm17, ymm1
vpermq ymm17, ymm17, 0
vmovdqu64 YMMWORD PTR [rdi+2272], ymm17
vpermq ymm1, ymm1, 170
vpternlogq ymm1, ymm17, ymm29, 216
vmovdqa64 ymm9, ymm17
vpternlogq ymm9, ymm16, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
vpaddq ymm17, ymm2, ymm2
vpaddq ymm17, ymm17, ymm2
vpermq ymm17, ymm17, 0
vmovdqu64 YMMWORD PTR [rdi+2304], ymm17
vpermq ymm2, ymm2, 170
vpternlogq ymm2, ymm17, ymm29, 216
vmovdqa64 ymm10, ymm17
vpternlogq ymm10, ymm16, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
vpaddq ymm17, ymm3, ymm3
vpaddq ymm17, ymm17, ymm3
vpermq ymm17, ymm17, 0
vmovdqu64 YMMWORD PTR [rdi+2336], ymm17
vpermq ymm3, ymm3, 170
vpternlogq ymm3, ymm17, ymm29, 216
vmovdqa64 ymm11, ymm17
vpternlogq ymm11, ymm16, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
vpaddq ymm17, ymm4, ymm4
vpaddq ymm17, ymm17, ymm4
vpermq ymm17, ymm17, 0
vmovdqu64 YMMWORD PTR [rdi+2368], ymm17
vpermq ymm4, ymm4, 170
vpternlogq ymm4, ymm17, ymm29, 216
vmovdqa64 ymm12, ymm17
vpternlogq ymm12, ymm16, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
vpaddq ymm17, ymm5, ymm5
vpaddq ymm17, ymm17, ymm5
vpermq ymm17, ymm17, 0
vmovdqu64 YMMWORD PTR [rdi+2400], ymm17
vpermq ymm5, ymm5, 170
vpternlogq ymm5, ymm17, ymm29, 216
vmovdqa64 ymm13, ymm17
vpternlogq ymm13, ymm16, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
vpaddq ymm17, ymm6, ymm6
vpaddq ymm17, ymm17, ymm6
vpermq ymm17, ymm17, 0
vmovdqu64 YMMWORD PTR [rdi+2432], ymm17
vpermq ymm6, ymm6, 170
vpternlogq ymm6, ymm17, ymm29, 216
vmovdqa64 ymm14, ymm17
vpternlogq ymm14, ymm16, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
vpaddq ymm17, ymm7, ymm7
vpaddq ymm17, ymm17, ymm7
vpermq ymm17, ymm17, 0
vmovdqu64 YMMWORD PTR [rdi+2464], ymm17
vpermq ymm7, ymm7, 170
vpternlogq ymm7, ymm17, ymm29, 216
vmovdqa64 ymm15, ymm17
vpternlogq ymm15, ymm16, ymm30, 216
call {vg_p384_mul4_ifma}
vmovdqu64 ymm29, YMMWORD PTR [r10+144]
vmovdqu64 ymm30, YMMWORD PTR [r10+152]
vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
vpermq ymm20, ymm16, 255
vpermq ymm16, ymm16, 85
vpermq ymm17, ymm0, 0
vpaddq ymm18, ymm16, ymm16
vpsubq ymm18, ymm17, ymm18
vpsubq ymm19, ymm16, ymm18
vpternlogq ymm0, ymm18, ymm30, 216
vpternlogq ymm0, ymm20, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+2240]
vpermq ymm0, ymm0, 0
vmovdqa64 ymm8, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
vpermq ymm20, ymm16, 255
vpermq ymm16, ymm16, 85
vpermq ymm17, ymm1, 0
vpaddq ymm18, ymm16, ymm16
vpsubq ymm18, ymm17, ymm18
vpsubq ymm19, ymm16, ymm18
vpternlogq ymm1, ymm18, ymm30, 216
vpternlogq ymm1, ymm20, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
vmovdqu64 ymm1, YMMWORD PTR [rdi+2272]
vpermq ymm1, ymm1, 0
vmovdqa64 ymm9, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
vpermq ymm20, ymm16, 255
vpermq ymm16, ymm16, 85
vpermq ymm17, ymm2, 0
vpaddq ymm18, ymm16, ymm16
vpsubq ymm18, ymm17, ymm18
vpsubq ymm19, ymm16, ymm18
vpternlogq ymm2, ymm18, ymm30, 216
vpternlogq ymm2, ymm20, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
vmovdqu64 ymm2, YMMWORD PTR [rdi+2304]
vpermq ymm2, ymm2, 0
vmovdqa64 ymm10, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
vpermq ymm20, ymm16, 255
vpermq ymm16, ymm16, 85
vpermq ymm17, ymm3, 0
vpaddq ymm18, ymm16, ymm16
vpsubq ymm18, ymm17, ymm18
vpsubq ymm19, ymm16, ymm18
vpternlogq ymm3, ymm18, ymm30, 216
vpternlogq ymm3, ymm20, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
vmovdqu64 ymm3, YMMWORD PTR [rdi+2336]
vpermq ymm3, ymm3, 0
vmovdqa64 ymm11, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
vpermq ymm20, ymm16, 255
vpermq ymm16, ymm16, 85
vpermq ymm17, ymm4, 0
vpaddq ymm18, ymm16, ymm16
vpsubq ymm18, ymm17, ymm18
vpsubq ymm19, ymm16, ymm18
vpternlogq ymm4, ymm18, ymm30, 216
vpternlogq ymm4, ymm20, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
vmovdqu64 ymm4, YMMWORD PTR [rdi+2368]
vpermq ymm4, ymm4, 0
vmovdqa64 ymm12, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
vpermq ymm20, ymm16, 255
vpermq ymm16, ymm16, 85
vpermq ymm17, ymm5, 0
vpaddq ymm18, ymm16, ymm16
vpsubq ymm18, ymm17, ymm18
vpsubq ymm19, ymm16, ymm18
vpternlogq ymm5, ymm18, ymm30, 216
vpternlogq ymm5, ymm20, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
vmovdqu64 ymm5, YMMWORD PTR [rdi+2400]
vpermq ymm5, ymm5, 0
vmovdqa64 ymm13, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
vpermq ymm20, ymm16, 255
vpermq ymm16, ymm16, 85
vpermq ymm17, ymm6, 0
vpaddq ymm18, ymm16, ymm16
vpsubq ymm18, ymm17, ymm18
vpsubq ymm19, ymm16, ymm18
vpternlogq ymm6, ymm18, ymm30, 216
vpternlogq ymm6, ymm20, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
vmovdqu64 ymm6, YMMWORD PTR [rdi+2432]
vpermq ymm6, ymm6, 0
vmovdqa64 ymm14, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
vpermq ymm20, ymm16, 255
vpermq ymm16, ymm16, 85
vpermq ymm17, ymm7, 0
vpaddq ymm18, ymm16, ymm16
vpsubq ymm18, ymm17, ymm18
vpsubq ymm19, ymm16, ymm18
vpternlogq ymm7, ymm18, ymm30, 216
vpternlogq ymm7, ymm20, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
vmovdqu64 ymm7, YMMWORD PTR [rdi+2464]
vpermq ymm7, ymm7, 0
vmovdqa64 ymm15, ymm19
call {vg_p384_mul4_ifma}
vmovdqu64 ymm31, YMMWORD PTR [r10+128]
vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
vpermq ymm17, ymm0, 0
vpsubq ymm17, ymm17, ymm16
vpternlogq ymm16, ymm17, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2752], ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
vpermq ymm17, ymm1, 0
vpsubq ymm17, ymm17, ymm16
vpternlogq ymm16, ymm17, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2784], ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
vpermq ymm17, ymm2, 0
vpsubq ymm17, ymm17, ymm16
vpternlogq ymm16, ymm17, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2816], ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
vpermq ymm17, ymm3, 0
vpsubq ymm17, ymm17, ymm16
vpternlogq ymm16, ymm17, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2848], ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
vpermq ymm17, ymm4, 0
vpsubq ymm17, ymm17, ymm16
vpternlogq ymm16, ymm17, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2880], ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
vpermq ymm17, ymm5, 0
vpsubq ymm17, ymm17, ymm16
vpternlogq ymm16, ymm17, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2912], ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
vpermq ymm17, ymm6, 0
vpsubq ymm17, ymm17, ymm16
vpternlogq ymm16, ymm17, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2944], ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
vpermq ymm17, ymm7, 0
vpsubq ymm17, ymm17, ymm16
vpternlogq ymm16, ymm17, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2976], ymm16
vmovdqu64 ymm31, YMMWORD PTR [r10+160]
vmovdqu64 ymm0, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
vpermq ymm8, ymm16, 68
vpermq ymm17, ymm0, 68
vpternlogq ymm8, ymm17, ymm31, 216
vpermq ymm0, ymm0, 187
vpermq ymm16, ymm16, 187
vpternlogq ymm0, ymm16, ymm31, 216
vmovdqu64 ymm1, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
vpermq ymm9, ymm16, 68
vpermq ymm17, ymm1, 68
vpternlogq ymm9, ymm17, ymm31, 216
vpermq ymm1, ymm1, 187
vpermq ymm16, ymm16, 187
vpternlogq ymm1, ymm16, ymm31, 216
vmovdqu64 ymm2, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
vpermq ymm10, ymm16, 68
vpermq ymm17, ymm2, 68
vpternlogq ymm10, ymm17, ymm31, 216
vpermq ymm2, ymm2, 187
vpermq ymm16, ymm16, 187
vpternlogq ymm2, ymm16, ymm31, 216
vmovdqu64 ymm3, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
vpermq ymm11, ymm16, 68
vpermq ymm17, ymm3, 68
vpternlogq ymm11, ymm17, ymm31, 216
vpermq ymm3, ymm3, 187
vpermq ymm16, ymm16, 187
vpternlogq ymm3, ymm16, ymm31, 216
vmovdqu64 ymm4, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
vpermq ymm12, ymm16, 68
vpermq ymm17, ymm4, 68
vpternlogq ymm12, ymm17, ymm31, 216
vpermq ymm4, ymm4, 187
vpermq ymm16, ymm16, 187
vpternlogq ymm4, ymm16, ymm31, 216
vmovdqu64 ymm5, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
vpermq ymm13, ymm16, 68
vpermq ymm17, ymm5, 68
vpternlogq ymm13, ymm17, ymm31, 216
vpermq ymm5, ymm5, 187
vpermq ymm16, ymm16, 187
vpternlogq ymm5, ymm16, ymm31, 216
vmovdqu64 ymm6, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
vpermq ymm14, ymm16, 68
vpermq ymm17, ymm6, 68
vpternlogq ymm14, ymm17, ymm31, 216
vpermq ymm6, ymm6, 187
vpermq ymm16, ymm16, 187
vpternlogq ymm6, ymm16, ymm31, 216
vmovdqu64 ymm7, YMMWORD PTR [rdi+2720]
vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
vpermq ymm15, ymm16, 68
vpermq ymm17, ymm7, 68
vpternlogq ymm15, ymm17, ymm31, 216
vpermq ymm7, ymm7, 187
vpermq ymm16, ymm16, 187
vpternlogq ymm7, ymm16, ymm31, 216
call {vg_p384_mul4_ifma}
vmovdqu64 ymm31, YMMWORD PTR [r10+160]
vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
vpermq ymm16, ymm0, 238
vpsubq ymm0, ymm16, ymm0
vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vpermq ymm16, ymm16, 68
vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
vpermq ymm17, ymm17, 68
vmovdqa64 ymm8, ymm0
vpternlogq ymm8, ymm17, ymm31, 216
vpternlogq ymm0, ymm16, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
vpermq ymm16, ymm1, 238
vpsubq ymm1, ymm16, ymm1
vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
vpermq ymm16, ymm16, 68
vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
vpermq ymm17, ymm17, 68
vmovdqa64 ymm9, ymm1
vpternlogq ymm9, ymm17, ymm31, 216
vpternlogq ymm1, ymm16, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
vpermq ymm16, ymm2, 238
vpsubq ymm2, ymm16, ymm2
vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
vpermq ymm16, ymm16, 68
vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
vpermq ymm17, ymm17, 68
vmovdqa64 ymm10, ymm2
vpternlogq ymm10, ymm17, ymm31, 216
vpternlogq ymm2, ymm16, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
vpermq ymm16, ymm3, 238
vpsubq ymm3, ymm16, ymm3
vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
vpermq ymm16, ymm16, 68
vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
vpermq ymm17, ymm17, 68
vmovdqa64 ymm11, ymm3
vpternlogq ymm11, ymm17, ymm31, 216
vpternlogq ymm3, ymm16, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
vpermq ymm16, ymm4, 238
vpsubq ymm4, ymm16, ymm4
vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
vpermq ymm16, ymm16, 68
vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
vpermq ymm17, ymm17, 68
vmovdqa64 ymm12, ymm4
vpternlogq ymm12, ymm17, ymm31, 216
vpternlogq ymm4, ymm16, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
vpermq ymm16, ymm5, 238
vpsubq ymm5, ymm16, ymm5
vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
vpermq ymm16, ymm16, 68
vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
vpermq ymm17, ymm17, 68
vmovdqa64 ymm13, ymm5
vpternlogq ymm13, ymm17, ymm31, 216
vpternlogq ymm5, ymm16, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
vpermq ymm16, ymm6, 238
vpsubq ymm6, ymm16, ymm6
vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
vpermq ymm16, ymm16, 68
vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
vpermq ymm17, ymm17, 68
vmovdqa64 ymm14, ymm6
vpternlogq ymm14, ymm17, ymm31, 216
vpternlogq ymm6, ymm16, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
vpermq ymm16, ymm7, 238
vpsubq ymm7, ymm16, ymm7
vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
vpermq ymm16, ymm16, 68
vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
vpermq ymm17, ymm17, 68
vmovdqa64 ymm15, ymm7
vpternlogq ymm15, ymm17, ymm31, 216
vpternlogq ymm7, ymm16, ymm31, 216
call {vg_p384_mul4_ifma}
vpbroadcastq ymm8, QWORD PTR [rdi+4096]
vpbroadcastq ymm9, QWORD PTR [rdi+4104]
vpbroadcastq ymm10, QWORD PTR [rdi+4112]
vpbroadcastq ymm11, QWORD PTR [rdi+4120]
vpbroadcastq ymm12, QWORD PTR [rdi+4128]
vpbroadcastq ymm13, QWORD PTR [rdi+4136]
vpbroadcastq ymm14, QWORD PTR [rdi+4144]
vpbroadcastq ymm15, QWORD PTR [rdi+4152]
vmovdqu64 ymm29, YMMWORD PTR [r10+144]
vmovdqu64 ymm30, YMMWORD PTR [r10+136]
vmovdqu64 ymm31, YMMWORD PTR [r10+128]
vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
vpermq ymm16, ymm0, 0
vpternlogq ymm16, ymm8, ymm30, 216
vmovdqa64 ymm8, ymm16
vpermq ymm0, ymm0, 149
vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
vpternlogq ymm0, ymm16, ymm29, 216
vmovdqu64 ymm17, YMMWORD PTR [rdi+3008]
vpermq ymm17, ymm17, 0
vpternlogq ymm0, ymm17, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
vpermq ymm16, ymm1, 0
vpternlogq ymm16, ymm9, ymm30, 216
vmovdqa64 ymm9, ymm16
vpermq ymm1, ymm1, 149
vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
vpternlogq ymm1, ymm16, ymm29, 216
vmovdqu64 ymm17, YMMWORD PTR [rdi+3040]
vpermq ymm17, ymm17, 0
vpternlogq ymm1, ymm17, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
vpermq ymm16, ymm2, 0
vpternlogq ymm16, ymm10, ymm30, 216
vmovdqa64 ymm10, ymm16
vpermq ymm2, ymm2, 149
vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
vpternlogq ymm2, ymm16, ymm29, 216
vmovdqu64 ymm17, YMMWORD PTR [rdi+3072]
vpermq ymm17, ymm17, 0
vpternlogq ymm2, ymm17, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
vpermq ymm16, ymm3, 0
vpternlogq ymm16, ymm11, ymm30, 216
vmovdqa64 ymm11, ymm16
vpermq ymm3, ymm3, 149
vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
vpternlogq ymm3, ymm16, ymm29, 216
vmovdqu64 ymm17, YMMWORD PTR [rdi+3104]
vpermq ymm17, ymm17, 0
vpternlogq ymm3, ymm17, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
vpermq ymm16, ymm4, 0
vpternlogq ymm16, ymm12, ymm30, 216
vmovdqa64 ymm12, ymm16
vpermq ymm4, ymm4, 149
vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
vpternlogq ymm4, ymm16, ymm29, 216
vmovdqu64 ymm17, YMMWORD PTR [rdi+3136]
vpermq ymm17, ymm17, 0
vpternlogq ymm4, ymm17, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
vpermq ymm16, ymm5, 0
vpternlogq ymm16, ymm13, ymm30, 216
vmovdqa64 ymm13, ymm16
vpermq ymm5, ymm5, 149
vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
vpternlogq ymm5, ymm16, ymm29, 216
vmovdqu64 ymm17, YMMWORD PTR [rdi+3168]
vpermq ymm17, ymm17, 0
vpternlogq ymm5, ymm17, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
vpermq ymm16, ymm6, 0
vpternlogq ymm16, ymm14, ymm30, 216
vmovdqa64 ymm14, ymm16
vpermq ymm6, ymm6, 149
vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
vpternlogq ymm6, ymm16, ymm29, 216
vmovdqu64 ymm17, YMMWORD PTR [rdi+3200]
vpermq ymm17, ymm17, 0
vpternlogq ymm6, ymm17, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
vpermq ymm16, ymm7, 0
vpternlogq ymm16, ymm15, ymm30, 216
vmovdqa64 ymm15, ymm16
vpermq ymm7, ymm7, 149
vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
vpternlogq ymm7, ymm16, ymm29, 216
vmovdqu64 ymm17, YMMWORD PTR [rdi+3232]
vpermq ymm17, ymm17, 0
vpternlogq ymm7, ymm17, ymm31, 216
call {vg_p384_mul4_ifma}
vmovdqu64 ymm29, YMMWORD PTR [r10+144]
vmovdqu64 ymm30, YMMWORD PTR [r10+136]
vmovdqu64 ymm31, YMMWORD PTR [r10+128]
vpermq ymm16, ymm0, 85
vpermq ymm17, ymm0, 170
vpermq ymm8, ymm0, 0
vpsubq ymm16, ymm16, ymm8
vpsubq ymm16, ymm16, ymm17
vpsubq ymm16, ymm16, ymm17
vpsubq ymm17, ymm17, ymm16
vpternlogq ymm8, ymm17, ymm29, 216
vpternlogq ymm0, ymm16, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+2240]
vpermq ymm0, ymm0, 85
vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
vpternlogq ymm0, ymm16, ymm30, 216
vmovdqu64 ymm17, YMMWORD PTR [rdi+2496]
vpermq ymm17, ymm17, 255
vpternlogq ymm0, ymm17, ymm31, 216
vpermq ymm16, ymm1, 85
vpermq ymm17, ymm1, 170
vpermq ymm9, ymm1, 0
vpsubq ymm16, ymm16, ymm9
vpsubq ymm16, ymm16, ymm17
vpsubq ymm16, ymm16, ymm17
vpsubq ymm17, ymm17, ymm16
vpternlogq ymm9, ymm17, ymm29, 216
vpternlogq ymm1, ymm16, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
vmovdqu64 ymm1, YMMWORD PTR [rdi+2272]
vpermq ymm1, ymm1, 85
vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
vpternlogq ymm1, ymm16, ymm30, 216
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vpermq ymm17, ymm17, 255
vpternlogq ymm1, ymm17, ymm31, 216
vpermq ymm16, ymm2, 85
vpermq ymm17, ymm2, 170
vpermq ymm10, ymm2, 0
vpsubq ymm16, ymm16, ymm10
vpsubq ymm16, ymm16, ymm17
vpsubq ymm16, ymm16, ymm17
vpsubq ymm17, ymm17, ymm16
vpternlogq ymm10, ymm17, ymm29, 216
vpternlogq ymm2, ymm16, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
vmovdqu64 ymm2, YMMWORD PTR [rdi+2304]
vpermq ymm2, ymm2, 85
vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
vpternlogq ymm2, ymm16, ymm30, 216
vmovdqu64 ymm17, YMMWORD PTR [rdi+2560]
vpermq ymm17, ymm17, 255
vpternlogq ymm2, ymm17, ymm31, 216
vpermq ymm16, ymm3, 85
vpermq ymm17, ymm3, 170
vpermq ymm11, ymm3, 0
vpsubq ymm16, ymm16, ymm11
vpsubq ymm16, ymm16, ymm17
vpsubq ymm16, ymm16, ymm17
vpsubq ymm17, ymm17, ymm16
vpternlogq ymm11, ymm17, ymm29, 216
vpternlogq ymm3, ymm16, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
vmovdqu64 ymm3, YMMWORD PTR [rdi+2336]
vpermq ymm3, ymm3, 85
vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
vpternlogq ymm3, ymm16, ymm30, 216
vmovdqu64 ymm17, YMMWORD PTR [rdi+2592]
vpermq ymm17, ymm17, 255
vpternlogq ymm3, ymm17, ymm31, 216
vpermq ymm16, ymm4, 85
vpermq ymm17, ymm4, 170
vpermq ymm12, ymm4, 0
vpsubq ymm16, ymm16, ymm12
vpsubq ymm16, ymm16, ymm17
vpsubq ymm16, ymm16, ymm17
vpsubq ymm17, ymm17, ymm16
vpternlogq ymm12, ymm17, ymm29, 216
vpternlogq ymm4, ymm16, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
vmovdqu64 ymm4, YMMWORD PTR [rdi+2368]
vpermq ymm4, ymm4, 85
vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
vpternlogq ymm4, ymm16, ymm30, 216
vmovdqu64 ymm17, YMMWORD PTR [rdi+2624]
vpermq ymm17, ymm17, 255
vpternlogq ymm4, ymm17, ymm31, 216
vpermq ymm16, ymm5, 85
vpermq ymm17, ymm5, 170
vpermq ymm13, ymm5, 0
vpsubq ymm16, ymm16, ymm13
vpsubq ymm16, ymm16, ymm17
vpsubq ymm16, ymm16, ymm17
vpsubq ymm17, ymm17, ymm16
vpternlogq ymm13, ymm17, ymm29, 216
vpternlogq ymm5, ymm16, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
vmovdqu64 ymm5, YMMWORD PTR [rdi+2400]
vpermq ymm5, ymm5, 85
vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
vpternlogq ymm5, ymm16, ymm30, 216
vmovdqu64 ymm17, YMMWORD PTR [rdi+2656]
vpermq ymm17, ymm17, 255
vpternlogq ymm5, ymm17, ymm31, 216
vpermq ymm16, ymm6, 85
vpermq ymm17, ymm6, 170
vpermq ymm14, ymm6, 0
vpsubq ymm16, ymm16, ymm14
vpsubq ymm16, ymm16, ymm17
vpsubq ymm16, ymm16, ymm17
vpsubq ymm17, ymm17, ymm16
vpternlogq ymm14, ymm17, ymm29, 216
vpternlogq ymm6, ymm16, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
vmovdqu64 ymm6, YMMWORD PTR [rdi+2432]
vpermq ymm6, ymm6, 85
vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
vpternlogq ymm6, ymm16, ymm30, 216
vmovdqu64 ymm17, YMMWORD PTR [rdi+2688]
vpermq ymm17, ymm17, 255
vpternlogq ymm6, ymm17, ymm31, 216
vpermq ymm16, ymm7, 85
vpermq ymm17, ymm7, 170
vpermq ymm15, ymm7, 0
vpsubq ymm16, ymm16, ymm15
vpsubq ymm16, ymm16, ymm17
vpsubq ymm16, ymm16, ymm17
vpsubq ymm17, ymm17, ymm16
vpternlogq ymm15, ymm17, ymm29, 216
vpternlogq ymm7, ymm16, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
vmovdqu64 ymm7, YMMWORD PTR [rdi+2464]
vpermq ymm7, ymm7, 85
vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
vpternlogq ymm7, ymm16, ymm30, 216
vmovdqu64 ymm17, YMMWORD PTR [rdi+2720]
vpermq ymm17, ymm17, 255
vpternlogq ymm7, ymm17, ymm31, 216
call {vg_p384_mul4_ifma}
vmovdqu64 ymm29, YMMWORD PTR [r10+144]
vmovdqu64 ymm30, YMMWORD PTR [r10+136]
vpermq ymm16, ymm0, 0
vpsubq ymm16, ymm16, ymm0
vpermq ymm8, ymm0, 170
vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
vpermq ymm0, ymm17, 255
vpternlogq ymm8, ymm0, ymm30, 216
vpternlogq ymm0, ymm17, ymm29, 216
vpternlogq ymm0, ymm16, ymm30, 216
vpermq ymm16, ymm1, 0
vpsubq ymm16, ymm16, ymm1
vpermq ymm9, ymm1, 170
vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
vpermq ymm1, ymm17, 255
vpternlogq ymm9, ymm1, ymm30, 216
vpternlogq ymm1, ymm17, ymm29, 216
vpternlogq ymm1, ymm16, ymm30, 216
vpermq ymm16, ymm2, 0
vpsubq ymm16, ymm16, ymm2
vpermq ymm10, ymm2, 170
vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
vpermq ymm2, ymm17, 255
vpternlogq ymm10, ymm2, ymm30, 216
vpternlogq ymm2, ymm17, ymm29, 216
vpternlogq ymm2, ymm16, ymm30, 216
vpermq ymm16, ymm3, 0
vpsubq ymm16, ymm16, ymm3
vpermq ymm11, ymm3, 170
vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
vpermq ymm3, ymm17, 255
vpternlogq ymm11, ymm3, ymm30, 216
vpternlogq ymm3, ymm17, ymm29, 216
vpternlogq ymm3, ymm16, ymm30, 216
vpermq ymm16, ymm4, 0
vpsubq ymm16, ymm16, ymm4
vpermq ymm12, ymm4, 170
vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
vpermq ymm4, ymm17, 255
vpternlogq ymm12, ymm4, ymm30, 216
vpternlogq ymm4, ymm17, ymm29, 216
vpternlogq ymm4, ymm16, ymm30, 216
vpermq ymm16, ymm5, 0
vpsubq ymm16, ymm16, ymm5
vpermq ymm13, ymm5, 170
vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
vpermq ymm5, ymm17, 255
vpternlogq ymm13, ymm5, ymm30, 216
vpternlogq ymm5, ymm17, ymm29, 216
vpternlogq ymm5, ymm16, ymm30, 216
vpermq ymm16, ymm6, 0
vpsubq ymm16, ymm16, ymm6
vpermq ymm14, ymm6, 170
vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
vpermq ymm6, ymm17, 255
vpternlogq ymm14, ymm6, ymm30, 216
vpternlogq ymm6, ymm17, ymm29, 216
vpternlogq ymm6, ymm16, ymm30, 216
vpermq ymm16, ymm7, 0
vpsubq ymm16, ymm16, ymm7
vpermq ymm15, ymm7, 170
vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
vpermq ymm7, ymm17, 255
vpternlogq ymm15, ymm7, ymm30, 216
vpternlogq ymm7, ymm17, ymm29, 216
vpternlogq ymm7, ymm16, ymm30, 216
call {vg_p384_mul4_ifma}
vmovdqu64 ymm31, YMMWORD PTR [r10]
vpaddq ymm31, ymm0, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+32]
vpaddq ymm30, ymm1, ymm30
vmovdqu64 ymm29, YMMWORD PTR [r10+64]
vpaddq ymm29, ymm2, ymm29
vmovdqu64 ymm28, YMMWORD PTR [r10+32]
vpaddq ymm28, ymm3, ymm28
vmovdqu64 ymm27, YMMWORD PTR [r10+32]
vpaddq ymm27, ymm4, ymm27
vmovdqu64 ymm26, YMMWORD PTR [r10+32]
vpaddq ymm26, ymm5, ymm26
vmovdqu64 ymm25, YMMWORD PTR [r10+32]
vpaddq ymm25, ymm6, ymm25
vmovdqu64 ymm24, YMMWORD PTR [r10+32]
vpaddq ymm24, ymm7, ymm24
vpsrlq ymm23, ymm24, 48
vpsllq ymm22, ymm23, 32
vmovdqu64 ymm21, YMMWORD PTR [r10+96]
vpandq ymm21, ymm24, ymm21
vpsubq ymm31, ymm31, ymm22
vpaddq ymm31, ymm31, ymm23
vpaddq ymm29, ymm29, ymm22
vpaddq ymm29, ymm29, ymm23
vmovdqu64 ymm0, YMMWORD PTR [r10+96]
vpandq ymm0, ymm31, ymm0
vmovdqu64 ymm24, YMMWORD PTR [r10+96]
vpandq ymm24, ymm30, ymm24
vmovdqu64 ymm23, YMMWORD PTR [r10+96]
vpandq ymm23, ymm29, ymm23
vmovdqu64 ymm22, YMMWORD PTR [r10+96]
vpandq ymm22, ymm28, ymm22
vmovdqu64 ymm20, YMMWORD PTR [r10+96]
vpandq ymm20, ymm27, ymm20
vmovdqu64 ymm19, YMMWORD PTR [r10+96]
vpandq ymm19, ymm26, ymm19
vmovdqu64 ymm18, YMMWORD PTR [r10+96]
vpandq ymm18, ymm25, ymm18
vpsrlq ymm31, ymm31, 48
vpsrlq ymm30, ymm30, 48
vpsrlq ymm29, ymm29, 48
vpsrlq ymm28, ymm28, 48
vpsrlq ymm27, ymm27, 48
vpsrlq ymm26, ymm26, 48
vpsrlq ymm25, ymm25, 48
vpaddq ymm1, ymm24, ymm31
vpaddq ymm2, ymm23, ymm30
vpaddq ymm3, ymm22, ymm29
vpaddq ymm4, ymm20, ymm28
vpaddq ymm5, ymm19, ymm27
vpaddq ymm6, ymm18, ymm26
vpaddq ymm7, ymm21, ymm25
vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
vzeroupper
mov rax, QWORD PTR [rdi+3040]
mov rcx, QWORD PTR [rdi+3104]
mov rdx, QWORD PTR [rdi+3168]
mov r14, QWORD PTR [rdi+3232]
mov r8, rax
shl r8, 48
shr rax, 16
mov r9, rcx
shl r9, 16
shr rcx, 48
mov r10, rdx
shl r10, 48
or r10, rcx
shr rdx, 16
mov r11, r14
shl r11, 16
shr r14, 48
mov QWORD PTR [rdi+736], r8
mov QWORD PTR [rdi+744], rax
mov QWORD PTR [rdi+752], r9
mov QWORD PTR [rdi+760], r10
mov QWORD PTR [rdi+768], rdx
mov QWORD PTR [rdi+776], r11
mov r8, QWORD PTR [rdi+3008]
mov r9, QWORD PTR [rdi+3072]
mov r10, r9
shl r9, 32
shr r10, 32
mov r11, QWORD PTR [rdi+3136]
mov r12, QWORD PTR [rdi+3200]
mov r13, r12
shl r12, 32
shr r13, 32
add r8, QWORD PTR [rdi+736]
adc r9, QWORD PTR [rdi+744]
adc r10, QWORD PTR [rdi+752]
adc r11, QWORD PTR [rdi+760]
adc r12, QWORD PTR [rdi+768]
adc r13, QWORD PTR [rdi+776]
adc r14, 0
sub r8, QWORD PTR [rdi+64]
sbb r9, QWORD PTR [rdi+72]
sbb r10, QWORD PTR [rdi+80]
sbb r11, QWORD PTR [rdi+88]
sbb r12, QWORD PTR [rdi+96]
sbb r13, QWORD PTR [rdi+104]
sbb r14, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+736], r8
mov QWORD PTR [rdi+744], r9
mov QWORD PTR [rdi+752], r10
mov QWORD PTR [rdi+760], r11
mov QWORD PTR [rdi+768], r12
mov QWORD PTR [rdi+776], r13
mov rax, QWORD PTR [rdi+3048]
mov rcx, QWORD PTR [rdi+3112]
mov rdx, QWORD PTR [rdi+3176]
mov r14, QWORD PTR [rdi+3240]
mov r8, rax
shl r8, 48
shr rax, 16
mov r9, rcx
shl r9, 16
shr rcx, 48
mov r10, rdx
shl r10, 48
or r10, rcx
shr rdx, 16
mov r11, r14
shl r11, 16
shr r14, 48
mov QWORD PTR [rdi+784], r8
mov QWORD PTR [rdi+792], rax
mov QWORD PTR [rdi+800], r9
mov QWORD PTR [rdi+808], r10
mov QWORD PTR [rdi+816], rdx
mov QWORD PTR [rdi+824], r11
mov r8, QWORD PTR [rdi+3016]
mov r9, QWORD PTR [rdi+3080]
mov r10, r9
shl r9, 32
shr r10, 32
mov r11, QWORD PTR [rdi+3144]
mov r12, QWORD PTR [rdi+3208]
mov r13, r12
shl r12, 32
shr r13, 32
add r8, QWORD PTR [rdi+784]
adc r9, QWORD PTR [rdi+792]
adc r10, QWORD PTR [rdi+800]
adc r11, QWORD PTR [rdi+808]
adc r12, QWORD PTR [rdi+816]
adc r13, QWORD PTR [rdi+824]
adc r14, 0
sub r8, QWORD PTR [rdi+64]
sbb r9, QWORD PTR [rdi+72]
sbb r10, QWORD PTR [rdi+80]
sbb r11, QWORD PTR [rdi+88]
sbb r12, QWORD PTR [rdi+96]
sbb r13, QWORD PTR [rdi+104]
sbb r14, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+784], r8
mov QWORD PTR [rdi+792], r9
mov QWORD PTR [rdi+800], r10
mov QWORD PTR [rdi+808], r11
mov QWORD PTR [rdi+816], r12
mov QWORD PTR [rdi+824], r13
mov rax, QWORD PTR [rdi+3056]
mov rcx, QWORD PTR [rdi+3120]
mov rdx, QWORD PTR [rdi+3184]
mov r14, QWORD PTR [rdi+3248]
mov r8, rax
shl r8, 48
shr rax, 16
mov r9, rcx
shl r9, 16
shr rcx, 48
mov r10, rdx
shl r10, 48
or r10, rcx
shr rdx, 16
mov r11, r14
shl r11, 16
shr r14, 48
mov QWORD PTR [rdi+832], r8
mov QWORD PTR [rdi+840], rax
mov QWORD PTR [rdi+848], r9
mov QWORD PTR [rdi+856], r10
mov QWORD PTR [rdi+864], rdx
mov QWORD PTR [rdi+872], r11
mov r8, QWORD PTR [rdi+3024]
mov r9, QWORD PTR [rdi+3088]
mov r10, r9
shl r9, 32
shr r10, 32
mov r11, QWORD PTR [rdi+3152]
mov r12, QWORD PTR [rdi+3216]
mov r13, r12
shl r12, 32
shr r13, 32
add r8, QWORD PTR [rdi+832]
adc r9, QWORD PTR [rdi+840]
adc r10, QWORD PTR [rdi+848]
adc r11, QWORD PTR [rdi+856]
adc r12, QWORD PTR [rdi+864]
adc r13, QWORD PTR [rdi+872]
adc r14, 0
sub r8, QWORD PTR [rdi+64]
sbb r9, QWORD PTR [rdi+72]
sbb r10, QWORD PTR [rdi+80]
sbb r11, QWORD PTR [rdi+88]
sbb r12, QWORD PTR [rdi+96]
sbb r13, QWORD PTR [rdi+104]
sbb r14, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+832], r8
mov QWORD PTR [rdi+840], r9
mov QWORD PTR [rdi+848], r10
mov QWORD PTR [rdi+856], r11
mov QWORD PTR [rdi+864], r12
mov QWORD PTR [rdi+872], r13
movabs rax, -8589934591
mov QWORD PTR [rdi+880], rax
movabs rax, 8589934592
mov QWORD PTR [rdi+888], rax
movabs rax, -8589934592
mov QWORD PTR [rdi+896], rax
movabs rax, 8589934592
mov QWORD PTR [rdi+904], rax
mov eax, 1
mov QWORD PTR [rdi+912], rax
xor eax, eax
mov QWORD PTR [rdi+920], rax
mov r12, rsi
mov esi, 832
mov edx, 832
mov ecx, 880
call {vg_p384_mul_mod_p_adx}
mov rsi, r12
movabs rax, -6004057881994515149
mov QWORD PTR [rdi+880], rax
movabs rax, 5569629697143517994
mov QWORD PTR [rdi+888], rax
movabs rax, -3228152031437706037
mov QWORD PTR [rdi+896], rax
movabs rax, -6148914691236517206
mov QWORD PTR [rdi+904], rax
mov QWORD PTR [rdi+912], rax
mov QWORD PTR [rdi+920], rax
xor eax, eax
mov QWORD PTR [rdi+928], rax
mov r8, QWORD PTR [rdi+880]
add r8, QWORD PTR [rdi+1552]
mov QWORD PTR [rdi+880], r8
mov r8, QWORD PTR [rdi+888]
adc r8, QWORD PTR [rdi+1560]
mov QWORD PTR [rdi+888], r8
mov r8, QWORD PTR [rdi+896]
adc r8, QWORD PTR [rdi+1568]
mov QWORD PTR [rdi+896], r8
mov r8, QWORD PTR [rdi+904]
adc r8, QWORD PTR [rdi+1576]
mov QWORD PTR [rdi+904], r8
mov r8, QWORD PTR [rdi+912]
adc r8, QWORD PTR [rdi+1584]
mov QWORD PTR [rdi+912], r8
mov r8, QWORD PTR [rdi+920]
adc r8, QWORD PTR [rdi+1592]
mov QWORD PTR [rdi+920], r8
mov r8, QWORD PTR [rdi+928]
adc r8, 0
mov QWORD PTR [rdi+928], r8
mov rax, QWORD PTR [rdi+880]
or rax, QWORD PTR [rdi+888]
or rax, QWORD PTR [rdi+896]
or rax, QWORD PTR [rdi+904]
or rax, QWORD PTR [rdi+912]
or rax, QWORD PTR [rdi+920]
xor ecx, ecx
sub rcx, rax
sbb rcx, rcx
movabs rax, -4712017146467790417
mov QWORD PTR [rdi+1024], rax
movabs rax, 6597926542241086814
mov QWORD PTR [rdi+1032], rax
movabs rax, -1935563085145382929
mov QWORD PTR [rdi+1040], rax
movabs rax, 6447733277936512960
mov QWORD PTR [rdi+1048], rax
movabs rax, -5443834816881145776
mov QWORD PTR [rdi+1056], rax
movabs rax, -6792360689605496120
mov QWORD PTR [rdi+1064], rax
movabs rax, 1182022353919746099
mov QWORD PTR [rdi+1072], rax
movabs rax, -1568076740144583042
mov QWORD PTR [rdi+1080], rax
movabs rax, 5288807035842873173
mov QWORD PTR [rdi+1088], rax
movabs rax, 9153242649671505601
mov QWORD PTR [rdi+1096], rax
movabs rax, -1005727007372520193
mov QWORD PTR [rdi+1104], rax
movabs rax, -8881387266167972628
mov QWORD PTR [rdi+1112], rax
movabs rax, -4294967295
mov QWORD PTR [rdi+1120], rax
mov eax, -1
mov QWORD PTR [rdi+1128], rax
mov eax, 1
mov QWORD PTR [rdi+1136], rax
xor eax, eax
mov QWORD PTR [rdi+1144], rax
mov QWORD PTR [rdi+1152], rax
mov QWORD PTR [rdi+1160], rax
mov rax, QWORD PTR [rdi+1024]
mov rdx, QWORD PTR [rdi+736]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+736], rax
mov rax, QWORD PTR [rdi+1032]
mov rdx, QWORD PTR [rdi+744]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+744], rax
mov rax, QWORD PTR [rdi+1040]
mov rdx, QWORD PTR [rdi+752]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+752], rax
mov rax, QWORD PTR [rdi+1048]
mov rdx, QWORD PTR [rdi+760]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+760], rax
mov rax, QWORD PTR [rdi+1056]
mov rdx, QWORD PTR [rdi+768]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+768], rax
mov rax, QWORD PTR [rdi+1064]
mov rdx, QWORD PTR [rdi+776]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+776], rax
mov rax, QWORD PTR [rdi+1072]
mov rdx, QWORD PTR [rdi+784]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+784], rax
mov rax, QWORD PTR [rdi+1080]
mov rdx, QWORD PTR [rdi+792]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+792], rax
mov rax, QWORD PTR [rdi+1088]
mov rdx, QWORD PTR [rdi+800]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+800], rax
mov rax, QWORD PTR [rdi+1096]
mov rdx, QWORD PTR [rdi+808]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+808], rax
mov rax, QWORD PTR [rdi+1104]
mov rdx, QWORD PTR [rdi+816]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+816], rax
mov rax, QWORD PTR [rdi+1112]
mov rdx, QWORD PTR [rdi+824]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+824], rax
mov rax, QWORD PTR [rdi+1120]
mov rdx, QWORD PTR [rdi+832]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+832], rax
mov rax, QWORD PTR [rdi+1128]
mov rdx, QWORD PTR [rdi+840]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+840], rax
mov rax, QWORD PTR [rdi+1136]
mov rdx, QWORD PTR [rdi+848]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+848], rax
mov rax, QWORD PTR [rdi+1144]
mov rdx, QWORD PTR [rdi+856]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+856], rax
mov rax, QWORD PTR [rdi+1152]
mov rdx, QWORD PTR [rdi+864]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+864], rax
mov rax, QWORD PTR [rdi+1160]
mov rdx, QWORD PTR [rdi+872]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+872], rax
movabs rax, 7378753721756658010
mov QWORD PTR [rdi+880], rax
movabs rax, 6528712692459021658
mov QWORD PTR [rdi+888], rax
movabs rax, 7307483648361866581
mov QWORD PTR [rdi+896], rax
movabs rax, 6148914691236517205
mov QWORD PTR [rdi+904], rax
mov QWORD PTR [rdi+912], rax
mov QWORD PTR [rdi+920], rax
xor eax, eax
mov QWORD PTR [rdi+928], rax
mov r8, QWORD PTR [rdi+880]
add r8, QWORD PTR [rdi+1552]
mov QWORD PTR [rdi+880], r8
mov r8, QWORD PTR [rdi+888]
adc r8, QWORD PTR [rdi+1560]
mov QWORD PTR [rdi+888], r8
mov r8, QWORD PTR [rdi+896]
adc r8, QWORD PTR [rdi+1568]
mov QWORD PTR [rdi+896], r8
mov r8, QWORD PTR [rdi+904]
adc r8, QWORD PTR [rdi+1576]
mov QWORD PTR [rdi+904], r8
mov r8, QWORD PTR [rdi+912]
adc r8, QWORD PTR [rdi+1584]
mov QWORD PTR [rdi+912], r8
mov r8, QWORD PTR [rdi+920]
adc r8, QWORD PTR [rdi+1592]
mov QWORD PTR [rdi+920], r8
mov r8, QWORD PTR [rdi+928]
adc r8, 0
mov QWORD PTR [rdi+928], r8
mov rax, QWORD PTR [rdi+880]
or rax, QWORD PTR [rdi+888]
or rax, QWORD PTR [rdi+896]
or rax, QWORD PTR [rdi+904]
or rax, QWORD PTR [rdi+912]
or rax, QWORD PTR [rdi+920]
xor ecx, ecx
sub rcx, rax
sbb rcx, rcx
movabs rax, -4712017146467790417
mov QWORD PTR [rdi+1024], rax
movabs rax, 6597926542241086814
mov QWORD PTR [rdi+1032], rax
movabs rax, -1935563085145382929
mov QWORD PTR [rdi+1040], rax
movabs rax, 6447733277936512960
mov QWORD PTR [rdi+1048], rax
movabs rax, -5443834816881145776
mov QWORD PTR [rdi+1056], rax
movabs rax, -6792360689605496120
mov QWORD PTR [rdi+1064], rax
movabs rax, -1182022349624778804
mov QWORD PTR [rdi+1072], rax
movabs rax, 1568076735849615745
mov QWORD PTR [rdi+1080], rax
movabs rax, -5288807035842873175
mov QWORD PTR [rdi+1088], rax
movabs rax, -9153242649671505602
mov QWORD PTR [rdi+1096], rax
movabs rax, 1005727007372520192
mov QWORD PTR [rdi+1104], rax
movabs rax, 8881387266167972627
mov QWORD PTR [rdi+1112], rax
movabs rax, -4294967295
mov QWORD PTR [rdi+1120], rax
mov eax, -1
mov QWORD PTR [rdi+1128], rax
mov eax, 1
mov QWORD PTR [rdi+1136], rax
xor eax, eax
mov QWORD PTR [rdi+1144], rax
mov QWORD PTR [rdi+1152], rax
mov QWORD PTR [rdi+1160], rax
mov rax, QWORD PTR [rdi+1024]
mov rdx, QWORD PTR [rdi+736]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+736], rax
mov rax, QWORD PTR [rdi+1032]
mov rdx, QWORD PTR [rdi+744]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+744], rax
mov rax, QWORD PTR [rdi+1040]
mov rdx, QWORD PTR [rdi+752]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+752], rax
mov rax, QWORD PTR [rdi+1048]
mov rdx, QWORD PTR [rdi+760]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+760], rax
mov rax, QWORD PTR [rdi+1056]
mov rdx, QWORD PTR [rdi+768]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+768], rax
mov rax, QWORD PTR [rdi+1064]
mov rdx, QWORD PTR [rdi+776]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+776], rax
mov rax, QWORD PTR [rdi+1072]
mov rdx, QWORD PTR [rdi+784]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+784], rax
mov rax, QWORD PTR [rdi+1080]
mov rdx, QWORD PTR [rdi+792]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+792], rax
mov rax, QWORD PTR [rdi+1088]
mov rdx, QWORD PTR [rdi+800]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+800], rax
mov rax, QWORD PTR [rdi+1096]
mov rdx, QWORD PTR [rdi+808]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+808], rax
mov rax, QWORD PTR [rdi+1104]
mov rdx, QWORD PTR [rdi+816]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+816], rax
mov rax, QWORD PTR [rdi+1112]
mov rdx, QWORD PTR [rdi+824]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+824], rax
mov rax, QWORD PTR [rdi+1120]
mov rdx, QWORD PTR [rdi+832]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+832], rax
mov rax, QWORD PTR [rdi+1128]
mov rdx, QWORD PTR [rdi+840]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+840], rax
mov rax, QWORD PTR [rdi+1136]
mov rdx, QWORD PTR [rdi+848]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+848], rax
mov rax, QWORD PTR [rdi+1144]
mov rdx, QWORD PTR [rdi+856]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+856], rax
mov rax, QWORD PTR [rdi+1152]
mov rdx, QWORD PTR [rdi+864]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+864], rax
mov rax, QWORD PTR [rdi+1160]
mov rdx, QWORD PTR [rdi+872]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+872], rax
mov rbx, QWORD PTR [rdi+1456]
mov rbp, QWORD PTR [rdi+1464]
mov r12, QWORD PTR [rdi+1472]
mov r13, QWORD PTR [rdi+1480]
mov r14, QWORD PTR [rdi+1488]
mov r15, QWORD PTR [rdi+1496]
ret
.p2align 6"#,
        vg_p384_hcomb_point_ifma_r2 = sym crate::ec_p384::vg_p384_hcomb_point_ifma_r2::vg_p384_hcomb_point_ifma_r2,
        vg_p384_hcomb_point_ifma_r3 = sym crate::ec_p384::vg_p384_hcomb_point_ifma_r3::vg_p384_hcomb_point_ifma_r3,
        vg_p384_hcomb_point_ifma_r0 = sym crate::ec_p384::vg_p384_hcomb_point_ifma_r0::vg_p384_hcomb_point_ifma_r0,
        vg_p384_hcomb_point_ifma_r1 = sym crate::ec_p384::vg_p384_hcomb_point_ifma_r1::vg_p384_hcomb_point_ifma_r1,
        vg_p384_mul8_ifma = sym crate::ec_p384::vg_p384_mul8_ifma::vg_p384_mul8_ifma,
        vg_p384_mul4_ifma = sym crate::ec_p384::vg_p384_mul4_ifma::vg_p384_mul4_ifma,
        vg_p384_mul_mod_p_adx = sym crate::ec_p384::vg_p384_mul_mod_p_adx::vg_p384_mul_mod_p_adx,
    )
}
