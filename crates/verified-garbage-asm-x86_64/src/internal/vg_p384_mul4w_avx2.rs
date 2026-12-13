//! timing-only woven mul4 (bench branch)
#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_mul4w_avx2() {
    core::arch::naked_asm!(
        r#"add r13, 1248
and r13, 65535
vmovdqu ymm15, YMMWORD PTR [r10+32]
vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
vmovdqu ymm8, YMMWORD PTR [rdi+5120]
vpaddq ymm1, ymm1, YMMWORD PTR [r10+96]
vpcmpeqd ymm8, ymm8, YMMWORD PTR [rdi+5152]
vpaddq ymm2, ymm2, YMMWORD PTR [r10+128]
vpand ymm9, ymm8, YMMWORD PTR [r11+r13+0]
vpaddq ymm3, ymm3, YMMWORD PTR [r10+96]
vpor ymm9, ymm9, YMMWORD PTR [rdi+5888]
vpaddq ymm4, ymm4, YMMWORD PTR [r10+96]
vmovdqu YMMWORD PTR [rdi+5888], ymm9
vpaddq ymm5, ymm5, YMMWORD PTR [r10+96]
vpaddq ymm6, ymm6, YMMWORD PTR [r10+96]
vpaddq ymm7, ymm7, YMMWORD PTR [r10+96]
vpsrlq ymm8, ymm7, 48
vpsllq ymm9, ymm8, 32
vpaddq ymm0, ymm0, ymm8
vpsubq ymm0, ymm0, ymm9
vpaddq ymm2, ymm2, ymm8
vpaddq ymm2, ymm2, ymm9
vpsrlq ymm12, ymm7, 24
vpand ymm13, ymm7, ymm15
vpand ymm11, ymm12, ymm15
vpsrlq ymm14, ymm6, 48
vpaddq ymm10, ymm13, ymm14
vmovdqu YMMWORD PTR [rdi+1440], ymm10
vmovdqu YMMWORD PTR [rdi+1472], ymm11
vpsrlq ymm12, ymm6, 24
vmovdqu ymm7, YMMWORD PTR [rdi+5120]
vpand ymm13, ymm6, ymm15
vpcmpeqd ymm7, ymm7, YMMWORD PTR [rdi+5152]
vpand ymm11, ymm12, ymm15
vpand ymm8, ymm7, YMMWORD PTR [r11+r13+32]
vpsrlq ymm14, ymm5, 48
vpor ymm8, ymm8, YMMWORD PTR [rdi+5920]
vpaddq ymm10, ymm13, ymm14
vmovdqu YMMWORD PTR [rdi+5920], ymm8
vmovdqu YMMWORD PTR [rdi+1376], ymm10
vmovdqu YMMWORD PTR [rdi+1408], ymm11
vpsrlq ymm12, ymm5, 24
vpand ymm13, ymm5, ymm15
vpand ymm11, ymm12, ymm15
vpsrlq ymm14, ymm4, 48
vpaddq ymm10, ymm13, ymm14
vmovdqu YMMWORD PTR [rdi+1312], ymm10
vmovdqu YMMWORD PTR [rdi+1344], ymm11
vpsrlq ymm12, ymm4, 24
vpand ymm13, ymm4, ymm15
vpand ymm11, ymm12, ymm15
vpsrlq ymm14, ymm3, 48
vpaddq ymm10, ymm13, ymm14
vmovdqu YMMWORD PTR [rdi+1248], ymm10
vmovdqu YMMWORD PTR [rdi+1280], ymm11
vpsrlq ymm12, ymm3, 24
vmovdqu ymm4, YMMWORD PTR [rdi+5120]
vpand ymm13, ymm3, ymm15
vpcmpeqd ymm4, ymm4, YMMWORD PTR [rdi+5152]
vpand ymm7, ymm12, ymm15
vpand ymm5, ymm4, YMMWORD PTR [r11+r13+64]
vpsrlq ymm14, ymm2, 48
vpor ymm5, ymm5, YMMWORD PTR [rdi+5952]
vpaddq ymm6, ymm13, ymm14
vmovdqu YMMWORD PTR [rdi+5952], ymm5
vpsrlq ymm12, ymm2, 24
vpand ymm13, ymm2, ymm15
vpand ymm5, ymm12, ymm15
vpsrlq ymm14, ymm1, 48
vpaddq ymm4, ymm13, ymm14
vpsrlq ymm12, ymm1, 24
vpand ymm13, ymm1, ymm15
vpand ymm3, ymm12, ymm15
vpsrlq ymm14, ymm0, 48
vpaddq ymm2, ymm13, ymm14
vpsrlq ymm12, ymm0, 24
vpand ymm13, ymm0, ymm15
vpand ymm1, ymm12, ymm15
vmovdqa ymm0, ymm13
vmovdqu ymm8, YMMWORD PTR [rdi+1216]
vpaddq ymm8, ymm8, YMMWORD PTR [r10+96]
vmovdqu YMMWORD PTR [rdi+1216], ymm8
vmovdqu ymm11, YMMWORD PTR [rdi+5120]
vpsrlq ymm8, ymm8, 48
vpcmpeqd ymm11, ymm11, YMMWORD PTR [rdi+5184]
vpsllq ymm9, ymm8, 32
vpand ymm12, ymm11, YMMWORD PTR [r11+r13+96]
vmovdqu ymm10, YMMWORD PTR [rdi+992]
vpor ymm12, ymm12, YMMWORD PTR [rdi+5888]
vpaddq ymm10, ymm10, YMMWORD PTR [r10+64]
vmovdqu YMMWORD PTR [rdi+5888], ymm12
vpsubq ymm10, ymm10, ymm9
vpaddq ymm10, ymm10, ymm8
vpand ymm12, ymm10, ymm15
vpsrlq ymm13, ymm10, 24
vpand ymm13, ymm13, ymm15
vmovdqu YMMWORD PTR [rdi+640], ymm12
vmovdqu YMMWORD PTR [rdi+672], ymm13
vpsrlq ymm10, ymm10, 48
vmovdqu ymm11, YMMWORD PTR [rdi+1024]
vpaddq ymm11, ymm11, YMMWORD PTR [r10+96]
vpand ymm12, ymm11, ymm15
vpsrlq ymm13, ymm11, 24
vpand ymm13, ymm13, ymm15
vpaddq ymm12, ymm12, ymm10
vmovdqu YMMWORD PTR [rdi+704], ymm12
vmovdqu YMMWORD PTR [rdi+832], ymm13
vpsrlq ymm11, ymm11, 48
vmovdqu ymm13, YMMWORD PTR [rdi+5120]
vmovdqu ymm10, YMMWORD PTR [rdi+1056]
vpcmpeqd ymm13, ymm13, YMMWORD PTR [rdi+5184]
vpaddq ymm10, ymm10, YMMWORD PTR [r10+128]
vpand ymm14, ymm13, YMMWORD PTR [r11+r13+128]
vpaddq ymm10, ymm10, ymm9
vpor ymm14, ymm14, YMMWORD PTR [rdi+5920]
vpaddq ymm10, ymm10, ymm8
vmovdqu YMMWORD PTR [rdi+5920], ymm14
vpand ymm12, ymm10, ymm15
vpsrlq ymm13, ymm10, 24
vpand ymm13, ymm13, ymm15
vpaddq ymm12, ymm12, ymm11
vmovdqu YMMWORD PTR [rdi+864], ymm12
vmovdqu YMMWORD PTR [rdi+896], ymm13
vpsrlq ymm10, ymm10, 48
vmovdqu ymm11, YMMWORD PTR [rdi+1088]
vpaddq ymm11, ymm11, YMMWORD PTR [r10+96]
vpand ymm12, ymm11, ymm15
vpsrlq ymm13, ymm11, 24
vpand ymm13, ymm13, ymm15
vpaddq ymm12, ymm12, ymm10
vmovdqu YMMWORD PTR [rdi+928], ymm12
vmovdqu YMMWORD PTR [rdi+960], ymm13
vpsrlq ymm11, ymm11, 48
vmovdqu ymm10, YMMWORD PTR [rdi+1120]
vmovdqu ymm8, YMMWORD PTR [rdi+5120]
vpaddq ymm10, ymm10, YMMWORD PTR [r10+96]
vpcmpeqd ymm8, ymm8, YMMWORD PTR [rdi+5184]
vpand ymm12, ymm10, ymm15
vpand ymm9, ymm8, YMMWORD PTR [r11+r13+160]
vpsrlq ymm13, ymm10, 24
vpor ymm9, ymm9, YMMWORD PTR [rdi+5952]
vpand ymm13, ymm13, ymm15
vmovdqu YMMWORD PTR [rdi+5952], ymm9
vpaddq ymm12, ymm12, ymm11
vmovdqu YMMWORD PTR [rdi+992], ymm12
vmovdqu YMMWORD PTR [rdi+1024], ymm13
vpsrlq ymm10, ymm10, 48
vmovdqu ymm11, YMMWORD PTR [rdi+1152]
vpaddq ymm11, ymm11, YMMWORD PTR [r10+96]
vpand ymm12, ymm11, ymm15
vpsrlq ymm13, ymm11, 24
vpand ymm13, ymm13, ymm15
vpaddq ymm12, ymm12, ymm10
vmovdqu YMMWORD PTR [rdi+1056], ymm12
vmovdqu YMMWORD PTR [rdi+1088], ymm13
vpsrlq ymm11, ymm11, 48
vmovdqu ymm10, YMMWORD PTR [rdi+1184]
vpaddq ymm10, ymm10, YMMWORD PTR [r10+96]
vpand ymm12, ymm10, ymm15
vpsrlq ymm13, ymm10, 24
vmovdqu ymm8, YMMWORD PTR [rdi+5120]
vpand ymm13, ymm13, ymm15
vpcmpeqd ymm8, ymm8, YMMWORD PTR [rdi+5216]
vpaddq ymm12, ymm12, ymm11
vpand ymm9, ymm8, YMMWORD PTR [r11+r13+192]
vmovdqu YMMWORD PTR [rdi+1120], ymm12
vpor ymm9, ymm9, YMMWORD PTR [rdi+5888]
vmovdqu YMMWORD PTR [rdi+1152], ymm13
vmovdqu YMMWORD PTR [rdi+5888], ymm9
vpsrlq ymm10, ymm10, 48
vmovdqu ymm11, YMMWORD PTR [rdi+1216]
vpand ymm12, ymm11, ymm15
vpsrlq ymm13, ymm11, 24
vpand ymm13, ymm13, ymm15
vpaddq ymm12, ymm12, ymm10
vmovdqu YMMWORD PTR [rdi+1184], ymm12
vmovdqu YMMWORD PTR [rdi+1216], ymm13
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+640]
vmovdqa ymm10, ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+672]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+8096], ymm10
vmovdqu ymm10, YMMWORD PTR [rdi+5120]
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+704]
vpcmpeqd ymm10, ymm10, YMMWORD PTR [rdi+5216]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+672]
vpand ymm12, ymm10, YMMWORD PTR [r11+r13+224]
vpaddq ymm8, ymm8, ymm9
vpor ymm12, ymm12, YMMWORD PTR [rdi+5920]
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+640]
vmovdqu YMMWORD PTR [rdi+5920], ymm12
vpaddq ymm8, ymm8, ymm9
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+832]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm12, ymm10, ymm9
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+864]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+704]
vmovdqu ymm10, YMMWORD PTR [rdi+5120]
vpaddq ymm8, ymm8, ymm9
vpcmpeqd ymm10, ymm10, YMMWORD PTR [rdi+5216]
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+672]
vpand ymm13, ymm10, YMMWORD PTR [r11+r13+256]
vpaddq ymm8, ymm8, ymm9
vpor ymm13, ymm13, YMMWORD PTR [rdi+5952]
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+640]
vmovdqu YMMWORD PTR [rdi+5952], ymm13
vpaddq ymm8, ymm8, ymm9
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+896]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm13, ymm10, ymm9
vmovdqu ymm10, YMMWORD PTR [rdi+5120]
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+928]
vpcmpeqd ymm10, ymm10, YMMWORD PTR [rdi+5248]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+896]
vpand ymm14, ymm10, YMMWORD PTR [r11+r13+288]
vpaddq ymm8, ymm8, ymm9
vpor ymm14, ymm14, YMMWORD PTR [rdi+5888]
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+864]
vmovdqu YMMWORD PTR [rdi+5888], ymm14
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+960]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vmovdqu ymm11, YMMWORD PTR [rdi+5120]
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+832]
vpcmpeqd ymm11, ymm11, YMMWORD PTR [rdi+5248]
vpaddq ymm8, ymm8, ymm9
vpand ymm14, ymm11, YMMWORD PTR [r11+r13+320]
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+704]
vpor ymm14, ymm14, YMMWORD PTR [rdi+5920]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+5920], ymm14
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm14, ymm10, ymm9
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+992]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+1504], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1024]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+1792], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1056]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+1824], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1088]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+1856], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1120]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+1952], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1152]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+2048], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1184]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+2080], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1216]
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1184]
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5248]
vpaddq ymm8, ymm8, ymm9
vpand ymm10, ymm0, YMMWORD PTR [r11+r13+352]
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1152]
vpor ymm10, ymm10, YMMWORD PTR [rdi+5952]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+5952], ymm10
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1120]
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpaddq ymm8, ymm8, ymm9
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5280]
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1088]
vpand ymm10, ymm0, YMMWORD PTR [r11+r13+384]
vpaddq ymm8, ymm8, ymm9
vpor ymm10, ymm10, YMMWORD PTR [rdi+5888]
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1056]
vmovdqu YMMWORD PTR [rdi+5888], ymm10
vpaddq ymm8, ymm8, ymm9
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1024]
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5280]
vpaddq ymm8, ymm8, ymm9
vpand ymm10, ymm0, YMMWORD PTR [r11+r13+416]
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+992]
vpor ymm10, ymm10, YMMWORD PTR [rdi+5920]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+5920], ymm10
vmovdqu YMMWORD PTR [rdi+3264], ymm8
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpmuludq ymm8, ymm1, YMMWORD PTR [rdi+1216]
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5280]
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1184]
vpand ymm10, ymm0, YMMWORD PTR [r11+r13+448]
vpaddq ymm8, ymm8, ymm9
vpor ymm10, ymm10, YMMWORD PTR [rdi+5952]
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1152]
vmovdqu YMMWORD PTR [rdi+5952], ymm10
vpaddq ymm8, ymm8, ymm9
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1120]
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5312]
vpaddq ymm8, ymm8, ymm9
vpand ymm1, ymm0, YMMWORD PTR [r11+r13+480]
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1088]
vpor ymm1, ymm1, YMMWORD PTR [rdi+5888]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+5888], ymm1
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1056]
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpaddq ymm8, ymm8, ymm9
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5312]
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1024]
vpand ymm1, ymm0, YMMWORD PTR [r11+r13+512]
vpaddq ymm8, ymm8, ymm9
vpor ymm1, ymm1, YMMWORD PTR [rdi+5920]
vmovdqu YMMWORD PTR [rdi+3968], ymm8
vmovdqu YMMWORD PTR [rdi+5920], ymm1
vpmuludq ymm8, ymm2, YMMWORD PTR [rdi+1216]
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1184]
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5312]
vpaddq ymm8, ymm8, ymm9
vpand ymm1, ymm0, YMMWORD PTR [r11+r13+544]
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1152]
vpor ymm1, ymm1, YMMWORD PTR [rdi+5952]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+5952], ymm1
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+4000], ymm8
vpmuludq ymm8, ymm3, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1152]
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5344]
vpaddq ymm8, ymm8, ymm9
vpand ymm1, ymm0, YMMWORD PTR [r11+r13+576]
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1120]
vpor ymm1, ymm1, YMMWORD PTR [rdi+5888]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+5888], ymm1
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+7936], ymm8
vpmuludq ymm8, ymm4, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+7968], ymm8
vpmuludq ymm8, ymm5, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+8000], ymm8
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpmuludq ymm8, ymm6, YMMWORD PTR [rdi+1216]
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5344]
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1184]
vpand ymm1, ymm0, YMMWORD PTR [r11+r13+608]
vpaddq ymm8, ymm8, ymm9
vpor ymm1, ymm1, YMMWORD PTR [rdi+5920]
vmovdqu YMMWORD PTR [rdi+8032], ymm8
vmovdqu YMMWORD PTR [rdi+5920], ymm1
vpmuludq ymm8, ymm7, YMMWORD PTR [rdi+1216]
vmovdqu YMMWORD PTR [rdi+8064], ymm8
vmovdqu ymm0, YMMWORD PTR [rdi+1248]
vmovdqu ymm1, YMMWORD PTR [rdi+1280]
vmovdqu ymm2, YMMWORD PTR [rdi+1312]
vmovdqu ymm3, YMMWORD PTR [rdi+1344]
vmovdqu ymm4, YMMWORD PTR [rdi+1376]
vmovdqu ymm5, YMMWORD PTR [rdi+1408]
vmovdqu ymm6, YMMWORD PTR [rdi+1440]
vmovdqu ymm7, YMMWORD PTR [rdi+1472]
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+1504]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+672]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+1792]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+1792], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+704]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+1824]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+832]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+1856]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+1856], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+864]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+1952]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+896]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+2048]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+2048], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+928]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+2080]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+960]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+3264]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+3264], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+992]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+3968]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1024]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+4000]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+4000], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1056]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+7936]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1088]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+7968]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+7968], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1120]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+8000]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1152]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+8032]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+8032], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1184]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+8064]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1216]
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1184]
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5344]
vpaddq ymm8, ymm8, ymm9
vpand ymm11, ymm0, YMMWORD PTR [r11+r13+640]
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1152]
vpor ymm11, ymm11, YMMWORD PTR [rdi+5952]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+5952], ymm11
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1120]
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpaddq ymm8, ymm8, ymm9
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5376]
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1088]
vpand ymm11, ymm0, YMMWORD PTR [r11+r13+672]
vpaddq ymm8, ymm8, ymm9
vpor ymm11, ymm11, YMMWORD PTR [rdi+5888]
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1056]
vmovdqu YMMWORD PTR [rdi+5888], ymm11
vpaddq ymm8, ymm8, ymm9
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1024]
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5376]
vpaddq ymm8, ymm8, ymm9
vpand ymm11, ymm0, YMMWORD PTR [r11+r13+704]
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+992]
vpor ymm11, ymm11, YMMWORD PTR [rdi+5920]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+5920], ymm11
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+1248], ymm10
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpmuludq ymm8, ymm1, YMMWORD PTR [rdi+1216]
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5376]
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1184]
vpand ymm10, ymm0, YMMWORD PTR [r11+r13+736]
vpaddq ymm8, ymm8, ymm9
vpor ymm10, ymm10, YMMWORD PTR [rdi+5952]
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1152]
vmovdqu YMMWORD PTR [rdi+5952], ymm10
vpaddq ymm8, ymm8, ymm9
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1120]
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5408]
vpaddq ymm8, ymm8, ymm9
vpand ymm1, ymm0, YMMWORD PTR [r11+r13+768]
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1088]
vpor ymm1, ymm1, YMMWORD PTR [rdi+5888]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+5888], ymm1
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1056]
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpaddq ymm8, ymm8, ymm9
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5408]
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1024]
vpand ymm1, ymm0, YMMWORD PTR [r11+r13+800]
vpaddq ymm8, ymm8, ymm9
vpor ymm1, ymm1, YMMWORD PTR [rdi+5920]
vpaddq ymm10, ymm8, ymm11
vmovdqu YMMWORD PTR [rdi+5920], ymm1
vpmuludq ymm8, ymm2, YMMWORD PTR [rdi+1216]
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1184]
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5408]
vpaddq ymm8, ymm8, ymm9
vpand ymm1, ymm0, YMMWORD PTR [r11+r13+832]
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1152]
vpor ymm1, ymm1, YMMWORD PTR [rdi+5952]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+5952], ymm1
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1120]
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpaddq ymm8, ymm8, ymm9
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5440]
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1088]
vpand ymm1, ymm0, YMMWORD PTR [r11+r13+864]
vpaddq ymm8, ymm8, ymm9
vpor ymm1, ymm1, YMMWORD PTR [rdi+5888]
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1056]
vmovdqu YMMWORD PTR [rdi+5888], ymm1
vpaddq ymm8, ymm8, ymm9
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpand ymm9, ymm8, ymm15
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5440]
vpsrlq ymm11, ymm8, 24
vpand ymm1, ymm0, YMMWORD PTR [r11+r13+896]
vpsllq ymm9, ymm9, 24
vpor ymm1, ymm1, YMMWORD PTR [rdi+5920]
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+5920], ymm1
vmovdqu YMMWORD PTR [rdi+1280], ymm10
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpmuludq ymm8, ymm3, YMMWORD PTR [rdi+1216]
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5440]
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1184]
vpand ymm1, ymm0, YMMWORD PTR [r11+r13+928]
vpaddq ymm8, ymm8, ymm9
vpor ymm1, ymm1, YMMWORD PTR [rdi+5952]
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1152]
vmovdqu YMMWORD PTR [rdi+5952], ymm1
vpaddq ymm8, ymm8, ymm9
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1120]
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5472]
vpaddq ymm8, ymm8, ymm9
vpand ymm1, ymm0, YMMWORD PTR [r11+r13+960]
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1088]
vpor ymm1, ymm1, YMMWORD PTR [rdi+5888]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+5888], ymm1
vpaddq ymm10, ymm8, ymm11
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpmuludq ymm8, ymm4, YMMWORD PTR [rdi+1216]
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5472]
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1184]
vpand ymm1, ymm0, YMMWORD PTR [r11+r13+992]
vpaddq ymm8, ymm8, ymm9
vpor ymm1, ymm1, YMMWORD PTR [rdi+5920]
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1152]
vmovdqu YMMWORD PTR [rdi+5920], ymm1
vpaddq ymm8, ymm8, ymm9
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1120]
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5472]
vpaddq ymm8, ymm8, ymm9
vpand ymm1, ymm0, YMMWORD PTR [r11+r13+1024]
vpand ymm9, ymm8, ymm15
vpor ymm1, ymm1, YMMWORD PTR [rdi+5952]
vpsrlq ymm11, ymm8, 24
vmovdqu YMMWORD PTR [rdi+5952], ymm1
vpsllq ymm9, ymm9, 24
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpaddq ymm10, ymm10, ymm9
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5504]
vmovdqu YMMWORD PTR [rdi+1312], ymm10
vpand ymm1, ymm0, YMMWORD PTR [r11+r13+1056]
vpmuludq ymm8, ymm5, YMMWORD PTR [rdi+1216]
vpor ymm1, ymm1, YMMWORD PTR [rdi+5888]
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1184]
vmovdqu YMMWORD PTR [rdi+5888], ymm1
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vmovdqu ymm0, YMMWORD PTR [rdi+5120]
vpaddq ymm10, ymm8, ymm11
vpcmpeqd ymm0, ymm0, YMMWORD PTR [rdi+5504]
vpmuludq ymm8, ymm6, YMMWORD PTR [rdi+1216]
vpand ymm1, ymm0, YMMWORD PTR [r11+r13+1088]
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1184]
vpor ymm1, ymm1, YMMWORD PTR [rdi+5920]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+5920], ymm1
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+1344], ymm10
vpmuludq ymm8, ymm7, YMMWORD PTR [rdi+1216]
vpaddq ymm10, ymm8, ymm11
vmovdqu YMMWORD PTR [rdi+1376], ymm10
vmovdqu YMMWORD PTR [rdi+1408], ymm12
vmovdqu YMMWORD PTR [rdi+1440], ymm13
vmovdqu YMMWORD PTR [rdi+1472], ymm14
vmovdqu ymm15, YMMWORD PTR [r10]
vmovdqu ymm8, YMMWORD PTR [rdi+4000]
vpsllq ymm9, ymm8, 32
vpand ymm9, ymm9, ymm15
vpaddq ymm13, ymm8, ymm9
vpsubq ymm9, ymm8, ymm9
vmovdqu ymm1, YMMWORD PTR [rdi+5120]
vpaddq ymm0, ymm9, YMMWORD PTR [rdi+8096]
vpcmpeqd ymm1, ymm1, YMMWORD PTR [rdi+5504]
vmovdqa ymm10, ymm13
vpand ymm2, ymm1, YMMWORD PTR [r11+r13+1120]
vmovdqu ymm12, YMMWORD PTR [rdi+7968]
vpor ymm2, ymm2, YMMWORD PTR [rdi+5952]
vpsllq ymm9, ymm12, 32
vmovdqu YMMWORD PTR [rdi+5952], ymm2
vpand ymm9, ymm9, ymm15
vpsrlq ymm8, ymm8, 16
vpaddq ymm9, ymm9, ymm8
vpaddq ymm13, ymm12, ymm9
vpsubq ymm9, ymm12, ymm9
vpaddq ymm1, ymm9, YMMWORD PTR [rdi+1408]
vmovdqa ymm11, ymm13
vmovdqu ymm8, YMMWORD PTR [rdi+8032]
vpsllq ymm9, ymm8, 32
vpand ymm9, ymm9, ymm15
vpsrlq ymm12, ymm12, 16
vpaddq ymm9, ymm9, ymm12
vpaddq ymm13, ymm8, ymm9
vpsubq ymm9, ymm8, ymm9
vpaddq ymm2, ymm9, YMMWORD PTR [rdi+1440]
vpaddq ymm2, ymm2, ymm10
vmovdqa ymm10, ymm13
vmovdqu ymm3, YMMWORD PTR [rdi+5120]
vmovdqu ymm12, YMMWORD PTR [rdi+1248]
vpcmpeqd ymm3, ymm3, YMMWORD PTR [rdi+5536]
vpsllq ymm9, ymm12, 32
vpand ymm4, ymm3, YMMWORD PTR [r11+r13+1152]
vpand ymm9, ymm9, ymm15
vpor ymm4, ymm4, YMMWORD PTR [rdi+5888]
vpsrlq ymm8, ymm8, 16
vmovdqu YMMWORD PTR [rdi+5888], ymm4
vpaddq ymm9, ymm9, ymm8
vpaddq ymm13, ymm12, ymm9
vpsubq ymm9, ymm12, ymm9
vpaddq ymm3, ymm9, YMMWORD PTR [rdi+1472]
vpaddq ymm3, ymm3, ymm11
vmovdqa ymm11, ymm13
vmovdqu ymm8, YMMWORD PTR [rdi+1280]
vpsllq ymm9, ymm8, 32
vpand ymm9, ymm9, ymm15
vpsrlq ymm12, ymm12, 16
vpaddq ymm9, ymm9, ymm12
vpaddq ymm13, ymm8, ymm9
vpsubq ymm9, ymm8, ymm9
vpaddq ymm4, ymm9, YMMWORD PTR [rdi+1792]
vpaddq ymm4, ymm4, ymm10
vmovdqa ymm10, ymm13
vmovdqu ymm12, YMMWORD PTR [rdi+1312]
vmovdqu ymm5, YMMWORD PTR [rdi+5120]
vpsllq ymm9, ymm12, 32
vpcmpeqd ymm5, ymm5, YMMWORD PTR [rdi+5536]
vpand ymm9, ymm9, ymm15
vpand ymm6, ymm5, YMMWORD PTR [r11+r13+1184]
vpsrlq ymm8, ymm8, 16
vpor ymm6, ymm6, YMMWORD PTR [rdi+5920]
vpaddq ymm9, ymm9, ymm8
vmovdqu YMMWORD PTR [rdi+5920], ymm6
vpaddq ymm13, ymm12, ymm9
vpsubq ymm9, ymm12, ymm9
vpaddq ymm5, ymm9, YMMWORD PTR [rdi+1856]
vpaddq ymm5, ymm5, ymm11
vmovdqa ymm11, ymm13
vmovdqu ymm8, YMMWORD PTR [rdi+1344]
vpsllq ymm9, ymm8, 32
vpand ymm9, ymm9, ymm15
vpsrlq ymm12, ymm12, 16
vpaddq ymm9, ymm9, ymm12
vpaddq ymm13, ymm8, ymm9
vpsubq ymm9, ymm8, ymm9
vpaddq ymm6, ymm9, YMMWORD PTR [rdi+2048]
vpaddq ymm6, ymm6, ymm10
vmovdqa ymm10, ymm13
vmovdqu ymm12, YMMWORD PTR [rdi+1376]
vpsllq ymm9, ymm12, 32
vmovdqu ymm7, YMMWORD PTR [rdi+5120]
vpand ymm9, ymm9, ymm15
vpcmpeqd ymm7, ymm7, YMMWORD PTR [rdi+5536]
vpsrlq ymm8, ymm8, 16
vpand ymm14, ymm7, YMMWORD PTR [r11+r13+1216]
vpaddq ymm9, ymm9, ymm8
vpor ymm14, ymm14, YMMWORD PTR [rdi+5952]
vpaddq ymm13, ymm12, ymm9
vmovdqu YMMWORD PTR [rdi+5952], ymm14
vpsubq ymm9, ymm12, ymm9
vpaddq ymm7, ymm9, YMMWORD PTR [rdi+3264]
vpaddq ymm7, ymm7, ymm11
vmovdqa ymm11, ymm13
vpsrlq ymm12, ymm12, 16
vpsubq ymm10, ymm10, ymm12
vpaddq ymm13, ymm10, YMMWORD PTR [r10+160]
vpsllq ymm9, ymm13, 32
vpand ymm9, ymm9, ymm15
vpaddq ymm0, ymm0, ymm10
vpsubq ymm0, ymm0, ymm9
vpaddq ymm2, ymm2, ymm10
vpaddq ymm2, ymm2, ymm9
vpsrlq ymm13, ymm13, 16
vmovdqu ymm8, YMMWORD PTR [r10+192]
vpsubq ymm13, ymm13, ymm8
vpsllq ymm9, ymm11, 32
vpand ymm9, ymm9, ymm15
vpaddq ymm9, ymm9, ymm13
vpaddq ymm1, ymm1, ymm11
vpsubq ymm1, ymm1, ymm9
vpaddq ymm3, ymm3, ymm11
vpaddq ymm3, ymm3, ymm9
vpsrlq ymm13, ymm11, 16
vpsllq ymm9, ymm12, 32
vpand ymm9, ymm9, ymm15
vpaddq ymm9, ymm9, ymm13
vpaddq ymm2, ymm2, ymm12
vpsubq ymm2, ymm2, ymm9
vpaddq ymm4, ymm4, ymm12
vpaddq ymm4, ymm4, ymm9
vpsrlq ymm13, ymm12, 16
vpsubq ymm3, ymm3, ymm13
vpaddq ymm5, ymm5, ymm13
ret
.p2align 6
.p2align 6"#,
    )
}
