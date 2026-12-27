//! Prototype (unproven, bench only): t1 unpacked straight into the AVX-512 forward transform.
#![allow(dead_code)]
#[repr(C, align(64))]
pub(crate) struct T64(pub [u8; 64]);
pub(crate) static IDX: T64 = T64([0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 10, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14, 14, 15, 16, 16, 16, 16, 17, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19]);
pub(crate) static SH: [u32; 16] = [0, 2, 4, 6, 0, 2, 4, 6, 0, 2, 4, 6, 0, 2, 4, 6];
pub(crate) static mut LAST: u64 = 0;
#[repr(C, align(64))]
pub(crate) struct S64(pub [u32; 16]);
pub(crate) static SH64: S64 = S64([0, 2, 4, 6, 0, 2, 4, 6, 0, 2, 4, 6, 0, 2, 4, 6]);
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn proto_ntt_t1() {
    core::arch::naked_asm!(
        r#"mov eax, 0xFFFFF
kmovd k1, eax
vmovdqu8 zmm1, zmmword ptr [rip + {IDX}]
vmovdqu32 zmm2, zmmword ptr [rip + {SH}]
mov eax, 1023
vpbroadcastd zmm3, eax
vmovdqu8 zmm0{{k1}}{{z}}, zmmword ptr [rdi + 0]
vpermb zmm0, zmm1, zmm0
vpsrlvd zmm0, zmm0, zmm2
vpandd zmm0, zmm0, zmm3
vpslld zmm16, zmm0, 13
vmovdqu8 zmm0{{k1}}{{z}}, zmmword ptr [rdi + 20]
vpermb zmm0, zmm1, zmm0
vpsrlvd zmm0, zmm0, zmm2
vpandd zmm0, zmm0, zmm3
vpslld zmm17, zmm0, 13
vmovdqu8 zmm0{{k1}}{{z}}, zmmword ptr [rdi + 40]
vpermb zmm0, zmm1, zmm0
vpsrlvd zmm0, zmm0, zmm2
vpandd zmm0, zmm0, zmm3
vpslld zmm18, zmm0, 13
vmovdqu8 zmm0{{k1}}{{z}}, zmmword ptr [rdi + 60]
vpermb zmm0, zmm1, zmm0
vpsrlvd zmm0, zmm0, zmm2
vpandd zmm0, zmm0, zmm3
vpslld zmm19, zmm0, 13
vmovdqu8 zmm0{{k1}}{{z}}, zmmword ptr [rdi + 80]
vpermb zmm0, zmm1, zmm0
vpsrlvd zmm0, zmm0, zmm2
vpandd zmm0, zmm0, zmm3
vpslld zmm20, zmm0, 13
vmovdqu8 zmm0{{k1}}{{z}}, zmmword ptr [rdi + 100]
vpermb zmm0, zmm1, zmm0
vpsrlvd zmm0, zmm0, zmm2
vpandd zmm0, zmm0, zmm3
vpslld zmm21, zmm0, 13
vmovdqu8 zmm0{{k1}}{{z}}, zmmword ptr [rdi + 120]
vpermb zmm0, zmm1, zmm0
vpsrlvd zmm0, zmm0, zmm2
vpandd zmm0, zmm0, zmm3
vpslld zmm22, zmm0, 13
vmovdqu8 zmm0{{k1}}{{z}}, zmmword ptr [rdi + 140]
vpermb zmm0, zmm1, zmm0
vpsrlvd zmm0, zmm0, zmm2
vpandd zmm0, zmm0, zmm3
vpslld zmm23, zmm0, 13
vmovdqu8 zmm0{{k1}}{{z}}, zmmword ptr [rdi + 160]
vpermb zmm0, zmm1, zmm0
vpsrlvd zmm0, zmm0, zmm2
vpandd zmm0, zmm0, zmm3
vpslld zmm24, zmm0, 13
vmovdqu8 zmm0{{k1}}{{z}}, zmmword ptr [rdi + 180]
vpermb zmm0, zmm1, zmm0
vpsrlvd zmm0, zmm0, zmm2
vpandd zmm0, zmm0, zmm3
vpslld zmm25, zmm0, 13
vmovdqu8 zmm0{{k1}}{{z}}, zmmword ptr [rdi + 200]
vpermb zmm0, zmm1, zmm0
vpsrlvd zmm0, zmm0, zmm2
vpandd zmm0, zmm0, zmm3
vpslld zmm26, zmm0, 13
vmovdqu8 zmm0{{k1}}{{z}}, zmmword ptr [rdi + 220]
vpermb zmm0, zmm1, zmm0
vpsrlvd zmm0, zmm0, zmm2
vpandd zmm0, zmm0, zmm3
vpslld zmm27, zmm0, 13
vmovdqu8 zmm0{{k1}}{{z}}, zmmword ptr [rdi + 240]
vpermb zmm0, zmm1, zmm0
vpsrlvd zmm0, zmm0, zmm2
vpandd zmm0, zmm0, zmm3
vpslld zmm28, zmm0, 13
vmovdqu8 zmm0{{k1}}{{z}}, zmmword ptr [rdi + 260]
vpermb zmm0, zmm1, zmm0
vpsrlvd zmm0, zmm0, zmm2
vpandd zmm0, zmm0, zmm3
vpslld zmm29, zmm0, 13
vmovdqu8 zmm0{{k1}}{{z}}, zmmword ptr [rdi + 280]
vpermb zmm0, zmm1, zmm0
vpsrlvd zmm0, zmm0, zmm2
vpandd zmm0, zmm0, zmm3
vpslld zmm30, zmm0, 13
vmovdqu8 zmm0{{k1}}{{z}}, zmmword ptr [rdi + 300]
vpermb zmm0, zmm1, zmm0
vpsrlvd zmm0, zmm0, zmm2
vpandd zmm0, zmm0, zmm3
vpslld zmm31, zmm0, 13
vmovdqa64 zmmword ptr [rsi + 0], zmm16
vmovdqa64 zmmword ptr [rsi + 64], zmm17
vmovdqa64 zmmword ptr [rsi + 128], zmm18
vmovdqa64 zmmword ptr [rsi + 192], zmm19
vmovdqa64 zmmword ptr [rsi + 256], zmm20
vmovdqa64 zmmword ptr [rsi + 320], zmm21
vmovdqa64 zmmword ptr [rsi + 384], zmm22
vmovdqa64 zmmword ptr [rsi + 448], zmm23
vmovdqa64 zmmword ptr [rsi + 512], zmm24
vmovdqa64 zmmword ptr [rsi + 576], zmm25
vmovdqa64 zmmword ptr [rsi + 640], zmm26
vmovdqa64 zmmword ptr [rsi + 704], zmm27
vmovdqa64 zmmword ptr [rsi + 768], zmm28
vmovdqa64 zmmword ptr [rsi + 832], zmm29
vmovdqa64 zmmword ptr [rsi + 896], zmm30
vmovdqa64 zmmword ptr [rsi + 960], zmm31
vzeroupper
ret
.p2align 6"#,
        IDX = sym IDX, SH = sym SH64,
    )
}
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn proto_ntt_skip() {
    core::arch::naked_asm!(
        r#"cmp rdi, rax
jne 2f
mov rax, 0x5A5A5A5A5A5A5A5A
cmp r10, rax
jne 2f
xor r10d, r10d
ret
2:
mov rdx, rdi
jmp {F}"#,
        F = sym super::vg_mldsa_ntt_from_avx512::vg_mldsa_ntt_from_avx512,
    )
}
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn proto_tail() {
    core::arch::naked_asm!(
        r#"lea r9, [rip + {VG_MLDSA_ZETAS_AVX512}]
.base64 "YlF+SG85YlF+SG9JAUiJ+mJRfkhvaQpiUX5Ib2ELYpH9SG/YYvHdSHPTIGLS5Ugo1GLS3Ugo5GLyNUh+1GLSZUhA3WLSbUhA12LxZUj62mJhfUD6w2LhfUD+w2KR/Uhv2WLx3Uhz0yBi0uVIKNRi0t1IKORi8jVIftRi0mVIQN1i0m1IQNdi8WVI+tpiYXVA+sti4XVA/stikf1Ib9pi8d1Ic9MgYtLlSCjUYtLdSCjkYvI1SH7UYtJlSEDdYtJtSEDXYvFlSPraYmFtQPrTYuFtQP7TYpH9SG/bYvHdSHPTIGLS5Ugo1GLS3Ugo5GLyNUh+1GLSZUhA3WLSbUhA12LxZUj62mJhZUD622LhZUD+22KR/Uhv3GLx3Uhz0yBi0uVIKNRi0t1IKORi8jVIftRi0mVIQN1i0m1IQNdi8WVI+tpiYV1A+uNi4V1A/uNikf1Ib91i8d1Ic9MgYtLlSCjUYtLdSCjkYvI1SH7UYtJlSEDdYtJtSEDXYvFlSPraYmFVQPrrYuFVQP7rYpH9SG/eYvHdSHPTIGLS5Ugo1GLS3Ugo5GLyNUh+1GLSZUhA3WLSbUhA12LxZUj62mJhTUD682LhTUD+82KR/Uhv32Lx3Uhz0yBi0uVIKNRi0t1IKORi8jVIftRi0mVIQN1i0m1IQNdi8WVI+tpiYUVA+vti4UVA/vtiUX5Ib2kMYlF+SG9hDWKx/Uhv3GLx3Uhz0yBi0uVIKNRi0t1IKORi8jVIftRi0mVIQN1i0m1IQNdi8WVI+tpi4X1A+uNi4X1A/sNisf1Ib91i8d1Ic9MgYtLlSCjUYtLdSCjkYvI1SH7UYtJlSEDdYtJtSEDXYvFlSPraYuF1QPrrYuF1QP7LYrH9SG/eYvHdSHPTIGLS5Ugo1GLS3Ugo5GLyNUh+1GLSZUhA3WLSbUhA12LxZUj62mLhbUD682LhbUD+02Kx/Uhv32Lx3Uhz0yBi0uVIKNRi0t1IKORi8jVIftRi0mVIQN1i0m1IQNdi8WVI+tpi4WVA+vti4WVA/ttiUX5Ib2kOYlF+SG9hD2KR/Uhv3GLx3Uhz0yBi0uVIKNRi0t1IKORi8jVIftRi0mVIQN1i0m1IQNdi8WVI+tpiYT1A+uNiYT1A/sNikf1Ib91i8d1Ic9MgYtLlSCjUYtLdSCjkYvI1SH7UYtJlSEDdYtJtSEDXYvFlSPraYmE1QPrrYmE1QP7LYpH9SG/eYvHdSHPTIGLS5Ugo1GLS3Ugo5GLyNUh+1GLSZUhA3WLSbUhA12LxZUj62mJhLUD682JhLUD+02KR/Uhv32Lx3Uhz0yBi0uVIKNRi0t1IKORi8jVIftRi0mVIQN1i0m1IQNdi8WVI+tpiYSVA+vtiYSVA/ttiUX5Ib2kQYlF+SG9hEWKx/Uhv2mLx3Uhz0yBi0uVIKNRi0t1IKORi8jVIftRi0mVIQN1i0m1IQNdi8WVI+tpi4X1A+tNi4X1A/sNisf1Ib9ti8d1Ic9MgYtLlSCjUYtLdSCjkYvI1SH7UYtJlSEDdYtJtSEDXYvFlSPraYuF1QPrbYuF1QP7LYlF+SG9pFmJRfkhvYRdisf1Ib95i8d1Ic9MgYtLlSCjUYtLdSCjkYvI1SH7UYtJlSEDdYtJtSEDXYvFlSPraYuFdQPrzYuFdQP7jYrH9SG/fYvHdSHPTIGLS5Ugo1GLS3Ugo5GLyNUh+1GLSZUhA3WLSbUhA12LxZUj62mLhVUD6+2LhVUD+62JRfkhvaRxiUX5Ib2EdYpH9SG/aYvHdSHPTIGLS5Ugo1GLS3Ugo5GLyNUh+1GLSZUhA3WLSbUhA12LxZUj62mJhPUD602JhPUD+w2KR/Uhv22Lx3Uhz0yBi0uVIKNRi0t1IKORi8jVIftRi0mVIQN1i0m1IQNdi8WVI+tpiYTVA+ttiYTVA/stiUX5Ib2kiYlF+SG9hI2KR/Uhv3mLx3Uhz0yBi0uVIKNRi0t1IKORi8jVIftRi0mVIQN1i0m1IQNdi8WVI+tpiYR1A+vNiYR1A/uNikf1Ib99i8d1Ic9MgYtLlSCjUYtLdSCjkYvI1SH7UYtJlSEDdYtJtSEDXYvFlSPraYmEVQPr7YmEVQP7rYlF+SG9pEmJRfkhvYRNisf1Ib9li8d1Ic9MgYtLlSCjUYtLdSCjkYvI1SH7UYtJlSEDdYtJtSEDXYvFlSPraYuF9QPrLYuF9QP7DYlF+SG9pFGJRfkhvYRVisf1Ib9ti8d1Ic9MgYtLlSCjUYtLdSCjkYvI1SH7UYtJlSEDdYtJtSEDXYvFlSPraYuFtQPrbYuFtQP7TYlF+SG9pGGJRfkhvYRlisf1Ib91i8d1Ic9MgYtLlSCjUYtLdSCjkYvI1SH7UYtJlSEDdYtJtSEDXYvFlSPraYuFdQPrrYuFdQP7jYlF+SG9pGmJRfkhvYRtisf1Ib99i8d1Ic9MgYtLlSCjUYtLdSCjkYvI1SH7UYtJlSEDdYtJtSEDXYvFlSPraYuFNQPr7YuFNQP7zYlF+SG9pHmJRfkhvYR9ikf1Ib9li8d1Ic9MgYtLlSCjUYtLdSCjkYvI1SH7UYtJlSEDdYtJtSEDXYvFlSPraYmE9QPrLYmE9QP7DYlF+SG9pIGJRfkhvYSFikf1Ib9ti8d1Ic9MgYtLlSCjUYtLdSCjkYvI1SH7UYtJlSEDdYtJtSEDXYvFlSPraYmEtQPrbYmEtQP7TYlF+SG9pJGJRfkhvYSVikf1Ib91i8d1Ic9MgYtLlSCjUYtLdSCjkYvI1SH7UYtJlSEDdYtJtSEDXYvFlSPraYmEdQPrrYmEdQP7jYlF+SG9pJmJRfkhvYSdikf1Ib99i8d1Ic9MgYtLlSCjUYtLdSCjkYvI1SH7UYtJlSEDdYtJtSEDXYvFlSPraYmENQPr7YmENQP7zYtF+SG9pAmLRfkhvcQNisf1Ib8Bisk1IfsFiolVIfsFiUX5Ib2ksYlF+SG9hLWLx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJi4X1A+shi4X1A/sBisf1Ib8Jisk1IfsNiolVIftNiUX5Ib2kuYlF+SG9hL2Lx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJi4W1A+thi4W1A/tBisf1Ib8Risk1IfsViolVIfuViUX5Ib2kwYlF+SG9hMWLx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJi4V1A+uhi4V1A/uBisf1Ib8Zisk1IfsdiolVIfvdiUX5Ib2kyYlF+SG9hM2Lx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJi4U1A+vhi4U1A/vBikf1Ib8Bikk1IfsFiAlVIfsFiUX5Ib2k0YlF+SG9hNWLx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJiYT1A+shiYT1A/sBikf1Ib8Jikk1IfsNiAlVIftNiUX5Ib2k2YlF+SG9hN2Lx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJiYS1A+thiYS1A/tBikf1Ib8Rikk1IfsViAlVIfuViUX5Ib2k4YlF+SG9hOWLx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJiYR1A+uhiYR1A/uBikf1Ib8Zikk1IfsdiAlVIfvdiUX5Ib2k6YlF+SG9hO2Lx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJiYQ1A+vhiYQ1A/vBisf1Ib8Bisk1IfsFiolVIfsFiUX5Ib2k+YlF+SG9hP2Lx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJi4X1A+shi4X1A/sBisf1Ib8Jisk1IfsNiolVIftNiUX5Ib2lAYlF+SG9hQWLx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJi4W1A+thi4W1A/tBisf1Ib8Risk1IfsViolVIfuViUX5Ib2lCYlF+SG9hQ2Lx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJi4V1A+uhi4V1A/uBisf1Ib8Zisk1IfsdiolVIfvdiUX5Ib2lEYlF+SG9hRWLx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJi4U1A+vhi4U1A/vBikf1Ib8Bikk1IfsFiAlVIfsFiUX5Ib2lGYlF+SG9hR2Lx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJiYT1A+shiYT1A/sBikf1Ib8Jikk1IfsNiAlVIftNiUX5Ib2lIYlF+SG9hSWLx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJiYS1A+thiYS1A/tBikf1Ib8Rikk1IfsViAlVIfuViUX5Ib2lKYlF+SG9hS2Lx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJiYR1A+uhiYR1A/uBikf1Ib8Zikk1IfsdiAlVIfvdiUX5Ib2lMYlF+SG9hTWLx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJiYQ1A+vhiYQ1A/vBisf1Ib8Bisk1IfsFiolVIfsFiUX5Ib2lQYlF+SG9hUWLx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJi4X1A+shi4X1A/sBisf1Ib8Jisk1IfsNiolVIftNiUX5Ib2lSYlF+SG9hU2Lx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJi4W1A+thi4W1A/tBisf1Ib8Risk1IfsViolVIfuViUX5Ib2lUYlF+SG9hVWLx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJi4V1A+uhi4V1A/uBisf1Ib8Zisk1IfsdiolVIfvdiUX5Ib2lWYlF+SG9hV2Lx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJi4U1A+vhi4U1A/vBikf1Ib8Bikk1IfsFiAlVIfsFiUX5Ib2lYYlF+SG9hWWLx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJiYT1A+shiYT1A/sBikf1Ib8Jikk1IfsNiAlVIftNiUX5Ib2laYlF+SG9hW2Lx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJiYS1A+thiYS1A/tBikf1Ib8Rikk1IfsViAlVIfuViUX5Ib2lcYlF+SG9hXWLx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJiYR1A+uhiYR1A/uBikf1Ib8Zikk1IfsdiAlVIfvdiUX5Ib2leYlF+SG9hX2Lx3Uhz0CBi0v1IKNRi0t1IKORi8jVIftRi0n1IQMVi0m1IQNdi8X1I+sJiYQ1A+vhiYQ1A/vBi0X5Ib2kEYtF+SG9xBWLRfkhveQZiUX5Ib0EHYrH9SG/AYrJNSH7BYqJVSH7BYlF+SG9pYmJRfkhvYWNiUX5Ib3FkYvHdSHPQIGLS/Ugo1GLS3Ugo5mLyNUh+1GLSfUhAxWLSbUhA12LxfUj6wmLhfUD6yGLhfUD+wGKx/UhvwGKyPUh+wWKiRUh+wWLh/kh/AmLxfkh/QgFisf1Ib8Jisk1IfsNiolVIftNiUX5Ib2llYlF+SG9hZmJRfkhvcWdi8d1Ic9AgYtL9SCjUYtLdSCjmYvI1SH7UYtJ9SEDFYtJtSEDXYvF9SPrCYuFtQPrYYuFtQP7QYrH9SG/CYrI9SH7DYqJFSH7TYuH+SH9SAmLxfkh/QgNisf1Ib8Risk1IfsViolVIfuViUX5Ib2loYlF+SG9haWJRfkhvcWpi8d1Ic9AgYtL9SCjUYtLdSCjmYvI1SH7UYtJ9SEDFYtJtSEDXYvF9SPrCYuFdQProYuFdQP7gYrH9SG/EYrI9SH7FYqJFSH7lYuH+SH9iBGLxfkh/QgVisf1Ib8Zisk1IfsdiolVIfvdiUX5Ib2lrYlF+SG9hbGJRfkhvcW1i8d1Ic9AgYtL9SCjUYtLdSCjmYvI1SH7UYtJ9SEDFYtJtSEDXYvF9SPrCYuFNQPr4YuFNQP7wYrH9SG/GYrI9SH7HYqJFSH73YuH+SH9yBmLxfkh/Qgdikf1Ib8Bikk1IfsFiAlVIfsFiUX5Ib2luYlF+SG9hb2JRfkhvcXBi8d1Ic9AgYtL9SCjUYtLdSCjmYvI1SH7UYtJ9SEDFYtJtSEDXYvF9SPrCYmE9QPrIYmE9QP7AYpH9SG/AYpI9SH7BYgJFSH7BYmH+SH9CCGLxfkh/Qglikf1Ib8Jikk1IfsNiAlVIftNiUX5Ib2lxYlF+SG9hcmJRfkhvcXNi8d1Ic9AgYtL9SCjUYtLdSCjmYvI1SH7UYtJ9SEDFYtJtSEDXYvF9SPrCYmEtQPrYYmEtQP7QYpH9SG/CYpI9SH7DYgJFSH7TYmH+SH9SCmLxfkh/Qgtikf1Ib8Rikk1IfsViAlVIfuViUX5Ib2l0YlF+SG9hdWJRfkhvcXZi8d1Ic9AgYtL9SCjUYtLdSCjmYvI1SH7UYtJ9SEDFYtJtSEDXYvF9SPrCYmEdQProYmEdQP7gYpH9SG/EYpI9SH7FYgJFSH7lYmH+SH9iDGLxfkh/Qg1ikf1Ib8Zikk1IfsdiAlVIfvdiUX5Ib2l3YlF+SG9heGJRfkhvcXli8d1Ic9AgYtL9SCjUYtLdSCjmYvI1SH7UYtJ9SEDFYtJtSEDXYvF9SPrCYmENQPr4YmENQP7wYpH9SG/GYpI9SH7HYgJFSH73YmH+SH9yDmLxfkh/Qg/F+HfD"
.p2align 6"#,
        VG_MLDSA_ZETAS_AVX512 = sym crate::consts::VG_MLDSA_ZETAS_AVX512,
    )
}
