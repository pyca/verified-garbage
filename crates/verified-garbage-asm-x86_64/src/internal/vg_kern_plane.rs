//! bench/ only: a timing model of a slope-plane run-time comb (wrong results).
#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_kern_plane() {
    core::arch::naked_asm!(
        r#"push rcx
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
mov ecx, 320
2:
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
sub rcx, 1
jne 2b
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
mov ecx, 46
3:
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm22, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm23, YMMWORD PTR [rdi+2720]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vpermq ymm30, ymm21, 78
vpsubq ymm31, ymm31, ymm28
vpaddq ymm16, ymm16, ymm19
vpermq ymm17, ymm26, 78
vpsubq ymm18, ymm18, ymm17
vpaddq ymm19, ymm19, ymm24
vpermq ymm20, ymm31, 78
vpsubq ymm21, ymm21, ymm22
vpaddq ymm22, ymm22, ymm29
vpermq ymm23, ymm20, 78
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vmovdqu64 YMMWORD PTR [rdi+2688], ymm22
vmovdqu64 YMMWORD PTR [rdi+2720], ymm23
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
sub rcx, 1
jne 3b
mov ecx, 64
4:
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
call {vg_p384_mul4_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm21, YMMWORD PTR [rdi+2656]
vpsubq ymm16, ymm16, ymm19
vpaddq ymm17, ymm17, ymm26
vpermq ymm18, ymm17, 78
vpsubq ymm19, ymm19, ymm24
vpaddq ymm20, ymm20, ymm31
vpermq ymm21, ymm22, 78
vpsubq ymm22, ymm22, ymm29
vpaddq ymm23, ymm23, ymm20
vpermq ymm24, ymm27, 78
vpsubq ymm25, ymm25, ymm18
vpaddq ymm26, ymm26, ymm25
vpermq ymm27, ymm16, 78
vpsubq ymm28, ymm28, ymm23
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vmovdqu64 YMMWORD PTR [rdi+2560], ymm18
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vmovdqu64 YMMWORD PTR [rdi+2656], ymm21
vpaddq ymm0, ymm0, ymm16
vpaddq ymm1, ymm1, ymm17
vpaddq ymm2, ymm2, ymm18
vpaddq ymm3, ymm3, ymm19
vpaddq ymm4, ymm4, ymm20
vpaddq ymm5, ymm5, ymm21
vpaddq ymm6, ymm6, ymm22
vpaddq ymm7, ymm7, ymm23
vpaddq ymm8, ymm8, ymm24
vpaddq ymm9, ymm9, ymm25
vpaddq ymm10, ymm10, ymm26
vpaddq ymm11, ymm11, ymm27
vpaddq ymm12, ymm12, ymm28
vpaddq ymm13, ymm13, ymm29
vpaddq ymm14, ymm14, ymm30
vpaddq ymm15, ymm15, ymm31
sub rcx, 1
jne 4b
pop rcx
ret
"#,
        vg_p384_mul4_ifma = sym super::super::ec_p384::vg_p384_mul4_ifma::vg_p384_mul4_ifma,
    )
}
